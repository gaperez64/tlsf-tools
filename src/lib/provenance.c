#define _GNU_SOURCE
#include "provenance.h"
#include "arena_budget.h"
#include "ast_walk.h"
#include "frontend_stream.h"
#include "spec_internal.h"

#include "tlsf/print_tlsf.h"
#include "yyjson_builder.h"

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static char *formula_text(Arena *arena, const Node *node) {
  char *buf = nullptr;
  size_t size = 0;
  FILE *stream = frontend_memstream(arena, &buf, &size);
  if (!stream)
    return nullptr;
  bool printed = print_tlsf_formula_checked(stream, node, arena);
  if (fclose(stream) != 0 || !printed || arena_failed(arena)) {
    free(buf);
    return nullptr;
  }
  return buf;
}

static WalkAction check_definition_call(const Node *node, void *ctx) {
  return node->kind == NODE_DEF_CALL ? WALK_STOP : WALK_CHILDREN;
}

typedef struct {
  const TlsfSpec *spec;
  bool *used;
  bool unresolved;
} SignalRefs;

static WalkAction mark_atom(const Node *node, void *ctx) {
  SignalRefs *refs = ctx;
  const TlsfSpec *spec = refs->spec;
  if (!arena_check_budget(spec->arena, 0))
    return WALK_STOP;
  if (node->kind == NODE_AP) {
    unsigned matches = 0;
    for (uint32_t i = 0; i < spec->input_count + spec->output_count; i++) {
      if (!arena_check_budget(spec->arena, 0))
        return WALK_STOP;
      const SignalDecl *sig = i < spec->input_count
                                  ? &spec->inputs[i]
                                  : &spec->outputs[i - spec->input_count];
      if (!strcmp(sig->name, node->name)) {
        refs->used[i] = true;
        ++matches;
      }
    }
    refs->unresolved |= matches != 1;
  }
  return WALK_CHILDREN;
}

// Resolve integer leaves through source definitions to parameter declarations.
// Unknown leaves decline ownership inference; printed expressions are never
// used as bindings.
typedef struct WidthEnv {
  const struct WidthEnv *parent;
  const DefDecl *definition;
  Node *const *actuals;
} WidthEnv;

typedef struct {
  Arena *arena;
  const ParamDecl *params;
  uint16_t param_count;
  const DefDecl *defs;
  uint16_t def_count;
  bool (*bound)(Arena *, const void *, const char *);
  const void *scope;
  bool value_capture;
} WidthSource;

static bool width_dependencies(const Node *node, const WidthSource *spec,
                               const WidthEnv *env, bool *used) {
  typedef struct {
    const Node *node;
    const WidthEnv *env;
  } Edge;
  WORK_STACK(Edge, pending);
  for (;;) {
    if (!node)
      goto finished;
    if (!arena_check_budget(spec->arena, 0))
      return false;
    switch (node->kind) {
    case NODE_INT:
    case NODE_TRUE:
    case NODE_FALSE:
      break;
    case NODE_AP:
    case NODE_INT_VAR:
      if (env)
        for (uint16_t i = 0; i < env->definition->param_count; i++) {
          if (spec->value_capture && !arena_check_budget(spec->arena, 0))
            return false;
          if (node->name == env->definition->params[i]) {
            node = env->actuals[i];
            env = env->parent;
            goto descend;
          }
        }
      if (!env && spec->bound) {
        if (spec->bound(spec->arena, spec->scope, node->name))
          break;
        if (arena_failed(spec->arena))
          return false;
      }
      for (uint16_t i = 0; i < spec->param_count; i++) {
        if (spec->value_capture && !arena_check_budget(spec->arena, 0))
          return false;
        if (node->name == spec->params[i].name) {
          used[i] = true;
          goto finished;
        }
      }
      [[fallthrough]];
    case NODE_DEF_CALL: {
      bool call = node->kind == NODE_DEF_CALL;
      const DefDecl *def = nullptr;
      for (uint16_t i = 0; i < spec->def_count; i++) {
        if (spec->value_capture && !arena_check_budget(spec->arena, 0))
          return false;
        if (spec->defs[i].name == node->name &&
            spec->defs[i].param_count == (call ? node->call_argc : 0)) {
          def = &spec->defs[i];
          break;
        }
      }
      if (!def)
        return false;
      for (const WidthEnv *p = env; p; p = p->parent) {
        if (spec->value_capture && !arena_check_budget(spec->arena, 0))
          return false;
        if (p->definition == def) {
          if (!call || !spec->value_capture)
            return false;
          // The active call already accounts for this body's dependencies.
          goto children;
        }
      }
      WidthEnv *nested = ARENA_ALLOC(spec->arena, WidthEnv);
      if (!nested)
        return false;
      *nested = (WidthEnv){env, def, call ? node->call_args : nullptr};
      env = nested;
      node = def->body;
      continue;
    }
    case NODE_SET:
    case NODE_SET_ENUM:
      if (!spec->value_capture)
        return false;
      [[fallthrough]];
    case NODE_INT_NEG:
    case NODE_NOT:
    case NODE_INT_ADD:
    case NODE_INT_SUB:
    case NODE_INT_MUL:
    case NODE_INT_DIV:
    case NODE_INT_MOD:
    case NODE_CMP_EQ:
    case NODE_CMP_NE:
    case NODE_CMP_LT:
    case NODE_CMP_LE:
    case NODE_CMP_GT:
    case NODE_CMP_GE:
    case NODE_AND:
    case NODE_OR:
    case NODE_ITE:
    children: {
      unsigned count = ast_arity(node);
      if (!count)
        break;
      while (--count)
        if (!WORK_PUSH(pending, spec->arena,
                       (Edge){ast_child(node, count), env}))
          return false;
      node = ast_child(node, 0);
      continue;
    }
    default:
      return false;
    }
  finished:
    if (!pending.count)
      return true;
    Edge edge = WORK_POP(pending);
    node = edge.node;
    env = edge.env;
  descend:;
  }
}

static int charge_value_capture(void *ctx, size_t bytes) {
  ValueOriginCapture *capture = ctx;
  // Checkpoints also bound walks that allocate little, such as dependencies.
  size_t charge = bytes ? bytes : 4096;
  if (charge > capture->remaining)
    return 1;
  capture->remaining -= charge;
  return 0;
}

void value_origin_capture_init(ValueOriginCapture *capture) {
  const size_t slab = 16u * 1024u;
  capture->arena = arena_new(slab);
  if (!capture->arena)
    return;
  capture->remaining = 2u * 1024u * 1024u - slab;
  arena_set_budget(capture->arena, charge_value_capture, capture);
  capture->record = ARENA_ALLOC(capture->arena, TlsfValueOrigins);
  if (capture->record)
    capture->record->complete = true;
}

bool value_origin_dependencies(
    const TlsfSpec *spec, const Node *const *nodes, size_t count,
    bool (*bound)(Arena *, const void *, const char *), const void *scope,
    const uint16_t **ids, uint16_t *id_count) {
  Arena *arena = spec->value_capture->arena;
  const WidthSource source = {.arena = arena,
                              .params = spec->params,
                              .param_count = spec->param_count,
                              .defs = spec->defs,
                              .def_count = spec->def_count,
                              .bound = bound,
                              .scope = scope,
                              .value_capture = true};
  bool *used = ARENA_ALLOC_N(arena, bool, source.param_count);
  if (!used)
    return false;
  bool complete = true;
  for (size_t i = 0; i < count && !arena_failed(arena); i++)
    complete &= width_dependencies(nodes[i], &source, nullptr, used);
  if (arena_failed(arena))
    return false;
  for (uint16_t i = 0; i < source.param_count; i++) {
    if (!arena_check_budget(arena, 0))
      return false;
    *id_count += used[i];
  }
  if (!*id_count)
    return complete;
  uint16_t *parameters = ARENA_ALLOC_N(arena, uint16_t, *id_count);
  if (!parameters)
    return false;
  *ids = parameters;
  for (uint16_t i = 0; i < source.param_count; i++) {
    if (!arena_check_budget(arena, 0))
      return false;
    if (used[i])
      *parameters++ = (uint16_t)(i + 1u);
  }
  return complete;
}

void value_origin_buses(const TlsfSpec *spec) {
  ValueOriginCapture *capture = spec->value_capture;
  Arena *arena = capture->arena;
  const TlsfValueBus **tail = &capture->record->buses;
  const SignalDecl *lists[] = {spec->inputs, spec->outputs};
  const uint32_t counts[] = {spec->input_count, spec->output_count};
  for (unsigned side = 0; side < 2; side++)
    for (uint32_t i = 0; i < counts[side]; i++) {
      if (!arena_check_budget(arena, 0))
        return;
      const SignalDecl *s = &lists[side][i];
      if (!s->origin_is_bus || s->origin_index != s->origin_bus_lo)
        continue;
      uint32_t width = (uint32_t)s->origin_bus_hi - s->origin_bus_lo + 1u;
      TlsfValueBus *bus = ARENA_ALLOC(arena, TlsfValueBus);
      const char **bits = ARENA_ALLOC_N(arena, const char *, width);
      if (!bus || !bits)
        return;
      for (uint32_t j = 0; j < width; j++) {
        if (!arena_check_budget(arena, 0))
          return;
        bits[j] = s[j].name;
      }
      *bus = (TlsfValueBus){.bits = bits,
                            .declaration_id = s->origin_id,
                            .bit_count = width,
                            .lo = s->origin_bus_lo,
                            .is_output = side == 1,
                            .is_enum = s->origin_is_enum,
                            .proved_bit_width = s->origin_is_encoded_bit};
      const Node *bounds[] = {s->bus_lo_expr, s->origin_width_expr};
      capture->record->complete &=
          value_origin_dependencies(spec, bounds, 2, nullptr, nullptr,
                                    &bus->parameter_ids, &bus->parameter_count);
      if (arena_failed(arena))
        return;
      *tail = bus;
      tail = &bus->next;
    }
}

static void emit_signal(JsonBuilder *builder, yyjson_mut_val *signals,
                        const SignalDecl *signal, bool is_output,
                        const WidthSource *source) {
  if (!arena_check_budget(source->arena, 0)) {
    builder->failed = true;
    return;
  }
  yyjson_mut_val *row = jb_obj(builder);
  jb_push(builder, signals, row);
  JB_STR(builder, row, "name", signal->name);
  JB_STR(builder, row, "direction", is_output ? "output" : "input");
  char id[64];
  snprintf(id, sizeof id, "%s:%u", is_output ? "output" : "input",
           signal->origin_id);
  JB_STR(builder, row, "declaration_id", id);
  JB_STR(builder, row, "source_name", signal->origin_name);
  JB_UINT(builder, row, "dimensions", signal->origin_is_bus ? 1u : 0u);
  yyjson_mut_val *tuple = jb_arr(builder);
  if (signal->origin_is_bus)
    jb_push(builder, tuple, jb_uint(builder, signal->origin_index));
  jb_put(builder, row, "index_tuple", tuple);
  yyjson_mut_val *bounds = jb_arr(builder);
  jb_push(builder, bounds, jb_uint(builder, signal->origin_bus_lo));
  jb_push(builder, bounds, jb_uint(builder, signal->origin_bus_hi));
  jb_put(builder, row, "bounds", bounds);
  JB_UINT(builder, row, "width",
          signal->origin_is_bus
              ? (unsigned)(signal->origin_bus_hi - signal->origin_bus_lo + 1u)
              : 1u);
  bool derived = signal->origin_is_bus && !signal->origin_is_enum &&
                 !signal->origin_is_encoded_bit &&
                 ast_preorder(source->arena, signal->origin_width_expr,
                              check_definition_call, nullptr) == WALK_STOPPED;
  const char *width_kind = !signal->origin_is_bus   ? "scalar"
                           : signal->origin_is_enum ? "enum-encoding"
                           : signal->origin_is_encoded_bit
                               ? "proved-logarithmic-encoding"
                           : derived ? "derived-width"
                                     : "range";
  JB_STR(builder, row, "width_kind", width_kind);
  char *expression =
      signal->origin_width_expr
          ? formula_text(source->arena, signal->origin_width_expr)
          : nullptr;
  if (signal->origin_width_expr && !expression)
    builder->failed = true;
  jb_put(builder, row, "width_expression",
         expression ? jb_str(builder, expression) : jb_null(builder));
  free(expression);
  if (!arena_check_budget(source->arena, source->param_count + 1u)) {
    builder->failed = true;
    return;
  }
  bool *used =
      calloc(source->param_count ? source->param_count : 1, sizeof *used);
  if (!used) {
    builder->failed = true;
    return;
  }
  bool complete =
      width_dependencies(signal->bus_lo_expr, source, nullptr, used) &&
      width_dependencies(signal->origin_width_expr, source, nullptr, used);
  yyjson_mut_val *parameter_ids = jb_arr(builder);
  for (uint16_t i = 0; i < source->param_count; i++)
    if (used[i])
      jb_push(builder, parameter_ids, jb_uint(builder, (unsigned)i + 1));
  jb_put(builder, row, "width_parameter_ids", parameter_ids);
  JB_BOOL(builder, row, "width_binding_complete", complete);
  free(used);
  const char *index_role =
      !signal->origin_is_bus ? "scalar"
      : signal->origin_is_enum || signal->origin_is_encoded_bit
          ? "representation-bit"
      : derived ? "undetermined"
                : "element";
  JB_STR(builder, row, "index_role", index_role);
}

typedef struct {
  JsonBuilder *builder;
  yyjson_mut_val *conjuncts;
  const TlsfSpec *spec;
  const char *block;
  uint32_t ordinal;
  uint32_t generated_position;
  bool failed;
  bool unresolved;
} ConjunctWriter;

static void emit_conjunct_row(ConjunctWriter *writer, const Node *node,
                              bool under_globally) {
  Node wrapper = {.kind = NODE_G, .arg = (Node *)node};
  const Node *formula = under_globally ? &wrapper : node;
  char *text = formula_text(writer->spec->arena, formula);
  if (!text) {
    writer->failed = true;
    return;
  }
  JsonBuilder *builder = writer->builder;
  yyjson_mut_val *row = jb_obj(builder);
  jb_push(builder, writer->conjuncts, row);
  JB_STR(builder, row, "block", writer->block);
  char id[64];
  snprintf(id, sizeof id, "%s:%u", writer->block, writer->ordinal);
  JB_STR(builder, row, "source_formula_id", id);
  JB_UINT(builder, row, "source_node_id", node->source_id);
  JB_UINT(builder, row, "generated_position", writer->generated_position++);
  JB_STR(builder, row, "formula", text);
  free(text);
  yyjson_mut_val *bindings = jb_arr(builder);
  for (const OriginBinding *binding = node->origin_bindings; binding;
       binding = binding->parent) {
    yyjson_mut_val *item = jb_obj(builder);
    jb_push(builder, bindings, item);
    JB_UINT(builder, item, "binder_id", binding->binder_id);
    JB_STR(builder, item, "name", binding->name);
    JB_SINT(builder, item, "value", binding->value);
  }
  jb_put(builder, row, "bindings", bindings);
  uint32_t count = writer->spec->input_count + writer->spec->output_count;
  if (!arena_check_budget(writer->spec->arena, (size_t)count + 1)) {
    writer->failed = true;
    return;
  }
  bool *used = calloc(count ? count : 1, sizeof *used);
  if (!used) {
    writer->failed = true;
    return;
  }
  SignalRefs refs = {.spec = writer->spec, .used = used};
  if (ast_preorder(writer->spec->arena, formula, mark_atom, &refs) !=
      WALK_COMPLETE) {
    writer->failed = true;
    free(used);
    return;
  }
  writer->unresolved |= refs.unresolved;
  yyjson_mut_val *signals = jb_arr(builder);
  for (uint32_t i = 0; i < count; i++) {
    if (!arena_check_budget(writer->spec->arena, 0)) {
      writer->failed = true;
      break;
    }
    if (!used[i])
      continue;
    const SignalDecl *signal =
        i < writer->spec->input_count
            ? &writer->spec->inputs[i]
            : &writer->spec->outputs[i - writer->spec->input_count];
    jb_push(builder, signals, jb_str(builder, signal->name));
  }
  free(used);
  jb_put(builder, row, "signals", signals);
  JB_BOOL(builder, row, "unresolved_signal_reference", refs.unresolved);
}

static void emit_conjunct(ConjunctWriter *writer, const Node *node,
                          bool under_globally) {
  typedef struct {
    const Node *node;
    bool under_globally;
  } Frame;
  WORK_STACK(Frame, pending);
  Arena *arena = writer->spec->arena;
  while (!writer->failed && !writer->builder->failed) {
    if (!arena_check_budget(arena, 0)) {
      writer->failed = true;
      return;
    }
    if (node->kind == NODE_AND) {
      if (!WORK_PUSH(pending, arena, (Frame){node->rhs, under_globally})) {
        writer->failed = true;
        return;
      }
      node = node->lhs;
      continue;
    }
    if (!under_globally && node->kind == NODE_G &&
        node->arg->kind == NODE_AND) {
      under_globally = true;
      node = node->arg;
      continue;
    }
    emit_conjunct_row(writer, node, under_globally);
    if (!pending.count)
      return;
    Frame f = WORK_POP(pending);
    node = f.node;
    under_globally = f.under_globally;
  }
}

static void *provenance_malloc(void *raw, size_t size) {
  Arena *arena = raw;
  return arena_check_budget(arena, size) ? malloc(size) : nullptr;
}

static void *provenance_realloc(void *raw, void *ptr, size_t old, size_t size) {
  (void)old;
  Arena *arena = raw;
  return arena_check_budget(arena, size) ? realloc(ptr, size) : nullptr;
}

static void provenance_free(void *raw, void *ptr) {
  (void)raw;
  free(ptr);
}

// yyjson's whole-document writer has no traversal callback. Stream containers
// ourselves so even serialization with no allocator growth remains
// interruptible.
static bool provenance_json(FILE *out, yyjson_mut_val *value,
                            const yyjson_alc *allocator) {
  if (!arena_check_budget(allocator->ctx, 0))
    return false;
  if (yyjson_mut_is_arr(value)) {
    if (fputc('[', out) == EOF)
      return false;
    size_t i, count;
    yyjson_mut_val *item;
    yyjson_mut_arr_foreach(value, i, count, item) {
      if ((i && fputc(',', out) == EOF) ||
          !provenance_json(out, item, allocator))
        return false;
    }
    return fputc(']', out) != EOF;
  }
  if (yyjson_mut_is_obj(value)) {
    if (fputc('{', out) == EOF)
      return false;
    size_t i, count;
    yyjson_mut_val *key, *item;
    yyjson_mut_obj_foreach(value, i, count, key, item) {
      if ((i && fputc(',', out) == EOF) ||
          !provenance_json(out, key, allocator) || fputc(':', out) == EOF ||
          !provenance_json(out, item, allocator))
        return false;
    }
    return fputc('}', out) != EOF;
  }
  if (yyjson_mut_is_str(value)) {
    const char *data = yyjson_mut_get_str(value);
    size_t remaining = yyjson_mut_get_len(value);
    if (fputc('"', out) == EOF)
      return false;
    while (remaining) {
      size_t count = remaining < 4096 ? remaining : 4096;
      // Keep a UTF-8 code point together across serialization chunks.
      while (count < remaining && count &&
             ((unsigned char)data[count] & 0xc0) == 0x80)
        --count;
      if (!count)
        return false;
      yyjson_mut_val part = {0};
      yyjson_mut_set_strn(&part, data, count);
      size_t size = 0;
      char *bytes =
          yyjson_mut_val_write_opts(&part, 0, allocator, &size, nullptr);
      if (!bytes)
        return false;
      bool ok = fwrite(bytes + 1, 1, size - 2, out) == size - 2;
      free(bytes);
      if (!ok)
        return false;
      data += count;
      remaining -= count;
    }
    return fputc('"', out) != EOF;
  }
  size_t size = 0;
  char *bytes = yyjson_mut_val_write_opts(value, 0, allocator, &size, nullptr);
  if (!bytes)
    return false;
  bool ok = fwrite(bytes, 1, size, out) == size;
  free(bytes);
  return ok;
}

int provenance_write(FILE *out, const TlsfSpec *spec, const ParamDecl *params,
                     uint16_t param_count, const DefDecl *defs,
                     uint16_t def_count, const char source_sha256[65]) {
  const WidthSource width_source = {.arena = spec->arena,
                                    .params = params,
                                    .param_count = param_count,
                                    .defs = defs,
                                    .def_count = def_count};
  bool duplicate_signals = false;
  for (uint32_t i = 0; i < spec->input_count + spec->output_count; i++) {
    const SignalDecl *left = i < spec->input_count
                                 ? &spec->inputs[i]
                                 : &spec->outputs[i - spec->input_count];
    for (uint32_t j = 0; j < i; j++) {
      if (!arena_check_budget(spec->arena, 0))
        return -1;
      const SignalDecl *right = j < spec->input_count
                                    ? &spec->inputs[j]
                                    : &spec->outputs[j - spec->input_count];
      if (strcmp(left->name, right->name) == 0)
        duplicate_signals = true;
    }
  }
  yyjson_alc allocator = {.malloc = provenance_malloc,
                          .realloc = provenance_realloc,
                          .free = provenance_free,
                          .ctx = spec->arena};
  JsonBuilder builder =
      spec->arena->cancelled
          ? (JsonBuilder){.doc = yyjson_mut_doc_new(&allocator)}
          : jb_new();
  builder.failed |= !builder.doc;
  yyjson_mut_val *root = jb_obj(&builder);
  JB_STR(&builder, root, "schema", "tlsf-tools.frontend-provenance.v1");
  JB_UINT(&builder, root, "format_version", 1);
  JB_STR(&builder, root, "source_sha256", source_sha256);
  yyjson_mut_val *parameters = jb_arr(&builder);
  for (uint16_t i = 0; i < param_count; i++) {
    yyjson_mut_val *row = jb_obj(&builder);
    jb_push(&builder, parameters, row);
    JB_UINT(&builder, row, "id", (unsigned)i + 1);
    JB_STR(&builder, row, "name", params[i].name);
    JB_SINT(&builder, row, "value", params[i].value);
  }
  jb_put(&builder, root, "parameters", parameters);
  yyjson_mut_val *signals = jb_arr(&builder);
  for (uint32_t i = 0; i < spec->input_count && !builder.failed; i++)
    emit_signal(&builder, signals, &spec->inputs[i], false, &width_source);
  for (uint32_t i = 0; i < spec->output_count && !builder.failed; i++)
    emit_signal(&builder, signals, &spec->outputs[i], true, &width_source);
  jb_put(&builder, root, "signals", signals);
  yyjson_mut_val *conjuncts = jb_arr(&builder);
  ConjunctWriter writer = {
      .builder = &builder, .conjuncts = conjuncts, .spec = spec};
  const struct {
    const char *name;
    const FormulaList *list;
  } blocks[] = {
      {"INITIALLY", &spec->initially}, {"PRESET", &spec->preset},
      {"REQUIRE", &spec->require},     {"ASSERT", &spec->assert_},
      {"ASSUME", &spec->assume},       {"GUARANTEE", &spec->guarantee}};
  for (size_t k = 0; k < sizeof blocks / sizeof *blocks; k++) {
    writer.block = blocks[k].name;
    for (uint32_t i = 0;
         i < blocks[k].list->count && !writer.failed && !builder.failed; i++) {
      writer.ordinal = i + 1;
      writer.generated_position = 0;
      emit_conjunct(&writer, blocks[k].list->formulas[i], false);
    }
  }
  jb_put(&builder, root, "conjuncts", conjuncts);
  JB_BOOL(&builder, root, "ambiguous",
          spec->provenance_ambiguous || writer.unresolved || duplicate_signals);
  builder.failed |= writer.failed || arena_failed(spec->arena);
  if (!spec->arena->cancelled)
    return jb_write(&builder, root, out) ? 0 : -1;
  bool ok = !builder.failed && provenance_json(out, root, &allocator) &&
            fputc('\n', out) != EOF;
  yyjson_mut_doc_free(builder.doc);
  return ok ? 0 : -1;
}
