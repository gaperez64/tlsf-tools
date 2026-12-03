#include "tlsf/print_tlsf.h"
#include "spec_internal.h"
#include "arena_budget.h"
#include "work_stack.h"

#include <assert.h>

// ---------------------------------------------------------------------------
// Internal: formula printer in TLSF syntax
// (identical operators to ltlxba except TLSF uses ! not !, same symbols)
// ---------------------------------------------------------------------------

// True when `n` prints inside its own parentheses or braces, or as a keyword.
static bool prints_enclosed(const Node *n) {
  switch (n->kind) {
  case NODE_TRUE:
  case NODE_FALSE:
  case NODE_AND:
  case NODE_OR:
  case NODE_IMPL:
  case NODE_EQUIV:
  case NODE_U:
  case NODE_R:
  case NODE_W:
  case NODE_INT_ADD:
  case NODE_INT_SUB:
  case NODE_INT_MUL:
  case NODE_INT_DIV:
  case NODE_INT_MOD:
  case NODE_INT_NEG:
  case NODE_CMP_EQ:
  case NODE_CMP_NE:
  case NODE_CMP_LT:
  case NODE_CMP_LE:
  case NODE_CMP_GT:
  case NODE_CMP_GE:
  case NODE_IN:
  case NODE_MATCH:
  case NODE_SET:
  case NODE_SET_ENUM:
  case NODE_SET_UNION:
  case NODE_SET_INTER:
  case NODE_SET_DIFF:
  case NODE_ITE:
    return true;
  default:
    return false;
  }
}

static bool big_operator(NodeKind kind) {
  return kind >= NODE_FORALL && kind <= NODE_SET_BIG_INTER;
}

// A case chain has no separator in TLSF. Group an exposed guard or value
// so an adjacent identifier, minus or reduction cannot extend it.
static bool print_tree(FILE *out, const Node *root, Arena *arena, bool cases) {
  typedef struct {
    const Node *node;
    unsigned step;
    bool wrap, cases;
  } Frame;
  WORK_STACK(Frame, parents);
  Frame next = {.node = root, .cases = cases};
  bool ok = true;
  static const char *const infix[NODE_KIND_COUNT] = {
      [NODE_AND] = " && ",        [NODE_OR] = " || ",
      [NODE_IMPL] = " -> ",       [NODE_EQUIV] = " <-> ",
      [NODE_U] = " U ",           [NODE_R] = " R ",
      [NODE_W] = " W ",           [NODE_INT_ADD] = " + ",
      [NODE_INT_SUB] = " - ",     [NODE_INT_MUL] = " * ",
      [NODE_INT_DIV] = " / ",     [NODE_INT_MOD] = " % ",
      [NODE_CMP_EQ] = " == ",     [NODE_CMP_NE] = " != ",
      [NODE_CMP_LT] = " < ",      [NODE_CMP_LE] = " <= ",
      [NODE_CMP_GT] = " > ",      [NODE_CMP_GE] = " >= ",
      [NODE_SET_UNION] = " (+) ", [NODE_SET_INTER] = " (*) ",
      [NODE_SET_DIFF] = " (-) ",  [NODE_IN] = " IN ",
      [NODE_MATCH] = " ~ ",
  };
  static const char *const prefix[NODE_KIND_COUNT] = {
      [NODE_NOT] = "!(",          [NODE_X] = "X (",
      [NODE_X_STRONG] = "X[!] (", [NODE_F] = "F (",
      [NODE_G] = "G (",           [NODE_INT_NEG] = "(- ",
      [NODE_SET_SIZE] = "SIZE (", [NODE_SET_MIN] = "MIN (",
      [NODE_SET_MAX] = "MAX (",
  };
  for (;;) {
    if (!WORK_PUSH(parents, arena, next)) {
      ok = false;
      break;
    }
  resume:
    if (arena && arena->cancelled &&
        (!arena_check_budget(arena, 0) || ferror(out))) {
      ok = false;
      break;
    }
    Frame *f = &WORK_TOP(parents);
    const Node *n = f->node;
    if ((unsigned)n->kind >= NODE_KIND_COUNT) {
      assert(false && "unexpected TLSF syntax");
      ok = false;
      break;
    }
    unsigned step = f->step++;
    if (!step && f->wrap)
      fputc('(', out);
#define CHILD(expr, wrap_)                                                     \
  do {                                                                         \
    next = (Frame){.node = (expr), .wrap = (wrap_)};                           \
    goto descend;                                                              \
  } while (0)
    if (f->cases) {
      if (n->kind == NODE_ITE) {
        if (!step)
          CHILD(n->if_cond, !prints_enclosed(n->if_cond));
        if (step == 1) {
          fputs(" : ", out);
          CHILD(n->if_then, !prints_enclosed(n->if_then));
        }
        f->node = n->if_else;
        if (f->node->kind == NODE_ITE) {
          fputs("  ", out);
          f->step = 0;
          goto resume;
        }
        if (f->node->kind != NODE_FALSE) {
          fputs("  otherwise : ", out);
          CHILD(f->node, !prints_enclosed(f->node));
        }
      }
    } else if (infix[n->kind]) {
      if (!step) {
        fputc('(', out);
        CHILD(n->lhs, big_operator(n->lhs->kind));
      }
      if (step == 1) {
        fputs(infix[n->kind], out);
        CHILD(n->rhs, false);
      }
      fputc(')', out);
    } else if (prefix[n->kind]) {
      if (!step) {
        fputs(prefix[n->kind], out);
        CHILD(n->arg, false);
      }
      fputc(')', out);
    } else
      switch (n->kind) {
      case NODE_TRUE:
        fputs("true", out);
        break;
      case NODE_FALSE:
        fputs("false", out);
        break;
      case NODE_AP:
      case NODE_INT_VAR:
        fputs(n->name, out);
        break;
      case NODE_INT:
        fprintf(out, "%lld", (long long)n->ival);
        break;
      case NODE_SIZEOF:
        fprintf(out, "SIZEOF %s", n->sizeof_name);
        break;
      case NODE_BUS_INDEX:
        if (!step) {
          fprintf(out, "%s[", n->bus_name);
          CHILD(n->bus_index, false);
        }
        fputc(']', out);
        break;
      case NODE_M:
        if (!step) {
          fputs("!((!(", out);
          CHILD(n->lhs, false);
        }
        if (step == 1) {
          fputs(")) W (!(", out);
          CHILD(n->rhs, false);
        }
        fputs(")))", out);
        break;
      case NODE_SET:
      case NODE_SET_ENUM:
      case NODE_DEF_CALL: {
        bool call = n->kind == NODE_DEF_CALL;
        if (!step) {
          if (call)
            fprintf(out, "%s(", n->callee);
          else
            fputc('{', out);
        }
        if (step < (call ? n->call_argc : n->set_size)) {
          if (step)
            fputs(step == 2 && n->kind == NODE_SET_ENUM ? " .. " : ", ", out);
          CHILD(call ? n->call_args[step] : n->set_elems[step], false);
        }
        fputc(call ? ')' : '}', out);
        break;
      }
      case NODE_FORALL:
      case NODE_EXISTS:
      case NODE_SUM:
      case NODE_PRODUCT:
      case NODE_SET_BIG_UNION:
      case NODE_SET_BIG_INTER: {
        static const char *const ops[] = {"&&", "||", "+", "*", "(+)", "(*)"};
        if (!step) {
          fprintf(out, "%s[", ops[n->kind - NODE_FORALL]);
          if (n->qset) {
            fprintf(out, "%s IN ", n->qvar);
            ++f->step;
            CHILD(n->qset, false);
          }
          CHILD(n->qlo, big_operator(n->qlo->kind));
        }
        if (step == 1) {
          fprintf(out, " %s %s %s ", n->qlo_strict ? "<" : "<=", n->qvar,
                  n->qhi_strict ? "<" : "<=");
          CHILD(n->qhi, false);
        }
        if (step == 2) {
          fputs("] ", out);
          CHILD(n->qbody, false);
        }
        break;
      }
      case NODE_ITE:
        if (!step) {
          fputc('(', out);
          next = (Frame){.node = n, .cases = true};
          goto descend;
        }
        fputc(')', out);
        break;
      case NODE_NEXT_N:
      case NODE_G_RANGE:
      case NODE_F_RANGE:
        if (!step) {
          fprintf(out, "%c[%s",
                  n->kind == NODE_NEXT_N    ? 'X'
                  : n->kind == NODE_G_RANGE ? 'G'
                                            : 'F',
                  n->bounded.strong ? "!" : "");
          if (n->kind == NODE_NEXT_N) {
            ++f->step;
            CHILD(n->lhs, false);
          }
          CHILD(n->qlo, false);
        }
        if (step == 1) {
          fputc(':', out);
          CHILD(n->qhi, false);
        }
        if (step == 2) {
          fputs("] (", out);
          CHILD(n->kind == NODE_NEXT_N ? n->rhs : n->qbody, false);
        }
        fputc(')', out);
        break;
      default:
        assert(false && "unexpected TLSF syntax");
        break;
      }
    if (f->wrap)
      fputc(')', out);
    if (!--parents.count)
      break;
    goto resume;
  descend:;
  }
#undef CHILD
  if (!arena)
    WORK_FREE(parents);
  return ok && !ferror(out);
}

bool print_tlsf_formula(FILE *out, const Node *formula) {
  return print_tree(out, formula, nullptr, false);
}

bool print_tlsf_formula_checked(FILE *out, const Node *formula, Arena *arena) {
  return print_tree(out, formula, arena, false);
}

// True when `sd` is re-emitted as `TYPE name;`: its enum type is still
// declared, which holds only before expand() empties the GLOBAL tables.
static bool prints_enum_type(const TlsfSpec *spec, const SignalDecl *sd,
                             bool include_global) {
  return include_global && sd->is_bus && sd->enum_type &&
         spec_find_enum_type(spec, sd->enum_type);
}

// Print one INPUTS/OUTPUTS subsection.  A bus prints its declared range; when
// the bounds are parametric expressions (non-expanded re-emission) those are
// printed faithfully, otherwise the resolved integer bounds are used.
static bool print_signal_list(FILE *out, const char *subsection,
                              const TlsfSpec *spec, const SignalDecl *sigs,
                              uint32_t count, bool include_global) {
  fprintf(out, "  %s {\n", subsection);
  for (uint32_t i = 0; i < count; i++) {
    const SignalDecl *sd = &sigs[i];
    if (prints_enum_type(spec, sd, include_global)) {
      fprintf(out, "    %s %s;\n", sd->enum_type, sd->name);
      continue;
    }
    if (!sd->is_bus) {
      fprintf(out, "    %s;\n", sd->name);
      continue;
    }
    fprintf(out, "    %s[", sd->name);
    if (sd->bus_lo_expr) {
      if (!print_tree(out, sd->bus_lo_expr, spec->arena, false))
        return false;
    } else
      fprintf(out, "%u", sd->bus_lo);
    fprintf(out, "..");
    if (sd->bus_hi_expr) {
      if (!print_tree(out, sd->bus_hi_expr, spec->arena, false))
        return false;
    } else
      fprintf(out, "%u", sd->bus_hi);
    fprintf(out, "];\n");
  }
  return fprintf(out, "  }\n\n") >= 0;
}

// The validity formula of a signal printed as `TYPE name;`: re-parsing the
// declaration adds it again.
static bool is_implicit_formula(const TlsfSpec *spec, const Node *formula,
                                bool include_global) {
  if (!include_global || spec->enum_type_count == 0)
    return false;
  const SignalDecl *lists[] = {spec->inputs, spec->outputs};
  uint32_t counts[] = {spec->input_count, spec->output_count};
  for (unsigned k = 0; k < 2; k++)
    for (uint32_t i = 0; i < counts[k]; i++)
      if (lists[k][i].enum_validity == formula &&
          prints_enum_type(spec, &lists[k][i], include_global))
        return true;
  return false;
}

static bool print_formula_list(FILE *out, const TlsfSpec *spec,
                               const FormulaList *list, const char *subsection,
                               bool include_global) {
  uint32_t shown = 0;
  for (uint32_t i = 0; i < list->count; i++)
    shown += !is_implicit_formula(spec, list->formulas[i], include_global);
  if (shown == 0)
    return true;
  fprintf(out, "    %s {\n", subsection);
  for (uint32_t i = 0; i < list->count; i++) {
    if (is_implicit_formula(spec, list->formulas[i], include_global))
      continue;
    fprintf(out, "      ");
    if (!print_tree(out, list->formulas[i], spec->arena, false))
      return false;
    fprintf(out, ";\n");
  }
  return fprintf(out, "    }\n\n") >= 0;
}

// ---------------------------------------------------------------------------
// Semantics / target string helpers
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// GLOBAL section (parameters + definitions), preserved when re-emitting a
// non-expanded spec (e.g. for plain parameter substitution).
// ---------------------------------------------------------------------------

static bool print_global(FILE *out, const TlsfSpec *spec) {
  if (spec->param_count == 0 && spec->def_count == 0 &&
      spec->enum_type_count == 0)
    return true;

  fprintf(out, "GLOBAL {\n\n");

  if (spec->param_count > 0) {
    fprintf(out, "  PARAMETERS {\n");
    for (uint16_t i = 0; i < spec->param_count; i++) {
      const ParamDecl *p = &spec->params[i];
      // `value` holds the default initially and any --param override applied
      // before printing; emit it when the parameter is bound to a value.
      if (p->has_default)
        fprintf(out, "    %s = %lld;\n", p->name, (long long)p->value);
      else
        fprintf(out, "    %s;\n", p->name);
    }
    fprintf(out, "  }\n\n");
  }

  if (spec->def_count > 0 || spec->enum_type_count > 0) {
    fprintf(out, "  DEFINITIONS {\n");
    for (uint16_t i = 0; i < spec->enum_type_count; i++) {
      const EnumType *t = &spec->enum_types[i];
      fprintf(out, "    enum %s =", t->name);
      for (uint16_t j = 0; j < t->label_count; j++) {
        const EnumLabel *l = &spec->enum_labels[t->label_start + j];
        fprintf(out, "\n      %s: %s", l->name, l->bits);
      }
      fprintf(out, ";\n");
    }
    for (uint16_t i = 0; i < spec->def_count; i++) {
      const DefDecl *d = &spec->defs[i];
      fprintf(out, "    %s", d->name);
      if (d->param_count > 0) {
        fprintf(out, "(");
        for (uint16_t j = 0; j < d->param_count; j++) {
          if (j > 0)
            fprintf(out, ", ");
          fprintf(out, "%s", d->params[j]);
        }
        fprintf(out, ")");
      }
      fprintf(out, " = ");
      if (!print_tree(out, d->body, spec->arena, d->body->kind == NODE_ITE))
        return false;
      fprintf(out, ";\n");
    }
    fprintf(out, "  }\n\n");
  }

  return fprintf(out, "}\n\n") >= 0;
}

bool print_tlsf(FILE *out, const TlsfSpec *spec, bool include_global) {
  // ---- INFO block ----
  fprintf(out, "INFO {\n");

  if (spec->info.title)
    fprintf(out, "  TITLE:       \"%s\";\n", spec->info.title);
  if (spec->info.description)
    fprintf(out, "  DESCRIPTION: \"%s\";\n", spec->info.description);

  fprintf(out, "  SEMANTICS:   %s;\n",
          spec_semantics_name(spec->info.semantics));
  fprintf(out, "  TARGET:      %s;\n", spec_target_name(spec->info.target));

  if (spec->info.tag_count > 0) {
    fprintf(out, "  TAGS:        ");
    for (uint16_t i = 0; i < spec->info.tag_count; i++) {
      if (i > 0)
        fprintf(out, ", ");
      fprintf(out, "\"%s\"", spec->info.tags[i]);
    }
    fprintf(out, ";\n");
  }

  fprintf(out, "}\n\n");

  // ---- GLOBAL block (optional) ----
  if (include_global && !print_global(out, spec))
    return false;

  // ---- MAIN block ----
  fprintf(out, "MAIN {\n\n");

  if (!print_signal_list(out, "INPUTS", spec, spec->inputs, spec->input_count,
                         include_global) ||
      !print_signal_list(out, "OUTPUTS", spec, spec->outputs,
                         spec->output_count, include_global))
    return false;

  if (!print_formula_list(out, spec, &spec->initially, "INITIALLY",
                          include_global) ||
      !print_formula_list(out, spec, &spec->preset, "PRESET", include_global) ||
      !print_formula_list(out, spec, &spec->require, "REQUIRE",
                          include_global) ||
      !print_formula_list(out, spec, &spec->assert_, "ASSERT",
                          include_global) ||
      !print_formula_list(out, spec, &spec->assume, "ASSUME", include_global) ||
      !print_formula_list(out, spec, &spec->guarantee, "GUARANTEE",
                          include_global))
    return false;

  return fputs("}\n", out) >= 0 && !ferror(out);
}
