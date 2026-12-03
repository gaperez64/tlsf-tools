#include "expand_check.h"
#include "arena_budget.h"
#include "node_pool.h"
#include "work_stack.h"
#include "diagnostic.h"
#include <string.h>

const char *expand_signal_name(const TlsfSpec *spec, const char *bus,
                               int64_t index) {
  int length = snprintf(nullptr, 0, "%s_%lld", bus, (long long)index);
  if (length < 0)
    return nullptr;
  char *name = ARENA_ALLOC_N(spec->arena, char, (size_t)length + 1);
  if (!name)
    return nullptr;
  snprintf(name, (size_t)length + 1, "%s_%lld", bus, (long long)index);
  return intern(spec->intern, name);
}

// TLSF v1.1 §§4.1–4.3, 4.6–4.7: resolve names in their declaration's
// lexical environment, before evaluating guards or enumerating domains.
// Function signatures are instantiated at each application (arguments have no
// declared types), including recursive applications (§4.6).
enum {
  T_NUM = 1,
  T_BOOL = 2,
  T_SIGNAL = 4,
  T_LTL = 8,
  T_BUS = 16,
  T_SET = 32,
  T_FORMULA = T_BOOL | T_SIGNAL | T_LTL,
  T_ANY = T_NUM | T_FORMULA | T_BUS | T_SET,
};

typedef struct Type {
  unsigned mask;
  struct Type *element, *link;
  struct Type *logical_left, *logical_right;
  bool checking_boolean, instance;
} Type;

typedef struct Scope {
  const char *name;
  Type *type;
  const struct Scope *parent;
} Scope;

typedef struct Signature {
  const DefDecl *def;
  Type **args, *result;
} Signature;

typedef struct Application {
  const Signature *signature;
  Type **args, *result;
  struct Application *next;
} Application;

typedef struct Check {
  const TlsfSpec *spec;
  Arena *arena;
  Signature *signatures;
  Application *applications;
  size_t revision;
  bool ok;
  bool resolved_widths;
} Check;

static Type *type_new(Check *c, unsigned mask) {
  if (!c->ok || c->arena->failed)
    return nullptr;
  Type *t = ARENA_ALLOC(c->arena, Type);
  if (t)
    // §4.3: boolean expressions and signals can also be used as LTL. Keep
    // that embedding available in every independently instantiated call.
    // A boolean-only use still narrows this mask (and logical operands) in
    // need.
    t->mask = mask == T_BOOL || mask == T_SIGNAL ? mask | T_LTL : mask;
  else
    c->ok = false;
  return t;
}

static Type *root(Type *t) {
  while (t && t->link)
    t = t->link;
  return t;
}

static bool type_error(Check *c, const char *detail, const char *name) {
  fprintf(tlsf_diagnostic_stream(), "expand: typing: %s%s%s\n", detail,
          name ? ": " : "", name ? name : "");
  c->ok = false;
  return false;
}

static bool need(Check *c, Type *t, unsigned mask, const char *detail) {
  typedef struct {
    Type *type;
    bool leave;
  } Constraint;
  WORK_STACK(Constraint, pending);
  for (;;) {
    t = root(t);
    if (!c->ok || !t)
      return false;
    if (!(t->mask & mask))
      return type_error(c, detail, nullptr);
    if (t->mask != (t->mask & mask) && !t->instance)
      c->revision++;
    t->mask &= mask;
    if (t->mask == T_BOOL && !t->checking_boolean &&
        (t->logical_left || t->logical_right)) {
      mask = T_BOOL;
      t->checking_boolean = true;
      if (!WORK_PUSH(pending, c->arena, (Constraint){t, true}) ||
          (t->logical_right &&
           !WORK_PUSH(pending, c->arena,
                      (Constraint){t->logical_right, false})) ||
          (t->logical_left &&
           !WORK_PUSH(pending, c->arena, (Constraint){t->logical_left, false})))
        return false;
    }
    while (pending.count && WORK_TOP(pending).leave)
      WORK_POP(pending).type->checking_boolean = false;
    if (!pending.count)
      return true;
    t = WORK_POP(pending).type;
  }
}

// Logical dependencies may share or cycle. Mark before visiting children.
static void retain(Check *c, Type *t) {
  WORK_STACK(Type *, pending);
  for (;;) {
    t = root(t);
    if (t && t->instance) {
      t->instance = false;
      if ((t->logical_right &&
           !WORK_PUSH(pending, c->arena, t->logical_right)) ||
          (t->logical_left && !WORK_PUSH(pending, c->arena, t->logical_left)))
        return;
      t = t->element;
      continue;
    }
    if (!pending.count)
      return;
    t = WORK_POP(pending);
  }
}

static bool unify(Check *c, Type *a, Type *b) {
  typedef struct {
    Type *left, *right;
  } Pair;
  WORK_STACK(Pair, parents);
  for (;;) {
    a = root(a);
    b = root(b);
    if (!c->ok || !a || !b)
      return false;
    if (a == b)
      goto finished;
    // Keep persistent roots stable when applying a fresh signature instance.
    if (a->instance && !b->instance) {
      Type *swap = a;
      a = b;
      b = swap;
    }
    unsigned mask = a->mask & b->mask;
    if (!mask)
      return type_error(c, "incompatible expression categories", nullptr);
    if (!a->instance &&
        (!b->instance || a->mask != mask || (!a->element && b->element) ||
         (!a->logical_left && !a->logical_right &&
          (b->logical_left || b->logical_right))))
      c->revision++;
    a->mask = mask;
    if (mask == T_BOOL && (!need(c, a, T_BOOL, "guard must be boolean") ||
                           !need(c, b, T_BOOL, "guard must be boolean")))
      return false;
    if (a->element && b->element) {
      if (!WORK_PUSH(parents, c->arena, (Pair){a, b}))
        return false;
      a = a->element;
      b = b->element;
      continue;
    }
  merge:
    if (!a->element)
      a->element = b->element;
    if (!a->logical_left && !a->logical_right) {
      a->logical_left = b->logical_left;
      a->logical_right = b->logical_right;
    }
    // Reject recursive set types, e.g. a function required to return both x
    // and {x}. All actual TLSF set types are finite (§4.3).
    for (Type *e = a->element; e; e = root(e)->element)
      if (root(e) == b || root(e) == a)
        return type_error(c, "recursive set type", nullptr);
    if (!a->instance) {
      retain(c, a->element);
      retain(c, a->logical_left);
      retain(c, a->logical_right);
    }
    b->link = a;
  finished:
    if (!parents.count)
      return !c->arena->failed;
    Pair pair = WORK_POP(parents);
    a = pair.left;
    b = pair.right;
    goto merge;
  }
}

static Type *element(Check *c, Type *set) {
  if (!need(c, set, T_SET, "expected a set"))
    return nullptr;
  set = root(set);
  if (!set->element)
    set->element = type_new(c, T_ANY);
  return set->element;
}

static Type *logical(Check *c, Type *a, Type *b) {
  a = root(a);
  b = root(b);
  if (!c->ok || !a)
    return nullptr;
  unsigned mask = !(a->mask & T_BOOL) || (b && !(b->mask & T_BOOL)) ? T_LTL
                  : a->mask == T_BOOL && (!b || b->mask == T_BOOL)
                      ? T_BOOL
                      : T_BOOL | T_LTL;
  Type *t = type_new(c, mask);
  if (t) {
    t->logical_left = a;
    t->logical_right = b;
  }
  return t;
}

// Boolean expressions and signals embed into LTL (§4.3). This join is for
// expression results (set elements/guard branches), not identifier rebinding.
static Type *join(Check *c, Type *a, Type *b) {
  Type *result, **slot = &result;
  for (;;) {
    a = root(a);
    b = root(b);
    if (!c->ok || !a || !b)
      return nullptr;
    if (a->mask == T_SET && b->mask == T_SET) {
      *slot = type_new(c, T_SET);
      if (!*slot)
        return nullptr;
      slot = &(*slot)->element;
      b = element(c, b);
      a = element(c, a);
      continue;
    }
    if (!((a->mask | b->mask) & ~(unsigned)T_FORMULA))
      *slot = logical(c, a, b);
    else
      *slot = unify(c, a, b) ? a : nullptr;
    return result;
  }
}

static const SignalDecl *signal(const TlsfSpec *s, const char *name) {
  for (uint32_t i = 0; i < s->input_count; i++)
    if (s->inputs[i].name == name)
      return &s->inputs[i];
  for (uint32_t i = 0; i < s->output_count; i++)
    if (s->outputs[i].name == name)
      return &s->outputs[i];
  return nullptr;
}

static bool declared(const TlsfSpec *s, const char *name) {
  if (signal(s, name) || spec_find_enum_label(s, name))
    return true;
  for (uint16_t i = 0; i < s->enum_type_count; i++)
    if (s->enum_types[i].name == name)
      return true;
  for (uint16_t i = 0; i < s->param_count; i++)
    if (s->params[i].name == name)
      return true;
  for (uint16_t i = 0; i < s->def_count; i++)
    if (s->defs[i].name == name)
      return true;
  return false;
}

static bool fresh(Check *c, const char *name) {
  return !declared(c->spec, name) ||
         type_error(c, "binding collides with a declared identifier", name);
}

static Type *local(const Scope *scope, const char *name) {
  for (; scope; scope = scope->parent)
    if (scope->name == name)
      return scope->type;
  return nullptr;
}

// Exact §4.4 value knowledge only: follow a nullary alias's lexical GLOBAL
// environment. Never derive widths from category unification, domains or a
// shadowed name. Computed/selected bus values are checked during expansion.
static const SignalDecl *static_bus(const Check *c, const Node *n,
                                    const Scope *scope) {
  // Every alias step follows a nullary definition. One more than the
  // declaration count would revisit a definition.
  for (unsigned i = 0; i <= c->spec->def_count; ++i) {
    if (!n || n->kind != NODE_AP || local(scope, n->name))
      return nullptr;
    const SignalDecl *sig = signal(c->spec, n->name);
    if (sig)
      return sig->is_bus ? sig : nullptr;
    const Node *body = nullptr;
    for (uint16_t j = 0; j < c->spec->def_count; ++j) {
      const DefDecl *d = &c->spec->defs[j];
      if (d->name == n->name && !d->param_count) {
        body = d->body;
        break;
      }
    }
    n = body;
    scope = nullptr;
  }
  return nullptr;
}

// Calls constrain a fresh copy of the declaration's type graph. Never unify
// a recursive actual with the caller's formal: f(x) -> f({x}) need not imply
// type(x) = Set(type(x)). Result/argument sharing is preserved within a copy.
static Type *application(Check *c, const DefDecl *d, Type **args) {
  if (!c->ok)
    return nullptr;
  const Signature *signature = &c->signatures[d - c->spec->defs];
  if (!d->param_count)
    return signature->result;
  Application *call = ARENA_ALLOC(c->arena, Application);
  if (!call) {
    c->ok = false;
    return nullptr;
  }
  *call = (Application){signature, args, type_new(c, T_ANY), c->applications};
  c->applications = call;
  return call->result;
}

static Type *copy_type(Check *c, Type *source, NodeMemo *copies) {
  typedef struct {
    Type *source;
    Type **slot;
  } Edge;
  WORK_STACK(Edge, pending);
  Type *result = nullptr;
  Edge edge = {source, &result};
  for (;;) {
    Type *src = root(edge.source);
    if (src) {
      Type *t = (Type *)node_memo_get(copies, (uintptr_t)src);
      if (!t) {
        t = type_new(c, src->mask);
        if (!t)
          return nullptr;
        t->instance = true;
        t->mask = src->mask;
        node_memo_put(c->arena, copies, (uintptr_t)src, (uintptr_t)t);
        if (arena_failed(c->arena) ||
            (src->logical_right &&
             !WORK_PUSH(pending, c->arena,
                        (Edge){src->logical_right, &t->logical_right})) ||
            (src->logical_left &&
             !WORK_PUSH(pending, c->arena,
                        (Edge){src->logical_left, &t->logical_left})) ||
            (src->element &&
             !WORK_PUSH(pending, c->arena, (Edge){src->element, &t->element})))
          return nullptr;
      }
      *edge.slot = t;
    }
    if (!pending.count)
      return result;
    edge = WORK_POP(pending);
  }
}

static bool solve_applications(Check *c) {
  // Recursive schemes can acquire constraints through other calls/branches.
  // Reinstantiate until stable; match expansion's 2000-level termination
  // guard instead of assuming that arbitrary polymorphic recursion terminates.
  for (unsigned iteration = 0; iteration <= 2000 && c->ok; iteration++) {
    if (arena_failed(c->arena))
      return false;
    size_t before = c->revision;
    for (Application *call = c->applications; call && c->ok;
         call = call->next) {
      NodeMemo copies = {0};
      const Signature *s = call->signature;
      // Copy the whole scheme before unifying: actuals may occur in a recursive
      // declaration's own graph, and must not affect this copy halfway through.
      Type **args = ARENA_ALLOC_N(c->arena, Type *, s->def->param_count);
      if (!args)
        return false;
      for (uint16_t i = 0; i < s->def->param_count; i++)
        args[i] = copy_type(c, s->args[i], &copies);
      Type *result = copy_type(c, s->result, &copies);
      node_memo_free(&copies);
      if (arena_failed(c->arena))
        return false;
      for (uint16_t i = 0; i < s->def->param_count && c->ok; i++)
        unify(c, args[i], call->args[i]);
      unify(c, result, call->result);
    }
    if (before == c->revision)
      return c->ok;
  }
  return c->ok ? type_error(c, "type inference recursion too deep", nullptr)
               : false;
}

static Type *identifier(Check *c, const char *name, const Scope *scope) {
  Type *t = local(scope, name);
  if (t)
    return t;
  const TlsfSpec *s = c->spec;
  const SignalDecl *sig = signal(s, name);
  if (sig)
    return type_new(c, sig->is_bus ? T_BUS : T_SIGNAL);
  for (uint16_t i = 0; i < s->param_count; i++)
    if (s->params[i].name == name)
      return type_new(c, T_NUM);
  for (uint16_t i = 0; i < s->def_count; i++)
    if (s->defs[i].name == name && !s->defs[i].param_count)
      return application(c, &s->defs[i], nullptr);
  if (declared(s, name)) {
    type_error(c,
               "enum labels are only allowed in bus comparisons; "
               "types/functions are not values",
               name);
    return nullptr;
  }
  fprintf(tlsf_diagnostic_stream(),
          "expand: scoping: free identifier '%s' is not bound lexically\n",
          name);
  c->ok = false;
  return nullptr;
}

static bool pattern_scope(Check *c, const Node *n, const Scope **scope,
                          const Scope *outer) {
  WORK_STACK(const Node *, pending);
  for (;;) {
    if (!n || !c->ok)
      return false;
    if (n->kind == NODE_AP) {
      if (!strcmp(n->name, "_"))
        goto done;
      if (!fresh(c, n->name))
        return false;
      if (local(outer, n->name))
        return type_error(c, "pattern identifier is not fresh", n->name);
      // Repeated pattern identifiers retain the existing syntactic match rule.
      if (local(*scope, n->name))
        goto done;
      Scope *entry = ARENA_ALLOC(c->arena, Scope);
      if (!entry) {
        c->ok = false;
        return false;
      }
      *entry = (Scope){n->name, type_new(c, T_FORMULA), *scope};
      *scope = entry;
      goto done;
    }
    switch (n->kind) {
    case NODE_TRUE:
    case NODE_FALSE:
      goto done;
    case NODE_NOT:
    case NODE_X:
    case NODE_X_STRONG:
    case NODE_F:
    case NODE_G:
      n = n->arg;
      continue;
    case NODE_AND:
    case NODE_OR:
    case NODE_IMPL:
    case NODE_EQUIV:
    case NODE_U:
    case NODE_R:
    case NODE_W:
    case NODE_M:
      if (!WORK_PUSH(pending, c->arena, n->rhs))
        return false;
      n = n->lhs;
      continue;
    default:
      return type_error(c, "invalid pattern or non-fresh pattern identifier",
                        nullptr);
    }
  done:
    if (!pending.count || !c->ok)
      return c->ok;
    n = WORK_POP(pending);
  }
}

typedef struct {
  const Node *node;
  const Scope *scope;
  unsigned step;
  Type *left;
  Type **args;
  const DefDecl *def;
} InferFrame;

static Type *infer(Check *c, const Node *node, const Scope *scope) {
  WORK_STACK(InferFrame, stack);
  Type *value = nullptr;
  InferFrame next = {.node = node, .scope = scope};
  // Every child returns in value. Keep the active lexical scope on its frame.
  for (;;) {
    if (!WORK_PUSH(stack, c->arena, next))
      return nullptr;
  resume:
    if (!c->ok || c->arena->failed)
      return nullptr;
    InferFrame *f = &WORK_TOP(stack);
    const Node *n = f->node;
    if (!n)
      return nullptr;
    unsigned step = f->step++;
    scope = f->scope;
#define VISIT_IN(child, env)                                                   \
  do {                                                                         \
    next = (InferFrame){.node = (child), .scope = (env)};                      \
    goto descend;                                                              \
  } while (0)
#define VISIT(child) VISIT_IN(n->child, scope)
    switch (n->kind) {
    case NODE_TRUE:
    case NODE_FALSE:
      value = type_new(c, T_BOOL);
      break;
    case NODE_INT:
      value = type_new(c, T_NUM);
      break;
    case NODE_AP:
    case NODE_INT_VAR:
      value = identifier(c, n->name, scope);
      break;
    case NODE_SIZEOF:
      need(c, identifier(c, n->sizeof_name, scope), T_BUS,
           "SIZEOF requires a bus identifier");
      value = type_new(c, T_NUM);
      break;
    case NODE_BUS_INDEX:
      if (!step) {
        need(c, identifier(c, n->bus_name, scope), T_BUS,
             "indexed identifier is not a bus");
        VISIT(bus_index);
      }
      need(c, value, T_NUM, "bus index must be numeric");
      value = type_new(c, T_SIGNAL);
      break;
    case NODE_DEF_CALL:
      if (!step) {
        if (local(scope, n->callee)) {
          type_error(c, "local argument is not callable", n->callee);
          return nullptr;
        }
        for (uint16_t i = 0; i < c->spec->def_count; i++)
          if (c->spec->defs[i].name == n->callee &&
              c->spec->defs[i].param_count == n->call_argc)
            f->def = &c->spec->defs[i];
        if (!f->def) {
          type_error(c, "undefined function or wrong argument count",
                     n->callee);
          return nullptr;
        }
        f->args = ARENA_ALLOC_N(c->arena, Type *, n->call_argc);
        if (!f->args)
          return nullptr;
      } else {
        f->args[step - 1] = value;
      }
      if (step < n->call_argc)
        VISIT(call_args[step]);
      value = application(c, f->def, f->args);
      break;
    case NODE_NOT:
    case NODE_AND:
    case NODE_OR:
    case NODE_IMPL:
    case NODE_EQUIV:
      if (!step)
        VISIT(arg);
      if (n->kind != NODE_NOT && step == 1) {
        f->left = value;
        VISIT(rhs);
      }
      if (f->left)
        need(c, f->left, T_FORMULA,
             "logical operator requires boolean/LTL expressions");
      need(c, value, T_FORMULA,
           "logical operator requires boolean/LTL expressions");
      value = f->left ? logical(c, f->left, value) : logical(c, value, nullptr);
      break;
    case NODE_CMP_EQ:
    case NODE_CMP_NE:
      if (!step) {
        const Node *bus = nullptr;
        const char *bits = nullptr;
        if (n->lhs->kind == NODE_AP && !local(scope, n->lhs->name) &&
            (bits = spec_find_enum_label(c->spec, n->lhs->name)))
          bus = n->rhs;
        else if (n->rhs->kind == NODE_AP && !local(scope, n->rhs->name) &&
                 (bits = spec_find_enum_label(c->spec, n->rhs->name)))
          bus = n->lhs;
        if (bus) {
          if (bus->kind != NODE_AP)
            type_error(c, "enum comparison requires a bus identifier", nullptr);
          else if (need(c, identifier(c, bus->name, scope), T_BUS,
                        "enum comparison requires a bus") &&
                   c->resolved_widths) {
            const SignalDecl *sig = static_bus(c, bus, scope);
            if (sig &&
                (size_t)sig->bus_hi - sig->bus_lo + 1 != strcspn(bits, ","))
              type_error(c, "enum comparison width mismatch", bus->name);
          }
          value = type_new(c, T_LTL);
          break;
        }
      }
      [[fallthrough]];
    case NODE_INT_NEG:
    case NODE_INT_ADD:
    case NODE_INT_SUB:
    case NODE_INT_MUL:
    case NODE_INT_DIV:
    case NODE_INT_MOD:
    case NODE_CMP_LT:
    case NODE_CMP_LE:
    case NODE_CMP_GT:
    case NODE_CMP_GE:
    case NODE_X:
    case NODE_X_STRONG:
    case NODE_F:
    case NODE_G:
    case NODE_U:
    case NODE_R:
    case NODE_W:
    case NODE_M: {
      if (!step)
        VISIT(arg);
      bool temporal = node_kind_is_temporal(n->kind);
      bool comparison = n->kind >= NODE_CMP_EQ && n->kind <= NODE_CMP_GE;
      const char *message =
          temporal      ? "temporal operator requires an LTL expression"
          : !comparison ? "arithmetic requires numbers"
          : n->kind <= NODE_CMP_NE
              ? "comparison requires numbers or a bus and enum label"
              : "ordered comparison requires numbers";
      need(c, value, temporal ? T_FORMULA : T_NUM, message);
      if (step == 1 && n->kind != NODE_INT_NEG &&
          !(temporal && formula_arity(n->kind) == 1))
        VISIT(rhs);
      value = type_new(c, temporal ? T_LTL : comparison ? T_BOOL : T_NUM);
      break;
    }
    case NODE_IN:
    case NODE_SET_UNION:
    case NODE_SET_INTER:
    case NODE_SET_DIFF:
      if (!step)
        VISIT(lhs);
      if (step == 1) {
        f->left = value;
        VISIT(rhs);
      }
      if (n->kind == NODE_IN) {
        join(c, f->left, element(c, value));
        value = type_new(c, T_BOOL);
      } else {
        Type *e = join(c, element(c, f->left), element(c, value));
        value = type_new(c, T_SET);
        if (value)
          value->element = e;
      }
      break;
    case NODE_SET_SIZE:
    case NODE_SET_MIN:
    case NODE_SET_MAX:
      if (!step)
        VISIT(arg);
      value = element(c, value);
      if (n->kind != NODE_SET_SIZE)
        need(c, value, T_NUM, "MIN/MAX require numeric sets");
      value = type_new(c, T_NUM);
      break;
    case NODE_SET:
    case NODE_SET_ENUM:
      if (step) {
        f->left = f->left ? join(c, f->left, value) : value;
        if (n->kind == NODE_SET_ENUM)
          need(c, f->left, T_NUM, "set ranges require numbers");
      }
      if (step < n->set_size)
        VISIT(set_elems[step]);
      value = type_new(c, T_SET);
      if (value)
        value->element = f->left ? f->left : type_new(c, T_ANY);
      break;
    case NODE_FORALL:
    case NODE_EXISTS:
    case NODE_SUM:
    case NODE_PRODUCT:
    case NODE_SET_BIG_UNION:
    case NODE_SET_BIG_INTER:
      if (!step) {
        if (!fresh(c, n->qvar))
          return nullptr;
        if (n->qset) {
          f->step++;
          VISIT(qset);
        }
        VISIT(qlo);
      }
      if (step == 1) {
        need(c, value, T_NUM, "numeric bound required");
        VISIT(qhi);
      }
      if (step == 2) {
        if (n->qset)
          value = element(c, value);
        else {
          need(c, value, T_NUM, "numeric bound required");
          value = type_new(c, T_NUM);
        }
        Type *shadowed = local(scope, n->qvar);
        if (!value || !c->ok || (shadowed && !unify(c, shadowed, value)))
          return nullptr;
        Scope *child = ARENA_ALLOC(c->arena, Scope);
        if (!child)
          return nullptr;
        *child = (Scope){n->qvar, value, scope};
        VISIT_IN(n->qbody, child);
      } else {
        unsigned mask = n->kind == NODE_SUM || n->kind == NODE_PRODUCT ? T_NUM
                        : n->kind == NODE_FORALL || n->kind == NODE_EXISTS
                            ? T_FORMULA
                            : T_SET;
        need(c, value, mask, "big operator body has the wrong category");
        if (mask == T_FORMULA)
          value = logical(c, value, nullptr);
      }
      break;
    case NODE_NEXT_N:
      if (!step)
        VISIT(lhs);
      if (step == 1) {
        need(c, value, T_NUM, "next count must be numeric");
        VISIT(rhs);
      }
      need(c, value, T_FORMULA, "next body must be an LTL expression");
      value = type_new(c, T_LTL);
      break;
    case NODE_G_RANGE:
    case NODE_F_RANGE:
      if (!step)
        VISIT(qlo);
      if (step <= 2) {
        need(c, value, T_NUM, "temporal bound must be numeric");
        if (step == 1)
          VISIT(qhi);
        VISIT(qbody);
      }
      need(c, value, T_FORMULA, "temporal body must be an LTL expression");
      value = type_new(c, T_LTL);
      break;
    case NODE_ITE:
      if (!step) {
        if (n->if_cond->kind == NODE_MATCH)
          VISIT(if_cond->lhs);
        VISIT(if_cond);
      }
      if (step == 1) {
        if (n->if_cond->kind == NODE_MATCH) {
          need(c, value, T_FORMULA, "pattern subject must be LTL");
          const Scope *branch = scope;
          pattern_scope(c, n->if_cond->rhs, &branch, scope);
          VISIT_IN(n->if_then, branch);
        }
        need(c, value, T_BOOL, "guard must be boolean (signals are LTL)");
        VISIT(if_then);
      }
      if (step == 2) {
        // The parser terminates a guard chain with a synthetic false.
        if (n->if_else->kind == NODE_FALSE)
          break;
        f->left = value;
        VISIT(if_else);
      }
      value = join(c, f->left, value);
      break;
    default:
      type_error(c, "invalid expression", nullptr);
      return nullptr;
    }
    if (!--stack.count)
      return value;
    goto resume;
  descend:;
  }
#undef VISIT
#undef VISIT_IN
}

// §4.5 signals must remain distinct after bus flattening in every printer and
// in core identity keys. Reject a declaration named <bus>_<index> rather than
// silently aliasing it to that bus bit. Bounds must already be resolved.
static bool signal_names(Check *c) {
  const SignalDecl *lists[] = {c->spec->inputs, c->spec->outputs};
  uint32_t counts[] = {c->spec->input_count, c->spec->output_count};
  for (unsigned k = 0; k < 2; k++)
    for (uint32_t i = 0; i < counts[k]; i++) {
      const char *name = lists[k][i].name;
      const char *suffix = strrchr(name, '_');
      if (!suffix || !suffix[1] || (suffix[1] == '0' && suffix[2]))
        continue;
      unsigned index = 0;
      const char *digit = suffix + 1;
      for (; *digit >= '0' && *digit <= '9'; digit++) {
        index = index * 10 + (unsigned)(*digit - '0');
        if (index > UINT16_MAX)
          break;
      }
      if (*digit)
        continue;
      for (unsigned b = 0; b < 2; b++)
        for (uint32_t j = 0; j < counts[b]; j++) {
          const SignalDecl *bus = &lists[b][j];
          if (bus->is_bus && strlen(bus->name) == (size_t)(suffix - name) &&
              !strncmp(bus->name, name, (size_t)(suffix - name)) &&
              index >= bus->bus_lo && index <= bus->bus_hi) {
            const char *flattened =
                expand_signal_name(c->spec, bus->name, index);
            if (!flattened)
              return false;
            if (flattened != name)
              continue;
            fprintf(tlsf_diagnostic_stream(),
                    "expand: typing: signal declaration '%s' collides with "
                    "flattened bus bit '%s[%u]'\n",
                    name, bus->name, index);
            c->ok = false;
            return false;
          }
        }
    }
  return true;
}

static bool check_spec_in_arena(const TlsfSpec *spec, bool resolved_widths,
                                Arena *arena) {
  Check c = {.spec = spec,
             .arena = arena,
             .ok = true,
             .resolved_widths = resolved_widths};
  if (resolved_widths && !signal_names(&c))
    return false;
  // Syntax and categories were checked before resolving bounds. Only enum
  // comparisons and flattened signal names depend on the resolved widths.
  if (resolved_widths && !spec->enum_label_count)
    return true;
  c.signatures = ARENA_ALLOC_N(arena, Signature, spec->def_count);
  if (!c.signatures)
    return false;
  // §4.3: an identifier has one category. Check the whole declaration space.
  Scope *names = nullptr;
  Type declaration_marker = {.mask = T_ANY};
#define DECLARE(name_)                                                         \
  do {                                                                         \
    const char *name = (name_);                                                \
    if (local(names, name))                                                    \
      return type_error(&c, "duplicate declaration", name);                    \
    Scope *entry = ARENA_ALLOC(arena, Scope);                                  \
    if (!entry)                                                                \
      return false;                                                            \
    *entry = (Scope){name, &declaration_marker, names};                        \
    names = entry;                                                             \
  } while (0)
  for (uint32_t i = 0; i < spec->input_count; i++)
    DECLARE(spec->inputs[i].name);
  for (uint32_t i = 0; i < spec->output_count; i++)
    DECLARE(spec->outputs[i].name);
  for (uint16_t i = 0; i < spec->param_count; i++)
    DECLARE(spec->params[i].name);
  for (uint16_t i = 0; i < spec->def_count; i++)
    DECLARE(spec->defs[i].name);
  for (uint16_t i = 0; i < spec->enum_label_count; i++)
    DECLARE(spec->enum_labels[i].name);
  for (uint16_t i = 0; i < spec->enum_type_count; i++)
    DECLARE(spec->enum_types[i].name);
#undef DECLARE
  for (uint16_t i = 0; i < spec->def_count && c.ok; i++) {
    const DefDecl *d = &spec->defs[i];
    Type **args = ARENA_ALLOC_N(arena, Type *, d->param_count);
    if (!args)
      return false;
    for (uint16_t j = 0; j < d->param_count; j++) {
      // §4.6 "fresh" is read lexically, compatibly with SYNTCOMP: arguments
      // may shadow any GLOBAL name; their category comes from the actual.
      for (uint16_t k = 0; k < j; k++)
        if (d->params[k] == d->params[j])
          return type_error(&c, "duplicate function argument", d->params[j]);
      args[j] = type_new(&c, T_ANY);
    }
    c.signatures[i] = (Signature){d, args, type_new(&c, T_ANY)};
  }
  for (uint16_t i = 0; i < spec->def_count && c.ok; i++) {
    const Signature *s = &c.signatures[i];
    Scope *scope = nullptr;
    for (uint16_t j = 0; j < s->def->param_count; j++) {
      Scope *entry = ARENA_ALLOC(arena, Scope);
      if (!entry)
        return false;
      *entry = (Scope){s->def->params[j], s->args[j], scope};
      scope = entry;
    }
    if (!unify(&c, s->result, infer(&c, s->def->body, scope)))
      return false;
  }
  const FormulaList *lists[] = {&spec->initially, &spec->preset,
                                &spec->require,   &spec->assert_,
                                &spec->assume,    &spec->guarantee};
  for (size_t k = 0; k < sizeof lists / sizeof *lists && c.ok; k++)
    for (uint32_t i = 0; i < lists[k]->count && c.ok; i++)
      need(&c, infer(&c, lists[k]->formulas[i], nullptr), T_FORMULA,
           "specification requires an LTL expression");
  const SignalDecl *signals[] = {spec->inputs, spec->outputs};
  uint32_t counts[] = {spec->input_count, spec->output_count};
  for (unsigned k = 0; k < 2 && c.ok; k++)
    for (uint32_t i = 0; i < counts[k] && c.ok; i++) {
      if (signals[k][i].bus_lo_expr)
        need(&c, infer(&c, signals[k][i].bus_lo_expr, nullptr), T_NUM,
             "bus bound must be numeric");
      if (signals[k][i].bus_hi_expr)
        need(&c, infer(&c, signals[k][i].bus_hi_expr, nullptr), T_NUM,
             "bus bound must be numeric");
    }
  return c.ok && solve_applications(&c) && !arena->failed;
}

// Type graphs and scope entries never escape a check. Release them before
// expansion rather than retaining both inference passes in the AST arena.
static bool check_spec(const TlsfSpec *spec, bool resolved_widths) {
  Arena *arena = arena_new_child(spec->arena, ARENA_DEFAULT_SLAB_SIZE);
  if (!arena) {
    arena_mark_failed(spec->arena);
    return false;
  }
  bool ok = check_spec_in_arena(spec, resolved_widths, arena);
  if (arena->failed)
    arena_mark_failed(spec->arena);
  ok = ok && !spec->arena->failed;
  arena_free(arena);
  return ok;
}

bool expand_check(const TlsfSpec *spec) { return check_spec(spec, false); }

bool expand_check_resolved(const TlsfSpec *spec) {
  return check_spec(spec, true);
}
