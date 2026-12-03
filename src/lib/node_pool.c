#include "node_pool.h"
#include "arena_budget.h"

#include <assert.h>
#include <stdlib.h>

unsigned formula_arity(NodeKind kind) {
  assert(kind <= NODE_X_STRONG);
  switch (kind) {
  case NODE_TRUE:
  case NODE_FALSE:
  case NODE_INT:
  case NODE_AP:
    return 0;
  case NODE_NOT:
  case NODE_X:
  case NODE_X_STRONG:
  case NODE_G:
  case NODE_F:
    return 1;
  default:
    return 2;
  }
}

static bool annotated(const Node *n) {
  return n->source_id || n->origin_bindings || n->bounded.origin ||
         n->bounded.strong;
}

// An unchanged input edge can refer to a different occurrence of the same AP.
static uintptr_t child_key(const Node *n) {
  return n->kind == NODE_AP && !annotated(n) ? (uintptr_t)n->name
                                             : (uintptr_t)n;
}

static bool same_child(const Node *a, const Node *b) {
  return a == b ||
         (a->kind == NODE_AP && b->kind == NODE_AP && a->name == b->name &&
          a->resolved_signal == b->resolved_signal && !annotated(a) &&
          !annotated(b));
}

static uint64_t first_key(const Node *n) {
  switch (n->kind) {
  case NODE_TRUE:
  case NODE_FALSE:
    return 0;
  case NODE_AP:
    return (uintptr_t)n->name;
  case NODE_INT:
    return (uint64_t)n->ival;
  default:
    return child_key(n->arg);
  }
}

static Node **shape_slot(Node **slots, size_t capacity, const Node *n) {
  uint64_t first = first_key(n);
  bool binary = formula_arity(n->kind) == 2;
  uint64_t h = (first ^ n->kind) * UINT64_C(0x9e3779b97f4a7c15);
  if (binary)
    h ^= child_key(n->rhs);
  h = (h ^ (h >> 33)) * UINT64_C(0xff51afd7ed558ccd);
  size_t i = (h ^ (h >> 33)) & (capacity - 1);
  while (slots[i]) {
    const Node *s = slots[i];
    if (s->kind == n->kind && first_key(s) == first &&
        (!formula_arity(n->kind) || same_child(s->arg, n->arg)) &&
        (!binary || same_child(s->rhs, n->rhs)))
      break;
    i = (i + 1) & (capacity - 1);
  }
  return &slots[i];
}

Node *syntax_root(const NodePool *p, Node *n) {
  if (n->kind == NODE_AP)
    return *shape_slot(p->slots, p->capacity, n);
  Node *rep = (Node *)node_memo_get(&p->syntax, (uintptr_t)n);
  return rep ? rep : n;
}

static bool grow(NodePool *p) {
  size_t cap = p->capacity ? 2 * p->capacity : 16;
  if (cap < p->capacity || cap > SIZE_MAX / sizeof(Node *) ||
      !arena_check_budget(p->arena, cap * sizeof(Node *)))
    return false;
  Node **slots = calloc(cap, sizeof(*slots));
  if (!slots)
    return false;
  for (size_t i = 0; i < p->capacity; ++i)
    if (p->slots[i])
      *shape_slot(slots, cap, p->slots[i]) = p->slots[i];
  free(p->slots);
  p->slots = slots;
  p->capacity = cap;
  return true;
}

static bool in_slab(const ArenaSlab *slab, const Node *n) {
  return (uintptr_t)n - (uintptr_t)(slab + 1) < slab->used;
}

// Expansion usually puts adjacent input nodes in the same slab.
static bool caller_owns(NodePool *p, const Node *n) {
  if (p->input_slab && in_slab(p->input_slab, n))
    return true;
  for (const ArenaSlab *s = p->input_arena->head; s; s = s->next) {
    if (in_slab(s, n)) {
      p->input_slab = s;
      return true;
    }
  }
  return false;
}

static bool reusable_edge(NodePool *p, const Node *child, const Node *input) {
  return child == input || (same_child(child, input) && caller_owns(p, input));
}

// Intern the operator and its exact children, independently of provenance.
static Node *intern_plain(NodePool *p, const Node *shape, Node *input) {
  if (p->count >= p->capacity - p->capacity / 4 && !grow(p)) {
    arena_mark_failed(p->arena);
    return nullptr;
  }
  Node **slot = shape_slot(p->slots, p->capacity, shape);
  if (!*slot) {
    unsigned arity = formula_arity(shape->kind);
    if (input && p->input_arena && !annotated(input) && caller_owns(p, input) &&
        (!arity || reusable_edge(p, shape->arg, input->arg)) &&
        (arity != 2 || reusable_edge(p, shape->rhs, input->rhs))) {
      *slot = input;
    } else {
      *slot = ARENA_ALLOC(p->arena, Node);
      if (!*slot)
        return nullptr;
      **slot = *shape;
      (*slot)->source_id = 0;
      (*slot)->origin_bindings = nullptr;
      (*slot)->bounded = (BoundedTemporalMeta){0};
    }
    ++p->count;
  }
  return *slot;
}

Node *pool_intern_input(NodePool *p, const Node *n, Node *input) {
  if (arena_failed(p->arena))
    return nullptr;
  Node *plain = intern_plain(p, n, input);
  if (!plain)
    return nullptr;

  // Keep annotated occurrences, but compare their syntax in constant time.
  Node *result = plain;
  if (annotated(n) || n->resolved_signal != plain->resolved_signal) {
    result = ARENA_ALLOC(p->arena, Node);
    if (!result)
      return nullptr;
    *result = *n;
  }
  Node *rep = plain;
  if (p->syntax.count) {
    unsigned arity = formula_arity(n->kind);
    Node shape = *plain;
    if (arity)
      shape.arg = syntax_root(p, plain->arg);
    if (arity == 2)
      shape.rhs = syntax_root(p, plain->rhs);
    if ((arity && shape.arg != plain->arg) ||
        (arity == 2 && shape.rhs != plain->rhs))
      rep = intern_plain(p, &shape, nullptr);
  }
  if (result != rep)
    node_memo_put(p->arena, &p->syntax, (uintptr_t)result, (uintptr_t)rep);
  return arena_failed(p->arena) ? nullptr : result;
}

// NODE_AP means that the operands do not determine a constant.
static NodeKind literal(const Node *n) {
  bool neg = false;
  while (n->kind == NODE_NOT) {
    neg = !neg;
    n = n->arg;
  }
  if (n->kind != NODE_TRUE && n->kind != NODE_FALSE)
    return NODE_AP;
  return (n->kind == NODE_TRUE) != neg ? NODE_TRUE : NODE_FALSE;
}

typedef struct {
  const Node *node;
  NodeKind value;
} ConstantEntry;

// Keep recent answers on the stack when looking through shared operands.
static NodeKind constant_value(NodePool *p, ConstantEntry cache[64],
                               const Node *n, bool finite) {
  typedef struct {
    const Node *node;
    NodeKind right;
    bool have_right;
  } Frame;
  WORK_STACK(Frame, parents);
  if (p->constant_scratch.items)
    parents = p->constant_scratch;
  NodeKind value;
  for (;;) {
    unsigned arity = formula_arity(n->kind);
    size_t slot = ((uintptr_t)n / _Alignof(Node)) % 64;
    if (!arity)
      value = literal(n);
    else if (cache[slot].node == n)
      value = cache[slot].value;
    else {
      if (!WORK_PUSH(parents, p->arena, (Frame){.node = n}))
        return NODE_AP;
      n = arity == 2 ? n->rhs : n->arg;
      continue;
    }
    while (parents.count) {
      Frame *f = &WORK_TOP(parents);
      n = f->node;
      if (formula_arity(n->kind) == 1) {
        if (n->kind == NODE_NOT && value != NODE_AP)
          value = value == NODE_TRUE ? NODE_FALSE : NODE_TRUE;
        if (finite && ((n->kind == NODE_X && value == NODE_FALSE) ||
                       (n->kind == NODE_X_STRONG && value == NODE_TRUE)))
          value = NODE_AP;
      } else if (n->kind != NODE_U && n->kind != NODE_R) {
        bool disj =
            n->kind == NODE_OR || n->kind == NODE_W || n->kind == NODE_IMPL;
        NodeKind absorber = disj ? NODE_TRUE : NODE_FALSE;
        if (!f->have_right) {
          if (n->kind == NODE_EQUIV ? value != NODE_AP : value != absorber) {
            f->right = value;
            f->have_right = true;
            n = n->lhs;
            break;
          }
        } else if (n->kind == NODE_EQUIV) {
          if (value != NODE_AP)
            value = value == f->right ? NODE_TRUE : NODE_FALSE;
        } else {
          if (n->kind == NODE_IMPL && value != NODE_AP)
            value = value == NODE_TRUE ? NODE_FALSE : NODE_TRUE;
          if (value != absorber && value != f->right)
            value = NODE_AP;
        }
      }
      slot = ((uintptr_t)n / _Alignof(Node)) % 64;
      cache[slot] = (ConstantEntry){n, value};
      --parents.count;
    }
    if (!parents.count) {
      if (parents.items != parents_local)
        p->constant_scratch = parents;
      return value;
    }
  }
}

bool has_boolean_absorber(NodePool *p, const Node *n, NodeKind parent,
                          bool finite) {
  // A nonabsorbing conjunction has no false conjunct anywhere on its spine.
  // The same holds for true disjuncts, under either NNF polarity.
  if (n->kind == parent || (n->kind != NODE_AND && n->kind != NODE_OR))
    return false;
  if (boolean_absorber(n->kind, literal(n->rhs)) ||
      boolean_absorber(n->kind, literal(n->lhs)))
    return true;
  if (!formula_arity(n->rhs->kind) && !formula_arity(n->lhs->kind))
    return false;
  ConstantEntry cache[64] = {0};
  return boolean_absorber(n->kind, constant_value(p, cache, n->rhs, finite)) ||
         boolean_absorber(n->kind, constant_value(p, cache, n->lhs, finite));
}

void pool_free_tables(NodePool *p) {
  free(p->slots);
  node_memo_free(&p->syntax);
}
