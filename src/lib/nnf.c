#include "work_stack.h"
#include "nnf.h"

#include <assert.h>

static_assert(_Alignof(Node) >= 4);

static NodeKind dual(NodeKind k, bool finite) {
  switch (k) {
  case NODE_AND:
    return NODE_OR;
  case NODE_OR:
    return NODE_AND;
  case NODE_G:
    return NODE_F;
  case NODE_F:
    return NODE_G;
  case NODE_U:
    return NODE_R;
  case NODE_R:
    return NODE_U;
  case NODE_W:
    return NODE_M;
  case NODE_M:
    return NODE_W;
  case NODE_X:
    return finite ? NODE_X_STRONG : NODE_X;
  case NODE_X_STRONG:
    return NODE_X;
  default:
    assert(false && "unexpected NNF operator");
    return k;
  }
}

Node *nnf_cached(NodePool *p, NodeMemo *memo, Node *n, bool positive,
                 bool finite, bool fold) {
  typedef struct {
    Node *node, *args[4];
    unsigned count;
    bool positive;
  } Frame;
  WORK_STACK(Frame, parents);
  Node *result;
  NodeKind parent = NODE_AP;
  for (;;) {
    NodeKind k = n->kind;
    uintptr_t key = (uintptr_t)n | (positive ? 1u : 2u);
    if (k == NODE_TRUE || k == NODE_FALSE)
      result = make_const(p, (k == NODE_TRUE) == positive);
    else if (k == NODE_AP) {
      Node *atom = pool_intern(p, &(Node){.kind = NODE_AP, .name = n->name});
      result = positive ? atom : make_unary(p, NODE_NOT, atom);
    } else if (!(result = (Node *)node_memo_get(memo, key))) {
      if (fold && has_boolean_absorber(p->arena, n, parent, finite)) {
        result = make_const(p, (k == NODE_OR) == positive);
        node_memo_put(p->arena, memo, key, (uintptr_t)result);
      } else {
        if (arena_failed(p->arena) ||
            !WORK_PUSH(parents, p->arena,
                       (Frame){.node = n, .positive = positive}))
          return nullptr;
        parent = k;
        positive =
            k == NODE_EQUIV || (positive != (k == NODE_NOT || k == NODE_IMPL));
        n = n->arg;
        continue;
      }
    }
    while (result && !arena_failed(p->arena)) {
      if (!parents.count)
        return result;
      Frame *f = &WORK_TOP(parents);
      n = f->node;
      k = parent = n->kind;
      positive = f->positive;
      f->args[f->count++] = result;
      if (k == NODE_EQUIV) {
        // lhs+, lhs-, rhs+, rhs-, in source order.
        if (f->count < 4) {
          n = f->count == 1 ? n->lhs : n->rhs;
          positive = f->count == 2;
          break;
        }
        NodeKind inner = positive ? NODE_OR : NODE_AND;
        Node **args = f->args;
        Node *l = make_binary(p, inner, args[positive ? 1 : 0],
                              args[positive ? 2 : 3]);
        Node *r = make_binary(p, inner, args[positive ? 3 : 2],
                              args[positive ? 0 : 1]);
        result = make_binary(p, dual(inner, finite), l, r);
      } else if (formula_arity(k) == 2) {
        if (f->count == 1) {
          n = n->rhs;
          break;
        }
        if (k == NODE_IMPL)
          k = NODE_OR;
        result =
            make_binary(p, positive ? k : dual(k, finite), f->args[0], result);
      } else if (k != NODE_NOT) {
        result = make_unary(p, positive ? k : dual(k, finite), result);
      }
      key = (uintptr_t)n | (positive ? 1u : 2u);
      node_memo_put(p->arena, memo, key, (uintptr_t)result);
      --parents.count;
    }
    if (!result || arena_failed(p->arena))
      return nullptr;
  }
}

Node *to_nnf(Arena *a, Node *n, bool polarity, bool finite) {
  NodePool pool = {.arena = a};
  NodeMemo memo = {0};
  Node *result = nnf_cached(&pool, &memo, n, polarity, finite, false);
  node_memo_free(&memo);
  pool_free_tables(&pool);
  return result;
}
