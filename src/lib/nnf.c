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

static Node *nnf_visit(NodePool *p, NodeMemo *memo, Node *n, bool positive,
                       bool finite, bool fold, NodeKind parent) {
  if (arena_failed(p->arena))
    return nullptr;
  NodeKind k = n->kind;
  if (k == NODE_TRUE || k == NODE_FALSE)
    return make_const(p, (k == NODE_TRUE) == positive);
  if (k == NODE_AP) {
    Node *atom = pool_intern(p, &(Node){.kind = NODE_AP, .name = n->name});
    return positive ? atom : make_unary(p, NODE_NOT, atom);
  }
  // Aligned pointers leave distinct keys for rewrite and both NNF polarities.
  uintptr_t key = (uintptr_t)n | (positive ? 1u : 2u);
  Node *result = (Node *)node_memo_get(memo, key);
  if (result)
    return result;
  if (k == NODE_NOT) {
    result = nnf_visit(p, memo, n->arg, !positive, finite, fold, k);
  } else if (fold && has_boolean_absorber(n, parent, finite)) {
    result = make_const(p, (k == NODE_OR) == positive);
  } else if (k == NODE_EQUIV) {
    Node *lp = nnf_visit(p, memo, n->lhs, true, finite, fold, k);
    Node *ln = nnf_visit(p, memo, n->lhs, false, finite, fold, k);
    Node *rp = nnf_visit(p, memo, n->rhs, true, finite, fold, k);
    Node *rn = nnf_visit(p, memo, n->rhs, false, finite, fold, k);
    NodeKind inner = positive ? NODE_OR : NODE_AND;
    Node *l = make_binary(p, inner, positive ? ln : lp, positive ? rp : rn);
    Node *r = make_binary(p, inner, positive ? rn : rp, positive ? lp : ln);
    result = make_binary(p, dual(inner, finite), l, r);
  } else if (formula_arity(k) == 1) {
    Node *arg = nnf_visit(p, memo, n->arg, positive, finite, fold, k);
    result = make_unary(p, positive ? k : dual(k, finite), arg);
  } else {
    assert(formula_arity(k) == 2);
    Node *l = nnf_visit(p, memo, n->lhs, positive != (k == NODE_IMPL), finite,
                        fold, k);
    Node *r = nnf_visit(p, memo, n->rhs, positive, finite, fold, k);
    if (k == NODE_IMPL)
      k = NODE_OR;
    result = make_binary(p, positive ? k : dual(k, finite), l, r);
  }
  node_memo_put(p->arena, memo, key, (uintptr_t)result);
  return arena_failed(p->arena) ? nullptr : result;
}

Node *nnf_cached(NodePool *p, NodeMemo *memo, Node *n, bool positive,
                 bool finite, bool fold) {
  return nnf_visit(p, memo, n, positive, finite, fold, NODE_AP);
}

Node *to_nnf(Arena *a, Node *n, bool polarity, bool finite) {
  NodePool pool = {.arena = a};
  NodeMemo memo = {0};
  Node *result = nnf_cached(&pool, &memo, n, polarity, finite, false);
  node_memo_free(&memo);
  pool_free_tables(&pool);
  return result;
}
