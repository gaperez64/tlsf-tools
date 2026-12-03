#ifndef TLSF_NODE_POOL_H
#define TLSF_NODE_POOL_H

#include "node_memo.h"
#include "work_stack.h"

// Expanded formulas only. The first pool may reuse nodes owned by the caller.
typedef struct {
  Arena *arena;
  const Arena *input_arena;
  const struct ArenaSlab *input_slab;
  Node **slots;
  size_t count, capacity;
  NodeMemo syntax;
  WorkStack constant_scratch;
} NodePool;

unsigned formula_arity(NodeKind kind);
Node *pool_intern_input(NodePool *p, const Node *shape, Node *input);
void pool_free_tables(NodePool *p);
Node *syntax_root(const NodePool *p, Node *n);

static inline Node *pool_intern(NodePool *p, const Node *shape) {
  return pool_intern_input(p, shape, nullptr);
}

static inline Node *make_const(NodePool *p, bool value) {
  return pool_intern(p, &(Node){.kind = value ? NODE_TRUE : NODE_FALSE});
}

static inline Node *make_unary(NodePool *p, NodeKind k, Node *arg) {
  return pool_intern(p, &(Node){.kind = k, .arg = arg});
}

static inline Node *make_binary(NodePool *p, NodeKind k, Node *l, Node *r) {
  return pool_intern(p, &(Node){.kind = k, .lhs = l, .rhs = r});
}

bool has_boolean_absorber(NodePool *p, const Node *n, NodeKind parent,
                          bool finite);

static inline bool boolean_absorber(NodeKind op, NodeKind child) {
  return (op == NODE_AND && child == NODE_FALSE) ||
         (op == NODE_OR && child == NODE_TRUE);
}

#endif
