#ifndef TLSF_AST_WALK_H
#define TLSF_AST_WALK_H
#include "tlsf/ast.h"
#include "work_stack.h"

// Source-order children, including the high-level syntax before expansion.
// Bounded metadata points back into the tree and is not a syntax edge.
static inline unsigned ast_arity(const Node *n) {
  switch (n->kind) {
  case NODE_TRUE:
  case NODE_FALSE:
  case NODE_INT:
  case NODE_AP:
  case NODE_INT_VAR:
  case NODE_SIZEOF:
    return 0;
  case NODE_NOT:
  case NODE_X:
  case NODE_X_STRONG:
  case NODE_F:
  case NODE_G:
  case NODE_INT_NEG:
  case NODE_SET_SIZE:
  case NODE_SET_MIN:
  case NODE_SET_MAX:
  case NODE_BUS_INDEX:
    return 1;
  case NODE_DEF_CALL:
  case NODE_PATTERN:
    return n->call_argc;
  case NODE_SET:
  case NODE_SET_ENUM:
    return n->set_size;
  case NODE_ITE:
  case NODE_G_RANGE:
  case NODE_F_RANGE:
    return 3;
  case NODE_FORALL:
  case NODE_EXISTS:
  case NODE_SUM:
  case NODE_PRODUCT:
  case NODE_SET_BIG_UNION:
  case NODE_SET_BIG_INTER:
    return n->qset ? 2 : 3;
  default:
    return 2;
  }
}

static inline Node *const *ast_child_address(const Node *n, unsigned i) {
  switch (n->kind) {
  case NODE_BUS_INDEX:
    return &n->bus_index;
  case NODE_DEF_CALL:
  case NODE_PATTERN:
    return &n->call_args[i];
  case NODE_SET:
  case NODE_SET_ENUM:
    return &n->set_elems[i];
  case NODE_ITE:
    return i == 0 ? &n->if_cond : i == 1 ? &n->if_then : &n->if_else;
  case NODE_FORALL:
  case NODE_EXISTS:
  case NODE_SUM:
  case NODE_PRODUCT:
  case NODE_SET_BIG_UNION:
  case NODE_SET_BIG_INTER:
    if (n->qset)
      return i == 0 ? &n->qset : &n->qbody;
    [[fallthrough]];
  case NODE_G_RANGE:
  case NODE_F_RANGE:
    return i == 0 ? &n->qlo : i == 1 ? &n->qhi : &n->qbody;
  default:
    return i == 0 ? &n->arg : &n->rhs;
  }
}

static inline Node *ast_child(const Node *n, unsigned i) {
  return *ast_child_address(n, i);
}

typedef enum { WALK_CHILDREN, WALK_SKIP, WALK_STOP } WalkAction;

typedef enum { WALK_COMPLETE, WALK_STOPPED, WALK_FAILED } WalkResult;

static inline WalkResult ast_preorder(Arena *arena, const Node *n,
                                      WalkAction (*visit)(const Node *, void *),
                                      void *ctx) {
  WORK_STACK(const Node *, pending);
  for (;;) {
    if (n) {
      WalkAction action = visit(n, ctx);
      if (action == WALK_STOP)
        return arena_failed(arena) ? WALK_FAILED : WALK_STOPPED;
      unsigned count = action == WALK_SKIP ? 0 : ast_arity(n);
      if (count) {
        while (--count)
          if (!WORK_PUSH(pending, arena, ast_child(n, count)))
            return WALK_FAILED;
        n = ast_child(n, 0);
        continue;
      }
    }
    if (!pending.count)
      return WALK_COMPLETE;
    n = WORK_POP(pending);
  }
}

#endif
