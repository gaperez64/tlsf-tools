#include "rewrite.h"

#include "arena_budget.h"
#include "nnf.h"

#include <assert.h>

// Cap on fixpoint iterations.  Reaching it is only possible if mutually
// inverse passes (e.g. push-in and pull-out of the same operator) are both
// requested; the cap guarantees termination in that ill-posed case.
#define RW_FIXPOINT_CAP 200

static bool is_true(const Node *n) { return n->kind == NODE_TRUE; }
static bool is_false(const Node *n) { return n->kind == NODE_FALSE; }

static const struct {
  unsigned flag;
  const char *name;
} operators[NODE_KIND_COUNT] = {
    [NODE_G] = {RW_NO_GLOBALLY, "G"},       [NODE_F] = {RW_NO_FINALLY, "F"},
    [NODE_R] = {RW_NO_RELEASE, "R"},        [NODE_W] = {RW_NO_WEAK_UNTIL, "W"},
    [NODE_M] = {RW_NO_STRONG_RELEASE, "M"},
};

// ---------------------------------------------------------------------------
// Weak simplification (syfco -s0): constant folding and redundancy removal.
// Children are already simplified (this is applied bottom-up).  Every rule is
// equivalence-preserving.
// ---------------------------------------------------------------------------

static Node *simplify_weak_local(NodePool *p, Node *n, unsigned flags) {
  switch (n->kind) {
  case NODE_NOT:
    if (is_true(n->arg))
      return make_const(p, false);
    if (is_false(n->arg))
      return make_const(p, true);
    if (n->arg->kind == NODE_NOT)
      return n->arg->arg; // !!x = x
    return n;

  case NODE_AND:
    if (is_false(n->lhs) || is_false(n->rhs))
      return make_const(p, false);
    if (is_true(n->lhs))
      return n->rhs;
    if (is_true(n->rhs))
      return n->lhs;
    if (syntax_root(p, n->lhs) == syntax_root(p, n->rhs))
      return n->lhs;
    return n;

  case NODE_OR:
    if (is_true(n->lhs) || is_true(n->rhs))
      return make_const(p, true);
    if (is_false(n->lhs))
      return n->rhs;
    if (is_false(n->rhs))
      return n->lhs;
    if (syntax_root(p, n->lhs) == syntax_root(p, n->rhs))
      return n->lhs;
    return n;

  case NODE_IMPL:
    if (is_false(n->lhs) || is_true(n->rhs))
      return make_const(p, true);
    if (is_true(n->lhs))
      return n->rhs;
    if (is_false(n->rhs))
      return make_unary(p, NODE_NOT, n->lhs);
    return n;

  case NODE_EQUIV:
    if (is_true(n->lhs))
      return n->rhs;
    if (is_true(n->rhs))
      return n->lhs;
    if (is_false(n->lhs))
      return make_unary(p, NODE_NOT, n->rhs);
    if (is_false(n->rhs))
      return make_unary(p, NODE_NOT, n->lhs);
    if (syntax_root(p, n->lhs) == syntax_root(p, n->rhs))
      return make_const(p, true);
    return n;

  case NODE_X:
    if (is_true(n->arg))
      return make_const(p, true);
    // Weak next is true at the end of a finite word, even for false.
    if (!(flags & RW_FINITE) && is_false(n->arg))
      return make_const(p, false);
    return n;

  case NODE_X_STRONG:
    // X[!] false = false; X[!] true is NOT true on finite words (the last
    // position has no successor), so it is left as is.
    if (is_false(n->arg))
      return make_const(p, false);
    return n;

  case NODE_F:
    if (is_true(n->arg))
      return make_const(p, true);
    if (is_false(n->arg))
      return make_const(p, false);
    if (n->arg->kind == NODE_F)
      return n->arg; // F F x = F x
    return n;

  case NODE_G:
    if (is_true(n->arg))
      return make_const(p, true);
    if (is_false(n->arg))
      return make_const(p, false);
    if (n->arg->kind == NODE_G)
      return n->arg; // G G x = G x
    return n;

  case NODE_U: // a U b
    if (is_true(n->rhs))
      return make_const(p, true);
    if (is_false(n->rhs))
      return make_const(p, false);
    if (is_false(n->lhs))
      return n->rhs; // false U b = b
    if (!(flags & RW_NO_FINALLY) && is_true(n->lhs))
      return make_unary(p, NODE_F, n->rhs); // true U b = F b
    return n;

  case NODE_R: // a R b
    if (is_false(n->rhs))
      return make_const(p, false);
    if (is_true(n->rhs))
      return make_const(p, true);
    if (!(flags & RW_NO_GLOBALLY) && is_false(n->lhs))
      return make_unary(p, NODE_G, n->rhs); // false R b = G b
    if (is_true(n->lhs))
      return n->rhs; // true R b = b
    return n;

  case NODE_W: // a W b
    if (is_true(n->lhs))
      return make_const(p, true); // true W b = true
    if (is_true(n->rhs))
      return make_const(p, true);
    if (is_false(n->lhs))
      return n->rhs; // false W b = b
    if (!(flags & RW_NO_GLOBALLY) && is_false(n->rhs))
      return make_unary(p, NODE_G, n->lhs); // a W false = G a
    return n;

  case NODE_M: // a M b (strong release)
    if (is_false(n->rhs))
      return make_const(p, false); // a M false = false
    if (is_false(n->lhs))
      return make_const(p, false); // false M b = false
    if (is_true(n->rhs))
      return (flags & RW_NO_FINALLY)
                 ? make_binary(p, NODE_U, make_const(p, true), n->lhs)
                 : make_unary(p, NODE_F, n->lhs); // a M true = F a
    if (is_true(n->lhs))
      return n->rhs; // true M b = b
    return n;

  default:
    return n;
  }
}

// A finite weak next of false holds exactly at the last position.
static Node *last_position(NodePool *p) {
  return make_unary(p, NODE_X, make_const(p, false));
}

// The infinite NNF fragment without G, R and W has no general safety dual.
// Leave such roots in place until enclosing Boolean folds and the final check.
static bool lacks_safety_dual(unsigned flags) {
  unsigned needed = RW_NNF | RW_NO_GLOBALLY | RW_NO_RELEASE | RW_NO_WEAK_UNTIL;
  return !(flags & RW_FINITE) && (flags & needed) == needed;
}

// Follow only the same Boolean connective, including either association.
static bool find_operand(NodePool *p, Node *tree, Node *operand, NodeKind kind,
                         NodeMemo *seen) {
  if (syntax_root(p, tree) == syntax_root(p, operand))
    return true;
  if (tree->kind != kind || node_memo_get(seen, (uintptr_t)tree) ||
      arena_failed(p->arena))
    return false;
  node_memo_put(p->arena, seen, (uintptr_t)tree, 1);
  return find_operand(p, tree->lhs, operand, kind, seen) ||
         find_operand(p, tree->rhs, operand, kind, seen);
}

static bool has_operand(NodePool *p, Node *tree, Node *operand, NodeKind kind) {
  NodeMemo seen = {0};
  bool found = find_operand(p, tree, operand, kind, &seen);
  node_memo_free(&seen);
  return found;
}

static Node *globally_form(NodePool *p, Node *arg, unsigned flags) {
  if (!(flags & RW_NO_GLOBALLY))
    return make_unary(p, NODE_G, arg);
  if (!(flags & RW_NO_RELEASE))
    return make_binary(p, NODE_R, make_const(p, false), arg);
  if (!(flags & RW_NO_WEAK_UNTIL))
    return make_binary(p, NODE_W, arg, make_const(p, false));
  if (flags & RW_FINITE)
    return make_binary(p, NODE_U, arg,
                       make_binary(p, NODE_AND, last_position(p), arg));
  assert(!(flags & RW_NNF));
  Node *neg = make_unary(p, NODE_NOT, arg);
  return make_unary(p, NODE_NOT,
                    (flags & RW_NO_FINALLY)
                        ? make_binary(p, NODE_U, make_const(p, true), neg)
                        : make_unary(p, NODE_F, neg));
}

static Node *apply_local(NodePool *p, NodeMemo *memo, Node *n, unsigned flags) {
  if ((flags & RW_NO_WEAK_UNTIL) && n->kind == NODE_W) {
    Node *l = n->lhs, *r = n->rhs;
    if (lacks_safety_dual(flags)) {
      if (has_operand(p, r, l, NODE_OR))
        return r;
      Node *neg = nnf_cached(p, memo, l, false, false, false);
      if (neg && syntax_root(p, neg) == syntax_root(p, r))
        return make_const(p, true);
      return simplify_weak_local(p, n, flags);
    }
    if ((flags & RW_FINITE) && (flags & RW_NO_GLOBALLY) &&
        (flags & RW_NO_RELEASE)) {
      Node *end = make_binary(p, NODE_AND, last_position(p), l);
      return make_binary(p, NODE_U, l, make_binary(p, NODE_OR, r, end));
    }
    Node *always = globally_form(p, l, flags);
    return make_binary(p, NODE_OR, make_binary(p, NODE_U, l, r), always);
  }
  if ((flags & RW_NO_RELEASE) && n->kind == NODE_R) {
    Node *l = n->lhs, *r = n->rhs;
    // Stage through W when simplifying with G available. The next pass can
    // fold the enclosing formula before W is lowered.
    if (!(flags & RW_NO_WEAK_UNTIL) ||
        ((flags & RW_SIMPLIFY_WEAK) && !(flags & RW_NO_GLOBALLY)))
      return make_binary(p, NODE_W, r, make_binary(p, NODE_AND, l, r));
    if (!(flags & RW_NO_GLOBALLY))
      return make_binary(
          p, NODE_OR, make_binary(p, NODE_U, r, make_binary(p, NODE_AND, l, r)),
          make_unary(p, NODE_G, r));
    if (flags & RW_FINITE)
      return make_binary(
          p, NODE_U, r,
          make_binary(p, NODE_AND, r,
                      make_binary(p, NODE_OR, last_position(p), l)));
    if (flags & RW_NNF) {
      return has_operand(p, r, l, NODE_AND) ? r
                                            : simplify_weak_local(p, n, flags);
    }
    return make_unary(p, NODE_NOT,
                      make_binary(p, NODE_U, make_unary(p, NODE_NOT, l),
                                  make_unary(p, NODE_NOT, r)));
  }
  if ((flags & RW_NO_STRONG_RELEASE) && n->kind == NODE_M)
    return make_binary(p, NODE_U, n->rhs,
                       make_binary(p, NODE_AND, n->lhs, n->rhs));
  if ((flags & RW_NO_FINALLY) && n->kind == NODE_F)
    return make_binary(p, NODE_U, make_const(p, true), n->arg);
  if ((flags & RW_NO_GLOBALLY) && n->kind == NODE_G)
    return lacks_safety_dual(flags) ? simplify_weak_local(p, n, flags)
                                    : globally_form(p, n->arg, flags);

  // Push inwards.
  if ((flags & RW_PUSH_G_IN) && n->kind == NODE_G && n->arg->kind == NODE_AND) {
    Node *r = make_unary(p, NODE_G, n->arg->rhs);
    Node *l = make_unary(p, NODE_G, n->arg->lhs);
    return make_binary(p, NODE_AND, l, r);
  }
  if ((flags & RW_PUSH_F_IN) && n->kind == NODE_F && n->arg->kind == NODE_OR) {
    Node *r = make_unary(p, NODE_F, n->arg->rhs);
    Node *l = make_unary(p, NODE_F, n->arg->lhs);
    return make_binary(p, NODE_OR, l, r);
  }
  if ((flags & RW_PUSH_X_IN) && n->kind == NODE_X &&
      (n->arg->kind == NODE_AND || n->arg->kind == NODE_OR)) {
    Node *c = n->arg;
    Node *l = make_unary(p, NODE_X, c->lhs);
    Node *r = make_unary(p, NODE_X, c->rhs);
    return make_binary(p, c->kind, l, r);
  }

  // Pull outwards.
  if (!(flags & RW_NO_GLOBALLY) && (flags & RW_PULL_G_OUT) &&
      n->kind == NODE_AND && n->lhs->kind == NODE_G && n->rhs->kind == NODE_G)
    return make_unary(p, NODE_G,
                      make_binary(p, NODE_AND, n->lhs->arg, n->rhs->arg));
  if (!(flags & RW_NO_FINALLY) && (flags & RW_PULL_F_OUT) &&
      n->kind == NODE_OR && n->lhs->kind == NODE_F && n->rhs->kind == NODE_F)
    return make_unary(p, NODE_F,
                      make_binary(p, NODE_OR, n->lhs->arg, n->rhs->arg));
  if ((flags & RW_PULL_X_OUT) && (n->kind == NODE_AND || n->kind == NODE_OR) &&
      n->lhs->kind == NODE_X && n->rhs->kind == NODE_X) {
    Node *inner = make_binary(p, n->kind, n->lhs->arg, n->rhs->arg);
    return make_unary(p, NODE_X, inner);
  }

  // Fold constants only into operators available in the target fragment.
  if (flags & RW_SIMPLIFY_WEAK)
    return simplify_weak_local(p, n, flags);

  return n;
}

static Node *rw_pass(NodePool *p, NodeMemo *memo, Node *n, unsigned flags,
                     bool interned, NodeKind parent) {
  if (arena_failed(p->arena))
    return nullptr;
  unsigned children = formula_arity(n->kind);
  if (!children)
    return interned ? n : pool_intern_input(p, n, n);
  Node *result = (Node *)node_memo_get(memo, (uintptr_t)n);
  if (result)
    return result;

  bool weak = flags & RW_SIMPLIFY_WEAK;
  if (weak && has_boolean_absorber(n, parent, flags & RW_FINITE)) {
    Node *literal = boolean_absorber(n->kind, n->rhs->kind) ? n->rhs : n->lhs;
    result = boolean_absorber(n->kind, literal->kind)
                 ? rw_pass(p, memo, literal, flags, interned, n->kind)
                 : make_const(p, n->kind == NODE_OR);
  } else {
    Node *lhs = rw_pass(p, memo, n->arg, flags, interned, n->kind);
    if (!lhs)
      return nullptr;
    if (weak && (boolean_absorber(n->kind, lhs->kind) ||
                 (n->kind == NODE_G && (flags & RW_NO_GLOBALLY) &&
                  n->arg->kind == NODE_G))) {
      result = lhs;
    } else {
      Node shape = *n;
      shape.arg = lhs;
      if (children == 2)
        shape.rhs = rw_pass(p, memo, n->rhs, flags, interned, n->kind);
      bool unchanged =
          interned && lhs == n->arg && (children != 2 || shape.rhs == n->rhs);
      Node *rebuilt = unchanged ? n : pool_intern_input(p, &shape, n);
      if (rebuilt)
        result = apply_local(p, memo, rebuilt, flags);
    }
  }
  node_memo_put(p->arena, memo, (uintptr_t)n, (uintptr_t)result);
  return arena_failed(p->arena) ? nullptr : result;
}

// Preserve the leftmost diagnostic, visiting a shared subformula only once.
static const char *forbidden_operator(Arena *a, Node *n, unsigned flags,
                                      NodeMemo *seen) {
  unsigned children = formula_arity(n->kind);
  if (!children || arena_failed(a) || node_memo_get(seen, (uintptr_t)n))
    return nullptr;
  node_memo_put(a, seen, (uintptr_t)n, 1);
  if (children == 2) {
    const char *left = forbidden_operator(a, n->lhs, flags, seen);
    if (left)
      return left;
  }
  if (flags & operators[n->kind].flag)
    return operators[n->kind].name;
  if (flags & RW_NNF) {
    if (n->kind == NODE_NOT && n->arg->kind != NODE_AP)
      return "non-atomic negation";
    if (n->kind == NODE_IMPL)
      return "->";
    if (n->kind == NODE_EQUIV)
      return "<->";
  }
  return forbidden_operator(a, children == 2 ? n->rhs : n->arg, flags, seen);
}

Node *apply_rewrites_checked(Arena *a, Node *root, unsigned flags,
                             const char **forbidden) {
  *forbidden = nullptr;
  if (!root || arena_failed(a))
    return nullptr;
  if (!(flags & ~(unsigned)RW_FINITE))
    return root;

  unsigned local = flags & ~(unsigned)(RW_NNF | RW_FINITE);
  unsigned expanding = RW_SIMPLIFY_WEAK | RW_NO_RELEASE | RW_NO_WEAK_UNTIL;
  unsigned restrictions =
      RW_NNF | RW_NO_DERIVED | RW_NO_RELEASE | RW_NO_STRONG_RELEASE;
  bool nnf = flags & RW_NNF;
  bool fold = (flags & expanding) == expanding && !lacks_safety_dual(flags);
  Arena *previous = nullptr;
  int iterations = 0;
  bool done = false;
  while (root && !done) {
    Arena *work = local ? arena_new_child(a, 16384) : a;
    if (!work) {
      arena_mark_failed(a);
      root = nullptr;
      break;
    }
    NodePool pool = {.arena = work};
    // The first pass releases all references to the previous work arena.
    // The second can check for a fixpoint by identity within the same pool.
    for (unsigned step = 0; step < 2 && root && !done; ++step) {
      NodeMemo memo = {0};
      pool.input_arena = !step && !previous ? a : nullptr;
      Node *next;
      if (nnf) {
        next = nnf_cached(&pool, &memo, root, true, flags & RW_FINITE,
                          flags & RW_SIMPLIFY_WEAK);
        nnf = false;
        done = !local;
      } else if (fold) {
        next =
            rw_pass(&pool, &memo, root, RW_SIMPLIFY_WEAK | (flags & RW_FINITE),
                    step != 0, NODE_AP);
        fold = false;
      } else {
        next = rw_pass(&pool, &memo, root, flags, step != 0, NODE_AP);
        done = ++iterations == RW_FIXPOINT_CAP ||
               (step && next &&
                syntax_root(&pool, root) == syntax_root(&pool, next));
      }
      node_memo_free(&memo);
      root = next;
      if (!step) {
        arena_free(previous);
        previous = nullptr;
      }
    }
    pool_free_tables(&pool);
    if (root && done && (flags & restrictions)) {
      NodeMemo seen = {0};
      *forbidden = forbidden_operator(work, root, flags, &seen);
      node_memo_free(&seen);
      if (*forbidden)
        root = nullptr;
    }
    if (arena_failed(work)) {
      arena_mark_failed(a);
      *forbidden = nullptr;
      root = nullptr;
    }
    if (local) {
      previous = work;
      if (root && done)
        arena_take_slabs(a, work);
    }
  }
  arena_free(previous);
  return root;
}

Node *apply_rewrites(Arena *a, Node *root, unsigned flags) {
  const char *forbidden;
  return apply_rewrites_checked(a, root, flags, &forbidden);
}

static void decomp_push(Arena *a, Node ***out, uint32_t *cap, uint32_t *cnt,
                        Node *n) {
  if (*cnt == *cap) {
    uint32_t nc = *cap ? *cap * 2 : 8;
    Node **arr = ARENA_ALLOC_N(a, Node *, nc);
    if (!arr)
      return;
    for (uint32_t i = 0; i < *cnt; i++)
      arr[i] = (*out)[i];
    *out = arr;
    *cap = nc;
  }
  (*out)[(*cnt)++] = n;
}

// Surgical, equivalence-preserving decomposition: split at top-level `&&`, and
// distribute `G`/`X` over `&&` *only along the spine* — `G(a&&b)`→`Ga,Gb`,
// `X(a&&b)`→`Xa,Xb` — never descending into F/U/R/W/M (so e.g. `F G(a&&b)` is
// left intact rather than reshaped to `F(Ga&&Gb)`).
static void decomp_append(Arena *a, Node *f, Node ***out, uint32_t *cap,
                          uint32_t *cnt) {
  if (!f || arena_failed(a))
    return;
  if (f->kind == NODE_AND) {
    decomp_append(a, f->lhs, out, cap, cnt);
    decomp_append(a, f->rhs, out, cap, cnt);
    return;
  }
  if (f->kind == NODE_G || f->kind == NODE_X || f->kind == NODE_X_STRONG) {
    Node **sub = nullptr;
    uint32_t scap = 0, scnt = 0;
    decomp_append(a, f->arg, &sub, &scap, &scnt);
    for (uint32_t i = 0; i < scnt; i++) {
      Node *w = f->kind == NODE_G   ? node_g(a, sub[i])
                : f->kind == NODE_X ? node_x(a, sub[i])
                                    : node_x_strong(a, sub[i]);
      if (!w)
        return;
      decomp_push(a, out, cap, cnt, w);
    }
    return;
  }
  decomp_push(a, out, cap, cnt, f);
}

uint32_t rewrite_decompose(Arena *a, Node *f, Node ***out) {
  Node **arr = nullptr;
  uint32_t cap = 0, cnt = 0;
  decomp_append(a, f, &arr, &cap, &cnt);
  if (arena_failed(a)) {
    *out = nullptr;
    return 0;
  }
  *out = arr;
  return cnt;
}
