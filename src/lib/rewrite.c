#include "rewrite.h"

#include "formula_equal.h"
#include "nnf.h"

#include <assert.h>

// Cap on fixpoint iterations.  Reaching it is only possible if mutually
// inverse passes (e.g. push-in and pull-out of the same operator) are both
// requested; the cap guarantees termination in that ill-posed case.
#define RW_FIXPOINT_CAP 200

static bool is_true(const Node *n) { return n->kind == NODE_TRUE; }
static bool is_false(const Node *n) { return n->kind == NODE_FALSE; }

// ---------------------------------------------------------------------------
// Weak simplification (syfco -s0): constant folding and redundancy removal.
// Children are already simplified (this is applied bottom-up).  Every rule is
// equivalence-preserving.
// ---------------------------------------------------------------------------

static Node *simplify_weak_local(Arena *a, Node *n, unsigned flags) {
  switch (n->kind) {
  case NODE_NOT:
    if (is_true(n->arg))
      return node_false(a);
    if (is_false(n->arg))
      return node_true(a);
    if (n->arg->kind == NODE_NOT)
      return n->arg->arg; // !!x = x
    return n;

  case NODE_AND:
    if (is_false(n->lhs) || is_false(n->rhs))
      return node_false(a);
    if (is_true(n->lhs))
      return n->rhs;
    if (is_true(n->rhs))
      return n->lhs;
    if (formula_equal(n->lhs, n->rhs, false))
      return n->lhs;
    return n;

  case NODE_OR:
    if (is_true(n->lhs) || is_true(n->rhs))
      return node_true(a);
    if (is_false(n->lhs))
      return n->rhs;
    if (is_false(n->rhs))
      return n->lhs;
    if (formula_equal(n->lhs, n->rhs, false))
      return n->lhs;
    return n;

  case NODE_IMPL:
    if (is_false(n->lhs) || is_true(n->rhs))
      return node_true(a);
    if (is_true(n->lhs))
      return n->rhs;
    if (is_false(n->rhs))
      return node_not(a, n->lhs);
    return n;

  case NODE_EQUIV:
    if (is_true(n->lhs))
      return n->rhs;
    if (is_true(n->rhs))
      return n->lhs;
    if (is_false(n->lhs))
      return node_not(a, n->rhs);
    if (is_false(n->rhs))
      return node_not(a, n->lhs);
    if (formula_equal(n->lhs, n->rhs, false))
      return node_true(a);
    return n;

  case NODE_X:
    if (is_true(n->arg))
      return node_true(a);
    // Weak next is true at the end of a finite word, even for false.
    if (!(flags & RW_FINITE) && is_false(n->arg))
      return node_false(a);
    return n;

  case NODE_X_STRONG:
    // X[!] false = false; X[!] true is NOT true on finite words (the last
    // position has no successor), so it is left as is.
    if (is_false(n->arg))
      return node_false(a);
    return n;

  case NODE_F:
    if (is_true(n->arg))
      return node_true(a);
    if (is_false(n->arg))
      return node_false(a);
    if (n->arg->kind == NODE_F)
      return n->arg; // F F x = F x
    return n;

  case NODE_G:
    if (is_true(n->arg))
      return node_true(a);
    if (is_false(n->arg))
      return node_false(a);
    if (n->arg->kind == NODE_G)
      return n->arg; // G G x = G x
    return n;

  case NODE_U: // a U b
    if (is_true(n->rhs))
      return node_true(a);
    if (is_false(n->rhs))
      return node_false(a);
    if (is_false(n->lhs))
      return n->rhs; // false U b = b
    if (!(flags & RW_NO_FINALLY) && is_true(n->lhs))
      return node_f(a, n->rhs); // true U b = F b
    return n;

  case NODE_R: // a R b
    if (is_false(n->rhs))
      return node_false(a);
    if (is_true(n->rhs))
      return node_true(a);
    if (!(flags & RW_NO_GLOBALLY) && is_false(n->lhs))
      return node_g(a, n->rhs); // false R b = G b
    if (is_true(n->lhs))
      return n->rhs; // true R b = b
    return n;

  case NODE_W: // a W b
    if (is_true(n->lhs))
      return node_true(a); // true W b = true
    if (is_true(n->rhs))
      return node_true(a);
    if (is_false(n->lhs))
      return n->rhs; // false W b = b
    if (!(flags & RW_NO_GLOBALLY) && is_false(n->rhs))
      return node_g(a, n->lhs); // a W false = G a
    return n;

  case NODE_M: // a M b (strong release)
    if (is_false(n->rhs))
      return node_false(a); // a M false = false
    if (is_false(n->lhs))
      return node_false(a); // false M b = false
    if (is_true(n->rhs))
      return (flags & RW_NO_FINALLY) ? node_u(a, node_true(a), n->lhs)
                                     : node_f(a, n->lhs); // a M true = F a
    if (is_true(n->lhs))
      return n->rhs; // true M b = b
    return n;

  default:
    return n;
  }
}

// A finite weak next of false holds exactly at the last position.
static Node *last_position(Arena *a) { return node_x(a, node_false(a)); }

// The infinite NNF fragment without G, R and W has no general safety dual.
// Leave such roots in place until enclosing Boolean folds and the final check.
static bool lacks_safety_dual(unsigned flags) {
  unsigned needed = RW_NNF | RW_NO_GLOBALLY | RW_NO_RELEASE | RW_NO_WEAK_UNTIL;
  return !(flags & RW_FINITE) && (flags & needed) == needed;
}

static Node *globally_form(Arena *a, Node *arg, unsigned flags) {
  if (!(flags & RW_NO_GLOBALLY))
    return node_g(a, arg);
  if (!(flags & RW_NO_RELEASE))
    return node_r(a, node_false(a), arg);
  if (!(flags & RW_NO_WEAK_UNTIL))
    return node_w(a, arg, node_false(a));
  if (flags & RW_FINITE)
    return node_u(a, arg, node_and(a, last_position(a), arg));
  assert(!(flags & RW_NNF));
  Node *neg = node_not(a, arg);
  return node_not(a, (flags & RW_NO_FINALLY) ? node_u(a, node_true(a), neg)
                                             : node_f(a, neg));
}

static Node *apply_local(Arena *a, Node *n, unsigned flags) {
  if ((flags & RW_NO_WEAK_UNTIL) && n->kind == NODE_W) {
    Node *l = n->lhs, *r = n->rhs;
    if (lacks_safety_dual(flags))
      return formula_equal(l, r, false) ? l : simplify_weak_local(a, n, flags);
    if ((flags & RW_FINITE) && (flags & RW_NO_GLOBALLY) &&
        (flags & RW_NO_RELEASE)) {
      Node *end = node_and(a, last_position(a), l);
      return node_u(a, l, node_or(a, r, end));
    }
    Node *always = globally_form(a, l, flags);
    return node_or(a, node_u(a, l, r), always);
  }
  if ((flags & RW_NO_RELEASE) && n->kind == NODE_R) {
    Node *l = n->lhs, *r = n->rhs;
    if (!(flags & RW_NO_WEAK_UNTIL))
      return node_w(a, r, node_and(a, l, r));
    if (!(flags & RW_NO_GLOBALLY)) {
      Node *always = node_g(a, r);
      // The until branch would fold to false. Avoid copying r into it.
      if ((flags & RW_SIMPLIFY_WEAK) && is_false(l))
        return always;
      return node_or(a, node_u(a, r, node_and(a, l, r)), always);
    }
    if (flags & RW_FINITE)
      return node_u(a, r, node_and(a, r, node_or(a, last_position(a), l)));
    if (flags & RW_NNF)
      return formula_equal(l, r, false) ? l : simplify_weak_local(a, n, flags);
    return node_not(a, node_u(a, node_not(a, l), node_not(a, r)));
  }
  if ((flags & RW_NO_STRONG_RELEASE) && n->kind == NODE_M)
    return node_u(a, n->rhs, node_and(a, n->lhs, n->rhs));
  if ((flags & RW_NO_FINALLY) && n->kind == NODE_F)
    return node_u(a, node_true(a), n->arg);
  if ((flags & RW_NO_GLOBALLY) && n->kind == NODE_G)
    return lacks_safety_dual(flags) ? simplify_weak_local(a, n, flags)
                                    : globally_form(a, n->arg, flags);

  // Push inwards.
  if ((flags & RW_PUSH_G_IN) && n->kind == NODE_G && n->arg->kind == NODE_AND) {
    Node *r = node_g(a, n->arg->rhs);
    Node *l = node_g(a, n->arg->lhs);
    return node_and(a, l, r);
  }
  if ((flags & RW_PUSH_F_IN) && n->kind == NODE_F && n->arg->kind == NODE_OR) {
    Node *r = node_f(a, n->arg->rhs);
    Node *l = node_f(a, n->arg->lhs);
    return node_or(a, l, r);
  }
  if ((flags & RW_PUSH_X_IN) && n->kind == NODE_X &&
      (n->arg->kind == NODE_AND || n->arg->kind == NODE_OR)) {
    Node *c = n->arg;
    Node *l = node_x(a, c->lhs);
    Node *r = node_x(a, c->rhs);
    return c->kind == NODE_AND ? node_and(a, l, r) : node_or(a, l, r);
  }

  // Pull outwards.
  if (!(flags & RW_NO_GLOBALLY) && (flags & RW_PULL_G_OUT) &&
      n->kind == NODE_AND && n->lhs->kind == NODE_G && n->rhs->kind == NODE_G)
    return node_g(a, node_and(a, n->lhs->arg, n->rhs->arg));
  if (!(flags & RW_NO_FINALLY) && (flags & RW_PULL_F_OUT) &&
      n->kind == NODE_OR && n->lhs->kind == NODE_F && n->rhs->kind == NODE_F)
    return node_f(a, node_or(a, n->lhs->arg, n->rhs->arg));
  if ((flags & RW_PULL_X_OUT) && (n->kind == NODE_AND || n->kind == NODE_OR) &&
      n->lhs->kind == NODE_X && n->rhs->kind == NODE_X) {
    Node *inner = n->kind == NODE_AND ? node_and(a, n->lhs->arg, n->rhs->arg)
                                      : node_or(a, n->lhs->arg, n->rhs->arg);
    return node_x(a, inner);
  }

  // Fold constants only into operators available in the target fragment.
  if (flags & RW_SIMPLIFY_WEAK)
    return simplify_weak_local(a, n, flags);

  return n;
}

static const struct {
  unsigned flag;
  const char *name;
} exclusions[NODE_KIND_COUNT] = {
    [NODE_G] = {RW_NO_GLOBALLY, "G"},       [NODE_F] = {RW_NO_FINALLY, "F"},
    [NODE_R] = {RW_NO_RELEASE, "R"},        [NODE_W] = {RW_NO_WEAK_UNTIL, "W"},
    [NODE_M] = {RW_NO_STRONG_RELEASE, "M"},
};

// Bottom-up single traversal: rewrite children, then apply the local rule.
static Node *rw_pass(Arena *a, Node *n, unsigned flags) {
  if (!n || arena_failed(a))
    return nullptr;
  Node *t;
  // Sequence sibling allocations in GCC's historical right-first order.
  switch (n->kind) {
  case NODE_TRUE:
  case NODE_FALSE:
  case NODE_AP:
  case NODE_INT:
    return n;
  case NODE_NOT:
    t = node_not(a, rw_pass(a, n->arg, flags));
    break;
  case NODE_X:
    t = node_x(a, rw_pass(a, n->arg, flags));
    break;
  case NODE_X_STRONG:
    t = node_x_strong(a, rw_pass(a, n->arg, flags));
    break;
  case NODE_F:
    t = node_f(a, rw_pass(a, n->arg, flags));
    break;
  case NODE_G:
    // Fold G G before lowering the inner G duplicates its operand.
    if ((flags & RW_SIMPLIFY_WEAK) && (flags & RW_NO_GLOBALLY) &&
        n->arg->kind == NODE_G)
      return rw_pass(a, n->arg, flags);
    t = node_g(a, rw_pass(a, n->arg, flags));
    break;
  case NODE_AND: {
    Node *r = rw_pass(a, n->rhs, flags);
    Node *l = rw_pass(a, n->lhs, flags);
    t = node_and(a, l, r);
    break;
  }
  case NODE_OR: {
    Node *r = rw_pass(a, n->rhs, flags);
    Node *l = rw_pass(a, n->lhs, flags);
    t = node_or(a, l, r);
    break;
  }
  case NODE_IMPL: {
    Node *r = rw_pass(a, n->rhs, flags);
    Node *l = rw_pass(a, n->lhs, flags);
    t = node_impl(a, l, r);
    break;
  }
  case NODE_EQUIV: {
    Node *r = rw_pass(a, n->rhs, flags);
    Node *l = rw_pass(a, n->lhs, flags);
    t = node_equiv(a, l, r);
    break;
  }
  case NODE_U: {
    Node *r = rw_pass(a, n->rhs, flags);
    Node *l = rw_pass(a, n->lhs, flags);
    t = node_u(a, l, r);
    break;
  }
  case NODE_R: {
    Node *r = rw_pass(a, n->rhs, flags);
    Node *l = rw_pass(a, n->lhs, flags);
    t = node_r(a, l, r);
    break;
  }
  case NODE_W: {
    Node *r = rw_pass(a, n->rhs, flags);
    Node *l = rw_pass(a, n->lhs, flags);
    t = node_w(a, l, r);
    break;
  }
  case NODE_M: {
    Node *r = rw_pass(a, n->rhs, flags);
    Node *l = rw_pass(a, n->lhs, flags);
    t = node_m(a, l, r);
    break;
  }
  default:
    assert(false && "rewrite: unexpected high-level node");
    return n;
  }
  if (!t)
    return nullptr;
  node_copy_bounded(t, n);
  return apply_local(a, t, flags);
}

// Check the finished tree independently of which rewrite (or cap) produced it.
static const char *forbidden_operator(const Node *n, unsigned flags) {
  if (flags & exclusions[n->kind].flag)
    return exclusions[n->kind].name;
  switch (n->kind) {
  case NODE_NOT:
    if ((flags & RW_NNF) && n->arg->kind != NODE_AP)
      return "non-atomic negation";
    [[fallthrough]];
  case NODE_G:
  case NODE_F:
  case NODE_X:
  case NODE_X_STRONG:
    return forbidden_operator(n->arg, flags);
  case NODE_R:
  case NODE_W:
  case NODE_M:
  case NODE_IMPL:
  case NODE_EQUIV:
  case NODE_U:
  case NODE_AND:
  case NODE_OR: {
    if (n->kind == NODE_IMPL && (flags & RW_NNF))
      return "->";
    if (n->kind == NODE_EQUIV && (flags & RW_NNF))
      return "<->";
    const char *left = forbidden_operator(n->lhs, flags);
    return left ? left : forbidden_operator(n->rhs, flags);
  }
  default:
    return nullptr;
  }
}

Node *apply_rewrites_checked(Arena *a, Node *root, unsigned flags,
                             const char **forbidden) {
  *forbidden = nullptr;
  if (!root || arena_failed(a))
    return nullptr;
  if (flags == RW_NONE)
    return root;

  // NNF first (matches syfco -s1 ordering and eliminates ->/<->).
  if (flags & RW_NNF) {
    root = to_nnf(a, root, true, flags & RW_FINITE);
    if (!root)
      return nullptr;
  }

  unsigned local = flags & ~(unsigned)(RW_NNF | RW_FINITE);
  for (int it = 0; local && it < RW_FIXPOINT_CAP; it++) {
    Node *next = rw_pass(a, root, flags);
    if (!next || arena_failed(a))
      return nullptr;
    bool stable = formula_equal(next, root, false);
    root = next;
    if (stable)
      break;
  }
  if (flags & (RW_NNF | RW_NO_DERIVED | RW_NO_RELEASE | RW_NO_STRONG_RELEASE))
    *forbidden = forbidden_operator(root, flags);
  return *forbidden ? nullptr : root;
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
