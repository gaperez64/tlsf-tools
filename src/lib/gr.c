#include "gr.h"
#include "ast_walk.h"

// ===========================================================================
// Generalized Reactivity GR(k) recognition.
//
// Every section conjunct must be one of: an initial condition (propositional),
// a safety invariant (G of a transition predicate), or a liveness condition (a
// Boolean combination of G F / F G literals).  The level k is the number of
// distinct antecedents in the CNF of the liveness implication
//
//     (⋀ assumption liveness)  ->  (⋀ guarantee liveness)
//
// over the GF literals, where F G x is treated as ¬G F ¬x.  The antecedent of
// a CNF clause is the set of GF literals occurring negatively in it; k counts
// the distinct antecedent sets.  k = 0 means GR(0) (no liveness).  Returns -1
// outside the fragment (or if the analysis overflows its fixed limits).
// ===========================================================================

#define GR_ATOMS 64
#define GR_CLAUSES 256

// ---------------------------------------------------------------------------
// Structural equality, propositional / transition tests
// ---------------------------------------------------------------------------

static bool node_eq(Arena *arena, const Node *a, const Node *b) {
  typedef struct {
    const Node *a, *b;
  } Pair;
  WORK_STACK(Pair, pending);
  for (;;) {
    if (a != b) {
      if (a->kind != b->kind || (a->kind == NODE_AP && a->name != b->name) ||
          (a->kind == NODE_INT && a->ival != b->ival))
        return false;
      unsigned arity = ast_arity(a);
      if (arity) {
        if (arity == 2 && !WORK_PUSH(pending, arena, (Pair){a->rhs, b->rhs}))
          return false;
        a = a->arg;
        b = b->arg;
        continue;
      }
    }
    if (!pending.count)
      return true;
    Pair f = WORK_POP(pending);
    a = f.a;
    b = f.b;
  }
}

typedef enum { PROPOSITIONAL, TRANSITION, LIVENESS } Fragment;

// Boolean combinations of the leaves admitted by each GR fragment.
static bool in_fragment(Arena *arena, const Node *n, Fragment fragment) {
  typedef struct {
    const Node *node;
    Fragment fragment;
  } Frame;
  WORK_STACK(Frame, pending);
  for (;;) {
    switch (n->kind) {
    case NODE_TRUE:
    case NODE_FALSE:
      break;
    case NODE_AP:
      if (fragment == LIVENESS)
        return false;
      break;
    case NODE_AND:
    case NODE_OR:
    case NODE_IMPL:
    case NODE_EQUIV:
      if (!WORK_PUSH(pending, arena, (Frame){n->rhs, fragment}))
        return false;
      [[fallthrough]];
    case NODE_NOT:
      n = n->arg;
      continue;
    case NODE_X:
    case NODE_X_STRONG:
      if (fragment != TRANSITION)
        return false;
      fragment = PROPOSITIONAL;
      n = n->arg;
      continue;
    case NODE_G:
    case NODE_F:
      if (fragment != LIVENESS ||
          n->arg->kind != (n->kind == NODE_G ? NODE_F : NODE_G))
        return false;
      fragment = TRANSITION;
      n = n->arg->arg;
      continue;
    default:
      return false;
    }
    if (!pending.count)
      return true;
    Frame f = WORK_POP(pending);
    fragment = f.fragment;
    n = f.node;
  }
}

// ---------------------------------------------------------------------------
// Atom table: each atom is GF(base) or GF(!base)
// ---------------------------------------------------------------------------

typedef struct {
  const Node *base;
  bool ineg; // the atom is GF(!base) when true
} Atom;

typedef struct {
  Arena *arena;
  Atom atoms[GR_ATOMS];
  int n;
  bool overflow;
} AtomTab;

static int atom_index(AtomTab *t, const Node *base, bool ineg) {
  for (int i = 0; i < t->n; i++)
    if (t->atoms[i].ineg == ineg && node_eq(t->arena, t->atoms[i].base, base))
      return i;
  if (t->n >= GR_ATOMS) {
    t->overflow = true;
    return -1;
  }
  t->atoms[t->n] = (Atom){base, ineg};
  return t->n++;
}

// If n is a GF/FG literal, set *idx to its atom and *lneg to whether the
// literal is negated (true for F G, which is ¬GF¬).  Returns false otherwise.
static bool literal(const Node *n, AtomTab *t, int *idx, bool *lneg) {
  if (n->kind == NODE_G && n->arg->kind == NODE_F) {
    const Node *m = n->arg->arg; // GF m
    if (!in_fragment(t->arena, m, TRANSITION))
      return false;
    if (m->kind == NODE_NOT)
      *idx = atom_index(t, m->arg, true);
    else
      *idx = atom_index(t, m, false);
    *lneg = false;
    return true;
  }
  if (n->kind == NODE_F && n->arg->kind == NODE_G) {
    const Node *m = n->arg->arg; // FG m = ¬GF¬m
    if (!in_fragment(t->arena, m, TRANSITION))
      return false;
    if (m->kind == NODE_NOT)
      *idx = atom_index(t, m->arg, false); // GF(¬¬x)=GF x
    else
      *idx = atom_index(t, m, true); // GF(¬m)
    *lneg = true;
    return true;
  }
  return false;
}

// ---------------------------------------------------------------------------
// CNF over the atoms, clauses as (positive, negative) bitmasks
// ---------------------------------------------------------------------------

typedef struct {
  uint64_t pos, neg;
} Clause;

typedef struct {
  Clause cl[GR_CLAUSES];
  int n;
  bool overflow;
} Cnf;

static void cnf_true(Cnf *c) {
  c->n = 0;
  c->overflow = false;
}

static void cnf_add(Cnf *c, Clause k) {
  if (k.pos & k.neg)
    return; // tautology
  for (int i = 0; i < c->n; i++)
    if (c->cl[i].pos == k.pos && c->cl[i].neg == k.neg)
      return; // duplicate
  if (c->n >= GR_CLAUSES) {
    c->overflow = true;
    return;
  }
  c->cl[c->n++] = k;
}

static void cnf_false(Cnf *c) {
  cnf_true(c);
  cnf_add(c, (Clause){0, 0});
}

// dst = a ∧ b
static void cnf_and(Cnf *dst, const Cnf *a, const Cnf *b) {
  cnf_true(dst);
  for (int i = 0; i < a->n; i++)
    cnf_add(dst, a->cl[i]);
  for (int i = 0; i < b->n; i++)
    cnf_add(dst, b->cl[i]);
  if (a->overflow || b->overflow)
    dst->overflow = true;
}

// dst = a ∨ b  (distribution)
static void cnf_or(Cnf *dst, const Cnf *a, const Cnf *b) {
  cnf_true(dst);
  for (int i = 0; i < a->n; i++)
    for (int j = 0; j < b->n; j++)
      cnf_add(dst, (Clause){a->cl[i].pos | b->cl[j].pos,
                            a->cl[i].neg | b->cl[j].neg});
  if (a->overflow || b->overflow)
    dst->overflow = true;
}

// CNF of `n` under polarity `pos` (n is a Boolean combination of GF/FG).
static void cnf_of(const Node *n, bool pos, AtomTab *t, Cnf *out) {
  enum Combine { EVAL, CONJUNCTION, DISJUNCTION };
  typedef struct {
    const Node *node;
    bool pos;
    enum Combine combine;
  } Task;
  WORK_STACK(Task, pending);
  WORK_STACK_N(Cnf, values, 1);
  Task task = {n, pos, EVAL};
  for (;;) {
    if (task.combine != EVAL) {
      Cnf right = *out;
      const Cnf *left = &WORK_POP(values);
      if (task.combine == CONJUNCTION)
        cnf_and(out, left, &right);
      else
        cnf_or(out, left, &right);
    } else {
      n = task.node;
      pos = task.pos;
      int idx;
      bool lneg;
      if (literal(n, t, &idx, &lneg)) {
        cnf_true(out);
        if (idx < 0)
          out->overflow = true;
        else
          cnf_add(out, (lneg ^ !pos) ? (Clause){0, 1ull << idx}
                                     : (Clause){1ull << idx, 0});
      } else if (n->kind == NODE_TRUE || n->kind == NODE_FALSE) {
        if ((n->kind == NODE_TRUE) == pos)
          cnf_true(out);
        else
          cnf_false(out);
      } else if (n->kind == NODE_NOT) {
        task = (Task){n->arg, !pos, EVAL};
        continue;
      } else {
        if (n->kind != NODE_AND && n->kind != NODE_OR && n->kind != NODE_IMPL &&
            n->kind != NODE_EQUIV)
          goto fail;
        bool conj = n->kind == NODE_AND || n->kind == NODE_EQUIV;
        enum Combine op = conj == pos ? CONJUNCTION : DISJUNCTION;
        if (!WORK_PUSH(pending, t->arena, (Task){.combine = op}))
          goto fail;
        if (n->kind == NODE_EQUIV) {
          enum Combine inner = pos ? DISJUNCTION : CONJUNCTION;
          // (¬a∨b)∧(¬b∨a), or (a∧¬b)∨(¬a∧b).
          if (!WORK_PUSH(pending, t->arena, (Task){.combine = inner}) ||
              !WORK_PUSH(pending, t->arena,
                         (Task){pos ? n->lhs : n->rhs, true, EVAL}) ||
              !WORK_PUSH(pending, t->arena,
                         (Task){pos ? n->rhs : n->lhs, false, EVAL}) ||
              !WORK_PUSH(pending, t->arena, (Task){.combine = inner}))
            goto fail;
        }
        if (!WORK_PUSH(pending, t->arena, (Task){n->rhs, pos, EVAL}))
          goto fail;
        task = (Task){
            n->lhs,
            (n->kind == NODE_IMPL || n->kind == NODE_EQUIV) ? !pos : pos, EVAL};
        continue;
      }
    }
    if (!pending.count)
      return;
    task = WORK_POP(pending);
    if (task.combine == EVAL && !WORK_PUSH(values, t->arena, *out))
      goto fail;
  }
fail:
  cnf_true(out);
  out->overflow = true;
}

// ===========================================================================
// Fragment classification & liveness collection
// ===========================================================================

// 0 = no liveness (init/safety), 1 = liveness (set *live), -1 = not in
// fragment.
static int classify_general(Arena *arena, const Node *n, const Node **live) {
  if (in_fragment(arena, n, PROPOSITIONAL))
    return 0;
  if (in_fragment(arena, n, LIVENESS)) {
    *live = n;
    return 1;
  }
  if (n->kind == NODE_G && in_fragment(arena, n->arg, TRANSITION))
    return 0; // safety
  return -1;
}

// Invariant section conjunct: the formula f stands for G f.
static int classify_invariant(TlsfSpec *sp, const Node *f, const Node **live) {
  for (;;) {
    if (in_fragment(sp->arena, f, TRANSITION))
      return 0; // G(transition) safety
    if (in_fragment(sp->arena, f, LIVENESS)) {
      *live = f; // G of a stable liveness combination is the combination
      return 1;
    }
    if (f->kind == NODE_F && in_fragment(sp->arena, f->arg, TRANSITION)) {
      *live = node_g(sp->arena, (Node *)f); // G F b
      return 1;
    }
    if (f->kind != NODE_G)
      return -1;
    f = f->arg;
  }
}

// Push G through conjunction (G(x ∧ y) = G x ∧ G y) and collapse G(G x)=G x,
// so compact generalized-Büchi like G(F a ∧ F b) becomes G F a ∧ G F b.
static Node *gnorm(Arena *a, const Node *n) {
  if (!n || arena_failed(a))
    return nullptr;
  typedef struct {
    const Node *node;
    Node *right;
    bool globally;
  } Frame;
  WORK_STACK(Frame, parents);
  bool globally = false;
  Node *result;
  for (;;) {
    // Carry G down a conjunction, coalescing any nested G on the way.
    while (n->kind == NODE_G) {
      globally = true;
      n = n->arg;
    }
    unsigned arity = ast_arity(n);
    if (arity) {
      if (!WORK_PUSH(parents, a, (Frame){n, nullptr, globally}))
        return nullptr;
      globally &= n->kind == NODE_AND;
      n = arity == 2 ? n->rhs : n->arg;
      continue;
    }
    result = globally ? node_g(a, (Node *)n) : (Node *)n;
    while (result && parents.count) {
      Frame *f = &WORK_TOP(parents);
      n = f->node;
      if (ast_arity(n) == 2 && !f->right) {
        f->right = result;
        globally = f->globally && n->kind == NODE_AND;
        n = n->lhs;
        break;
      }
      if (n->arg == result && (!f->right || f->right == n->rhs))
        result = (Node *)n;
      else {
        Node *op = ARENA_ALLOC(a, Node);
        if (!op)
          return nullptr;
        op->kind = n->kind;
        op->arg = result;
        if (f->right)
          op->rhs = f->right;
        result = op;
      }
      if (f->globally && n->kind != NODE_AND)
        result = node_g(a, result);
      --parents.count;
    }
    if (!parents.count || !result)
      return result;
  }
}

// ===========================================================================

int gr_level(TlsfSpec *spec) {
  const Node *env_live[GR_CLAUSES];
  const Node *sys_live[GR_CLAUSES];
  int n_env = 0, n_sys = 0;

#define COLLECT(formula, is_sys, classify_call)                                \
  do {                                                                         \
    const Node *_l = nullptr;                                                  \
    int _r = (classify_call);                                                  \
    if (_r < 0 || arena_failed(spec->arena))                                   \
      return -1;                                                               \
    if (_r == 1) {                                                             \
      if ((is_sys) ? n_sys >= GR_CLAUSES : n_env >= GR_CLAUSES)                \
        return -1;                                                             \
      if (is_sys)                                                              \
        sys_live[n_sys++] = _l;                                                \
      else                                                                     \
        env_live[n_env++] = _l;                                                \
    }                                                                          \
  } while (0)

  // Flatten each section's formulas into conjuncts and classify them.
#define WALK(list, is_sys, SECKIND)                                            \
  for (uint32_t _i = 0; _i < (list).count; _i++) {                             \
    WORK_STACK(const Node *, pending);                                         \
    const Node *normalized = gnorm(spec->arena, (list).formulas[_i]);          \
    if (!WORK_PUSH(pending, spec->arena, normalized))                          \
      return -1;                                                               \
    while (pending.count) {                                                    \
      const Node *_n = WORK_POP(pending);                                      \
      if (!_n)                                                                 \
        return -1;                                                             \
      if (_n->kind == NODE_AND) {                                              \
        if (!WORK_PUSH(pending, spec->arena, _n->lhs) ||                       \
            !WORK_PUSH(pending, spec->arena, _n->rhs))                         \
          return -1;                                                           \
        continue;                                                              \
      }                                                                        \
      if ((SECKIND) == 0)                                                      \
        COLLECT(_n, is_sys,                                                    \
                in_fragment(spec->arena, _n, PROPOSITIONAL) ? 0 : -1);         \
      else if ((SECKIND) == 1)                                                 \
        COLLECT(_n, is_sys, classify_general(spec->arena, _n, &_l));           \
      else                                                                     \
        COLLECT(_n, is_sys, classify_invariant(spec, _n, &_l));                \
    }                                                                          \
  }

  WALK(spec->initially, false, 0);
  WALK(spec->preset, true, 0);
  WALK(spec->require, false, 2);
  WALK(spec->assert_, true, 2);
  WALK(spec->assume, false, 1);
  WALK(spec->guarantee, true, 1);
#undef WALK
#undef COLLECT

  // Build CNF of  (⋀ env_live) -> (⋀ sys_live).
  AtomTab t = {.arena = spec->arena};
  Cnf cnf_b;
  cnf_true(&cnf_b);
  for (int i = 0; i < n_sys; i++) {
    Cnf tmp, acc;
    cnf_of(sys_live[i], true, &t, &tmp);
    cnf_and(&acc, &cnf_b, &tmp);
    cnf_b = acc;
  }

  Cnf cnf_not_a;
  cnf_false(&cnf_not_a); // ¬(empty conjunction) = false
  for (int i = 0; i < n_env; i++) {
    Cnf tmp, acc;
    cnf_of(env_live[i], false, &t, &tmp);
    cnf_or(&acc, &cnf_not_a, &tmp);
    cnf_not_a = acc;
  }

  Cnf result;
  cnf_or(&result, &cnf_not_a, &cnf_b);

  if (t.overflow || cnf_b.overflow || cnf_not_a.overflow || result.overflow)
    return -1;

  // k = number of distinct antecedents (negative-literal masks).
  uint64_t seen[GR_CLAUSES];
  int k = 0;
  for (int i = 0; i < result.n; i++) {
    uint64_t a = result.cl[i].neg;
    bool found = false;
    for (int j = 0; j < k && !found; j++)
      found = seen[j] == a;
    if (!found)
      seen[k++] = a;
  }
  return k;
}
