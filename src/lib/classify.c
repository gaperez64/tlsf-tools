#include "classify.h"

#include "node_pool.h"
#include "work_stack.h"

#include <assert.h>

// ---------------------------------------------------------------------------
// Single-formula classification
// ---------------------------------------------------------------------------

// F, U and M are the only liveness indicators in NNF.
static FormulaClass classify_node(Arena *a, NodeMemo *memo, const Node *n) {
  typedef struct {
    const Node *node;
    bool pending_right;
  } Frame;
  WORK_STACK(Frame, parents);
  if (!n)
    return FCLASS_SAFETY;
  for (;;) {
    FormulaClass cls;
    if (n->kind == NODE_F || n->kind == NODE_U || n->kind == NODE_M) {
      cls = FCLASS_LIVENESS;
    } else {
      unsigned arity = formula_arity(n->kind);
      if (!arity || (!formula_arity(n->arg->kind) &&
                     (arity == 1 || !formula_arity(n->rhs->kind))))
        cls = FCLASS_SAFETY;
      else if (!(cls = (FormulaClass)node_memo_get(memo, (uintptr_t)n))) {
        if (!WORK_PUSH(parents, a, (Frame){n, arity == 2}))
          return FCLASS_UNKNOWN;
        n = n->arg;
        continue;
      }
    }
    while (parents.count) {
      Frame *f = &WORK_TOP(parents);
      if (f->pending_right && cls == FCLASS_SAFETY) {
        f->pending_right = false;
        n = f->node->rhs;
        break;
      }
      node_memo_put(a, memo, (uintptr_t)f->node, cls);
      if (arena_failed(a))
        return FCLASS_UNKNOWN;
      --parents.count;
    }
    if (!parents.count)
      return cls;
  }
}

FormulaClass classify_formula(Arena *a, const Node *n) {
  NodeMemo memo = {0};
  FormulaClass cls = classify_node(a, &memo, n);
  node_memo_free(&memo);
  return cls;
}

// ---------------------------------------------------------------------------
// Spec-level classification
// ---------------------------------------------------------------------------

static bool fill_classified(Arena *a, NodeMemo *memo, FormulaList *src,
                            ClassifiedFormula **out, uint32_t *count) {
  if (src->count == 0) {
    *out = nullptr;
    *count = 0;
    return true;
  }

  ClassifiedFormula *arr = ARENA_ALLOC_N(a, ClassifiedFormula, src->count);
  if (!arr)
    return false;

  for (uint32_t i = 0; i < src->count; i++) {
    arr[i].formula = src->formulas[i];
    arr[i].cls =
        memo ? classify_node(a, memo, src->formulas[i]) : FCLASS_UNKNOWN;
    if (arena_failed(a))
      return false;
  }

  *out = arr;
  *count = src->count;
  return true;
}

ClassifiedSpec *spec_formula_lists(TlsfSpec *spec, bool classify) {
  assert(spec);

  ClassifiedSpec *cs = ARENA_ALLOC(spec->arena, ClassifiedSpec);
  if (!cs)
    return nullptr;

  NodeMemo memo = {0};
  NodeMemo *cache = classify ? &memo : nullptr;
  bool ok = fill_classified(spec->arena, cache, &spec->guarantee,
                            &cs->guarantees, &cs->guarantee_count) &&
            fill_classified(spec->arena, cache, &spec->assert_, &cs->asserts,
                            &cs->assert_count);
  node_memo_free(&memo);
  if (!ok) {
    arena_mark_failed(spec->arena);
    return nullptr;
  }

  // Environment subsections: just alias the pointer arrays.
  cs->initially = spec->initially.formulas;
  cs->initially_count = spec->initially.count;
  cs->preset = spec->preset.formulas;
  cs->preset_count = spec->preset.count;
  cs->require = spec->require.formulas;
  cs->require_count = spec->require.count;
  cs->assume = spec->assume.formulas;
  cs->assume_count = spec->assume.count;

  return cs;
}

ClassifiedSpec *classify_spec(TlsfSpec *spec) {
  return spec_formula_lists(spec, true);
}
