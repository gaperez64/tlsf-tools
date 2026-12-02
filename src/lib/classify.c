#include "classify.h"

#include "node_pool.h"

#include <assert.h>

// ---------------------------------------------------------------------------
// Single-formula classification
// ---------------------------------------------------------------------------

// F, U and M are the only liveness indicators in NNF.
static FormulaClass classify_node(Arena *a, NodeMemo *memo, const Node *n) {
  if (!n)
    return FCLASS_SAFETY;
  bool binary = false;
  switch (n->kind) {
  case NODE_F:
  case NODE_U:
  case NODE_M:
    return FCLASS_LIVENESS;
  case NODE_TRUE:
  case NODE_FALSE:
  case NODE_AP:
  case NODE_INT:
    return FCLASS_SAFETY;
  case NODE_AND:
  case NODE_OR:
  case NODE_IMPL:
  case NODE_EQUIV:
  case NODE_R:
  case NODE_W:
    binary = true;
    break;
  case NODE_NOT:
  case NODE_X:
  case NODE_X_STRONG:
  case NODE_G:
    break;
  default:
    assert(false && "classify: unexpected high-level node (run expand first)");
    return FCLASS_SAFETY;
  }
  // Shallow formulas cost less to inspect than to cache.
  if (!formula_arity(n->arg->kind) && (!binary || !formula_arity(n->rhs->kind)))
    return FCLASS_SAFETY;
  FormulaClass cls = (FormulaClass)node_memo_get(memo, (uintptr_t)n);
  if (!cls) {
    cls = classify_node(a, memo, binary ? n->lhs : n->arg);
    if (binary && cls == FCLASS_SAFETY)
      cls = classify_node(a, memo, n->rhs);
    node_memo_put(a, memo, (uintptr_t)n, cls);
  }
  return arena_failed(a) ? FCLASS_UNKNOWN : cls;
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
