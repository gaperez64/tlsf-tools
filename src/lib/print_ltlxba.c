#include "print_ltlxba.h"

#include "section_pattern.h"
#include "node_pool.h"
#include "work_stack.h"

#include <assert.h>
#include <ctype.h>

// TLSF v1.2, Table 1 (arXiv:2303.03839), rows 11–17. Smaller row
// numbers bind tighter. In every dialect &&, || and R associate left, while
// ->, <->, W and U associate right. Mixed ->/<-> operands are grouped
// for readability. Strong release (M) has no row in Table 1.
static int precedence(NodeKind kind) {
  switch (kind) {
  case NODE_NOT:
  case NODE_X:
  case NODE_X_STRONG:
  case NODE_F:
  case NODE_G:
    return 11;
  case NODE_AND:
    return 12;
  case NODE_OR:
    return 13;
  case NODE_IMPL:
  case NODE_EQUIV:
    return 14;
  case NODE_W:
    return 15;
  case NODE_U:
    return 16;
  case NODE_R:
    return 17;
  default:
    assert(false && "operator outside Table 1");
    return 0;
  }
}

static bool needs_parens(NodeKind child, const Node *parent, bool right,
                         bool full) {
  if (child == NODE_AP || child == NODE_TRUE || child == NODE_FALSE)
    return false;
  if (full || !parent)
    return full;
  NodeKind op = parent->kind;
  if (op == NODE_M || child == NODE_M)
    return true;
  int row = precedence(child), parent_row = precedence(op);
  if (row != parent_row)
    return row > parent_row;
  if (parent_row == 11)
    return false; // Stacked unary operators.
  if (child != op)
    return true; // Mixed implication and equivalence.
  bool left_assoc = op == NODE_AND || op == NODE_OR || op == NODE_R;
  return right == left_assoc;
}

// ---------------------------------------------------------------------------
// Dialect spelling tables
// ---------------------------------------------------------------------------

// A memory stream can fail one write without setting ferror().
typedef struct Printer {
  FILE *file;
  bool failed;
} Printer;

static void put_text(Printer *out, const char *text) {
  out->failed |= fputs(text, out->file) == EOF;
}

static void put_char(int c, Printer *out) {
  out->failed |= fputc(c, out->file) == EOF;
}

typedef struct LtlSyntax {
  const char *t_true, *t_false;
  // Unary (spelling includes any required trailing separator).
  const char *op_not, *op_x, *op_xstrong_inf, *op_xstrong_fin, *op_f, *op_g;
  // Binary boolean / temporal (spelling includes surrounding spaces).
  const char *op_and, *op_or, *op_impl, *op_equiv;
  const char *op_u, *op_r, *op_w, *op_m;
  // Atom renderer (handles any escaping the dialect needs).
  void (*emit_atom)(Printer *out, const char *name);
} LtlSyntax;

static void atom_plain(Printer *out, const char *name) { put_text(out, name); }

// Some classic ltl2ba-compatible workflows conventionally lowercase atoms.
// The quoted dialect accepts uppercase TLSF identifiers (including names
// beginning with F/G/X); exact operator names are already forbidden by TLSF.
static void atom_lower(Printer *out, const char *name) {
  for (const char *p = name; *p; p++)
    put_char(tolower((unsigned char)*p), out);
}

// LaTeX math: wrap in \mathit{} and escape underscores; primes pass through.
static void atom_latex(Printer *out, const char *name) {
  put_text(out, "\\mathit{");
  for (const char *p = name; *p; p++) {
    if (*p == '_')
      put_text(out, "\\_");
    else
      put_char(*p, out);
  }
  put_char('}', out);
}

// ASCII LTL (the historical default).
static const LtlSyntax SYNTAX_LTLXBA = {
    .t_true = "true",
    .t_false = "false",
    .op_not = "!",
    .op_x = "X ",
    .op_xstrong_inf = "X ",
    .op_xstrong_fin = "X[!] ",
    .op_f = "F ",
    .op_g = "G ",
    .op_and = " && ",
    .op_or = " || ",
    .op_impl = " -> ",
    .op_equiv = " <-> ",
    .op_u = " U ",
    .op_r = " R ",
    .op_w = " W ",
    .op_m = " M ",
    .emit_atom = atom_plain,
};

// Pure-LTL ASCII spellings (including W, R and M).
// Currently identical to ltlxba; kept distinct so the two can diverge (e.g.
// should ltlxba ever rewrite W for classic ltl2ba).
static const LtlSyntax SYNTAX_LTL = {
    .t_true = "true",
    .t_false = "false",
    .op_not = "!",
    .op_x = "X ",
    .op_xstrong_inf = "X ",
    .op_xstrong_fin = "X[!] ",
    .op_f = "F ",
    .op_g = "G ",
    .op_and = " && ",
    .op_or = " || ",
    .op_impl = " -> ",
    .op_equiv = " <-> ",
    .op_u = " U ",
    .op_r = " R ",
    .op_w = " W ",
    .op_m = " M ",
    .emit_atom = atom_plain,
};

// LaTeX math symbols.
static const LtlSyntax SYNTAX_LATEX = {
    .t_true = "\\top",
    .t_false = "\\bot",
    .op_not = "\\lnot ",
    .op_x = "\\mathsf{X} ",
    .op_xstrong_inf = "\\mathsf{X} ",
    .op_xstrong_fin = "\\mathsf{X}_{!} ",
    .op_f = "\\mathsf{F} ",
    .op_g = "\\mathsf{G} ",
    .op_and = " \\land ",
    .op_or = " \\lor ",
    .op_impl = " \\rightarrow ",
    .op_equiv = " \\leftrightarrow ",
    .op_u = " \\mathbin{\\mathsf{U}} ",
    .op_r = " \\mathbin{\\mathsf{R}} ",
    .op_w = " \\mathbin{\\mathsf{W}} ",
    .op_m = " \\mathbin{\\mathsf{M}} ",
    .emit_atom = atom_latex,
};

static const LtlSyntax *syntax_for(LtlFormat fmt) {
  switch (fmt) {
  case LTL_FMT_LTL:
    return &SYNTAX_LTL;
  case LTL_FMT_LATEX:
    return &SYNTAX_LATEX;
  case LTL_FMT_LTLXBA:
  default:
    return &SYNTAX_LTLXBA;
  }
}

// ---------------------------------------------------------------------------
// Emitter
// ---------------------------------------------------------------------------

static void emit(Printer *out, const Node *n, bool full, bool finite,
                 const LtlSyntax *s) {
  const char *ops[] = {
      [NODE_NOT] = s->op_not,
      [NODE_AND] = s->op_and,
      [NODE_OR] = s->op_or,
      [NODE_IMPL] = s->op_impl,
      [NODE_EQUIV] = s->op_equiv,
      [NODE_X] = s->op_x,
      [NODE_X_STRONG] = finite ? s->op_xstrong_fin : s->op_xstrong_inf,
      [NODE_F] = s->op_f,
      [NODE_G] = s->op_g,
      [NODE_U] = s->op_u,
      [NODE_R] = s->op_r,
      [NODE_W] = s->op_w,
      [NODE_M] = s->op_m,
  };
  typedef struct {
    const Node *node;
    bool paren, pending_rhs;
  } Frame;
  WORK_STACK(Frame, parents);
  const Node *parent = nullptr;
  bool right = false;
  while (!out->failed) {
    unsigned arity = formula_arity(n->kind);
    if (arity) {
      bool paren = needs_parens(n->kind, parent, right, full);
      if (paren)
        put_char('(', out);
      if (arity == 1)
        put_text(out, ops[n->kind]);
      if (!WORK_PUSH(parents, nullptr, (Frame){n, paren, arity == 2})) {
        out->failed = true;
        break;
      }
      parent = n;
      right = arity == 1;
      n = n->arg;
      continue;
    }
    if (n->kind == NODE_AP)
      s->emit_atom(out, n->name);
    else {
      assert(n->kind == NODE_TRUE || n->kind == NODE_FALSE);
      put_text(out, n->kind == NODE_TRUE ? s->t_true : s->t_false);
    }
    while (parents.count) {
      Frame *f = &WORK_TOP(parents);
      if (f->pending_rhs) {
        f->pending_rhs = false;
        parent = f->node;
        put_text(out, ops[parent->kind]);
        right = true;
        n = parent->rhs;
        break;
      }
      if (f->paren)
        put_char(')', out);
      --parents.count;
    }
    if (!parents.count)
      break;
  }
  WORK_FREE(parents);
}

// ---------------------------------------------------------------------------
// Public formula entry points
// ---------------------------------------------------------------------------

bool print_ltl(FILE *out, const Node *root, LtlFormat fmt, bool full_parens,
               bool finite, bool lower_atoms) {
  Printer p = {.file = out};
  LtlSyntax s = *syntax_for(fmt);
  if (lower_atoms)
    s.emit_atom = atom_lower;
  emit(&p, root, full_parens, finite, &s);
  put_char('\n', &p);
  return !p.failed && !ferror(p.file);
}

// ---------------------------------------------------------------------------
// Spec-level formula assembly
// ---------------------------------------------------------------------------

// Build the TLSF specification formula.
//
// Standard (non-strict) semantics — the TLSF default (matches syfco):
//   INITIALLY → ( PRESET ∧ ( (G REQUIRE ∧ ASSUME) → (G ASSERT ∧ GUARANTEE) ) )
//
// Strict semantics — TLSF §3.2:
//   INITIALLY → ( PRESET ∧ (ASSERT W ¬REQUIRE) ∧
//                 ( (G REQUIRE ∧ ASSUME) → GUARANTEE ) )
// The weak-until is over the raw ASSERT/REQUIRE invariants; PRESET is a plain
// step-0 conjunct.  If there is no REQUIRE, ¬REQUIRE is false and the
// weak-until collapses to G ASSERT.
//
// Each section is the conjunction of its formulas; empty parts drop out and
// trivial implications collapse.  The safety/liveness mode selects which
// guarantees appear (and, for liveness, drops the safety-only sections).
//
// Strict-vs-non-strict follows the (possibly overridden) SEMANTICS field.  To
// relax a strict spec to the plain E -> S formula, overwrite the semantics to a
// non-strict one.
Node *build_spec_formula(const TlsfSpec *spec, const ClassifiedSpec *cs,
                         PrintMode mode) {
  bool want_safety = (mode == PRINT_ALL || mode == PRINT_SAFETY);
  bool want_liveness = (mode == PRINT_ALL || mode == PRINT_LIVENESS);
  SectionPatternView view;
  if (!section_pattern_from_classified(&view, spec, cs))
    return nullptr;
  Node *root = section_pattern_to_ltl(&view, want_safety, want_liveness);
  return arena_failed(spec->arena) ? nullptr : root;
}

static void atom_quoted_name(Printer *out, const char *name, bool lower) {
  put_char('"', out);
  for (const char *p = name; *p; p++) {
    if (*p == '"' || *p == '\\')
      put_char('\\', out);
    put_char(lower ? tolower((unsigned char)*p) : (unsigned char)*p, out);
  }
  put_char('"', out);
}

static void atom_quoted(Printer *out, const char *name) {
  atom_quoted_name(out, name, false);
}

static void atom_quoted_lower(Printer *out, const char *name) {
  atom_quoted_name(out, name, true);
}

bool print_quoted_ltl(FILE *out, const Node *root, bool finite,
                      bool lower_atoms) {
  Printer p = {.file = out};
  LtlSyntax s = SYNTAX_LTL;
  s.emit_atom = lower_atoms ? atom_quoted_lower : atom_quoted;
  emit(&p, root, true, finite, &s);
  put_char('\n', &p);
  return !p.failed && !ferror(p.file);
}
