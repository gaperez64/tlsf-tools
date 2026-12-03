#ifndef TLSF_REWRITE_H
#define TLSF_REWRITE_H

/// rewrite.h — meaning-preserving LTL formula transformations.
///
/// These operate on a fully-expanded formula tree (no high-level nodes) and
/// mirror the corresponding `syfco` transformations.  Each pass allocates new
/// nodes from the arena; the input tree is left untouched.  Every transform is
/// equivalence-preserving, so the rewritten formula can be checked against the
/// original on sampled words with the independent direct-semantics evaluator.
///
/// Operator replacement:
///   RW_NO_WEAK_UNTIL : eliminate W using available operators
///   RW_NO_RELEASE    : eliminate R using available operators
///   RW_NO_STRONG_RELEASE : a M b => b U (a && b)
///   RW_NO_FINALLY    : F a   => true U a
///   RW_NO_GLOBALLY   : G a   => false R a, a W false, or a trace-specific
///   encoding
/// Push inwards:
///   RW_PUSH_G_IN     : G(a && b) => G a && G b
///   RW_PUSH_F_IN     : F(a || b) => F a || F b
///   RW_PUSH_X_IN     : X(a && b) => X a && X b,  X(a || b) => X a || X b
/// Pull outwards:
///   RW_PULL_G_OUT    : G a && G b => G(a && b)
///   RW_PULL_F_OUT    : F a || F b => F(a || b)
///   RW_PULL_X_OUT    : X a && X b => X(a && b),  X a || X b => X(a || b)
/// Other:
///   RW_NNF           : convert to negation normal form (applied first)
///   RW_SIMPLIFY_WEAK : constant folding / redundancy removal (`syfco -s0`)
///
/// `syfco -s1` (strong simplify) is the combination
///   RW_SIMPLIFY_WEAK | RW_NNF | RW_NO_WEAK_UNTIL | RW_NO_RELEASE |
///   RW_PULL_G_OUT | RW_PULL_F_OUT | RW_PULL_X_OUT
/// (see RW_STRONG_SIMPLIFY).

#include "tlsf/arena.h"
#include "tlsf/ast.h"

typedef enum RewriteFlags {
  RW_NONE = 0,
  RW_NNF = 1u << 0,
  RW_NO_WEAK_UNTIL = 1u << 1,
  RW_NO_RELEASE = 1u << 2,
  RW_NO_FINALLY = 1u << 3,
  RW_NO_GLOBALLY = 1u << 4,
  RW_PUSH_G_IN = 1u << 5,
  RW_PUSH_F_IN = 1u << 6,
  RW_PUSH_X_IN = 1u << 7,
  RW_PULL_G_OUT = 1u << 8,
  RW_PULL_F_OUT = 1u << 9,
  RW_PULL_X_OUT = 1u << 10,
  RW_SIMPLIFY_WEAK = 1u << 11,
  RW_NO_STRONG_RELEASE = 1u << 12,
  RW_FINITE = 1u << 13, ///< Use finite-word next semantics.

  /// `syfco -nd`: replace weak-until, finally and globally.
  RW_NO_DERIVED = RW_NO_WEAK_UNTIL | RW_NO_FINALLY | RW_NO_GLOBALLY,

  /// `syfco -s1`: weak-simplify, NNF, then the standard replace/pull set.
  RW_STRONG_SIMPLIFY = RW_SIMPLIFY_WEAK | RW_NNF | RW_NO_WEAK_UNTIL |
                       RW_NO_RELEASE | RW_PULL_G_OUT | RW_PULL_F_OUT |
                       RW_PULL_X_OUT,
} RewriteFlags;

/// Apply the selected transformations to `root` and return the result.
/// `flags` is a bitwise-or of RewriteFlags.  Returns nullptr on OOM or an
/// operator that cannot be eliminated under the requested restrictions.
/// If `flags == RW_NONE` the input is returned unchanged.
[[nodiscard]] Node *apply_rewrites(Arena *a, Node *root, unsigned flags);

/// As above, setting *forbidden to the surviving operator or nullptr.
[[nodiscard]] Node *apply_rewrites_checked(Arena *a, Node *root, unsigned flags,
                                           const char **forbidden);

/// Equivalence-preserving decomposition: push G/X inward over `&&`
/// (G(a&&b)=Ga&&Gb, X(a&&b)=Xa&&Xb) to a fixpoint, then split at the top-level
/// `&&`.  Writes an arena array of the conjuncts to `*out` and returns the
/// count (>= 1).  The conjunction of the results is equivalent to `f`.
[[nodiscard]] uint32_t rewrite_decompose(Arena *a, Node *f, Node ***out);

#endif // TLSF_REWRITE_H
