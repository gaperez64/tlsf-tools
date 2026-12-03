// Exercise the shared printer directly, including strong release and finite
// X[!] before the CLI's finite-trace rewrites eliminate W and M.
#include "../check.h"
#include "print_ltlxba.h"

int main(void) {
  const NodeKind ops[] = {NODE_NOT, NODE_X,  NODE_X_STRONG, NODE_F,     NODE_G,
                          NODE_AND, NODE_OR, NODE_IMPL,     NODE_EQUIV, NODE_W,
                          NODE_U,   NODE_R,  NODE_M};
  Node a = {.kind = NODE_AP, .name = "a"};
  Node b = {.kind = NODE_AP, .name = "b"};
  Node c = {.kind = NODE_AP, .name = "c"};
  for (size_t i = 0; i < sizeof ops / sizeof *ops; i++) {
    for (size_t j = 0; j < sizeof ops / sizeof *ops; j++) {
      Node child = {.kind = ops[j]};
      if (j < 5)
        child.arg = &b;
      else {
        child.lhs = &a;
        child.rhs = &b;
      }
      for (int right = 0; right <= (i >= 5); right++) {
        Node root = {.kind = ops[i]};
        if (i < 5)
          root.arg = &child;
        else {
          root.lhs = right ? &c : &child;
          root.rhs = right ? &child : &c;
        }
        CHECK(print_ltl(stdout, &root, LTL_FMT_LTL, true, true, false));
        for (LtlFormat fmt = LTL_FMT_LTLXBA; fmt <= LTL_FMT_LATEX; fmt++)
          CHECK(print_ltl(stdout, &root, fmt, false, true, false));
      }
    }
  }
}
