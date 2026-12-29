#include "smack.h"

// @expect verified
// @flag --rewrite-bitwise-ops

typedef unsigned int v4 __attribute__((vector_size(16)));
int main(void) {
  v4 a = {1, 2, 3, 12};
  v4 b = {3, 3, 5, 10};
  v4 c = a & b;
  v4 d = a | b;
  v4 e = a ^ b;
  __VERIFIER_assert(c[0] == 1 && c[3] == 8);
  __VERIFIER_assert(d[1] == 3 && d[3] == 14);
  __VERIFIER_assert(e[2] == 6 && e[3] == 6);
  return 0;
}
