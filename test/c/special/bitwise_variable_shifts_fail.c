#include "smack.h"
#include <assert.h>

// @expect error
// @flag --rewrite-bitwise-ops

int main(void) {
  unsigned n = __VERIFIER_nondet_unsigned_int();
  assume(n < 64);
  int cond = 0;

  unsigned long p = 1UL << n;
  cond = cond || (p == 0);
  cond = cond || (n == 10 && p != 1024);

  unsigned long x = __VERIFIER_nondet_unsigned_long();
  assume(x == 240);
  cond = cond || ((x >> n) > x);

  long s = __VERIFIER_nondet_long();
  assume(s == -8);
  cond = cond || ((s >> n) >= 0);

  unsigned big = __VERIFIER_nondet_unsigned_int();
  assume(big >= 4294967295u);
  unsigned m = big + 3;
  cond = cond || ((1u << m) != 4);
  assert(cond);
  return 0;
}
