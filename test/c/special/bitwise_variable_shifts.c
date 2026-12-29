#include "smack.h"
#include <assert.h>

// @expect verified
// @flag --rewrite-bitwise-ops

int main(void) {
  unsigned n = __VERIFIER_nondet_unsigned_int();
  assume(n < 64);

  // shl: a power of two is never zero, and each amount gives its own power
  unsigned long p = 1UL << n;
  assert(p != 0);
  if (n == 10)
    assert(p == 1024);

  // lshr never makes a value larger
  unsigned long x = __VERIFIER_nondet_unsigned_long();
  assume(x == 240);
  assert((x >> n) <= x);

  // ashr keeps the sign
  long s = __VERIFIER_nondet_long();
  assume(s == -8);
  assert((s >> n) < 0);

  // an amount that wrapped around shifts by its low bits: m is 2 in C, while
  // the unwrapped encoding computes 2^32 + 2
  unsigned big = __VERIFIER_nondet_unsigned_int();
  assume(big >= 4294967295u);
  unsigned m = big + 3;
  assert((1u << m) == 4);
  return 0;
}
