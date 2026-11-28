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
  return 0;
}
