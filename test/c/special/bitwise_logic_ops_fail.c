#include "smack.h"
#include <assert.h>

// @expect error
// @flag --rewrite-bitwise-ops

int main(void) {
  unsigned long x = __VERIFIER_nondet_unsigned_long();
  assume(x == 64);
  int cond = 0;
  cond = cond || ((x & (x - 1)) != 0);
  cond = cond || ((x | 1) != 65);
  cond = cond || ((x ^ 96) != 32);

  unsigned char c = __VERIFIER_nondet_unsigned_char();
  cond = cond || ((c & 15) != c % 16);
  cond = cond || ((c | 240) < 240);

  unsigned long y = __VERIFIER_nondet_unsigned_long();
  assume(y == 0x1234);
  cond = cond || ((y & 0xFF0) != 0x230);
  cond = cond || ((y | 0x8000) != 0x9234);
  cond = cond || ((y ^ 0x0F0F) != 0x1D3B);

  long n = __VERIFIER_nondet_long();
  assume(n == -2);
  cond = cond || ((n & 7) != 6);
  assert(cond);
  return 0;
}
