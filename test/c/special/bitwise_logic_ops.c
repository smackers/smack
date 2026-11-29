#include "smack.h"
#include <assert.h>

// @expect verified
// @flag --rewrite-bitwise-ops

int main(void) {
  unsigned long x = __VERIFIER_nondet_unsigned_long();
  assume(x == 64);
  // a power of two shares no bit with its predecessor
  assert((x & (x - 1)) == 0);
  assert((x | 1) == 65);
  assert((x ^ 96) == 32);

  unsigned char c = __VERIFIER_nondet_unsigned_char();
  assert((c & 15) == c % 16);
  assert((c | 240) >= 240);

  // masks with several runs of ones and zeros
  unsigned long y = __VERIFIER_nondet_unsigned_long();
  assume(y == 0x1234);
  assert((y & 0xFF0) == 0x230);
  assert((y | 0x8000) == 0x9234);
  assert((y ^ 0x0F0F) == 0x1D3B);

  // a negative operand contributes its two's-complement bits
  long n = __VERIFIER_nondet_long();
  assume(n == -2);
  assert((n & 7) == 6);
  return 0;
}
