#include "smack.h"
#include <assert.h>
#include <stdint.h>

// @flag --rewrite-bitwise-ops
// @expect verified

int main(void) {
  uint32_t x = __VERIFIER_nondet_unsigned_int();
  assert(__builtin_bswap32(0x01020304u) == 0x04030201u);
  assert(__builtin_bswap16(0x0102) == 0x0201);
  assert(__builtin_bswap32(x) == __builtin_bswap32(x));
  assert(__builtin_bswap16(0xff00) == 0x00ff);
  return 0;
}
