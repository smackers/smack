#include "smack.h"
#include <assert.h>

// @flag --zero-init-lambdas
// @expect error
// @checkbpl grep -q ':= (lambda'

// The fills stop short of an element that is not zero: its bytes are not
// claimed to be zero.

int sparse[64] = {[20] = 0x01020304};

int main(void) {
  unsigned char *p = (unsigned char *)sparse;
  unsigned i = __VERIFIER_nondet_unsigned_int();
  __VERIFIER_assume(81 <= i && i < 84);
  assert(p[i] == 0);
  return 0;
}
