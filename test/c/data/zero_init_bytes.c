#include "smack.h"
#include <assert.h>

// @flag --zero-init-lambdas
// @expect verified
// @checkbpl grep -q ':= (lambda'

// Every byte of a zero element is zero, also when the array is read through
// a pointer to bytes.

int sparse[64] = {[20] = 0x01020304};

int main(void) {
  unsigned char *p = (unsigned char *)sparse;
  unsigned i = __VERIFIER_nondet_unsigned_int();
  __VERIFIER_assume(i < 80 || (84 <= i && i < 256));
  assert(p[i] == 0);
  assert(sparse[20] == 0x01020304);
  return 0;
}
