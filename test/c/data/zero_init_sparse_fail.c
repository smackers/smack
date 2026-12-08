#include "smack.h"
#include <assert.h>

// @flag --zero-init-lambdas
// @expect error
// @checkbpl grep -q ':= (lambda'

// The fill does not erase the nonzero elements of a mostly-zero array.

int sparse[32] = {[5] = 7, [20] = 9};

int main(void) {
  unsigned i = __VERIFIER_nondet_unsigned_int();
  __VERIFIER_assume(i < 32);
  assert(sparse[i] == 0);
  return 0;
}
