#include "smack.h"
#include <assert.h>

// @flag --zero-init-lambdas
// @expect verified
// @checkbpl grep -q ':= (lambda'

// The nonzero elements of a mostly-zero array are stored after the fill and
// override it.

int sparse[32] = {[5] = 7, [20] = 9};

int main(void) {
  unsigned i = __VERIFIER_nondet_unsigned_int();
  __VERIFIER_assume(i < 32);
  assert(sparse[5] == 7);
  assert(sparse[20] == 9);
  if (i != 5 && i != 20)
    assert(sparse[i] == 0);
  return 0;
}
