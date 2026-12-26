#include "smack.h"
#include <assert.h>

// @flag --static-init-assumptions
// @flag --zero-init-lambdas
// @expect verified
// @checkbpl grep -q ':= (lambda'
// @checkbpl grep -q 'assume (\$load.*sparse.* == 7)'

// Together with --zero-init-lambdas, the fill covers none of the assumed
// values, which are not stored again after it.

int sparse[64] = {[20] = 7, [40] = 9};

int main(void) {
  unsigned i = __VERIFIER_nondet_unsigned_int();
  __VERIFIER_assume(i < 64);
  assert(sparse[20] == 7);
  assert(sparse[40] == 9);
  if (i != 20 && i != 40)
    assert(sparse[i] == 0);
  return 0;
}
