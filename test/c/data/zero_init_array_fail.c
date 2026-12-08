#include "smack.h"
#include <assert.h>

// @flag --zero-init-lambdas
// @expect error
// @checkbpl grep -q ':= (lambda'

// The fill does not mask a store made after initialization.

int zeros[32];

int main(void) {
  unsigned i = __VERIFIER_nondet_unsigned_int();
  __VERIFIER_assume(i < 32);
  zeros[3] = 7;
  assert(zeros[i] == 0);
  return 0;
}
