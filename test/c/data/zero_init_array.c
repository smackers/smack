#include "smack.h"
#include <assert.h>

// @flag --zero-init-lambdas
// @expect verified
// @checkbpl grep -q ':= (lambda'

// A zero-initialized array is filled once; its neighbors keep their data and
// a later store is not masked by the fill.

char before[4] = "abc";
int zeros[32];
char after[4] = "xyz";

int main(void) {
  unsigned i = __VERIFIER_nondet_unsigned_int();
  __VERIFIER_assume(i < 32);
  assert(zeros[i] == 0);
  assert(before[0] == 'a' && before[2] == 'c' && before[3] == 0);
  assert(after[0] == 'x' && after[2] == 'z' && after[3] == 0);
  zeros[3] = 7;
  assert(zeros[3] == 7);
  assert(zeros[4] == 0);
  return 0;
}
