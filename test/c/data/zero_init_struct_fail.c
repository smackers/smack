#include "smack.h"
#include <assert.h>

// @flag --zero-init-lambdas
// @expect error
// @checkbpl grep -q ':= (lambda'

// The fill does not erase the one pointer that is not null.

struct entry {
  int key;
  int *target;
  char tag;
};

int cell = 42;
struct entry table[32] = {[2] = {3, &cell, 'a'}};

int main(void) {
  unsigned i = __VERIFIER_nondet_unsigned_int();
  __VERIFIER_assume(i < 32);
  assert(table[i].target == 0);
  return 0;
}
