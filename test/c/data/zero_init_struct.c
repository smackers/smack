#include "smack.h"
#include <assert.h>

// @flag --zero-init-lambdas
// @expect verified
// @checkbpl grep -q ':= (lambda'

// Zero integers and null pointers of an array of structures, with one
// element that is not zero.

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
  assert(table[2].key == 3 && table[2].tag == 'a');
  assert(table[2].target == &cell && *table[2].target == 42);
  if (i != 2) {
    assert(table[i].key == 0);
    assert(table[i].target == 0);
    assert(table[i].tag == 0);
  }
  return 0;
}
