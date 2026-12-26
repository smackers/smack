#include "smack.h"
#include <assert.h>

// @flag --static-init-assumptions
// @expect verified
// @checkbpl grep -q 'assume (\$load.*table.* == 4)'
// @checkbpl grep -q 'assume (\$load.*entries.* == two)'

// The initial values of integers and pointers are assumptions about the
// initial memory. They can be read through a variable index and overwritten.

struct entry {
  int key;
  int *value;
};

int one = 1, two = 2;
int table[4] = {1, 2, 3, 4};
struct entry entries[2] = {{10, &one}, {20, &two}};

int main(void) {
  unsigned i = __VERIFIER_nondet_unsigned_int();
  unsigned j = __VERIFIER_nondet_unsigned_int();
  __VERIFIER_assume(i < 4 && j < 2);
  assert(table[i] == i + 1);
  assert(entries[j].key == 10 * (j + 1) && *entries[j].value == j + 1);
  table[i] = 7;
  *entries[0].value = 5;
  assert(table[i] == 7 && one == 5 && (i == 3 || table[3] == 4));
  return 0;
}
