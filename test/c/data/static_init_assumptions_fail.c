#include "smack.h"
#include <assert.h>

// @flag --static-init-assumptions
// @expect error
// @checkbpl grep -q 'assume (\$load.*table.* == 4)'
// @checkbpl grep -q 'assume (\$load.*entries.* == two)'

// The initial value of table[3] does not outlive a store to it.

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
  assert(table[3] == 4);
  return 0;
}
