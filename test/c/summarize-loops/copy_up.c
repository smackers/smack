#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @flag --unroll=3
// @expect verified
// @checkbpl grep -q '(lambda x: ref'

// A copy to a higher address inside the same block reads what it has just
// written: the first element spreads over the block. The loop stays for this
// case.

void copy(char *to, const char *from, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    to[i] = from[i];
}

int main(void) {
  char p[3] = {1, 2, 3};
  copy(p + 1, p, 2);
  assert(p[1] == 1);
  assert(p[2] == 1);
  return 0;
}
