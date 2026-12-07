#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @flag --unroll=3
// @expect error
// @checkbpl grep -q '(lambda x: ref'

void copy(char *to, const char *from, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    to[i] = from[i];
}

int main(void) {
  char p[3] = {1, 2, 3};
  copy(p + 1, p, 2);
  assert(p[2] == 2);
  return 0;
}
