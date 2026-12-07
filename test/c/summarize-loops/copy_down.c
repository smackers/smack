#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'

// A copy to a lower address inside the same block reads every element before
// the loop writes it, so it is one assignment as well.

void copy(char *to, const char *from, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    to[i] = from[i];
}

int main(void) {
  unsigned long n = 100;
  char *p = (char *)malloc(n + 1);
  p[1] = 4;
  p[n] = 9;
  copy(p, p + 1, n);
  assert(p[0] == 4);
  assert(p[n - 1] == 9);
  return 0;
}
