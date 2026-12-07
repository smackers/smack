#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect error
// @checkbpl grep -q '(lambda x: ref'

// The fill stops at its bound.

void fill(char *p, char c, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    p[i] = c;
}

int main(void) {
  unsigned long n = 100;
  char *p = (char *)malloc(n + 1);
  p[n] = 3;
  fill(p, 7, n);
  assert(p[n] == 7);
  return 0;
}
