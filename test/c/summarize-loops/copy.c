#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'

// A copy of 100 bytes between two blocks is one assignment.

void copy(char *to, const char *from, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    to[i] = from[i];
}

int main(void) {
  unsigned long n = 100;
  char *a = (char *)malloc(n), *b = (char *)malloc(n + 1);
  a[0] = 4;
  a[99] = 9;
  b[n] = 3;
  copy(b, a, n);
  assert(b[0] == 4 && b[99] == 9);
  assert(b[n] == 3);
  assert(a[99] == 9);
  return 0;
}
