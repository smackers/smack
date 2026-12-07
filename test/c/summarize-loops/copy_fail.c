#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect error
// @checkbpl grep -q '(lambda x: ref'

void copy(char *to, const char *from, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    to[i] = from[i];
}

int main(void) {
  unsigned long n = 100;
  char *a = (char *)malloc(n), *b = (char *)malloc(n);
  a[99] = 9;
  b[99] = 1;
  copy(b, a, n);
  assert(b[99] == 1);
  return 0;
}
