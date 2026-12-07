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
  char *p = (char *)malloc(n + 1);
  p[n - 1] = 1;
  p[n] = 9;
  copy(p, p + 1, n);
  assert(p[n - 1] == 1);
  return 0;
}
