#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect error
// @checkbpl grep -q '(lambda x: ref'

// The last element of the fill is only reached after 100 iterations.

void fill(char *p, char c, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    p[i] = c;
}

int main(void) {
  unsigned long n = 100;
  char *p = (char *)malloc(n);
  fill(p, 7, n);
  assert(p[n - 1] != 7);
  return 0;
}
