#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'

// A byte fill of 100 elements is one assignment.

void fill(char *p, char c, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    p[i] = c;
}

int main(void) {
  unsigned long n = 100;
  char *p = (char *)malloc(n + 1);
  p[n] = 3;
  fill(p, 7, n);
  unsigned long k = __VERIFIER_nondet_ulong();
  assume(k < n);
  assert(p[k] == 7);
  assert(p[n] == 3);
  return 0;
}
