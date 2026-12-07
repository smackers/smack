#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// The test for a nonzero byte comes before the test of the bound.
int all_zero(const unsigned char *p, unsigned long n) {
  unsigned long i = 0;
  do {
    if (p[i])
      return 0;
    i++;
  } while (i < n);
  return 1;
}

void clear(unsigned char *p, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    p[i] = 0;
}

int main(void) {
  unsigned long n = 100;
  unsigned char *p = (unsigned char *)malloc(n + 1);
  clear(p, n);
  p[n] = 1;
  assert(all_zero(p, n));
  p[n - 1] = 1;
  assert(!all_zero(p, n));
  return 0;
}
