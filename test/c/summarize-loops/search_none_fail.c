#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect error
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// The search does not find what is not there.

int all_zero(const unsigned char *p, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    if (p[i])
      return 0;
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
  assert(!all_zero(p, n));
  return 0;
}
