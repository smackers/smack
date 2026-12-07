#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// A fill followed by a search of the same 100 bytes needs no unrolling.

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
  unsigned char *p = (unsigned char *)malloc(n);
  clear(p, n);
  assert(all_zero(p, n));
  p[77] = 1;
  assert(!all_zero(p, n));
  return 0;
}
