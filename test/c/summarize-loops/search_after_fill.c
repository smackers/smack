#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// The string ends at a zero stored inside the first fill, and another part
// of the block is filled afterwards: only that store mentions the address.
unsigned long length(const char *s) {
  unsigned long n = 0;
  while (s[n])
    n++;
  return n;
}

void fill(char *p, char c, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    p[i] = c;
}

int main(void) {
  char *s = (char *)malloc(64);
  fill(s, 'a', 12);
  s[10] = 0;
  fill(s + 20, 'b', 30);
  assert(length(s) == 10);
  return 0;
}
