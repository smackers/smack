#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// The string ends at the address after the second fill, and the second
// search starts inside the first fill: no read or store mentions either.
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
  char *s = (char *)malloc(16);
  fill(s, 0, 16);
  fill(s, 'x', 5);
  assert(length(s) == 5);
  assert(length(s + 9) == 0);
  return 0;
}
