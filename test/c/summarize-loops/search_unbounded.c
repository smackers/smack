#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// Like strlen: the loop only ends by finding the zero.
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
  char *s = (char *)malloc(100);
  fill(s, 120, 99);
  s[99] = 0;
  assert(length(s) == 99);
  s[40] = 0;
  assert(length(s) == 40);
  return 0;
}
