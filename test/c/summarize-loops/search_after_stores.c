#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// The end of the string is the address after the last store: nothing
// mentions it, and it holds a zero of the fill.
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
  s[0] = 'a';
  s[1] = 'b';
  assert(length(s) == 2);
  return 0;
}
