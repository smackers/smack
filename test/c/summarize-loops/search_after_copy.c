#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// The same string, searched in a copy of it.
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

void copy(char *to, const char *from, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    to[i] = from[i];
}

int main(void) {
  char *s = (char *)malloc(16), *t = (char *)malloc(16);
  fill(s, 0, 16);
  s[0] = 'a';
  s[1] = 'b';
  copy(t, s, 16);
  assert(length(t) == 2);
  return 0;
}
