#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// A block compared with a string: two tests per element, and one after the
// loop.
int equals_string(const unsigned char *a, unsigned long n, const char *s) {
  for (unsigned long i = 0; i < n; i++) {
    unsigned char c = (unsigned char)s[i];
    if (c == 0)
      return 0;
    if (a[i] != c)
      return 0;
  }
  return s[n] == 0;
}

void fill(unsigned char *p, unsigned char c, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    p[i] = c;
}

int main(void) {
  unsigned long n = 100;
  unsigned char *a = (unsigned char *)malloc(n);
  char *s = (char *)malloc(n + 1);
  fill(a, 120, n);
  fill((unsigned char *)s, 120, n);
  s[n] = 0;
  assert(equals_string(a, n, s));
  a[90] = 121;
  assert(!equals_string(a, n, s));
  a[90] = 120;
  s[95] = 0;
  assert(!equals_string(a, n, s));
  return 0;
}
