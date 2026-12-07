#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// Like memcmp: the result depends on the first pair that differs.
int compare(const unsigned char *a, const unsigned char *b, unsigned long n) {
  while (n--) {
    if (*a != *b)
      return *a - *b;
    a++;
    b++;
  }
  return 0;
}

void clear(unsigned char *p, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    p[i] = 0;
}

int main(void) {
  unsigned long n = 100;
  unsigned char *a = (unsigned char *)malloc(n),
                *b = (unsigned char *)malloc(n);
  clear(a, n);
  clear(b, n);
  assert(compare(a, b, n) == 0);
  a[50] = 3;
  b[50] = 1;
  b[70] = 9;
  assert(compare(a, b, n) == 2);
  return 0;
}
