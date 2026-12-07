#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q 'forall [$]x'

// Two searches of a string that the program knows nothing about, except
// that it ends. Each one has to consider where the other one stopped.
unsigned long length(const char *s) {
  unsigned long n = 0;
  while (s[n])
    n++;
  return n;
}

int main(void) {
  char *s = (char *)malloc(32);
  s[31] = 0;
  unsigned long a = length(s);
  unsigned long b = length(s);
  assert(a == b && a <= 31);
  return 0;
}
