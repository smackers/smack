#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect error
// @flag --zero-init-lambdas
// @checkbpl grep -q 'forall [$]x'

// The zeros after the string are one assignment of the initializer.
unsigned long length(const char *s) {
  unsigned long n = 0;
  while (s[n])
    n++;
  return n;
}

char text[64] = "ab";

int main(void) {
  assert(length(text) == 3);
  return 0;
}
