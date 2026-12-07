#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q 'forall [$]x'

// The string is a global. Only its initializer mentions the address of its
// end.
unsigned long length(const char *s) {
  unsigned long n = 0;
  while (s[n])
    n++;
  return n;
}

const char text[] = "summarize";

int main(void) {
  assert(length(text) == 9);
  return 0;
}
