#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// The string reaches the array through a memcpy. Its end is at an address
// that only the initializer of the constant mentions.
unsigned long length(const char *s) {
  unsigned long n = 0;
  while (s[n])
    n++;
  return n;
}

int main(void) {
  char word[] = "Hi!!";
  assert(length(word) == 4);
  return 0;
}
