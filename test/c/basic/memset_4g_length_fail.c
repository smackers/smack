#include "smack.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

// @expect error

// The constant length of the memset is exactly 2^32. Truncated to 32 bits it
// is 0, which would make the memset do nothing.

int main(void) {
  char *p = malloc(0x100000020UL);
  p[8] = 5;
  memset(p, 0, 0x100000000UL);
  assert(p[8] == 5);
  return 0;
}
