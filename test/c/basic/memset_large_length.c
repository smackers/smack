#include "smack.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

// @expect verified

// The constant length of the memset does not fit in 32 bits. Truncated to 32
// bits it is 16, which would leave p[24] outside the memset.

int main(void) {
  char *p = malloc(0x100000020UL);
  p[24] = 5;
  memset(p, 0, 0x100000010UL);
  assert(p[24] == 0);
  return 0;
}
