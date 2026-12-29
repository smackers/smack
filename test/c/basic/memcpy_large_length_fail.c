#include "smack.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

// @expect error

// The constant length of the memcpy does not fit in 32 bits. Truncated to 32
// bits it is 16, which would leave p[24] outside the memcpy.

int main(void) {
  char *p = malloc(0x100000020UL);
  char *q = malloc(0x100000020UL);
  p[24] = 5;
  q[24] = 7;
  memcpy(p, q, 0x100000010UL);
  assert(p[24] == 5);
  return 0;
}
