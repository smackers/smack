#include "smack.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

// @expect verified

// The memcpy destination is an array field that does not start the struct,
// and the length is not constant.

struct dev {
  int id;
  unsigned char buf[8];
};

int main(void) {
  struct dev *d = malloc(sizeof(struct dev));
  unsigned char src[8] = {0};
  unsigned long n = __VERIFIER_nondet_unsigned_long();
  assume(n <= sizeof(d->buf));
  memcpy((void *)&d->buf, src, n);
  assert(n <= 8);
  return 0;
}
