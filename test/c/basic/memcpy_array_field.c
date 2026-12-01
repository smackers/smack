#include "smack.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

// @expect verified
// @checkbpl grep "var \$M\.[0-9]*: \[ref\] \$a8\.i8;"
// @checkbpl grep -F "datatype $a8.i8 {"

// The memcpy destination is the array field itself, so its memory map has
// type [8 x i8]. No instruction names that type: the datatype is only named
// when the prelude declares the memory map.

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
