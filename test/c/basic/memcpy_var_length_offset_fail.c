#include "smack.h"
#include <assert.h>
#include <string.h>

// @expect error

// The memcpy has a non-constant length and its destination starts inside the
// struct. It overwrites d.c, so it must write the memory map that d.c is read
// from.

struct S {
  long a;
  long b;
  long c;
};

struct S d, z;

int main(void) {
  unsigned long n = __VERIFIER_nondet_unsigned_long();
  assume(n == 2 * sizeof(long));
  d.c = 5;
  memcpy(&d.b, &z.b, n);
  assert(d.c == 5);
  return 0;
}
