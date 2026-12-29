#include "smack.h"
#include <assert.h>
#include <string.h>

// @expect verified

// The memcpy has a non-constant length and its source starts inside the
// struct. It must read s.c from the memory map that s.c was stored to.

struct S {
  long a;
  long b;
  long c;
};

struct S s;
long d[2];

int main(void) {
  unsigned long n = __VERIFIER_nondet_unsigned_long();
  assume(n == 2 * sizeof(long));
  s.b = 3;
  s.c = 5;
  memcpy(d, &s.b, n);
  assert(d[0] == 3 && d[1] == 5);
  return 0;
}
