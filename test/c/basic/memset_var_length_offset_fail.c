#include "smack.h"
#include <assert.h>
#include <string.h>

// @expect error

// The memset has a non-constant length and starts inside the struct. It
// clears s.c too, so it must write the memory map that s.c is read from.

struct S {
  long a;
  long b;
  long c;
};

struct S s;

int main(void) {
  unsigned long n = __VERIFIER_nondet_unsigned_long();
  assume(n == 2 * sizeof(long));
  s.c = 5;
  memset(&s.b, 0, n);
  assert(s.c == 5);
  return 0;
}
