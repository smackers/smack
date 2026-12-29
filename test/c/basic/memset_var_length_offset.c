#include "smack.h"
#include <assert.h>
#include <string.h>

// @expect verified

// The memset has a non-constant length and starts inside the struct. It
// covers s.b only.

struct S {
  long a;
  long b;
  long c;
};

struct S s;

int main(void) {
  unsigned long n = __VERIFIER_nondet_unsigned_long();
  assume(n == sizeof(long));
  s.a = 1;
  s.c = 5;
  memset(&s.b, 0, n);
  assert(s.a == 1 && s.b == 0 && s.c == 5);
  return 0;
}
