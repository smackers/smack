#include "smack.h"
#include <assert.h>

// @expect verified

// The value of a conversion to an unsigned type is not negative, also when
// floating-point operations are not modelled.
int main(void) {
  double x = __VERIFIER_nondet_double();
  unsigned long n = (unsigned long)(x * 0.95);
  int k = (int)x;
  assert(n >= 0 && n <= 18446744073709551615ul);
  assert(k >= -2147483647 - 1 && k <= 2147483647);
  if (n >= 4)
    n = 3;
  assert(n <= 3);
  return 0;
}
