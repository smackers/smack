#include "smack.h"
#include <assert.h>

// @expect verified

// An empty asm block that only hides a value from the optimizer.
static unsigned long hide(unsigned long x) {
  __asm__ __volatile__("" : "+r"(x));
  return x;
}

int main(void) {
  unsigned long x = __VERIFIER_nondet_unsigned_long();
  assert(hide(x) == x);
  return 0;
}
