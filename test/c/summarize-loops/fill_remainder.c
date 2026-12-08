#include "smack.h"
#include <assert.h>

// @expect verified
// @flag --unroll=5

// The number of elements is a remainder. LLVM writes it with a two-bit
// integer, which SMACK does not have, so the loop stays.

int main(void) {
  unsigned n = __VERIFIER_nondet_uint();
  char a[4];
  a[0] = a[1] = a[2] = a[3] = 1;
  for (unsigned i = 0; i < n % 4; i++)
    a[i] = 0;
  assert(a[3] == 1);
  return 0;
}
