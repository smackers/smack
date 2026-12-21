#include "smack.h"
#include <assert.h>

// @flag --static-init-assumptions
// @flag --unroll=3
// @expect error
// @checkbpl awk '/assume \(\$load/ {exit 1}'

// The program calls its entry point, which runs the static initializer again.
// An assumption about a value that has changed by then would rule out every
// execution past that call, so the values are stored.

int data[2] = {1, 2};

int main(void) {
  if (__VERIFIER_nondet_int()) {
    data[__VERIFIER_nondet_int() != 0] = 5;
    main();
    assert(0);
  }
  return data[0];
}
