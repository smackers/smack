#include "smack.h"
#include <assert.h>

// @expect verified
// @checkbpl grep -F "devirtbounce($0.ref, 1)"
// @checkbpl grep -F "devirtbounce($u0, 2)"

// After mem2reg the callee of the first call is null and that of the
// second, never initialized, is undef. LLVM does not count a call to a
// constant as an indirect call, but Devirt must still replace it. The call
// through hook keeps twice() address-taken, so it is a bounce target.

int twice(int x) { return 2 * x; }
int (*hook)(int) = twice;

int main(void) {
  int (*none)(int) = 0;
  int (*unset)(int);
  int a = 1, b = 2;
  if (none != 0)
    a = none(1);
  if (unset != 0)
    b = unset(2);
  assert(hook(3) == 6);
  assert(a == 1);
  assert(b == 2 || b == 4);
  return 0;
}
