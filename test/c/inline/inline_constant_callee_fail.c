#include "smack.h"
#include <assert.h>

// @expect error
// @checkbpl awk '/call .*apply\(/ {n++} END {exit n != 0}'
// @checkbpl grep -F "devirtbounce($0.ref, 1)"
// @checkbpl grep -F "devirtbounce($u0, 2)"

// Once apply() is inlined, the callback argument becomes the callee itself:
// null in the first call, and undef in the second, since `unset` is never
// initialized. LLVM does not count a call to a constant as an indirect
// call, but Devirt must still replace it. The call through `hook` keeps
// twice() address-taken, so the bounce function has a target.
// An uninitialized function pointer may call any address-taken function of
// the right type, here twice().

int twice(int x) { return 2 * x; }
int (*hook)(int) = twice;

static int apply(int (*f)(int), int x) {
  if (f != 0)
    return f(x);
  return x;
}

int main(void) {
  int (*unset)(int);
  int a = apply(0, 1);
  int b = apply(unset, 2);
  int c = apply(hook, 3);
  assert(a == 1);
  assert(c == 6);
  assert(b == 2);
  return 0;
}
