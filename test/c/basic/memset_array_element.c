#include "smack.h"
#include <assert.h>
#include <string.h>

// @expect verified

// The memset starts inside an array element and stays within it.

struct S {
  long a;
  long b;
  long c;
};

struct S arr[4];

int main(void) {
  int i = __VERIFIER_nondet_int();
  assume(i == 1);
  arr[i].a = 5;
  memset(&arr[0].b, 0, 2 * sizeof(long));
  assert(arr[i].a == 5);
  return 0;
}
