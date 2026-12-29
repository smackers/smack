#include "smack.h"
#include <assert.h>
#include <string.h>

// @expect error

// The memset starts inside an array element and runs into the next one, where
// it clears arr[1].a. The elements of an array share one node in the pointer
// analysis, so the memset must write the memory map of the field a too.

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
  memset(&arr[0].b, 0, 3 * sizeof(long));
  assert(arr[i].a == 5);
  return 0;
}
