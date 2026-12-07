#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'

// Zero goes to elements of any size. The index has its final value after
// the loop.

void clear(int *a, int n) {
  int i;
  for (i = 0; i < n; i++)
    a[i] = 0;
  assert(i == n);
}

int main(void) {
  int n = 100;
  int *a = (int *)malloc(n * sizeof(int));
  a[57] = 5;
  clear(a, n);
  assert(a[57] == 0);
  assert(a[99] == 0);
  return 0;
}
