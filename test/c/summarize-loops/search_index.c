#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'forall [$]x'

// The search leaves with the index of the first match, in an array of
// four-byte elements.

int find(const int *a, int n, int key) {
  for (int i = 0; i < n; i++)
    if (a[i] == key)
      return i;
  return -1;
}

void clear(int *a, int n) {
  for (int i = 0; i < n; i++)
    a[i] = 0;
}

int main(void) {
  int n = 100;
  int *a = (int *)malloc(n * sizeof(int));
  clear(a, n);
  a[30] = 7;
  a[60] = 7;
  assert(find(a, n, 7) == 30);
  assert(find(a, n, 8) == -1);
  return 0;
}
