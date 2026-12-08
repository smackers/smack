#include "smack.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

// @expect verified
// @checkbpl grep -q '(lambda x: ref'
// @checkbpl grep -q 'smack.memset.write'

// The loop is one lambda assignment. The memset that the program calls keeps
// its usual model.

int main(void) {
  unsigned long n = 100;
  char *a = (char *)malloc(n), *b = (char *)malloc(n);
  memset(a, 7, n);
  for (unsigned long i = 0; i < n; i++)
    b[i] = 0;
  assert(a[99] == 7 && b[99] == 0);
  return 0;
}
