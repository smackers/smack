#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @expect verified
// @checkbpl grep -q 'forall [$]x'
// @checkbpl awk '/assume [$]scan.at.*fold/ {bad = 1} END {exit bad}'

// Each element is looked up in a table before it is compared. The loop walks
// the two blocks and not the table, which is in a region of its own.
static const unsigned char fold[8] = {0, 1, 2, 3, 0, 1, 2, 3};

int same(const unsigned char *a, const unsigned char *b, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    if (fold[a[i]] != fold[b[i]])
      return 0;
  return 1;
}

void clear(unsigned char *p, unsigned long n) {
  for (unsigned long i = 0; i < n; i++)
    p[i] = 0;
}

int main(void) {
  unsigned long n = 100;
  unsigned char *a = (unsigned char *)malloc(n),
                *b = (unsigned char *)malloc(n);
  clear(a, n);
  clear(b, n);
  a[40] = 1;
  b[40] = 5;
  assert(same(a, b, n));
  b[60] = 6;
  assert(!same(a, b, n));
  return 0;
}
