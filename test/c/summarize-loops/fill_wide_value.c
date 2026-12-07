#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @flag --unroll=3
// @expect verified
// @checkbpl awk '/[$]memset|forall [$]x/ { found=1 } END { exit found }'

// A value other than zero in elements wider than a byte is not a memset:
// the loop stays.

int main(void) {
  int a[2];
  for (int i = 0; i < 2; i++)
    a[i] = 7;
  assert(a[1] == 7);
  return 0;
}
