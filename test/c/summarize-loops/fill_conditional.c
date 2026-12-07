#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @flag --unroll=3
// @expect verified
// @checkbpl awk '/[$]memset|forall [$]x/ { found=1 } END { exit found }'

// A store under a condition is not a fill: the loop stays.

int main(void) {
  char a[2] = {1, 1};
  char keep[2] = {0, 1};
  for (int i = 0; i < 2; i++)
    if (!keep[i])
      a[i] = 0;
  assert(a[0] == 0 && a[1] == 1);
  return 0;
}
