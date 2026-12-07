#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @flag --unroll=3
// @expect verified
// @checkbpl awk '/forall [$]x/ { found=1 } END { exit found }'

// A loop that calls a function stays.

int is_zero(char c) { return c == 0; }

int main(void) {
  char a[2] = {0, 0};
  for (int i = 0; i < 2; i++)
    if (!is_zero(a[i]))
      assert(0);
  return 0;
}
