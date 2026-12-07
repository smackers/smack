#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @flag --unroll=3
// @expect error
// @checkbpl grep -q '(lambda x: ref'

#define ROWS 2
#define COLS 100

int main(void) {
  char(*m)[COLS] = malloc(ROWS * COLS);
  for (int r = 0; r < ROWS; r++)
    for (int c = 0; c < COLS; c++)
      m[r][c] = (char)(r + 1);
  assert(m[1][99] == 1);
  return 0;
}
