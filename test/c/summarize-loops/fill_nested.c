#include "smack.h"
#include <assert.h>
#include <stdlib.h>

// @flag --unroll=3
// @expect verified
// @checkbpl grep -q '(lambda x: ref'

// The inner loop of a nest is one assignment per row.

#define ROWS 2
#define COLS 100

int main(void) {
  char(*m)[COLS] = malloc(ROWS * COLS);
  for (int r = 0; r < ROWS; r++)
    for (int c = 0; c < COLS; c++)
      m[r][c] = (char)(r + 1);
  assert(m[0][99] == 1);
  assert(m[1][0] == 2);
  assert(m[1][99] == 2);
  return 0;
}
