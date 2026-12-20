#include "smack.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

// @expect verified

// A floating-point constant is stored in memory that is also copied as
// bytes, read back and compared with the same constant. Floating-point
// operations are not modelled.
struct state {
  size_t size;
  double factor;
};

int main(void) {
  struct state t;
  t.size = 2;
  t.factor = 0.95;
  struct state *s = malloc(sizeof(struct state));
  memcpy(s, &t, sizeof(struct state));
  assert(s->factor == 0.95);
  return 0;
}
