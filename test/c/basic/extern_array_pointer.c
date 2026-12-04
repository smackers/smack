#include "smack.h"
#include <assert.h>

// @expect verified
// @checkbpl grep "var \$M\.[0-9]*: \[ref\] \$a8\.i8;"
// @checkbpl grep -F "datatype $a8.i8 {"

// get_buf is external and returns a pointer to an array, so the memory it
// points to gets a memory map of type [8 x i8]. No instruction names that
// type: the datatype is only named when the prelude declares the memory map.

typedef unsigned char buf_t[8];

extern buf_t *get_buf(void);

int main(void) {
  buf_t *p = get_buf();
  buf_t *q = p;
  assert(p == q);
  return 0;
}
