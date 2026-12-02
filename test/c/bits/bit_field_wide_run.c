#include "smack.h"
#include <assert.h>

// @expect verified
// @flag --integer-encoding=bit-vector
// @checkbpl grep -F "340282366920937254556001736876303056895bv128"

// Clang stores these adjacent bit-fields as a single i128. Writing e masks
// that integer with 2^128 - 1 - (0xffff << 64), a constant that needs more
// than 64 bits.

struct conf {
  unsigned int a : 24;
  unsigned int b : 8;
  unsigned int c : 24;
  unsigned int d : 8;
  unsigned int e : 16;
  unsigned int f : 16;
  unsigned int g : 16;
  unsigned int h : 16;
};

int main(void) {
  struct conf s = {0};
  s.e = 5;
  s.h = 7;
  assert(s.e == 5);
  assert(s.h == 7);
  assert(s.a == 0);
  return 0;
}
