#include "smack.h"
#include <assert.h>

// @flag --static-init-assumptions
// @flag --integer-encoding=bit-vector
// @expect verified

// In memory that is modeled byte by byte, an assumption about an integer fixes
// each of its bytes.

union word {
  unsigned int whole;
  unsigned char bytes[4];
};

union word words[2] = {{0x01020304}, {0x05060708}};

int main(void) {
  unsigned i = __VERIFIER_nondet_unsigned_int();
  __VERIFIER_assume(i < 2);
  words[0].bytes[0] = 9;
  assert(words[0].whole == 0x01020309);
  assert(words[1].bytes[i] == 8 - i);
  return 0;
}
