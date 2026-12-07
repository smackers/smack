#include "smack.h"
#include <assert.h>

// @flag --zero-init-lambdas
// @expect verified
// @checkbpl awk '/:= \(lambda/ { n++ } END { exit n != 1 }'

// Thirty zero arrays that share a memory region, because the program reaches
// them through one table. One assignment writes all of them, and the element
// that the initializer stored before them still reads as stored.

int first[20] = {7};
int z0[20];
int z1[20];
int z2[20];
int z3[20];
int z4[20];
int z5[20];
int z6[20];
int z7[20];
int z8[20];
int z9[20];
int z10[20];
int z11[20];
int z12[20];
int z13[20];
int z14[20];
int z15[20];
int z16[20];
int z17[20];
int z18[20];
int z19[20];
int z20[20];
int z21[20];
int z22[20];
int z23[20];
int z24[20];
int z25[20];
int z26[20];
int z27[20];
int z28[20];
int z29[20];
int *table[31] = {first, z0,  z1,  z2,  z3,  z4,  z5,  z6,  z7,  z8,  z9,
                  z10,   z11, z12, z13, z14, z15, z16, z17, z18, z19, z20,
                  z21,   z22, z23, z24, z25, z26, z27, z28, z29};

int main(void) {
  unsigned i = __VERIFIER_nondet_unsigned_int();
  unsigned j = __VERIFIER_nondet_unsigned_int();
  __VERIFIER_assume(i < 31 && j < 20);
  assert(table[0][0] == 7);
  if (i > 0)
    assert(table[i][j] == 0);
  return 0;
}
