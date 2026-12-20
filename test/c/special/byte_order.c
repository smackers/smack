#include "smack.h"
#include <assert.h>
#include <stdint.h>

// @flag --rewrite-bitwise-ops
// @expect verified

uint32_t htonl(uint32_t);
uint32_t ntohl(uint32_t);
uint16_t htons(uint16_t);
uint16_t ntohs(uint16_t);

int main(void) {
  uint32_t x = __VERIFIER_nondet_unsigned_int();
  assert(htonl(0x01020304u) == 0x04030201u);
  assert(ntohs(0x0102) == 0x0201);
  assert(ntohl(x) == htonl(x));
  assert(htons(0xff00) == 0x00ff);
  return 0;
}
