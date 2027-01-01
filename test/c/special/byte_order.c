#include <stdint.h>

// @flag -x svcomp
// @expect verified

// SV-COMP mode gives these functions a body.
uint32_t htonl(uint32_t);
uint32_t ntohl(uint32_t);
uint16_t htons(uint16_t);
uint16_t ntohs(uint16_t);

extern void reach_error(void);

int main(void) {
  uint32_t x = __VERIFIER_nondet_uint();
  if (htonl(0x01020304u) != 0x04030201u)
    reach_error();
  if (ntohs(0x0102) != 0x0201)
    reach_error();
  if (ntohl(x) != htonl(x))
    reach_error();
  if (htons(0xff00) != 0x00ff)
    reach_error();
  return 0;
}
