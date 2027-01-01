//
// This file is distributed under the MIT License. See LICENSE for details.
//

// The byte-order conversions of <arpa/inet.h>, linked in SV-COMP mode only.
// Without a body here, a call to one of them returns an arbitrary value.
#include <stdint.h>

#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#define NETWORK_ORDER_32(x) __builtin_bswap32(x)
#define NETWORK_ORDER_16(x) __builtin_bswap16(x)
#else
#define NETWORK_ORDER_32(x) (x)
#define NETWORK_ORDER_16(x) (x)
#endif

uint32_t htonl(uint32_t x) { return NETWORK_ORDER_32(x); }

uint16_t htons(uint16_t x) { return NETWORK_ORDER_16(x); }

uint32_t ntohl(uint32_t x) { return NETWORK_ORDER_32(x); }

uint16_t ntohs(uint16_t x) { return NETWORK_ORDER_16(x); }
