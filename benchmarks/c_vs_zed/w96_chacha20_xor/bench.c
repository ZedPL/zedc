/*
 * RFC 8439 ChaCha20 Stream Cipher XOR Benchmark (C99).
 *
 * Verifies the RFC 8439 Section 2.3.2 block test vector, then XORs a
 * deterministic 1 MiB buffer (262,144 little-endian uint32_t words) over 16
 * passes (16 MiB total keystream) and prints the exact 64-bit XOR-fold
 * checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BUF_BYTES 1048576u
#define BUF_WORDS 262144u
#define BLOCK_WORDS 16u
#define BLOCKS_PER_PASS 16384u
#define NUM_PASSES 16u

#define SIGMA0 0x61707865u
#define SIGMA1 0x3320646eu
#define SIGMA2 0x79622d32u
#define SIGMA3 0x6b206574u

#define KEY0 0x03020100u
#define KEY1 0x07060504u
#define KEY2 0x0b0a0908u
#define KEY3 0x0f0e0d0cu
#define KEY4 0x13121110u
#define KEY5 0x17161514u
#define KEY6 0x1b1a1918u
#define KEY7 0x1f1e1d1cu

#define NONCE0 0x09000000u
#define NONCE1 0x4a000000u
#define NONCE2 0x00000000u

#define KAT_EXPECT_W0 0xe4e7f110u
#define KAT_EXPECT_W15 0x4e3c50a2u

#define LCG_SEED 0x5a3d9603u
#define LCG_MUL 1664525u
#define LCG_INC 1013904223u

static inline uint32_t rotl32(uint32_t v, unsigned int n) {
    return (v << n) | (v >> (32u - n));
}

#define QR(a, b, c, d)                \
    do {                              \
        (a) += (b);                   \
        (d) = rotl32((d) ^ (a), 16u); \
        (c) += (d);                   \
        (b) = rotl32((b) ^ (c), 12u); \
        (a) += (b);                   \
        (d) = rotl32((d) ^ (a), 8u);  \
        (c) += (d);                   \
        (b) = rotl32((b) ^ (c), 7u);  \
    } while (0)

static void chacha20_block(uint32_t counter, uint32_t out[16]) {
    uint32_t x0 = SIGMA0;
    uint32_t x1 = SIGMA1;
    uint32_t x2 = SIGMA2;
    uint32_t x3 = SIGMA3;
    uint32_t x4 = KEY0;
    uint32_t x5 = KEY1;
    uint32_t x6 = KEY2;
    uint32_t x7 = KEY3;
    uint32_t x8 = KEY4;
    uint32_t x9 = KEY5;
    uint32_t x10 = KEY6;
    uint32_t x11 = KEY7;
    uint32_t x12 = counter;
    uint32_t x13 = NONCE0;
    uint32_t x14 = NONCE1;
    uint32_t x15 = NONCE2;

    for (unsigned int r = 0u; r < 10u; r++) {
        QR(x0, x4, x8, x12);
        QR(x1, x5, x9, x13);
        QR(x2, x6, x10, x14);
        QR(x3, x7, x11, x15);
        QR(x0, x5, x10, x15);
        QR(x1, x6, x11, x12);
        QR(x2, x7, x8, x13);
        QR(x3, x4, x9, x14);
    }

    out[0] = x0 + SIGMA0;
    out[1] = x1 + SIGMA1;
    out[2] = x2 + SIGMA2;
    out[3] = x3 + SIGMA3;
    out[4] = x4 + KEY0;
    out[5] = x5 + KEY1;
    out[6] = x6 + KEY2;
    out[7] = x7 + KEY3;
    out[8] = x8 + KEY4;
    out[9] = x9 + KEY5;
    out[10] = x10 + KEY6;
    out[11] = x11 + KEY7;
    out[12] = x12 + counter;
    out[13] = x13 + NONCE0;
    out[14] = x14 + NONCE1;
    out[15] = x15 + NONCE2;
}

static int verify_rfc8439_kat(void) {
    uint32_t ks[16];
    chacha20_block(1u, ks);
    return (ks[0] == KAT_EXPECT_W0 && ks[15] == KAT_EXPECT_W15) ? 1 : 0;
}

static void xor_pass(uint32_t *buf, uint32_t base_counter) {
    uint32_t ks[16];
    for (uint32_t blk = 0u; blk < BLOCKS_PER_PASS; blk++) {
        uint32_t off = blk * BLOCK_WORDS;
        chacha20_block(base_counter + blk, ks);
        for (uint32_t i = 0u; i < BLOCK_WORDS; i++) {
            buf[off + i] ^= ks[i];
        }
    }
}

int main(void) {
    int kat_ok = verify_rfc8439_kat();
    uint32_t *buf = (uint32_t *)malloc((size_t)BUF_WORDS * sizeof(uint32_t));
    if (buf == NULL) {
        return 2;
    }

    uint32_t seed = LCG_SEED;
    for (uint32_t i = 0u; i < BUF_WORDS; i++) {
        seed = seed * LCG_MUL + LCG_INC;
        buf[i] = seed;
    }

    for (uint32_t pass = 0u; pass < NUM_PASSES; pass++) {
        xor_pass(buf, 1u + pass * BLOCKS_PER_PASS);
    }

    uint32_t xor_lo = 0u;
    uint32_t xor_hi = 0u;
    for (uint32_t i = 0u; i < BUF_WORDS; i += 2u) {
        xor_lo ^= buf[i];
        xor_hi ^= buf[i + 1u];
    }

    uint64_t xor64 = ((uint64_t)xor_hi << 32) | (uint64_t)xor_lo;
    printf("w96_chacha20_xor bytes=%u passes=%u kat_ok=%d xor64=%016llx\n",
           BUF_BYTES, NUM_PASSES, kat_ok, (unsigned long long)xor64);

    free(buf);
    return kat_ok ? 0 : 1;
}
