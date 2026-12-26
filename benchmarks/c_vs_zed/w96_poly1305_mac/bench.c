/*
 * Deterministic RFC 8439 Poly1305 130-bit Radix-2^26 MAC Benchmark (C99).
 *
 * Verifies the official RFC 8439 Section 2.5.2 known-answer test and
 * authenticates 4,096 deterministic 16-byte blocks (65,536 bytes) using
 * 5x26-bit limb arithmetic modulo 2^130 - 5, printing the exact 16-byte tag
 * in lowercase hexadecimal.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    NUM_BLOCKS = 4096,
    WORDS_PER_BLOCK = 4,
    TOTAL_WORDS = NUM_BLOCKS * WORDS_PER_BLOCK,
    TOTAL_BYTES = NUM_BLOCKS * 16
};

static const uint64_t M26 = 0x03ffffffULL;
static const uint64_t M32 = 0xffffffffULL;
static const uint64_t R1_MASK = 0x03ffff03ULL;
static const uint64_t R2_MASK = 0x03ffc0ffULL;
static const uint64_t R3_MASK = 0x03f03fffULL;
static const uint64_t R4_MASK = 0x000fffffULL;
static const uint64_t HIBIT_FULL = 0x01000000ULL;
static const uint64_t LIMB_MOD = 0x04000000ULL;
static const uint32_t INIT_SEED = 0x9e3779b9U;

typedef struct {
    uint64_t r0, r1, r2, r3, r4;
    uint64_t s1, s2, s3, s4;
    uint64_t pad0, pad1, pad2, pad3;
} PolyKey;

typedef struct {
    uint64_t h0, h1, h2, h3, h4;
} PolyAcc;

typedef struct {
    uint32_t w0, w1, w2, w3;
} PolyTag;

static inline uint32_t xorshift32(uint32_t x) {
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return x;
}

static PolyKey poly_init_key(
    uint32_t k0, uint32_t k1, uint32_t k2, uint32_t k3,
    uint32_t p0, uint32_t p1, uint32_t p2, uint32_t p3
) {
    PolyKey pk;
    uint64_t t0 = (uint64_t)k0;
    uint64_t t1 = (uint64_t)k1;
    uint64_t t2 = (uint64_t)k2;
    uint64_t t3 = (uint64_t)k3;
    pk.r0 = t0 & M26;
    pk.r1 = ((t0 >> 26) | (t1 << 6)) & R1_MASK;
    pk.r2 = ((t1 >> 20) | (t2 << 12)) & R2_MASK;
    pk.r3 = ((t2 >> 14) | (t3 << 18)) & R3_MASK;
    pk.r4 = (t3 >> 8) & R4_MASK;
    pk.s1 = pk.r1 * 5ULL;
    pk.s2 = pk.r2 * 5ULL;
    pk.s3 = pk.r3 * 5ULL;
    pk.s4 = pk.r4 * 5ULL;
    pk.pad0 = (uint64_t)p0;
    pk.pad1 = (uint64_t)p1;
    pk.pad2 = (uint64_t)p2;
    pk.pad3 = (uint64_t)p3;
    return pk;
}

static inline PolyAcc poly_block(
    const PolyKey *pk,
    PolyAcc acc,
    uint32_t w0, uint32_t w1, uint32_t w2, uint32_t w3,
    uint64_t hibit
) {
    uint64_t t0 = (uint64_t)w0;
    uint64_t t1 = (uint64_t)w1;
    uint64_t t2 = (uint64_t)w2;
    uint64_t t3 = (uint64_t)w3;

    uint64_t h0 = acc.h0 + (t0 & M26);
    uint64_t h1 = acc.h1 + (((t0 >> 26) | (t1 << 6)) & M26);
    uint64_t h2 = acc.h2 + (((t1 >> 20) | (t2 << 12)) & M26);
    uint64_t h3 = acc.h3 + (((t2 >> 14) | (t3 << 18)) & M26);
    uint64_t h4 = acc.h4 + (t3 >> 8) + hibit;

    uint64_t d0 = h0 * pk->r0 + h1 * pk->s4 + h2 * pk->s3 + h3 * pk->s2 + h4 * pk->s1;
    uint64_t d1 = h0 * pk->r1 + h1 * pk->r0 + h2 * pk->s4 + h3 * pk->s3 + h4 * pk->s2;
    uint64_t d2 = h0 * pk->r2 + h1 * pk->r1 + h2 * pk->r0 + h3 * pk->s4 + h4 * pk->s3;
    uint64_t d3 = h0 * pk->r3 + h1 * pk->r2 + h2 * pk->r1 + h3 * pk->r0 + h4 * pk->s4;
    uint64_t d4 = h0 * pk->r4 + h1 * pk->r3 + h2 * pk->r2 + h3 * pk->r1 + h4 * pk->r0;

    uint64_t c = d0 >> 26;
    uint64_t nh0 = d0 & M26;
    d1 += c;
    c = d1 >> 26;
    uint64_t nh1 = d1 & M26;
    d2 += c;
    c = d2 >> 26;
    uint64_t nh2 = d2 & M26;
    d3 += c;
    c = d3 >> 26;
    uint64_t nh3 = d3 & M26;
    d4 += c;
    c = d4 >> 26;
    uint64_t nh4 = d4 & M26;

    nh0 += c * 5ULL;
    c = nh0 >> 26;
    nh0 &= M26;
    nh1 += c;

    PolyAcc out = {nh0, nh1, nh2, nh3, nh4};
    return out;
}

static PolyTag poly_finish(const PolyKey *pk, PolyAcc acc) {
    uint64_t c = acc.h1 >> 26;
    uint64_t h1 = acc.h1 & M26;
    uint64_t h2 = acc.h2 + c;
    c = h2 >> 26;
    h2 &= M26;
    uint64_t h3 = acc.h3 + c;
    c = h3 >> 26;
    h3 &= M26;
    uint64_t h4 = acc.h4 + c;
    c = h4 >> 26;
    h4 &= M26;
    uint64_t h0 = acc.h0 + c * 5ULL;
    c = h0 >> 26;
    h0 &= M26;
    h1 += c;

    uint64_t g0 = h0 + 5ULL;
    c = g0 >> 26;
    g0 &= M26;
    uint64_t g1 = h1 + c;
    c = g1 >> 26;
    g1 &= M26;
    uint64_t g2 = h2 + c;
    c = g2 >> 26;
    g2 &= M26;
    uint64_t g3 = h3 + c;
    c = g3 >> 26;
    g3 &= M26;
    int64_t g4 = (int64_t)(h4 + c) - (int64_t)LIMB_MOD;

    uint64_t r0 = (g4 >= 0) ? g0 : h0;
    uint64_t r1 = (g4 >= 0) ? g1 : h1;
    uint64_t r2 = (g4 >= 0) ? g2 : h2;
    uint64_t r3 = (g4 >= 0) ? g3 : h3;
    uint64_t r4 = (g4 >= 0) ? (uint64_t)g4 : h4;

    uint64_t f0 = (r0 | (r1 << 26)) & M32;
    uint64_t f1 = ((r1 >> 6) | (r2 << 20)) & M32;
    uint64_t f2 = ((r2 >> 12) | (r3 << 14)) & M32;
    uint64_t f3 = ((r3 >> 18) | (r4 << 8)) & M32;

    uint64_t s0 = f0 + pk->pad0;
    uint64_t s1 = f1 + pk->pad1 + (s0 >> 32);
    uint64_t s2 = f2 + pk->pad2 + (s1 >> 32);
    uint64_t s3 = f3 + pk->pad3 + (s2 >> 32);

    PolyTag tag = {
        (uint32_t)(s0 & M32),
        (uint32_t)(s1 & M32),
        (uint32_t)(s2 & M32),
        (uint32_t)(s3 & M32)
    };
    return tag;
}

static int verify_rfc8439_kat(void) {
    PolyKey pk = poly_init_key(
        0x78bed685U, 0x336d5557U, 0xfe52447fU, 0xa806d542U,
        0x8a800301U, 0xfdb20dfbU, 0xaff6bf4aU, 0x1bf54941U
    );
    PolyAcc acc = {0, 0, 0, 0, 0};
    acc = poly_block(&pk, acc, 0x70797243U, 0x72676f74U, 0x69687061U, 0x6f462063U, HIBIT_FULL);
    acc = poly_block(&pk, acc, 0x206d7572U, 0x65736552U, 0x68637261U, 0x6f724720U, HIBIT_FULL);
    acc = poly_block(&pk, acc, 0x00017075U, 0U, 0U, 0U, 0ULL);
    PolyTag tag = poly_finish(&pk, acc);
    return (tag.w0 == 0xc11d06a8U &&
            tag.w1 == 0xc6365130U &&
            tag.w2 == 0xaf8b2bc2U &&
            tag.w3 == 0xa927010cU) ? 1 : 0;
}

static void print_le32_hex(uint32_t w) {
    printf("%02x%02x%02x%02x",
        (unsigned)(w & 0xffU),
        (unsigned)((w >> 8) & 0xffU),
        (unsigned)((w >> 16) & 0xffU),
        (unsigned)((w >> 24) & 0xffU));
}

int main(void) {
    int kat_ok = verify_rfc8439_kat();

    uint32_t st = INIT_SEED;
    uint32_t kw[8];
    for (int i = 0; i < 8; i++) {
        st = xorshift32(st);
        kw[i] = st;
    }
    PolyKey pk = poly_init_key(kw[0], kw[1], kw[2], kw[3], kw[4], kw[5], kw[6], kw[7]);

    uint32_t *words = (uint32_t *)malloc((size_t)TOTAL_WORDS * sizeof(uint32_t));
    if (!words) {
        return 1;
    }
    for (int i = 0; i < TOTAL_WORDS; i++) {
        st = xorshift32(st);
        words[i] = st;
    }

    PolyAcc acc = {0, 0, 0, 0, 0};
    for (int b = 0; b < NUM_BLOCKS; b++) {
        int off = b * WORDS_PER_BLOCK;
        acc = poly_block(
            &pk, acc,
            words[off], words[off + 1], words[off + 2], words[off + 3],
            HIBIT_FULL
        );
    }
    PolyTag tag = poly_finish(&pk, acc);
    free(words);

    printf("w96_poly1305_mac blocks=%d bytes=%d kat_ok=%d tag=", NUM_BLOCKS, TOTAL_BYTES, kat_ok);
    print_le32_hex(tag.w0);
    print_le32_hex(tag.w1);
    print_le32_hex(tag.w2);
    print_le32_hex(tag.w3);
    putchar('\n');
    return 0;
}
