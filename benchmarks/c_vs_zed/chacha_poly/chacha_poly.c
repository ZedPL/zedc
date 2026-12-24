/*
 * RFC 8439 ChaCha20-Poly1305 AEAD + Constant-Time Curve25519/X25519 GF(2^255 - 19)
 * Field Arithmetic Benchmark (C99 Reference).
 *
 * Implements:
 *   1. Exact RFC 8439 ChaCha20 20-round quarter-round keystream and XOR encryption/decryption
 *      using 32-bit masked arithmetic.
 *   2. Exact RFC 8439 Poly1305 130-bit MAC authenticator using portable 5x26-bit limbs
 *      (zero 128-bit compiler extensions) and constant-time conditional subtraction.
 *   3. Constant-time Curve25519/X25519 GF(2^255 - 19) modular squaring & multiplication chain
 *      (`fe_sq`, `fe_mul`) in 10x(26/25)-bit limbs (portable 64-bit split of 5x51-bit limbs)
 *      with canonical constant-time reduction and 5x51-bit limb digest.
 *   4. RFC 8439 Sec 2.8.2 AEAD + Sec 2.5.2 Poly1305 + GF(2^255 - 19) self-test verification.
 *
 * Scaling (`argv[1]` = N, default 1):
 *   - Encrypts, authenticates, verifies tag, and decrypts `N * 8` 4 KiB messages (O(N)).
 *   - Runs `N * 256` GF(2^255 - 19) field squaring+multiplication steps (O(N)).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const int MSG_LEN = 4096;
static const int AAD_LEN = 16;
static const int MSGS_PER_SCALE = 8;
static const int FE_OPS_PER_SCALE = 256;

static const uint64_t M26 = 67108863ULL;
static const uint64_t M25 = 33554431ULL;
static const uint64_t M32 = 4294967295ULL;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static inline uint32_t load_le32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static inline void store_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline uint32_t rotl32(uint32_t x, int n) {
    return (uint32_t)(((x << n) | (x >> (32 - n))) & 0xFFFFFFFFu);
}

#define QR(a, b, c, d)                \
    do {                              \
        a = (a + b) & 0xFFFFFFFFu;    \
        d ^= a;                       \
        d = rotl32(d, 16);            \
        c = (c + d) & 0xFFFFFFFFu;    \
        b ^= c;                       \
        b = rotl32(b, 12);            \
        a = (a + b) & 0xFFFFFFFFu;    \
        d ^= a;                       \
        d = rotl32(d, 8);             \
        c = (c + d) & 0xFFFFFFFFu;    \
        b ^= c;                       \
        b = rotl32(b, 7);             \
    } while (0)

static void chacha20_block(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12],
                           uint8_t out[64]) {
    uint32_t s0 = 0x61707865u, s1 = 0x3320646eu, s2 = 0x79622d32u, s3 = 0x6b206574u;
    uint32_t s4 = load_le32(key + 0), s5 = load_le32(key + 4);
    uint32_t s6 = load_le32(key + 8), s7 = load_le32(key + 12);
    uint32_t s8 = load_le32(key + 16), s9 = load_le32(key + 20);
    uint32_t s10 = load_le32(key + 24), s11 = load_le32(key + 28);
    uint32_t s12 = counter;
    uint32_t s13 = load_le32(nonce + 0), s14 = load_le32(nonce + 4), s15 = load_le32(nonce + 8);

    uint32_t x0 = s0, x1 = s1, x2 = s2, x3 = s3;
    uint32_t x4 = s4, x5 = s5, x6 = s6, x7 = s7;
    uint32_t x8 = s8, x9 = s9, x10 = s10, x11 = s11;
    uint32_t x12 = s12, x13 = s13, x14 = s14, x15 = s15;

    for (int r = 0; r < 10; r++) {
        QR(x0, x4, x8, x12);
        QR(x1, x5, x9, x13);
        QR(x2, x6, x10, x14);
        QR(x3, x7, x11, x15);
        QR(x0, x5, x10, x15);
        QR(x1, x6, x11, x12);
        QR(x2, x7, x8, x13);
        QR(x3, x4, x9, x14);
    }

    store_le32(out + 0, (x0 + s0) & 0xFFFFFFFFu);
    store_le32(out + 4, (x1 + s1) & 0xFFFFFFFFu);
    store_le32(out + 8, (x2 + s2) & 0xFFFFFFFFu);
    store_le32(out + 12, (x3 + s3) & 0xFFFFFFFFu);
    store_le32(out + 16, (x4 + s4) & 0xFFFFFFFFu);
    store_le32(out + 20, (x5 + s5) & 0xFFFFFFFFu);
    store_le32(out + 24, (x6 + s6) & 0xFFFFFFFFu);
    store_le32(out + 28, (x7 + s7) & 0xFFFFFFFFu);
    store_le32(out + 32, (x8 + s8) & 0xFFFFFFFFu);
    store_le32(out + 36, (x9 + s9) & 0xFFFFFFFFu);
    store_le32(out + 40, (x10 + s10) & 0xFFFFFFFFu);
    store_le32(out + 44, (x11 + s11) & 0xFFFFFFFFu);
    store_le32(out + 48, (x12 + s12) & 0xFFFFFFFFu);
    store_le32(out + 52, (x13 + s13) & 0xFFFFFFFFu);
    store_le32(out + 56, (x14 + s14) & 0xFFFFFFFFu);
    store_le32(out + 60, (x15 + s15) & 0xFFFFFFFFu);
}

static void chacha20_xor(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12],
                         const uint8_t *src, uint8_t *dst, int len) {
    uint8_t ks[64];
    int off = 0;
    uint32_t blk = counter;
    while (off < len) {
        chacha20_block(key, blk, nonce, ks);
        int n = len - off;
        if (n > 64) {
            n = 64;
        }
        for (int i = 0; i < n; i++) {
            dst[off + i] = (uint8_t)(src[off + i] ^ ks[i]);
        }
        off += n;
        blk = (blk + 1u) & 0xFFFFFFFFu;
    }
}

typedef struct {
    uint64_t r0, r1, r2, r3, r4;
    uint64_t s1, s2, s3, s4;
    uint64_t h0, h1, h2, h3, h4;
    uint64_t p0, p1, p2, p3;
} PolyState;

static void poly_init(PolyState *st, const uint8_t otk[32]) {
    uint64_t t0 = load_le32(otk + 0);
    uint64_t t1 = load_le32(otk + 4);
    uint64_t t2 = load_le32(otk + 8);
    uint64_t t3 = load_le32(otk + 12);

    st->r0 = t0 & 0x03ffffffULL;
    st->r1 = ((t0 >> 26) | (t1 << 6)) & 0x03ffff03ULL;
    st->r2 = ((t1 >> 20) | (t2 << 12)) & 0x03ffc0ffULL;
    st->r3 = ((t2 >> 14) | (t3 << 18)) & 0x03f03fffULL;
    st->r4 = (t3 >> 8) & 0x000fffffULL;

    st->s1 = st->r1 * 5ULL;
    st->s2 = st->r2 * 5ULL;
    st->s3 = st->r3 * 5ULL;
    st->s4 = st->r4 * 5ULL;

    st->h0 = 0;
    st->h1 = 0;
    st->h2 = 0;
    st->h3 = 0;
    st->h4 = 0;

    st->p0 = load_le32(otk + 16);
    st->p1 = load_le32(otk + 20);
    st->p2 = load_le32(otk + 24);
    st->p3 = load_le32(otk + 28);
}

static inline void poly_block_words(PolyState *st, uint64_t b0, uint64_t b1, uint64_t b2,
                                    uint64_t b3, uint64_t hibit) {
    uint64_t h0 = st->h0 + (b0 & M26);
    uint64_t h1 = st->h1 + (((b0 >> 26) | (b1 << 6)) & M26);
    uint64_t h2 = st->h2 + (((b1 >> 20) | (b2 << 12)) & M26);
    uint64_t h3 = st->h3 + (((b2 >> 14) | (b3 << 18)) & M26);
    uint64_t h4 = st->h4 + ((b3 >> 8) | hibit);

    uint64_t r0 = st->r0, r1 = st->r1, r2 = st->r2, r3 = st->r3, r4 = st->r4;
    uint64_t s1 = st->s1, s2 = st->s2, s3 = st->s3, s4 = st->s4;

    uint64_t d0 = h0 * r0 + h1 * s4 + h2 * s3 + h3 * s2 + h4 * s1;
    uint64_t d1 = h0 * r1 + h1 * r0 + h2 * s4 + h3 * s3 + h4 * s2;
    uint64_t d2 = h0 * r2 + h1 * r1 + h2 * r0 + h3 * s4 + h4 * s3;
    uint64_t d3 = h0 * r3 + h1 * r2 + h2 * r1 + h3 * r0 + h4 * s4;
    uint64_t d4 = h0 * r4 + h1 * r3 + h2 * r2 + h3 * r1 + h4 * r0;

    uint64_t c = d0 >> 26;
    h0 = d0 & M26;
    d1 += c;
    c = d1 >> 26;
    h1 = d1 & M26;
    d2 += c;
    c = d2 >> 26;
    h2 = d2 & M26;
    d3 += c;
    c = d3 >> 26;
    h3 = d3 & M26;
    d4 += c;
    c = d4 >> 26;
    h4 = d4 & M26;
    h0 += c * 5ULL;
    c = h0 >> 26;
    h0 &= M26;
    h1 += c;

    st->h0 = h0;
    st->h1 = h1;
    st->h2 = h2;
    st->h3 = h3;
    st->h4 = h4;
}

static void poly_update_bytes(PolyState *st, const uint8_t *data, int len, int zero_pad16) {
    int off = 0;
    while (off + 16 <= len) {
        poly_block_words(st, load_le32(data + off), load_le32(data + off + 4),
                         load_le32(data + off + 8), load_le32(data + off + 12), 1ULL << 24);
        off += 16;
    }
    int rem = len - off;
    if (rem > 0) {
        uint8_t buf[16];
        for (int i = 0; i < 16; i++) {
            buf[i] = (i < rem) ? data[off + i] : 0u;
        }
        uint64_t hibit = 1ULL << 24;
        if (!zero_pad16) {
            buf[rem] = 1u;
            hibit = 0ULL;
        }
        poly_block_words(st, load_le32(buf + 0), load_le32(buf + 4), load_le32(buf + 8),
                         load_le32(buf + 12), hibit);
    }
}

static void poly_finish(const PolyState *st, uint8_t tag[16]) {
    uint64_t h0 = st->h0, h1 = st->h1, h2 = st->h2, h3 = st->h3, h4 = st->h4;
    uint64_t c = h1 >> 26;
    h1 &= M26;
    h2 += c;
    c = h2 >> 26;
    h2 &= M26;
    h3 += c;
    c = h3 >> 26;
    h3 &= M26;
    h4 += c;
    c = h4 >> 26;
    h4 &= M26;
    h0 += c * 5ULL;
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
    uint64_t g4 = h4 + c;
    uint64_t sel = g4 >> 26;
    g4 &= M26;

    uint64_t mask = sel * M26;
    h0 ^= mask & (h0 ^ g0);
    h1 ^= mask & (h1 ^ g1);
    h2 ^= mask & (h2 ^ g2);
    h3 ^= mask & (h3 ^ g3);
    h4 ^= mask & (h4 ^ g4);

    uint64_t w0 = (h0 | (h1 << 26)) & M32;
    uint64_t w1 = ((h1 >> 6) | (h2 << 20)) & M32;
    uint64_t w2 = ((h2 >> 12) | (h3 << 14)) & M32;
    uint64_t w3 = ((h3 >> 18) | (h4 << 8)) & M32;

    uint64_t f = w0 + st->p0;
    uint32_t o0 = (uint32_t)(f & M32);
    f >>= 32;
    f += w1 + st->p1;
    uint32_t o1 = (uint32_t)(f & M32);
    f >>= 32;
    f += w2 + st->p2;
    uint32_t o2 = (uint32_t)(f & M32);
    f >>= 32;
    f += w3 + st->p3;
    uint32_t o3 = (uint32_t)(f & M32);

    store_le32(tag + 0, o0);
    store_le32(tag + 4, o1);
    store_le32(tag + 8, o2);
    store_le32(tag + 12, o3);
}

static void poly1305_aead_tag(const uint8_t key[32], const uint8_t nonce[12],
                              const uint8_t *aad, int aad_len, const uint8_t *ct, int ct_len,
                              uint8_t tag[16]) {
    uint8_t otk_block[64];
    chacha20_block(key, 0u, nonce, otk_block);
    PolyState st;
    poly_init(&st, otk_block);
    poly_update_bytes(&st, aad, aad_len, 1);
    poly_update_bytes(&st, ct, ct_len, 1);
    poly_block_words(&st, (uint64_t)(uint32_t)aad_len, 0ULL, (uint64_t)(uint32_t)ct_len, 0ULL,
                     1ULL << 24);
    poly_finish(&st, tag);
}

static int ct_bytes_eq(const uint8_t *a, const uint8_t *b, int len) {
    uint32_t diff = 0u;
    for (int i = 0; i < len; i++) {
        diff |= (uint32_t)(a[i] ^ b[i]);
    }
    return diff == 0u;
}

typedef struct {
    uint64_t l0, l1, l2, l3, l4, l5, l6, l7, l8, l9;
} Fe;

static inline Fe fe_carry(uint64_t t0, uint64_t t1, uint64_t t2, uint64_t t3, uint64_t t4,
                          uint64_t t5, uint64_t t6, uint64_t t7, uint64_t t8, uint64_t t9) {
    uint64_t c = t0 >> 26;
    uint64_t h0 = t0 & M26;
    t1 += c;
    c = t1 >> 25;
    uint64_t h1 = t1 & M25;
    t2 += c;
    c = t2 >> 26;
    uint64_t h2 = t2 & M26;
    t3 += c;
    c = t3 >> 25;
    uint64_t h3 = t3 & M25;
    t4 += c;
    c = t4 >> 26;
    uint64_t h4 = t4 & M26;
    t5 += c;
    c = t5 >> 25;
    uint64_t h5 = t5 & M25;
    t6 += c;
    c = t6 >> 26;
    uint64_t h6 = t6 & M26;
    t7 += c;
    c = t7 >> 25;
    uint64_t h7 = t7 & M25;
    t8 += c;
    c = t8 >> 26;
    uint64_t h8 = t8 & M26;
    t9 += c;
    c = t9 >> 25;
    uint64_t h9 = t9 & M25;
    h0 += c * 19ULL;
    c = h0 >> 26;
    h0 &= M26;
    h1 += c;
    c = h1 >> 25;
    h1 &= M25;
    h2 += c;
    Fe out = {h0, h1, h2, h3, h4, h5, h6, h7, h8, h9};
    return out;
}

static Fe fe_mul(Fe f, Fe g) {
    uint64_t g1_19 = 19ULL * g.l1, g2_19 = 19ULL * g.l2, g3_19 = 19ULL * g.l3;
    uint64_t g4_19 = 19ULL * g.l4, g5_19 = 19ULL * g.l5, g6_19 = 19ULL * g.l6;
    uint64_t g7_19 = 19ULL * g.l7, g8_19 = 19ULL * g.l8, g9_19 = 19ULL * g.l9;
    uint64_t f1_2 = 2ULL * f.l1, f3_2 = 2ULL * f.l3, f5_2 = 2ULL * f.l5;
    uint64_t f7_2 = 2ULL * f.l7, f9_2 = 2ULL * f.l9;

    uint64_t t0 = f.l0 * g.l0 + f1_2 * g9_19 + f.l2 * g8_19 + f3_2 * g7_19 + f.l4 * g6_19 +
                  f5_2 * g5_19 + f.l6 * g4_19 + f7_2 * g3_19 + f.l8 * g2_19 + f9_2 * g1_19;
    uint64_t t1 = f.l0 * g.l1 + f.l1 * g.l0 + f.l2 * g9_19 + f.l3 * g8_19 + f.l4 * g7_19 +
                  f.l5 * g6_19 + f.l6 * g5_19 + f.l7 * g4_19 + f.l8 * g3_19 + f.l9 * g2_19;
    uint64_t t2 = f.l0 * g.l2 + f1_2 * g.l1 + f.l2 * g.l0 + f3_2 * g9_19 + f.l4 * g8_19 +
                  f5_2 * g7_19 + f.l6 * g6_19 + f7_2 * g5_19 + f.l8 * g4_19 + f9_2 * g3_19;
    uint64_t t3 = f.l0 * g.l3 + f.l1 * g.l2 + f.l2 * g.l1 + f.l3 * g.l0 + f.l4 * g9_19 +
                  f.l5 * g8_19 + f.l6 * g7_19 + f.l7 * g6_19 + f.l8 * g5_19 + f.l9 * g4_19;
    uint64_t t4 = f.l0 * g.l4 + f1_2 * g.l3 + f.l2 * g.l2 + f3_2 * g.l1 + f.l4 * g.l0 +
                  f5_2 * g9_19 + f.l6 * g8_19 + f7_2 * g7_19 + f.l8 * g6_19 + f9_2 * g5_19;
    uint64_t t5 = f.l0 * g.l5 + f.l1 * g.l4 + f.l2 * g.l3 + f.l3 * g.l2 + f.l4 * g.l1 +
                  f.l5 * g.l0 + f.l6 * g9_19 + f.l7 * g8_19 + f.l8 * g7_19 + f.l9 * g6_19;
    uint64_t t6 = f.l0 * g.l6 + f1_2 * g.l5 + f.l2 * g.l4 + f3_2 * g.l3 + f.l4 * g.l2 +
                  f5_2 * g.l1 + f.l6 * g.l0 + f7_2 * g9_19 + f.l8 * g8_19 + f9_2 * g7_19;
    uint64_t t7 = f.l0 * g.l7 + f.l1 * g.l6 + f.l2 * g.l5 + f.l3 * g.l4 + f.l4 * g.l3 +
                  f.l5 * g.l2 + f.l6 * g.l1 + f.l7 * g.l0 + f.l8 * g9_19 + f.l9 * g8_19;
    uint64_t t8 = f.l0 * g.l8 + f1_2 * g.l7 + f.l2 * g.l6 + f3_2 * g.l5 + f.l4 * g.l4 +
                  f5_2 * g.l3 + f.l6 * g.l2 + f7_2 * g.l1 + f.l8 * g.l0 + f9_2 * g9_19;
    uint64_t t9 = f.l0 * g.l9 + f.l1 * g.l8 + f.l2 * g.l7 + f.l3 * g.l6 + f.l4 * g.l5 +
                  f.l5 * g.l4 + f.l6 * g.l3 + f.l7 * g.l2 + f.l8 * g.l1 + f.l9 * g.l0;

    return fe_carry(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9);
}

static Fe fe_sq(Fe f) {
    uint64_t f0_2 = 2ULL * f.l0, f1_2 = 2ULL * f.l1, f2_2 = 2ULL * f.l2;
    uint64_t f3_2 = 2ULL * f.l3, f4_2 = 2ULL * f.l4, f5_2 = 2ULL * f.l5;
    uint64_t f6_2 = 2ULL * f.l6, f7_2 = 2ULL * f.l7;
    uint64_t f1_4 = 4ULL * f.l1, f3_4 = 4ULL * f.l3;
    uint64_t f5_38 = 38ULL * f.l5, f6_19 = 19ULL * f.l6, f6_38 = 38ULL * f.l6;
    uint64_t f7_38 = 38ULL * f.l7, f8_19 = 19ULL * f.l8, f8_38 = 38ULL * f.l8;
    uint64_t f9_38 = 38ULL * f.l9;

    uint64_t t0 = f.l0 * f.l0 + f1_2 * f9_38 + f2_2 * f8_19 + f3_2 * f7_38 + f4_2 * f6_19 +
                  f.l5 * f5_38;
    uint64_t t1 = f0_2 * f.l1 + f.l2 * f9_38 + f.l3 * f8_38 + f.l4 * f7_38 + f.l5 * f6_38;
    uint64_t t2 = f0_2 * f.l2 + f1_2 * f.l1 + f3_2 * f9_38 + f4_2 * f8_19 + f5_2 * f7_38 +
                  f.l6 * f6_19;
    uint64_t t3 = f0_2 * f.l3 + f1_2 * f.l2 + f.l4 * f9_38 + f.l5 * f8_38 + f.l6 * f7_38;
    uint64_t t4 = f0_2 * f.l4 + f1_4 * f.l3 + f.l2 * f.l2 + f5_2 * f9_38 + f6_2 * f8_19 +
                  f.l7 * f7_38;
    uint64_t t5 = f0_2 * f.l5 + f1_2 * f.l4 + f2_2 * f.l3 + f.l6 * f9_38 + f.l7 * f8_38;
    uint64_t t6 = f0_2 * f.l6 + f1_4 * f.l5 + f2_2 * f.l4 + f3_2 * f.l3 + f7_2 * f9_38 +
                  f.l8 * f8_19;
    uint64_t t7 = f0_2 * f.l7 + f1_2 * f.l6 + f2_2 * f.l5 + f3_2 * f.l4 + f.l8 * f9_38;
    uint64_t t8 = f0_2 * f.l8 + f1_4 * f.l7 + f2_2 * f.l6 + f3_4 * f.l5 + f.l4 * f.l4 +
                  f.l9 * f9_38;
    uint64_t t9 = f0_2 * f.l9 + f1_2 * f.l8 + f2_2 * f.l7 + f3_2 * f.l6 + f4_2 * f.l5;

    return fe_carry(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9);
}

static Fe fe_reduce_canonical(Fe f) {
    Fe h = fe_carry(f.l0, f.l1, f.l2, f.l3, f.l4, f.l5, f.l6, f.l7, f.l8, f.l9);
    h = fe_carry(h.l0, h.l1, h.l2, h.l3, h.l4, h.l5, h.l6, h.l7, h.l8, h.l9);

    uint64_t c = h.l2 >> 26;
    h.l2 &= M26;
    h.l3 += c;
    c = h.l3 >> 25;
    h.l3 &= M25;
    h.l4 += c;
    c = h.l4 >> 26;
    h.l4 &= M26;
    h.l5 += c;
    c = h.l5 >> 25;
    h.l5 &= M25;
    h.l6 += c;
    c = h.l6 >> 26;
    h.l6 &= M26;
    h.l7 += c;
    c = h.l7 >> 25;
    h.l7 &= M25;
    h.l8 += c;
    c = h.l8 >> 26;
    h.l8 &= M26;
    h.l9 += c;
    c = h.l9 >> 25;
    h.l9 &= M25;
    h.l0 += c * 19ULL;
    c = h.l0 >> 26;
    h.l0 &= M26;
    h.l1 += c;

    uint64_t g0 = h.l0 + 19ULL;
    c = g0 >> 26;
    g0 &= M26;
    uint64_t g1 = h.l1 + c;
    c = g1 >> 25;
    g1 &= M25;
    uint64_t g2 = h.l2 + c;
    c = g2 >> 26;
    g2 &= M26;
    uint64_t g3 = h.l3 + c;
    c = g3 >> 25;
    g3 &= M25;
    uint64_t g4 = h.l4 + c;
    c = g4 >> 26;
    g4 &= M26;
    uint64_t g5 = h.l5 + c;
    c = g5 >> 25;
    g5 &= M25;
    uint64_t g6 = h.l6 + c;
    c = g6 >> 26;
    g6 &= M26;
    uint64_t g7 = h.l7 + c;
    c = g7 >> 25;
    g7 &= M25;
    uint64_t g8 = h.l8 + c;
    c = g8 >> 26;
    g8 &= M26;
    uint64_t g9 = h.l9 + c;
    uint64_t sel = g9 >> 25;
    g9 &= M25;

    uint64_t mask = sel * M26;
    Fe out = {
        h.l0 ^ (mask & (h.l0 ^ g0)), h.l1 ^ (mask & (h.l1 ^ g1)),
        h.l2 ^ (mask & (h.l2 ^ g2)), h.l3 ^ (mask & (h.l3 ^ g3)),
        h.l4 ^ (mask & (h.l4 ^ g4)), h.l5 ^ (mask & (h.l5 ^ g5)),
        h.l6 ^ (mask & (h.l6 ^ g6)), h.l7 ^ (mask & (h.l7 ^ g7)),
        h.l8 ^ (mask & (h.l8 ^ g8)), h.l9 ^ (mask & (h.l9 ^ g9)),
    };
    return out;
}

static Fe fe_from_bytes(const uint8_t b[32]) {
    uint64_t w0 = load_le32(b + 0);
    uint64_t w1 = load_le32(b + 4);
    uint64_t w2 = load_le32(b + 8);
    uint64_t w3 = load_le32(b + 12);
    uint64_t w4 = load_le32(b + 16);
    uint64_t w5 = load_le32(b + 20);
    uint64_t w6 = load_le32(b + 24);
    uint64_t w7 = load_le32(b + 28) & 0x7FFFFFFFULL;
    Fe out = {
        w0 & M26,
        ((w0 >> 26) | (w1 << 6)) & M25,
        ((w1 >> 19) | (w2 << 13)) & M26,
        ((w2 >> 13) | (w3 << 19)) & M25,
        (w3 >> 6) & M26,
        w4 & M25,
        ((w4 >> 25) | (w5 << 7)) & M26,
        ((w5 >> 19) | (w6 << 13)) & M25,
        ((w6 >> 12) | (w7 << 20)) & M26,
        (w7 >> 6) & M25,
    };
    return out;
}

static int fe_eq(Fe a, Fe b) {
    uint64_t d = (a.l0 ^ b.l0) | (a.l1 ^ b.l1) | (a.l2 ^ b.l2) | (a.l3 ^ b.l3) | (a.l4 ^ b.l4) |
                 (a.l5 ^ b.l5) | (a.l6 ^ b.l6) | (a.l7 ^ b.l7) | (a.l8 ^ b.l8) | (a.l9 ^ b.l9);
    return d == 0ULL;
}

static uint64_t hash_fe_5x51(uint64_t h, Fe c) {
    uint64_t limbs[5] = {
        c.l0 | (c.l1 << 26),
        c.l2 | (c.l3 << 26),
        c.l4 | (c.l5 << 26),
        c.l6 | (c.l7 << 26),
        c.l8 | (c.l9 << 26),
    };
    for (int i = 0; i < 5; i++) {
        h = fnv64_u32(h, (uint32_t)(limbs[i] & M32));
        h = fnv64_u32(h, (uint32_t)(limbs[i] >> 32));
    }
    return h;
}

static int verify_rfc8439_vectors(void) {
    /* RFC 8439 Section 2.8.2 AEAD_CHACHA20_POLY1305 ("Sunscreen") */
    uint8_t key[32];
    for (int i = 0; i < 32; i++) {
        key[i] = (uint8_t)(0x80 + i);
    }
    const uint8_t nonce[12] = {0x07, 0x00, 0x00, 0x00, 0x40, 0x41,
                               0x42, 0x43, 0x44, 0x45, 0x46, 0x47};
    const uint8_t aad[12] = {0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1,
                             0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7};
    const char *pt_str = "Ladies and Gentlemen of the class of '99: If I could offer you only one "
                         "tip for the future, sunscreen would be it.";
    int pt_len = 114;
    uint8_t pt[114], ct[114], dec[114], tag[16], bad_tag[16];
    for (int i = 0; i < pt_len; i++) {
        pt[i] = (uint8_t)pt_str[i];
    }
    const uint8_t exp_tag[16] = {0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a,
                                 0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91};

    chacha20_xor(key, 1u, nonce, pt, ct, pt_len);
    poly1305_aead_tag(key, nonce, aad, 12, ct, pt_len, tag);
    uint64_t ct_h = FNV64_OFFSET;
    for (int i = 0; i < pt_len; i++) {
        ct_h = fnv64_byte(ct_h, ct[i]);
    }
    chacha20_xor(key, 1u, nonce, ct, dec, pt_len);

    int aead_ok = ct_bytes_eq(tag, exp_tag, 16) && ct_h == 0xc09325172a6c282cULL &&
                  ct[0] == 0xd3u && ct[113] == 0x16u && ct_bytes_eq(pt, dec, pt_len);

    ct[0] ^= 1u;
    poly1305_aead_tag(key, nonce, aad, 12, ct, pt_len, bad_tag);
    int tamper_ok = !ct_bytes_eq(bad_tag, exp_tag, 16);

    /* RFC 8439 Section 2.5.2 Poly1305 standalone test vector (34 bytes -> partial block) */
    const uint8_t p_key[32] = {0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33,
                               0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06, 0xa8,
                               0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd,
                               0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49, 0xf5, 0x1b};
    const char *p_str = "Cryptographic Forum Research Group";
    uint8_t p_msg[34], p_tag[16];
    for (int i = 0; i < 34; i++) {
        p_msg[i] = (uint8_t)p_str[i];
    }
    const uint8_t p_exp[16] = {0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6,
                               0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa9};
    PolyState pst;
    poly_init(&pst, p_key);
    poly_update_bytes(&pst, p_msg, 34, 0);
    poly_finish(&pst, p_tag);
    int poly_ok = ct_bytes_eq(p_tag, p_exp, 16);

    /* GF(2^255 - 19) algebraic self-test: 9 * 9^(-1) == 1, fe_sq == fe_mul, p == 0 */
    Fe fe9 = {9ULL, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    Fe fe1 = {1ULL, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    Fe fe0 = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    Fe inv9 = {7456530ULL,  18641351ULL, 59652323ULL, 14913080ULL, 7456540ULL,
               18641351ULL, 59652323ULL, 14913080ULL, 7456540ULL,  18641351ULL};
    Fe p_raw = {M26 - 18ULL, M25, M26, M25, M26, M25, M26, M25, M26, M25};

    int fe_ok = fe_eq(fe_reduce_canonical(fe_mul(fe9, inv9)), fe1) &&
                fe_eq(fe_reduce_canonical(fe_sq(inv9)), fe_reduce_canonical(fe_mul(inv9, inv9))) &&
                fe_eq(fe_reduce_canonical(p_raw), fe0);

    return (aead_ok && tamper_ok && poly_ok && fe_ok) ? 1 : 0;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_msgs = scale * MSGS_PER_SCALE;
    int fe_ops = scale * FE_OPS_PER_SCALE;

    int rfc_pass = verify_rfc8439_vectors();

    uint8_t key[32];
    uint8_t base_nonce[12];
    uint8_t nonce[12];
    uint8_t aad[16];
    uint8_t tag[16];
    uint8_t vtag[16];

    for (int i = 0; i < 32; i++) {
        key[i] = (uint8_t)((0x80 + i * 7) & 0xFF);
    }
    for (int i = 0; i < 12; i++) {
        base_nonce[i] = (uint8_t)((0x10 + i * 11) & 0xFF);
    }
    memset(tag, 0, sizeof(tag));

    uint8_t *pt = (uint8_t *)malloc((size_t)MSG_LEN);
    uint8_t *ct = (uint8_t *)malloc((size_t)MSG_LEN);
    uint8_t *dec = (uint8_t *)malloc((size_t)MSG_LEN);
    if (!pt || !ct || !dec) {
        free(pt);
        free(ct);
        free(dec);
        return 2;
    }

    int64_t verified_bytes = 0;
    uint64_t ck = FNV64_OFFSET;

    for (int m = 0; m < num_msgs; m++) {
        store_le32(nonce + 0, (uint32_t)(m + 1));
        for (int i = 0; i < 8; i++) {
            nonce[4 + i] = (uint8_t)(base_nonce[4 + i] ^ tag[i]);
        }
        for (int j = 0; j < AAD_LEN; j++) {
            aad[j] = (uint8_t)((m * 37 + j * 13 + (int)tag[j]) & 0xFF);
        }

        uint32_t s = (uint32_t)(0x9e3779b9u ^ ((uint32_t)m * 2654435761u) ^ load_le32(tag));
        for (int w = 0; w < MSG_LEN / 4; w++) {
            s = (s * 1664525u + 1013904223u) & 0xFFFFFFFFu;
            store_le32(pt + w * 4, s);
        }

        chacha20_xor(key, 1u, nonce, pt, ct, MSG_LEN);
        poly1305_aead_tag(key, nonce, aad, AAD_LEN, ct, MSG_LEN, tag);

        poly1305_aead_tag(key, nonce, aad, AAD_LEN, ct, MSG_LEN, vtag);
        int tag_ok = ct_bytes_eq(tag, vtag, 16);
        chacha20_xor(key, 1u, nonce, ct, dec, MSG_LEN);
        int pt_ok = ct_bytes_eq(pt, dec, MSG_LEN);
        if (tag_ok && pt_ok) {
            verified_bytes += MSG_LEN;
        }

        for (int i = 0; i < 16; i++) {
            ck = fnv64_byte(ck, tag[i]);
        }
        for (int b = 0; b < 64; b++) {
            ck = fnv64_byte(ck, ct[b * 64]);
        }
        ck = fnv64_byte(ck, dec[0]);
        ck = fnv64_byte(ck, dec[MSG_LEN - 1]);

        for (int i = 0; i < 16; i++) {
            key[i] ^= tag[i];
        }
    }

    free(pt);
    free(ct);
    free(dec);

    uint8_t fe_seed[32];
    for (int i = 0; i < 16; i++) {
        fe_seed[i] = tag[i];
        fe_seed[16 + i] = key[i];
    }
    Fe x = fe_from_bytes(fe_seed);
    Fe y = fe_from_bytes(key);
    y.l0 |= 9ULL;

    for (int k = 0; k < fe_ops; k++) {
        Fe sq = fe_sq(x);
        x = fe_mul(sq, y);
    }
    Fe canon = fe_reduce_canonical(x);
    uint64_t fe_digest = hash_fe_5x51(FNV64_OFFSET, canon);
    ck = hash_fe_5x51(ck, canon);

    char tag_hex[33];
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        tag_hex[i * 2] = HEX[(tag[i] >> 4) & 0xFu];
        tag_hex[i * 2 + 1] = HEX[tag[i] & 0xFu];
    }
    tag_hex[32] = '\0';

    printf("chacha_poly scale=%d msgs=%d msg_bytes=%d fe_ops=%d\n", scale, num_msgs, MSG_LEN,
           fe_ops);
    printf("result rfc_pass=%d verified_bytes=%lld tag=%s fe_digest=%016llx fnv64=%016llx\n",
           rfc_pass, (long long)verified_bytes, tag_hex, (unsigned long long)fe_digest,
           (unsigned long long)ck);

    return (rfc_pass && verified_bytes == (int64_t)num_msgs * (int64_t)MSG_LEN) ? 0 : 1;
}
