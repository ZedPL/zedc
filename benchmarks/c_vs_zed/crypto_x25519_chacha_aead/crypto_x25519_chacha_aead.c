/*
 * Deterministic X25519 (RFC 7748, 5x51-bit GF(2^255-19)) + ChaCha20-Poly1305 AEAD (RFC 8439) Benchmark.
 *
 * Runs constant-time X25519 Montgomery-ladder Diffie-Hellman key exchanges in 5x51-bit limbs,
 * derives per-session AEAD keys directly from shared secrets, executes multi-block RFC 8439
 * ChaCha20-Poly1305 encrypt/authenticate/verify/decrypt rounds, and verifies RFC 7748 & RFC 8439 KATs.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define M51 ((int64_t)2251799813685247LL)
#define M32 ((int64_t)4294967295LL)
#define M26 ((int64_t)67108863LL)
#define M25 ((int64_t)33554431LL)
#define A24 ((int64_t)121665LL)

typedef struct {
    int64_t hi;
    int64_t lo;
} Fnv64;

typedef struct {
    int64_t l0, l1, l2, l3, l4;
} Fe;

static inline int64_t m51(int64_t x) { return x & M51; }
static inline int64_t m32(int64_t x) { return x & M32; }
static inline int64_t m27(int64_t x) { return x & 134217727LL; }
static inline int64_t m26(int64_t x) { return x & M26; }
static inline int64_t m25(int64_t x) { return x & M25; }

static inline int64_t ct_sel(int64_t a, int64_t b, int64_t mask) {
    return a ^ ((a ^ b) & mask);
}

static inline Fe fe5(int64_t l0, int64_t l1, int64_t l2, int64_t l3, int64_t l4) {
    Fe r = {l0, l1, l2, l3, l4};
    return r;
}

static inline Fe fe_select(Fe a, Fe b, int64_t sel) {
    int64_t mk = -sel;
    return fe5(
        ct_sel(a.l0, b.l0, mk), ct_sel(a.l1, b.l1, mk),
        ct_sel(a.l2, b.l2, mk), ct_sel(a.l3, b.l3, mk),
        ct_sel(a.l4, b.l4, mk));
}

static Fnv64 fnv64_init(void) {
    Fnv64 h = {3421674724LL, 2216829733LL};
    return h;
}

static Fnv64 fnv64_byte(Fnv64 h, int64_t b) {
    int64_t xlo = (h.lo & M32) ^ (b & 255LL);
    int64_t p = xlo * 435LL;
    int64_t nhi = ((h.hi & M32) * 435LL + (p >> 32) + (xlo & 16777215LL) * 256LL) & M32;
    Fnv64 r = {nhi, p & M32};
    return r;
}

static Fnv64 fold_bytes(Fnv64 h, const uint8_t *bs, int step, int cnt) {
    for (int i = 0; i < cnt; i++) {
        h = fnv64_byte(h, (int64_t)bs[i * step]);
    }
    return h;
}

static int ct_bytes_eq(const uint8_t *a, const uint8_t *b, int n) {
    int diff = 0;
    for (int i = 0; i < n; i++) {
        diff |= (int)(a[i] ^ b[i]);
    }
    return diff == 0;
}

static void from_hex(const char *s, uint8_t *out, int n) {
    for (int i = 0; i < n; i++) {
        int b0 = (unsigned char)s[i * 2];
        int b1 = (unsigned char)s[i * 2 + 1];
        int h0 = (b0 >= 'a') ? (b0 - 87) : (b0 - '0');
        int h1 = (b1 >= 'a') ? (b1 - 87) : (b1 - '0');
        out[i] = (uint8_t)(((h0 & 15) << 4) | (h1 & 15));
    }
}

static inline int64_t le32(const uint8_t *b, int off) {
    return (int64_t)b[off]
         | ((int64_t)b[off + 1] << 8)
         | ((int64_t)b[off + 2] << 16)
         | ((int64_t)b[off + 3] << 24);
}

static inline void store_le32(uint8_t *a, int off, int64_t v) {
    int64_t u = v & M32;
    a[off] = (uint8_t)(u & 255LL);
    a[off + 1] = (uint8_t)((u >> 8) & 255LL);
    a[off + 2] = (uint8_t)((u >> 16) & 255LL);
    a[off + 3] = (uint8_t)((u >> 24) & 255LL);
}

/* ---- GF(2^255 - 19) arithmetic in 5x51-bit limbs ---- */

static Fe fe_carry5(int64_t r0, int64_t r1, int64_t r2, int64_t r3, int64_t r4) {
    int64_t t1 = r1 + (r0 >> 51);
    int64_t t2 = r2 + (t1 >> 51);
    int64_t t3 = r3 + (t2 >> 51);
    int64_t t4 = r4 + (t3 >> 51);
    int64_t u0 = m51(r0) + (t4 >> 51) * 19LL;
    int64_t u1 = m51(t1) + (u0 >> 51);
    int64_t u2 = m51(t2) + (u1 >> 51);
    int64_t u3 = m51(t3) + (u2 >> 51);
    int64_t u4 = m51(t4) + (u3 >> 51);
    int64_t v0 = m51(u0) + (u4 >> 51) * 19LL;
    int64_t v1 = m51(u1) + (v0 >> 51);
    return fe5(m51(v0), m51(v1), m51(u2) + (v1 >> 51), m51(u3), m51(u4));
}

static Fe fe_canon(Fe a) {
    Fe c = fe_carry5(a.l0, a.l1, a.l2, a.l3, a.l4);
    int64_t g0 = c.l0 + 19LL;
    int64_t g1 = c.l1 + (g0 >> 51);
    int64_t g2 = c.l2 + (g1 >> 51);
    int64_t g3 = c.l3 + (g2 >> 51);
    int64_t g4 = c.l4 + (g3 >> 51);
    Fe g = fe5(m51(g0), m51(g1), m51(g2), m51(g3), m51(g4));
    return fe_select(c, g, g4 >> 51);
}

static Fe fe_add(Fe a, Fe b) {
    return fe_carry5(a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3, a.l4 + b.l4);
}

static Fe fe_sub(Fe a, Fe b) {
    int64_t p2 = M51 * 2LL;
    return fe_carry5(
        a.l0 + (M51 - 18LL) * 2LL - b.l0,
        a.l1 + p2 - b.l1,
        a.l2 + p2 - b.l2,
        a.l3 + p2 - b.l3,
        a.l4 + p2 - b.l4);
}

static Fe fe_mul_a24(Fe a) {
    int64_t q0 = m26(a.l0) * A24, h0 = (a.l0 >> 26) * A24;
    int64_t r0 = q0 + (m25(h0) << 26);
    int64_t q1 = m26(a.l1) * A24, h1 = (a.l1 >> 26) * A24;
    int64_t r1 = q1 + (m25(h1) << 26) + (h0 >> 25) + (r0 >> 51);
    int64_t q2 = m26(a.l2) * A24, h2 = (a.l2 >> 26) * A24;
    int64_t r2 = q2 + (m25(h2) << 26) + (h1 >> 25) + (r1 >> 51);
    int64_t q3 = m26(a.l3) * A24, h3 = (a.l3 >> 26) * A24;
    int64_t r3 = q3 + (m25(h3) << 26) + (h2 >> 25) + (r2 >> 51);
    int64_t q4 = m26(a.l4) * A24, h4 = (a.l4 >> 26) * A24;
    int64_t r4 = q4 + (m25(h4) << 26) + (h3 >> 25) + (r3 >> 51);
    int64_t c = (h4 >> 25) + (r4 >> 51);
    return fe_carry5(m51(r0) + c * 19LL, m51(r1), m51(r2), m51(r3), m51(r4));
}

static Fe fe_mul(Fe a, Fe b) {
    int64_t a0 = m26(a.l0), a1 = a.l0 >> 26, a2 = m26(a.l1), a3 = a.l1 >> 26;
    int64_t a4 = m26(a.l2), a5 = a.l2 >> 26, a6 = m26(a.l3), a7 = a.l3 >> 26;
    int64_t a8 = m26(a.l4), a9 = a.l4 >> 26;
    int64_t b0 = m26(b.l0), b1 = b.l0 >> 26, b2 = m26(b.l1), b3 = b.l1 >> 26;
    int64_t b4 = m26(b.l2), b5 = b.l2 >> 26, b6 = m26(b.l3), b7 = b.l3 >> 26;
    int64_t b8 = m26(b.l4), b9 = b.l4 >> 26;
    int64_t a1_2 = a1 * 2LL, a3_2 = a3 * 2LL, a5_2 = a5 * 2LL, a7_2 = a7 * 2LL, a9_2 = a9 * 2LL;
    int64_t b1_19 = b1 * 19LL, b2_19 = b2 * 19LL, b3_19 = b3 * 19LL;
    int64_t b4_19 = b4 * 19LL, b5_19 = b5 * 19LL, b6_19 = b6 * 19LL;
    int64_t b7_19 = b7 * 19LL, b8_19 = b8 * 19LL, b9_19 = b9 * 19LL;

    int64_t c0 = a0*b0 + a1_2*b9_19 + a2*b8_19 + a3_2*b7_19 + a4*b6_19
               + a5_2*b5_19 + a6*b4_19 + a7_2*b3_19 + a8*b2_19 + a9_2*b1_19;
    int64_t c1 = a0*b1 + a1*b0 + a2*b9_19 + a3*b8_19 + a4*b7_19
               + a5*b6_19 + a6*b5_19 + a7*b4_19 + a8*b3_19 + a9*b2_19;
    int64_t c2 = a0*b2 + a1_2*b1 + a2*b0 + a3_2*b9_19 + a4*b8_19
               + a5_2*b7_19 + a6*b6_19 + a7_2*b5_19 + a8*b4_19 + a9_2*b3_19;
    int64_t c3 = a0*b3 + a1*b2 + a2*b1 + a3*b0 + a4*b9_19
               + a5*b8_19 + a6*b7_19 + a7*b6_19 + a8*b5_19 + a9*b4_19;
    int64_t c4 = a0*b4 + a1_2*b3 + a2*b2 + a3_2*b1 + a4*b0
               + a5_2*b9_19 + a6*b8_19 + a7_2*b7_19 + a8*b6_19 + a9_2*b5_19;
    int64_t c5 = a0*b5 + a1*b4 + a2*b3 + a3*b2 + a4*b1
               + a5*b0 + a6*b9_19 + a7*b8_19 + a8*b7_19 + a9*b6_19;
    int64_t c6 = a0*b6 + a1_2*b5 + a2*b4 + a3_2*b3 + a4*b2
               + a5_2*b1 + a6*b0 + a7_2*b9_19 + a8*b8_19 + a9_2*b7_19;
    int64_t c7 = a0*b7 + a1*b6 + a2*b5 + a3*b4 + a4*b3
               + a5*b2 + a6*b1 + a7*b0 + a8*b9_19 + a9*b8_19;
    int64_t c8 = a0*b8 + a1_2*b7 + a2*b6 + a3_2*b5 + a4*b4
               + a5_2*b3 + a6*b2 + a7_2*b1 + a8*b0 + a9_2*b9_19;
    int64_t c9 = a0*b9 + a1*b8 + a2*b7 + a3*b6 + a4*b5
               + a5*b4 + a6*b3 + a7*b2 + a8*b1 + a9*b0;

    int64_t k1 = c1 + (c0 >> 26);
    int64_t k2 = c2 + (k1 >> 25);
    int64_t k3 = c3 + (k2 >> 26);
    int64_t k4 = c4 + (k3 >> 25);
    int64_t k5 = c5 + (k4 >> 26);
    int64_t k6 = c6 + (k5 >> 25);
    int64_t k7 = c7 + (k6 >> 26);
    int64_t k8 = c8 + (k7 >> 25);
    int64_t k9 = c9 + (k8 >> 26);
    int64_t l0 = m26(c0) + (m25(k1) << 26) + (k9 >> 25) * 19LL;
    int64_t l1 = m26(k2) + (m25(k3) << 26);
    int64_t l2 = m26(k4) + (m25(k5) << 26);
    int64_t l3 = m26(k6) + (m25(k7) << 26);
    int64_t l4 = m26(k8) + (m25(k9) << 26);
    return fe_carry5(l0, l1, l2, l3, l4);
}

static inline Fe fe_sqr(Fe a) { return fe_mul(a, a); }

static Fe fe_sqn(Fe a, int n) {
    Fe x = a;
    for (int i = 0; i < n; i++) x = fe_sqr(x);
    return x;
}

static Fe fe_inv(Fe z) {
    Fe z2 = fe_sqr(z);
    Fe z9 = fe_mul(fe_sqn(z2, 2), z);
    Fe z11 = fe_mul(z9, z2);
    Fe t0 = fe_mul(fe_sqr(z11), z9);
    Fe t1 = fe_mul(fe_sqn(t0, 5), t0);
    Fe t2 = fe_mul(fe_sqn(t1, 10), t1);
    Fe t3 = fe_mul(fe_sqn(t2, 20), t2);
    Fe t4 = fe_mul(fe_sqn(t3, 10), t1);
    Fe t5 = fe_mul(fe_sqn(t4, 50), t4);
    Fe t6 = fe_mul(fe_sqn(t5, 100), t5);
    Fe t7 = fe_mul(fe_sqn(t6, 50), t4);
    return fe_mul(fe_sqn(t7, 5), z11);
}

static int64_t load56(const uint8_t *b, int o, int mask31) {
    int64_t b6 = (o + 6 == 31 && mask31) ? (int64_t)(b[31] & 127) : (int64_t)b[o + 6];
    return (int64_t)b[o]
         + ((int64_t)b[o + 1] << 8)
         + ((int64_t)b[o + 2] << 16)
         + ((int64_t)b[o + 3] << 24)
         + ((int64_t)b[o + 4] << 32)
         + ((int64_t)b[o + 5] << 40)
         + (b6 << 48);
}

static Fe fe_from_le(const uint8_t *b) {
    int64_t l0 = m51(load56(b, 0, 0));
    int64_t l1 = m51(load56(b, 6, 0) >> 3);
    int64_t l2 = m51((load56(b, 12, 0) >> 6) + (((int64_t)b[19] & 1LL) << 50));
    int64_t l3 = m51(load56(b, 19, 0) >> 1);
    int64_t l4 = m51(load56(b, 25, 1) >> 4);
    return fe5(l0, l1, l2, l3, l4);
}

static int64_t fe_limb(Fe a, int i) {
    if (i == 0) return a.l0;
    if (i == 1) return a.l1;
    if (i == 2) return a.l2;
    if (i == 3) return a.l3;
    return a.l4;
}

static void fe_to_le(Fe a, uint8_t out[32]) {
    Fe c = fe_canon(a);
    for (int i = 0; i < 32; i++) {
        int bit = i * 8;
        int li = bit / 51;
        int sh = bit % 51;
        int64_t v = fe_limb(c, li) >> sh;
        if (sh > 43 && li < 4) {
            v |= fe_limb(c, li + 1) << (51 - sh);
        }
        out[i] = (uint8_t)(v & 255LL);
    }
}

static void x25519(const uint8_t k_in[32], const uint8_t u_in[32], uint8_t out[32]) {
    uint8_t k[32];
    memcpy(k, k_in, 32);
    k[0] &= 248;
    k[31] = (uint8_t)((k[31] & 127) | 64);
    Fe x1 = fe_from_le(u_in);
    Fe x2 = fe5(1, 0, 0, 0, 0);
    Fe z2 = fe5(0, 0, 0, 0, 0);
    Fe x3 = x1;
    Fe z3 = fe5(1, 0, 0, 0, 0);
    int64_t swap = 0;
    for (int i = 0; i < 255; i++) {
        int t = 254 - i;
        int64_t kt = (int64_t)((k[t >> 3] >> (t & 7)) & 1);
        int64_t sw = swap ^ kt;
        Fe sx2 = fe_select(x2, x3, sw), sz2 = fe_select(z2, z3, sw);
        Fe sx3 = fe_select(x3, x2, sw), sz3 = fe_select(z3, z2, sw);
        Fe a = fe_add(sx2, sz2);
        Fe aa = fe_sqr(a);
        Fe b = fe_sub(sx2, sz2);
        Fe bb = fe_sqr(b);
        Fe e = fe_sub(aa, bb);
        Fe c = fe_add(sx3, sz3);
        Fe d = fe_sub(sx3, sz3);
        Fe da = fe_mul(d, a);
        Fe cb = fe_mul(c, b);
        x3 = fe_sqr(fe_add(da, cb));
        z3 = fe_mul(x1, fe_sqr(fe_sub(da, cb)));
        x2 = fe_mul(aa, bb);
        z2 = fe_mul(e, fe_add(aa, fe_mul_a24(e)));
        swap = kt;
    }
    Fe fx2 = fe_select(x2, x3, swap);
    Fe fz2 = fe_select(z2, z3, swap);
    fe_to_le(fe_mul(fx2, fe_inv(fz2)), out);
}

/* ---- RFC 8439 ChaCha20-Poly1305 AEAD ---- */

static inline void qr(int64_t *a, int64_t *b, int64_t *c, int64_t *d) {
    int64_t ai = *a & M32, bi = *b & M32, ci = *c & M32, di = *d & M32;
    int64_t a1 = (ai + bi) & M32;
    int64_t xd1 = di ^ a1;
    int64_t d1 = ((xd1 << 16) & M32) | (xd1 >> 16);
    int64_t c1 = (ci + d1) & M32;
    int64_t xb1 = bi ^ c1;
    int64_t b1 = ((xb1 << 12) & M32) | (xb1 >> 20);
    int64_t a2 = (a1 + b1) & M32;
    int64_t xd2 = d1 ^ a2;
    int64_t d2 = ((xd2 << 8) & M32) | (xd2 >> 24);
    int64_t c2 = (c1 + d2) & M32;
    int64_t xb2 = b1 ^ c2;
    *a = a2;
    *b = ((xb2 << 7) & M32) | (xb2 >> 25);
    *c = c2;
    *d = d2;
}

static void xor_word(uint8_t *dst, const uint8_t *src, int p, int64_t w) {
    int64_t u = w & M32;
    dst[p] = (uint8_t)(src[p] ^ (u & 255LL));
    dst[p + 1] = (uint8_t)(src[p + 1] ^ ((u >> 8) & 255LL));
    dst[p + 2] = (uint8_t)(src[p + 2] ^ ((u >> 16) & 255LL));
    dst[p + 3] = (uint8_t)(src[p + 3] ^ ((u >> 24) & 255LL));
}

static void chacha20_xor(const uint8_t key[32], int64_t counter, const uint8_t nonce[12],
                         const uint8_t *src, uint8_t *dst, int nlen) {
    int64_t s[16] = {
        1634760805LL, 857760878LL, 2036477234LL, 1797285236LL,
        le32(key, 0), le32(key, 4), le32(key, 8), le32(key, 12),
        le32(key, 16), le32(key, 20), le32(key, 24), le32(key, 28),
        0, le32(nonce, 0), le32(nonce, 4), le32(nonce, 8)
    };
    int64_t blk = counter & M32;
    for (int off = 0; off < nlen; off += 64) {
        int64_t x[16];
        memcpy(x, s, sizeof(x));
        x[12] = blk;
        for (int r = 0; r < 10; r++) {
            qr(&x[0], &x[4], &x[8], &x[12]);
            qr(&x[1], &x[5], &x[9], &x[13]);
            qr(&x[2], &x[6], &x[10], &x[14]);
            qr(&x[3], &x[7], &x[11], &x[15]);
            qr(&x[0], &x[5], &x[10], &x[15]);
            qr(&x[1], &x[6], &x[11], &x[12]);
            qr(&x[2], &x[7], &x[8], &x[13]);
            qr(&x[3], &x[4], &x[9], &x[14]);
        }
        int rem = nlen - off;
        if (rem >= 64) {
            for (int w = 0; w < 16; w++) {
                int64_t add = (w == 12) ? blk : s[w];
                xor_word(dst, src, off + w * 4, x[w] + add);
            }
        } else {
            uint8_t ks[64] = {0};
            uint8_t z64[64] = {0};
            for (int w = 0; w < 16; w++) {
                int64_t add = (w == 12) ? blk : s[w];
                xor_word(ks, z64, w * 4, x[w] + add);
            }
            for (int i = 0; i < rem; i++) {
                dst[off + i] = (uint8_t)(src[off + i] ^ ks[i]);
            }
        }
        blk = (blk + 1) & M32;
    }
}

static void poly_blocks(const int64_t rk[5], int64_t h[5], const uint8_t *data, int len, int64_t hibit) {
    int64_t r0 = m26(rk[0]), r1 = m26(rk[1]), r2 = m26(rk[2]), r3 = m26(rk[3]), r4 = m26(rk[4]);
    int64_t s1 = r1 * 5LL, s2 = r2 * 5LL, s3 = r3 * 5LL, s4 = r4 * 5LL;
    int64_t hb = hibit & 16777216LL;
    int64_t h0 = m27(h[0]), h1 = m27(h[1]), h2 = m27(h[2]), h3 = m27(h[3]), h4 = m27(h[4]);
    for (int off = 0; off + 16 <= len; off += 16) {
        int64_t b0 = le32(data, off), b1 = le32(data, off + 4);
        int64_t b2 = le32(data, off + 8), b3 = le32(data, off + 12);
        int64_t a0 = h0 + m26(b0);
        int64_t a1 = h1 + m26((b0 >> 26) | (b1 << 6));
        int64_t a2 = h2 + m26((b1 >> 20) | (b2 << 12));
        int64_t a3 = h3 + m26((b2 >> 14) | (b3 << 18));
        int64_t a4 = h4 + ((b3 >> 8) | hb);
        int64_t d0 = a0*r0 + a1*s4 + a2*s3 + a3*s2 + a4*s1;
        int64_t d1 = a0*r1 + a1*r0 + a2*s4 + a3*s3 + a4*s2 + (d0 >> 26);
        int64_t d2 = a0*r2 + a1*r1 + a2*r0 + a3*s4 + a4*s3 + (d1 >> 26);
        int64_t d3 = a0*r3 + a1*r2 + a2*r1 + a3*r0 + a4*s4 + (d2 >> 26);
        int64_t d4 = a0*r4 + a1*r3 + a2*r2 + a3*r1 + a4*r0 + (d3 >> 26);
        int64_t o0 = m26(d0) + (d4 >> 26) * 5LL;
        h0 = m26(o0);
        h1 = m26(d1) + (o0 >> 26);
        h2 = m26(d2);
        h3 = m26(d3);
        h4 = m26(d4);
    }
    h[0] = h0; h[1] = h1; h[2] = h2; h[3] = h3; h[4] = h4;
}

static void poly_feed(const int64_t rk[5], int64_t h[5], const uint8_t *data, int len) {
    poly_blocks(rk, h, data, len, 16777216LL);
    int rem = len % 16;
    if (rem != 0) {
        uint8_t tail[16] = {0};
        memcpy(tail, data + (len - rem), (size_t)rem);
        poly_blocks(rk, h, tail, 16, 16777216LL);
    }
}

static void poly1305_aead_tag(const uint8_t key[32], const uint8_t nonce[12],
                              const uint8_t *aad, int aad_len,
                              const uint8_t *ct, int ct_len, uint8_t tag[16]) {
    uint8_t z32[32] = {0}, otk[32] = {0};
    chacha20_xor(key, 0, nonce, z32, otk, 32);
    int64_t t0 = le32(otk, 0), t1 = le32(otk, 4), t2 = le32(otk, 8), t3 = le32(otk, 12);
    int64_t rk[5] = {
        t0 & 67108863LL,
        ((t0 >> 26) | (t1 << 6)) & 67108611LL,
        ((t1 >> 20) | (t2 << 12)) & 67092735LL,
        ((t2 >> 14) | (t3 << 18)) & 66076671LL,
        (t3 >> 8) & 1048575LL
    };
    int64_t h[5] = {0, 0, 0, 0, 0};
    poly_feed(rk, h, aad, aad_len);
    poly_feed(rk, h, ct, ct_len);
    uint8_t lens[16] = {0};
    store_le32(lens, 0, aad_len);
    store_le32(lens, 8, ct_len);
    poly_blocks(rk, h, lens, 16, 16777216LL);

    int64_t a0 = m27(h[0]), a1 = m27(h[1]), a2 = m27(h[2]), a3 = m27(h[3]), a4 = m27(h[4]);
    int64_t p2 = a2 + (a1 >> 26);
    int64_t p3 = a3 + (p2 >> 26);
    int64_t p4 = a4 + (p3 >> 26);
    int64_t p0 = a0 + (p4 >> 26) * 5LL;
    int64_t h0 = m26(p0), h1 = m26(a1) + (p0 >> 26), h2 = m26(p2), h3 = m26(p3), h4 = m26(p4);
    int64_t g0 = h0 + 5LL;
    int64_t g1 = h1 + (g0 >> 26);
    int64_t g2 = h2 + (g1 >> 26);
    int64_t g3 = h3 + (g2 >> 26);
    int64_t g4 = h4 + (g3 >> 26);
    int64_t m = (g4 >> 26) * M26;
    int64_t k0 = ct_sel(h0, m26(g0), m), k1 = ct_sel(h1, m26(g1), m), k2 = ct_sel(h2, m26(g2), m);
    int64_t k3 = ct_sel(h3, m26(g3), m), k4 = ct_sel(h4, m26(g4), m);
    int64_t f0 = ((k0 | (k1 << 26)) & M32) + le32(otk, 16);
    int64_t f1 = (f0 >> 32) + (((k1 >> 6) | (k2 << 20)) & M32) + le32(otk, 20);
    int64_t f2 = (f1 >> 32) + (((k2 >> 12) | (k3 << 14)) & M32) + le32(otk, 24);
    int64_t f3 = (f2 >> 32) + (((k3 >> 18) | (k4 << 8)) & M32) + le32(otk, 28);
    store_le32(tag, 0, f0);
    store_le32(tag, 4, f1);
    store_le32(tag, 8, f2);
    store_le32(tag, 12, f3);
}

static int verify_kats(void) {
    uint8_t base9[32] = {9};
    uint8_t priv_a[32], priv_b[32], exp_pa[32], exp_pb[32], exp_ss[32];
    uint8_t pub_a[32], pub_b[32], ss_a[32], ss_b[32];
    from_hex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a", priv_a, 32);
    from_hex("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb", priv_b, 32);
    from_hex("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a", exp_pa, 32);
    from_hex("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f", exp_pb, 32);
    from_hex("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742", exp_ss, 32);
    x25519(priv_a, base9, pub_a);
    x25519(priv_b, base9, pub_b);
    x25519(priv_a, pub_b, ss_a);
    x25519(priv_b, pub_a, ss_b);
    int x_ok = ct_bytes_eq(pub_a, exp_pa, 32) && ct_bytes_eq(pub_b, exp_pb, 32)
            && ct_bytes_eq(ss_a, exp_ss, 32) && ct_bytes_eq(ss_b, exp_ss, 32);

    uint8_t key[32], nonce[12], aad[12], exp_tag[16], tag[16], bad_tag[16];
    for (int i = 0; i < 32; i++) key[i] = (uint8_t)(128 + i);
    from_hex("070000004041424344454647", nonce, 12);
    from_hex("50515253c0c1c2c3c4c5c6c7", aad, 12);
    from_hex("1ae10b594f09e26a7e902ecbd0600691", exp_tag, 16);
    const char *pt_s = "Ladies and Gentlemen of the class of '99: If I could offer you only one "
                       "tip for the future, sunscreen would be it.";
    int pt_len = (int)strlen(pt_s);
    uint8_t ct[128] = {0}, dec[128] = {0};
    chacha20_xor(key, 1, nonce, (const uint8_t *)pt_s, ct, pt_len);
    poly1305_aead_tag(key, nonce, aad, 12, ct, pt_len, tag);
    chacha20_xor(key, 1, nonce, ct, dec, pt_len);
    ct[0] ^= 1;
    poly1305_aead_tag(key, nonce, aad, 12, ct, pt_len, bad_tag);
    int a_ok = ct_bytes_eq(tag, exp_tag, 16)
            && ct_bytes_eq((const uint8_t *)pt_s, dec, pt_len)
            && !ct_bytes_eq(bad_tag, exp_tag, 16);
    return (x_ok && a_ok) ? 1 : 0;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc > 1000000) return def_val;
        acc = acc * 10 + (int64_t)(b - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static void print_hex(const uint8_t *bs, int n) {
    for (int i = 0; i < n; i++) printf("%02x", (unsigned)bs[i]);
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int sessions = (int)(scale * 16);
    int msgs_per_sess = 4;
    int msg_bytes = 2048;
    int kat_ok = verify_kats();

    uint8_t base9[32] = {9};
    uint8_t priv_a[32], priv_b[32], pub_a[32], pub_b[32], ss_a[32], ss_b[32];
    uint8_t tag[16] = {0}, vtag[16] = {0};
    uint8_t pt[2048] = {0}, ct[2048] = {0}, dec[2048] = {0};
    Fnv64 ss_hash = fnv64_init();
    Fnv64 ck = fnv64_init();
    int64_t verify_count = 0;

    for (int s = 0; s < sessions; s++) {
        for (int i = 0; i < 32; i++) {
            priv_a[i] = (uint8_t)((s * 37 + i * 13 + 73 + tag[i & 15]) & 255);
            priv_b[i] = (uint8_t)((s * 53 + i * 29 + 191 + tag[(i + 5) & 15]) & 255);
        }
        x25519(priv_a, base9, pub_a);
        x25519(priv_b, base9, pub_b);
        x25519(priv_a, pub_b, ss_a);
        x25519(priv_b, pub_a, ss_b);
        int dh_ok = ct_bytes_eq(ss_a, ss_b, 32);
        ss_hash = fold_bytes(ss_hash, ss_a, 1, 32);
        ck = fold_bytes(ck, ss_a, 1, 32);

        for (int m = 0; m < msgs_per_sess; m++) {
            int64_t mid = (int64_t)(s * msgs_per_sess + m);
            uint8_t nonce[12];
            store_le32(nonce, 0, mid + 1);
            for (int i = 4; i < 12; i++) {
                nonce[i] = (uint8_t)(((16 + i * 11) ^ tag[i - 4]) & 255);
            }
            uint8_t aad[16];
            for (int j = 0; j < 16; j++) {
                aad[j] = (uint8_t)((mid * 31 + j * 17 + tag[j]) & 255);
            }
            int64_t st = (2654435769LL ^ ((mid * 2654435761LL) & M32)) ^ le32(tag, 0);
            for (int w = 0; w < 512; w++) {
                st = ((st & M32) * 1664525LL + 1013904223LL) & M32;
                store_le32(pt, w * 4, st);
            }
            chacha20_xor(ss_a, 1, nonce, pt, ct, msg_bytes);
            poly1305_aead_tag(ss_a, nonce, aad, 16, ct, msg_bytes, tag);
            poly1305_aead_tag(ss_a, nonce, aad, 16, ct, msg_bytes, vtag);
            chacha20_xor(ss_a, 1, nonce, ct, dec, msg_bytes);
            if (dh_ok && ct_bytes_eq(tag, vtag, 16) && ct_bytes_eq(pt, dec, msg_bytes)) {
                verify_count += 1;
            }
            ck = fold_bytes(ck, tag, 1, 16);
            ck = fold_bytes(ck, ct, 32, 64);
            ck = fnv64_byte(fnv64_byte(ck, dec[0]), dec[msg_bytes - 1]);
        }
    }

    printf("crypto_x25519_chacha_aead scale=%" PRId64 " sessions=%d msgs=%d msg_bytes=%d\n",
           scale, sessions, sessions * msgs_per_sess, msg_bytes);
    printf("result kat_pass=%d verify_count=%" PRId64 " shared_secret_hash=%08" PRIx64 "%08" PRIx64
           " tag=",
           kat_ok, verify_count, ss_hash.hi & M32, ss_hash.lo & M32);
    print_hex(tag, 16);
    printf(" fnv64=%08" PRIx64 "%08" PRIx64 "\n", ck.hi & M32, ck.lo & M32);
    return (kat_ok == 1 && verify_count == (int64_t)(sessions * msgs_per_sess)) ? 0 : 1;
}
