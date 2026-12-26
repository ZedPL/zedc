/*
 * Curve25519 X25519 Montgomery Ladder over 5x51-bit GF(2^255 - 19) Field Arithmetic (C99).
 *
 * Pure 64-bit integer limb arithmetic (no 128-bit extensions), constant-time conditional swap,
 * dedicated squaring & Fermat inversion chain, RFC 7748 KAT self-checks, chained iterated
 * Montgomery ladder, and multi-session X25519 Diffie-Hellman key agreement stress workload.
 *
 * Bit-exact parity with Pure Zed (`crypto_ed25519_field_ladder.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define BASE_CHAIN_ITERS 64
#define BASE_DH_SESSIONS 32
#define MASK51 ((int64_t)2251799813685247LL)
#define MASK32 ((int64_t)4294967295LL)
#define MASK26 ((int64_t)67108863LL)
#define MASK25 ((int64_t)33554431LL)

typedef struct {
    int64_t hi;
    int64_t lo;
} Fnv64;

typedef struct {
    int64_t l0;
    int64_t l1;
    int64_t l2;
    int64_t l3;
    int64_t l4;
} Fe;

static inline int64_t m51(int64_t x) { return x & MASK51; }
static inline int64_t m32(int64_t x) { return x & MASK32; }
static inline int64_t m26(int64_t x) { return x & MASK26; }
static inline int64_t m25(int64_t x) { return x & MASK25; }

static inline int64_t ct_sel(int64_t a, int64_t b, int64_t mask) {
    return a ^ ((a ^ b) & mask);
}

static inline Fe fe_make(int64_t l0, int64_t l1, int64_t l2, int64_t l3, int64_t l4) {
    Fe r;
    r.l0 = l0;
    r.l1 = l1;
    r.l2 = l2;
    r.l3 = l3;
    r.l4 = l4;
    return r;
}

static inline Fe fe_select(Fe a, Fe b, int64_t sel) {
    int64_t mk = 0 - sel;
    return fe_make(
        ct_sel(a.l0, b.l0, mk),
        ct_sel(a.l1, b.l1, mk),
        ct_sel(a.l2, b.l2, mk),
        ct_sel(a.l3, b.l3, mk),
        ct_sel(a.l4, b.l4, mk)
    );
}

static inline void fe_cswap(Fe *a, Fe *b, int64_t swap) {
    int64_t mk = 0 - swap;
    int64_t d0 = (a->l0 ^ b->l0) & mk;
    int64_t d1 = (a->l1 ^ b->l1) & mk;
    int64_t d2 = (a->l2 ^ b->l2) & mk;
    int64_t d3 = (a->l3 ^ b->l3) & mk;
    int64_t d4 = (a->l4 ^ b->l4) & mk;
    a->l0 ^= d0;
    b->l0 ^= d0;
    a->l1 ^= d1;
    b->l1 ^= d1;
    a->l2 ^= d2;
    b->l2 ^= d2;
    a->l3 ^= d3;
    b->l3 ^= d3;
    a->l4 ^= d4;
    b->l4 ^= d4;
}

static inline Fe fe_carry5(int64_t r0, int64_t r1, int64_t r2, int64_t r3, int64_t r4) {
    int64_t t1 = r1 + (r0 >> 51);
    int64_t t2 = r2 + (t1 >> 51);
    int64_t t3 = r3 + (t2 >> 51);
    int64_t t4 = r4 + (t3 >> 51);
    int64_t u0 = m51(r0) + (t4 >> 51) * 19;
    int64_t u1 = m51(t1) + (u0 >> 51);
    int64_t u2 = m51(t2) + (u1 >> 51);
    int64_t u3 = m51(t3) + (u2 >> 51);
    int64_t u4 = m51(t4) + (u3 >> 51);
    int64_t v0 = m51(u0) + (u4 >> 51) * 19;
    int64_t v1 = m51(u1) + (v0 >> 51);
    return fe_make(m51(v0), m51(v1), m51(u2) + (v1 >> 51), m51(u3), m51(u4));
}

static Fe fe_canon(Fe a) {
    Fe c = fe_carry5(a.l0, a.l1, a.l2, a.l3, a.l4);
    int64_t g0 = c.l0 + 19;
    int64_t g1 = c.l1 + (g0 >> 51);
    int64_t g2 = c.l2 + (g1 >> 51);
    int64_t g3 = c.l3 + (g2 >> 51);
    int64_t g4 = c.l4 + (g3 >> 51);
    Fe g = fe_make(m51(g0), m51(g1), m51(g2), m51(g3), m51(g4));
    return fe_select(c, g, g4 >> 51);
}

static inline Fe fe_add(Fe a, Fe b) {
    return fe_carry5(a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3, a.l4 + b.l4);
}

static inline Fe fe_sub(Fe a, Fe b) {
    int64_t p2 = (int64_t)4503599627370494LL;
    return fe_carry5(
        a.l0 + p2 - 36 - b.l0,
        a.l1 + p2 - b.l1,
        a.l2 + p2 - b.l2,
        a.l3 + p2 - b.l3,
        a.l4 + p2 - b.l4
    );
}

static inline void a24_step(int64_t x, int64_t cin, int64_t *out_r, int64_t *out_c) {
    int64_t q = m26(x) * 121665;
    int64_t h = (x >> 26) * 121665;
    int64_t r = q + (m25(h) << 26) + cin;
    *out_r = m51(r);
    *out_c = (h >> 25) + (r >> 51);
}

static Fe fe_mul_a24(Fe a) {
    int64_t r0, c0, r1, c1, r2, c2, r3, c3, r4, c4;
    a24_step(a.l0, 0, &r0, &c0);
    a24_step(a.l1, c0, &r1, &c1);
    a24_step(a.l2, c1, &r2, &c2);
    a24_step(a.l3, c2, &r3, &c3);
    a24_step(a.l4, c3, &r4, &c4);
    return fe_carry5(r0 + c4 * 19, r1, r2, r3, r4);
}

static inline Fe fe_reduce10(
    int64_t c0,
    int64_t c1,
    int64_t c2,
    int64_t c3,
    int64_t c4,
    int64_t c5,
    int64_t c6,
    int64_t c7,
    int64_t c8,
    int64_t c9
) {
    int64_t k1 = c1 + (c0 >> 26);
    int64_t k2 = c2 + (k1 >> 25);
    int64_t k3 = c3 + (k2 >> 26);
    int64_t k4 = c4 + (k3 >> 25);
    int64_t k5 = c5 + (k4 >> 26);
    int64_t k6 = c6 + (k5 >> 25);
    int64_t k7 = c7 + (k6 >> 26);
    int64_t k8 = c8 + (k7 >> 25);
    int64_t k9 = c9 + (k8 >> 26);
    int64_t l0 = m26(c0) + (m25(k1) << 26) + (k9 >> 25) * 19;
    int64_t l1 = m26(k2) + (m25(k3) << 26);
    int64_t l2 = m26(k4) + (m25(k5) << 26);
    int64_t l3 = m26(k6) + (m25(k7) << 26);
    int64_t l4 = m26(k8) + (m25(k9) << 26);
    return fe_carry5(l0, l1, l2, l3, l4);
}

static Fe fe_mul(Fe a, Fe b) {
    int64_t a0 = m26(a.l0), a1 = a.l0 >> 26;
    int64_t a2 = m26(a.l1), a3 = a.l1 >> 26;
    int64_t a4 = m26(a.l2), a5 = a.l2 >> 26;
    int64_t a6 = m26(a.l3), a7 = a.l3 >> 26;
    int64_t a8 = m26(a.l4), a9 = a.l4 >> 26;

    int64_t b0 = m26(b.l0), b1 = b.l0 >> 26;
    int64_t b2 = m26(b.l1), b3 = b.l1 >> 26;
    int64_t b4 = m26(b.l2), b5 = b.l2 >> 26;
    int64_t b6 = m26(b.l3), b7 = b.l3 >> 26;
    int64_t b8 = m26(b.l4), b9 = b.l4 >> 26;

    int64_t a1_2 = a1 * 2, a3_2 = a3 * 2, a5_2 = a5 * 2, a7_2 = a7 * 2, a9_2 = a9 * 2;
    int64_t b1_19 = b1 * 19, b2_19 = b2 * 19, b3_19 = b3 * 19;
    int64_t b4_19 = b4 * 19, b5_19 = b5 * 19, b6_19 = b6 * 19;
    int64_t b7_19 = b7 * 19, b8_19 = b8 * 19, b9_19 = b9 * 19;

    int64_t c0 = a0 * b0 + a1_2 * b9_19 + a2 * b8_19 + a3_2 * b7_19 + a4 * b6_19 + a5_2 * b5_19
        + a6 * b4_19 + a7_2 * b3_19 + a8 * b2_19 + a9_2 * b1_19;
    int64_t c1 = a0 * b1 + a1 * b0 + a2 * b9_19 + a3 * b8_19 + a4 * b7_19 + a5 * b6_19
        + a6 * b5_19 + a7 * b4_19 + a8 * b3_19 + a9 * b2_19;
    int64_t c2 = a0 * b2 + a1_2 * b1 + a2 * b0 + a3_2 * b9_19 + a4 * b8_19 + a5_2 * b7_19
        + a6 * b6_19 + a7_2 * b5_19 + a8 * b4_19 + a9_2 * b3_19;
    int64_t c3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b9_19 + a5 * b8_19
        + a6 * b7_19 + a7 * b6_19 + a8 * b5_19 + a9 * b4_19;
    int64_t c4 = a0 * b4 + a1_2 * b3 + a2 * b2 + a3_2 * b1 + a4 * b0 + a5_2 * b9_19
        + a6 * b8_19 + a7_2 * b7_19 + a8 * b6_19 + a9_2 * b5_19;
    int64_t c5 = a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0
        + a6 * b9_19 + a7 * b8_19 + a8 * b7_19 + a9 * b6_19;
    int64_t c6 = a0 * b6 + a1_2 * b5 + a2 * b4 + a3_2 * b3 + a4 * b2 + a5_2 * b1
        + a6 * b0 + a7_2 * b9_19 + a8 * b8_19 + a9_2 * b7_19;
    int64_t c7 = a0 * b7 + a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2
        + a6 * b1 + a7 * b0 + a8 * b9_19 + a9 * b8_19;
    int64_t c8 = a0 * b8 + a1_2 * b7 + a2 * b6 + a3_2 * b5 + a4 * b4 + a5_2 * b3
        + a6 * b2 + a7_2 * b1 + a8 * b0 + a9_2 * b9_19;
    int64_t c9 = a0 * b9 + a1 * b8 + a2 * b7 + a3 * b6 + a4 * b5 + a5 * b4
        + a6 * b3 + a7 * b2 + a8 * b1 + a9 * b0;

    return fe_reduce10(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9);
}

static Fe fe_sq(Fe a) {
    int64_t a0 = m26(a.l0), a1 = a.l0 >> 26;
    int64_t a2 = m26(a.l1), a3 = a.l1 >> 26;
    int64_t a4 = m26(a.l2), a5 = a.l2 >> 26;
    int64_t a6 = m26(a.l3), a7 = a.l3 >> 26;
    int64_t a8 = m26(a.l4), a9 = a.l4 >> 26;

    int64_t a0_2 = a0 * 2, a1_2 = a1 * 2, a2_2 = a2 * 2, a3_2 = a3 * 2;
    int64_t a4_2 = a4 * 2, a5_2 = a5 * 2, a7_2 = a7 * 2;

    int64_t c0 = a0 * a0
        + 38 * (a1_2 * a9 + a2 * a8 + a3_2 * a7 + a4 * a6 + a5 * a5);
    int64_t c1 = a0_2 * a1 + 38 * (a2 * a9 + a3 * a8 + a4 * a7 + a5 * a6);
    int64_t c2 = a0_2 * a2 + a1_2 * a1 + 19 * a6 * a6
        + 38 * (a3_2 * a9 + a4 * a8 + a5_2 * a7);
    int64_t c3 = a0_2 * a3 + a1_2 * a2 + 38 * (a4 * a9 + a5 * a8 + a6 * a7);
    int64_t c4 = a0_2 * a4 + a1_2 * a3_2 + a2 * a2
        + 38 * (a5_2 * a9 + a6 * a8 + a7 * a7);
    int64_t c5 = a0_2 * a5 + a1_2 * a4 + a2_2 * a3 + 38 * (a6 * a9 + a7 * a8);
    int64_t c6 = a0_2 * a6 + a1_2 * a5_2 + a2_2 * a4 + a3_2 * a3
        + 38 * (a7_2 * a9) + 19 * a8 * a8;
    int64_t c7 = a0_2 * a7 + a1_2 * a6 + a2_2 * a5 + a3_2 * a4 + 38 * (a8 * a9);
    int64_t c8 = a0_2 * a8 + a1_2 * a7_2 + a2_2 * a6 + a3_2 * a5_2
        + a4 * a4 + 38 * a9 * a9;
    int64_t c9 = a0_2 * a9 + a1_2 * a8 + a2_2 * a7 + a3_2 * a6 + a4_2 * a5;

    return fe_reduce10(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9);
}

static Fe fe_sqn(Fe a, int n) {
    Fe x = a;
    for (int i = 0; i < n; ++i) {
        x = fe_sq(x);
    }
    return x;
}

static Fe fe_inv(Fe z) {
    Fe z2 = fe_sq(z);
    Fe z9 = fe_mul(fe_sqn(z2, 2), z);
    Fe z11 = fe_mul(z9, z2);
    Fe t0 = fe_mul(fe_sq(z11), z9);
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

static Fe fe_from_le(const uint8_t b[32]) {
    int64_t l0 = m51(load56(b, 0, 0));
    int64_t l1 = m51(load56(b, 6, 0) >> 3);
    int64_t l2 = m51((load56(b, 12, 0) >> 6) + (((int64_t)(b[19] & 1)) << 50));
    int64_t l3 = m51(load56(b, 19, 0) >> 1);
    int64_t l4 = m51(load56(b, 25, 1) >> 4);
    return fe_make(l0, l1, l2, l3, l4);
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
    for (int i = 0; i < 32; ++i) {
        int li = (i * 8) / 51;
        int sh = (i * 8) % 51;
        int64_t lo = fe_limb(c, li) >> sh;
        int64_t v = (sh > 43 && li < 4) ? (lo | (fe_limb(c, li + 1) << (51 - sh))) : lo;
        out[i] = (uint8_t)(v & 255);
    }
}

static void x25519(const uint8_t k_in[32], const uint8_t u_in[32], uint8_t out[32]) {
    uint8_t k[32];
    for (int i = 0; i < 32; ++i) {
        k[i] = k_in[i];
    }
    k[0] &= 248;
    k[31] = (uint8_t)((k[31] & 127) | 64);

    Fe x1 = fe_from_le(u_in);
    Fe x2 = fe_make(1, 0, 0, 0, 0);
    Fe z2 = fe_make(0, 0, 0, 0, 0);
    Fe x3 = x1;
    Fe z3 = fe_make(1, 0, 0, 0, 0);
    int64_t swap = 0;

    for (int i = 0; i < 255; ++i) {
        int t = 254 - i;
        int64_t kt = (int64_t)((k[t >> 3] >> (t & 7)) & 1);
        int64_t sw = swap ^ kt;
        fe_cswap(&x2, &x3, sw);
        fe_cswap(&z2, &z3, sw);
        swap = kt;

        Fe a = fe_add(x2, z2);
        Fe aa = fe_sq(a);
        Fe b = fe_sub(x2, z2);
        Fe bb = fe_sq(b);
        Fe e = fe_sub(aa, bb);
        Fe c = fe_add(x3, z3);
        Fe d = fe_sub(x3, z3);
        Fe da = fe_mul(d, a);
        Fe cb = fe_mul(c, b);
        Fe ap = fe_add(da, cb);
        Fe am = fe_sub(da, cb);
        x3 = fe_sq(ap);
        z3 = fe_mul(x1, fe_sq(am));
        x2 = fe_mul(aa, bb);
        z2 = fe_mul(e, fe_add(aa, fe_mul_a24(e)));
    }

    fe_cswap(&x2, &x3, swap);
    fe_cswap(&z2, &z3, swap);
    fe_to_le(fe_mul(x2, fe_inv(z2)), out);
}

static Fnv64 fnv64_init(void) {
    Fnv64 h;
    h.hi = (int64_t)3421674724LL;
    h.lo = (int64_t)2216829733LL;
    return h;
}

static Fnv64 fnv64_byte(Fnv64 h, uint8_t b) {
    int64_t xlo = m32(h.lo) ^ (int64_t)b;
    int64_t p = xlo * 435;
    Fnv64 r;
    r.hi = m32(m32(h.hi) * 435 + (p >> 32) + (xlo & 16777215) * 256);
    r.lo = m32(p);
    return r;
}

static Fnv64 fnv64_bytes(Fnv64 h, const uint8_t *bs, int n) {
    for (int i = 0; i < n; ++i) {
        h = fnv64_byte(h, bs[i]);
    }
    return h;
}

static int ct_bytes_eq(const uint8_t *a, const uint8_t *b, int n) {
    int diff = 0;
    for (int i = 0; i < n; ++i) {
        diff |= (int)(a[i] ^ b[i]);
    }
    return diff == 0;
}

static void from_hex(const char *s, uint8_t *out, int n) {
    for (int i = 0; i < n; ++i) {
        uint8_t b0 = (uint8_t)s[i * 2];
        uint8_t b1 = (uint8_t)s[i * 2 + 1];
        uint8_t h0 = (b0 >= 'a') ? (uint8_t)(b0 - 'a' + 10) : (uint8_t)(b0 - '0');
        uint8_t h1 = (b1 >= 'a') ? (uint8_t)(b1 - 'a' + 10) : (uint8_t)(b1 - '0');
        out[i] = (uint8_t)((h0 << 4) | h1);
    }
}

static int64_t xorshift32_next(int64_t s) {
    int64_t x = m32(s);
    x = m32(x ^ m32(x << 13));
    x = m32(x ^ (x >> 17));
    x = m32(x ^ m32(x << 5));
    return x;
}

static int64_t gen_key32(int64_t rng, uint8_t out[32]) {
    for (int i = 0; i < 8; ++i) {
        rng = xorshift32_next(rng);
        out[i * 4] = (uint8_t)(rng & 255);
        out[i * 4 + 1] = (uint8_t)((rng >> 8) & 255);
        out[i * 4 + 2] = (uint8_t)((rng >> 16) & 255);
        out[i * 4 + 3] = (uint8_t)((rng >> 24) & 255);
    }
    return rng;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(c - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t scale = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            scale = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (scale < 1) {
        scale = 1;
    }
    if (scale > 8) {
        scale = 8;
    }
    return scale;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t chain_iters = BASE_CHAIN_ITERS * scale;
    int64_t dh_sessions = BASE_DH_SESSIONS * scale;

    uint8_t base9[32];
    memset(base9, 0, sizeof(base9));
    base9[0] = 9;

    int kat_ok = 0;
    uint8_t k1[32], u1[32], e1[32], o1[32];
    from_hex("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4", k1, 32);
    from_hex("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c", u1, 32);
    from_hex("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552", e1, 32);
    x25519(k1, u1, o1);
    if (ct_bytes_eq(o1, e1, 32)) kat_ok++;

    uint8_t k2[32], u2[32], e2[32], o2[32];
    from_hex("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d", k2, 32);
    from_hex("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493", u2, 32);
    from_hex("95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957", e2, 32);
    x25519(k2, u2, o2);
    if (ct_bytes_eq(o2, e2, 32)) kat_ok++;

    uint8_t ska[32], skb[32], puba[32], pubb[32], sha[32], shb[32], esh[32];
    from_hex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a", ska, 32);
    from_hex("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb", skb, 32);
    from_hex("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742", esh, 32);
    x25519(ska, base9, puba);
    x25519(skb, base9, pubb);
    x25519(ska, pubb, sha);
    x25519(skb, puba, shb);
    if (ct_bytes_eq(sha, esh, 32) && ct_bytes_eq(shb, esh, 32)) kat_ok++;

    Fe f_test = fe_from_le(u1);
    uint8_t sq_b[32], mul_b[32];
    fe_to_le(fe_sq(f_test), sq_b);
    fe_to_le(fe_mul(f_test, f_test), mul_b);
    if (ct_bytes_eq(sq_b, mul_b, 32)) kat_ok++;

    Fnv64 h = fnv64_init();
    h = fnv64_bytes(h, o1, 32);
    h = fnv64_bytes(h, o2, 32);
    h = fnv64_bytes(h, sha, 32);

    uint8_t ck[32], cu[32], co[32];
    memcpy(ck, base9, 32);
    memcpy(cu, base9, 32);
    for (int64_t i = 0; i < chain_iters; ++i) {
        x25519(ck, cu, co);
        h = fnv64_bytes(h, co, 32);
        memcpy(cu, ck, 32);
        memcpy(ck, co, 32);
    }

    int64_t rng = (int64_t)0x25519A5BLL;
    int64_t dh_ok = 0;
    uint8_t acc_xor[32];
    memset(acc_xor, 0, sizeof(acc_xor));
    for (int64_t s = 0; s < dh_sessions; ++s) {
        uint8_t sa[32], sb[32], pa[32], pb[32], ka[32], kb[32];
        rng = gen_key32(rng, sa);
        rng = gen_key32(rng, sb);
        x25519(sa, base9, pa);
        x25519(sb, base9, pb);
        x25519(sa, pb, ka);
        x25519(sb, pa, kb);
        if (ct_bytes_eq(ka, kb, 32)) {
            dh_ok++;
        }
        h = fnv64_bytes(h, ka, 32);
        for (int j = 0; j < 32; ++j) {
            acc_xor[j] ^= ka[j];
        }
    }

    h = fnv64_bytes(h, acc_xor, 32);
    int64_t total_muls = 6 + chain_iters + dh_sessions * 4;

    printf(
        "crypto_ed25519_field_ladder scale=%" PRId64 " chain=%" PRId64 " dh=%" PRId64
        " muls=%" PRId64 " kat=%d/4 dh_ok=%" PRId64 "/%" PRId64
        " head=%02x%02x%02x%02x%02x%02x%02x%02x"
        " xor8=%02x%02x%02x%02x%02x%02x%02x%02x"
        " fnv64=%08x%08x\n",
        scale,
        chain_iters,
        dh_sessions,
        total_muls,
        kat_ok,
        dh_ok,
        dh_sessions,
        ck[0], ck[1], ck[2], ck[3], ck[4], ck[5], ck[6], ck[7],
        acc_xor[0], acc_xor[1], acc_xor[2], acc_xor[3],
        acc_xor[4], acc_xor[5], acc_xor[6], acc_xor[7],
        (uint32_t)h.hi,
        (uint32_t)h.lo
    );
    return 0;
}
