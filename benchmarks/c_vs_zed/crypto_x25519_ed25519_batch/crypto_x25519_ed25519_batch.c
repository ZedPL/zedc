/*
 * Curve25519 Montgomery Ladder Scalar Multiplication (5-limb radix-2^51 GF(2^255-19))
 * + Montgomery Batch Inversion & X25519 Batch Key-Exchange Verification (C99).
 *
 * Bit-exact C99 counterpart to `crypto_x25519_ed25519_batch.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_SESSIONS = 32,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 196613
};

static const int64_t M51 = 2251799813685247LL;
static const int64_t M26 = 67108863LL;
static const int64_t M25 = 33554431LL;
static const int64_t P2_LIMB = 4503599627370494LL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t l0;
    int64_t l1;
    int64_t l2;
    int64_t l3;
    int64_t l4;
} Fe;

typedef struct {
    Fe x;
    Fe z;
} ProjPoint;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static Fe fe_make(int64_t l0, int64_t l1, int64_t l2, int64_t l3, int64_t l4) {
    Fe r;
    r.l0 = l0;
    r.l1 = l1;
    r.l2 = l2;
    r.l3 = l3;
    r.l4 = l4;
    return r;
}

static int64_t ct_sel(int64_t a, int64_t b, int64_t mask) {
    return a ^ ((a ^ b) & mask);
}

static Fe fe_select(Fe a, Fe b, int64_t sel) {
    int64_t mk = 0 - sel;
    return fe_make(
        ct_sel(a.l0, b.l0, mk),
        ct_sel(a.l1, b.l1, mk),
        ct_sel(a.l2, b.l2, mk),
        ct_sel(a.l3, b.l3, mk),
        ct_sel(a.l4, b.l4, mk)
    );
}

static void fe_cswap(Fe *a, Fe *b, int64_t swap) {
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

static Fe fe_carry5(int64_t r0, int64_t r1, int64_t r2, int64_t r3, int64_t r4) {
    int64_t t1 = r1 + (r0 >> 51);
    int64_t t2 = r2 + (t1 >> 51);
    int64_t t3 = r3 + (t2 >> 51);
    int64_t t4 = r4 + (t3 >> 51);
    int64_t u0 = (r0 & M51) + (t4 >> 51) * 19;
    int64_t u1 = (t1 & M51) + (u0 >> 51);
    int64_t u2 = (t2 & M51) + (u1 >> 51);
    int64_t u3 = (t3 & M51) + (u2 >> 51);
    int64_t u4 = (t4 & M51) + (u3 >> 51);
    int64_t v0 = (u0 & M51) + (u4 >> 51) * 19;
    int64_t v1 = (u1 & M51) + (v0 >> 51);
    return fe_make(v0 & M51, v1 & M51, (u2 & M51) + (v1 >> 51), u3 & M51, u4 & M51);
}

static Fe fe_canon(Fe a) {
    Fe c = fe_carry5(a.l0, a.l1, a.l2, a.l3, a.l4);
    int64_t g0 = c.l0 + 19;
    int64_t g1 = c.l1 + (g0 >> 51);
    int64_t g2 = c.l2 + (g1 >> 51);
    int64_t g3 = c.l3 + (g2 >> 51);
    int64_t g4 = c.l4 + (g3 >> 51);
    return fe_select(c, fe_make(g0 & M51, g1 & M51, g2 & M51, g3 & M51, g4 & M51), g4 >> 51);
}

static int64_t fe_is_zero(Fe a) {
    Fe c = fe_canon(a);
    return (c.l0 == 0 && c.l1 == 0 && c.l2 == 0 && c.l3 == 0 && c.l4 == 0) ? 1 : 0;
}

static Fe fe_add(Fe a, Fe b) {
    return fe_carry5(a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3, a.l4 + b.l4);
}

static Fe fe_sub(Fe a, Fe b) {
    return fe_carry5(
        a.l0 + P2_LIMB - 36 - b.l0,
        a.l1 + P2_LIMB - b.l1,
        a.l2 + P2_LIMB - b.l2,
        a.l3 + P2_LIMB - b.l3,
        a.l4 + P2_LIMB - b.l4
    );
}

static Fe fe_mul_a24(Fe a) {
    int64_t x0 = a.l0, x1 = a.l1, x2 = a.l2, x3 = a.l3, x4 = a.l4;
    int64_t q0 = (x0 & M26) * 121665, h0 = (x0 >> 26) * 121665;
    int64_t r0 = q0 + ((h0 & M25) << 26);
    int64_t c0 = (h0 >> 25) + (r0 >> 51);

    int64_t q1 = (x1 & M26) * 121665, h1 = (x1 >> 26) * 121665;
    int64_t r1 = q1 + ((h1 & M25) << 26) + c0;
    int64_t c1 = (h1 >> 25) + (r1 >> 51);

    int64_t q2 = (x2 & M26) * 121665, h2 = (x2 >> 26) * 121665;
    int64_t r2 = q2 + ((h2 & M25) << 26) + c1;
    int64_t c2 = (h2 >> 25) + (r2 >> 51);

    int64_t q3 = (x3 & M26) * 121665, h3 = (x3 >> 26) * 121665;
    int64_t r3 = q3 + ((h3 & M25) << 26) + c2;
    int64_t c3 = (h3 >> 25) + (r3 >> 51);

    int64_t q4 = (x4 & M26) * 121665, h4 = (x4 >> 26) * 121665;
    int64_t r4 = q4 + ((h4 & M25) << 26) + c3;
    int64_t c4 = (h4 >> 25) + (r4 >> 51);

    return fe_carry5((r0 & M51) + c4 * 19, r1 & M51, r2 & M51, r3 & M51, r4 & M51);
}

static Fe fe_reduce10(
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
    int64_t w0 = (c0 & M26) + (k9 >> 25) * 19;
    int64_t w1 = (k1 & M25) + (w0 >> 26);
    return fe_carry5(
        (w0 & M26) + ((w1 & M25) << 26),
        (k2 & M26) + (w1 >> 25) + ((k3 & M25) << 26),
        (k4 & M26) + ((k5 & M25) << 26),
        (k6 & M26) + ((k7 & M25) << 26),
        (k8 & M26) + ((k9 & M25) << 26)
    );
}

static Fe fe_mul(Fe a, Fe b) {
    int64_t a0 = a.l0 & M26, a1 = a.l0 >> 26;
    int64_t a2 = a.l1 & M26, a3 = a.l1 >> 26;
    int64_t a4 = a.l2 & M26, a5 = a.l2 >> 26;
    int64_t a6 = a.l3 & M26, a7 = a.l3 >> 26;
    int64_t a8 = a.l4 & M26, a9 = a.l4 >> 26;

    int64_t b0 = b.l0 & M26, b1 = b.l0 >> 26;
    int64_t b2 = b.l1 & M26, b3 = b.l1 >> 26;
    int64_t b4 = b.l2 & M26, b5 = b.l2 >> 26;
    int64_t b6 = b.l3 & M26, b7 = b.l3 >> 26;
    int64_t b8 = b.l4 & M26, b9 = b.l4 >> 26;

    int64_t b1_19 = b1 * 19, b2_19 = b2 * 19, b3_19 = b3 * 19;
    int64_t b4_19 = b4 * 19, b5_19 = b5 * 19, b6_19 = b6 * 19;
    int64_t b7_19 = b7 * 19, b8_19 = b8 * 19, b9_19 = b9 * 19;

    int64_t c0 = a0 * b0 + 2 * (a1 * b9_19 + a3 * b7_19 + a5 * b5_19 + a7 * b3_19 + a9 * b1_19) +
                 a2 * b8_19 + a4 * b6_19 + a6 * b4_19 + a8 * b2_19;
    int64_t c1 = a0 * b1 + a1 * b0 + a2 * b9_19 + a3 * b8_19 + a4 * b7_19 + a5 * b6_19 +
                 a6 * b5_19 + a7 * b4_19 + a8 * b3_19 + a9 * b2_19;
    int64_t c2 = a0 * b2 + 2 * a1 * b1 + a2 * b0 +
                 2 * (a3 * b9_19 + a5 * b7_19 + a7 * b5_19 + a9 * b3_19) +
                 a4 * b8_19 + a6 * b6_19 + a8 * b4_19;
    int64_t c3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b9_19 + a5 * b8_19 +
                 a6 * b7_19 + a7 * b6_19 + a8 * b5_19 + a9 * b4_19;
    int64_t c4 = a0 * b4 + 2 * (a1 * b3 + a3 * b1) + a2 * b2 + a4 * b0 +
                 2 * (a5 * b9_19 + a7 * b7_19 + a9 * b5_19) + a6 * b8_19 + a8 * b6_19;
    int64_t c5 = a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0 +
                 a6 * b9_19 + a7 * b8_19 + a8 * b7_19 + a9 * b6_19;
    int64_t c6 = a0 * b6 + 2 * (a1 * b5 + a3 * b3 + a5 * b1) + a2 * b4 + a4 * b2 + a6 * b0 +
                 2 * (a7 * b9_19 + a9 * b7_19) + a8 * b8_19;
    int64_t c7 = a0 * b7 + a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2 +
                 a6 * b1 + a7 * b0 + a8 * b9_19 + a9 * b8_19;
    int64_t c8 = a0 * b8 + 2 * (a1 * b7 + a3 * b5 + a5 * b3 + a7 * b1) + a2 * b6 + a4 * b4 +
                 a6 * b2 + a8 * b0 + 2 * a9 * b9_19;
    int64_t c9 = a0 * b9 + a1 * b8 + a2 * b7 + a3 * b6 + a4 * b5 + a5 * b4 +
                 a6 * b3 + a7 * b2 + a8 * b1 + a9 * b0;

    return fe_reduce10(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9);
}

static Fe fe_sq(Fe a) {
    int64_t a0 = a.l0 & M26, a1 = a.l0 >> 26;
    int64_t a2 = a.l1 & M26, a3 = a.l1 >> 26;
    int64_t a4 = a.l2 & M26, a5 = a.l2 >> 26;
    int64_t a6 = a.l3 & M26, a7 = a.l3 >> 26;
    int64_t a8 = a.l4 & M26, a9 = a.l4 >> 26;

    int64_t c0 = a0 * a0 + 38 * (2 * a1 * a9 + 2 * a3 * a7 + a5 * a5) +
                 19 * (2 * a2 * a8 + 2 * a4 * a6);
    int64_t c1 = 2 * a0 * a1 + 38 * (a2 * a9 + a3 * a8 + a4 * a7 + a5 * a6);
    int64_t c2 = 2 * a0 * a2 + 2 * a1 * a1 + 38 * (2 * a3 * a9 + 2 * a5 * a7) +
                 19 * (2 * a4 * a8 + a6 * a6);
    int64_t c3 = 2 * (a0 * a3 + a1 * a2) + 38 * (a4 * a9 + a5 * a8 + a6 * a7);
    int64_t c4 = 2 * a0 * a4 + 4 * a1 * a3 + a2 * a2 + 38 * (2 * a5 * a9 + a7 * a7) +
                 38 * a6 * a8;
    int64_t c5 = 2 * (a0 * a5 + a1 * a4 + a2 * a3) + 38 * (a6 * a9 + a7 * a8);
    int64_t c6 = 2 * (a0 * a6 + a2 * a4) + 4 * a1 * a5 + 2 * a3 * a3 +
                 76 * a7 * a9 + 19 * a8 * a8;
    int64_t c7 = 2 * (a0 * a7 + a1 * a6 + a2 * a5 + a3 * a4) + 38 * a8 * a9;
    int64_t c8 = 2 * (a0 * a8 + a2 * a6) + 4 * (a1 * a7 + a3 * a5) + a4 * a4 + 38 * a9 * a9;
    int64_t c9 = 2 * (a0 * a9 + a1 * a8 + a2 * a7 + a3 * a6 + a4 * a5);

    return fe_reduce10(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9);
}

static Fe fe_sq_n(Fe a, int n) {
    Fe r = a;
    for (int i = 0; i < n; ++i) {
        r = fe_sq(r);
    }
    return r;
}

static Fe fe_inv(Fe z) {
    Fe t0 = fe_sq(z);
    Fe t1 = fe_sq(fe_sq(t0));
    t1 = fe_mul(z, t1);
    t0 = fe_mul(t0, t1);
    Fe t2 = fe_sq(t0);
    t1 = fe_mul(t1, t2);
    t2 = fe_sq_n(t1, 5);
    t1 = fe_mul(t2, t1);
    t2 = fe_sq_n(t1, 10);
    t2 = fe_mul(t2, t1);
    Fe t3 = fe_sq_n(t2, 20);
    t2 = fe_mul(t3, t2);
    t2 = fe_sq_n(t2, 10);
    t1 = fe_mul(t2, t1);
    t2 = fe_sq_n(t1, 50);
    t2 = fe_mul(t2, t1);
    t3 = fe_sq_n(t2, 100);
    t2 = fe_mul(t3, t2);
    t2 = fe_sq_n(t2, 50);
    t1 = fe_mul(t2, t1);
    t1 = fe_sq_n(t1, 5);
    return fe_mul(t1, t0);
}

static Fe fe_from_bytes(const int64_t *b) {
    int64_t l0 = b[0] | (b[1] << 8) | (b[2] << 16) | (b[3] << 24) | (b[4] << 32) |
                 (b[5] << 40) | ((b[6] & 7) << 48);
    int64_t l1 = (b[6] >> 3) | (b[7] << 5) | (b[8] << 13) | (b[9] << 21) | (b[10] << 29) |
                 (b[11] << 37) | ((b[12] & 63) << 45);
    int64_t l2 = (b[12] >> 6) | (b[13] << 2) | (b[14] << 10) | (b[15] << 18) | (b[16] << 26) |
                 (b[17] << 34) | (b[18] << 42) | ((b[19] & 1) << 50);
    int64_t l3 = (b[19] >> 1) | (b[20] << 7) | (b[21] << 15) | (b[22] << 23) | (b[23] << 31) |
                 (b[24] << 39) | ((b[25] & 15) << 47);
    int64_t l4 = (b[25] >> 4) | (b[26] << 4) | (b[27] << 12) | (b[28] << 20) | (b[29] << 28) |
                 (b[30] << 36) | ((b[31] & 127) << 44);
    return fe_make(l0, l1, l2, l3, l4);
}

static void fe_to_bytes(Fe a, int64_t *out) {
    Fe c = fe_canon(a);
    out[0] = c.l0 & 255;
    out[1] = (c.l0 >> 8) & 255;
    out[2] = (c.l0 >> 16) & 255;
    out[3] = (c.l0 >> 24) & 255;
    out[4] = (c.l0 >> 32) & 255;
    out[5] = (c.l0 >> 40) & 255;
    out[6] = ((c.l0 >> 48) | ((c.l1 & 31) << 3)) & 255;
    out[7] = (c.l1 >> 5) & 255;
    out[8] = (c.l1 >> 13) & 255;
    out[9] = (c.l1 >> 21) & 255;
    out[10] = (c.l1 >> 29) & 255;
    out[11] = (c.l1 >> 37) & 255;
    out[12] = ((c.l1 >> 45) | ((c.l2 & 3) << 6)) & 255;
    out[13] = (c.l2 >> 2) & 255;
    out[14] = (c.l2 >> 10) & 255;
    out[15] = (c.l2 >> 18) & 255;
    out[16] = (c.l2 >> 26) & 255;
    out[17] = (c.l2 >> 34) & 255;
    out[18] = (c.l2 >> 42) & 255;
    out[19] = ((c.l2 >> 50) | ((c.l3 & 127) << 1)) & 255;
    out[20] = (c.l3 >> 7) & 255;
    out[21] = (c.l3 >> 15) & 255;
    out[22] = (c.l3 >> 23) & 255;
    out[23] = (c.l3 >> 31) & 255;
    out[24] = (c.l3 >> 39) & 255;
    out[25] = ((c.l3 >> 47) | ((c.l4 & 15) << 4)) & 255;
    out[26] = (c.l4 >> 4) & 255;
    out[27] = (c.l4 >> 12) & 255;
    out[28] = (c.l4 >> 20) & 255;
    out[29] = (c.l4 >> 28) & 255;
    out[30] = (c.l4 >> 36) & 255;
    out[31] = (c.l4 >> 44) & 127;
}

static ProjPoint x25519_ladder_proj(const int64_t *scalar_in, Fe u) {
    int64_t k[32];
    for (int i = 0; i < 32; ++i) {
        k[i] = scalar_in[i] & 255;
    }
    k[0] &= 248;
    k[31] = (k[31] & 127) | 64;

    Fe x1 = u;
    Fe x2 = fe_make(1, 0, 0, 0, 0);
    Fe z2 = fe_make(0, 0, 0, 0, 0);
    Fe x3 = u;
    Fe z3 = fe_make(1, 0, 0, 0, 0);
    int64_t swap = 0;

    for (int t = 254; t >= 0; --t) {
        int64_t kt = (k[t >> 3] >> (t & 7)) & 1;
        swap ^= kt;
        fe_cswap(&x2, &x3, swap);
        fe_cswap(&z2, &z3, swap);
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
        x3 = fe_sq(fe_add(da, cb));
        z3 = fe_mul(x1, fe_sq(fe_sub(da, cb)));
        x2 = fe_mul(aa, bb);
        z2 = fe_mul(e, fe_add(aa, fe_mul_a24(e)));
    }
    fe_cswap(&x2, &x3, swap);
    fe_cswap(&z2, &z3, swap);

    ProjPoint p;
    p.x = x2;
    p.z = z2;
    return p;
}

static void x25519_scalar_mul(const int64_t *scalar, const int64_t *u_bytes, int64_t *out) {
    ProjPoint p = x25519_ladder_proj(scalar, fe_from_bytes(u_bytes));
    fe_to_bytes(fe_mul(p.x, fe_inv(p.z)), out);
}

static void batch_normalize(const Fe *xs, const Fe *zs, int64_t n, Fe *out_u) {
    Fe *pref = (Fe *)malloc((size_t)n * sizeof(Fe));
    int64_t *is_z = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    Fe one = fe_make(1, 0, 0, 0, 0);
    Fe zero = fe_make(0, 0, 0, 0, 0);

    Fe acc = one;
    for (int64_t i = 0; i < n; ++i) {
        int64_t z0 = fe_is_zero(zs[i]);
        is_z[i] = z0;
        Fe eff = z0 ? one : zs[i];
        acc = fe_mul(acc, eff);
        pref[i] = acc;
    }

    Fe inv_acc = fe_inv(acc);
    for (int64_t i = n - 1; i >= 0; --i) {
        Fe prev = (i > 0) ? pref[i - 1] : one;
        Fe zi = fe_mul(inv_acc, prev);
        Fe eff = is_z[i] ? one : zs[i];
        inv_acc = fe_mul(inv_acc, eff);
        out_u[i] = is_z[i] ? zero : fe_mul(xs[i], zi);
    }

    free(pref);
    free(is_z);
}

static int64_t bytes32_eq(const int64_t *a, const int64_t *b) {
    int64_t diff = 0;
    for (int i = 0; i < 32; ++i) {
        diff |= (a[i] ^ b[i]);
    }
    return diff == 0 ? 1 : 0;
}

static U64 fnv_bytes32(U64 h, const int64_t *b) {
    for (int i = 0; i < 32; ++i) {
        h = fnv_i64(h, b[i] & 255);
    }
    return h;
}

static int64_t hex_nibble(int64_t ch) {
    if (ch >= '0' && ch <= '9') {
        return ch - '0';
    }
    if (ch >= 'a' && ch <= 'f') {
        return ch - 'a' + 10;
    }
    return 0;
}

static void hex_to_bytes32(const char *s, int64_t *out) {
    for (int i = 0; i < 32; ++i) {
        int64_t hi = hex_nibble((int64_t)(unsigned char)s[i * 2]);
        int64_t lo = hex_nibble((int64_t)(unsigned char)s[i * 2 + 1]);
        out[i] = (hi << 4) | lo;
    }
}

static int64_t run_rfc7748_kats(U64 *h_out) {
    int64_t k1[32], u1[32], exp1[32], k2[32], u2[32], exp2[32];
    int64_t out1[32], out2[32];
    hex_to_bytes32("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4", k1);
    hex_to_bytes32("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c", u1);
    hex_to_bytes32("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552", exp1);
    hex_to_bytes32("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d", k2);
    hex_to_bytes32("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493", u2);
    hex_to_bytes32("95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957", exp2);

    x25519_scalar_mul(k1, u1, out1);
    x25519_scalar_mul(k2, u2, out2);

    *h_out = fnv_bytes32(*h_out, out1);
    *h_out = fnv_bytes32(*h_out, out2);
    return bytes32_eq(out1, exp1) + bytes32_eq(out2, exp2);
}

static int64_t gen_scalar_bytes(int64_t seed, int64_t *out) {
    int64_t s = seed;
    for (int i = 0; i < 32; ++i) {
        s = lcg_next(s);
        out[i] = (s >> 15) & 255;
    }
    return s;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_sessions = (int64_t)BASE_SESSIONS * scale;
    int64_t n2 = total_sessions * 2;

    U64 h = fnv_init();
    int64_t kat_ok = run_rfc7748_kats(&h);

    int64_t *sk_a = (int64_t *)malloc((size_t)(total_sessions * 32) * sizeof(int64_t));
    int64_t *sk_b = (int64_t *)malloc((size_t)(total_sessions * 32) * sizeof(int64_t));
    Fe *pub_x = (Fe *)malloc((size_t)n2 * sizeof(Fe));
    Fe *pub_z = (Fe *)malloc((size_t)n2 * sizeof(Fe));
    Fe *pub_u = (Fe *)malloc((size_t)n2 * sizeof(Fe));
    Fe *ss_x = (Fe *)malloc((size_t)n2 * sizeof(Fe));
    Fe *ss_z = (Fe *)malloc((size_t)n2 * sizeof(Fe));
    Fe *ss_u = (Fe *)malloc((size_t)n2 * sizeof(Fe));

    Fe base_u = fe_make(9, 0, 0, 0, 0);
    int64_t state = lcg_next(SEED_BASE);
    for (int64_t i = 0; i < total_sessions; ++i) {
        state = gen_scalar_bytes((state + i * SEED_STRIDE) & M31, &sk_a[i * 32]);
        state = gen_scalar_bytes((state + (i + 1) * SEED_STRIDE) & M31, &sk_b[i * 32]);
        ProjPoint pa = x25519_ladder_proj(&sk_a[i * 32], base_u);
        ProjPoint pb = x25519_ladder_proj(&sk_b[i * 32], base_u);
        pub_x[i * 2] = pa.x;
        pub_z[i * 2] = pa.z;
        pub_x[i * 2 + 1] = pb.x;
        pub_z[i * 2 + 1] = pb.z;
    }

    batch_normalize(pub_x, pub_z, n2, pub_u);

    for (int64_t i = 0; i < total_sessions; ++i) {
        ProjPoint sab = x25519_ladder_proj(&sk_a[i * 32], pub_u[i * 2 + 1]);
        ProjPoint sba = x25519_ladder_proj(&sk_b[i * 32], pub_u[i * 2]);
        ss_x[i * 2] = sab.x;
        ss_z[i * 2] = sab.z;
        ss_x[i * 2 + 1] = sba.x;
        ss_z[i * 2 + 1] = sba.z;
    }

    batch_normalize(ss_x, ss_z, n2, ss_u);

    int64_t dh_verified = 0;
    int64_t direct_verified = 0;
    int64_t verify_err = 0;
    int64_t ba[32];
    int64_t bb[32];
    int64_t bd[32];
    for (int64_t i = 0; i < total_sessions; ++i) {
        fe_to_bytes(ss_u[i * 2], ba);
        fe_to_bytes(ss_u[i * 2 + 1], bb);
        if (bytes32_eq(ba, bb)) {
            dh_verified += 1;
        } else {
            verify_err += 1;
        }
        if ((i & 3) == 0) {
            fe_to_bytes(fe_mul(ss_x[i * 2], fe_inv(ss_z[i * 2])), bd);
            if (bytes32_eq(ba, bd)) {
                direct_verified += 1;
            } else {
                verify_err += 1;
            }
        }
        h = fnv_bytes32(h, ba);
    }

    int64_t total_ladders = 2 + total_sessions * 4;
    int64_t batch_invs = 2;
    h = fnv_i64(h, total_sessions);
    h = fnv_i64(h, total_ladders);
    h = fnv_i64(h, kat_ok);
    h = fnv_i64(h, dh_verified);
    h = fnv_i64(h, direct_verified);

    int64_t ok = (kat_ok == 2 && verify_err == 0 && dh_verified == total_sessions &&
                  direct_verified == (total_sessions + 3) / 4)
                     ? 1
                     : 0;

    printf(
        "crypto_x25519_ed25519_batch scale=%" PRId64 " sessions=%" PRId64
        " ladders=%" PRId64 " batch_invs=%" PRId64 " kat_ok=%" PRId64
        " dh_verified=%" PRId64 " direct_verified=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_sessions,
        total_ladders,
        batch_invs,
        kat_ok,
        dh_verified,
        direct_verified,
        ok,
        (uint32_t)h.hi,
        (uint32_t)h.lo
    );

    free(sk_a);
    free(sk_b);
    free(pub_x);
    free(pub_z);
    free(pub_u);
    free(ss_x);
    free(ss_z);
    free(ss_u);

    return ok ? 0 : 1;
}
