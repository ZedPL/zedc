/*
 * Ed25519 GF(2^255 - 19) Field Arithmetic, Extended Twisted-Edwards Point Ops,
 * and Straus Multi-Scalar Batch Verification Benchmark (C99).
 *
 * Pure deterministic computation (fixed PRNG seed, zero UB, portable C99):
 *   - 5x51-bit GF(2^255 - 19) field arithmetic (add, sub, neg, mul, sqr, Fermat inv, pow22523)
 *   - Extended twisted Edwards (X:Y:Z:T) & cached (Y+X, Y-X, Z, 2dT) coordinates
 *   - RFC 8032 point compression & decompression (square root mod p + canonical check)
 *   - Scalar arithmetic mod L = 2^252 + 27742317777372353535851937790883648493
 *   - Radix-16 signed digit recoding & Straus simultaneous multi-scalar multiplication (2N+1 pts)
 *   - Cofactor-cleared batch verification & single-bit tamper rejection
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const uint64_t M51 = 2251799813685247ULL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t M26 = 67108863ULL;
static const uint64_t M25 = 33554431ULL;

static const int BATCH_SIZE = 16;
static const int BASE_BATCHES = 16;

typedef struct { uint32_t hi, lo; } U64;
typedef struct { uint64_t h0, h1, h2, h3, h4; } Fe;
typedef struct { Fe x, y, z, t; } GeP3;
typedef struct { Fe ypx, ymx, z, t2d; } GeCached;
typedef struct { uint64_t w[8]; } Sc;

static const Fe FE_ZERO = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
static const Fe FE_ONE = {1ULL, 0ULL, 0ULL, 0ULL, 0ULL};
static const Fe FE_D = {
    929955233495203ULL, 466365720129213ULL, 1662059464998953ULL,
    2033849074728123ULL, 1442794654840575ULL
};
static const Fe FE_D2 = {
    1859910466990425ULL, 932731440258426ULL, 1072319116312658ULL,
    1815898335770999ULL, 633789495995903ULL
};
static const Fe FE_SQM1 = {
    1718705420411056ULL, 234908883556509ULL, 2233514472574048ULL,
    2117202627021982ULL, 765476049583133ULL
};
static const Fe FE_BX = {
    1738742601995546ULL, 1146398526822698ULL, 2070867633025821ULL,
    562264141797630ULL, 587772402128613ULL
};
static const Fe FE_BY = {
    1801439850948184ULL, 1351079888211148ULL, 450359962737049ULL,
    900719925474099ULL, 1801439850948198ULL
};
static const Fe FE_BT = {
    1841354044333475ULL, 16398895984059ULL, 755974180946558ULL,
    900171276175154ULL, 1821297809914039ULL
};

static const uint64_t L_WORDS[8] = {
    1559614445ULL, 1477600026ULL, 2734136534ULL, 350157278ULL,
    0ULL, 0ULL, 0ULL, 268435456ULL
};

/* --- Deterministic PRNG & FNV-1a 64-bit checksum (32-bit split for exact Zed parity) --- */

static inline uint32_t xorshift32_next(uint32_t s) {
    uint32_t x = s;
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return x;
}

static inline U64 fnv64_bytes(U64 h, const uint8_t *bs, int n) {
    for (int i = 0; i < n; i++) {
        uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)bs[i]);
        uint64_t p = xlo * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + (p >> 32) + (xlo & 16777215ULL) * 256ULL) & M32;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(p & M32);
    }
    return h;
}

/* --- GF(2^255 - 19) 5x51-bit field arithmetic --- */

static inline Fe fe_carry5(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4) {
    uint64_t b1 = a1 + (a0 >> 51);
    uint64_t b2 = a2 + (b1 >> 51);
    uint64_t b3 = a3 + (b2 >> 51);
    uint64_t b4 = a4 + (b3 >> 51);
    uint64_t c0 = (a0 & M51) + (b4 >> 51) * 19ULL;
    uint64_t c1 = (b1 & M51) + (c0 >> 51);
    uint64_t c2 = (b2 & M51) + (c1 >> 51);
    uint64_t c3 = (b3 & M51) + (c2 >> 51);
    uint64_t c4 = (b4 & M51) + (c3 >> 51);
    Fe out = {(c0 & M51) + (c4 >> 51) * 19ULL, c1 & M51, c2 & M51, c3 & M51, c4 & M51};
    return out;
}

static inline Fe fe_pack10(
    uint64_t t0, uint64_t t1, uint64_t t2, uint64_t t3, uint64_t t4,
    uint64_t t5, uint64_t t6, uint64_t t7, uint64_t t8, uint64_t t9
) {
    uint64_t u1 = t1 + (t0 >> 26);
    uint64_t u2 = t2 + (u1 >> 25);
    uint64_t u3 = t3 + (u2 >> 26);
    uint64_t u4 = t4 + (u3 >> 25);
    uint64_t u5 = t5 + (u4 >> 26);
    uint64_t u6 = t6 + (u5 >> 25);
    uint64_t u7 = t7 + (u6 >> 26);
    uint64_t u8 = t8 + (u7 >> 25);
    uint64_t u9 = t9 + (u8 >> 26);
    uint64_t v0 = (t0 & M26) + (u9 >> 25) * 19ULL;
    uint64_t v1 = (u1 & M25) + (v0 >> 26);
    uint64_t h0 = (v0 & M26) + ((v1 & M25) << 26);
    uint64_t h1 = (u2 & M26) + (v1 >> 25) + ((u3 & M25) << 26);
    return fe_carry5(
        h0, h1, (u4 & M26) + ((u5 & M25) << 26),
        (u6 & M26) + ((u7 & M25) << 26), (u8 & M26) + ((u9 & M25) << 26)
    );
}

static inline Fe fe_add(Fe a, Fe b) {
    return fe_carry5(a.h0 + b.h0, a.h1 + b.h1, a.h2 + b.h2, a.h3 + b.h3, a.h4 + b.h4);
}

static inline Fe fe_sub(Fe a, Fe b) {
    const uint64_t p2 = 4503599627370494ULL;
    return fe_carry5(
        a.h0 + p2 - 36ULL - b.h0, a.h1 + p2 - b.h1,
        a.h2 + p2 - b.h2, a.h3 + p2 - b.h3, a.h4 + p2 - b.h4
    );
}

static inline Fe fe_neg(Fe a) { return fe_sub(FE_ZERO, a); }

static Fe fe_mul(Fe a, Fe b) {
    uint64_t f0 = a.h0 & M26, f1 = (a.h0 >> 26) & M25;
    uint64_t f2 = a.h1 & M26, f3 = (a.h1 >> 26) & M25;
    uint64_t f4 = a.h2 & M26, f5 = (a.h2 >> 26) & M25;
    uint64_t f6 = a.h3 & M26, f7 = (a.h3 >> 26) & M25;
    uint64_t f8 = a.h4 & M26, f9 = (a.h4 >> 26) & M25;
    uint64_t g0 = b.h0 & M26, g1 = (b.h0 >> 26) & M25;
    uint64_t g2 = b.h1 & M26, g3 = (b.h1 >> 26) & M25;
    uint64_t g4 = b.h2 & M26, g5 = (b.h2 >> 26) & M25;
    uint64_t g6 = b.h3 & M26, g7 = (b.h3 >> 26) & M25;
    uint64_t g8 = b.h4 & M26, g9 = (b.h4 >> 26) & M25;
    uint64_t w1 = 19ULL * g1, w2 = 19ULL * g2, w3 = 19ULL * g3, w4 = 19ULL * g4;
    uint64_t w5 = 19ULL * g5, w6 = 19ULL * g6, w7 = 19ULL * g7, w8 = 19ULL * g8;
    uint64_t w9 = 19ULL * g9;
    uint64_t d1 = 2ULL * f1, d3 = 2ULL * f3, d5 = 2ULL * f5, d7 = 2ULL * f7, d9 = 2ULL * f9;

    uint64_t t0 = f0 * g0 + d1 * w9 + f2 * w8 + d3 * w7 + f4 * w6
                + d5 * w5 + f6 * w4 + d7 * w3 + f8 * w2 + d9 * w1;
    uint64_t t1 = f0 * g1 + f1 * g0 + f2 * w9 + f3 * w8 + f4 * w7
                + f5 * w6 + f6 * w5 + f7 * w4 + f8 * w3 + f9 * w2;
    uint64_t t2 = f0 * g2 + d1 * g1 + f2 * g0 + d3 * w9 + f4 * w8
                + d5 * w7 + f6 * w6 + d7 * w5 + f8 * w4 + d9 * w3;
    uint64_t t3 = f0 * g3 + f1 * g2 + f2 * g1 + f3 * g0 + f4 * w9
                + f5 * w8 + f6 * w7 + f7 * w6 + f8 * w5 + f9 * w4;
    uint64_t t4 = f0 * g4 + d1 * g3 + f2 * g2 + d3 * g1 + f4 * g0
                + d5 * w9 + f6 * w8 + d7 * w7 + f8 * w6 + d9 * w5;
    uint64_t t5 = f0 * g5 + f1 * g4 + f2 * g3 + f3 * g2 + f4 * g1
                + f5 * g0 + f6 * w9 + f7 * w8 + f8 * w7 + f9 * w6;
    uint64_t t6 = f0 * g6 + d1 * g5 + f2 * g4 + d3 * g3 + f4 * g2
                + d5 * g1 + f6 * g0 + d7 * w9 + f8 * w8 + d9 * w7;
    uint64_t t7 = f0 * g7 + f1 * g6 + f2 * g5 + f3 * g4 + f4 * g3
                + f5 * g2 + f6 * g1 + f7 * g0 + f8 * w9 + f9 * w8;
    uint64_t t8 = f0 * g8 + d1 * g7 + f2 * g6 + d3 * g5 + f4 * g4
                + d5 * g3 + f6 * g2 + d7 * g1 + f8 * g0 + d9 * w9;
    uint64_t t9 = f0 * g9 + f1 * g8 + f2 * g7 + f3 * g6 + f4 * g5
                + f5 * g4 + f6 * g3 + f7 * g2 + f8 * g1 + f9 * g0;
    return fe_pack10(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9);
}

static Fe fe_sqr(Fe a) {
    uint64_t f0 = a.h0 & M26, f1 = (a.h0 >> 26) & M25;
    uint64_t f2 = a.h1 & M26, f3 = (a.h1 >> 26) & M25;
    uint64_t f4 = a.h2 & M26, f5 = (a.h2 >> 26) & M25;
    uint64_t f6 = a.h3 & M26, f7 = (a.h3 >> 26) & M25;
    uint64_t f8 = a.h4 & M26, f9 = (a.h4 >> 26) & M25;
    uint64_t f0_2 = 2ULL * f0, f1_2 = 2ULL * f1, f2_2 = 2ULL * f2;
    uint64_t f3_2 = 2ULL * f3, f4_2 = 2ULL * f4, f5_2 = 2ULL * f5;
    uint64_t f7_2 = 2ULL * f7;
    uint64_t f5_38 = 38ULL * f5, f6_38 = 38ULL * f6, f7_38 = 38ULL * f7;
    uint64_t f8_38 = 38ULL * f8, f9_38 = 38ULL * f9;

    uint64_t t0 = f0 * f0 + f1_2 * f9_38 + f2 * f8_38 + f3_2 * f7_38
                + f4 * f6_38 + f5 * f5_38;
    uint64_t t1 = f0_2 * f1 + f2 * f9_38 + f3 * f8_38 + f4 * f7_38 + f5 * f6_38;
    uint64_t t2 = f0_2 * f2 + f1_2 * f1 + f3_2 * f9_38 + f4 * f8_38
                + f5_2 * f7_38 + 19ULL * f6 * f6;
    uint64_t t3 = f0_2 * f3 + f1_2 * f2 + f4 * f9_38 + f5 * f8_38 + f6 * f7_38;
    uint64_t t4 = f0_2 * f4 + f1_2 * f3_2 + f2 * f2 + f5_2 * f9_38
                + f6 * f8_38 + 38ULL * f7 * f7;
    uint64_t t5 = f0_2 * f5 + f1_2 * f4 + f2_2 * f3 + f6 * f9_38 + f7 * f8_38;
    uint64_t t6 = f0_2 * f6 + f1_2 * f5_2 + f2_2 * f4 + f3_2 * f3
                + f7_2 * f9_38 + 19ULL * f8 * f8;
    uint64_t t7 = f0_2 * f7 + f1_2 * f6 + f2_2 * f5 + f3_2 * f4 + f8 * f9_38;
    uint64_t t8 = f0_2 * f8 + f1_2 * f7_2 + f2_2 * f6 + f3_2 * f5_2
                + f4 * f4 + 38ULL * f9 * f9;
    uint64_t t9 = f0_2 * f9 + f1_2 * f8 + f2_2 * f7 + f3_2 * f6 + f4_2 * f5;
    return fe_pack10(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9);
}

static Fe fe_sqrn(Fe a, int n) {
    Fe r = a;
    for (int i = 0; i < n; i++) r = fe_sqr(r);
    return r;
}

static Fe fe_pow22523(Fe z) {
    Fe t0 = fe_sqr(z);
    Fe t1 = fe_sqr(fe_sqr(t0));
    t1 = fe_mul(t1, z);
    t0 = fe_mul(t1, t0);
    Fe t2 = fe_sqr(t0);
    t1 = fe_mul(t1, t2);
    t2 = fe_mul(fe_sqrn(t1, 5), t1);
    Fe t3 = fe_mul(fe_sqrn(t2, 10), t2);
    Fe t4 = fe_mul(fe_sqrn(t3, 20), t3);
    t2 = fe_mul(fe_sqrn(t4, 10), t2);
    t3 = fe_mul(fe_sqrn(t2, 50), t2);
    t4 = fe_mul(fe_sqrn(t3, 100), t3);
    t2 = fe_mul(fe_sqrn(t4, 50), t2);
    t2 = fe_mul(fe_sqrn(t2, 2), z);
    return t2;
}

static Fe fe_invert(Fe z) {
    Fe t0 = fe_sqr(z);
    Fe t1 = fe_sqr(fe_sqr(t0));
    t1 = fe_mul(t1, z);
    t0 = fe_mul(t1, t0);
    Fe t2 = fe_sqr(t0);
    t1 = fe_mul(t1, t2);
    t2 = fe_mul(fe_sqrn(t1, 5), t1);
    Fe t3 = fe_mul(fe_sqrn(t2, 10), t2);
    Fe t4 = fe_mul(fe_sqrn(t3, 20), t3);
    t2 = fe_mul(fe_sqrn(t4, 10), t2);
    t3 = fe_mul(fe_sqrn(t2, 50), t2);
    t4 = fe_mul(fe_sqrn(t3, 100), t3);
    t2 = fe_mul(fe_sqrn(t4, 50), t2);
    t2 = fe_mul(fe_sqrn(t2, 5), t0);
    return t2;
}

static Fe fe_canon(Fe a) {
    Fe c = fe_carry5(a.h0, a.h1, a.h2, a.h3, a.h4);
    uint64_t q = (c.h0 + 19ULL) >> 51;
    q = (c.h1 + q) >> 51;
    q = (c.h2 + q) >> 51;
    q = (c.h3 + q) >> 51;
    q = (c.h4 + q) >> 51;
    uint64_t d0 = c.h0 + 19ULL * q;
    uint64_t d1 = c.h1 + (d0 >> 51);
    uint64_t d2 = c.h2 + (d1 >> 51);
    uint64_t d3 = c.h3 + (d2 >> 51);
    uint64_t d4 = c.h4 + (d3 >> 51);
    Fe out = {d0 & M51, d1 & M51, d2 & M51, d3 & M51, d4 & M51};
    return out;
}

static int fe_eq(Fe a, Fe b) {
    Fe ca = fe_canon(a);
    Fe cb = fe_canon(b);
    return ca.h0 == cb.h0 && ca.h1 == cb.h1 && ca.h2 == cb.h2
        && ca.h3 == cb.h3 && ca.h4 == cb.h4;
}

static int fe_is_zero(Fe a) {
    Fe ca = fe_canon(a);
    return (ca.h0 | ca.h1 | ca.h2 | ca.h3 | ca.h4) == 0ULL;
}

static int fe_is_neg(Fe a) {
    Fe ca = fe_canon(a);
    return (int)(ca.h0 & 1ULL);
}

static void fe_to_bytes(Fe a, uint8_t out[32]) {
    Fe c = fe_canon(a);
    uint64_t limbs[5] = {c.h0, c.h1, c.h2, c.h3, c.h4};
    for (int i = 0; i < 32; i++) {
        int bit = i * 8;
        int idx = bit / 51;
        int off = bit % 51;
        uint64_t v = limbs[idx] >> off;
        if (off > 43 && idx < 4) {
            v |= (limbs[idx + 1] << (51 - off));
        }
        out[i] = (uint8_t)(v & 255ULL);
    }
}

static Fe fe_from_bytes(const uint8_t bs[32]) {
    uint64_t limbs[5] = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    for (int i = 0; i < 32; i++) {
        uint64_t b = (uint64_t)(i == 31 ? (bs[i] & 127U) : bs[i]);
        int bit = i * 8;
        int idx = bit / 51;
        int off = bit % 51;
        limbs[idx] |= ((b << off) & M51);
        if (off > 43 && idx < 4) {
            limbs[idx + 1] |= (b >> (51 - off));
        }
    }
    Fe out = {limbs[0], limbs[1], limbs[2], limbs[3], limbs[4]};
    return out;
}

/* --- Extended Twisted Edwards (X:Y:Z:T) & Cached (Y+X, Y-X, Z, 2dT) Point Ops --- */

static inline GeP3 ge_zero(void) {
    GeP3 p = {FE_ZERO, FE_ONE, FE_ONE, FE_ZERO};
    return p;
}

static inline GeP3 ge_base(void) {
    GeP3 p = {FE_BX, FE_BY, FE_ONE, FE_BT};
    return p;
}

static inline GeP3 ge_neg(GeP3 p) {
    GeP3 r = {fe_neg(p.x), p.y, p.z, fe_neg(p.t)};
    return r;
}

static GeP3 ge_double(GeP3 p) {
    Fe a = fe_sqr(p.x);
    Fe b = fe_sqr(p.y);
    Fe z2 = fe_sqr(p.z);
    Fe c = fe_add(z2, z2);
    Fe xy = fe_add(p.x, p.y);
    Fe e = fe_sub(fe_sub(fe_sqr(xy), a), b);
    Fe g = fe_sub(b, a);
    Fe f = fe_sub(g, c);
    Fe h = fe_neg(fe_add(a, b));
    GeP3 r = {fe_mul(e, f), fe_mul(g, h), fe_mul(f, g), fe_mul(e, h)};
    return r;
}

static GeCached ge_to_cached(GeP3 p) {
    GeCached c = {fe_add(p.y, p.x), fe_sub(p.y, p.x), p.z, fe_mul(p.t, FE_D2)};
    return c;
}

static GeP3 ge_add_cached(GeP3 p, GeCached q) {
    Fe a = fe_mul(fe_sub(p.y, p.x), q.ymx);
    Fe b = fe_mul(fe_add(p.y, p.x), q.ypx);
    Fe c = fe_mul(p.t, q.t2d);
    Fe zz = fe_mul(p.z, q.z);
    Fe d = fe_add(zz, zz);
    Fe e = fe_sub(b, a);
    Fe f = fe_sub(d, c);
    Fe g = fe_add(d, c);
    Fe h = fe_add(b, a);
    GeP3 r = {fe_mul(e, f), fe_mul(g, h), fe_mul(f, g), fe_mul(e, h)};
    return r;
}

static GeP3 ge_sub_cached(GeP3 p, GeCached q) {
    Fe a = fe_mul(fe_sub(p.y, p.x), q.ypx);
    Fe b = fe_mul(fe_add(p.y, p.x), q.ymx);
    Fe c = fe_mul(p.t, q.t2d);
    Fe zz = fe_mul(p.z, q.z);
    Fe d = fe_add(zz, zz);
    Fe e = fe_sub(b, a);
    Fe f = fe_add(d, c);
    Fe g = fe_sub(d, c);
    Fe h = fe_add(b, a);
    GeP3 r = {fe_mul(e, f), fe_mul(g, h), fe_mul(f, g), fe_mul(e, h)};
    return r;
}

static int ge_on_curve(GeP3 p) {
    Fe x2 = fe_sqr(p.x);
    Fe y2 = fe_sqr(p.y);
    Fe z2 = fe_sqr(p.z);
    Fe lhs = fe_mul(fe_sub(y2, x2), z2);
    Fe rhs = fe_add(fe_sqr(z2), fe_mul(FE_D, fe_mul(x2, y2)));
    int eq1 = fe_eq(lhs, rhs);
    int eq2 = fe_eq(fe_mul(p.x, p.y), fe_mul(p.z, p.t));
    return eq1 && eq2 && !fe_is_zero(p.z);
}

static int ge_is_identity(GeP3 p) {
    return fe_is_zero(p.x) && fe_eq(p.y, p.z) && !fe_is_zero(p.z);
}

static int ge_cofactor_is_identity(GeP3 p) {
    GeP3 p8 = ge_double(ge_double(ge_double(p)));
    return ge_is_identity(p8);
}

static void ge_to_bytes(GeP3 p, uint8_t out[32]) {
    Fe zi = fe_invert(p.z);
    Fe x = fe_mul(p.x, zi);
    Fe y = fe_mul(p.y, zi);
    fe_to_bytes(y, out);
    if (fe_is_neg(x)) out[31] |= 128U;
}

static int ge_from_bytes(const uint8_t bs[32], GeP3 *out) {
    int sign = (bs[31] >> 7) & 1;
    Fe y = fe_from_bytes(bs);
    uint8_t check[32];
    fe_to_bytes(y, check);
    for (int i = 0; i < 32; i++) {
        uint8_t expect = (i == 31) ? (uint8_t)(bs[i] & 127U) : bs[i];
        if (check[i] != expect) return 0;
    }
    Fe y2 = fe_sqr(y);
    Fe u = fe_sub(y2, FE_ONE);
    Fe v = fe_add(fe_mul(y2, FE_D), FE_ONE);
    Fe v3 = fe_mul(fe_sqr(v), v);
    Fe v7 = fe_mul(fe_sqr(v3), v);
    Fe x = fe_mul(fe_mul(u, v3), fe_pow22523(fe_mul(u, v7)));
    Fe vx2 = fe_mul(v, fe_sqr(x));
    if (!fe_eq(vx2, u)) {
        x = fe_mul(x, FE_SQM1);
        vx2 = fe_mul(v, fe_sqr(x));
        if (!fe_eq(vx2, u)) return 0;
    }
    if (fe_is_zero(x) && sign == 1) return 0;
    if (fe_is_neg(x) != sign) x = fe_neg(x);
    out->x = x;
    out->y = y;
    out->z = FE_ONE;
    out->t = fe_mul(x, y);
    return 1;
}

/* --- Scalar arithmetic mod L (8x32-bit limbs) --- */

static Sc sc_zero(void) {
    Sc s = {{0, 0, 0, 0, 0, 0, 0, 0}};
    return s;
}

static Sc sc_from_bytes(const uint8_t bs[32]) {
    Sc s = sc_zero();
    for (int i = 0; i < 8; i++) {
        s.w[i] = (uint64_t)bs[4 * i]
               | ((uint64_t)bs[4 * i + 1] << 8)
               | ((uint64_t)bs[4 * i + 2] << 16)
               | ((uint64_t)bs[4 * i + 3] << 24);
    }
    return s;
}

static void sc_to_bytes(Sc s, uint8_t out[32]) {
    for (int i = 0; i < 8; i++) {
        out[4 * i]     = (uint8_t)(s.w[i] & 255ULL);
        out[4 * i + 1] = (uint8_t)((s.w[i] >> 8) & 255ULL);
        out[4 * i + 2] = (uint8_t)((s.w[i] >> 16) & 255ULL);
        out[4 * i + 3] = (uint8_t)((s.w[i] >> 24) & 255ULL);
    }
}

static int sc_ge_l(const uint64_t a[9]) {
    if (a[8] > 0ULL) return 1;
    for (int i = 7; i >= 0; i--) {
        if (a[i] > L_WORDS[i]) return 1;
        if (a[i] < L_WORDS[i]) return 0;
    }
    return 1;
}

static void sc_sub_l_inplace(uint64_t a[9]) {
    uint64_t borrow = 0ULL;
    for (int i = 0; i < 8; i++) {
        uint64_t sub = L_WORDS[i] + borrow;
        if (a[i] >= sub) {
            a[i] = a[i] - sub;
            borrow = 0ULL;
        } else {
            a[i] = a[i] + (1ULL << 32) - sub;
            borrow = 1ULL;
        }
    }
    a[8] -= borrow;
}

static Sc sc_reduce512(const uint64_t p[17]) {
    uint64_t rem[9] = {0, 0, 0, 0, 0, 0, 0, 0, 0};
    for (int bit = 512; bit >= 0; bit--) {
        uint64_t carry = (p[bit / 32] >> (bit % 32)) & 1ULL;
        for (int i = 0; i < 9; i++) {
            uint64_t v = (rem[i] << 1) | carry;
            rem[i] = v & M32;
            carry = v >> 32;
        }
        if (sc_ge_l(rem)) {
            sc_sub_l_inplace(rem);
        }
    }
    Sc out;
    for (int i = 0; i < 8; i++) out.w[i] = rem[i];
    return out;
}

static Sc sc_muladd(Sc a, Sc b, Sc c) {
    uint64_t prod[17];
    for (int i = 0; i < 17; i++) prod[i] = 0ULL;
    for (int i = 0; i < 8; i++) prod[i] = c.w[i];
    for (int i = 0; i < 8; i++) {
        uint64_t carry = 0ULL;
        for (int j = 0; j < 8; j++) {
            uint64_t v = prod[i + j] + a.w[i] * b.w[j] + carry;
            prod[i + j] = v & M32;
            carry = v >> 32;
        }
        int k = i + 8;
        while (carry > 0ULL && k < 17) {
            uint64_t v = prod[k] + carry;
            prod[k] = v & M32;
            carry = v >> 32;
            k++;
        }
    }
    return sc_reduce512(prod);
}

static Sc sc_neg(Sc a) {
    int is_z = 1;
    for (int i = 0; i < 8; i++) {
        if (a.w[i] != 0ULL) is_z = 0;
    }
    if (is_z) return a;
    Sc out = sc_zero();
    uint64_t borrow = 0ULL;
    for (int i = 0; i < 8; i++) {
        uint64_t sub = a.w[i] + borrow;
        if (L_WORDS[i] >= sub) {
            out.w[i] = L_WORDS[i] - sub;
            borrow = 0ULL;
        } else {
            out.w[i] = L_WORDS[i] + (1ULL << 32) - sub;
            borrow = 1ULL;
        }
    }
    return out;
}

static void sc_to_radix16(Sc s, int8_t digits[64]) {
    uint8_t bs[32];
    sc_to_bytes(s, bs);
    int carry = 0;
    for (int i = 0; i < 32; i++) {
        int lo = (int)(bs[i] & 15U) + carry;
        if (lo >= 8) { digits[2 * i] = (int8_t)(lo - 16); carry = 1; }
        else { digits[2 * i] = (int8_t)lo; carry = 0; }
        int hi = (int)(bs[i] >> 4) + carry;
        if (hi >= 8) { digits[2 * i + 1] = (int8_t)(hi - 16); carry = 1; }
        else { digits[2 * i + 1] = (int8_t)hi; carry = 0; }
    }
}

/* --- Precomputed radix-16 cached table & Straus multi-scalar multiplication --- */

static void ge_build_table8(GeP3 p, GeCached tbl[8]) {
    GeCached c1 = ge_to_cached(p);
    tbl[0] = c1;
    GeP3 cur = ge_double(p);
    tbl[1] = ge_to_cached(cur);
    for (int k = 2; k < 8; k++) {
        cur = ge_add_cached(cur, c1);
        tbl[k] = ge_to_cached(cur);
    }
}

static GeP3 ge_scalarmult_tbl(const GeCached tbl[8], Sc s) {
    int8_t digits[64];
    sc_to_radix16(s, digits);
    GeP3 acc = ge_zero();
    int started = 0;
    for (int w = 63; w >= 0; w--) {
        if (started) {
            acc = ge_double(ge_double(ge_double(ge_double(acc))));
        }
        int d = (int)digits[w];
        if (d > 0) {
            acc = ge_add_cached(acc, tbl[d - 1]);
            started = 1;
        } else if (d < 0) {
            acc = ge_sub_cached(acc, tbl[-d - 1]);
            started = 1;
        }
    }
    return acc;
}

static GeP3 straus_msm(int num_pts, const GeCached *tables, const int8_t *all_digits) {
    GeP3 acc = ge_zero();
    int started = 0;
    for (int w = 63; w >= 0; w--) {
        if (started) {
            acc = ge_double(ge_double(ge_double(ge_double(acc))));
        }
        for (int j = 0; j < num_pts; j++) {
            int d = (int)all_digits[j * 64 + w];
            if (d > 0) {
                acc = ge_add_cached(acc, tables[j * 8 + (d - 1)]);
                started = 1;
            } else if (d < 0) {
                acc = ge_sub_cached(acc, tables[j * 8 + (-d - 1)]);
                started = 1;
            }
        }
    }
    return acc;
}

/* --- Deterministic scalar generation & startup KATs --- */

static Sc gen_scalar(uint32_t *rng, int full252) {
    uint8_t bs[32];
    int nbytes = full252 ? 32 : 16;
    for (int i = 0; i < 32; i++) bs[i] = 0U;
    for (int i = 0; i < nbytes; i += 4) {
        *rng = xorshift32_next(*rng);
        uint32_t v = *rng;
        bs[i]     = (uint8_t)(v & 255U);
        bs[i + 1] = (uint8_t)((v >> 8) & 255U);
        bs[i + 2] = (uint8_t)((v >> 16) & 255U);
        bs[i + 3] = (uint8_t)((v >> 24) & 255U);
    }
    if (full252) {
        bs[31] &= 15U;
    } else {
        bs[0] |= 1U;
    }
    return sc_from_bytes(bs);
}

static int run_kats(const GeCached base_tbl[8]) {
    int pass = 0;
    /* KAT 1: 121666 * d + 121665 == 0 mod p */
    Fe f121665 = {121665ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    Fe f121666 = {121666ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    if (fe_is_zero(fe_add(fe_mul(f121666, FE_D), f121665))) pass++;

    /* KAT 2: Base point B is on curve */
    GeP3 b = ge_base();
    if (ge_on_curve(b)) pass++;

    /* KAT 3: Fermat inversion round-trip (FE_BX * inv(FE_BX) == 1) */
    if (fe_eq(fe_mul(FE_BX, fe_invert(FE_BX)), FE_ONE)) pass++;

    /* KAT 4: Point compress + decompress round-trip on 7*B */
    Sc s7 = {{7ULL, 0, 0, 0, 0, 0, 0, 0}};
    GeP3 p7 = ge_scalarmult_tbl(base_tbl, s7);
    uint8_t b7[32], b7_rt[32];
    ge_to_bytes(p7, b7);
    GeP3 p7_dec;
    if (ge_from_bytes(b7, &p7_dec) && ge_on_curve(p7_dec)) {
        ge_to_bytes(p7_dec, b7_rt);
        int eq = 1;
        for (int i = 0; i < 32; i++) if (b7[i] != b7_rt[i]) eq = 0;
        if (eq) pass++;
    }

    /* KAT 5: 8*B via 3 doublings equals [8]B via cached add */
    GeP3 p8_dbl = ge_double(ge_double(ge_double(b)));
    Sc s8 = {{8ULL, 0, 0, 0, 0, 0, 0, 0}};
    GeP3 p8_mul = ge_scalarmult_tbl(base_tbl, s8);
    if (ge_is_identity(ge_sub_cached(p8_dbl, ge_to_cached(p8_mul)))) pass++;

    /* KAT 6: L*B == identity */
    Sc sl_minus1 = {{
        1559614444ULL, 1477600026ULL, 2734136534ULL, 350157278ULL,
        0ULL, 0ULL, 0ULL, 268435456ULL
    }};
    GeP3 p_lm1 = ge_scalarmult_tbl(base_tbl, sl_minus1);
    if (ge_is_identity(ge_add_cached(p_lm1, base_tbl[0]))) pass++;

    return pass;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 100000) return def_val;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_batches = scale * BASE_BATCHES;
    int msm_pts = 2 * BATCH_SIZE + 1;

    GeP3 base = ge_base();
    GeCached base_tbl[8];
    ge_build_table8(base, base_tbl);

    int kat_pass = run_kats(base_tbl);

    uint32_t rng = 305419896U;
    U64 fnv = {3421674724U, 2216829733U};
    int decomp_ok = 0;
    int batches_ok = 0;
    int tamper_rej = 0;
    uint8_t last_resid[32];
    for (int i = 0; i < 32; i++) last_resid[i] = 0U;

    GeCached tables[33 * 8];
    int8_t all_digits[33 * 64];
    for (int k = 0; k < 8; k++) tables[k] = base_tbl[k];

    for (int b = 0; b < num_batches; b++) {
        Sc s_sigs[16];
        Sc z_weights[16];
        Sc sum_zs = sc_zero();

        for (int i = 0; i < BATCH_SIZE; i++) {
            Sc sk = gen_scalar(&rng, 1);
            Sc nonce = gen_scalar(&rng, 1);
            Sc chal = gen_scalar(&rng, 1);
            Sc z = gen_scalar(&rng, 0);

            GeP3 pk = ge_scalarmult_tbl(base_tbl, sk);
            GeP3 r_pt = ge_scalarmult_tbl(base_tbl, nonce);
            Sc s_sig = sc_muladd(chal, sk, nonce);

            uint8_t pk_b[32], r_b[32];
            ge_to_bytes(pk, pk_b);
            ge_to_bytes(r_pt, r_b);

            GeP3 pk_dec, r_dec;
            int ok_pk = ge_from_bytes(pk_b, &pk_dec) && ge_on_curve(pk_dec);
            int ok_r = ge_from_bytes(r_b, &r_dec) && ge_on_curve(r_dec);
            if (ok_pk) decomp_ok++;
            if (ok_r) decomp_ok++;

            ge_build_table8(r_dec, &tables[(1 + i) * 8]);
            ge_build_table8(pk_dec, &tables[(1 + BATCH_SIZE + i) * 8]);

            Sc zh = sc_muladd(z, chal, sc_zero());
            sc_to_radix16(z, &all_digits[(1 + i) * 64]);
            sc_to_radix16(zh, &all_digits[(1 + BATCH_SIZE + i) * 64]);

            sum_zs = sc_muladd(z, s_sig, sum_zs);
            s_sigs[i] = s_sig;
            z_weights[i] = z;

            if (i == 0) {
                fnv = fnv64_bytes(fnv, pk_b, 32);
            }
        }

        Sc s_base = sc_neg(sum_zs);
        sc_to_radix16(s_base, &all_digits[0]);

        GeP3 acc_ok = straus_msm(msm_pts, tables, all_digits);
        if (ge_cofactor_is_identity(acc_ok)) batches_ok++;

        uint8_t ok_b[32], sb_b[32];
        ge_to_bytes(acc_ok, ok_b);
        sc_to_bytes(s_base, sb_b);
        fnv = fnv64_bytes(fnv, ok_b, 32);
        fnv = fnv64_bytes(fnv, sb_b, 32);

        /* Tamper test: flip bit 0 of one signature scalar S[t_idx] and re-verify */
        int t_idx = b % BATCH_SIZE;
        Sc s_bad = s_sigs[t_idx];
        s_bad.w[0] ^= 1ULL;
        Sc sum_bad = sc_zero();
        for (int i = 0; i < BATCH_SIZE; i++) {
            Sc si_val = (i == t_idx) ? s_bad : s_sigs[i];
            sum_bad = sc_muladd(z_weights[i], si_val, sum_bad);
        }
        Sc s_base_bad = sc_neg(sum_bad);
        sc_to_radix16(s_base_bad, &all_digits[0]);

        GeP3 acc_bad = straus_msm(msm_pts, tables, all_digits);
        if (!ge_cofactor_is_identity(acc_bad)) tamper_rej++;

        ge_to_bytes(acc_bad, last_resid);
        fnv = fnv64_bytes(fnv, last_resid, 32);
    }

    int total_decomp = num_batches * BATCH_SIZE * 2;
    printf(
        "crypto_ed25519_batch_verify_fe scale=%d batches=%d batch_size=%d msm_pts=%d "
        "kat=%d/6 decomp_ok=%d/%d batches_ok=%d/%d tamper_rej=%d/%d last_resid=",
        scale, num_batches, BATCH_SIZE, msm_pts,
        kat_pass, decomp_ok, total_decomp, batches_ok, num_batches, tamper_rej, num_batches
    );
    for (int i = 0; i < 32; i++) printf("%02x", last_resid[i]);
    printf(" fnv64=%08x%08x\n", fnv.hi, fnv.lo);

    return (kat_pass == 6 && decomp_ok == total_decomp
            && batches_ok == num_batches && tamper_rej == num_batches) ? 0 : 1;
}
