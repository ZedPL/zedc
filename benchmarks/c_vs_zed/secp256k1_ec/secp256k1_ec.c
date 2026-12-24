/* Constant-Time 256-bit Prime Field (secp256k1, p = 2^256 - 2^32 - 977)
 * 10x26-bit Portable Limbs (zero 128-bit extensions), Jacobian Point Addition/Doubling,
 * and Montgomery Ladder Scalar Multiplication Benchmark (N * 32 scalar multiplications).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define M26 0x3FFFFFFULL
#define M22 0x3FFFFFULL
#define M32 0xFFFFFFFFULL
#define P0  67107887ULL /* 2^26 - 977 */
#define P1  67108799ULL /* 2^26 - 1 - 64 */

#define FNV64_OFFSET 14695981039346656037ULL
#define FNV64_PRIME  1099511628211ULL

typedef struct {
    uint64_t l0, l1, l2, l3, l4, l5, l6, l7, l8, l9;
} Fe;

typedef struct {
    Fe x, y, z;
} Jac;

typedef struct {
    uint32_t w0, w1, w2, w3, w4, w5, w6, w7;
} U32x8;

static inline uint64_t ct_sel(uint64_t m, uint64_t a, uint64_t b) {
    return a ^ (m & (a ^ b));
}

static inline uint64_t fnv64_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, (uint8_t)(v & 0xFFu));
    h = fnv64_byte(h, (uint8_t)((v >> 8) & 0xFFu));
    h = fnv64_byte(h, (uint8_t)((v >> 16) & 0xFFu));
    h = fnv64_byte(h, (uint8_t)((v >> 24) & 0xFFu));
    return h;
}

static inline Fe fe_const(uint64_t v) {
    Fe r = {v & M26, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    return r;
}

static inline Fe fe_carry_weak(uint64_t d0, uint64_t d1, uint64_t d2, uint64_t d3, uint64_t d4,
                               uint64_t d5, uint64_t d6, uint64_t d7, uint64_t d8, uint64_t d9) {
    uint64_t r0 = d0 & M26, u1 = d1 + (d0 >> 26);
    uint64_t r1 = u1 & M26, u2 = d2 + (u1 >> 26);
    uint64_t r2 = u2 & M26, u3 = d3 + (u2 >> 26);
    uint64_t r3 = u3 & M26, u4 = d4 + (u3 >> 26);
    uint64_t r4 = u4 & M26, u5 = d5 + (u4 >> 26);
    uint64_t r5 = u5 & M26, u6 = d6 + (u5 >> 26);
    uint64_t r6 = u6 & M26, u7 = d7 + (u6 >> 26);
    uint64_t r7 = u7 & M26, u8 = d8 + (u7 >> 26);
    uint64_t r8 = u8 & M26, u9 = d9 + (u8 >> 26);
    uint64_t r9 = u9 & M22, h = u9 >> 22;
    uint64_t w0 = r0 + h * 977ULL;
    uint64_t w1 = r1 + h * 64ULL + (w0 >> 26);
    uint64_t w2 = r2 + (w1 >> 26);
    uint64_t w3 = r3 + (w2 >> 26);
    uint64_t w4 = r4 + (w3 >> 26);
    uint64_t w5 = r5 + (w4 >> 26);
    uint64_t w6 = r6 + (w5 >> 26);
    uint64_t w7 = r7 + (w6 >> 26);
    uint64_t w8 = r8 + (w7 >> 26);
    uint64_t w9 = r9 + (w8 >> 26);
    Fe out = {w0 & M26, w1 & M26, w2 & M26, w3 & M26, w4 & M26,
              w5 & M26, w6 & M26, w7 & M26, w8 & M26, w9};
    return out;
}

static Fe fe_normalize(Fe a) {
    Fe b = fe_carry_weak(a.l0, a.l1, a.l2, a.l3, a.l4, a.l5, a.l6, a.l7, a.l8, a.l9);
    Fe c = fe_carry_weak(b.l0, b.l1, b.l2, b.l3, b.l4, b.l5, b.l6, b.l7, b.l8, b.l9);
    uint64_t g0 = c.l0 + 977ULL;
    uint64_t g1 = c.l1 + 64ULL + (g0 >> 26);
    uint64_t g2 = c.l2 + (g1 >> 26);
    uint64_t g3 = c.l3 + (g2 >> 26);
    uint64_t g4 = c.l4 + (g3 >> 26);
    uint64_t g5 = c.l5 + (g4 >> 26);
    uint64_t g6 = c.l6 + (g5 >> 26);
    uint64_t g7 = c.l7 + (g6 >> 26);
    uint64_t g8 = c.l8 + (g7 >> 26);
    uint64_t g9 = c.l9 + (g8 >> 26);
    uint64_t m = (g9 >> 22) * M26;
    Fe out = {
        ct_sel(m, c.l0, g0 & M26), ct_sel(m, c.l1, g1 & M26), ct_sel(m, c.l2, g2 & M26),
        ct_sel(m, c.l3, g3 & M26), ct_sel(m, c.l4, g4 & M26), ct_sel(m, c.l5, g5 & M26),
        ct_sel(m, c.l6, g6 & M26), ct_sel(m, c.l7, g7 & M26), ct_sel(m, c.l8, g8 & M26),
        ct_sel(m, c.l9, g9 & M22),
    };
    return out;
}

static inline uint64_t fe_is_zero(Fe a) {
    Fe c = fe_normalize(a);
    uint64_t or_all = c.l0 | c.l1 | c.l2 | c.l3 | c.l4 | c.l5 | c.l6 | c.l7 | c.l8 | c.l9;
    return 1ULL - ((or_all + M26) >> 26);
}

static inline int fe_eq(Fe a, Fe b) {
    Fe na = fe_normalize(a);
    Fe nb = fe_normalize(b);
    uint64_t diff = (na.l0 ^ nb.l0) | (na.l1 ^ nb.l1) | (na.l2 ^ nb.l2) | (na.l3 ^ nb.l3) |
                    (na.l4 ^ nb.l4) | (na.l5 ^ nb.l5) | (na.l6 ^ nb.l6) | (na.l7 ^ nb.l7) |
                    (na.l8 ^ nb.l8) | (na.l9 ^ nb.l9);
    return diff == 0;
}

static inline Fe fe_select(uint64_t bit, Fe a, Fe b) {
    uint64_t m = bit * M26;
    Fe out = {
        ct_sel(m, a.l0, b.l0), ct_sel(m, a.l1, b.l1), ct_sel(m, a.l2, b.l2),
        ct_sel(m, a.l3, b.l3), ct_sel(m, a.l4, b.l4), ct_sel(m, a.l5, b.l5),
        ct_sel(m, a.l6, b.l6), ct_sel(m, a.l7, b.l7), ct_sel(m, a.l8, b.l8),
        ct_sel(m, a.l9, b.l9),
    };
    return out;
}

static inline Fe fe_add(Fe a, Fe b) {
    return fe_carry_weak(a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3, a.l4 + b.l4,
                         a.l5 + b.l5, a.l6 + b.l6, a.l7 + b.l7, a.l8 + b.l8, a.l9 + b.l9);
}

static inline Fe fe_sub(Fe a, Fe b) {
    return fe_carry_weak(a.l0 + 2ULL * P0 - b.l0, a.l1 + 2ULL * P1 - b.l1,
                         a.l2 + 2ULL * M26 - b.l2, a.l3 + 2ULL * M26 - b.l3,
                         a.l4 + 2ULL * M26 - b.l4, a.l5 + 2ULL * M26 - b.l5,
                         a.l6 + 2ULL * M26 - b.l6, a.l7 + 2ULL * M26 - b.l7,
                         a.l8 + 2ULL * M26 - b.l8, a.l9 + 2ULL * M22 - b.l9);
}

static Fe fe_mul(Fe a, Fe b) {
    uint64_t a0 = a.l0, a1 = a.l1, a2 = a.l2, a3 = a.l3, a4 = a.l4;
    uint64_t a5 = a.l5, a6 = a.l6, a7 = a.l7, a8 = a.l8, a9 = a.l9;
    uint64_t b0 = b.l0, b1 = b.l1, b2 = b.l2, b3 = b.l3, b4 = b.l4;
    uint64_t b5 = b.l5, b6 = b.l6, b7 = b.l7, b8 = b.l8, b9 = b.l9;

    uint64_t c10 = a1 * b9 + a2 * b8 + a3 * b7 + a4 * b6 + a5 * b5 + a6 * b4 + a7 * b3 + a8 * b2 +
                   a9 * b1;
    uint64_t c11 = a2 * b9 + a3 * b8 + a4 * b7 + a5 * b6 + a6 * b5 + a7 * b4 + a8 * b3 + a9 * b2;
    uint64_t c12 = a3 * b9 + a4 * b8 + a5 * b7 + a6 * b6 + a7 * b5 + a8 * b4 + a9 * b3;
    uint64_t c13 = a4 * b9 + a5 * b8 + a6 * b7 + a7 * b6 + a8 * b5 + a9 * b4;
    uint64_t c14 = a5 * b9 + a6 * b8 + a7 * b7 + a8 * b6 + a9 * b5;
    uint64_t c15 = a6 * b9 + a7 * b8 + a8 * b7 + a9 * b6;
    uint64_t c16 = a7 * b9 + a8 * b8 + a9 * b7;
    uint64_t c17 = a8 * b9 + a9 * b8;
    uint64_t c18 = a9 * b9;

    uint64_t t10 = c10 & M26, u11 = c11 + (c10 >> 26);
    uint64_t t11 = u11 & M26, u12 = c12 + (u11 >> 26);
    uint64_t t12 = u12 & M26, u13 = c13 + (u12 >> 26);
    uint64_t t13 = u13 & M26, u14 = c14 + (u13 >> 26);
    uint64_t t14 = u14 & M26, u15 = c15 + (u14 >> 26);
    uint64_t t15 = u15 & M26, u16 = c16 + (u15 >> 26);
    uint64_t t16 = u16 & M26, u17 = c17 + (u16 >> 26);
    uint64_t t17 = u17 & M26, u18 = c18 + (u17 >> 26);
    uint64_t t18 = u18 & M26, t19 = u18 >> 26;

    uint64_t d0 = a0 * b0 + t10 * 15632ULL + t19 * 16007168ULL;
    uint64_t d1 = a0 * b1 + a1 * b0 + t11 * 15632ULL + t10 * 1024ULL + t19 * 1048576ULL;
    uint64_t d2 = a0 * b2 + a1 * b1 + a2 * b0 + t12 * 15632ULL + t11 * 1024ULL;
    uint64_t d3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + t13 * 15632ULL + t12 * 1024ULL;
    uint64_t d4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + t14 * 15632ULL + t13 * 1024ULL;
    uint64_t d5 = a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0 + t15 * 15632ULL +
                  t14 * 1024ULL;
    uint64_t d6 = a0 * b6 + a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1 + a6 * b0 +
                  t16 * 15632ULL + t15 * 1024ULL;
    uint64_t d7 = a0 * b7 + a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2 + a6 * b1 + a7 * b0 +
                  t17 * 15632ULL + t16 * 1024ULL;
    uint64_t d8 = a0 * b8 + a1 * b7 + a2 * b6 + a3 * b5 + a4 * b4 + a5 * b3 + a6 * b2 + a7 * b1 +
                  a8 * b0 + t18 * 15632ULL + t17 * 1024ULL;
    uint64_t d9 = a0 * b9 + a1 * b8 + a2 * b7 + a3 * b6 + a4 * b5 + a5 * b4 + a6 * b3 + a7 * b2 +
                  a8 * b1 + a9 * b0 + t19 * 15632ULL + t18 * 1024ULL;

    return fe_carry_weak(d0, d1, d2, d3, d4, d5, d6, d7, d8, d9);
}

static Fe fe_sq(Fe a) {
    uint64_t a0 = a.l0, a1 = a.l1, a2 = a.l2, a3 = a.l3, a4 = a.l4;
    uint64_t a5 = a.l5, a6 = a.l6, a7 = a.l7, a8 = a.l8, a9 = a.l9;
    uint64_t e0 = a0 * 2ULL, e1 = a1 * 2ULL, e2 = a2 * 2ULL, e3 = a3 * 2ULL, e4 = a4 * 2ULL;
    uint64_t e5 = a5 * 2ULL, e6 = a6 * 2ULL, e7 = a7 * 2ULL, e8 = a8 * 2ULL;

    uint64_t c10 = e1 * a9 + e2 * a8 + e3 * a7 + e4 * a6 + a5 * a5;
    uint64_t c11 = e2 * a9 + e3 * a8 + e4 * a7 + e5 * a6;
    uint64_t c12 = e3 * a9 + e4 * a8 + e5 * a7 + a6 * a6;
    uint64_t c13 = e4 * a9 + e5 * a8 + e6 * a7;
    uint64_t c14 = e5 * a9 + e6 * a8 + a7 * a7;
    uint64_t c15 = e6 * a9 + e7 * a8;
    uint64_t c16 = e7 * a9 + a8 * a8;
    uint64_t c17 = e8 * a9;
    uint64_t c18 = a9 * a9;

    uint64_t t10 = c10 & M26, u11 = c11 + (c10 >> 26);
    uint64_t t11 = u11 & M26, u12 = c12 + (u11 >> 26);
    uint64_t t12 = u12 & M26, u13 = c13 + (u12 >> 26);
    uint64_t t13 = u13 & M26, u14 = c14 + (u13 >> 26);
    uint64_t t14 = u14 & M26, u15 = c15 + (u14 >> 26);
    uint64_t t15 = u15 & M26, u16 = c16 + (u15 >> 26);
    uint64_t t16 = u16 & M26, u17 = c17 + (u16 >> 26);
    uint64_t t17 = u17 & M26, u18 = c18 + (u17 >> 26);
    uint64_t t18 = u18 & M26, t19 = u18 >> 26;

    uint64_t d0 = a0 * a0 + t10 * 15632ULL + t19 * 16007168ULL;
    uint64_t d1 = e0 * a1 + t11 * 15632ULL + t10 * 1024ULL + t19 * 1048576ULL;
    uint64_t d2 = e0 * a2 + a1 * a1 + t12 * 15632ULL + t11 * 1024ULL;
    uint64_t d3 = e0 * a3 + e1 * a2 + t13 * 15632ULL + t12 * 1024ULL;
    uint64_t d4 = e0 * a4 + e1 * a3 + a2 * a2 + t14 * 15632ULL + t13 * 1024ULL;
    uint64_t d5 = e0 * a5 + e1 * a4 + e2 * a3 + t15 * 15632ULL + t14 * 1024ULL;
    uint64_t d6 = e0 * a6 + e1 * a5 + e2 * a4 + a3 * a3 + t16 * 15632ULL + t15 * 1024ULL;
    uint64_t d7 = e0 * a7 + e1 * a6 + e2 * a5 + e3 * a4 + t17 * 15632ULL + t16 * 1024ULL;
    uint64_t d8 = e0 * a8 + e1 * a7 + e2 * a6 + e3 * a5 + a4 * a4 + t18 * 15632ULL + t17 * 1024ULL;
    uint64_t d9 = e0 * a9 + e1 * a8 + e2 * a7 + e3 * a6 + e4 * a5 + t19 * 15632ULL + t18 * 1024ULL;

    return fe_carry_weak(d0, d1, d2, d3, d4, d5, d6, d7, d8, d9);
}

static Fe fe_sq_n(Fe x, int n) {
    for (int i = 0; i < n; i++) {
        x = fe_sq(x);
    }
    return x;
}

static Fe fe_inv(Fe a) {
    Fe x2 = fe_mul(fe_sq(a), a);
    Fe x3 = fe_mul(fe_sq(x2), a);
    Fe x6 = fe_mul(fe_sq_n(x3, 3), x3);
    Fe x9 = fe_mul(fe_sq_n(x6, 3), x3);
    Fe x11 = fe_mul(fe_sq_n(x9, 2), x2);
    Fe x22 = fe_mul(fe_sq_n(x11, 11), x11);
    Fe x44 = fe_mul(fe_sq_n(x22, 22), x22);
    Fe x88 = fe_mul(fe_sq_n(x44, 44), x44);
    Fe x176 = fe_mul(fe_sq_n(x88, 88), x88);
    Fe x220 = fe_mul(fe_sq_n(x176, 44), x44);
    Fe x223 = fe_mul(fe_sq_n(x220, 3), x3);
    Fe t1 = fe_mul(fe_sq_n(x223, 23), x22);
    Fe t2 = fe_mul(fe_sq_n(t1, 5), a);
    Fe t3 = fe_mul(fe_sq_n(t2, 3), x2);
    return fe_mul(fe_sq_n(t3, 2), a);
}

static U32x8 fe_to_u32x8(Fe a) {
    Fe c = fe_normalize(a);
    U32x8 r;
    r.w0 = (uint32_t)((c.l0 | (c.l1 << 26)) & M32);
    r.w1 = (uint32_t)(((c.l1 >> 6) | (c.l2 << 20)) & M32);
    r.w2 = (uint32_t)(((c.l2 >> 12) | (c.l3 << 14)) & M32);
    r.w3 = (uint32_t)(((c.l3 >> 18) | (c.l4 << 8)) & M32);
    r.w4 = (uint32_t)(((c.l4 >> 24) | (c.l5 << 2) | (c.l6 << 28)) & M32);
    r.w5 = (uint32_t)(((c.l6 >> 4) | (c.l7 << 22)) & M32);
    r.w6 = (uint32_t)(((c.l7 >> 10) | (c.l8 << 16)) & M32);
    r.w7 = (uint32_t)(((c.l8 >> 16) | (c.l9 << 10)) & M32);
    return r;
}

static uint64_t fnv64_u32x8(uint64_t h, U32x8 u) {
    h = fnv64_u32(h, u.w0);
    h = fnv64_u32(h, u.w1);
    h = fnv64_u32(h, u.w2);
    h = fnv64_u32(h, u.w3);
    h = fnv64_u32(h, u.w4);
    h = fnv64_u32(h, u.w5);
    h = fnv64_u32(h, u.w6);
    h = fnv64_u32(h, u.w7);
    return h;
}

static Jac jac_inf(void) {
    Jac p = {fe_const(0), fe_const(1), fe_const(0)};
    return p;
}

static Jac jac_g(void) {
    Fe gx = {49813400ULL, 10507973ULL, 42833311ULL, 57456440ULL, 50502652ULL,
             60932801ULL, 33958236ULL, 49197398ULL, 41875932ULL, 1994649ULL};
    Fe gy = {51434680ULL, 32777214ULL, 21076420ULL, 19044885ULL, 16586676ULL,
             58999338ULL, 38780864ULL, 51484022ULL, 41363107ULL, 1183414ULL};
    Jac g = {gx, gy, fe_const(1)};
    return g;
}

static inline Jac jac_select(uint64_t bit, Jac p, Jac q) {
    Jac out = {fe_select(bit, p.x, q.x), fe_select(bit, p.y, q.y), fe_select(bit, p.z, q.z)};
    return out;
}

static Jac jac_dbl(Jac p) {
    Fe a = fe_sq(p.x);
    Fe b = fe_sq(p.y);
    Fe c = fe_sq(b);
    Fe t = fe_sq(fe_add(p.x, b));
    Fe d1 = fe_sub(fe_sub(t, a), c);
    Fe d = fe_add(d1, d1);
    Fe e = fe_add(fe_add(a, a), a);
    Fe f = fe_sq(e);
    Fe x3 = fe_sub(f, fe_add(d, d));
    Fe c2 = fe_add(c, c);
    Fe c4 = fe_add(c2, c2);
    Fe c8 = fe_add(c4, c4);
    Fe y3 = fe_sub(fe_mul(e, fe_sub(d, x3)), c8);
    Fe z3 = fe_mul(fe_add(p.y, p.y), p.z);
    Jac out = {x3, y3, z3};
    return out;
}

static Jac jac_add(Jac p1, Jac p2) {
    Fe z1z1 = fe_sq(p1.z);
    Fe z2z2 = fe_sq(p2.z);
    Fe u1 = fe_mul(p1.x, z2z2);
    Fe u2 = fe_mul(p2.x, z1z1);
    Fe s1 = fe_mul(fe_mul(p1.y, p2.z), z2z2);
    Fe s2 = fe_mul(fe_mul(p2.y, p1.z), z1z1);
    Fe h = fe_sub(u2, u1);
    Fe h2 = fe_add(h, h);
    Fe i = fe_sq(h2);
    Fe j = fe_mul(h, i);
    Fe ds = fe_sub(s2, s1);
    Fe r = fe_add(ds, ds);
    Fe v = fe_mul(u1, i);
    Fe x3 = fe_sub(fe_sub(fe_sq(r), j), fe_add(v, v));
    Fe s1j = fe_mul(s1, j);
    Fe y3 = fe_sub(fe_mul(r, fe_sub(v, x3)), fe_add(s1j, s1j));
    Fe zsum = fe_sq(fe_add(p1.z, p2.z));
    Fe z3 = fe_mul(fe_sub(fe_sub(zsum, z1z1), z2z2), h);
    Jac sum = {x3, y3, z3};
    uint64_t z1z = fe_is_zero(p1.z);
    uint64_t z2z = fe_is_zero(p2.z);
    Jac r1 = jac_select(z2z, sum, p1);
    return jac_select(z1z, r1, p2);
}

static Jac jac_to_affine(Jac p) {
    Fe zi = fe_inv(p.z);
    Fe zi2 = fe_sq(zi);
    Fe zi3 = fe_mul(zi2, zi);
    Jac out = {fe_normalize(fe_mul(p.x, zi2)), fe_normalize(fe_mul(p.y, zi3)), fe_const(1)};
    return out;
}

static int is_on_curve(Fe x, Fe y) {
    Fe lhs = fe_sq(y);
    Fe rhs = fe_add(fe_mul(fe_sq(x), x), fe_const(7));
    return fe_eq(lhs, rhs);
}

static inline uint64_t scalar_bit(U32x8 k, int idx) {
    int wi = idx >> 5;
    int bi = idx & 31;
    uint32_t w = (wi == 0) ? k.w0
               : (wi == 1) ? k.w1
               : (wi == 2) ? k.w2
               : (wi == 3) ? k.w3
               : (wi == 4) ? k.w4
               : (wi == 5) ? k.w5
               : (wi == 6) ? k.w6
                           : k.w7;
    return (uint64_t)((w >> bi) & 1u);
}

static Jac ec_mul_ladder(Jac base, U32x8 k) {
    Jac r0 = jac_inf();
    Jac r1 = base;
    for (int i = 255; i >= 0; i--) {
        uint64_t bit = scalar_bit(k, i);
        Jac s0 = jac_select(bit, r0, r1);
        Jac s1 = jac_select(bit, r1, r0);
        Jac n1 = jac_add(s0, s1);
        Jac n0 = jac_dbl(s0);
        r0 = jac_select(bit, n0, n1);
        r1 = jac_select(bit, n1, n0);
    }
    return r0;
}

static int u32x8_eq(U32x8 a, U32x8 b) {
    return a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3 && a.w4 == b.w4 &&
           a.w5 == b.w5 && a.w6 == b.w6 && a.w7 == b.w7;
}

static int verify_vectors(void) {
    Jac g = jac_g();
    Fe p_raw = {P0, P1, M26, M26, M26, M26, M26, M26, M26, M22};
    int fe_ok = fe_eq(fe_normalize(p_raw), fe_const(0)) &&
                fe_eq(fe_mul(fe_const(7), fe_inv(fe_const(7))), fe_const(1));

    U32x8 k2 = {2u, 0u, 0u, 0u, 0u, 0u, 0u, 0u};
    Jac p2 = jac_to_affine(ec_mul_ladder(g, k2));
    U32x8 exp2x = {0x5c709ee5u, 0xabac09b9u, 0x8cef3ca7u, 0x5c778e4bu,
                   0x95c07cd8u, 0x3045406eu, 0x41ed7d6du, 0xc6047f94u};
    int ok2 = u32x8_eq(fe_to_u32x8(p2.x), exp2x) && is_on_curve(p2.x, p2.y);

    Jac p3a = jac_to_affine(jac_add(g, p2));
    U32x8 k3 = {3u, 0u, 0u, 0u, 0u, 0u, 0u, 0u};
    Jac p3b = jac_to_affine(ec_mul_ladder(g, k3));
    U32x8 exp3x = {0xbce036f9u, 0x8601f113u, 0x836f99b0u, 0xb531c845u,
                   0xf89d5229u, 0x49344f85u, 0x9258c310u, 0xf9308a01u};
    int ok3 = u32x8_eq(fe_to_u32x8(p3a.x), exp3x) && fe_eq(p3a.x, p3b.x) && fe_eq(p3a.y, p3b.y);

    U32x8 kf = {0xddeeff01u, 0x99aabbccu, 0x55667788u, 0x11223344u,
                0x89abcdefu, 0x01234567u, 0xcafebabeu, 0xdeadbeefu};
    Jac pf = jac_to_affine(ec_mul_ladder(g, kf));
    U32x8 expfx = {0x6b56b2cbu, 0x1cbdaa55u, 0x756296c4u, 0xd02eb632u,
                   0x414854cdu, 0xb5a77477u, 0xa8ea2ab9u, 0x1abf4368u};
    int okf = u32x8_eq(fe_to_u32x8(pf.x), expfx) && is_on_curve(pf.x, pf.y);

    return (fe_ok && ok2 && ok3 && okf) ? 1 : 0;
}

static U32x8 next_scalar(U32x8 k, U32x8 ax, U32x8 ay, uint32_t step) {
    U32x8 out;
    out.w0 = ((k.w0 * 1664525u + 1013904223u) ^ ax.w0 ^ step) | 1u;
    out.w1 = (k.w1 * 1664525u + 1013904223u) ^ ax.w1 ^ ay.w0;
    out.w2 = (k.w2 * 1664525u + 1013904223u) ^ ax.w2 ^ ay.w1;
    out.w3 = (k.w3 * 1664525u + 1013904223u) ^ ax.w3 ^ ay.w2;
    out.w4 = (k.w4 * 1664525u + 1013904223u) ^ ax.w4 ^ ay.w3;
    out.w5 = (k.w5 * 1664525u + 1013904223u) ^ ax.w5 ^ ay.w4;
    out.w6 = (k.w6 * 1664525u + 1013904223u) ^ ax.w6 ^ ay.w5;
    out.w7 = (((k.w7 * 1664525u + 1013904223u) ^ ax.w7 ^ ay.w6) & 0x3FFFFFFFu) | 0x40000000u;
    return out;
}

static void u32x8_to_hex(U32x8 u, char out[65]) {
    static const char HEX[] = "0123456789abcdef";
    uint32_t ws[8] = {u.w7, u.w6, u.w5, u.w4, u.w3, u.w2, u.w1, u.w0};
    for (int i = 0; i < 8; i++) {
        uint32_t v = ws[i];
        for (int k = 0; k < 8; k++) {
            out[i * 8 + k] = HEX[(v >> ((7 - k) * 4)) & 0xFu];
        }
    }
    out[64] = '\0';
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        acc = acc * 10 + (*p - '0');
        if (acc > 1000000) return def_val;
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_muls = scale * 32;
    int vec_pass = verify_vectors();

    Jac cur = jac_g();
    U32x8 k = {0x9e3779b9u, 0x7f4a7c15u, 0xf39cc060u, 0x5cedc834u,
               0x1082276bu, 0xf3a27251u, 0xf86c6a11u, 0x50c1d357u};
    uint64_t ck = FNV64_OFFSET;
    int on_curve = 0;
    U32x8 fx = {0, 0, 0, 0, 0, 0, 0, 0};
    U32x8 fy = {0, 0, 0, 0, 0, 0, 0, 0};

    for (int i = 0; i < num_muls; i++) {
        Jac q = jac_to_affine(ec_mul_ladder(cur, k));
        if (is_on_curve(q.x, q.y)) {
            on_curve++;
        }
        fx = fe_to_u32x8(q.x);
        fy = fe_to_u32x8(q.y);
        ck = fnv64_u32x8(fnv64_u32x8(ck, fx), fy);
        k = next_scalar(k, fx, fy, (uint32_t)(i + 1));
        cur = q;
    }

    char hex_x[65], hex_y[65];
    u32x8_to_hex(fx, hex_x);
    u32x8_to_hex(fy, hex_y);

    printf("secp256k1_ec scale=%d muls=%d bits=256 limbs=10x26\n", scale, num_muls);
    printf("result vec_pass=%d on_curve=%d final_x=%s final_y=%s fnv64=%016llx\n",
           vec_pass, on_curve, hex_x, hex_y, (unsigned long long)ck);
    return (vec_pass == 1 && on_curve == num_muls) ? 0 : 1;
}
