/* Deterministic RFC 8032 Ed448-Goldilocks & RFC 7748 X448 Benchmark.
 * p = 2^448 - 2^224 - 1, 8x56-bit Karatsuba field arithmetic (8x28-bit split),
 * constant-time X448 Montgomery ladder, projective Ed448 Montgomery ladder,
 * RFC 7748 / RFC 8032 KAT verification, and FNV-1a 64-bit checksum.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define M56 ((int64_t)72057594037927935LL)
#define M28 ((int64_t)268435455LL)
#define M32 ((int64_t)4294967295LL)
#define A24 ((int64_t)39081LL)

typedef struct {
    int64_t l0, l1, l2, l3, l4, l5, l6, l7;
} Fe;

typedef struct {
    Fe x, y, z;
} EdPt;

typedef struct {
    Fe x, y;
} AffPt;

typedef struct {
    int64_t hi, lo;
} U64;

static inline int64_t m56(int64_t x) { return x & M56; }
static inline int64_t m28(int64_t x) { return x & M28; }
static inline int64_t m32(int64_t x) { return x & M32; }

static inline Fe fe8(int64_t l0, int64_t l1, int64_t l2, int64_t l3,
                     int64_t l4, int64_t l5, int64_t l6, int64_t l7) {
    Fe r = {l0, l1, l2, l3, l4, l5, l6, l7};
    return r;
}

static inline Fe fe_zero(void) { return fe8(0, 0, 0, 0, 0, 0, 0, 0); }
static inline Fe fe_one(void) { return fe8(1, 0, 0, 0, 0, 0, 0, 0); }

static inline int64_t ct_sel(int64_t a, int64_t b, int64_t mask) {
    return a ^ ((a ^ b) & mask);
}

static inline Fe fe_select(Fe a, Fe b, int64_t sel) {
    int64_t mk = -sel;
    return fe8(
        ct_sel(a.l0, b.l0, mk), ct_sel(a.l1, b.l1, mk),
        ct_sel(a.l2, b.l2, mk), ct_sel(a.l3, b.l3, mk),
        ct_sel(a.l4, b.l4, mk), ct_sel(a.l5, b.l5, mk),
        ct_sel(a.l6, b.l6, mk), ct_sel(a.l7, b.l7, mk));
}

static inline EdPt ed_select(EdPt a, EdPt b, int64_t sel) {
    EdPt r = {
        fe_select(a.x, b.x, sel),
        fe_select(a.y, b.y, sel),
        fe_select(a.z, b.z, sel)
    };
    return r;
}

static Fe fe_carry8(int64_t r0, int64_t r1, int64_t r2, int64_t r3,
                    int64_t r4, int64_t r5, int64_t r6, int64_t r7) {
    int64_t t1 = r1 + (r0 >> 56);
    int64_t t2 = r2 + (t1 >> 56);
    int64_t t3 = r3 + (t2 >> 56);
    int64_t t4 = r4 + (t3 >> 56);
    int64_t t5 = r5 + (t4 >> 56);
    int64_t t6 = r6 + (t5 >> 56);
    int64_t t7 = r7 + (t6 >> 56);
    int64_t c1 = t7 >> 56;
    int64_t u0 = m56(r0) + c1;
    int64_t u1 = m56(t1) + (u0 >> 56);
    int64_t u2 = m56(t2) + (u1 >> 56);
    int64_t u3 = m56(t3) + (u2 >> 56);
    int64_t u4 = m56(t4) + c1 + (u3 >> 56);
    int64_t u5 = m56(t5) + (u4 >> 56);
    int64_t u6 = m56(t6) + (u5 >> 56);
    int64_t u7 = m56(t7) + (u6 >> 56);
    int64_t c2 = u7 >> 56;
    int64_t v0 = m56(u0) + c2;
    int64_t v1 = m56(u1) + (v0 >> 56);
    int64_t v2 = m56(u2) + (v1 >> 56);
    int64_t v3 = m56(u3) + (v2 >> 56);
    int64_t v4 = m56(u4) + c2 + (v3 >> 56);
    int64_t v5 = m56(u5) + (v4 >> 56);
    int64_t v6 = m56(u6) + (v5 >> 56);
    int64_t v7 = m56(u7) + (v6 >> 56);
    return fe8(m56(v0), m56(v1), m56(v2), m56(v3), m56(v4), m56(v5), m56(v6), m56(v7));
}

static Fe fe_canon(Fe a) {
    int64_t g0 = a.l0 + 1;
    int64_t g1 = a.l1 + (g0 >> 56);
    int64_t g2 = a.l2 + (g1 >> 56);
    int64_t g3 = a.l3 + (g2 >> 56);
    int64_t g4 = a.l4 + 1 + (g3 >> 56);
    int64_t g5 = a.l5 + (g4 >> 56);
    int64_t g6 = a.l6 + (g5 >> 56);
    int64_t g7 = a.l7 + (g6 >> 56);
    int64_t ge = g7 >> 56;
    Fe g = fe8(m56(g0), m56(g1), m56(g2), m56(g3), m56(g4), m56(g5), m56(g6), m56(g7));
    return fe_select(a, g, ge);
}

static int fe_eq(Fe a, Fe b) {
    Fe x = fe_canon(a);
    Fe y = fe_canon(b);
    return x.l0 == y.l0 && x.l1 == y.l1 && x.l2 == y.l2 && x.l3 == y.l3 &&
           x.l4 == y.l4 && x.l5 == y.l5 && x.l6 == y.l6 && x.l7 == y.l7;
}

static Fe fe_add(Fe a, Fe b) {
    return fe_carry8(a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3,
                     a.l4 + b.l4, a.l5 + b.l5, a.l6 + b.l6, a.l7 + b.l7);
}

static Fe fe_sub(Fe a, Fe b) {
    int64_t p2 = M56 * 2;
    return fe_carry8(
        a.l0 + p2 - b.l0, a.l1 + p2 - b.l1, a.l2 + p2 - b.l2, a.l3 + p2 - b.l3,
        a.l4 + p2 - 2 - b.l4, a.l5 + p2 - b.l5, a.l6 + p2 - b.l6, a.l7 + p2 - b.l7);
}

/* 4x56-bit * 4x56-bit -> 8x56-bit product via exact 8x28-bit split (all values >= 0, < 2^61). */
static Fe mul4(int64_t x0, int64_t x1, int64_t x2, int64_t x3,
               int64_t y0, int64_t y1, int64_t y2, int64_t y3) {
    int64_t a0 = m28(x0), a1 = x0 >> 28, a2 = m28(x1), a3 = x1 >> 28;
    int64_t a4 = m28(x2), a5 = x2 >> 28, a6 = m28(x3), a7 = x3 >> 28;
    int64_t b0 = m28(y0), b1 = y0 >> 28, b2 = m28(y1), b3 = y1 >> 28;
    int64_t b4 = m28(y2), b5 = y2 >> 28, b6 = m28(y3), b7 = y3 >> 28;
    int64_t c0 = a0 * b0;
    int64_t c1 = a0 * b1 + a1 * b0 + (c0 >> 28);
    int64_t c2 = a0 * b2 + a1 * b1 + a2 * b0 + (c1 >> 28);
    int64_t c3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + (c2 >> 28);
    int64_t c4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + (c3 >> 28);
    int64_t c5 = a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0 + (c4 >> 28);
    int64_t c6 = a0 * b6 + a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1 + a6 * b0 + (c5 >> 28);
    int64_t c7 = a0 * b7 + a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2 + a6 * b1 + a7 * b0 + (c6 >> 28);
    int64_t c8 = a1 * b7 + a2 * b6 + a3 * b5 + a4 * b4 + a5 * b3 + a6 * b2 + a7 * b1 + (c7 >> 28);
    int64_t c9 = a2 * b7 + a3 * b6 + a4 * b5 + a5 * b4 + a6 * b3 + a7 * b2 + (c8 >> 28);
    int64_t c10 = a3 * b7 + a4 * b6 + a5 * b5 + a6 * b4 + a7 * b3 + (c9 >> 28);
    int64_t c11 = a4 * b7 + a5 * b6 + a6 * b5 + a7 * b4 + (c10 >> 28);
    int64_t c12 = a5 * b7 + a6 * b6 + a7 * b5 + (c11 >> 28);
    int64_t c13 = a6 * b7 + a7 * b6 + (c12 >> 28);
    int64_t c14 = a7 * b7 + (c13 >> 28);
    return fe8(
        m28(c0) + (m28(c1) << 28), m28(c2) + (m28(c3) << 28),
        m28(c4) + (m28(c5) << 28), m28(c6) + (m28(c7) << 28),
        m28(c8) + (m28(c9) << 28), m28(c10) + (m28(c11) << 28),
        m28(c12) + (m28(c13) << 28), m28(c14) + ((c14 >> 28) << 28));
}

/* 8-limb Goldilocks Karatsuba multiplication mod p = phi^2 - phi - 1 (phi = 2^224):
 * A*B = (L0 + L1 + H2 - H0) + phi*(H1 + L2 - L0 + H2) + 2p. */
static Fe fe_mul(Fe a, Fe b) {
    Fe p0 = mul4(a.l0, a.l1, a.l2, a.l3, b.l0, b.l1, b.l2, b.l3);
    Fe p1 = mul4(a.l4, a.l5, a.l6, a.l7, b.l4, b.l5, b.l6, b.l7);
    Fe p2 = mul4(a.l0 + a.l4, a.l1 + a.l5, a.l2 + a.l6, a.l3 + a.l7,
                 b.l0 + b.l4, b.l1 + b.l5, b.l2 + b.l6, b.l3 + b.l7);
    int64_t p2m = M56 * 2;
    return fe_carry8(
        p0.l0 + p1.l0 + p2.l4 + p2m - p0.l4,
        p0.l1 + p1.l1 + p2.l5 + p2m - p0.l5,
        p0.l2 + p1.l2 + p2.l6 + p2m - p0.l6,
        p0.l3 + p1.l3 + p2.l7 + p2m - p0.l7,
        p1.l4 + p2.l0 + p2.l4 + p2m - 2 - p0.l0,
        p1.l5 + p2.l1 + p2.l5 + p2m - p0.l1,
        p1.l6 + p2.l2 + p2.l6 + p2m - p0.l2,
        p1.l7 + p2.l3 + p2.l7 + p2m - p0.l3);
}

static Fe fe_sqr(Fe a) { return fe_mul(a, a); }

static Fe fe_mul_a24(Fe a) {
    int64_t q0 = m28(a.l0) * A24, h0 = (a.l0 >> 28) * A24;
    int64_t r0 = q0 + (m28(h0) << 28);
    int64_t q1 = m28(a.l1) * A24, h1 = (a.l1 >> 28) * A24;
    int64_t r1 = q1 + (m28(h1) << 28) + (h0 >> 28) + (r0 >> 56);
    int64_t q2 = m28(a.l2) * A24, h2 = (a.l2 >> 28) * A24;
    int64_t r2 = q2 + (m28(h2) << 28) + (h1 >> 28) + (r1 >> 56);
    int64_t q3 = m28(a.l3) * A24, h3 = (a.l3 >> 28) * A24;
    int64_t r3 = q3 + (m28(h3) << 28) + (h2 >> 28) + (r2 >> 56);
    int64_t q4 = m28(a.l4) * A24, h4 = (a.l4 >> 28) * A24;
    int64_t r4 = q4 + (m28(h4) << 28) + (h3 >> 28) + (r3 >> 56);
    int64_t q5 = m28(a.l5) * A24, h5 = (a.l5 >> 28) * A24;
    int64_t r5 = q5 + (m28(h5) << 28) + (h4 >> 28) + (r4 >> 56);
    int64_t q6 = m28(a.l6) * A24, h6 = (a.l6 >> 28) * A24;
    int64_t r6 = q6 + (m28(h6) << 28) + (h5 >> 28) + (r5 >> 56);
    int64_t q7 = m28(a.l7) * A24, h7 = (a.l7 >> 28) * A24;
    int64_t r7 = q7 + (m28(h7) << 28) + (h6 >> 28) + (r6 >> 56);
    int64_t c = (h7 >> 28) + (r7 >> 56);
    return fe_carry8(m56(r0) + c, m56(r1), m56(r2), m56(r3),
                     m56(r4) + c, m56(r5), m56(r6), m56(r7));
}

static Fe fe_sqn(Fe a, int n) {
    Fe x = a;
    for (int i = 0; i < n; i++) x = fe_sqr(x);
    return x;
}

/* Optimal Goldilocks addition chain for a^(p-2) (447 squarings + 12 multiplications). */
static Fe fe_inv(Fe a) {
    Fe a2 = fe_sqr(a);
    Fe a3 = fe_mul(a2, a);
    Fe t3 = fe_mul(fe_sqr(a3), a);
    Fe t6 = fe_mul(fe_sqn(t3, 3), t3);
    Fe t12 = fe_mul(fe_sqn(t6, 6), t6);
    Fe t24 = fe_mul(fe_sqn(t12, 12), t12);
    Fe t27 = fe_mul(fe_sqn(t24, 3), t3);
    Fe t54 = fe_mul(fe_sqn(t27, 27), t27);
    Fe t108 = fe_mul(fe_sqn(t54, 54), t54);
    Fe t111 = fe_mul(fe_sqn(t108, 3), t3);
    Fe t222 = fe_mul(fe_sqn(t111, 111), t111);
    Fe t223 = fe_mul(fe_sqr(t222), a);
    Fe r = fe_mul(fe_sqn(t223, 223), t222);
    return fe_mul(fe_sqn(r, 2), a);
}

static int64_t load56(const uint8_t *b, int off) {
    return (int64_t)b[off] | ((int64_t)b[off + 1] << 8) | ((int64_t)b[off + 2] << 16) |
           ((int64_t)b[off + 3] << 24) | ((int64_t)b[off + 4] << 32) |
           ((int64_t)b[off + 5] << 40) | ((int64_t)b[off + 6] << 48);
}

static Fe fe_from_le(const uint8_t b[56]) {
    return fe8(load56(b, 0), load56(b, 7), load56(b, 14), load56(b, 21),
               load56(b, 28), load56(b, 35), load56(b, 42), load56(b, 49));
}

static void store56(uint8_t *b, int off, int64_t v) {
    for (int i = 0; i < 7; i++) b[off + i] = (uint8_t)((v >> (i * 8)) & 255);
}

static void fe_to_le(Fe a, uint8_t out[56]) {
    Fe c = fe_canon(a);
    store56(out, 0, c.l0);  store56(out, 7, c.l1);
    store56(out, 14, c.l2); store56(out, 21, c.l3);
    store56(out, 28, c.l4); store56(out, 35, c.l5);
    store56(out, 42, c.l6); store56(out, 49, c.l7);
}

static void clamp_scalar(const uint8_t in[56], uint8_t out[56]) {
    memcpy(out, in, 56);
    out[0] &= 252;
    out[55] |= 128;
}

static inline int64_t scalar_bit(const uint8_t k[56], int t) {
    return (int64_t)((k[t >> 3] >> (t & 7)) & 1);
}

/* RFC 7748 X448 constant-time Montgomery ladder. */
static void x448_mul(const uint8_t k_in[56], const uint8_t u_in[56], uint8_t out[56]) {
    uint8_t k[56];
    clamp_scalar(k_in, k);
    Fe x1 = fe_from_le(u_in);
    Fe x2 = fe_one(), z2 = fe_zero();
    Fe x3 = x1, z3 = fe_one();
    int64_t swap = 0;
    for (int t = 447; t >= 0; t--) {
        int64_t kt = scalar_bit(k, t);
        int64_t sw = swap ^ kt;
        Fe tx = fe_select(x2, x3, sw);
        Fe tz = fe_select(z2, z3, sw);
        x3 = fe_select(x3, x2, sw);
        z3 = fe_select(z3, z2, sw);
        x2 = tx;
        z2 = tz;
        swap = kt;
        Fe a = fe_add(x2, z2);
        Fe aa = fe_sqr(a);
        Fe b = fe_sub(x2, z2);
        Fe bb = fe_sqr(b);
        Fe e = fe_sub(aa, bb);
        Fe c = fe_add(x3, z3);
        Fe d = fe_sub(x3, z3);
        Fe da = fe_mul(d, a);
        Fe cb = fe_mul(c, b);
        x3 = fe_sqr(fe_add(da, cb));
        z3 = fe_mul(x1, fe_sqr(fe_sub(da, cb)));
        x2 = fe_mul(aa, bb);
        z2 = fe_mul(e, fe_add(aa, fe_mul_a24(e)));
    }
    Fe rx = fe_select(x2, x3, swap);
    Fe rz = fe_select(z2, z3, swap);
    fe_to_le(fe_mul(rx, fe_inv(rz)), out);
}

/* RFC 8032 Section 5.2.4 Ed448 complete projective Edwards addition & doubling. */
static EdPt ed_add(EdPt p, EdPt q) {
    Fe a = fe_mul(p.z, q.z);
    Fe b = fe_sqr(a);
    Fe c = fe_mul(p.x, q.x);
    Fe d = fe_mul(p.y, q.y);
    Fe e = fe_sub(fe_zero(), fe_mul_a24(fe_mul(c, d)));
    Fe f = fe_sub(b, e);
    Fe g = fe_add(b, e);
    Fe h = fe_mul(fe_add(p.x, p.y), fe_add(q.x, q.y));
    EdPt r = {
        fe_mul(fe_mul(a, f), fe_sub(fe_sub(h, c), d)),
        fe_mul(fe_mul(a, g), fe_sub(d, c)),
        fe_mul(f, g)
    };
    return r;
}

static EdPt ed_dbl(EdPt p) {
    Fe b = fe_sqr(fe_add(p.x, p.y));
    Fe c = fe_sqr(p.x);
    Fe d = fe_sqr(p.y);
    Fe e = fe_add(c, d);
    Fe h = fe_sqr(p.z);
    Fe j = fe_sub(e, fe_add(h, h));
    EdPt r = {fe_mul(fe_sub(b, e), j), fe_mul(e, fe_sub(c, d)), fe_mul(e, j)};
    return r;
}

static EdPt ed_mul_ladder(const uint8_t k[56], EdPt p) {
    EdPt r0 = {fe_zero(), fe_one(), fe_one()};
    EdPt r1 = p;
    for (int t = 447; t >= 0; t--) {
        int64_t b = scalar_bit(k, t);
        EdPt s = ed_add(r0, r1);
        EdPt d0 = ed_dbl(r0);
        EdPt d1 = ed_dbl(r1);
        r0 = ed_select(d0, s, b);
        r1 = ed_select(s, d1, b);
    }
    return r0;
}

static AffPt ed_to_aff(EdPt p) {
    Fe zi = fe_inv(p.z);
    AffPt r = {fe_canon(fe_mul(p.x, zi)), fe_canon(fe_mul(p.y, zi))};
    return r;
}

static int ed_on_curve(AffPt p) {
    Fe x2 = fe_sqr(p.x);
    Fe y2 = fe_sqr(p.y);
    Fe lhs = fe_add(x2, y2);
    Fe rhs = fe_sub(fe_one(), fe_mul_a24(fe_mul(x2, y2)));
    return fe_eq(lhs, rhs);
}

static EdPt ed_base_pt(void) {
    Fe bx = fe8(10880955091566686LL, 36276784145337894LL, 69571282115576635LL,
                46113124210880026LL, 4247859732800292LL, 15440021224255559LL,
                66747077793030847LL, 22264495316135181LL);
    Fe by = fe8(2385235625966100LL, 5396741696826776LL, 8134720567442877LL,
                1584133578609663LL, 46047824121994270LL, 56121598560924524LL,
                10283140089599689LL, 29624444337960636LL);
    EdPt r = {bx, by, fe_one()};
    return r;
}

static void from_hex(const char *s, uint8_t *out, int n) {
    for (int i = 0; i < n; i++) {
        int b0 = (unsigned char)s[i * 2];
        int b1 = (unsigned char)s[i * 2 + 1];
        int v0 = b0 >= 'a' ? b0 - 87 : b0 - 48;
        int v1 = b1 >= 'a' ? b1 - 87 : b1 - 48;
        out[i] = (uint8_t)((v0 << 4) | v1);
    }
}

static U64 fnv64_bytes(U64 h, const uint8_t *bs, int n) {
    for (int i = 0; i < n; i++) {
        int64_t xlo = m32(h.lo) ^ (int64_t)bs[i];
        int64_t p = xlo * 435;
        h.hi = m32(m32(h.hi) * 435 + (p >> 32) + (xlo & 16777215) * 256);
        h.lo = m32(p);
    }
    return h;
}

static void derive_scalar(const uint8_t su[56], const uint8_t sx[56], int idx, int tag, uint8_t out[56]) {
    for (int i = 0; i < 56; i++) {
        int raw = (idx * 53 + tag * 97 + i * 29 + (int)su[i] * 7 + (int)sx[(i + 13) % 56] * 11 + 37) & 255;
        out[i] = (uint8_t)raw;
    }
    out[0] &= 252;
    out[55] |= 128;
}

static int run_kat(EdPt base_pt, uint8_t init_u[56], uint8_t init_x[56]) {
    uint8_t a_priv[56], b_priv[56], a_exp[56], b_exp[56], sh_exp[56], l_ord[56];
    uint8_t base_u[56], a_pub[56], b_pub[56], sh1[56], sh2[56];
    from_hex("9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28dd9c9baf5"
             "74a9419744897391006382a6f127ab1d9ac2d8c0a598726b", a_priv, 56);
    from_hex("9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c22c5d9bb"
             "c836647241d953d40c5b12da88120d53177f80e532c41fa0", a_exp, 56);
    from_hex("1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d6927c120"
             "bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d", b_priv, 56);
    from_hex("3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b43027d8b972"
             "fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609", b_exp, 56);
    from_hex("07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282bb60c0b56"
             "fd2464c335543936521c24403085d59a449a5037514a879d", sh_exp, 56);
    from_hex("f34458ab92c27823558fc58d72c26c219036d6ae49db4ec4e923ca7cffffffff"
             "ffffffffffffffffffffffffffffffffffffffffffffff3f", l_ord, 56);
    memset(base_u, 0, 56);
    base_u[0] = 5;
    x448_mul(a_priv, base_u, a_pub);
    x448_mul(b_priv, base_u, b_pub);
    x448_mul(a_priv, b_pub, sh1);
    x448_mul(b_priv, a_pub, sh2);
    AffPt b_aff = ed_to_aff(base_pt);
    AffPt lb = ed_to_aff(ed_mul_ladder(l_ord, base_pt));
    AffPt bad = {b_aff.x, fe8(b_aff.y.l0 ^ 1, b_aff.y.l1, b_aff.y.l2, b_aff.y.l3,
                              b_aff.y.l4, b_aff.y.l5, b_aff.y.l6, b_aff.y.l7)};
    int ok = memcmp(a_pub, a_exp, 56) == 0 && memcmp(b_pub, b_exp, 56) == 0 &&
             memcmp(sh1, sh_exp, 56) == 0 && memcmp(sh2, sh_exp, 56) == 0 &&
             ed_on_curve(b_aff) && !ed_on_curve(bad) &&
             fe_eq(lb.x, fe_zero()) && fe_eq(lb.y, fe_one());
    memcpy(init_u, sh1, 56);
    fe_to_le(b_aff.x, init_x);
    return ok ? 1 : 0;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        int d = (unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 100000) return def_val;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int num_ops = scale * 4;
    int checks = num_ops / 2;
    EdPt base_pt = ed_base_pt();
    uint8_t st_u[56], st_x[56], last_u[56];
    memset(last_u, 0, 56);
    int kat_pass = run_kat(base_pt, st_u, st_x);
    EdPt q_cur = base_pt;
    int on_curve_ok = 0, dh_ok = 0, tamper_rej = 0;
    U64 ck = {3421674724LL, 2216829733LL};
    for (int idx = 0; idx < num_ops; idx++) {
        uint8_t k1[56], k2[56], u1[56], u2[56], u_alt1[56], u_alt2[56];
        uint8_t p1x[56], sx[56], sy[56];
        derive_scalar(st_u, st_x, idx, 0, k1);
        derive_scalar(st_u, st_x, idx, 1, k2);
        x448_mul(k1, st_u, u1);
        x448_mul(k2, u1, u2);
        AffPt p1 = ed_to_aff(ed_mul_ladder(k1, q_cur));
        AffPt p2 = ed_to_aff(ed_mul_ladder(k2, base_pt));
        EdPt p1_ed = {p1.x, p1.y, fe_one()};
        EdPt p2_ed = {p2.x, p2.y, fe_one()};
        EdPt sum_ed = ed_add(p1_ed, p2_ed);
        AffPt p_sum = ed_to_aff(sum_ed);
        if (ed_on_curve(p1) && ed_on_curve(p2) && ed_on_curve(p_sum)) on_curve_ok++;
        if ((idx & 1) == 1) {
            x448_mul(k2, st_u, u_alt1);
            x448_mul(k1, u_alt1, u_alt2);
            if (memcmp(u2, u_alt2, 56) == 0) dh_ok++;
            AffPt bad = {p1.x, fe8(p1.y.l0 ^ 1, p1.y.l1, p1.y.l2, p1.y.l3,
                                   p1.y.l4, p1.y.l5, p1.y.l6, p1.y.l7)};
            if (!ed_on_curve(bad)) tamper_rej++;
        }
        fe_to_le(p1.x, p1x);
        fe_to_le(p_sum.x, sx);
        fe_to_le(p_sum.y, sy);
        ck = fnv64_bytes(ck, u2, 56);
        ck = fnv64_bytes(ck, p1x, 56);
        ck = fnv64_bytes(ck, sx, 56);
        ck = fnv64_bytes(ck, sy, 56);
        memcpy(st_u, u2, 56);
        memcpy(st_x, sx, 56);
        memcpy(last_u, u2, 56);
        EdPt nxt = {p_sum.x, p_sum.y, fe_one()};
        q_cur = nxt;
    }
    printf("crypto_ed448_goldilocks scale=%d ops=%d checks=%d kat_pass=%d\n",
           scale, num_ops, checks, kat_pass);
    printf("result on_curve=%d dh_ok=%d tamper_rej=%d last_u=", on_curve_ok, dh_ok, tamper_rej);
    for (int i = 0; i < 16; i++) printf("%02x", last_u[i]);
    printf(" fnv64=%08x%08x\n", (unsigned)ck.hi, (unsigned)ck.lo);
    return (kat_pass == 1 && on_curve_ok == num_ops && dh_ok == checks && tamper_rej == checks) ? 0 : 1;
}
