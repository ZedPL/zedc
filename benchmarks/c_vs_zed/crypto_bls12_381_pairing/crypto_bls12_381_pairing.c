/*
 * Deterministic BLS12-381 Optimal Ate Pairing Benchmark (C99).
 * 384-bit (13x30-bit) Montgomery F_p arithmetic, F_p2/F_p6/F_p12 extension tower,
 * homogeneous projective Miller loop, Hayashida-Hayasaka-Teruya final exponentiation,
 * deterministic pairing bilinearity verification, and 64-bit FNV-1a checksum.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define NL 13
#define BASE30 (1LL << 30)
#define MASK30 (BASE30 - 1LL)
#define P_INV 1073545213LL
#define UX_HI 3523280896ULL
#define UX_LO 65536ULL

typedef struct { int64_t l[NL]; } Fp;
typedef struct { Fp c0, c1; } Fp2;
typedef struct { Fp2 c0, c1, c2; } Fp6;
typedef struct { Fp6 c0, c1; } Fp12;
typedef struct { Fp x, y, z; } G1J;
typedef struct { Fp x, y; } G1A;
typedef struct { Fp2 x, y, z; } G2J;
typedef struct { Fp2 x, y; } G2A;
typedef struct { Fp2 g1, g2, g3, g4, g5; } Frob;
typedef struct { uint32_t hi, lo; } Fnv64;

static const Fp P_L = {{
    1073719979, 670826495, 356515835, 721420204, 821437470, 55215066, 288093811,
    316751073, 752313463, 517541166, 698659258, 982409209, 1704209
}};
static const Fp R1_L = {{
    13762350, 433586176, 880806596, 771804646, 37952644, 647988130, 1037009117,
    162803104, 636404332, 366579474, 78814996, 631230368, 89577
}};
static const Fp R2_L = {{
    84936463, 991495949, 20063290, 698069224, 889696110, 998370423, 565265903,
    172522420, 923418948, 98350283, 415856896, 940749668, 1010030
}};
static const Fp PM1_6_L = {{
    1073738183, 648675327, 775247188, 120236700, 136906245, 546073423, 942800488,
    947576698, 841213459, 802084743, 653314121, 1058519721, 284034
}};
static const Fp G1X_L = {{
    455263931, 753647659, 396472063, 360321022, 464279660, 954793052, 194009620,
    588506589, 739230568, 238108326, 960653654, 701261301, 1569235
}};
static const Fp G1Y_L = {{
    113633249, 849906853, 680046144, 254923048, 78900688, 744697008, 11493389,
    941978996, 182779125, 62247030, 253364707, 544795304, 570356
}};
static const Fp G2X0_L = {{
    18988472, 302078755, 6012669, 721471914, 600930059, 70095339, 61877061,
    515194512, 273794788, 345814804, 689070208, 750527426, 150178
}};
static const Fp G2X1_L = {{
    486812542, 380761109, 960877950, 322716804, 1062226227, 696708977, 190950237,
    875832904, 258300267, 243409053, 906484429, 404003943, 1302571
}};
static const Fp G2Y0_L = {{
    146286593, 105730584, 986327198, 246575886, 550579346, 174695749, 490370772,
    652911407, 890940925, 924543160, 555273372, 165453659, 845269
}};
static const Fp G2Y1_L = {{
    811563454, 715398527, 247585306, 230902231, 781822783, 306883932, 909832807,
    169845097, 194628414, 180399882, 214117069, 671853005, 394948
}};

static Fp fp_zero(void) { Fp r; memset(&r, 0, sizeof(r)); return r; }
static Fp fp_one(void) { return R1_L; }

static int fp_is_zero(Fp a) {
    int64_t x = 0;
    for (int i = 0; i < NL; i++) x |= a.l[i];
    return x == 0;
}

static int fp_eq(Fp a, Fp b) {
    for (int i = 0; i < NL; i++) if (a.l[i] != b.l[i]) return 0;
    return 1;
}

static Fp fp_cond_sub_p(Fp a, int64_t top) {
    Fp sub;
    int64_t borrow = 0;
    for (int i = 0; i < NL; i++) {
        int64_t d = a.l[i] - P_L.l[i] - borrow;
        if (d < 0) { sub.l[i] = d + BASE30; borrow = 1; }
        else { sub.l[i] = d; borrow = 0; }
    }
    return (top != 0 || borrow == 0) ? sub : a;
}

static Fp fp_add(Fp a, Fp b) {
    Fp s;
    int64_t c = 0;
    for (int i = 0; i < NL; i++) {
        int64_t v = a.l[i] + b.l[i] + c;
        s.l[i] = v & MASK30;
        c = v >> 30;
    }
    return fp_cond_sub_p(s, c);
}

static Fp fp_sub(Fp a, Fp b) {
    Fp d;
    int64_t borrow = 0;
    for (int i = 0; i < NL; i++) {
        int64_t v = a.l[i] - b.l[i] - borrow;
        if (v < 0) { d.l[i] = v + BASE30; borrow = 1; }
        else { d.l[i] = v; borrow = 0; }
    }
    if (borrow == 0) return d;
    int64_t c = 0;
    for (int i = 0; i < NL; i++) {
        int64_t v = d.l[i] + P_L.l[i] + c;
        d.l[i] = v & MASK30;
        c = v >> 30;
    }
    return d;
}

static Fp fp_neg(Fp a) { return fp_is_zero(a) ? a : fp_sub(P_L, a); }

static Fp fp_mul(Fp a, Fp b) {
    int64_t t[NL + 2];
    memset(t, 0, sizeof(t));
    for (int i = 0; i < NL; i++) {
        int64_t c = 0, ai = a.l[i];
        for (int j = 0; j < NL; j++) {
            int64_t v = t[j] + ai * b.l[j] + c;
            t[j] = v & MASK30;
            c = v >> 30;
        }
        int64_t v = t[NL] + c;
        t[NL] = v & MASK30;
        t[NL + 1] = v >> 30;
        int64_t m = (t[0] * P_INV) & MASK30;
        c = (t[0] + m * P_L.l[0]) >> 30;
        for (int j = 1; j < NL; j++) {
            int64_t u = t[j] + m * P_L.l[j] + c;
            t[j - 1] = u & MASK30;
            c = u >> 30;
        }
        int64_t u = t[NL] + c;
        t[NL - 1] = u & MASK30;
        t[NL] = t[NL + 1] + (u >> 30);
    }
    Fp out;
    for (int i = 0; i < NL; i++) out.l[i] = t[i];
    return fp_cond_sub_p(out, t[NL]);
}

static Fp fp_sqr(Fp a) { return fp_mul(a, a); }
static Fp fp_to_mont(Fp a) { return fp_mul(a, R2_L); }
static Fp fp_from_mont(Fp a) { Fp one = fp_zero(); one.l[0] = 1; return fp_mul(a, one); }

static Fp fp_inv(Fp a) {
    Fp exp = P_L;
    exp.l[0] -= 2;
    Fp res = fp_one();
    for (int i = 380; i >= 0; i--) {
        res = fp_sqr(res);
        if ((exp.l[i / 30] >> (i % 30)) & 1) res = fp_mul(res, a);
    }
    return res;
}

static Fp2 fp2_zero(void) { Fp2 r = {fp_zero(), fp_zero()}; return r; }
static Fp2 fp2_one(void) { Fp2 r = {fp_one(), fp_zero()}; return r; }
static int fp2_is_zero(Fp2 a) { return fp_is_zero(a.c0) && fp_is_zero(a.c1); }
static int fp2_eq(Fp2 a, Fp2 b) { return fp_eq(a.c0, b.c0) && fp_eq(a.c1, b.c1); }
static Fp2 fp2_add(Fp2 a, Fp2 b) { Fp2 r = {fp_add(a.c0, b.c0), fp_add(a.c1, b.c1)}; return r; }
static Fp2 fp2_sub(Fp2 a, Fp2 b) { Fp2 r = {fp_sub(a.c0, b.c0), fp_sub(a.c1, b.c1)}; return r; }
static Fp2 fp2_neg(Fp2 a) { Fp2 r = {fp_neg(a.c0), fp_neg(a.c1)}; return r; }
static Fp2 fp2_conj(Fp2 a) { Fp2 r = {a.c0, fp_neg(a.c1)}; return r; }
static Fp2 fp2_mul_xi(Fp2 a) { Fp2 r = {fp_sub(a.c0, a.c1), fp_add(a.c0, a.c1)}; return r; }
static Fp2 fp2_mul_fp(Fp2 a, Fp s) { Fp2 r = {fp_mul(a.c0, s), fp_mul(a.c1, s)}; return r; }

static Fp2 fp2_mul(Fp2 a, Fp2 b) {
    Fp v0 = fp_mul(a.c0, b.c0);
    Fp v1 = fp_mul(a.c1, b.c1);
    Fp t = fp_mul(fp_add(a.c0, a.c1), fp_add(b.c0, b.c1));
    Fp2 r = {fp_sub(v0, v1), fp_sub(fp_sub(t, v0), v1)};
    return r;
}

static Fp2 fp2_sqr(Fp2 a) {
    Fp ab = fp_mul(a.c0, a.c1);
    Fp c0 = fp_mul(fp_add(a.c0, a.c1), fp_sub(a.c0, a.c1));
    Fp2 r = {c0, fp_add(ab, ab)};
    return r;
}

static Fp2 fp2_inv(Fp2 a) {
    Fp n = fp_add(fp_sqr(a.c0), fp_sqr(a.c1));
    Fp ni = fp_inv(n);
    Fp2 r = {fp_mul(a.c0, ni), fp_neg(fp_mul(a.c1, ni))};
    return r;
}

static Fp2 fp2_pow_limbs(Fp2 a, Fp exp, int top_bit) {
    Fp2 res = fp2_one();
    for (int i = top_bit; i >= 0; i--) {
        res = fp2_sqr(res);
        if ((exp.l[i / 30] >> (i % 30)) & 1) res = fp2_mul(res, a);
    }
    return res;
}

static Frob init_frob(void) {
    Fp2 xi = {fp_one(), fp_one()};
    Fp2 g1 = fp2_pow_limbs(xi, PM1_6_L, 378);
    Fp2 g2 = fp2_sqr(g1);
    Fp2 g3 = fp2_mul(g2, g1);
    Fp2 g4 = fp2_sqr(g2);
    Fp2 g5 = fp2_mul(g4, g1);
    Frob fr = {g1, g2, g3, g4, g5};
    return fr;
}

static Fp6 fp6_zero(void) { Fp6 r = {fp2_zero(), fp2_zero(), fp2_zero()}; return r; }
static Fp6 fp6_one(void) { Fp6 r = {fp2_one(), fp2_zero(), fp2_zero()}; return r; }
static int fp6_eq(Fp6 a, Fp6 b) {
    return fp2_eq(a.c0, b.c0) && fp2_eq(a.c1, b.c1) && fp2_eq(a.c2, b.c2);
}
static Fp6 fp6_add(Fp6 a, Fp6 b) {
    Fp6 r = {fp2_add(a.c0, b.c0), fp2_add(a.c1, b.c1), fp2_add(a.c2, b.c2)};
    return r;
}
static Fp6 fp6_sub(Fp6 a, Fp6 b) {
    Fp6 r = {fp2_sub(a.c0, b.c0), fp2_sub(a.c1, b.c1), fp2_sub(a.c2, b.c2)};
    return r;
}
static Fp6 fp6_neg(Fp6 a) { Fp6 r = {fp2_neg(a.c0), fp2_neg(a.c1), fp2_neg(a.c2)}; return r; }
static Fp6 fp6_mul_v(Fp6 a) { Fp6 r = {fp2_mul_xi(a.c2), a.c0, a.c1}; return r; }

static Fp6 fp6_mul(Fp6 a, Fp6 b) {
    Fp2 t0 = fp2_mul(a.c0, b.c0);
    Fp2 t1 = fp2_mul(a.c1, b.c1);
    Fp2 t2 = fp2_mul(a.c2, b.c2);
    Fp2 m12 = fp2_mul(fp2_add(a.c1, a.c2), fp2_add(b.c1, b.c2));
    Fp2 m01 = fp2_mul(fp2_add(a.c0, a.c1), fp2_add(b.c0, b.c1));
    Fp2 m02 = fp2_mul(fp2_add(a.c0, a.c2), fp2_add(b.c0, b.c2));
    Fp2 c0 = fp2_add(t0, fp2_mul_xi(fp2_sub(fp2_sub(m12, t1), t2)));
    Fp2 c1 = fp2_add(fp2_sub(fp2_sub(m01, t0), t1), fp2_mul_xi(t2));
    Fp2 c2 = fp2_add(fp2_sub(fp2_sub(m02, t0), t2), t1);
    Fp6 r = {c0, c1, c2};
    return r;
}

static Fp6 fp6_inv(Fp6 a) {
    Fp2 t0 = fp2_sub(fp2_sqr(a.c0), fp2_mul_xi(fp2_mul(a.c1, a.c2)));
    Fp2 t1 = fp2_sub(fp2_mul_xi(fp2_sqr(a.c2)), fp2_mul(a.c0, a.c1));
    Fp2 t2 = fp2_sub(fp2_sqr(a.c1), fp2_mul(a.c0, a.c2));
    Fp2 d = fp2_add(fp2_mul(a.c0, t0), fp2_mul_xi(fp2_add(fp2_mul(a.c2, t1), fp2_mul(a.c1, t2))));
    Fp2 di = fp2_inv(d);
    Fp6 r = {fp2_mul(t0, di), fp2_mul(t1, di), fp2_mul(t2, di)};
    return r;
}

static Fp12 fp12_one(void) { Fp12 r = {fp6_one(), fp6_zero()}; return r; }
static int fp12_eq(Fp12 a, Fp12 b) { return fp6_eq(a.c0, b.c0) && fp6_eq(a.c1, b.c1); }
static Fp12 fp12_conj(Fp12 a) { Fp12 r = {a.c0, fp6_neg(a.c1)}; return r; }

static Fp12 fp12_mul(Fp12 a, Fp12 b) {
    Fp6 t0 = fp6_mul(a.c0, b.c0);
    Fp6 t1 = fp6_mul(a.c1, b.c1);
    Fp6 m = fp6_mul(fp6_add(a.c0, a.c1), fp6_add(b.c0, b.c1));
    Fp12 r = {fp6_add(t0, fp6_mul_v(t1)), fp6_sub(fp6_sub(m, t0), t1)};
    return r;
}

static Fp12 fp12_sqr(Fp12 a) {
    Fp6 t0 = fp6_mul(a.c0, a.c1);
    Fp6 m = fp6_mul(fp6_add(a.c0, a.c1), fp6_add(a.c0, fp6_mul_v(a.c1)));
    Fp12 r = {fp6_sub(fp6_sub(m, t0), fp6_mul_v(t0)), fp6_add(t0, t0)};
    return r;
}

static Fp12 fp12_inv(Fp12 a) {
    Fp6 d = fp6_sub(fp6_mul(a.c0, a.c0), fp6_mul_v(fp6_mul(a.c1, a.c1)));
    Fp6 di = fp6_inv(d);
    Fp12 r = {fp6_mul(a.c0, di), fp6_neg(fp6_mul(a.c1, di))};
    return r;
}

static Fp12 fp12_frob1(Fp12 a, Frob fr) {
    Fp6 c0 = {
        fp2_conj(a.c0.c0),
        fp2_mul(fp2_conj(a.c0.c1), fr.g2),
        fp2_mul(fp2_conj(a.c0.c2), fr.g4)
    };
    Fp6 c1 = {
        fp2_mul(fp2_conj(a.c1.c0), fr.g1),
        fp2_mul(fp2_conj(a.c1.c1), fr.g3),
        fp2_mul(fp2_conj(a.c1.c2), fr.g5)
    };
    Fp12 r = {c0, c1};
    return r;
}

static int ux_bit(int i) {
    return (i >= 32) ? (int)((UX_HI >> (i - 32)) & 1ULL) : (int)((UX_LO >> i) & 1ULL);
}

static Fp12 fp12_exp_x(Fp12 a) {
    Fp12 res = fp12_one();
    for (int i = 63; i >= 0; i--) {
        res = fp12_sqr(res);
        if (ux_bit(i)) res = fp12_mul(res, a);
    }
    return fp12_conj(res);
}

static Fp12 fp12_pow_u64(Fp12 a, int64_t e) {
    Fp12 res = fp12_one();
    for (int i = 31; i >= 0; i--) {
        res = fp12_sqr(res);
        if ((e >> i) & 1LL) res = fp12_mul(res, a);
    }
    return res;
}

static int g1_on_curve(G1A p) {
    Fp b = fp_add(fp_add(fp_one(), fp_one()), fp_add(fp_one(), fp_one()));
    return fp_eq(fp_sqr(p.y), fp_add(fp_mul(fp_sqr(p.x), p.x), b));
}

static G1J g1_dbl(G1J p) {
    if (fp_is_zero(p.z) || fp_is_zero(p.y)) { G1J z = {fp_zero(), fp_one(), fp_zero()}; return z; }
    Fp a = fp_sqr(p.x);
    Fp b = fp_sqr(p.y);
    Fp c = fp_sqr(b);
    Fp s = fp_sub(fp_sub(fp_sqr(fp_add(p.x, b)), a), c);
    Fp d = fp_add(s, s);
    Fp e = fp_add(fp_add(a, a), a);
    Fp x3 = fp_sub(fp_sqr(e), fp_add(d, d));
    Fp c2 = fp_add(c, c), c4 = fp_add(c2, c2), c8 = fp_add(c4, c4);
    Fp y3 = fp_sub(fp_mul(e, fp_sub(d, x3)), c8);
    Fp yz = fp_mul(p.y, p.z);
    G1J r = {x3, y3, fp_add(yz, yz)};
    return r;
}

static G1J g1_add(G1J p, G1J q) {
    if (fp_is_zero(p.z)) return q;
    if (fp_is_zero(q.z)) return p;
    Fp z1z1 = fp_sqr(p.z), z2z2 = fp_sqr(q.z);
    Fp u1 = fp_mul(p.x, z2z2), u2 = fp_mul(q.x, z1z1);
    Fp s1 = fp_mul(p.y, fp_mul(q.z, z2z2)), s2 = fp_mul(q.y, fp_mul(p.z, z1z1));
    if (fp_eq(u1, u2)) {
        if (fp_eq(s1, s2)) return g1_dbl(p);
        G1J z = {fp_zero(), fp_one(), fp_zero()};
        return z;
    }
    Fp h = fp_sub(u2, u1);
    Fp hh = fp_sqr(h), hhh = fp_mul(h, hh), r0 = fp_sub(s2, s1), v = fp_mul(u1, hh);
    Fp x3 = fp_sub(fp_sub(fp_sqr(r0), hhh), fp_add(v, v));
    Fp y3 = fp_sub(fp_mul(r0, fp_sub(v, x3)), fp_mul(s1, hhh));
    Fp z3 = fp_mul(fp_mul(p.z, q.z), h);
    G1J out = {x3, y3, z3};
    return out;
}

static G1A g1_mul(G1A base, int64_t k) {
    G1J acc = {fp_zero(), fp_one(), fp_zero()};
    G1J cur = {base.x, base.y, fp_one()};
    for (int i = 16; i >= 0; i--) {
        acc = g1_dbl(acc);
        if ((k >> i) & 1LL) acc = g1_add(acc, cur);
    }
    Fp zi = fp_inv(acc.z), z2 = fp_sqr(zi);
    G1A out = {fp_mul(acc.x, z2), fp_mul(acc.y, fp_mul(z2, zi))};
    return out;
}

static int g2_on_curve(G2A p) {
    Fp f4 = fp_add(fp_add(fp_one(), fp_one()), fp_add(fp_one(), fp_one()));
    Fp2 b = {f4, f4};
    return fp2_eq(fp2_sqr(p.y), fp2_add(fp2_mul(fp2_sqr(p.x), p.x), b));
}

static G2J g2_dbl(G2J p) {
    if (fp2_is_zero(p.z) || fp2_is_zero(p.y)) {
        G2J z = {fp2_zero(), fp2_one(), fp2_zero()};
        return z;
    }
    Fp2 a = fp2_sqr(p.x), b = fp2_sqr(p.y), c = fp2_sqr(b);
    Fp2 s = fp2_sub(fp2_sub(fp2_sqr(fp2_add(p.x, b)), a), c);
    Fp2 d = fp2_add(s, s), e = fp2_add(fp2_add(a, a), a);
    Fp2 x3 = fp2_sub(fp2_sqr(e), fp2_add(d, d));
    Fp2 c2 = fp2_add(c, c), c4 = fp2_add(c2, c2), c8 = fp2_add(c4, c4);
    Fp2 y3 = fp2_sub(fp2_mul(e, fp2_sub(d, x3)), c8);
    Fp2 yz = fp2_mul(p.y, p.z);
    G2J r = {x3, y3, fp2_add(yz, yz)};
    return r;
}

static G2J g2_add(G2J p, G2J q) {
    if (fp2_is_zero(p.z)) return q;
    if (fp2_is_zero(q.z)) return p;
    Fp2 z1z1 = fp2_sqr(p.z), z2z2 = fp2_sqr(q.z);
    Fp2 u1 = fp2_mul(p.x, z2z2), u2 = fp2_mul(q.x, z1z1);
    Fp2 s1 = fp2_mul(p.y, fp2_mul(q.z, z2z2)), s2 = fp2_mul(q.y, fp2_mul(p.z, z1z1));
    if (fp2_eq(u1, u2)) {
        if (fp2_eq(s1, s2)) return g2_dbl(p);
        G2J z = {fp2_zero(), fp2_one(), fp2_zero()};
        return z;
    }
    Fp2 h = fp2_sub(u2, u1);
    Fp2 hh = fp2_sqr(h), hhh = fp2_mul(h, hh), r0 = fp2_sub(s2, s1), v = fp2_mul(u1, hh);
    Fp2 x3 = fp2_sub(fp2_sub(fp2_sqr(r0), hhh), fp2_add(v, v));
    Fp2 y3 = fp2_sub(fp2_mul(r0, fp2_sub(v, x3)), fp2_mul(s1, hhh));
    Fp2 z3 = fp2_mul(fp2_mul(p.z, q.z), h);
    G2J out = {x3, y3, z3};
    return out;
}

static G2A g2_mul(G2A base, int64_t k) {
    G2J acc = {fp2_zero(), fp2_one(), fp2_zero()};
    G2J cur = {base.x, base.y, fp2_one()};
    for (int i = 16; i >= 0; i--) {
        acc = g2_dbl(acc);
        if ((k >> i) & 1LL) acc = g2_add(acc, cur);
    }
    Fp2 zi = fp2_inv(acc.z), z2 = fp2_sqr(zi);
    G2A out = {fp2_mul(acc.x, z2), fp2_mul(acc.y, fp2_mul(z2, zi))};
    return out;
}

static Fp12 make_line(Fp2 l00, Fp2 l01, Fp2 l11) {
    Fp6 c0 = {l00, l01, fp2_zero()};
    Fp6 c1 = {fp2_zero(), l11, fp2_zero()};
    Fp12 r = {c0, c1};
    return r;
}

static G2J line_dbl(G2J t, G1A p, Fp12 *line_out) {
    Fp2 t0 = fp2_sqr(t.y), z2 = fp2_sqr(t.z);
    Fp2 z2_2 = fp2_add(z2, z2), z2_4 = fp2_add(z2_2, z2_2);
    Fp2 t1 = fp2_mul_xi(fp2_add(fp2_add(z2_4, z2_4), z2_4));
    Fp2 t2 = fp2_add(fp2_add(t1, t1), t1);
    Fp2 xy = fp2_mul(t.x, t.y), xy2 = fp2_add(xy, xy);
    Fp2 x3 = fp2_mul(xy2, fp2_sub(t0, t2));
    Fp2 s = fp2_add(t0, t2), t1sq = fp2_sqr(t1);
    Fp2 t1sq2 = fp2_add(t1sq, t1sq), t1sq4 = fp2_add(t1sq2, t1sq2);
    Fp2 y3 = fp2_sub(fp2_sqr(s), fp2_add(fp2_add(t1sq4, t1sq4), t1sq4));
    Fp2 yz = fp2_mul(t.y, t.z), yz2 = fp2_add(yz, yz);
    Fp2 t0_2 = fp2_add(t0, t0), t0_4 = fp2_add(t0_2, t0_2);
    Fp2 z3 = fp2_mul(t0_4, yz2);
    Fp2 x2 = fp2_sqr(t.x), x2_3 = fp2_add(fp2_add(x2, x2), x2);
    *line_out = make_line(fp2_sub(t0, t1), fp2_neg(fp2_mul_fp(x2_3, p.x)), fp2_mul_fp(yz2, p.y));
    G2J out = {x3, y3, z3};
    return out;
}

static G2J line_add(G2J t, G2A q, G1A p, Fp12 *line_out) {
    Fp2 th = fp2_sub(t.y, fp2_mul(q.y, t.z));
    Fp2 la = fp2_sub(t.x, fp2_mul(q.x, t.z));
    Fp2 c = fp2_sqr(la), d = fp2_mul(la, c);
    Fp2 e = fp2_mul(t.z, fp2_sqr(th)), f = fp2_mul(t.x, c);
    Fp2 aa = fp2_sub(fp2_add(d, e), fp2_add(f, f));
    Fp2 x3 = fp2_mul(la, aa);
    Fp2 y3 = fp2_sub(fp2_mul(th, fp2_sub(f, aa)), fp2_mul(t.y, d));
    Fp2 z3 = fp2_mul(t.z, d);
    Fp2 l00 = fp2_sub(fp2_mul(th, q.x), fp2_mul(la, q.y));
    *line_out = make_line(l00, fp2_neg(fp2_mul_fp(th, p.x)), fp2_mul_fp(la, p.y));
    G2J out = {x3, y3, z3};
    return out;
}

static Fp12 pairing(G1A p, G2A q, Frob fr) {
    G2J t = {q.x, q.y, fp2_one()};
    Fp12 f = fp12_one();
    for (int i = 62; i >= 0; i--) {
        Fp12 l;
        f = fp12_sqr(f);
        t = line_dbl(t, p, &l);
        f = fp12_mul(f, l);
        if (ux_bit(i)) {
            t = line_add(t, q, p, &l);
            f = fp12_mul(f, l);
        }
    }
    f = fp12_conj(f);
    Fp12 f1 = fp12_mul(fp12_conj(f), fp12_inv(f));
    Fp12 f2 = fp12_mul(fp12_frob1(fp12_frob1(f1, fr), fr), f1);
    Fp12 t0 = fp12_sqr(f2);
    Fp12 t1 = fp12_exp_x(f2);
    Fp12 t3 = fp12_mul(fp12_conj(f2), t1);
    Fp12 t4 = fp12_mul(fp12_exp_x(t3), fp12_conj(t3));
    Fp12 t5 = fp12_mul(fp12_exp_x(t4), fp12_frob1(t4, fr));
    Fp12 t5xx = fp12_exp_x(fp12_exp_x(t5));
    Fp12 t5p2 = fp12_frob1(fp12_frob1(t5, fr), fr);
    Fp12 t6 = fp12_mul(fp12_mul(t5xx, t5p2), fp12_conj(t5));
    return fp12_mul(fp12_mul(t6, t0), f2);
}

static void fp_to_le48(Fp a_mont, uint8_t out[48]) {
    Fp a = fp_from_mont(a_mont);
    for (int b = 0; b < 48; b++) {
        int pos = b * 8, k = pos / 30, sh = pos % 30;
        int64_t v = a.l[k] >> sh;
        if (sh > 22 && k + 1 < NL) v |= a.l[k + 1] << (30 - sh);
        out[b] = (uint8_t)(v & 255);
    }
}

static Fnv64 fnv64_bytes(Fnv64 h, const uint8_t *bs, int n) {
    for (int i = 0; i < n; i++) {
        uint64_t xlo = (uint64_t)(h.lo ^ bs[i]);
        uint64_t p = xlo * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + (p >> 32) + ((xlo & 16777215ULL) << 8)) & 0xffffffffULL;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(p & 0xffffffffULL);
    }
    return h;
}

static Fnv64 fnv64_fp2(Fnv64 h, Fp2 x) {
    uint8_t b0[48], b1[48];
    fp_to_le48(x.c0, b0);
    fp_to_le48(x.c1, b1);
    return fnv64_bytes(fnv64_bytes(h, b0, 48), b1, 48);
}

static Fnv64 fnv64_fp12(Fnv64 h, Fp12 x) {
    h = fnv64_fp2(fnv64_fp2(fnv64_fp2(h, x.c0.c0), x.c0.c1), x.c0.c2);
    return fnv64_fp2(fnv64_fp2(fnv64_fp2(h, x.c1.c0), x.c1.c1), x.c1.c2);
}

static G1A flip_g1_y(G1A p) {
    p.y = fp_add(p.y, fp_one());
    return p;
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
    int num_rounds = scale * 2;
    Frob fr = init_frob();
    G1A g1 = {fp_to_mont(G1X_L), fp_to_mont(G1Y_L)};
    G2A g2 = {{fp_to_mont(G2X0_L), fp_to_mont(G2X1_L)}, {fp_to_mont(G2Y0_L), fp_to_mont(G2Y1_L)}};
    Fp12 e0 = pairing(g1, g2, fr);
    Fp12 e7_13 = pairing(g1_mul(g1, 7), g2_mul(g2, 13), fr);
    Fp12 e91_1 = pairing(g1_mul(g1, 91), g2, fr);
    Fp12 e0_91 = fp12_pow_u64(e0, 91);
    int kat_pass = (g1_on_curve(g1) && g2_on_curve(g2) && !g1_on_curve(flip_g1_y(g1)) &&
                    !fp12_eq(e0, fp12_one()) && fp12_eq(e7_13, e91_1) && fp12_eq(e7_13, e0_91)) ? 1 : 0;
    Fnv64 ck = {3421674724U, 2216829733U};
    ck = fnv64_fp12(ck, e0);
    int on_curve_ok = 0, bilin_ok = 0, tamper_rej = 0;
    uint8_t last_c0[48];
    memset(last_c0, 0, sizeof(last_c0));
    for (int idx = 0; idx < num_rounds; idx++) {
        int64_t a = 17 + (int64_t)((ck.lo ^ (uint32_t)(idx * 40503 + 1013)) & 32767U);
        int64_t b = 19 + (int64_t)((ck.hi ^ (uint32_t)(idx * 65521 + 2027)) & 32767U);
        G1A pa = g1_mul(g1, a), pb = g1_mul(g1, b);
        G2A qb = g2_mul(g2, b), qa = g2_mul(g2, a);
        Fp12 e_ab = pairing(pa, qb, fr);
        Fp12 e_ba = pairing(pb, qa, fr);
        Fp12 e_pow = fp12_pow_u64(e0, a * b);
        if (g1_on_curve(pa) && g1_on_curve(pb) && g2_on_curve(qb) && g2_on_curve(qa)) on_curve_ok++;
        if (fp12_eq(e_ab, e_ba) && fp12_eq(e_ab, e_pow) && !fp12_eq(e_ab, fp12_one())) bilin_ok++;
        if (!g1_on_curve(flip_g1_y(pa))) tamper_rej++;
        ck = fnv64_fp12(ck, e_ab);
        fp_to_le48(e_ab.c0.c0.c0, last_c0);
    }
    printf("crypto_bls12_381_pairing scale=%d rounds=%d pairings=%d kat_pass=%d\n",
           scale, num_rounds, num_rounds * 2 + 3, kat_pass);
    printf("result on_curve=%d bilin_ok=%d tamper_rej=%d last_c0=", on_curve_ok, bilin_ok, tamper_rej);
    for (int i = 0; i < 16; i++) printf("%02x", last_c0[i]);
    printf(" fnv64=%08x%08x\n", ck.hi, ck.lo);
    return (kat_pass == 1 && on_curve_ok == num_rounds &&
            bilin_ok == num_rounds && tamper_rej == num_rounds) ? 0 : 1;
}
