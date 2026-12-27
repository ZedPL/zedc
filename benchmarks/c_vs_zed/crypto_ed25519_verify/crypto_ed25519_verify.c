/*
 * Curve25519 / Ed25519 Extended Twisted Edwards Field & Scalar-Mult Verification Benchmark (C99).
 *
 * Implements pure deterministic GF(2^255 - 19) arithmetic with 5x51-bit limbs
 * (add, sub, mul, dedicated sqr, Fermat inversion), extended twisted Edwards coordinates
 * (X:Y:Z:T) with unified complete point addition and dedicated doubling, constant-time
 * Montgomery ladder scalar multiplication, Shamir double-scalar verification
 * ([s]B + [h](-A) == R with s = (r + h*a) mod L), on-curve checks, and tamper rejection.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const uint64_t M51 = 2251799813685247ULL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t M26 = 67108863ULL;
static const uint64_t M25 = 33554431ULL;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;
static const int OPS_PER_SCALE = 16;

typedef struct { uint64_t h0, h1, h2, h3, h4; } Fe;
typedef struct { Fe x, y, z, t; } Ge;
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
static const uint64_t L_WORDS[8] = {
    1559614445ULL, 1477600026ULL, 2734136534ULL, 350157278ULL,
    0ULL, 0ULL, 0ULL, 268435456ULL
};

static inline uint64_t ct_sel(uint64_t m, uint64_t a, uint64_t b) {
    return a ^ (m & (a ^ b));
}

static inline Fe fe_carry5(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4) {
    uint64_t b1 = a1 + (a0 >> 51), b2 = a2 + (b1 >> 51);
    uint64_t b3 = a3 + (b2 >> 51), b4 = a4 + (b3 >> 51);
    uint64_t c0 = (a0 & M51) + (b4 >> 51) * 19ULL;
    uint64_t c1 = (b1 & M51) + (c0 >> 51), c2 = (b2 & M51) + (c1 >> 51);
    uint64_t c3 = (b3 & M51) + (c2 >> 51), c4 = (b4 & M51) + (c3 >> 51);
    Fe out = {(c0 & M51) + (c4 >> 51) * 19ULL, c1 & M51, c2 & M51, c3 & M51, c4 & M51};
    return out;
}

static inline Fe fe_pack10(uint64_t t0, uint64_t t1, uint64_t t2, uint64_t t3, uint64_t t4,
                           uint64_t t5, uint64_t t6, uint64_t t7, uint64_t t8, uint64_t t9) {
    uint64_t u1 = t1 + (t0 >> 26), u2 = t2 + (u1 >> 25);
    uint64_t u3 = t3 + (u2 >> 26), u4 = t4 + (u3 >> 25);
    uint64_t u5 = t5 + (u4 >> 26), u6 = t6 + (u5 >> 25);
    uint64_t u7 = t7 + (u6 >> 26), u8 = t8 + (u7 >> 25), u9 = t9 + (u8 >> 26);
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
    uint64_t w9 = 19ULL * g9, d1 = 2ULL * f1, d3 = 2ULL * f3, d5 = 2ULL * f5;
    uint64_t d7 = 2ULL * f7, d9 = 2ULL * f9;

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

    uint64_t t0 = f0 * f0 + 38ULL * (f2 * f8 + f4 * f6 + f5 * f5) + 76ULL * (f1 * f9 + f3 * f7);
    uint64_t t1 = 2ULL * (f0 * f1 + 19ULL * (f2 * f9 + f3 * f8 + f4 * f7 + f5 * f6));
    uint64_t t2 = 2ULL * (f0 * f2 + f1 * f1) + 38ULL * f4 * f8 + 19ULL * f6 * f6
                + 76ULL * (f3 * f9 + f5 * f7);
    uint64_t t3 = 2ULL * (f0 * f3 + f1 * f2 + 19ULL * (f4 * f9 + f5 * f8 + f6 * f7));
    uint64_t t4 = 2ULL * f0 * f4 + 4ULL * f1 * f3 + f2 * f2
                + 38ULL * (f6 * f8 + f7 * f7) + 76ULL * f5 * f9;
    uint64_t t5 = 2ULL * (f0 * f5 + f1 * f4 + f2 * f3 + 19ULL * (f6 * f9 + f7 * f8));
    uint64_t t6 = 2ULL * (f0 * f6 + f2 * f4 + f3 * f3) + 4ULL * f1 * f5
                + 19ULL * f8 * f8 + 76ULL * f7 * f9;
    uint64_t t7 = 2ULL * (f0 * f7 + f1 * f6 + f2 * f5 + f3 * f4 + 19ULL * f8 * f9);
    uint64_t t8 = 2ULL * (f0 * f8 + f2 * f6) + 4ULL * (f1 * f7 + f3 * f5)
                + f4 * f4 + 38ULL * f9 * f9;
    uint64_t t9 = 2ULL * (f0 * f9 + f1 * f8 + f2 * f7 + f3 * f6 + f4 * f5);
    return fe_pack10(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9);
}

static Fe fe_sqn(Fe a, int n) {
    Fe x = a;
    for (int i = 0; i < n; i++) { x = fe_sqr(x); }
    return x;
}

static Fe fe_inv(Fe z) {
    Fe z2 = fe_sqr(z);
    Fe z9 = fe_mul(fe_sqn(z2, 2), z);
    Fe z11 = fe_mul(z9, z2);
    Fe t0 = fe_mul(fe_sqr(z11), z9);
    Fe z2_10 = fe_mul(fe_sqn(t0, 5), t0);
    Fe t1 = fe_mul(fe_sqn(z2_10, 10), z2_10);
    Fe z2_50 = fe_mul(fe_sqn(fe_mul(fe_sqn(t1, 20), t1), 10), z2_10);
    Fe t3 = fe_mul(fe_sqn(z2_50, 50), z2_50);
    Fe t5 = fe_mul(fe_sqn(fe_mul(fe_sqn(t3, 100), t3), 50), z2_50);
    return fe_mul(fe_sqn(t5, 5), z11);
}

static Fe fe_reduce(Fe r) {
    uint64_t g0 = r.h0 + 19ULL, g1 = r.h1 + (g0 >> 51), g2 = r.h2 + (g1 >> 51);
    uint64_t g3 = r.h3 + (g2 >> 51), g4 = r.h4 + (g3 >> 51);
    uint64_t m = (g4 >> 51) * M51;
    Fe out = {
        ct_sel(m, r.h0, g0 & M51), ct_sel(m, r.h1, g1 & M51), ct_sel(m, r.h2, g2 & M51),
        ct_sel(m, r.h3, g3 & M51), ct_sel(m, r.h4, g4 & M51)
    };
    return out;
}

static int fe_eq(Fe a, Fe b) {
    Fe x = fe_reduce(a), y = fe_reduce(b);
    return x.h0 == y.h0 && x.h1 == y.h1 && x.h2 == y.h2 && x.h3 == y.h3 && x.h4 == y.h4;
}

static inline Fe fe_cmov(Fe a, Fe b, uint64_t m) {
    Fe out = {
        ct_sel(m, a.h0, b.h0), ct_sel(m, a.h1, b.h1), ct_sel(m, a.h2, b.h2),
        ct_sel(m, a.h3, b.h3), ct_sel(m, a.h4, b.h4)
    };
    return out;
}

static inline Ge ge_zero(void) {
    Ge g = {FE_ZERO, FE_ONE, FE_ONE, FE_ZERO};
    return g;
}

static inline Ge ge_base(void) {
    Fe gx = {
        1738742601995546ULL, 1146398526822698ULL, 2070867633025821ULL,
        562264141797630ULL, 587772402128613ULL
    };
    Fe gy = {
        1801439850948184ULL, 1351079888211148ULL, 450359962737049ULL,
        900719925474099ULL, 1801439850948198ULL
    };
    Fe gt = {
        1841354044333475ULL, 16398895984059ULL, 755974180946558ULL,
        900171276175154ULL, 1821297809914039ULL
    };
    Ge g = {gx, gy, FE_ONE, gt};
    return g;
}

static inline Ge ge_neg(Ge p) {
    Ge out = {fe_neg(p.x), p.y, p.z, fe_neg(p.t)};
    return out;
}

static Ge ge_dbl(Ge p) {
    Fe a = fe_sqr(p.x), b = fe_sqr(p.y), c0 = fe_sqr(p.z);
    Fe c = fe_add(c0, c0), xy = fe_add(p.x, p.y);
    Fe e = fe_sub(fe_sub(fe_sqr(xy), a), b);
    Fe g = fe_sub(b, a), f = fe_sub(c, g), h = fe_add(a, b);
    Ge out = {fe_mul(e, f), fe_mul(g, h), fe_mul(f, g), fe_mul(e, h)};
    return out;
}

static Ge ge_add(Ge p, Ge q) {
    Fe a = fe_mul(fe_sub(p.y, p.x), fe_sub(q.y, q.x));
    Fe b = fe_mul(fe_add(p.y, p.x), fe_add(q.y, q.x));
    Fe c = fe_mul(fe_mul(p.t, FE_D2), q.t);
    Fe d0 = fe_mul(p.z, q.z), d = fe_add(d0, d0);
    Fe e = fe_sub(b, a), f = fe_sub(d, c), g = fe_add(d, c), h = fe_add(b, a);
    Ge out = {fe_mul(e, f), fe_mul(g, h), fe_mul(f, g), fe_mul(e, h)};
    return out;
}

static int ge_on_curve(Ge p) {
    Fe x2 = fe_sqr(p.x), y2 = fe_sqr(p.y), z2 = fe_sqr(p.z);
    Fe lhs = fe_mul(fe_sub(y2, x2), z2);
    Fe rhs = fe_add(fe_sqr(z2), fe_mul(FE_D, fe_mul(x2, y2)));
    return fe_eq(lhs, rhs) && fe_eq(fe_mul(p.x, p.y), fe_mul(p.t, p.z));
}

static inline Ge ge_cmov(Ge a, Ge b, uint64_t m) {
    Ge out = {fe_cmov(a.x, b.x, m), fe_cmov(a.y, b.y, m),
              fe_cmov(a.z, b.z, m), fe_cmov(a.t, b.t, m)};
    return out;
}

static inline int sc_bit(Sc s, int bit_idx) {
    return (int)((s.w[bit_idx >> 5] >> (bit_idx & 31)) & 1ULL);
}

static Ge ge_scalarmult_ladder(Sc scalar, Ge p) {
    Ge r0 = ge_zero(), r1 = p;
    for (int i = 255; i >= 0; i--) {
        uint64_t m = (uint64_t)sc_bit(scalar, i) * M51;
        Ge s0 = ge_cmov(r0, r1, m), s1 = ge_cmov(r1, r0, m);
        Ge nr1 = ge_add(s0, s1), nr0 = ge_dbl(s0);
        r0 = ge_cmov(nr0, nr1, m);
        r1 = ge_cmov(nr1, nr0, m);
    }
    return r0;
}

static Ge ge_double_scalarmult(Sc a, Ge pa, Sc b, Ge pb) {
    Ge pab = ge_add(pa, pb), acc = ge_zero();
    for (int i = 255; i >= 0; i--) {
        acc = ge_dbl(acc);
        int ba = sc_bit(a, i), bb = sc_bit(b, i);
        if (ba == 1 && bb == 1) { acc = ge_add(acc, pab); }
        else if (ba == 1) { acc = ge_add(acc, pa); }
        else if (bb == 1) { acc = ge_add(acc, pb); }
    }
    return acc;
}

static void ge_to_bytes(Ge p, uint8_t out[32]) {
    Fe zi = fe_inv(p.z);
    Fe x = fe_reduce(fe_mul(p.x, zi)), r = fe_reduce(fe_mul(p.y, zi));
    uint64_t ws[8] = {
        r.h0 & M32, ((r.h0 >> 32) | (r.h1 << 19)) & M32,
        (r.h1 >> 13) & M32, ((r.h1 >> 45) | (r.h2 << 6)) & M32,
        ((r.h2 >> 26) | (r.h3 << 25)) & M32, (r.h3 >> 7) & M32,
        ((r.h3 >> 39) | (r.h4 << 12)) & M32, (r.h4 >> 20) & M32
    };
    for (int i = 0; i < 32; i++) {
        uint8_t b = (uint8_t)((ws[i >> 2] >> ((i & 3) * 8)) & 255ULL);
        out[i] = (i == 31) ? (uint8_t)((b & 127u) | (uint8_t)((x.h0 & 1ULL) << 7)) : b;
    }
}

static Sc sc_add_mod_l(Sc a, Sc b) {
    Sc s, d;
    uint64_t carry = 0ULL, borrow = 0ULL;
    for (int i = 0; i < 8; i++) {
        uint64_t sum = a.w[i] + b.w[i] + carry;
        s.w[i] = sum & M32;
        carry = sum >> 32;
    }
    for (int i = 0; i < 8; i++) {
        uint64_t t = (1ULL << 32) + s.w[i] - (L_WORDS[i] + borrow);
        d.w[i] = t & M32;
        borrow = 1ULL - (t >> 32);
    }
    uint64_t keep_s = borrow * M32;
    for (int i = 0; i < 8; i++) {
        d.w[i] = d.w[i] ^ (keep_s & (d.w[i] ^ s.w[i]));
    }
    return d;
}

static Sc sc_mul_mod_l(Sc a, Sc b_red) {
    Sc acc = {{0, 0, 0, 0, 0, 0, 0, 0}};
    for (int i = 255; i >= 0; i--) {
        Sc dbl = sc_add_mod_l(acc, acc);
        Sc added = sc_add_mod_l(dbl, b_red);
        uint64_t m = (uint64_t)sc_bit(a, i) * M32;
        for (int j = 0; j < 8; j++) {
            acc.w[j] = dbl.w[j] ^ (m & (dbl.w[j] ^ added.w[j]));
        }
    }
    return acc;
}

static Sc sc_muladd(Sc h, Sc a, Sc r) {
    Sc one = {{1, 0, 0, 0, 0, 0, 0, 0}};
    return sc_add_mod_l(sc_mul_mod_l(h, sc_mul_mod_l(a, one)), sc_mul_mod_l(r, one));
}

static Sc derive_scalar(const uint8_t prev[32], int idx, int salt, int clamp) {
    Sc out;
    uint64_t st = ((uint64_t)(idx + 1) * 2654435761ULL + (uint64_t)salt * 2246822519ULL) & M32;
    for (int i = 0; i < 8; i++) {
        uint64_t p = (uint64_t)prev[i * 4] | ((uint64_t)prev[i * 4 + 1] << 8)
                   | ((uint64_t)prev[i * 4 + 2] << 16) | ((uint64_t)prev[i * 4 + 3] << 24);
        st = ((st * 1664525ULL + 1013904223ULL) ^ p) & M32;
        out.w[i] = st;
    }
    if (clamp) {
        out.w[0] &= 4294967288ULL;
        out.w[7] = (out.w[7] & 1073741823ULL) | 1073741824ULL;
    } else {
        out.w[7] &= 268435455ULL;
    }
    return out;
}

static uint64_t fnv64_bytes(uint64_t h, const uint8_t bs[32]) {
    for (int i = 0; i < 32; i++) { h = (h ^ (uint64_t)bs[i]) * FNV64_PRIME; }
    return h;
}

static int bytes_eq32(const uint8_t a[32], const uint8_t b[32]) {
    uint32_t diff = 0;
    for (int i = 0; i < 32; i++) { diff |= (uint32_t)(a[i] ^ b[i]); }
    return diff == 0;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) { return def_val; }
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) { return def_val; }
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_ops = scale * OPS_PER_SCALE;
    Ge base = ge_base();
    uint8_t prev_pt[32];
    for (int i = 0; i < 32; i++) { prev_pt[i] = (uint8_t)((i * 19 + 7) & 255); }

    int verified = 0, tamper_rej = 0;
    uint64_t ck = FNV64_OFFSET;
    for (int idx = 0; idx < num_ops; idx++) {
        Sc sk = derive_scalar(prev_pt, idx, 1, 1);
        Sc nonce = derive_scalar(prev_pt, idx, 2, 1);
        Sc chal = derive_scalar(prev_pt, idx, 3, 0);
        Ge pk = ge_scalarmult_ladder(sk, base);
        Ge r_pt = ge_scalarmult_ladder(nonce, base);
        Sc s_sig = sc_muladd(chal, sk, nonce);
        Ge neg_pk = ge_neg(pk);
        Ge v_pt = ge_double_scalarmult(s_sig, base, chal, neg_pk);
        uint8_t pk_b[32], r_b[32], v_b[32];
        ge_to_bytes(pk, pk_b);
        ge_to_bytes(r_pt, r_b);
        ge_to_bytes(v_pt, v_b);
        if (ge_on_curve(pk) && ge_on_curve(v_pt) && bytes_eq32(r_b, v_b)) { verified++; }
        if ((idx & 3) == 0) {
            Sc s_bad = s_sig;
            s_bad.w[0] ^= 1ULL;
            uint8_t vb_b[32];
            ge_to_bytes(ge_double_scalarmult(s_bad, base, chal, neg_pk), vb_b);
            if (!bytes_eq32(r_b, vb_b)) { tamper_rej++; }
        }
        ck = fnv64_bytes(fnv64_bytes(ck, pk_b), v_b);
        for (int i = 0; i < 32; i++) { prev_pt[i] = v_b[i]; }
    }
    int total_muls = num_ops * 3 + ((num_ops + 3) / 4);
    printf("crypto_ed25519_verify scale=%d ops=%d muls=%d verified=%d tamper_rej=%d last_pt=",
           scale, num_ops, total_muls, verified, tamper_rej);
    for (int i = 0; i < 32; i++) { printf("%02x", prev_pt[i]); }
    printf(" fnv64=%016llx\n", (unsigned long long)ck);
    return (verified == num_ops && tamper_rej == ((num_ops + 3) / 4)) ? 0 : 1;
}
