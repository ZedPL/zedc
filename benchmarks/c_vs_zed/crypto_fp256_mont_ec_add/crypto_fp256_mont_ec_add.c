/*
 * 256-bit 4x64-bit Montgomery Prime-Field Arithmetic (BN254 F_p) +
 * Jacobian Elliptic Curve Double-and-Add Benchmark (Strict C99).
 *
 * Pure deterministic computation with bit-exact parity against Pure Zed
 * (`crypto_fp256_mont_ec_add.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

__extension__ typedef unsigned __int128 u128;

#define BASE_FP_ROUNDS 4096
#define BASE_EC_MULS 64
#define FP_STATE_LEN 16

#define LCG_MUL ((uint64_t)1664525ULL)
#define LCG_INC ((uint64_t)1013904223ULL)
#define MASK32 ((uint64_t)0xffffffffULL)
#define SEED_INIT ((uint64_t)0x254b15f0ULL)
#define SEED_K1 ((uint64_t)0x11223344ULL)
#define SEED_K2 ((uint64_t)0x55667788ULL)

#define FNV_OFFSET_BASIS ((uint64_t)0xcbf29ce484222325ULL)
#define FNV_PRIME ((uint64_t)0x100000001b3ULL)

typedef struct {
    uint64_t l[4];
} Fp256;

typedef struct {
    Fp256 x;
    Fp256 y;
    Fp256 z;
    int inf;
} JacPt;

typedef struct {
    Fp256 x;
    Fp256 y;
    int inf;
} AffPt;

/* BN254 base field prime p (254 bits, 4*p < 2^256) */
static const Fp256 P_MOD = {{
    0x3c208c16d87cfd47ULL,
    0x97816a916871ca8dULL,
    0xb85045b68181585dULL,
    0x30644e72e131a029ULL,
}};

/* BN254 scalar group order n */
static const Fp256 N_MOD = {{
    0x43e1f593f0000001ULL,
    0x2833e84879b97091ULL,
    0xb85045b68181585dULL,
    0x30644e72e131a029ULL,
}};

/* p - 2 for Fermat inversion */
static const Fp256 P_M2 = {{
    0x3c208c16d87cfd45ULL,
    0x97816a916871ca8dULL,
    0xb85045b68181585dULL,
    0x30644e72e131a029ULL,
}};

/* Montgomery constants for R = 2^256 */
static const uint64_t P_INV64 = 0x87d20782e4866389ULL;

static const Fp256 FP_ONE = {{
    0xd35d438dc58f0d9dULL,
    0x0a78eb28f5c70b3dULL,
    0x666ea36f7879462cULL,
    0x0e0a77c19a07df2fULL,
}};

static const Fp256 FP_R2 = {{
    0xf32cfc5b538afa89ULL,
    0xb5e71911d44501fbULL,
    0x47ab1eff0a417ff6ULL,
    0x06d89f71cab8351fULL,
}};

static const Fp256 B_MONT = {{
    0x7a17caa950ad28d7ULL,
    0x1f6ac17ae15521b9ULL,
    0x334bea4e696bd284ULL,
    0x2a1f6744ce179d8eULL,
}};

static const Fp256 GX_MONT = {{
    0xd35d438dc58f0d9dULL,
    0x0a78eb28f5c70b3dULL,
    0x666ea36f7879462cULL,
    0x0e0a77c19a07df2fULL,
}};

static const Fp256 GY_MONT = {{
    0xa6ba871b8b1e1b3aULL,
    0x14f1d651eb8e167bULL,
    0xccdd46def0f28c58ULL,
    0x1c14ef83340fbe5eULL,
}};

static const Fp256 RAW_ONE = {{1ULL, 0ULL, 0ULL, 0ULL}};

static inline uint64_t fnv64_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * FNV_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, (uint8_t)(v & 0xffU));
    h = fnv64_byte(h, (uint8_t)((v >> 8) & 0xffU));
    h = fnv64_byte(h, (uint8_t)((v >> 16) & 0xffU));
    h = fnv64_byte(h, (uint8_t)((v >> 24) & 0xffU));
    return h;
}

static uint64_t fnv64_fp(uint64_t h, Fp256 a) {
    for (int i = 0; i < 4; i++) {
        h = fnv64_u32(h, (uint32_t)(a.l[i] & 0xffffffffULL));
        h = fnv64_u32(h, (uint32_t)(a.l[i] >> 32));
    }
    return h;
}

static inline int fp_is_zero(Fp256 a) {
    return (a.l[0] | a.l[1] | a.l[2] | a.l[3]) == 0ULL;
}

static inline int fp_eq(Fp256 a, Fp256 b) {
    return ((a.l[0] ^ b.l[0]) | (a.l[1] ^ b.l[1]) | (a.l[2] ^ b.l[2]) | (a.l[3] ^ b.l[3])) == 0ULL;
}

static inline int fp_ge(Fp256 a, Fp256 b) {
    for (int i = 3; i >= 0; i--) {
        if (a.l[i] != b.l[i]) {
            return a.l[i] > b.l[i];
        }
    }
    return 1;
}

static inline Fp256 fp_sub_raw(Fp256 a, Fp256 b) {
    Fp256 r;
    uint64_t br = 0ULL;
    for (int i = 0; i < 4; i++) {
        u128 d = (u128)a.l[i] - (u128)b.l[i] - (u128)br;
        r.l[i] = (uint64_t)d;
        br = (uint64_t)(d >> 127);
    }
    return r;
}

static inline Fp256 fp_add_raw(Fp256 a, Fp256 b) {
    Fp256 r;
    uint64_t c = 0ULL;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)a.l[i] + (u128)b.l[i] + (u128)c;
        r.l[i] = (uint64_t)s;
        c = (uint64_t)(s >> 64);
    }
    return r;
}

static inline Fp256 fp_csub(Fp256 a) {
    return fp_ge(a, P_MOD) ? fp_sub_raw(a, P_MOD) : a;
}

static inline Fp256 fp_add(Fp256 a, Fp256 b) {
    return fp_csub(fp_add_raw(a, b));
}

static inline Fp256 fp_sub(Fp256 a, Fp256 b) {
    return fp_ge(a, b) ? fp_sub_raw(a, b) : fp_sub_raw(fp_add_raw(a, P_MOD), b);
}

static inline Fp256 fp_dbl(Fp256 a) {
    return fp_add(a, a);
}

static inline Fp256 fp_tri(Fp256 a) {
    return fp_add(fp_dbl(a), a);
}

/* 4x64-bit CIOS Montgomery multiplication: returns a * b * R^{-1} mod p. */
static Fp256 fp_mul(Fp256 a, Fp256 b) {
    uint64_t t[5] = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    for (int i = 0; i < 4; i++) {
        uint64_t c = 0ULL;
        uint64_t ai = a.l[i];
        for (int j = 0; j < 4; j++) {
            u128 prod = (u128)t[j] + (u128)ai * (u128)b.l[j] + (u128)c;
            t[j] = (uint64_t)prod;
            c = (uint64_t)(prod >> 64);
        }
        t[4] += c;
        uint64_t m = t[0] * P_INV64;
        u128 prod0 = (u128)t[0] + (u128)m * (u128)P_MOD.l[0];
        c = (uint64_t)(prod0 >> 64);
        for (int j = 1; j < 4; j++) {
            u128 prod = (u128)t[j] + (u128)m * (u128)P_MOD.l[j] + (u128)c;
            t[j - 1] = (uint64_t)prod;
            c = (uint64_t)(prod >> 64);
        }
        u128 s = (u128)t[4] + (u128)c;
        t[3] = (uint64_t)s;
        t[4] = (uint64_t)(s >> 64);
    }
    Fp256 out = {{t[0], t[1], t[2], t[3]}};
    return fp_csub(out);
}

static inline Fp256 fp_sqr(Fp256 a) {
    return fp_mul(a, a);
}

static inline Fp256 fp_to_mont(Fp256 a) {
    return fp_mul(a, FP_R2);
}

static inline Fp256 fp_from_mont(Fp256 a) {
    return fp_mul(a, RAW_ONE);
}

static inline int fp_bit(Fp256 a, int idx) {
    return (int)((a.l[idx >> 6] >> (idx & 63)) & 1ULL);
}

static Fp256 fp_pow(Fp256 base, Fp256 exp) {
    Fp256 acc = FP_ONE;
    for (int i = 253; i >= 0; i--) {
        acc = fp_sqr(acc);
        if (fp_bit(exp, i)) {
            acc = fp_mul(acc, base);
        }
    }
    return acc;
}

static Fp256 fp_inv(Fp256 a) {
    return fp_pow(a, P_M2);
}

static inline JacPt jac_inf(void) {
    JacPt p = {{{0ULL, 0ULL, 0ULL, 0ULL}}, {{0ULL, 0ULL, 0ULL, 0ULL}}, {{0ULL, 0ULL, 0ULL, 0ULL}}, 1};
    return p;
}

/* Jacobian point doubling for y^2 = x^3 + 3 (a = 0, dbl-2009-l). */
static JacPt ec_double(JacPt p) {
    if (p.inf || fp_is_zero(p.y)) {
        return jac_inf();
    }
    Fp256 a = fp_sqr(p.x);
    Fp256 b = fp_sqr(p.y);
    Fp256 c = fp_sqr(b);
    Fp256 xpb = fp_add(p.x, b);
    Fp256 d = fp_dbl(fp_sub(fp_sub(fp_sqr(xpb), a), c));
    Fp256 e = fp_tri(a);
    Fp256 f = fp_sqr(e);
    Fp256 x3 = fp_sub(f, fp_dbl(d));
    Fp256 c8 = fp_dbl(fp_dbl(fp_dbl(c)));
    Fp256 y3 = fp_sub(fp_mul(e, fp_sub(d, x3)), c8);
    Fp256 z3 = fp_dbl(fp_mul(p.y, p.z));
    JacPt out = {x3, y3, z3, 0};
    return out;
}

/* Jacobian point addition (add-2007-bl) with complete edge-case handling. */
static JacPt ec_add(JacPt p, JacPt q) {
    if (p.inf) {
        return q;
    }
    if (q.inf) {
        return p;
    }
    Fp256 z1z1 = fp_sqr(p.z);
    Fp256 z2z2 = fp_sqr(q.z);
    Fp256 u1 = fp_mul(p.x, z2z2);
    Fp256 u2 = fp_mul(q.x, z1z1);
    Fp256 s1 = fp_mul(p.y, fp_mul(q.z, z2z2));
    Fp256 s2 = fp_mul(q.y, fp_mul(p.z, z1z1));
    if (fp_eq(u1, u2)) {
        if (fp_eq(s1, s2)) {
            return ec_double(p);
        }
        return jac_inf();
    }
    Fp256 h = fp_sub(u2, u1);
    Fp256 i_v = fp_sqr(fp_dbl(h));
    Fp256 j = fp_mul(h, i_v);
    Fp256 r = fp_dbl(fp_sub(s2, s1));
    Fp256 v = fp_mul(u1, i_v);
    Fp256 x3 = fp_sub(fp_sub(fp_sqr(r), j), fp_dbl(v));
    Fp256 y3 = fp_sub(fp_mul(r, fp_sub(v, x3)), fp_dbl(fp_mul(s1, j)));
    Fp256 zp = fp_add(p.z, q.z);
    Fp256 z3 = fp_mul(fp_sub(fp_sub(fp_sqr(zp), z1z1), z2z2), h);
    JacPt out = {x3, y3, z3, 0};
    return out;
}

/* MSB-to-LSB 254-bit binary double-and-add scalar multiplication. */
static JacPt ec_scalar_mul(JacPt base, Fp256 k) {
    JacPt acc = jac_inf();
    for (int i = 253; i >= 0; i--) {
        acc = ec_double(acc);
        if (fp_bit(k, i)) {
            acc = ec_add(acc, base);
        }
    }
    return acc;
}

static AffPt ec_to_affine(JacPt p) {
    if (p.inf || fp_is_zero(p.z)) {
        AffPt z = {{{0ULL, 0ULL, 0ULL, 0ULL}}, {{0ULL, 0ULL, 0ULL, 0ULL}}, 1};
        return z;
    }
    Fp256 zi = fp_inv(p.z);
    Fp256 zi2 = fp_sqr(zi);
    Fp256 zi3 = fp_mul(zi2, zi);
    AffPt out = {fp_mul(p.x, zi2), fp_mul(p.y, zi3), 0};
    return out;
}

static int aff_on_curve(AffPt p) {
    if (p.inf) {
        return 1;
    }
    Fp256 lhs = fp_sqr(p.y);
    Fp256 rhs = fp_add(fp_mul(fp_sqr(p.x), p.x), B_MONT);
    return fp_eq(lhs, rhs);
}

static inline uint32_t lcg_next(uint64_t *st) {
    *st = ((*st) * LCG_MUL + LCG_INC) & MASK32;
    return (uint32_t)(*st);
}

static Fp256 rng_u256(uint64_t *st, uint32_t top_mask, uint32_t low_or) {
    uint32_t w[8];
    for (int i = 0; i < 8; i++) {
        w[i] = lcg_next(st);
    }
    w[0] |= low_or;
    w[7] &= top_mask;
    Fp256 r;
    r.l[0] = (uint64_t)w[0] | ((uint64_t)w[1] << 32);
    r.l[1] = (uint64_t)w[2] | ((uint64_t)w[3] << 32);
    r.l[2] = (uint64_t)w[4] | ((uint64_t)w[5] << 32);
    r.l[3] = (uint64_t)w[6] | ((uint64_t)w[7] << 32);
    return r;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    long acc = 0;
    int ok = (*s != '\0');
    for (; *s != '\0' && ok; s++) {
        int d = (int)(unsigned char)(*s) - 48;
        if (d >= 0 && d <= 9 && acc <= 1000000) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int fp_rounds = BASE_FP_ROUNDS * scale;
    int ec_muls = BASE_EC_MULS * scale;

    JacPt gen = {GX_MONT, GY_MONT, FP_ONE, 0};
    AffPt gen_aff = {GX_MONT, GY_MONT, 0};
    int on_curve = aff_on_curve(gen_aff);
    int order_inf = ec_scalar_mul(gen, N_MOD).inf;

    uint64_t sk1 = SEED_K1;
    uint64_t sk2 = SEED_K2;
    Fp256 k1 = rng_u256(&sk1, 0x0fffffffU, 1U);
    Fp256 k2 = rng_u256(&sk2, 0x0fffffffU, 1U);
    Fp256 k12 = fp_add_raw(k1, k2);
    AffPt p12 = ec_to_affine(ec_add(ec_scalar_mul(gen, k1), ec_scalar_mul(gen, k2)));
    AffPt psum = ec_to_affine(ec_scalar_mul(gen, k12));
    int hom_eq = (!p12.inf && !psum.inf && fp_eq(p12.x, psum.x) && fp_eq(p12.y, psum.y)) ? 1 : 0;
    int inv_ok = fp_eq(fp_mul(GY_MONT, fp_inv(GY_MONT)), FP_ONE) ? 1 : 0;

    uint64_t rng = SEED_INIT;
    Fp256 st[FP_STATE_LEN];
    for (int i = 0; i < FP_STATE_LEN; i++) {
        st[i] = fp_to_mont(rng_u256(&rng, 0x1fffffffU, 1U));
    }
    for (int r = 0; r < fp_rounds; r++) {
        int i0 = r & 15;
        int i1 = (r + 5) & 15;
        int i2 = (r + 11) & 15;
        int i3 = (r + 3) & 15;
        Fp256 prod = fp_mul(st[i0], st[i1]);
        Fp256 sq = fp_sqr(st[i2]);
        Fp256 acc = fp_add(prod, sq);
        Fp256 diff = fp_sub(acc, st[i3]);
        st[i0] = fp_add(diff, FP_ONE);
    }
    uint64_t fp_fnv = FNV_OFFSET_BASIS;
    for (int i = 0; i < FP_STATE_LEN; i++) {
        fp_fnv = fnv64_fp(fp_fnv, fp_from_mont(st[i]));
    }

    JacPt cur = gen;
    JacPt sum_pt = jac_inf();
    int ec_adds = 0;
    int affine_checks = 0;
    uint64_t ec_fnv = FNV_OFFSET_BASIS;
    for (int i = 0; i < ec_muls; i++) {
        Fp256 k = rng_u256(&rng, 0x1fffffffU, 1U);
        JacPt pt = ec_scalar_mul(cur, k);
        sum_pt = ec_add(sum_pt, pt);
        cur = ec_add(cur, pt);
        ec_adds += 2;
        if ((i & 7) == 7) {
            AffPt aff = ec_to_affine(pt);
            affine_checks += aff_on_curve(aff);
            ec_fnv = fnv64_fp(ec_fnv, fp_from_mont(aff.x));
            ec_fnv = fnv64_fp(ec_fnv, fp_from_mont(aff.y));
        }
    }
    AffPt sum_aff = ec_to_affine(sum_pt);
    affine_checks += aff_on_curve(sum_aff);
    Fp256 sum_x = fp_from_mont(sum_aff.x);
    Fp256 sum_y = fp_from_mont(sum_aff.y);
    ec_fnv = fnv64_fp(ec_fnv, sum_x);
    ec_fnv = fnv64_fp(ec_fnv, sum_y);

    printf("crypto_fp256_mont_ec_add scale=%d fp_rounds=%d ec_muls=%d ec_adds=%d\n",
           scale, fp_rounds, ec_muls, ec_adds);
    printf("selftest on_curve=%d order_inf=%d hom_eq=%d inv_ok=%d affine_checks=%d\n",
           on_curve, order_inf, hom_eq, inv_ok, affine_checks);
    printf("result fp_fnv64=%016llx ec_fnv64=%016llx sum_x_lo=%016llx sum_y_lo=%016llx\n",
           (unsigned long long)fp_fnv, (unsigned long long)ec_fnv,
           (unsigned long long)sum_x.l[0], (unsigned long long)sum_y.l[0]);
    return 0;
}
