/*
 * Deterministic NIST P-256 (secp256r1) ECDSA Batch Signature Verification Benchmark (C99).
 * 4x64-bit Montgomery arithmetic mod p and mod n, Jacobian (a = -3) point doubling & addition,
 * 4-bit windowed base-point scalar multiplication, Shamir's simultaneous double scalar mul,
 * RFC 6979 A.2.5 known-answer self-test, and deterministic chained batch sign/verify.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

__extension__ typedef unsigned __int128 u128;

typedef struct {
    uint64_t v[4];
} U256;

typedef struct {
    U256 x;
    U256 y;
    U256 z;
    int inf;
} JacPt;

typedef struct {
    U256 x;
    U256 y;
} AffPt;

/* NIST P-256 field prime p = 2^256 - 2^224 + 2^192 + 2^96 - 1 */
static const U256 P_MOD = {{
    0xffffffffffffffffULL, 0x00000000ffffffffULL,
    0x0000000000000000ULL, 0xffffffff00000001ULL
}};

/* NIST P-256 curve order n */
static const U256 N_MOD = {{
    0xf3b9cac2fc632551ULL, 0xbce6faada7179e84ULL,
    0xffffffffffffffffULL, 0xffffffff00000000ULL
}};

/* Montgomery constants for R = 2^256 */
static const uint64_t P_INV64 = 0x0000000000000001ULL;
static const uint64_t N_INV64 = 0xccd1c8aaee00bc4fULL;

static const U256 FP_ONE = {{
    0x0000000000000001ULL, 0xffffffff00000000ULL,
    0xffffffffffffffffULL, 0x00000000fffffffeULL
}};

static const U256 FN_ONE = {{
    0x0c46353d039cdaafULL, 0x4319055258e8617bULL,
    0x0000000000000000ULL, 0x00000000ffffffffULL
}};

static const U256 FN_R2 = {{
    0x83244c95be79eea2ULL, 0x4699799c49bd6fa6ULL,
    0x2845b2392b6bec59ULL, 0x66e12d94f3d95620ULL
}};

static const U256 B_MONT = {{
    0xd89cdf6229c4bddfULL, 0xacf005cd78843090ULL,
    0xe5a220abf7212ed6ULL, 0xdc30061d04874834ULL
}};

static const U256 GX_MONT = {{
    0x79e730d418a9143cULL, 0x75ba95fc5fedb601ULL,
    0x79fb732b77622510ULL, 0x18905f76a53755c6ULL
}};

static const U256 GY_MONT = {{
    0xddf25357ce95560aULL, 0x8b4ab8e4ba19e45cULL,
    0xd2e88688dd21f325ULL, 0x8571ff1825885d85ULL
}};

static const U256 P_M2 = {{
    0xfffffffffffffffdULL, 0x00000000ffffffffULL,
    0x0000000000000000ULL, 0xffffffff00000001ULL
}};

static const U256 N_M2 = {{
    0xf3b9cac2fc63254fULL, 0xbce6faada7179e84ULL,
    0xffffffffffffffffULL, 0xffffffff00000000ULL
}};

static const U256 U256_ONE = {{1ULL, 0ULL, 0ULL, 0ULL}};

static int u256_is_zero(U256 a) {
    return (a.v[0] | a.v[1] | a.v[2] | a.v[3]) == 0ULL;
}

static int u256_eq(U256 a, U256 b) {
    return ((a.v[0] ^ b.v[0]) | (a.v[1] ^ b.v[1]) | (a.v[2] ^ b.v[2]) | (a.v[3] ^ b.v[3])) == 0ULL;
}

static int u256_cmp(U256 a, U256 b) {
    for (int i = 3; i >= 0; i--) {
        if (a.v[i] < b.v[i]) return -1;
        if (a.v[i] > b.v[i]) return 1;
    }
    return 0;
}

static int u256_bit(U256 a, int idx) {
    return (int)((a.v[idx >> 6] >> (idx & 63)) & 1ULL);
}

static U256 u256_from_be(const uint8_t b[32]) {
    U256 r;
    for (int i = 0; i < 4; i++) {
        int o = (3 - i) * 8;
        r.v[i] = ((uint64_t)b[o] << 56) | ((uint64_t)b[o + 1] << 48) |
                 ((uint64_t)b[o + 2] << 40) | ((uint64_t)b[o + 3] << 32) |
                 ((uint64_t)b[o + 4] << 24) | ((uint64_t)b[o + 5] << 16) |
                 ((uint64_t)b[o + 6] << 8) | (uint64_t)b[o + 7];
    }
    return r;
}

#ifndef ECDSA_P256_VERIFY_NO_MAIN
static void u256_to_be(U256 a, uint8_t out[32]) {
    for (int i = 0; i < 4; i++) {
        int o = (3 - i) * 8;
        uint64_t w = a.v[i];
        out[o] = (uint8_t)(w >> 56);
        out[o + 1] = (uint8_t)(w >> 48);
        out[o + 2] = (uint8_t)(w >> 40);
        out[o + 3] = (uint8_t)(w >> 32);
        out[o + 4] = (uint8_t)(w >> 24);
        out[o + 5] = (uint8_t)(w >> 16);
        out[o + 6] = (uint8_t)(w >> 8);
        out[o + 7] = (uint8_t)w;
    }
}
#endif

static U256 mod_add(U256 a, U256 b, U256 mod) {
    U256 s;
    u128 c = 0;
    for (int i = 0; i < 4; i++) {
        c = (u128)a.v[i] + b.v[i] + c;
        s.v[i] = (uint64_t)c;
        c >>= 64;
    }
    if (c != 0 || u256_cmp(s, mod) >= 0) {
        u128 bw = 0;
        for (int i = 0; i < 4; i++) {
            u128 d = (u128)s.v[i] - mod.v[i] - bw;
            s.v[i] = (uint64_t)d;
            bw = (d >> 127) & 1;
        }
    }
    return s;
}

static U256 mod_sub(U256 a, U256 b, U256 mod) {
    U256 d;
    u128 bw = 0;
    for (int i = 0; i < 4; i++) {
        u128 x = (u128)a.v[i] - b.v[i] - bw;
        d.v[i] = (uint64_t)x;
        bw = (x >> 127) & 1;
    }
    if (bw != 0) {
        u128 c = 0;
        for (int i = 0; i < 4; i++) {
            c = (u128)d.v[i] + mod.v[i] + c;
            d.v[i] = (uint64_t)c;
            c >>= 64;
        }
    }
    return d;
}

/* 4x64-bit CIOS Montgomery multiplication: a * b * 2^(-256) mod m */
static U256 mont_mul(U256 a, U256 b, U256 mod, uint64_t inv64) {
    uint64_t t[5] = {0, 0, 0, 0, 0};
    uint64_t t5 = 0;
    for (int i = 0; i < 4; i++) {
        u128 c = 0;
        uint64_t ai = a.v[i];
        for (int j = 0; j < 4; j++) {
            c = (u128)t[j] + (u128)ai * b.v[j] + c;
            t[j] = (uint64_t)c;
            c >>= 64;
        }
        c += t[4];
        t[4] = (uint64_t)c;
        t5 = (uint64_t)(c >> 64);

        uint64_t m = t[0] * inv64;
        c = ((u128)t[0] + (u128)m * mod.v[0]) >> 64;
        for (int j = 1; j < 4; j++) {
            c = (u128)t[j] + (u128)m * mod.v[j] + c;
            t[j - 1] = (uint64_t)c;
            c >>= 64;
        }
        c += t[4];
        t[3] = (uint64_t)c;
        t[4] = t5 + (uint64_t)(c >> 64);
    }
    U256 r = {{t[0], t[1], t[2], t[3]}};
    if (t[4] != 0 || u256_cmp(r, mod) >= 0) {
        u128 bw = 0;
        for (int i = 0; i < 4; i++) {
            u128 d = (u128)r.v[i] - mod.v[i] - bw;
            r.v[i] = (uint64_t)d;
            bw = (d >> 127) & 1;
        }
    }
    return r;
}

static U256 mont_pow(U256 base, U256 exp, U256 mod, uint64_t inv64, U256 one) {
    U256 acc = one;
    for (int i = 255; i >= 0; i--) {
        acc = mont_mul(acc, acc, mod, inv64);
        if (u256_bit(exp, i)) {
            acc = mont_mul(acc, base, mod, inv64);
        }
    }
    return acc;
}

static U256 fp_add(U256 a, U256 b) { return mod_add(a, b, P_MOD); }
static U256 fp_sub(U256 a, U256 b) { return mod_sub(a, b, P_MOD); }
static U256 fp_mul(U256 a, U256 b) { return mont_mul(a, b, P_MOD, P_INV64); }
static U256 fp_sqr(U256 a) { return mont_mul(a, a, P_MOD, P_INV64); }
static U256 fp_from_mont(U256 a) { return fp_mul(a, U256_ONE); }
static U256 fp_inv(U256 a) { return mont_pow(a, P_M2, P_MOD, P_INV64, FP_ONE); }

static U256 fn_add(U256 a, U256 b) { return mod_add(a, b, N_MOD); }
static U256 fn_mul(U256 a, U256 b) { return mont_mul(a, b, N_MOD, N_INV64); }
static U256 fn_to_mont(U256 a) { return fn_mul(a, FN_R2); }
static U256 fn_from_mont(U256 a) { return fn_mul(a, U256_ONE); }
static U256 fn_inv(U256 a) { return mont_pow(a, N_M2, N_MOD, N_INV64, FN_ONE); }

static JacPt jac_inf(void) {
    JacPt p;
    memset(&p, 0, sizeof(p));
    p.inf = 1;
    return p;
}

static JacPt jac_from_aff(AffPt a) {
    JacPt p;
    p.x = a.x;
    p.y = a.y;
    p.z = FP_ONE;
    p.inf = 0;
    return p;
}

/* Jacobian point doubling for a = -3 (P-256) */
static JacPt jac_dbl(JacPt p) {
    if (p.inf || u256_is_zero(p.y)) return jac_inf();
    U256 delta = fp_sqr(p.z);
    U256 gamma = fp_sqr(p.y);
    U256 beta = fp_mul(p.x, gamma);
    U256 t1 = fp_sub(p.x, delta);
    U256 t2 = fp_add(p.x, delta);
    U256 t3 = fp_mul(t1, t2);
    U256 alpha = fp_add(fp_add(t3, t3), t3);
    U256 b2 = fp_add(beta, beta);
    U256 b4 = fp_add(b2, b2);
    U256 b8 = fp_add(b4, b4);
    U256 x3 = fp_sub(fp_sqr(alpha), b8);
    U256 yz = fp_mul(p.y, p.z);
    U256 z3 = fp_add(yz, yz);
    U256 g2 = fp_sqr(gamma);
    U256 g4 = fp_add(g2, g2);
    U256 g8 = fp_add(g4, g4);
    U256 g8_2 = fp_add(g8, g8);
    U256 y3 = fp_sub(fp_mul(alpha, fp_sub(b4, x3)), g8_2);
    JacPt r = {x3, y3, z3, 0};
    return r;
}

/* Complete Jacobian point addition */
static JacPt jac_add(JacPt p, JacPt q) {
    if (p.inf) return q;
    if (q.inf) return p;
    U256 z1z1 = fp_sqr(p.z);
    U256 z2z2 = fp_sqr(q.z);
    U256 u1 = fp_mul(p.x, z2z2);
    U256 u2 = fp_mul(q.x, z1z1);
    U256 s1 = fp_mul(p.y, fp_mul(q.z, z2z2));
    U256 s2 = fp_mul(q.y, fp_mul(p.z, z1z1));
    U256 h = fp_sub(u2, u1);
    U256 r = fp_sub(s2, s1);
    if (u256_is_zero(h)) {
        if (u256_is_zero(r)) return jac_dbl(p);
        return jac_inf();
    }
    U256 hh = fp_sqr(h);
    U256 hhh = fp_mul(h, hh);
    U256 v = fp_mul(u1, hh);
    U256 x3 = fp_sub(fp_sub(fp_sqr(r), hhh), fp_add(v, v));
    U256 y3 = fp_sub(fp_mul(r, fp_sub(v, x3)), fp_mul(s1, hhh));
    U256 z3 = fp_mul(h, fp_mul(p.z, q.z));
    JacPt res = {x3, y3, z3, 0};
    return res;
}

static int jac_to_aff(JacPt p, AffPt *out) {
    if (p.inf || u256_is_zero(p.z)) return 0;
    U256 zi = fp_inv(p.z);
    U256 zi2 = fp_sqr(zi);
    U256 zi3 = fp_mul(zi2, zi);
    out->x = fp_mul(p.x, zi2);
    out->y = fp_mul(p.y, zi3);
    return 1;
}

/* 4-bit windowed scalar multiplication using precomputed table [0..15] * G */
static JacPt jac_mul_tab(U256 k, const JacPt tab[16]) {
    JacPt acc = jac_inf();
    for (int i = 63; i >= 0; i--) {
        acc = jac_dbl(jac_dbl(jac_dbl(jac_dbl(acc))));
        int nib = (int)((k.v[i >> 4] >> ((i & 15) * 4)) & 15ULL);
        if (nib != 0) acc = jac_add(acc, tab[nib]);
    }
    return acc;
}

/* Shamir's trick: simultaneous u1 * G + u2 * Q */
static JacPt jac_mul2(U256 u1, JacPt g, U256 u2, JacPt q) {
    JacPt gq = jac_add(g, q);
    JacPt acc = jac_inf();
    for (int i = 255; i >= 0; i--) {
        acc = jac_dbl(acc);
        int b1 = u256_bit(u1, i);
        int b2 = u256_bit(u2, i);
        if (b1 && b2) acc = jac_add(acc, gq);
        else if (b1) acc = jac_add(acc, g);
        else if (b2) acc = jac_add(acc, q);
    }
    return acc;
}

static int on_curve_mont(AffPt q) {
    U256 y2 = fp_sqr(q.y);
    U256 x2 = fp_sqr(q.x);
    U256 x3 = fp_mul(x2, q.x);
    U256 x3_3x = fp_sub(x3, fp_add(fp_add(q.x, q.x), q.x));
    U256 rhs = fp_add(x3_3x, B_MONT);
    return u256_eq(y2, rhs);
}

static U256 reduce_mod_n(U256 x) {
    if (u256_cmp(x, N_MOD) >= 0) {
        return mod_sub(x, N_MOD, N_MOD);
    }
    return x;
}

static int ecdsa_sign(U256 d, U256 z, U256 k, const JacPt gtab[16], U256 *r_out, U256 *s_out) {
    AffPt rp;
    if (!jac_to_aff(jac_mul_tab(k, gtab), &rp)) return 0;
    U256 r = reduce_mod_n(fp_from_mont(rp.x));
    if (u256_is_zero(r)) return 0;
    U256 km = fn_to_mont(k);
    U256 zm = fn_to_mont(reduce_mod_n(z));
    U256 rm = fn_to_mont(r);
    U256 dm = fn_to_mont(d);
    U256 sm = fn_mul(fn_inv(km), fn_add(zm, fn_mul(rm, dm)));
    U256 s = fn_from_mont(sm);
    if (u256_is_zero(s)) return 0;
    *r_out = r;
    *s_out = s;
    return 1;
}

static int ecdsa_verify(AffPt q_mont, U256 z, U256 r, U256 s, JacPt g_pt) {
    if (u256_is_zero(r) || u256_cmp(r, N_MOD) >= 0) return 0;
    if (u256_is_zero(s) || u256_cmp(s, N_MOD) >= 0) return 0;
    if (!on_curve_mont(q_mont)) return 0;
    U256 w = fn_inv(fn_to_mont(s));
    U256 u1 = fn_from_mont(fn_mul(fn_to_mont(reduce_mod_n(z)), w));
    U256 u2 = fn_from_mont(fn_mul(fn_to_mont(r), w));
    AffPt pt;
    if (!jac_to_aff(jac_mul2(u1, g_pt, u2, jac_from_aff(q_mont)), &pt)) return 0;
    U256 x = reduce_mod_n(fp_from_mont(pt.x));
    return u256_eq(x, r);
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return 0;
}

static U256 u256_from_hex(const char *s) {
    uint8_t b[32];
    for (int i = 0; i < 32; i++) {
        b[i] = (uint8_t)((hex_val(s[i * 2]) << 4) | hex_val(s[i * 2 + 1]));
    }
    return u256_from_be(b);
}

static int run_kat_self_test(U256 d_kat, U256 qx_kat, U256 qy_kat,
                             U256 z_kat, U256 k_kat, U256 r_kat, U256 s_kat,
                             const JacPt gtab[16], JacPt g_pt) {
    AffPt q_kat_m = {{{0ULL, 0ULL, 0ULL, 0ULL}}, {{0ULL, 0ULL, 0ULL, 0ULL}}};
    if (!jac_to_aff(jac_mul_tab(d_kat, gtab), &q_kat_m)) {
        return 0;
    }
    if (!u256_eq(fp_from_mont(q_kat_m.x), qx_kat) ||
        !u256_eq(fp_from_mont(q_kat_m.y), qy_kat)) {
        return 0;
    }
    U256 r_got = {{0ULL, 0ULL, 0ULL, 0ULL}};
    U256 s_got = {{0ULL, 0ULL, 0ULL, 0ULL}};
    if (!ecdsa_sign(d_kat, z_kat, k_kat, gtab, &r_got, &s_got)) {
        return 0;
    }
    if (!u256_eq(r_got, r_kat) || !u256_eq(s_got, s_kat)) {
        return 0;
    }
    if (!ecdsa_verify(q_kat_m, z_kat, r_got, s_got, g_pt)) {
        return 0;
    }
    U256 s_bad_kat = s_got;
    s_bad_kat.v[0] ^= 1ULL;
    if (ecdsa_verify(q_kat_m, z_kat, r_got, s_bad_kat, g_pt)) {
        return 0;
    }
    return 1;
}

#ifndef ECDSA_P256_VERIFY_NO_MAIN
static uint64_t fnv64_bytes(uint64_t h, const uint8_t *b, int n) {
    for (int i = 0; i < n; i++) {
        h ^= (uint64_t)b[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static void derive_scalar_bytes(const uint8_t st_r[32], const uint8_t st_s[32],
                                int idx, int tag, uint8_t out[32]) {
    for (int i = 0; i < 32; i++) {
        int raw = (idx * 37 + tag * 97 + i * 29 + (int)st_r[i] * 7 +
                   (int)st_s[(i + 13) & 31] * 11 + 19) & 255;
        if (i == 0) raw &= 127;
        else if (i == 31) raw |= 1;
        out[i] = (uint8_t)raw;
    }
}

static void print_hex(const uint8_t *b, int n) {
    static const char hd[] = "0123456789abcdef";
    for (int i = 0; i < n; i++) {
        putchar(hd[b[i] >> 4]);
        putchar(hd[b[i] & 15]);
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int num_sigs = scale * 16;

    AffPt g_aff = {GX_MONT, GY_MONT};
    JacPt g_pt = jac_from_aff(g_aff);
    JacPt gtab[16];
    gtab[0] = jac_inf();
    gtab[1] = g_pt;
    for (int i = 2; i < 16; i++) gtab[i] = jac_add(gtab[i - 1], g_pt);

    /* RFC 6979 Appendix A.2.5 known-answer self-test */
    U256 d_kat = u256_from_hex("c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721");
    U256 qx_kat = u256_from_hex("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    U256 qy_kat = u256_from_hex("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
    U256 z_kat = u256_from_hex("af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf");
    U256 k_kat = u256_from_hex("a6e3c57dd01abe90086538398355dd4c3b17aa873382b0f24d6129493d8aad60");
    U256 r_kat = u256_from_hex("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    U256 s_kat = u256_from_hex("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");

    if (!run_kat_self_test(d_kat, qx_kat, qy_kat, z_kat, k_kat, r_kat, s_kat, gtab, g_pt)) {
        return 1;
    }
    int kat_pass = 1;

    uint8_t st_r[32], st_s[32], last_qx[32];
    u256_to_be(r_kat, st_r);
    u256_to_be(s_kat, st_s);
    memset(last_qx, 0, sizeof(last_qx));

    int verified = 0;
    int rejected = 0;
    uint64_t ck = 14695981039346656037ULL;

    for (int idx = 0; idx < num_sigs; idx++) {
        uint8_t db[32], zb[32], kb[32];
        derive_scalar_bytes(st_r, st_s, idx, 0, db);
        derive_scalar_bytes(st_r, st_s, idx, 1, zb);
        derive_scalar_bytes(st_r, st_s, idx, 2, kb);
        U256 d = u256_from_be(db);
        U256 z = u256_from_be(zb);
        U256 k = u256_from_be(kb);

        AffPt q_m = {{{0ULL, 0ULL, 0ULL, 0ULL}}, {{0ULL, 0ULL, 0ULL, 0ULL}}};
        if (!jac_to_aff(jac_mul_tab(d, gtab), &q_m)) {
            return 1;
        }
        U256 r_sig = {{0ULL, 0ULL, 0ULL, 0ULL}};
        U256 s_sig = {{0ULL, 0ULL, 0ULL, 0ULL}};
        if (!ecdsa_sign(d, z, k, gtab, &r_sig, &s_sig)) {
            return 1;
        }
        if (ecdsa_verify(q_m, z, r_sig, s_sig, g_pt)) verified++;

        if ((idx & 3) == 3) {
            U256 s_tamper = s_sig;
            s_tamper.v[0] ^= 1ULL;
            if (u256_is_zero(s_tamper)) s_tamper.v[0] = 2ULL;
            if (!ecdsa_verify(q_m, z, r_sig, s_tamper, g_pt)) rejected++;
        }

        uint8_t qxb[32], qyb[32];
        u256_to_be(fp_from_mont(q_m.x), qxb);
        u256_to_be(fp_from_mont(q_m.y), qyb);
        u256_to_be(r_sig, st_r);
        u256_to_be(s_sig, st_s);
        memcpy(last_qx, qxb, 32);

        ck = fnv64_bytes(ck, qxb, 32);
        ck = fnv64_bytes(ck, qyb, 32);
        ck = fnv64_bytes(ck, st_r, 32);
        ck = fnv64_bytes(ck, st_s, 32);
    }

    int verifies = num_sigs + (num_sigs / 4);
    printf("ecdsa_p256_verify scale=%d sigs=%d verifies=%d kat_pass=%d\n",
           scale, num_sigs, verifies, kat_pass);
    printf("result verified=%d rejected=%d last_qx=", verified, rejected);
    print_hex(last_qx, 32);
    printf(" last_r_lo=");
    print_hex(st_r, 16);
    printf(" fnv64=%016llx\n", (unsigned long long)ck);

    return (kat_pass == 1 && verified == num_sigs && rejected == num_sigs / 4) ? 0 : 1;
}
#endif
