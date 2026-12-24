/* Deterministic SM2 (sm2p256v1, GM/T 0003.2-2012) ECC Scalar Multiplication Benchmark.
 * 9x29-bit Montgomery arithmetic mod p, constant-time Montgomery ladder, 4-bit windowed
 * base-point Jacobian mul, Shamir double-scalar cross-check, and affine curve verification.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define M29 ((int64_t)536870911LL)

typedef struct {
    int64_t l[9];
} Fe;

typedef struct {
    Fe x;
    Fe y;
    Fe z;
    int64_t inf;
} JacPt;

typedef struct {
    Fe x;
    Fe y;
    int64_t ok;
} AffPt;

static const Fe P_MOD = {
    {536870911LL, 536870911LL, 63LL, 536870400LL, 536870911LL,
     536870911LL, 536870911LL, 534773759LL, 16777215LL}
};
static const Fe N_M1 = {
    {433406242LL, 501194825LL, 293685972LL, 129947203LL, 536868640LL,
     536870911LL, 536870911LL, 534773759LL, 16777215LL}
};
static const Fe P_M2 = {
    {536870909LL, 536870911LL, 63LL, 536870400LL, 536870911LL,
     536870911LL, 536870911LL, 534773759LL, 16777215LL}
};
static const Fe FP_ONE = {
    {32LL, 0LL, 536868864LL, 16383LL, 0LL, 0LL, 0LL, 67108864LL, 0LL}
};
static const Fe B_MONT = {
    {404465732LL, 305161003LL, 163404678LL, 233226861LL, 410575774LL,
     352709201LL, 69811392LL, 57181067LL, 8518705LL}
};
static const Fe GX_MONT = {
    {50353106LL, 311005428LL, 369262217LL, 8100649LL, 126254323LL,
     429572684LL, 48976118LL, 499582188LL, 2281291LL}
};
static const Fe GY_MONT = {
    {94485420LL, 357456188LL, 347067145LL, 425605964LL, 301040619LL,
     275178148LL, 516335229LL, 327638230LL, 7974074LL}
};
static const Fe FE_ONE_RAW = {{1LL, 0LL, 0LL, 0LL, 0LL, 0LL, 0LL, 0LL, 0LL}};
static const Fe FE_ZERO = {{0LL, 0LL, 0LL, 0LL, 0LL, 0LL, 0LL, 0LL, 0LL}};

static inline int64_t m29(int64_t x) { return x & M29; }

static inline int64_t fe_is_zero(Fe a) {
    int64_t s = a.l[0] + a.l[1] + a.l[2] + a.l[3] + a.l[4]
                + a.l[5] + a.l[6] + a.l[7] + a.l[8];
    return s == 0 ? 1 : 0;
}

static inline int64_t fe_eq(Fe a, Fe b) {
    for (int i = 0; i < 9; i++) {
        if (a.l[i] != b.l[i]) return 0;
    }
    return 1;
}

static inline int64_t fe_ge(Fe a, Fe b) {
    for (int i = 8; i >= 0; i--) {
        if (a.l[i] != b.l[i]) return a.l[i] > b.l[i] ? 1 : 0;
    }
    return 1;
}

static inline int64_t fe_bit(Fe a, int idx) {
    return (a.l[idx / 29] >> (idx % 29)) & 1;
}

static inline int64_t fe_nib(Fe a, int idx) {
    int bo = idx * 4;
    int li = bo / 29;
    int sh = bo % 29;
    int64_t v0 = (li >= 0 && li < 9) ? a.l[li] : 0;
    int64_t v1 = (li + 1 < 9) ? a.l[li + 1] : 0;
    int64_t hi = (sh > 25) ? (v1 << (29 - sh)) : 0;
    return ((v0 >> sh) | hi) & 15;
}

static inline Fe fe_select(Fe a, Fe b, int64_t sel) {
    uint64_t mask = (uint64_t)(0LL - sel);
    Fe out;
    for (int i = 0; i < 9; i++) {
        uint64_t ua = (uint64_t)a.l[i];
        uint64_t ub = (uint64_t)b.l[i];
        out.l[i] = (int64_t)(ua ^ ((ua ^ ub) & mask));
    }
    return out;
}

static inline JacPt jac_inf(void) {
    JacPt p;
    p.x = FE_ZERO;
    p.y = FE_ZERO;
    p.z = FE_ZERO;
    p.inf = 1;
    return p;
}

static inline JacPt jac_select(JacPt a, JacPt b, int64_t sel) {
    uint64_t mask = (uint64_t)(0LL - sel);
    JacPt out;
    out.x = fe_select(a.x, b.x, sel);
    out.y = fe_select(a.y, b.y, sel);
    out.z = fe_select(a.z, b.z, sel);
    out.inf = (int64_t)((uint64_t)a.inf ^ (((uint64_t)a.inf ^ (uint64_t)b.inf) & mask));
    return out;
}

static inline void jac_cswap(JacPt *a, JacPt *b, int64_t bit) {
    JacPt na = jac_select(*a, *b, bit);
    JacPt nb = jac_select(*b, *a, bit);
    *a = na;
    *b = nb;
}

static inline Fe fe_add_raw(Fe a, Fe b) {
    Fe r;
    int64_t c = 0;
    for (int i = 0; i < 8; i++) {
        int64_t s = a.l[i] + b.l[i] + c;
        r.l[i] = m29(s);
        c = s >> 29;
    }
    r.l[8] = a.l[8] + b.l[8] + c;
    return r;
}

static inline Fe fe_sub_raw(Fe a, Fe b) {
    Fe r;
    int64_t c = 0;
    for (int i = 0; i < 8; i++) {
        int64_t d = a.l[i] - b.l[i] - c;
        c = d < 0 ? 1 : 0;
        r.l[i] = m29(d);
    }
    r.l[8] = a.l[8] - b.l[8] - c;
    return r;
}

static inline Fe fp_add(Fe a, Fe b) {
    Fe s = fe_add_raw(a, b);
    return fe_ge(s, P_MOD) ? fe_sub_raw(s, P_MOD) : s;
}

static inline Fe fp_sub(Fe a, Fe b) {
    return fe_ge(a, b) ? fe_sub_raw(a, b) : fe_sub_raw(fe_add_raw(a, P_MOD), b);
}

static inline Fe mont_step(Fe t, int64_t ai, Fe b) {
    int64_t u0 = t.l[0] + ai * b.l[0];
    int64_t u1 = t.l[1] + ai * b.l[1] + (u0 >> 29);
    int64_t u2 = t.l[2] + ai * b.l[2] + (u1 >> 29);
    int64_t u3 = t.l[3] + ai * b.l[3] + (u2 >> 29);
    int64_t u4 = t.l[4] + ai * b.l[4] + (u3 >> 29);
    int64_t u5 = t.l[5] + ai * b.l[5] + (u4 >> 29);
    int64_t u6 = t.l[6] + ai * b.l[6] + (u5 >> 29);
    int64_t u7 = t.l[7] + ai * b.l[7] + (u6 >> 29);
    int64_t u8 = t.l[8] + ai * b.l[8] + (u7 >> 29);
    int64_t t9 = u8 >> 29;
    int64_t x0 = m29(u0), x1 = m29(u1), x2 = m29(u2), x3 = m29(u3);
    int64_t x4 = m29(u4), x5 = m29(u5), x6 = m29(u6), x7 = m29(u7), x8 = m29(u8);
    int64_t m = x0;
    int64_t c0 = (x0 + m * P_MOD.l[0]) >> 29;
    int64_t v1 = x1 + m * P_MOD.l[1] + c0;
    int64_t v2 = x2 + m * P_MOD.l[2] + (v1 >> 29);
    int64_t v3 = x3 + m * P_MOD.l[3] + (v2 >> 29);
    int64_t v4 = x4 + m * P_MOD.l[4] + (v3 >> 29);
    int64_t v5 = x5 + m * P_MOD.l[5] + (v4 >> 29);
    int64_t v6 = x6 + m * P_MOD.l[6] + (v5 >> 29);
    int64_t v7 = x7 + m * P_MOD.l[7] + (v6 >> 29);
    int64_t v8 = x8 + m * P_MOD.l[8] + (v7 >> 29);
    int64_t v9 = t9 + (v8 >> 29);
    Fe out = {{m29(v1), m29(v2), m29(v3), m29(v4), m29(v5),
               m29(v6), m29(v7), m29(v8), m29(v9)}};
    return out;
}

static Fe fp_mul(Fe a, Fe b) {
    Fe t = FE_ZERO;
    for (int i = 0; i < 9; i++) {
        t = mont_step(t, a.l[i], b);
    }
    return fe_ge(t, P_MOD) ? fe_sub_raw(t, P_MOD) : t;
}

static inline Fe fp_sqr(Fe a) { return fp_mul(a, a); }

static inline Fe fp_from_mont(Fe a) { return fp_mul(a, FE_ONE_RAW); }

static Fe fp_inv(Fe a) {
    Fe acc = FP_ONE;
    for (int i = 0; i < 256; i++) {
        Fe sq = fp_sqr(acc);
        acc = fe_bit(P_M2, 255 - i) ? fp_mul(sq, a) : sq;
    }
    return acc;
}

static inline JacPt jac_from_aff(AffPt a) {
    JacPt p;
    p.x = a.x;
    p.y = a.y;
    p.z = FP_ONE;
    p.inf = 0;
    return p;
}

static JacPt jac_dbl_ct(JacPt p) {
    Fe delta = fp_sqr(p.z);
    Fe gamma = fp_sqr(p.y);
    Fe beta = fp_mul(p.x, gamma);
    Fe t3 = fp_mul(fp_sub(p.x, delta), fp_add(p.x, delta));
    Fe alpha = fp_add(fp_add(t3, t3), t3);
    Fe b2 = fp_add(beta, beta);
    Fe b4 = fp_add(b2, b2);
    Fe x3 = fp_sub(fp_sqr(alpha), fp_add(b4, b4));
    Fe yz = fp_mul(p.y, p.z);
    Fe z3 = fp_add(yz, yz);
    Fe g2 = fp_sqr(gamma);
    Fe g4 = fp_add(g2, g2);
    Fe g8 = fp_add(g4, g4);
    Fe y3 = fp_sub(fp_mul(alpha, fp_sub(b4, x3)), fp_add(g8, g8));
    JacPt res = {x3, y3, z3, 0};
    int64_t is_inf = (p.inf | fe_is_zero(p.y)) ? 1 : 0;
    return jac_select(res, jac_inf(), is_inf);
}

static JacPt jac_add_ct(JacPt p, JacPt q) {
    Fe z1z1 = fp_sqr(p.z);
    Fe z2z2 = fp_sqr(q.z);
    Fe u1 = fp_mul(p.x, z2z2);
    Fe u2 = fp_mul(q.x, z1z1);
    Fe s1 = fp_mul(p.y, fp_mul(q.z, z2z2));
    Fe s2 = fp_mul(q.y, fp_mul(p.z, z1z1));
    Fe h = fp_sub(u2, u1);
    Fe r = fp_sub(s2, s1);
    int64_t hz = fe_is_zero(h);
    int64_t rz = fe_is_zero(r);
    Fe hh = fp_sqr(h);
    Fe hhh = fp_mul(h, hh);
    Fe v = fp_mul(u1, hh);
    Fe x3 = fp_sub(fp_sub(fp_sqr(r), hhh), fp_add(v, v));
    Fe y3 = fp_sub(fp_mul(r, fp_sub(v, x3)), fp_mul(s1, hhh));
    Fe z3 = fp_mul(h, fp_mul(p.z, q.z));
    JacPt gen = {x3, y3, z3, 0};
    JacPt r0 = jac_select(gen, jac_inf(), hz);
    JacPt r1 = jac_select(r0, p, q.inf);
    JacPt r2 = jac_select(r1, q, p.inf);
    if (p.inf == 0 && q.inf == 0 && hz == 1 && rz == 1) {
        return jac_dbl_ct(p);
    }
    return r2;
}

static AffPt jac_to_aff(JacPt p) {
    AffPt out = {FE_ZERO, FE_ZERO, 0};
    if (p.inf || fe_is_zero(p.z)) return out;
    Fe zi = fp_inv(p.z);
    Fe zi2 = fp_sqr(zi);
    out.x = fp_mul(p.x, zi2);
    out.y = fp_mul(p.y, fp_mul(zi2, zi));
    out.ok = 1;
    return out;
}

static JacPt jac_mul_ladder(Fe k, JacPt p) {
    JacPt r0 = jac_inf();
    JacPt r1 = p;
    for (int i = 0; i < 256; i++) {
        int64_t bit = fe_bit(k, 255 - i);
        jac_cswap(&r0, &r1, bit);
        JacPt s = jac_add_ct(r0, r1);
        JacPt d = jac_dbl_ct(r0);
        r0 = d;
        r1 = s;
        jac_cswap(&r0, &r1, bit);
    }
    return r0;
}

static void jac_precomp(JacPt g, JacPt tab[16]) {
    tab[0] = jac_inf();
    tab[1] = g;
    for (int i = 2; i < 16; i++) {
        tab[i] = jac_add_ct(tab[i - 1], g);
    }
}

static JacPt jac_mul_win4(Fe k, const JacPt tab[16]) {
    JacPt acc = jac_inf();
    for (int i = 0; i < 64; i++) {
        acc = jac_dbl_ct(jac_dbl_ct(jac_dbl_ct(jac_dbl_ct(acc))));
        int64_t nib = fe_nib(k, 63 - i);
        if (nib != 0) acc = jac_add_ct(acc, tab[nib]);
    }
    return acc;
}

static JacPt jac_mul2(Fe u1, JacPt g, Fe u2, JacPt q) {
    JacPt gq = jac_add_ct(g, q);
    JacPt acc = jac_inf();
    for (int i = 0; i < 256; i++) {
        acc = jac_dbl_ct(acc);
        int64_t b1 = fe_bit(u1, 255 - i);
        int64_t b2 = fe_bit(u2, 255 - i);
        if (b1 && b2) acc = jac_add_ct(acc, gq);
        else if (b1) acc = jac_add_ct(acc, g);
        else if (b2) acc = jac_add_ct(acc, q);
    }
    return acc;
}

static int64_t on_curve_mont(AffPt q) {
    if (!q.ok) return 0;
    Fe y2 = fp_sqr(q.y);
    Fe x3 = fp_mul(fp_sqr(q.x), q.x);
    Fe x3m3x = fp_sub(x3, fp_add(fp_add(q.x, q.x), q.x));
    Fe rhs = fp_add(x3m3x, B_MONT);
    return fe_eq(y2, rhs);
}

static Fe fe_from_be(const uint8_t b[32]) {
    Fe out;
    for (int i = 0; i < 9; i++) {
        int by = (i * 29) / 8;
        int sh = (i * 29) % 8;
        int64_t w = 0;
        for (int j = 0; j < 5; j++) {
            int k = by + j;
            int64_t bv = (k >= 0 && k < 32) ? (int64_t)b[31 - k] : 0;
            w += bv << (j * 8);
        }
        out.l[i] = m29(w >> sh);
    }
    return out;
}

static void fe_to_be(Fe a, uint8_t out[32]) {
    for (int i = 0; i < 32; i++) {
        int bo = (31 - i) * 8;
        int li = bo / 29;
        int sh = bo % 29;
        int64_t v0 = (li < 9) ? a.l[li] : 0;
        int64_t v1 = (li + 1 < 9) ? a.l[li + 1] : 0;
        int64_t hi = (sh > 21) ? (v1 << (29 - sh)) : 0;
        out[i] = (uint8_t)(((v0 >> sh) | hi) & 255);
    }
}

static void from_hex(const char *s, uint8_t out[32]) {
    for (int i = 0; i < 32; i++) {
        int c0 = (unsigned char)s[i * 2];
        int c1 = (unsigned char)s[i * 2 + 1];
        int n0 = (c0 >= 'a') ? (c0 - 'a' + 10) : (c0 - '0');
        int n1 = (c1 >= 'a') ? (c1 - 'a' + 10) : (c1 - '0');
        out[i] = (uint8_t)((n0 << 4) | n1);
    }
}

static uint64_t fnv64_bytes(uint64_t h, const uint8_t *bs, int n) {
    for (int i = 0; i < n; i++) {
        h ^= (uint64_t)bs[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static Fe derive_scalar(const uint8_t sx[32], const uint8_t sy[32], int idx, int tag) {
    uint8_t bs[32];
    for (int i = 0; i < 32; i++) {
        int64_t raw = (idx * 41 + tag * 89 + i * 23
                       + (int64_t)sx[i] * 7 + (int64_t)sy[(i + 11) & 31] * 13 + 29) & 255;
        if (i == 0) bs[i] = (uint8_t)(raw & 127);
        else if (i == 31) bs[i] = (uint8_t)(raw | 1);
        else bs[i] = (uint8_t)raw;
    }
    return fe_from_be(bs);
}

static Fe flip_lsb(Fe a) {
    a.l[0] ^= 1;
    if (fe_is_zero(a)) a.l[0] = 2;
    return a;
}

static int run_kat(const JacPt gtab[16], JacPt g_pt, uint8_t out_x[32], uint8_t out_y[32]) {
    uint8_t db[32], qxb[32], qyb[32];
    from_hex("3945208f7b2144b13f36e38ac6d39f95889393692860b51a42fb81ef4df7c5b8", db);
    from_hex("09f9df311e5421a150dd7d161e4bc5c672179fad1833fc076bb08ff356f35020", qxb);
    from_hex("ccea490ce26775a52dc6ea718cc1aa600aed05fbf35e084a6632f6072da9ad13", qyb);
    Fe d_k = fe_from_be(db);
    Fe qx_k = fe_from_be(qxb);
    Fe qy_k = fe_from_be(qyb);
    AffPt ql = jac_to_aff(jac_mul_ladder(d_k, g_pt));
    AffPt qw = jac_to_aff(jac_mul_win4(d_k, gtab));
    JacPt ng = jac_add_ct(jac_mul_ladder(N_M1, g_pt), g_pt);
    AffPt bad = {ql.x, flip_lsb(ql.y), 1};
    int ok = ql.ok && qw.ok
             && fe_eq(fp_from_mont(ql.x), qx_k) && fe_eq(fp_from_mont(ql.y), qy_k)
             && fe_eq(ql.x, qw.x) && fe_eq(ql.y, qw.y)
             && on_curve_mont(ql) && !on_curve_mont(bad) && ng.inf == 1;
    memcpy(out_x, qxb, 32);
    memcpy(out_y, qyb, 32);
    return ok ? 1 : 0;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        int d = (unsigned char)s[i] - '0';
        if (d < 0 || d > 9 || acc > 100000) return def_val;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : def_val;
}

static void print_hex(const uint8_t *bs, int n) {
    for (int i = 0; i < n; i++) printf("%02x", (unsigned)bs[i]);
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_ops = scale * 16;
    AffPt g_aff = {GX_MONT, GY_MONT, 1};
    JacPt g_pt = jac_from_aff(g_aff);
    JacPt gtab[16];
    jac_precomp(g_pt, gtab);

    uint8_t st_x[32], st_y[32], last_px[32];
    memset(last_px, 0, 32);
    int kat_pass = run_kat(gtab, g_pt, st_x, st_y);
    JacPt q_cur = g_pt;
    int on_curve_ok = 0;
    int shamir_ok = 0;
    int tamper_rej = 0;
    uint64_t ck = 14695981039346656037ULL;

    for (int idx = 0; idx < num_ops; idx++) {
        Fe k1 = derive_scalar(st_x, st_y, idx, 0);
        Fe k2 = derive_scalar(st_x, st_y, idx, 1);
        AffPt p_lad = jac_to_aff(jac_mul_ladder(k1, q_cur));
        AffPt p_win = jac_to_aff(jac_mul_win4(k2, gtab));
        AffPt p_sum = jac_to_aff(jac_add_ct(jac_from_aff(p_lad), jac_from_aff(p_win)));
        if (on_curve_mont(p_lad) && on_curve_mont(p_win) && on_curve_mont(p_sum)) {
            on_curve_ok++;
        }
        if ((idx & 3) == 3) {
            AffPt s2 = jac_to_aff(jac_mul2(k2, g_pt, k1, q_cur));
            if (s2.ok && fe_eq(s2.x, p_sum.x) && fe_eq(s2.y, p_sum.y)) shamir_ok++;
            AffPt bad = {p_lad.x, flip_lsb(p_lad.y), 1};
            if (!on_curve_mont(bad)) tamper_rej++;
        }
        uint8_t lxb[32], lyb[32], sxb[32], syb[32];
        fe_to_be(fp_from_mont(p_lad.x), lxb);
        fe_to_be(fp_from_mont(p_lad.y), lyb);
        fe_to_be(fp_from_mont(p_sum.x), sxb);
        fe_to_be(fp_from_mont(p_sum.y), syb);
        ck = fnv64_bytes(ck, lxb, 32);
        ck = fnv64_bytes(ck, lyb, 32);
        ck = fnv64_bytes(ck, sxb, 32);
        ck = fnv64_bytes(ck, syb, 32);
        memcpy(st_x, lxb, 32);
        memcpy(st_y, sxb, 32);
        memcpy(last_px, sxb, 32);
        q_cur = jac_from_aff(p_sum);
    }

    int checks = num_ops / 4;
    printf("sm2_ecc_scalar_mul scale=%d ops=%d checks=%d kat_pass=%d\n",
           scale, num_ops, checks, kat_pass);
    printf("result on_curve=%d shamir_ok=%d tamper_rej=%d last_x=",
           on_curve_ok, shamir_ok, tamper_rej);
    print_hex(last_px, 32);
    printf(" fnv64=%016llx\n", (unsigned long long)ck);
    return (kat_pass == 1 && on_curve_ok == num_ops
            && shamir_ok == checks && tamper_rej == checks) ? 0 : 1;
}
