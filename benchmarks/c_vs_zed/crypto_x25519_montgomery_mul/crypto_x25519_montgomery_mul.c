/*
 * X25519 Curve25519 Montgomery Ladder Scalar Multiplication Benchmark (Strict C99)
 *
 * Implements RFC 7748 X25519 over GF(2^255 - 19) using 5x51-bit limb arithmetic
 * in pure 64-bit integer operations (no 128-bit extensions), constant-time
 * conditional swap and canonical reduction, Fermat inversion via addition chain,
 * RFC 7748 Section 5.2 & 6.1 known-answer tests, and 64 deterministic
 * Diffie-Hellman key exchanges.
 *
 * Bit-exact stdout parity with Pure Zed (`crypto_x25519_montgomery_mul.zed`).
 */

#include <stdint.h>
#include <stdio.h>

#define NUM_KEY_EXCHANGES 64
#define ROUNDS_PER_EXCHANGE 3
#define MASK51 ((uint64_t)0x7ffffffffffffULL)
#define MASK32 ((uint64_t)0xffffffffULL)
#define MASK26 ((uint64_t)0x3ffffffULL)
#define MASK25 ((uint64_t)0x1ffffffULL)
#define P2_LIMB ((uint64_t)0xffffffffffffeULL)
#define FNV_OFFSET_HI ((uint64_t)0xcbf29ce4ULL)
#define FNV_OFFSET_LO ((uint64_t)0x84222325ULL)
#define LCG_MUL ((uint64_t)1664525ULL)
#define LCG_INC ((uint64_t)1013904223ULL)
#define INIT_SEED ((uint64_t)0x25519a5aULL)

typedef struct {
    uint64_t l0;
    uint64_t l1;
    uint64_t l2;
    uint64_t l3;
    uint64_t l4;
} Fe;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Fnv64;

static uint64_t ct_sel(uint64_t a, uint64_t b, uint64_t mask) {
    return a ^ ((a ^ b) & mask);
}

static Fe fe_select(Fe a, Fe b, uint64_t sel) {
    uint64_t mk = (uint64_t)0 - sel;
    Fe out;
    out.l0 = ct_sel(a.l0, b.l0, mk);
    out.l1 = ct_sel(a.l1, b.l1, mk);
    out.l2 = ct_sel(a.l2, b.l2, mk);
    out.l3 = ct_sel(a.l3, b.l3, mk);
    out.l4 = ct_sel(a.l4, b.l4, mk);
    return out;
}

static void fe_cswap(Fe *a, Fe *b, uint64_t swap) {
    uint64_t mk = (uint64_t)0 - swap;
    uint64_t d0 = (a->l0 ^ b->l0) & mk;
    uint64_t d1 = (a->l1 ^ b->l1) & mk;
    uint64_t d2 = (a->l2 ^ b->l2) & mk;
    uint64_t d3 = (a->l3 ^ b->l3) & mk;
    uint64_t d4 = (a->l4 ^ b->l4) & mk;
    a->l0 ^= d0;
    a->l1 ^= d1;
    a->l2 ^= d2;
    a->l3 ^= d3;
    a->l4 ^= d4;
    b->l0 ^= d0;
    b->l1 ^= d1;
    b->l2 ^= d2;
    b->l3 ^= d3;
    b->l4 ^= d4;
}

static Fe fe_carry5(uint64_t r0, uint64_t r1, uint64_t r2, uint64_t r3, uint64_t r4) {
    uint64_t t1 = r1 + (r0 >> 51);
    uint64_t t2 = r2 + (t1 >> 51);
    uint64_t t3 = r3 + (t2 >> 51);
    uint64_t t4 = r4 + (t3 >> 51);
    uint64_t u0 = (r0 & MASK51) + (t4 >> 51) * 19ULL;
    uint64_t u1 = (t1 & MASK51) + (u0 >> 51);
    uint64_t u2 = (t2 & MASK51) + (u1 >> 51);
    uint64_t u3 = (t3 & MASK51) + (u2 >> 51);
    uint64_t u4 = (t4 & MASK51) + (u3 >> 51);
    uint64_t v0 = (u0 & MASK51) + (u4 >> 51) * 19ULL;
    uint64_t v1 = (u1 & MASK51) + (v0 >> 51);
    Fe out;
    out.l0 = v0 & MASK51;
    out.l1 = v1 & MASK51;
    out.l2 = (u2 & MASK51) + (v1 >> 51);
    out.l3 = u3 & MASK51;
    out.l4 = u4 & MASK51;
    return out;
}

static Fe fe_canon(Fe a) {
    Fe c = fe_carry5(a.l0, a.l1, a.l2, a.l3, a.l4);
    uint64_t g0 = c.l0 + 19ULL;
    uint64_t g1 = c.l1 + (g0 >> 51);
    uint64_t g2 = c.l2 + (g1 >> 51);
    uint64_t g3 = c.l3 + (g2 >> 51);
    uint64_t g4 = c.l4 + (g3 >> 51);
    Fe reduced;
    reduced.l0 = g0 & MASK51;
    reduced.l1 = g1 & MASK51;
    reduced.l2 = g2 & MASK51;
    reduced.l3 = g3 & MASK51;
    reduced.l4 = g4 & MASK51;
    return fe_select(c, reduced, g4 >> 51);
}

static Fe fe_add(Fe a, Fe b) {
    return fe_carry5(a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3, a.l4 + b.l4);
}

static Fe fe_sub(Fe a, Fe b) {
    return fe_carry5(
        a.l0 + P2_LIMB - 36ULL - b.l0,
        a.l1 + P2_LIMB - b.l1,
        a.l2 + P2_LIMB - b.l2,
        a.l3 + P2_LIMB - b.l3,
        a.l4 + P2_LIMB - b.l4
    );
}

static void a24_step(uint64_t x, uint64_t cin, uint64_t *rout, uint64_t *cout) {
    uint64_t q = (x & MASK26) * 121665ULL;
    uint64_t h = (x >> 26) * 121665ULL;
    uint64_t r = q + ((h & MASK25) << 26) + cin;
    *rout = r & MASK51;
    *cout = (h >> 25) + (r >> 51);
}

static Fe fe_mul_a24(Fe a) {
    uint64_t r0, r1, r2, r3, r4;
    uint64_t c0, c1, c2, c3, c4;
    a24_step(a.l0, 0ULL, &r0, &c0);
    a24_step(a.l1, c0, &r1, &c1);
    a24_step(a.l2, c1, &r2, &c2);
    a24_step(a.l3, c2, &r3, &c3);
    a24_step(a.l4, c3, &r4, &c4);
    return fe_carry5(r0 + c4 * 19ULL, r1, r2, r3, r4);
}

static Fe fe_reduce10(
    uint64_t c0, uint64_t c1, uint64_t c2, uint64_t c3, uint64_t c4,
    uint64_t c5, uint64_t c6, uint64_t c7, uint64_t c8, uint64_t c9
) {
    uint64_t k1 = c1 + (c0 >> 26);
    uint64_t k2 = c2 + (k1 >> 25);
    uint64_t k3 = c3 + (k2 >> 26);
    uint64_t k4 = c4 + (k3 >> 25);
    uint64_t k5 = c5 + (k4 >> 26);
    uint64_t k6 = c6 + (k5 >> 25);
    uint64_t k7 = c7 + (k6 >> 26);
    uint64_t k8 = c8 + (k7 >> 25);
    uint64_t k9 = c9 + (k8 >> 26);
    uint64_t l0 = (c0 & MASK26) + ((k1 & MASK25) << 26) + (k9 >> 25) * 19ULL;
    uint64_t l1 = (k2 & MASK26) + ((k3 & MASK25) << 26);
    uint64_t l2 = (k4 & MASK26) + ((k5 & MASK25) << 26);
    uint64_t l3 = (k6 & MASK26) + ((k7 & MASK25) << 26);
    uint64_t l4 = (k8 & MASK26) + ((k9 & MASK25) << 26);
    return fe_carry5(l0, l1, l2, l3, l4);
}

static Fe fe_mul(Fe a, Fe b) {
    uint64_t a0 = a.l0 & MASK26, a1 = a.l0 >> 26;
    uint64_t a2 = a.l1 & MASK26, a3 = a.l1 >> 26;
    uint64_t a4 = a.l2 & MASK26, a5 = a.l2 >> 26;
    uint64_t a6 = a.l3 & MASK26, a7 = a.l3 >> 26;
    uint64_t a8 = a.l4 & MASK26, a9 = a.l4 >> 26;
    uint64_t b0 = b.l0 & MASK26, b1 = b.l0 >> 26;
    uint64_t b2 = b.l1 & MASK26, b3 = b.l1 >> 26;
    uint64_t b4 = b.l2 & MASK26, b5 = b.l2 >> 26;
    uint64_t b6 = b.l3 & MASK26, b7 = b.l3 >> 26;
    uint64_t b8 = b.l4 & MASK26, b9 = b.l4 >> 26;
    uint64_t a1_2 = a1 * 2ULL, a3_2 = a3 * 2ULL, a5_2 = a5 * 2ULL, a7_2 = a7 * 2ULL, a9_2 = a9 * 2ULL;
    uint64_t b1_19 = b1 * 19ULL, b2_19 = b2 * 19ULL, b3_19 = b3 * 19ULL;
    uint64_t b4_19 = b4 * 19ULL, b5_19 = b5 * 19ULL, b6_19 = b6 * 19ULL;
    uint64_t b7_19 = b7 * 19ULL, b8_19 = b8 * 19ULL, b9_19 = b9 * 19ULL;

    uint64_t c0 = a0 * b0 + a1_2 * b9_19 + a2 * b8_19 + a3_2 * b7_19 + a4 * b6_19
                + a5_2 * b5_19 + a6 * b4_19 + a7_2 * b3_19 + a8 * b2_19 + a9_2 * b1_19;
    uint64_t c1 = a0 * b1 + a1 * b0 + a2 * b9_19 + a3 * b8_19 + a4 * b7_19
                + a5 * b6_19 + a6 * b5_19 + a7 * b4_19 + a8 * b3_19 + a9 * b2_19;
    uint64_t c2 = a0 * b2 + a1_2 * b1 + a2 * b0 + a3_2 * b9_19 + a4 * b8_19
                + a5_2 * b7_19 + a6 * b6_19 + a7_2 * b5_19 + a8 * b4_19 + a9_2 * b3_19;
    uint64_t c3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b9_19
                + a5 * b8_19 + a6 * b7_19 + a7 * b6_19 + a8 * b5_19 + a9 * b4_19;
    uint64_t c4 = a0 * b4 + a1_2 * b3 + a2 * b2 + a3_2 * b1 + a4 * b0
                + a5_2 * b9_19 + a6 * b8_19 + a7_2 * b7_19 + a8 * b6_19 + a9_2 * b5_19;
    uint64_t c5 = a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1
                + a5 * b0 + a6 * b9_19 + a7 * b8_19 + a8 * b7_19 + a9 * b6_19;
    uint64_t c6 = a0 * b6 + a1_2 * b5 + a2 * b4 + a3_2 * b3 + a4 * b2
                + a5_2 * b1 + a6 * b0 + a7_2 * b9_19 + a8 * b8_19 + a9_2 * b7_19;
    uint64_t c7 = a0 * b7 + a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3
                + a5 * b2 + a6 * b1 + a7 * b0 + a8 * b9_19 + a9 * b8_19;
    uint64_t c8 = a0 * b8 + a1_2 * b7 + a2 * b6 + a3_2 * b5 + a4 * b4
                + a5_2 * b3 + a6 * b2 + a7_2 * b1 + a8 * b0 + a9_2 * b9_19;
    uint64_t c9 = a0 * b9 + a1 * b8 + a2 * b7 + a3 * b6 + a4 * b5
                + a5 * b4 + a6 * b3 + a7 * b2 + a8 * b1 + a9 * b0;
    return fe_reduce10(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9);
}

static Fe fe_sq(Fe a) {
    uint64_t a0 = a.l0 & MASK26, a1 = a.l0 >> 26;
    uint64_t a2 = a.l1 & MASK26, a3 = a.l1 >> 26;
    uint64_t a4 = a.l2 & MASK26, a5 = a.l2 >> 26;
    uint64_t a6 = a.l3 & MASK26, a7 = a.l3 >> 26;
    uint64_t a8 = a.l4 & MASK26, a9 = a.l4 >> 26;
    uint64_t a0_2 = a0 * 2ULL, a1_2 = a1 * 2ULL, a2_2 = a2 * 2ULL, a3_2 = a3 * 2ULL;
    uint64_t a4_2 = a4 * 2ULL, a5_2 = a5 * 2ULL, a7_2 = a7 * 2ULL;

    uint64_t c0 = a0 * a0 + 38ULL * (a1_2 * a9 + a2 * a8 + a3_2 * a7 + a4 * a6 + a5 * a5);
    uint64_t c1 = a0_2 * a1 + 38ULL * (a2 * a9 + a3 * a8 + a4 * a7 + a5 * a6);
    uint64_t c2 = a0_2 * a2 + a1_2 * a1 + 19ULL * a6 * a6 + 38ULL * (a3_2 * a9 + a4 * a8 + a5_2 * a7);
    uint64_t c3 = a0_2 * a3 + a1_2 * a2 + 38ULL * (a4 * a9 + a5 * a8 + a6 * a7);
    uint64_t c4 = a0_2 * a4 + a1_2 * a3_2 + a2 * a2 + 38ULL * (a5_2 * a9 + a6 * a8 + a7 * a7);
    uint64_t c5 = a0_2 * a5 + a1_2 * a4 + a2_2 * a3 + 38ULL * (a6 * a9 + a7 * a8);
    uint64_t c6 = a0_2 * a6 + a1_2 * a5_2 + a2_2 * a4 + a3_2 * a3 + 38ULL * (a7_2 * a9) + 19ULL * a8 * a8;
    uint64_t c7 = a0_2 * a7 + a1_2 * a6 + a2_2 * a5 + a3_2 * a4 + 38ULL * (a8 * a9);
    uint64_t c8 = a0_2 * a8 + a1_2 * a7_2 + a2_2 * a6 + a3_2 * a5_2 + a4 * a4 + 38ULL * a9 * a9;
    uint64_t c9 = a0_2 * a9 + a1_2 * a8 + a2_2 * a7 + a3_2 * a6 + a4_2 * a5;
    return fe_reduce10(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9);
}

static Fe fe_sqn(Fe a, int n) {
    Fe x = a;
    for (int i = 0; i < n; i++) {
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

static uint64_t load56(const uint8_t b[32], int off, int mask31) {
    uint64_t b6 = (off + 6 == 31 && mask31) ? (uint64_t)(b[31] & 127u) : (uint64_t)b[off + 6];
    return (uint64_t)b[off]
         | ((uint64_t)b[off + 1] << 8)
         | ((uint64_t)b[off + 2] << 16)
         | ((uint64_t)b[off + 3] << 24)
         | ((uint64_t)b[off + 4] << 32)
         | ((uint64_t)b[off + 5] << 40)
         | (b6 << 48);
}

static Fe fe_from_le(const uint8_t b[32]) {
    Fe out;
    out.l0 = load56(b, 0, 0) & MASK51;
    out.l1 = (load56(b, 6, 0) >> 3) & MASK51;
    out.l2 = ((load56(b, 12, 0) >> 6) | ((uint64_t)(b[19] & 1u) << 50)) & MASK51;
    out.l3 = (load56(b, 19, 0) >> 1) & MASK51;
    out.l4 = (load56(b, 25, 1) >> 4) & MASK51;
    return out;
}

static void fe_to_le(Fe a, uint8_t out[32]) {
    Fe c = fe_canon(a);
    uint64_t w0 = c.l0 | ((c.l1 & 8191ULL) << 51);
    uint64_t w1 = (c.l1 >> 13) | ((c.l2 & 67108863ULL) << 38);
    uint64_t w2 = (c.l2 >> 26) | ((c.l3 & 549755813887ULL) << 25);
    uint64_t w3 = (c.l3 >> 39) | (c.l4 << 12);
    for (int i = 0; i < 8; i++) {
        out[i] = (uint8_t)((w0 >> (i * 8)) & 255ULL);
        out[8 + i] = (uint8_t)((w1 >> (i * 8)) & 255ULL);
        out[16 + i] = (uint8_t)((w2 >> (i * 8)) & 255ULL);
        out[24 + i] = (uint8_t)((w3 >> (i * 8)) & 255ULL);
    }
}

static void x25519(const uint8_t scalar[32], const uint8_t u_in[32], uint8_t out[32]) {
    uint8_t e[32];
    for (int i = 0; i < 32; i++) {
        e[i] = scalar[i];
    }
    e[0] &= 248u;
    e[31] &= 127u;
    e[31] |= 64u;

    Fe x1 = fe_from_le(u_in);
    Fe x2 = {1ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    Fe z2 = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    Fe x3 = x1;
    Fe z3 = {1ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    uint64_t swap = 0ULL;

    for (int t = 254; t >= 0; t--) {
        uint64_t kt = (uint64_t)((e[t >> 3] >> (t & 7)) & 1u);
        swap ^= kt;
        fe_cswap(&x2, &x3, swap);
        fe_cswap(&z2, &z3, swap);
        swap = kt;

        Fe a = fe_add(x2, z2);
        Fe aa = fe_sq(a);
        Fe b = fe_sub(x2, z2);
        Fe bb = fe_sq(b);
        Fe e_diff = fe_sub(aa, bb);
        Fe c = fe_add(x3, z3);
        Fe d = fe_sub(x3, z3);
        Fe da = fe_mul(d, a);
        Fe cb = fe_mul(c, b);
        x3 = fe_sq(fe_add(da, cb));
        z3 = fe_mul(x1, fe_sq(fe_sub(da, cb)));
        x2 = fe_mul(aa, bb);
        z2 = fe_mul(e_diff, fe_add(aa, fe_mul_a24(e_diff)));
    }
    fe_cswap(&x2, &x3, swap);
    fe_cswap(&z2, &z3, swap);
    fe_to_le(fe_mul(x2, fe_inv(z2)), out);
}

static int ct_bytes_eq32(const uint8_t a[32], const uint8_t b[32]) {
    uint32_t diff = 0u;
    for (int i = 0; i < 32; i++) {
        diff |= (uint32_t)(a[i] ^ b[i]);
    }
    return diff == 0u;
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') {
        return c - '0';
    }
    if (c >= 'a' && c <= 'f') {
        return c - 'a' + 10;
    }
    return c - 'A' + 10;
}

static void from_hex32(const char *s, uint8_t out[32]) {
    for (int i = 0; i < 32; i++) {
        out[i] = (uint8_t)((hex_nibble(s[i * 2]) << 4) | hex_nibble(s[i * 2 + 1]));
    }
}

static Fnv64 fnv64_byte(Fnv64 h, uint8_t b) {
    uint64_t xlo = h.lo ^ (uint64_t)b;
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = (h.hi * 435ULL + (xlo & 0xffffffULL) * 256ULL + (plo >> 32)) & MASK32;
    Fnv64 out;
    out.hi = nhi;
    out.lo = plo & MASK32;
    return out;
}

static Fnv64 fnv64_bytes32(Fnv64 h, const uint8_t b[32]) {
    Fnv64 cur = h;
    for (int i = 0; i < 32; i++) {
        cur = fnv64_byte(cur, b[i]);
    }
    return cur;
}

static uint64_t gen_key32(uint64_t rng, uint8_t out[32]) {
    uint64_t s = rng & MASK32;
    for (int i = 0; i < 32; i++) {
        s = (s * LCG_MUL + LCG_INC) & MASK32;
        out[i] = (uint8_t)((s >> 16) & 255ULL);
    }
    return s;
}

static void print_hex_n(const uint8_t *b, int n) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < n; i++) {
        putchar(HEX[(b[i] >> 4) & 15u]);
        putchar(HEX[b[i] & 15u]);
    }
}

int main(void) {
    uint8_t base9[32];
    for (int i = 0; i < 32; i++) {
        base9[i] = (i == 0) ? 9u : 0u;
    }

    uint8_t k1[32], u1[32], e1[32], o1[32];
    from_hex32("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4", k1);
    from_hex32("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c", u1);
    from_hex32("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552", e1);
    x25519(k1, u1, o1);
    int kat1 = ct_bytes_eq32(o1, e1);

    uint8_t k2[32], u2[32], e2[32], o2[32];
    from_hex32("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d", k2);
    from_hex32("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493", u2);
    from_hex32("95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957", e2);
    x25519(k2, u2, o2);
    int kat2 = ct_bytes_eq32(o2, e2);

    uint8_t ska[32], skb[32], esh[32], puba[32], pubb[32], sha[32], shb[32];
    from_hex32("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a", ska);
    from_hex32("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb", skb);
    from_hex32("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742", esh);
    x25519(ska, base9, puba);
    x25519(skb, base9, pubb);
    x25519(ska, pubb, sha);
    x25519(skb, puba, shb);
    int kat3 = ct_bytes_eq32(sha, esh) && ct_bytes_eq32(shb, esh);

    int kat_ok = kat1 + kat2 + kat3;

    Fnv64 h = {FNV_OFFSET_HI, FNV_OFFSET_LO};
    h = fnv64_bytes32(h, o1);
    h = fnv64_bytes32(h, o2);
    h = fnv64_bytes32(h, sha);

    uint8_t xor_acc[32];
    for (int i = 0; i < 32; i++) {
        xor_acc[i] = 0u;
    }

    uint64_t rng = INIT_SEED;
    int dh_ok = 0;
    for (int s = 0; s < NUM_KEY_EXCHANGES; s++) {
        uint8_t sa[32], sb[32], pa[32], pb[32], ka[32], kb[32];
        rng = gen_key32(rng, sa);
        rng = gen_key32(rng, sb);
        for (int r = 0; r < ROUNDS_PER_EXCHANGE; r++) {
            x25519(sa, base9, pa);
            x25519(sb, base9, pb);
            x25519(sa, pb, ka);
            x25519(sb, pa, kb);
            if (ct_bytes_eq32(ka, kb)) {
                dh_ok += 1;
            }
            h = fnv64_bytes32(h, ka);
            for (int i = 0; i < 32; i++) {
                xor_acc[i] ^= ka[i];
                sa[i] ^= ka[i];
                sb[i] ^= ka[(i + 13) & 31];
            }
        }
    }

    h = fnv64_bytes32(h, xor_acc);
    int total_dh = NUM_KEY_EXCHANGES * ROUNDS_PER_EXCHANGE;
    int total_muls = 6 + total_dh * 4;

    printf("crypto_x25519_montgomery_mul exchanges=%d rounds=%d muls=%d kat=%d/3 dh_ok=%d/%d xor8=",
           NUM_KEY_EXCHANGES, ROUNDS_PER_EXCHANGE, total_muls, kat_ok, dh_ok, total_dh);
    print_hex_n(xor_acc, 8);
    printf(" fnv64=%08x%08x\n", (unsigned int)h.hi, (unsigned int)h.lo);

    return (kat_ok == 3 && dh_ok == total_dh) ? 0 : 1;
}
