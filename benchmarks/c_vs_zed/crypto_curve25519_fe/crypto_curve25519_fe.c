/*
 * Constant-time Curve25519 GF(2^255 - 19) 5x51-bit Limb Montgomery Scalar
 * Multiplication Ladder (256 rounds) — C99 Reference Benchmark.
 *
 * Pure 64-bit signed integer limb arithmetic (no __int128), constant-time
 * conditional swap and canonical reduction, dedicated squaring and Fermat
 * inversion chain (z^(p-2)), RFC 7748 KAT self-checks, iterated ladder chain,
 * and multi-session X25519 Diffie-Hellman stress workload with exact hex digest.
 *
 * Bit-exact parity with Pure-Zed (`crypto_curve25519_fe.zed`).
 */

#include <stdint.h>
#include <stdio.h>

#define CHAIN_ITERS 128
#define DH_SESSIONS 48
#define M51 INT64_C(2251799813685247)
#define M32 INT64_C(4294967295)
#define M26 INT64_C(67108863)
#define M25 INT64_C(33554431)
#define P2_LIMB INT64_C(4503599627370494)

typedef struct {
    int64_t l0, l1, l2, l3, l4;
} Fe;

typedef struct {
    int64_t hi;
    int64_t lo;
} Fnv64;

static inline int64_t ct_sel(int64_t a, int64_t b, int64_t mask) {
    return a ^ ((a ^ b) & mask);
}

static inline Fe fe_make(int64_t l0, int64_t l1, int64_t l2, int64_t l3, int64_t l4) {
    Fe r = {l0, l1, l2, l3, l4};
    return r;
}

static inline Fe fe_select(Fe a, Fe b, int64_t sel) {
    int64_t mk = -sel;
    return fe_make(
        ct_sel(a.l0, b.l0, mk),
        ct_sel(a.l1, b.l1, mk),
        ct_sel(a.l2, b.l2, mk),
        ct_sel(a.l3, b.l3, mk),
        ct_sel(a.l4, b.l4, mk));
}

static inline void fe_cswap(Fe *a, Fe *b, int64_t swap) {
    int64_t mk = -swap;
    int64_t d0 = (a->l0 ^ b->l0) & mk;
    int64_t d1 = (a->l1 ^ b->l1) & mk;
    int64_t d2 = (a->l2 ^ b->l2) & mk;
    int64_t d3 = (a->l3 ^ b->l3) & mk;
    int64_t d4 = (a->l4 ^ b->l4) & mk;
    a->l0 ^= d0; b->l0 ^= d0;
    a->l1 ^= d1; b->l1 ^= d1;
    a->l2 ^= d2; b->l2 ^= d2;
    a->l3 ^= d3; b->l3 ^= d3;
    a->l4 ^= d4; b->l4 ^= d4;
}

static inline Fe fe_carry5(int64_t r0, int64_t r1, int64_t r2, int64_t r3, int64_t r4) {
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
    Fe g = fe_make(g0 & M51, g1 & M51, g2 & M51, g3 & M51, g4 & M51);
    return fe_select(c, g, g4 >> 51);
}

static inline Fe fe_add(Fe a, Fe b) {
    return fe_carry5(a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3, a.l4 + b.l4);
}

static inline Fe fe_sub(Fe a, Fe b) {
    return fe_carry5(
        a.l0 + P2_LIMB - 36 - b.l0,
        a.l1 + P2_LIMB - b.l1,
        a.l2 + P2_LIMB - b.l2,
        a.l3 + P2_LIMB - b.l3,
        a.l4 + P2_LIMB - b.l4);
}

static inline void a24_step(int64_t x, int64_t cin, int64_t *out, int64_t *cout) {
    int64_t q = (x & M26) * 121665;
    int64_t h = (x >> 26) * 121665;
    int64_t r = q + ((h & M25) << 26) + cin;
    *out = r & M51;
    *cout = (h >> 25) + (r >> 51);
}

static inline Fe fe_mul_a24(Fe a) {
    int64_t r0, c0, r1, c1, r2, c2, r3, c3, r4, c4;
    a24_step(a.l0, 0, &r0, &c0);
    a24_step(a.l1, c0, &r1, &c1);
    a24_step(a.l2, c1, &r2, &c2);
    a24_step(a.l3, c2, &r3, &c3);
    a24_step(a.l4, c3, &r4, &c4);
    return fe_carry5(r0 + c4 * 19, r1, r2, r3, r4);
}

static inline Fe fe_reduce10(
    int64_t c0, int64_t c1, int64_t c2, int64_t c3, int64_t c4,
    int64_t c5, int64_t c6, int64_t c7, int64_t c8, int64_t c9) {
    int64_t k1 = c1 + (c0 >> 26);
    int64_t k2 = c2 + (k1 >> 25);
    int64_t k3 = c3 + (k2 >> 26);
    int64_t k4 = c4 + (k3 >> 25);
    int64_t k5 = c5 + (k4 >> 26);
    int64_t k6 = c6 + (k5 >> 25);
    int64_t k7 = c7 + (k6 >> 26);
    int64_t k8 = c8 + (k7 >> 25);
    int64_t k9 = c9 + (k8 >> 26);
    int64_t l0 = (c0 & M26) + ((k1 & M25) << 26) + (k9 >> 25) * 19;
    int64_t l1 = (k2 & M26) + ((k3 & M25) << 26);
    int64_t l2 = (k4 & M26) + ((k5 & M25) << 26);
    int64_t l3 = (k6 & M26) + ((k7 & M25) << 26);
    int64_t l4 = (k8 & M26) + ((k9 & M25) << 26);
    return fe_carry5(l0, l1, l2, l3, l4);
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

    int64_t a1_2 = a1 * 2, a3_2 = a3 * 2, a5_2 = a5 * 2, a7_2 = a7 * 2, a9_2 = a9 * 2;
    int64_t b1_19 = b1 * 19, b2_19 = b2 * 19, b3_19 = b3 * 19, b4_19 = b4 * 19, b5_19 = b5 * 19;
    int64_t b6_19 = b6 * 19, b7_19 = b7 * 19, b8_19 = b8 * 19, b9_19 = b9 * 19;

    int64_t c0 = a0 * b0 + a1_2 * b9_19 + a2 * b8_19 + a3_2 * b7_19 + a4 * b6_19
               + a5_2 * b5_19 + a6 * b4_19 + a7_2 * b3_19 + a8 * b2_19 + a9_2 * b1_19;
    int64_t c1 = a0 * b1 + a1 * b0 + a2 * b9_19 + a3 * b8_19 + a4 * b7_19
               + a5 * b6_19 + a6 * b5_19 + a7 * b4_19 + a8 * b3_19 + a9 * b2_19;
    int64_t c2 = a0 * b2 + a1_2 * b1 + a2 * b0 + a3_2 * b9_19 + a4 * b8_19
               + a5_2 * b7_19 + a6 * b6_19 + a7_2 * b5_19 + a8 * b4_19 + a9_2 * b3_19;
    int64_t c3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b9_19
               + a5 * b8_19 + a6 * b7_19 + a7 * b6_19 + a8 * b5_19 + a9 * b4_19;
    int64_t c4 = a0 * b4 + a1_2 * b3 + a2 * b2 + a3_2 * b1 + a4 * b0
               + a5_2 * b9_19 + a6 * b8_19 + a7_2 * b7_19 + a8 * b6_19 + a9_2 * b5_19;
    int64_t c5 = a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1
               + a5 * b0 + a6 * b9_19 + a7 * b8_19 + a8 * b7_19 + a9 * b6_19;
    int64_t c6 = a0 * b6 + a1_2 * b5 + a2 * b4 + a3_2 * b3 + a4 * b2
               + a5_2 * b1 + a6 * b0 + a7_2 * b9_19 + a8 * b8_19 + a9_2 * b7_19;
    int64_t c7 = a0 * b7 + a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3
               + a5 * b2 + a6 * b1 + a7 * b0 + a8 * b9_19 + a9 * b8_19;
    int64_t c8 = a0 * b8 + a1_2 * b7 + a2 * b6 + a3_2 * b5 + a4 * b4
               + a5_2 * b3 + a6 * b2 + a7_2 * b1 + a8 * b0 + a9_2 * b9_19;
    int64_t c9 = a0 * b9 + a1 * b8 + a2 * b7 + a3 * b6 + a4 * b5
               + a5 * b4 + a6 * b3 + a7 * b2 + a8 * b1 + a9 * b0;
    return fe_reduce10(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9);
}

static Fe fe_sq(Fe a) {
    int64_t a0 = a.l0 & M26, a1 = a.l0 >> 26;
    int64_t a2 = a.l1 & M26, a3 = a.l1 >> 26;
    int64_t a4 = a.l2 & M26, a5 = a.l2 >> 26;
    int64_t a6 = a.l3 & M26, a7 = a.l3 >> 26;
    int64_t a8 = a.l4 & M26, a9 = a.l4 >> 26;

    int64_t d0 = a0 * 2, d1 = a1 * 2, d2 = a2 * 2, d3 = a3 * 2, d4 = a4 * 2;
    int64_t d5 = a5 * 2, d7 = a7 * 2;
    int64_t a5_38 = a5 * 38, a6_38 = a6 * 38, a7_38 = a7 * 38, a8_38 = a8 * 38, a9_38 = a9 * 38;
    int64_t a6_19 = a6 * 19, a8_19 = a8 * 19;

    int64_t c0 = a0 * a0 + d1 * a9_38 + a2 * a8_38 + d3 * a7_38 + a4 * a6_38 + a5 * a5_38;
    int64_t c1 = d0 * a1 + a2 * a9_38 + a3 * a8_38 + a4 * a7_38 + a5 * a6_38;
    int64_t c2 = d0 * a2 + d1 * a1 + d3 * a9_38 + a4 * a8_38 + d5 * a7_38 + a6 * a6_19;
    int64_t c3 = d0 * a3 + d1 * a2 + a4 * a9_38 + a5 * a8_38 + a6 * a7_38;
    int64_t c4 = d0 * a4 + d1 * d3 + a2 * a2 + d5 * a9_38 + a6 * a8_38 + a7 * a7_38;
    int64_t c5 = d0 * a5 + d1 * a4 + d2 * a3 + a6 * a9_38 + a7 * a8_38;
    int64_t c6 = d0 * a6 + d1 * d5 + d2 * a4 + d3 * a3 + d7 * a9_38 + a8 * a8_19;
    int64_t c7 = d0 * a7 + d1 * a6 + d2 * a5 + d3 * a4 + a8 * a9_38;
    int64_t c8 = d0 * a8 + d1 * d7 + d2 * a6 + d3 * d5 + a4 * a4 + a9 * a9_38;
    int64_t c9 = d0 * a9 + d1 * a8 + d2 * a7 + d3 * a6 + d4 * a5;
    return fe_reduce10(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9);
}

static Fe fe_sq_n(Fe a, int n) {
    Fe r = a;
    for (int i = 0; i < n; i++) {
        r = fe_sq(r);
    }
    return r;
}

static Fe fe_inv(Fe z) {
    Fe z2 = fe_sq(z);
    Fe z9 = fe_mul(fe_sq(fe_sq(z2)), z);
    Fe z11 = fe_mul(z9, z2);
    Fe t0 = fe_mul(fe_sq(z11), z9);
    Fe z_10 = fe_mul(fe_sq_n(t0, 5), t0);
    Fe z_20 = fe_mul(fe_sq_n(z_10, 10), z_10);
    Fe z_40 = fe_mul(fe_sq_n(z_20, 20), z_20);
    Fe z_50 = fe_mul(fe_sq_n(z_40, 10), z_10);
    Fe z_100 = fe_mul(fe_sq_n(z_50, 50), z_50);
    Fe z_200 = fe_mul(fe_sq_n(z_100, 100), z_100);
    Fe z_250 = fe_mul(fe_sq_n(z_200, 50), z_50);
    return fe_mul(fe_sq_n(z_250, 5), z11);
}

static int64_t load_le7(const uint8_t *b, int off) {
    return (int64_t)b[off]
         | ((int64_t)b[off + 1] << 8)
         | ((int64_t)b[off + 2] << 16)
         | ((int64_t)b[off + 3] << 24)
         | ((int64_t)b[off + 4] << 32)
         | ((int64_t)b[off + 5] << 40)
         | ((int64_t)b[off + 6] << 48);
}

static Fe fe_from_bytes(const uint8_t u[32]) {
    uint8_t s[32];
    for (int i = 0; i < 32; i++) s[i] = u[i];
    s[31] &= 127;
    int64_t l0 = load_le7(s, 0) & M51;
    int64_t l1 = (load_le7(s, 6) >> 3) & M51;
    int64_t l2 = ((load_le7(s, 12) >> 6) | (((int64_t)s[19] & 1) << 50)) & M51;
    int64_t l3 = (load_le7(s, 19) >> 1) & M51;
    int64_t l4 = ((int64_t)s[25]
                | ((int64_t)s[26] << 8)
                | ((int64_t)s[27] << 16)
                | ((int64_t)s[28] << 24)
                | ((int64_t)s[29] << 32)
                | ((int64_t)s[30] << 40)
                | ((int64_t)s[31] << 48)) >> 4;
    return fe_make(l0, l1, l2, l3, l4 & M51);
}

static void fe_to_bytes(Fe f, uint8_t out[32]) {
    Fe c = fe_canon(f);
    for (int i = 0; i < 32; i++) {
        int bit = i * 8;
        int limb = bit / 51;
        int off = bit % 51;
        int64_t lo = (limb == 0) ? c.l0 : (limb == 1) ? c.l1 : (limb == 2) ? c.l2 : (limb == 3) ? c.l3 : c.l4;
        int64_t hi = (limb == 0) ? c.l1 : (limb == 1) ? c.l2 : (limb == 2) ? c.l3 : (limb == 3) ? c.l4 : 0;
        int64_t v = lo >> off;
        if (off > 43) {
            v |= hi << (51 - off);
        }
        out[i] = (uint8_t)(v & 255);
    }
}

static void x25519_ladder256(const uint8_t k_in[32], const uint8_t u_in[32], uint8_t out[32]) {
    uint8_t k[32];
    for (int i = 0; i < 32; i++) k[i] = k_in[i];
    k[0] &= 248;
    k[31] = (uint8_t)((k[31] & 127) | 64);

    Fe x1 = fe_from_bytes(u_in);
    Fe x2 = fe_make(1, 0, 0, 0, 0);
    Fe z2 = fe_make(0, 0, 0, 0, 0);
    Fe x3 = x1;
    Fe z3 = fe_make(1, 0, 0, 0, 0);
    int64_t swap = 0;

    for (int t = 255; t >= 0; t--) {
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
    fe_to_bytes(fe_mul(x2, fe_inv(z2)), out);
}

static Fnv64 fnv64_step(Fnv64 h, int64_t byte_val) {
    int64_t lo = h.lo ^ (byte_val & 255);
    int64_t hi = h.hi;
    /* Multiply (hi*2^32 + lo) by FNV prime 0x00000100000001B3 = (256 << 32) + 435 */
    int64_t p_lo = lo * 435;
    int64_t new_lo = p_lo & M32;
    int64_t carry = p_lo >> 32;
    int64_t new_hi = (hi * 435 + lo * 256 + carry) & M32;
    Fnv64 r = {new_hi, new_lo};
    return r;
}

static Fnv64 fnv64_bytes32(Fnv64 h, const uint8_t b[32]) {
    for (int i = 0; i < 32; i++) {
        h = fnv64_step(h, (int64_t)b[i]);
    }
    return h;
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return c - 'A' + 10;
}

static void from_hex32(const char *s, uint8_t out[32]) {
    for (int i = 0; i < 32; i++) {
        out[i] = (uint8_t)((hex_val(s[i * 2]) << 4) | hex_val(s[i * 2 + 1]));
    }
}

static int ct_eq32(const uint8_t a[32], const uint8_t b[32]) {
    int diff = 0;
    for (int i = 0; i < 32; i++) diff |= (int)(a[i] ^ b[i]);
    return diff == 0;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245 + 12345) & INT64_C(2147483647);
}

static int64_t gen_key32(int64_t seed, uint8_t out[32]) {
    int64_t s = seed;
    for (int i = 0; i < 32; i++) {
        s = lcg_next(s);
        out[i] = (uint8_t)((s >> 16) & 255);
    }
    return s;
}

static void print_hex_n(const uint8_t *b, int n) {
    static const char hex[] = "0123456789abcdef";
    for (int i = 0; i < n; i++) {
        putchar(hex[(b[i] >> 4) & 15]);
        putchar(hex[b[i] & 15]);
    }
}

int main(void) {
    uint8_t base9[32] = {0};
    base9[0] = 9;

    uint8_t k1[32], u1[32], e1[32], o1[32];
    from_hex32("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4", k1);
    from_hex32("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c", u1);
    from_hex32("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552", e1);
    x25519_ladder256(k1, u1, o1);
    int kat1 = ct_eq32(o1, e1);

    uint8_t k2[32], u2[32], e2[32], o2[32];
    from_hex32("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d", k2);
    from_hex32("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493", u2);
    from_hex32("95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957", e2);
    x25519_ladder256(k2, u2, o2);
    int kat2 = ct_eq32(o2, e2);

    uint8_t ska[32], skb[32], esh[32], puba[32], pubb[32], sha[32], shb[32];
    from_hex32("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a", ska);
    from_hex32("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb", skb);
    from_hex32("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742", esh);
    x25519_ladder256(ska, base9, puba);
    x25519_ladder256(skb, base9, pubb);
    x25519_ladder256(ska, pubb, sha);
    x25519_ladder256(skb, puba, shb);
    int kat3 = ct_eq32(sha, esh) && ct_eq32(shb, esh);

    Fe ft = fe_from_bytes(u1);
    uint8_t sq_b[32], mul_b[32], inv_b[32], one_b[32] = {0};
    one_b[0] = 1;
    fe_to_bytes(fe_sq(ft), sq_b);
    fe_to_bytes(fe_mul(ft, ft), mul_b);
    fe_to_bytes(fe_mul(ft, fe_inv(ft)), inv_b);
    int kat4 = ct_eq32(sq_b, mul_b) && ct_eq32(inv_b, one_b);
    int kat_ok = kat1 + kat2 + kat3 + kat4;

    Fnv64 h = {INT64_C(3421674724), INT64_C(2216829733)};
    h = fnv64_bytes32(h, o1);
    h = fnv64_bytes32(h, o2);
    h = fnv64_bytes32(h, sha);

    uint8_t ck[32], cu[32], co[32];
    for (int i = 0; i < 32; i++) { ck[i] = base9[i]; cu[i] = base9[i]; }
    for (int i = 0; i < CHAIN_ITERS; i++) {
        x25519_ladder256(ck, cu, co);
        h = fnv64_bytes32(h, co);
        for (int j = 0; j < 32; j++) { cu[j] = ck[j]; ck[j] = co[j]; }
    }

    int64_t rng = INT64_C(94025519);
    int dh_ok = 0;
    uint8_t acc[32] = {0};
    for (int s = 0; s < DH_SESSIONS; s++) {
        uint8_t sa[32], sb[32], pa[32], pb[32], ka[32], kb[32];
        rng = gen_key32(rng, sa);
        rng = gen_key32(rng, sb);
        x25519_ladder256(sa, base9, pa);
        x25519_ladder256(sb, base9, pb);
        x25519_ladder256(sa, pb, ka);
        x25519_ladder256(sb, pa, kb);
        dh_ok += ct_eq32(ka, kb);
        h = fnv64_bytes32(h, ka);
        for (int j = 0; j < 32; j++) acc[j] ^= ka[j];
    }

    h = fnv64_bytes32(h, acc);
    int total_ladders = 6 + CHAIN_ITERS + DH_SESSIONS * 4;
    printf("crypto_curve25519_fe rounds=256 chain=%d dh=%d ladders=%d kat=%d/4 dh_ok=%d/%d chain_head=",
           CHAIN_ITERS, DH_SESSIONS, total_ladders, kat_ok, dh_ok, DH_SESSIONS);
    print_hex_n(ck, 8);
    printf(" dh_xor8=");
    print_hex_n(acc, 8);
    printf(" fnv64=%08x%08x\n", (unsigned int)h.hi, (unsigned int)h.lo);
    return 0;
}
