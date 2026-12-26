/* Constant-Time Curve25519 (X25519) Montgomery Ladder Scalar Multiplication Benchmark
 * using 5x51-bit Radix Field Arithmetic (C99 Reference).
 *
 * Implements RFC 7748 X25519 over GF(2^255 - 19) with overflow-free 26/25-bit split
 * 5x51-bit multiplication and symmetric squaring, branchless XOR-mask conditional swap,
 * Fermat inversion addition chain, constant-time canonical reduction, RFC 7748 Section 5.2
 * & 6.1 test vectors, an iterated Montgomery ladder chain, and deterministic Diffie-Hellman
 * key-exchange pairs. Bit-exact stdout parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MASK51 ((int64_t)0x7FFFFFFFFFFFFLL)
#define MASK32 ((int64_t)0xFFFFFFFFLL)
#define MASK26 ((int64_t)0x3FFFFFFLL)
#define MASK25 ((int64_t)0x1FFFFFFLL)
#define A24_CONST ((int64_t)121665LL)
#define P2_L0 ((int64_t)0xFFFFFFFFFFFDALL)
#define P2_LI ((int64_t)0xFFFFFFFFFFFFELL)
#define ITER_BASE 250
#define DH_PAIRS_BASE 16
#define LCG_MUL ((int64_t)1664525LL)
#define LCG_INC ((int64_t)1013904223LL)
#define DH_SEED ((int64_t)0x25519C99LL)

typedef struct {
    int64_t l0;
    int64_t l1;
    int64_t l2;
    int64_t l3;
    int64_t l4;
} Fe;

typedef struct {
    int64_t hi;
    int64_t lo;
} Fnv64;

static Fnv64 fnv_init(void) {
    Fnv64 h;
    h.hi = 3421674724LL;
    h.lo = 2216829733LL;
    return h;
}

static Fnv64 fnv_byte(Fnv64 h, int64_t b) {
    int64_t lo0 = (h.lo ^ (b & 255LL)) & MASK32;
    int64_t p_lo = lo0 * 435LL;
    int64_t n_lo = p_lo & MASK32;
    int64_t carry = p_lo >> 32;
    int64_t n_hi = (h.hi * 435LL + lo0 * 256LL + carry) & MASK32;
    Fnv64 r;
    r.hi = n_hi;
    r.lo = n_lo;
    return r;
}

static Fnv64 fnv_bytes32(Fnv64 h, const uint8_t xs[32]) {
    for (int i = 0; i < 32; i++) {
        h = fnv_byte(h, (int64_t)xs[i]);
    }
    return h;
}

static Fnv64 fnv_i64(Fnv64 h, int64_t v) {
    for (int i = 0; i < 8; i++) {
        h = fnv_byte(h, (v >> (i * 8)) & 255LL);
    }
    return h;
}

static int64_t lcg_next(int64_t s) {
    return (s * LCG_MUL + LCG_INC) & MASK32;
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return 0;
}

static void from_hex32(const char *s, uint8_t out[32]) {
    for (int i = 0; i < 32; i++) {
        int hi = hex_val(s[i * 2]);
        int lo = hex_val(s[i * 2 + 1]);
        out[i] = (uint8_t)((hi << 4) | lo);
    }
}

static int ct_eq32(const uint8_t a[32], const uint8_t b[32]) {
    int64_t diff = 0;
    for (int i = 0; i < 32; i++) {
        diff |= (int64_t)(a[i] ^ b[i]);
    }
    return (int)(((diff - 1LL) & MASK32) >> 31) & 1;
}

static int ct_nonzero32(const uint8_t a[32]) {
    int64_t acc = 0;
    for (int i = 0; i < 32; i++) {
        acc |= (int64_t)a[i];
    }
    return (int)(((0LL - acc) & MASK32) >> 31) & 1;
}

static Fe fe_add(Fe a, Fe b) {
    Fe r;
    r.l0 = a.l0 + b.l0;
    r.l1 = a.l1 + b.l1;
    r.l2 = a.l2 + b.l2;
    r.l3 = a.l3 + b.l3;
    r.l4 = a.l4 + b.l4;
    return r;
}

static Fe fe_sub(Fe a, Fe b) {
    Fe r;
    r.l0 = a.l0 + P2_L0 - b.l0;
    r.l1 = a.l1 + P2_LI - b.l1;
    r.l2 = a.l2 + P2_LI - b.l2;
    r.l3 = a.l3 + P2_LI - b.l3;
    r.l4 = a.l4 + P2_LI - b.l4;
    return r;
}

static Fe fe_reduce_parts(int64_t lo0, int64_t lo1, int64_t lo2, int64_t lo3, int64_t lo4,
                          int64_t mid0, int64_t mid1, int64_t mid2, int64_t mid3, int64_t mid4) {
    int64_t t0 = lo0 + ((mid0 & MASK25) << 26) + 19LL * (mid4 >> 25);
    int64_t t1 = lo1 + ((mid1 & MASK25) << 26) + (mid0 >> 25);
    int64_t t2 = lo2 + ((mid2 & MASK25) << 26) + (mid1 >> 25);
    int64_t t3 = lo3 + ((mid3 & MASK25) << 26) + (mid2 >> 25);
    int64_t t4 = lo4 + ((mid4 & MASK25) << 26) + (mid3 >> 25);

    int64_t c0 = t0 >> 51;
    int64_t r0 = t0 & MASK51;
    t1 += c0;
    int64_t c1 = t1 >> 51;
    int64_t r1 = t1 & MASK51;
    t2 += c1;
    int64_t c2 = t2 >> 51;
    int64_t r2 = t2 & MASK51;
    t3 += c2;
    int64_t c3 = t3 >> 51;
    int64_t r3 = t3 & MASK51;
    t4 += c3;
    int64_t c4 = t4 >> 51;
    int64_t r4 = t4 & MASK51;
    r0 += c4 * 19LL;
    int64_t c5 = r0 >> 51;
    r0 &= MASK51;
    r1 += c5;
    int64_t c6 = r1 >> 51;
    r1 &= MASK51;
    r2 += c6;

    Fe out;
    out.l0 = r0;
    out.l1 = r1;
    out.l2 = r2;
    out.l3 = r3;
    out.l4 = r4;
    return out;
}

static Fe fe_mul(Fe a, Fe b) {
    int64_t u0 = a.l0 & MASK26, v0 = a.l0 >> 26;
    int64_t u1 = a.l1 & MASK26, v1 = a.l1 >> 26;
    int64_t u2 = a.l2 & MASK26, v2 = a.l2 >> 26;
    int64_t u3 = a.l3 & MASK26, v3 = a.l3 >> 26;
    int64_t u4 = a.l4 & MASK26, v4 = a.l4 >> 26;

    int64_t x0 = b.l0 & MASK26, y0 = b.l0 >> 26;
    int64_t x1 = b.l1 & MASK26, y1 = b.l1 >> 26;
    int64_t x2 = b.l2 & MASK26, y2 = b.l2 >> 26;
    int64_t x3 = b.l3 & MASK26, y3 = b.l3 >> 26;
    int64_t x4 = b.l4 & MASK26, y4 = b.l4 >> 26;

    int64_t lo0 = u0 * x0 + 19LL * (u1 * x4 + u2 * x3 + u3 * x2 + u4 * x1)
                  + 38LL * (v0 * y4 + v1 * y3 + v2 * y2 + v3 * y1 + v4 * y0);
    int64_t lo1 = u0 * x1 + u1 * x0 + 19LL * (u2 * x4 + u3 * x3 + u4 * x2)
                  + 2LL * (v0 * y0) + 38LL * (v1 * y4 + v2 * y3 + v3 * y2 + v4 * y1);
    int64_t lo2 = u0 * x2 + u1 * x1 + u2 * x0 + 19LL * (u3 * x4 + u4 * x3)
                  + 2LL * (v0 * y1 + v1 * y0) + 38LL * (v2 * y4 + v3 * y3 + v4 * y2);
    int64_t lo3 = u0 * x3 + u1 * x2 + u2 * x1 + u3 * x0 + 19LL * (u4 * x4)
                  + 2LL * (v0 * y2 + v1 * y1 + v2 * y0) + 38LL * (v3 * y4 + v4 * y3);
    int64_t lo4 = u0 * x4 + u1 * x3 + u2 * x2 + u3 * x1 + u4 * x0
                  + 2LL * (v0 * y3 + v1 * y2 + v2 * y1 + v3 * y0) + 38LL * (v4 * y4);

    int64_t mid0 = u0 * y0 + v0 * x0
                   + 19LL * (u1 * y4 + v1 * x4 + u2 * y3 + v2 * x3
                             + u3 * y2 + v3 * x2 + u4 * y1 + v4 * x1);
    int64_t mid1 = u0 * y1 + v0 * x1 + u1 * y0 + v1 * x0
                   + 19LL * (u2 * y4 + v2 * x4 + u3 * y3 + v3 * x3 + u4 * y2 + v4 * x2);
    int64_t mid2 = u0 * y2 + v0 * x2 + u1 * y1 + v1 * x1 + u2 * y0 + v2 * x0
                   + 19LL * (u3 * y4 + v3 * x4 + u4 * y3 + v4 * x3);
    int64_t mid3 = u0 * y3 + v0 * x3 + u1 * y2 + v1 * x2 + u2 * y1 + v2 * x1 + u3 * y0 + v3 * x0
                   + 19LL * (u4 * y4 + v4 * x4);
    int64_t mid4 = u0 * y4 + v0 * x4 + u1 * y3 + v1 * x3 + u2 * y2 + v2 * x2
                   + u3 * y1 + v3 * x1 + u4 * y0 + v4 * x0;

    return fe_reduce_parts(lo0, lo1, lo2, lo3, lo4, mid0, mid1, mid2, mid3, mid4);
}

static Fe fe_sq(Fe a) {
    int64_t u0 = a.l0 & MASK26, v0 = a.l0 >> 26;
    int64_t u1 = a.l1 & MASK26, v1 = a.l1 >> 26;
    int64_t u2 = a.l2 & MASK26, v2 = a.l2 >> 26;
    int64_t u3 = a.l3 & MASK26, v3 = a.l3 >> 26;
    int64_t u4 = a.l4 & MASK26, v4 = a.l4 >> 26;

    int64_t lo0 = u0 * u0 + 38LL * (u1 * u4 + u2 * u3)
                  + 76LL * (v0 * v4 + v1 * v3) + 38LL * (v2 * v2);
    int64_t lo1 = 2LL * u0 * u1 + 19LL * (2LL * u2 * u4 + u3 * u3)
                  + 2LL * v0 * v0 + 76LL * (v1 * v4 + v2 * v3);
    int64_t lo2 = 2LL * u0 * u2 + u1 * u1 + 38LL * u3 * u4
                  + 4LL * v0 * v1 + 38LL * (2LL * v2 * v4 + v3 * v3);
    int64_t lo3 = 2LL * (u0 * u3 + u1 * u2) + 19LL * u4 * u4
                  + 2LL * (2LL * v0 * v2 + v1 * v1) + 76LL * v3 * v4;
    int64_t lo4 = 2LL * (u0 * u4 + u1 * u3) + u2 * u2
                  + 4LL * (v0 * v3 + v1 * v2) + 38LL * v4 * v4;

    int64_t mid0 = 2LL * u0 * v0 + 38LL * (u1 * v4 + v1 * u4 + u2 * v3 + v2 * u3);
    int64_t mid1 = 2LL * (u0 * v1 + v0 * u1) + 38LL * (u2 * v4 + v2 * u4 + u3 * v3);
    int64_t mid2 = 2LL * (u0 * v2 + v0 * u2 + u1 * v1) + 38LL * (u3 * v4 + v3 * u4);
    int64_t mid3 = 2LL * (u0 * v3 + v0 * u3 + u1 * v2 + v1 * u2) + 38LL * u4 * v4;
    int64_t mid4 = 2LL * (u0 * v4 + v0 * u4 + u1 * v3 + v1 * u3 + u2 * v2);

    return fe_reduce_parts(lo0, lo1, lo2, lo3, lo4, mid0, mid1, mid2, mid3, mid4);
}

static Fe fe_mul_a24(Fe a) {
    int64_t lo0 = (a.l0 & MASK26) * A24_CONST;
    int64_t lo1 = (a.l1 & MASK26) * A24_CONST;
    int64_t lo2 = (a.l2 & MASK26) * A24_CONST;
    int64_t lo3 = (a.l3 & MASK26) * A24_CONST;
    int64_t lo4 = (a.l4 & MASK26) * A24_CONST;

    int64_t mid0 = (a.l0 >> 26) * A24_CONST;
    int64_t mid1 = (a.l1 >> 26) * A24_CONST;
    int64_t mid2 = (a.l2 >> 26) * A24_CONST;
    int64_t mid3 = (a.l3 >> 26) * A24_CONST;
    int64_t mid4 = (a.l4 >> 26) * A24_CONST;

    return fe_reduce_parts(lo0, lo1, lo2, lo3, lo4, mid0, mid1, mid2, mid3, mid4);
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
    Fe z9 = fe_mul(fe_sq_n(z2, 2), z);
    Fe z11 = fe_mul(z9, z2);
    Fe t0 = fe_sq(z11);
    Fe z_5_0 = fe_mul(t0, z9);
    Fe z_10_0 = fe_mul(fe_sq_n(z_5_0, 5), z_5_0);
    Fe z_20_0 = fe_mul(fe_sq_n(z_10_0, 10), z_10_0);
    Fe z_40_0 = fe_mul(fe_sq_n(z_20_0, 20), z_20_0);
    Fe z_50_0 = fe_mul(fe_sq_n(z_40_0, 10), z_10_0);
    Fe z_100_0 = fe_mul(fe_sq_n(z_50_0, 50), z_50_0);
    Fe z_200_0 = fe_mul(fe_sq_n(z_100_0, 100), z_100_0);
    Fe z_250_0 = fe_mul(fe_sq_n(z_200_0, 50), z_50_0);
    return fe_mul(fe_sq_n(z_250_0, 5), z11);
}

static int64_t load_le_u57(const uint8_t b[32], int off) {
    int64_t v = 0;
    for (int i = 0; i < 8; i++) {
        int idx = off + i;
        if (idx < 32) {
            int64_t byte_v = (int64_t)b[idx];
            if (idx == 31) byte_v &= 127LL;
            if (i == 7) byte_v &= 1LL;
            v |= byte_v << (i * 8);
        }
    }
    return v;
}

static Fe fe_from_bytes(const uint8_t b[32]) {
    Fe r;
    r.l0 = load_le_u57(b, 0) & MASK51;
    r.l1 = (load_le_u57(b, 6) >> 3) & MASK51;
    r.l2 = (load_le_u57(b, 12) >> 6) & MASK51;
    r.l3 = (load_le_u57(b, 19) >> 1) & MASK51;
    r.l4 = (load_le_u57(b, 25) >> 4) & MASK51;
    return r;
}

static void fe_to_bytes(Fe a, uint8_t out[32]) {
    int64_t h0 = a.l0, h1 = a.l1, h2 = a.l2, h3 = a.l3, h4 = a.l4;
    int64_t c;
    c = h0 >> 51; h0 &= MASK51; h1 += c;
    c = h1 >> 51; h1 &= MASK51; h2 += c;
    c = h2 >> 51; h2 &= MASK51; h3 += c;
    c = h3 >> 51; h3 &= MASK51; h4 += c;
    c = h4 >> 51; h4 &= MASK51; h0 += c * 19LL;
    c = h0 >> 51; h0 &= MASK51; h1 += c;

    int64_t q = (h0 + 19LL) >> 51;
    q = (h1 + q) >> 51;
    q = (h2 + q) >> 51;
    q = (h3 + q) >> 51;
    q = (h4 + q) >> 51;

    h0 += 19LL * q;
    c = h0 >> 51; h0 &= MASK51; h1 += c;
    c = h1 >> 51; h1 &= MASK51; h2 += c;
    c = h2 >> 51; h2 &= MASK51; h3 += c;
    c = h3 >> 51; h3 &= MASK51; h4 += c;
    h4 &= MASK51;

    int64_t limbs[5] = { h0, h1, h2, h3, h4 };
    for (int i = 0; i < 32; i++) {
        int bit = i * 8;
        int li = bit / 51;
        int sh = bit % 51;
        int64_t v = limbs[li] >> sh;
        if (sh > 43 && li < 4) {
            v |= limbs[li + 1] << (51 - sh);
        }
        out[i] = (uint8_t)(v & 255LL);
    }
}

static void fe_cswap(int64_t swap, Fe *a, Fe *b) {
    int64_t mask = 0LL - swap;
    int64_t d0 = mask & (a->l0 ^ b->l0);
    int64_t d1 = mask & (a->l1 ^ b->l1);
    int64_t d2 = mask & (a->l2 ^ b->l2);
    int64_t d3 = mask & (a->l3 ^ b->l3);
    int64_t d4 = mask & (a->l4 ^ b->l4);
    a->l0 ^= d0; b->l0 ^= d0;
    a->l1 ^= d1; b->l1 ^= d1;
    a->l2 ^= d2; b->l2 ^= d2;
    a->l3 ^= d3; b->l3 ^= d3;
    a->l4 ^= d4; b->l4 ^= d4;
}

static void x25519(const uint8_t scalar_in[32], const uint8_t u_in[32], uint8_t out[32]) {
    uint8_t k[32];
    for (int i = 0; i < 32; i++) k[i] = scalar_in[i];
    k[0] &= 248U;
    k[31] &= 127U;
    k[31] |= 64U;

    Fe x1 = fe_from_bytes(u_in);
    Fe x2 = { 1, 0, 0, 0, 0 };
    Fe z2 = { 0, 0, 0, 0, 0 };
    Fe x3 = x1;
    Fe z3 = { 1, 0, 0, 0, 0 };
    int64_t swap = 0;

    for (int t = 254; t >= 0; t--) {
        int64_t kt = (int64_t)((k[t >> 3] >> (t & 7)) & 1U);
        swap ^= kt;
        fe_cswap(swap, &x2, &x3);
        fe_cswap(swap, &z2, &z3);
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
    fe_cswap(swap, &x2, &x3);
    fe_cswap(swap, &z2, &z3);

    Fe res = fe_mul(x2, fe_inv(z2));
    fe_to_bytes(res, out);
}

static void print_hex_prefix8(const uint8_t xs[32]) {
    static const char HEX[] = "0123456789abcdef";
    char buf[17];
    for (int i = 0; i < 8; i++) {
        buf[i * 2] = HEX[(xs[i] >> 4) & 15];
        buf[i * 2 + 1] = HEX[xs[i] & 15];
    }
    buf[16] = '\0';
    fputs(buf, stdout);
}

static void print_fnv_hex(Fnv64 h) {
    static const char HEX[] = "0123456789abcdef";
    char buf[17];
    for (int i = 0; i < 8; i++) {
        buf[i] = HEX[(h.hi >> ((7 - i) * 4)) & 15];
        buf[i + 8] = HEX[(h.lo >> ((7 - i) * 4)) & 15];
    }
    buf[16] = '\0';
    fputs(buf, stdout);
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }

    int iters = ITER_BASE * scale;
    int dh_pairs = DH_PAIRS_BASE * scale;
    Fnv64 checksum = fnv_init();

    uint8_t base9[32];
    for (int i = 0; i < 32; i++) base9[i] = 0;
    base9[0] = 9;

    /* RFC 7748 Section 5.2 test vector 1 */
    uint8_t k1[32], u1[32], exp1[32], out1[32];
    from_hex32("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4", k1);
    from_hex32("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c", u1);
    from_hex32("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552", exp1);
    x25519(k1, u1, out1);
    int v1_ok = ct_eq32(out1, exp1);
    checksum = fnv_bytes32(checksum, out1);

    /* RFC 7748 Section 5.2 test vector 2 */
    uint8_t k2[32], u2[32], exp2[32], out2[32];
    from_hex32("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d", k2);
    from_hex32("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493", u2);
    from_hex32("95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957", exp2);
    x25519(k2, u2, out2);
    int v2_ok = ct_eq32(out2, exp2);
    checksum = fnv_bytes32(checksum, out2);

    /* RFC 7748 Section 6.1 Alice/Bob Diffie-Hellman test vector */
    uint8_t a_priv[32], b_priv[32], a_exp[32], b_exp[32], s_exp[32];
    uint8_t a_pub[32], b_pub[32], s_ab[32], s_ba[32];
    from_hex32("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a", a_priv);
    from_hex32("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb", b_priv);
    from_hex32("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a", a_exp);
    from_hex32("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f", b_exp);
    from_hex32("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742", s_exp);
    x25519(a_priv, base9, a_pub);
    x25519(b_priv, base9, b_pub);
    x25519(a_priv, b_pub, s_ab);
    x25519(b_priv, a_pub, s_ba);
    int v3_ok = ct_eq32(a_pub, a_exp) & ct_eq32(b_pub, b_exp)
                & ct_eq32(s_ab, s_exp) & ct_eq32(s_ba, s_exp);
    checksum = fnv_bytes32(checksum, s_ab);

    /* Iterated Montgomery ladder chain starting from k=9, u=9 */
    uint8_t cur_k[32], cur_u[32], nxt_k[32];
    for (int i = 0; i < 32; i++) {
        cur_k[i] = base9[i];
        cur_u[i] = base9[i];
    }
    for (int i = 0; i < iters; i++) {
        x25519(cur_k, cur_u, nxt_k);
        for (int j = 0; j < 32; j++) {
            cur_u[j] = cur_k[j];
            cur_k[j] = nxt_k[j];
        }
        if ((i & 31) == 31 || i == iters - 1) {
            checksum = fnv_bytes32(checksum, cur_k);
        }
    }
    int iter_nz = ct_nonzero32(cur_k);

    /* Deterministic PRNG Diffie-Hellman key exchange batch */
    int64_t rng = DH_SEED;
    int dh_matches = 0;
    for (int p = 0; p < dh_pairs; p++) {
        uint8_t sk_a[32], sk_b[32], pk_a[32], pk_b[32], sh_a[32], sh_b[32];
        for (int i = 0; i < 32; i++) {
            rng = lcg_next(rng);
            sk_a[i] = (uint8_t)((rng >> 16) & 255LL);
        }
        for (int i = 0; i < 32; i++) {
            rng = lcg_next(rng);
            sk_b[i] = (uint8_t)((rng >> 16) & 255LL);
        }
        x25519(sk_a, base9, pk_a);
        x25519(sk_b, base9, pk_b);
        x25519(sk_a, pk_b, sh_a);
        x25519(sk_b, pk_a, sh_b);
        dh_matches += ct_eq32(sh_a, sh_b) & ct_nonzero32(sh_a);
        checksum = fnv_bytes32(checksum, sh_a);
    }

    int64_t total_muls = 6LL + (int64_t)iters + (int64_t)dh_pairs * 4LL;
    checksum = fnv_i64(checksum, total_muls);
    checksum = fnv_i64(checksum, (int64_t)dh_matches);

    printf("crypto_curve25519_mont_ladder scale=%d iters=%d dh_pairs=%d scalar_muls=%lld\n",
           scale, iters, dh_pairs, (long long)total_muls);
    printf("vectors rfc7748_v1=%d rfc7748_v2=%d rfc7748_dh=%d iter_nz=%d dh_matches=%d/%d\n",
           v1_ok, v2_ok, v3_ok, iter_nz, dh_matches, dh_pairs);
    fputs("result iter_head=", stdout);
    print_hex_prefix8(cur_k);
    fputs(" dh_head=", stdout);
    print_hex_prefix8(s_ab);
    fputs(" fnv64=", stdout);
    print_fnv_hex(checksum);
    fputc('\n', stdout);
    return 0;
}
