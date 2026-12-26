/*
 * Constant-Time RFC 7748 Curve25519 (X25519) Montgomery Ladder Benchmark (Strict C99)
 *
 * Implements 5x51-bit limb arithmetic over GF(2^255 - 19) using overflow-free
 * 10x25.5-bit split multiplication and symmetric squaring in pure 64-bit
 * integer arithmetic, branchless XOR-mask conditional swap, Fermat inversion
 * addition chain, canonical constant-time reduction, RFC 7748 Section 5.2 &
 * 6.1 official test vectors, a 100*scale iterated Montgomery ladder, and
 * 16*scale deterministic Diffie-Hellman key exchanges.
 *
 * Bit-exact deterministic stdout parity with crypto_x25519_ladder_ct.zed.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MASK51 ((uint64_t)0x7ffffffffffffULL)
#define MASK26 ((uint64_t)0x3ffffffULL)
#define MASK25 ((uint64_t)0x1ffffffULL)
#define A24_CONST ((uint64_t)121665ULL)
#define P2_L0 ((uint64_t)0xfffffffffffdaULL)
#define P2_LI ((uint64_t)0xffffffffffffeULL)

#define ITER_PER_SCALE 100
#define DH_PAIRS_PER_SCALE 16

typedef struct {
    uint64_t l0, l1, l2, l3, l4;
} Fe;

typedef struct {
    uint8_t b[32];
} Bytes32;

static uint64_t fnv_byte(uint64_t h, uint8_t v) {
    h ^= (uint64_t)v;
    h *= 1099511628211ULL;
    return h;
}

static uint64_t fnv_bytes32(uint64_t h, const Bytes32 *x) {
    for (int i = 0; i < 32; i++) {
        h = fnv_byte(h, x->b[i]);
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int i = 0; i < 8; i++) {
        h = fnv_byte(h, (uint8_t)((u >> (i * 8)) & 0xffULL));
    }
    return h;
}

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((uint64_t)s * 1664525ULL + 1013904223ULL);
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return 0;
}

static Bytes32 from_hex32(const char *s) {
    Bytes32 out;
    for (int i = 0; i < 32; i++) {
        int hi = hex_val(s[2 * i]);
        int lo = hex_val(s[2 * i + 1]);
        out.b[i] = (uint8_t)((hi << 4) | lo);
    }
    return out;
}

static void hex_prefix8(const Bytes32 *x, char out[17]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 8; i++) {
        out[2 * i] = HEX[(x->b[i] >> 4) & 0xf];
        out[2 * i + 1] = HEX[x->b[i] & 0xf];
    }
    out[16] = '\0';
}

static int ct_eq32(const Bytes32 *a, const Bytes32 *b) {
    uint32_t diff = 0;
    for (int i = 0; i < 32; i++) {
        diff |= (uint32_t)(a->b[i] ^ b->b[i]);
    }
    return (int)((diff - 1U) >> 31);
}

static int ct_nonzero32(const Bytes32 *a) {
    uint32_t acc = 0;
    for (int i = 0; i < 32; i++) {
        acc |= (uint32_t)a->b[i];
    }
    return (int)((0U - acc) >> 31);
}

static Fe fe_make(uint64_t l0, uint64_t l1, uint64_t l2, uint64_t l3, uint64_t l4) {
    Fe r;
    r.l0 = l0;
    r.l1 = l1;
    r.l2 = l2;
    r.l3 = l3;
    r.l4 = l4;
    return r;
}

static Fe fe_add(Fe a, Fe b) {
    return fe_make(a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3, a.l4 + b.l4);
}

static Fe fe_sub(Fe a, Fe b) {
    return fe_make(
        a.l0 + P2_L0 - b.l0,
        a.l1 + P2_LI - b.l1,
        a.l2 + P2_LI - b.l2,
        a.l3 + P2_LI - b.l3,
        a.l4 + P2_LI - b.l4
    );
}

static void fe_cswap(Fe *a, Fe *b, uint64_t swap) {
    uint64_t mk = 0ULL - swap;
    uint64_t d0 = (a->l0 ^ b->l0) & mk;
    uint64_t d1 = (a->l1 ^ b->l1) & mk;
    uint64_t d2 = (a->l2 ^ b->l2) & mk;
    uint64_t d3 = (a->l3 ^ b->l3) & mk;
    uint64_t d4 = (a->l4 ^ b->l4) & mk;
    a->l0 ^= d0; b->l0 ^= d0;
    a->l1 ^= d1; b->l1 ^= d1;
    a->l2 ^= d2; b->l2 ^= d2;
    a->l3 ^= d3; b->l3 ^= d3;
    a->l4 ^= d4; b->l4 ^= d4;
}

static Fe fe_carry10(
    uint64_t c0, uint64_t c1, uint64_t c2, uint64_t c3, uint64_t c4,
    uint64_t c5, uint64_t c6, uint64_t c7, uint64_t c8, uint64_t c9
) {
    c1 += c0 >> 26; c0 &= MASK26;
    c2 += c1 >> 25; c1 &= MASK25;
    c3 += c2 >> 26; c2 &= MASK26;
    c4 += c3 >> 25; c3 &= MASK25;
    c5 += c4 >> 26; c4 &= MASK26;
    c6 += c5 >> 25; c5 &= MASK25;
    c7 += c6 >> 26; c6 &= MASK26;
    c8 += c7 >> 25; c7 &= MASK25;
    c9 += c8 >> 26; c8 &= MASK26;
    c0 += (c9 >> 25) * 19ULL; c9 &= MASK25;
    c1 += c0 >> 26; c0 &= MASK26;
    return fe_make(
        c0 | (c1 << 26),
        c2 | (c3 << 26),
        c4 | (c5 << 26),
        c6 | (c7 << 26),
        c8 | (c9 << 26)
    );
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
    uint64_t a1_2 = a1 * 2ULL, a3_2 = a3 * 2ULL, a5_2 = a5 * 2ULL;
    uint64_t a7_2 = a7 * 2ULL, a9_2 = a9 * 2ULL;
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
    return fe_carry10(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9);
}

static Fe fe_sq(Fe a) {
    uint64_t a0 = a.l0 & MASK26, a1 = a.l0 >> 26;
    uint64_t a2 = a.l1 & MASK26, a3 = a.l1 >> 26;
    uint64_t a4 = a.l2 & MASK26, a5 = a.l2 >> 26;
    uint64_t a6 = a.l3 & MASK26, a7 = a.l3 >> 26;
    uint64_t a8 = a.l4 & MASK26, a9 = a.l4 >> 26;
    uint64_t a0_2 = a0 * 2ULL, a1_2 = a1 * 2ULL, a2_2 = a2 * 2ULL;
    uint64_t a3_2 = a3 * 2ULL, a4_2 = a4 * 2ULL, a5_2 = a5 * 2ULL;
    uint64_t a7_2 = a7 * 2ULL;
    uint64_t a5_38 = a5 * 38ULL, a6_38 = a6 * 38ULL, a7_38 = a7 * 38ULL;
    uint64_t a8_38 = a8 * 38ULL, a9_38 = a9 * 38ULL;
    uint64_t a7_76 = a7 * 76ULL, a9_76 = a9 * 76ULL;

    uint64_t c0 = a0 * a0 + a1 * a9_76 + a2 * a8_38 + a3 * a7_76 + a4 * a6_38 + a5 * a5_38;
    uint64_t c1 = a0_2 * a1 + a2 * a9_38 + a3 * a8_38 + a4 * a7_38 + a5 * a6_38;
    uint64_t c2 = a0_2 * a2 + a1_2 * a1 + a3 * a9_76 + a4 * a8_38 + a5 * a7_76 + a6 * a6 * 19ULL;
    uint64_t c3 = a0_2 * a3 + a1_2 * a2 + a4 * a9_38 + a5 * a8_38 + a6 * a7_38;
    uint64_t c4 = a0_2 * a4 + a1_2 * a3_2 + a2 * a2 + a5 * a9_76 + a6 * a8_38 + a7 * a7_38;
    uint64_t c5 = a0_2 * a5 + a1_2 * a4 + a2_2 * a3 + a6 * a9_38 + a7 * a8_38;
    uint64_t c6 = a0_2 * a6 + a1_2 * a5_2 + a2_2 * a4 + a3_2 * a3 + a7 * a9_76 + a8 * a8 * 19ULL;
    uint64_t c7 = a0_2 * a7 + a1_2 * a6 + a2_2 * a5 + a3_2 * a4 + a8 * a9_38;
    uint64_t c8 = a0_2 * a8 + a1_2 * a7_2 + a2_2 * a6 + a3_2 * a5_2 + a4 * a4 + a9 * a9_38;
    uint64_t c9 = a0_2 * a9 + a1_2 * a8 + a2_2 * a7 + a3_2 * a6 + a4_2 * a5;
    return fe_carry10(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9);
}

static Fe fe_mul_a24(Fe a) {
    uint64_t c0 = (a.l0 & MASK26) * A24_CONST;
    uint64_t c1 = (a.l0 >> 26) * A24_CONST;
    uint64_t c2 = (a.l1 & MASK26) * A24_CONST;
    uint64_t c3 = (a.l1 >> 26) * A24_CONST;
    uint64_t c4 = (a.l2 & MASK26) * A24_CONST;
    uint64_t c5 = (a.l2 >> 26) * A24_CONST;
    uint64_t c6 = (a.l3 & MASK26) * A24_CONST;
    uint64_t c7 = (a.l3 >> 26) * A24_CONST;
    uint64_t c8 = (a.l4 & MASK26) * A24_CONST;
    uint64_t c9 = (a.l4 >> 26) * A24_CONST;
    return fe_carry10(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9);
}

static Fe fe_sqn(Fe a, int n) {
    for (int i = 0; i < n; i++) {
        a = fe_sq(a);
    }
    return a;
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

static Fe fe_canonical(Fe a) {
    uint64_t l0 = a.l0, l1 = a.l1, l2 = a.l2, l3 = a.l3, l4 = a.l4;
    for (int r = 0; r < 2; r++) {
        l1 += l0 >> 51; l0 &= MASK51;
        l2 += l1 >> 51; l1 &= MASK51;
        l3 += l2 >> 51; l2 &= MASK51;
        l4 += l3 >> 51; l3 &= MASK51;
        l0 += (l4 >> 51) * 19ULL; l4 &= MASK51;
    }
    uint64_t t0 = l0 + 19ULL;
    uint64_t t1 = l1 + (t0 >> 51);
    uint64_t t2 = l2 + (t1 >> 51);
    uint64_t t3 = l3 + (t2 >> 51);
    uint64_t t4 = l4 + (t3 >> 51);
    uint64_t mk = 0ULL - (t4 >> 51);
    l0 ^= (l0 ^ (t0 & MASK51)) & mk;
    l1 ^= (l1 ^ (t1 & MASK51)) & mk;
    l2 ^= (l2 ^ (t2 & MASK51)) & mk;
    l3 ^= (l3 ^ (t3 & MASK51)) & mk;
    l4 ^= (l4 ^ (t4 & MASK51)) & mk;
    return fe_make(l0, l1, l2, l3, l4);
}

static uint64_t load_le_bits(const uint8_t b[32], int start_byte) {
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) {
        if (start_byte + i < 32) {
            v |= ((uint64_t)b[start_byte + i]) << (i * 8);
        }
    }
    return v;
}

static Fe fe_from_bytes(const Bytes32 *in) {
    uint8_t u[32];
    for (int i = 0; i < 32; i++) u[i] = in->b[i];
    u[31] &= 0x7fU;
    uint64_t l0 = load_le_bits(u, 0) & MASK51;
    uint64_t l1 = (load_le_bits(u, 6) >> 3) & MASK51;
    uint64_t l2 = (load_le_bits(u, 12) >> 6) & MASK51;
    uint64_t l3 = (load_le_bits(u, 19) >> 1) & MASK51;
    uint64_t l4 = (load_le_bits(u, 25) >> 4) & MASK51;
    return fe_make(l0, l1, l2, l3, l4);
}

static Bytes32 fe_to_bytes(Fe a) {
    Fe c = fe_canonical(a);
    Bytes32 out;
    uint64_t w0 = c.l0 | (c.l1 << 51);
    uint64_t w1 = (c.l1 >> 13) | (c.l2 << 38);
    uint64_t w2 = (c.l2 >> 26) | (c.l3 << 25);
    uint64_t w3 = (c.l3 >> 39) | (c.l4 << 12);
    for (int i = 0; i < 8; i++) {
        out.b[i] = (uint8_t)((w0 >> (i * 8)) & 0xffULL);
        out.b[8 + i] = (uint8_t)((w1 >> (i * 8)) & 0xffULL);
        out.b[16 + i] = (uint8_t)((w2 >> (i * 8)) & 0xffULL);
        out.b[24 + i] = (uint8_t)((w3 >> (i * 8)) & 0xffULL);
    }
    return out;
}

static Bytes32 x25519(const Bytes32 *scalar, const Bytes32 *u_bytes) {
    uint8_t k[32];
    for (int i = 0; i < 32; i++) k[i] = scalar->b[i];
    k[0] &= 248U;
    k[31] &= 127U;
    k[31] |= 64U;

    Fe x1 = fe_from_bytes(u_bytes);
    Fe x2 = fe_make(1, 0, 0, 0, 0);
    Fe z2 = fe_make(0, 0, 0, 0, 0);
    Fe x3 = x1;
    Fe z3 = fe_make(1, 0, 0, 0, 0);
    uint64_t swap = 0;

    for (int t = 254; t >= 0; t--) {
        uint64_t kt = (uint64_t)((k[t >> 3] >> (t & 7)) & 1U);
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
    return fe_to_bytes(fe_mul(x2, fe_inv(z2)));
}

static Bytes32 basepoint(void) {
    Bytes32 u;
    for (int i = 0; i < 32; i++) u.b[i] = 0;
    u.b[0] = 9;
    return u;
}

static Bytes32 gen_key(uint32_t *rng) {
    Bytes32 k;
    for (int i = 0; i < 32; i++) {
        *rng = lcg_next(*rng);
        k.b[i] = (uint8_t)((*rng >> 16) & 0xffU);
    }
    return k;
}

static int64_t parse_pos_int(const char *s, int64_t fallback) {
    if (!s || !s[0]) return fallback;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return fallback;
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1048575) return 1048575;
    }
    return acc > 0 ? acc : fallback;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_iter = scale * ITER_PER_SCALE;
    int64_t n_dh = scale * DH_PAIRS_PER_SCALE;
    Bytes32 g9 = basepoint();
    uint64_t h = 0xcbf29ce484222325ULL;

    /* Phase 1: RFC 7748 Section 5.2 & 6.1 official test vectors */
    Bytes32 k1 = from_hex32("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4");
    Bytes32 u1 = from_hex32("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c");
    Bytes32 e1 = from_hex32("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552");
    Bytes32 r1 = x25519(&k1, &u1);
    int64_t kat1 = ct_eq32(&r1, &e1);

    Bytes32 k2 = from_hex32("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d");
    Bytes32 u2 = from_hex32("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493");
    Bytes32 e2 = from_hex32("95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957");
    Bytes32 r2 = x25519(&k2, &u2);
    int64_t kat2 = ct_eq32(&r2, &e2);

    Bytes32 e_it1 = from_hex32("422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079");
    Bytes32 r_it1 = x25519(&g9, &g9);
    int64_t kat3 = ct_eq32(&r_it1, &e_it1);

    Bytes32 a_sk = from_hex32("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a");
    Bytes32 a_pk_exp = from_hex32("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a");
    Bytes32 b_sk = from_hex32("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb");
    Bytes32 b_pk_exp = from_hex32("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f");
    Bytes32 sh_exp = from_hex32("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742");
    Bytes32 a_pk = x25519(&a_sk, &g9);
    Bytes32 b_pk = x25519(&b_sk, &g9);
    Bytes32 sh_ab = x25519(&a_sk, &b_pk);
    Bytes32 sh_ba = x25519(&b_sk, &a_pk);
    int64_t kat4 = ct_eq32(&a_pk, &a_pk_exp) & ct_eq32(&b_pk, &b_pk_exp);
    int64_t kat5 = ct_eq32(&sh_ab, &sh_exp) & ct_eq32(&sh_ba, &sh_exp);
    int64_t kat_pass = kat1 + kat2 + kat3 + kat4 + kat5;
    h = fnv_bytes32(h, &r1);
    h = fnv_bytes32(h, &r2);
    h = fnv_bytes32(h, &r_it1);
    h = fnv_bytes32(h, &sh_ab);

    /* Phase 2: Iterated Montgomery ladder (100 * scale sequential steps) */
    Bytes32 ik = g9;
    Bytes32 iu = g9;
    for (int64_t i = 0; i < n_iter; i++) {
        Bytes32 nk = x25519(&ik, &iu);
        iu = ik;
        ik = nk;
        h = fnv_bytes32(h, &ik);
    }
    char iter_head[17];
    hex_prefix8(&ik, iter_head);

    /* Phase 3: Deterministic Diffie-Hellman key exchange batch (16 * scale pairs) */
    uint32_t rng = 0x25519c99U;
    int64_t dh_ok = 0;
    for (int64_t i = 0; i < n_dh; i++) {
        Bytes32 sa = gen_key(&rng);
        Bytes32 sb = gen_key(&rng);
        Bytes32 pa = x25519(&sa, &g9);
        Bytes32 pb = x25519(&sb, &g9);
        Bytes32 sab = x25519(&sa, &pb);
        Bytes32 sba = x25519(&sb, &pa);
        int64_t ok = (int64_t)(ct_eq32(&sab, &sba) & ct_nonzero32(&sab));
        dh_ok += ok;
        h = fnv_bytes32(h, &sab);
    }
    h = fnv_i64(h, kat_pass);
    h = fnv_i64(h, dh_ok);

    int64_t total_muls = 7 + n_iter + n_dh * 4;
    printf("crypto_x25519_ladder_ct scale=%" PRId64 " total_muls=%" PRId64
           " kat_pass=%" PRId64 "/5 iter_steps=%" PRId64 " iter_head=%s"
           " dh_ok=%" PRId64 "/%" PRId64 " fnv64=%016" PRIx64 "\n",
           scale, total_muls, kat_pass, n_iter, iter_head, dh_ok, n_dh, h);
    return 0;
}
