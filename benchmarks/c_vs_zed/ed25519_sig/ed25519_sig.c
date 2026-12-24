/*
 * RFC 8032 Ed25519 Edwards25519 Signature & Extended-Twisted-Edwards Scalar-Mul Benchmark (C99 Reference).
 *
 * Implements FIPS 180-4 SHA-512, constant-time 5x51-bit GF(2^255 - 19) prime field arithmetic
 * (portable ISO C99, zero 128-bit extensions), 21-bit limb scalar arithmetic mod L,
 * projective extended Twisted Edwards coordinates (X:Y:Z:T) with complete unified addition,
 * dedicated doubling, constant-time 4-bit windowed fixed-base & variable-base scalar multiplication,
 * RFC 8032 Section 7.1 test vector self-check, and deterministic keygen + sign + verify over N*8 messages.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const uint64_t M51 = 2251799813685247ULL;
static const uint64_t M26 = 67108863ULL;
static const uint64_t M25 = 33554431ULL;
static const uint64_t M21 = 2097151ULL;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const uint64_t SHA512_K[80] = {
    0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL, 0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
    0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL, 0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
    0xd807aa98a3030242ULL, 0x12835b0145706fbeULL, 0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
    0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL, 0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
    0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL, 0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
    0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL, 0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
    0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL, 0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
    0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL, 0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
    0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL, 0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
    0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL, 0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
    0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL, 0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
    0xd192e819d6ef5218ULL, 0xd69906245565a910ULL, 0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
    0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL, 0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
    0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL, 0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
    0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL, 0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
    0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL, 0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
    0xca273eceea26619cULL, 0xd186b8c721c0c207ULL, 0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
    0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL, 0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
    0x28db77f523047d84ULL, 0x32caab7b40c72493ULL, 0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
    0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL, 0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

static inline uint64_t rotr64(uint64_t x, int n) {
    return (x >> n) | (x << (64 - n));
}

static void sha512_compress(uint64_t st[8], const uint8_t blk[128]) {
    uint64_t w[80];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint64_t)blk[i * 8 + 0] << 56) | ((uint64_t)blk[i * 8 + 1] << 48) |
               ((uint64_t)blk[i * 8 + 2] << 40) | ((uint64_t)blk[i * 8 + 3] << 32) |
               ((uint64_t)blk[i * 8 + 4] << 24) | ((uint64_t)blk[i * 8 + 5] << 16) |
               ((uint64_t)blk[i * 8 + 6] << 8) | (uint64_t)blk[i * 8 + 7];
    }
    for (int i = 16; i < 80; i++) {
        uint64_t s0 = rotr64(w[i - 15], 1) ^ rotr64(w[i - 15], 8) ^ (w[i - 15] >> 7);
        uint64_t s1 = rotr64(w[i - 2], 19) ^ rotr64(w[i - 2], 61) ^ (w[i - 2] >> 6);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint64_t a = st[0], b = st[1], c = st[2], d = st[3];
    uint64_t e = st[4], f = st[5], g = st[6], h = st[7];
    for (int i = 0; i < 80; i++) {
        uint64_t s1 = rotr64(e, 14) ^ rotr64(e, 18) ^ rotr64(e, 41);
        uint64_t ch = (e & f) ^ ((~e) & g);
        uint64_t t1 = h + s1 + ch + SHA512_K[i] + w[i];
        uint64_t s0 = rotr64(a, 28) ^ rotr64(a, 34) ^ rotr64(a, 39);
        uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint64_t t2 = s0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    st[0] += a; st[1] += b; st[2] += c; st[3] += d;
    st[4] += e; st[5] += f; st[6] += g; st[7] += h;
}

static void sha512(const uint8_t *msg, size_t len, uint8_t out[64]) {
    uint64_t st[8] = {
        0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL, 0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
        0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL, 0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
    };
    size_t off = 0;
    while (off + 128 <= len) {
        sha512_compress(st, msg + off);
        off += 128;
    }
    uint8_t pad[256];
    memset(pad, 0, sizeof(pad));
    size_t rem = len - off;
    if (rem > 0) {
        memcpy(pad, msg + off, rem);
    }
    pad[rem] = 0x80u;
    size_t pad_len = (rem + 17 <= 128) ? 128 : 256;
    uint64_t bits = (uint64_t)len * 8ULL;
    for (int i = 0; i < 8; i++) {
        pad[pad_len - 1 - (size_t)i] = (uint8_t)((bits >> (i * 8)) & 0xFFu);
    }
    sha512_compress(st, pad);
    if (pad_len == 256) {
        sha512_compress(st, pad + 128);
    }
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            out[i * 8 + j] = (uint8_t)((st[i] >> ((7 - j) * 8)) & 0xFFu);
        }
    }
}

/* 5x51-bit GF(2^255 - 19) field element */
typedef struct {
    uint64_t h0, h1, h2, h3, h4;
} Fe;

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
static const Fe FE_SQRTM1 = {
    1718705420411056ULL, 234908883556509ULL, 2233514472574048ULL,
    2117202627021982ULL, 765476049583133ULL
};
static const Fe FE_BX = {
    1738742601995546ULL, 1146398526822698ULL, 2070867633025821ULL,
    562264141797630ULL, 587772402128613ULL
};
static const Fe FE_BY = {
    1801439850948184ULL, 1351079888211148ULL, 450359962737049ULL,
    900719925474099ULL, 1801439850948198ULL
};
static const Fe FE_BT = {
    1841354044333475ULL, 16398895984059ULL, 755974180946558ULL,
    900171276175154ULL, 1821297809914039ULL
};

static inline uint64_t ct_sel(uint64_t m, uint64_t a, uint64_t b) {
    return a ^ (m & (a ^ b));
}

static inline Fe fe_carry5(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4) {
    uint64_t b1 = a1 + (a0 >> 51);
    uint64_t b2 = a2 + (b1 >> 51);
    uint64_t b3 = a3 + (b2 >> 51);
    uint64_t b4 = a4 + (b3 >> 51);
    uint64_t c0 = (a0 & M51) + (b4 >> 51) * 19ULL;
    uint64_t c1 = (b1 & M51) + (c0 >> 51);
    uint64_t c2 = (b2 & M51) + (c1 >> 51);
    uint64_t c3 = (b3 & M51) + (c2 >> 51);
    uint64_t c4 = (b4 & M51) + (c3 >> 51);
    Fe r = {(c0 & M51) + (c4 >> 51) * 19ULL, c1 & M51, c2 & M51, c3 & M51, c4 & M51};
    return r;
}

static inline Fe fe_add(Fe a, Fe b) {
    return fe_carry5(a.h0 + b.h0, a.h1 + b.h1, a.h2 + b.h2, a.h3 + b.h3, a.h4 + b.h4);
}

static inline Fe fe_sub(Fe a, Fe b) {
    return fe_carry5(
        a.h0 + 4503599627370458ULL - b.h0,
        a.h1 + 4503599627370494ULL - b.h1,
        a.h2 + 4503599627370494ULL - b.h2,
        a.h3 + 4503599627370494ULL - b.h3,
        a.h4 + 4503599627370494ULL - b.h4
    );
}

static inline Fe fe_neg(Fe a) {
    return fe_sub(FE_ZERO, a);
}

static inline Fe fe_carry10(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e,
                            uint64_t f, uint64_t g, uint64_t h, uint64_t i, uint64_t j) {
    uint64_t u1 = b + (a >> 26);
    uint64_t u2 = c + (u1 >> 25);
    uint64_t u3 = d + (u2 >> 26);
    uint64_t u4 = e + (u3 >> 25);
    uint64_t u5 = f + (u4 >> 26);
    uint64_t u6 = g + (u5 >> 25);
    uint64_t u7 = h + (u6 >> 26);
    uint64_t u8 = i + (u7 >> 25);
    uint64_t u9 = j + (u8 >> 26);
    uint64_t v0 = (a & M26) + (u9 >> 25) * 19ULL;
    uint64_t v1 = (u1 & M25) + (v0 >> 26);
    uint64_t h0 = (v0 & M26) + ((v1 & M25) << 26);
    uint64_t h1 = (u2 & M26) + (v1 >> 25) + ((u3 & M25) << 26);
    uint64_t h2 = (u4 & M26) + ((u5 & M25) << 26);
    uint64_t h3 = (u6 & M26) + ((u7 & M25) << 26);
    uint64_t h4 = (u8 & M26) + ((u9 & M25) << 26);
    return fe_carry5(h0, h1, h2, h3, h4);
}

static Fe fe_mul(Fe a, Fe b) {
    uint64_t f0 = a.h0 & M26, f1 = a.h0 >> 26, f2 = a.h1 & M26, f3 = a.h1 >> 26, f4 = a.h2 & M26;
    uint64_t f5 = a.h2 >> 26, f6 = a.h3 & M26, f7 = a.h3 >> 26, f8 = a.h4 & M26, f9 = a.h4 >> 26;
    uint64_t g0 = b.h0 & M26, g1 = b.h0 >> 26, g2 = b.h1 & M26, g3 = b.h1 >> 26, g4 = b.h2 & M26;
    uint64_t g5 = b.h2 >> 26, g6 = b.h3 & M26, g7 = b.h3 >> 26, g8 = b.h4 & M26, g9 = b.h4 >> 26;
    uint64_t w1 = 19 * g1, w2 = 19 * g2, w3 = 19 * g3, w4 = 19 * g4, w5 = 19 * g5;
    uint64_t w6 = 19 * g6, w7 = 19 * g7, w8 = 19 * g8, w9 = 19 * g9;
    uint64_t d1 = 2 * f1, d3 = 2 * f3, d5 = 2 * f5, d7 = 2 * f7, d9 = 2 * f9;
    uint64_t t0 = f0 * g0 + d1 * w9 + f2 * w8 + d3 * w7 + f4 * w6 + d5 * w5 + f6 * w4 + d7 * w3 + f8 * w2 + d9 * w1;
    uint64_t t1 = f0 * g1 + f1 * g0 + f2 * w9 + f3 * w8 + f4 * w7 + f5 * w6 + f6 * w5 + f7 * w4 + f8 * w3 + f9 * w2;
    uint64_t t2 = f0 * g2 + d1 * g1 + f2 * g0 + d3 * w9 + f4 * w8 + d5 * w7 + f6 * w6 + d7 * w5 + f8 * w4 + d9 * w3;
    uint64_t t3 = f0 * g3 + f1 * g2 + f2 * g1 + f3 * g0 + f4 * w9 + f5 * w8 + f6 * w7 + f7 * w6 + f8 * w5 + f9 * w4;
    uint64_t t4 = f0 * g4 + d1 * g3 + f2 * g2 + d3 * g1 + f4 * g0 + d5 * w9 + f6 * w8 + d7 * w7 + f8 * w6 + d9 * w5;
    uint64_t t5 = f0 * g5 + f1 * g4 + f2 * g3 + f3 * g2 + f4 * g1 + f5 * g0 + f6 * w9 + f7 * w8 + f8 * w7 + f9 * w6;
    uint64_t t6 = f0 * g6 + d1 * g5 + f2 * g4 + d3 * g3 + f4 * g2 + d5 * g1 + f6 * g0 + d7 * w9 + f8 * w8 + d9 * w7;
    uint64_t t7 = f0 * g7 + f1 * g6 + f2 * g5 + f3 * g4 + f4 * g3 + f5 * g2 + f6 * g1 + f7 * g0 + f8 * w9 + f9 * w8;
    uint64_t t8 = f0 * g8 + d1 * g7 + f2 * g6 + d3 * g5 + f4 * g4 + d5 * g3 + f6 * g2 + d7 * g1 + f8 * g0 + d9 * w9;
    uint64_t t9 = f0 * g9 + f1 * g8 + f2 * g7 + f3 * g6 + f4 * g5 + f5 * g4 + f6 * g3 + f7 * g2 + f8 * g1 + f9 * g0;
    return fe_carry10(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9);
}

static Fe fe_sq(Fe a) {
    uint64_t f0 = a.h0 & M26, f1 = a.h0 >> 26, f2 = a.h1 & M26, f3 = a.h1 >> 26, f4 = a.h2 & M26;
    uint64_t f5 = a.h2 >> 26, f6 = a.h3 & M26, f7 = a.h3 >> 26, f8 = a.h4 & M26, f9 = a.h4 >> 26;
    uint64_t d0 = 2 * f0, d1 = 2 * f1, d2 = 2 * f2, d3 = 2 * f3, d4 = 2 * f4;
    uint64_t d5 = 2 * f5, d6 = 2 * f6, d7 = 2 * f7, q1 = 4 * f1, q3 = 4 * f3;
    uint64_t n6 = 19 * f6, n8 = 19 * f8, e5 = 38 * f5, e6 = 38 * f6;
    uint64_t e7 = 38 * f7, e8 = 38 * f8, e9 = 38 * f9;
    uint64_t t0 = f0 * f0 + d1 * e9 + d2 * n8 + d3 * e7 + d4 * n6 + f5 * e5;
    uint64_t t1 = d0 * f1 + f2 * e9 + f3 * e8 + f4 * e7 + f5 * e6;
    uint64_t t2 = d0 * f2 + d1 * f1 + d3 * e9 + d4 * n8 + d5 * e7 + f6 * n6;
    uint64_t t3 = d0 * f3 + d1 * f2 + f4 * e9 + f5 * e8 + f6 * e7;
    uint64_t t4 = d0 * f4 + q1 * f3 + f2 * f2 + d5 * e9 + d6 * n8 + f7 * e7;
    uint64_t t5 = d0 * f5 + d1 * f4 + d2 * f3 + f6 * e9 + f7 * e8;
    uint64_t t6 = d0 * f6 + q1 * f5 + d2 * f4 + d3 * f3 + d7 * e9 + f8 * n8;
    uint64_t t7 = d0 * f7 + d1 * f6 + d2 * f5 + d3 * f4 + f8 * e9;
    uint64_t t8 = d0 * f8 + q1 * f7 + d2 * f6 + q3 * f5 + f4 * f4 + f9 * e9;
    uint64_t t9 = d0 * f9 + d1 * f8 + d2 * f7 + d3 * f6 + d4 * f5;
    return fe_carry10(t0, t1, t2, t3, t4, t5, t6, t7, t8, t9);
}

static Fe fe_sqn(Fe a, int n) {
    for (int i = 0; i < n; i++) {
        a = fe_sq(a);
    }
    return a;
}

static Fe fe_reduce(Fe a) {
    Fe r = fe_carry5(a.h0, a.h1, a.h2, a.h3, a.h4);
    uint64_t g0 = r.h0 + 19ULL;
    uint64_t g1 = r.h1 + (g0 >> 51);
    uint64_t g2 = r.h2 + (g1 >> 51);
    uint64_t g3 = r.h3 + (g2 >> 51);
    uint64_t g4 = r.h4 + (g3 >> 51);
    uint64_t m = (g4 >> 51) * M51;
    Fe out = {
        ct_sel(m, r.h0, g0 & M51), ct_sel(m, r.h1, g1 & M51), ct_sel(m, r.h2, g2 & M51),
        ct_sel(m, r.h3, g3 & M51), ct_sel(m, r.h4, g4 & M51)
    };
    return out;
}

static int fe_eq(Fe a, Fe b) {
    Fe x = fe_reduce(a), y = fe_reduce(b);
    uint64_t d = (x.h0 ^ y.h0) | (x.h1 ^ y.h1) | (x.h2 ^ y.h2) | (x.h3 ^ y.h3) | (x.h4 ^ y.h4);
    return d == 0ULL;
}

static Fe fe_exp_chain(Fe z, int is_inv) {
    Fe z2 = fe_sq(z);
    Fe z9 = fe_mul(fe_sqn(z2, 2), z);
    Fe z11 = fe_mul(z9, z2);
    Fe t = fe_mul(fe_sq(z11), z9);
    t = fe_mul(fe_sqn(t, 5), t);
    Fe z2_10 = t;
    t = fe_mul(fe_sqn(z2_10, 10), z2_10);
    t = fe_mul(fe_sqn(t, 20), t);
    t = fe_mul(fe_sqn(t, 10), z2_10);
    Fe z2_50 = t;
    t = fe_mul(fe_sqn(z2_50, 50), z2_50);
    t = fe_mul(fe_sqn(t, 100), t);
    t = fe_mul(fe_sqn(t, 50), z2_50);
    return is_inv ? fe_mul(fe_sqn(t, 5), z11) : fe_mul(fe_sqn(t, 2), z);
}

static uint64_t le64(const uint8_t *b) {
    return (uint64_t)b[0] | ((uint64_t)b[1] << 8) | ((uint64_t)b[2] << 16) | ((uint64_t)b[3] << 24) |
           ((uint64_t)b[4] << 32) | ((uint64_t)b[5] << 40) | ((uint64_t)b[6] << 48) | ((uint64_t)b[7] << 56);
}

static Fe fe_from_bytes(const uint8_t b[32]) {
    uint64_t w0 = le64(b), w1 = le64(b + 8), w2 = le64(b + 16), w3 = le64(b + 24);
    Fe r;
    r.h0 = w0 & M51;
    r.h1 = ((w0 >> 51) | (w1 << 13)) & M51;
    r.h2 = ((w1 >> 38) | (w2 << 26)) & M51;
    r.h3 = ((w2 >> 25) | (w3 << 39)) & M51;
    r.h4 = (w3 >> 12) & M51;
    return r;
}

static void fe_to_bytes(Fe a, uint8_t out[32]) {
    Fe r = fe_reduce(a);
    uint64_t w0 = r.h0 | (r.h1 << 51);
    uint64_t w1 = (r.h1 >> 13) | (r.h2 << 38);
    uint64_t w2 = (r.h2 >> 26) | (r.h3 << 25);
    uint64_t w3 = (r.h3 >> 39) | (r.h4 << 12);
    uint64_t ws[4] = {w0, w1, w2, w3};
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 8; j++) {
            out[i * 8 + j] = (uint8_t)((ws[i] >> (j * 8)) & 0xFFu);
        }
    }
}

/* Extended Twisted Edwards point (X:Y:Z:T) */
typedef struct {
    Fe x, y, z, t;
} Ge;

static Ge ge_neutral(void) {
    Ge p = {FE_ZERO, FE_ONE, FE_ONE, FE_ZERO};
    return p;
}

static Ge ge_base(void) {
    Ge p = {FE_BX, FE_BY, FE_ONE, FE_BT};
    return p;
}

static Ge ge_dbl(Ge p) {
    Fe a = fe_sq(p.x);
    Fe b = fe_sq(p.y);
    Fe c0 = fe_sq(p.z);
    Fe c = fe_add(c0, c0);
    Fe xy = fe_add(p.x, p.y);
    Fe e = fe_sub(fe_sub(fe_sq(xy), a), b);
    Fe g = fe_sub(b, a);
    Fe f = fe_sub(c, g);
    Fe h = fe_add(a, b);
    Ge r = {fe_mul(e, f), fe_mul(g, h), fe_mul(f, g), fe_mul(e, h)};
    return r;
}

static Ge ge_add(Ge p, Ge q) {
    Fe a = fe_mul(fe_sub(p.y, p.x), fe_sub(q.y, q.x));
    Fe b = fe_mul(fe_add(p.y, p.x), fe_add(q.y, q.x));
    Fe c = fe_mul(fe_mul(p.t, FE_D2), q.t);
    Fe d0 = fe_mul(p.z, q.z);
    Fe d = fe_add(d0, d0);
    Fe e = fe_sub(b, a);
    Fe f = fe_sub(d, c);
    Fe g = fe_add(d, c);
    Fe h = fe_add(b, a);
    Ge r = {fe_mul(e, f), fe_mul(g, h), fe_mul(f, g), fe_mul(e, h)};
    return r;
}

static Fe fe_cmov(Fe a, Fe b, uint64_t mask) {
    Fe r = {
        ct_sel(mask, a.h0, b.h0), ct_sel(mask, a.h1, b.h1), ct_sel(mask, a.h2, b.h2),
        ct_sel(mask, a.h3, b.h3), ct_sel(mask, a.h4, b.h4)
    };
    return r;
}

static Ge ge_cmov(Ge a, Ge b, uint64_t mask) {
    Ge r = {
        fe_cmov(a.x, b.x, mask), fe_cmov(a.y, b.y, mask),
        fe_cmov(a.z, b.z, mask), fe_cmov(a.t, b.t, mask)
    };
    return r;
}

static void ge_precomp(Ge p, Ge tab[16]) {
    tab[0] = ge_neutral();
    tab[1] = p;
    for (int i = 2; i < 16; i++) {
        tab[i] = ge_add(tab[i - 1], p);
    }
}

static Ge ge_select(const Ge tab[16], int idx) {
    Ge acc = tab[0];
    for (int i = 1; i < 16; i++) {
        uint64_t mask = (i == idx) ? M51 : 0ULL;
        acc = ge_cmov(acc, tab[i], mask);
    }
    return acc;
}

static Ge ge_scalarmult_tab(const uint8_t sc[32], const Ge tab[16]) {
    Ge acc = ge_neutral();
    for (int i = 31; i >= 0; i--) {
        int hi = (sc[i] >> 4) & 15;
        int lo = sc[i] & 15;
        acc = ge_dbl(ge_dbl(ge_dbl(ge_dbl(acc))));
        acc = ge_add(acc, ge_select(tab, hi));
        acc = ge_dbl(ge_dbl(ge_dbl(ge_dbl(acc))));
        acc = ge_add(acc, ge_select(tab, lo));
    }
    return acc;
}

static Ge ge_scalarmult(const uint8_t sc[32], Ge p) {
    Ge tab[16];
    ge_precomp(p, tab);
    return ge_scalarmult_tab(sc, tab);
}

static void ge_to_bytes(Ge p, uint8_t out[32]) {
    Fe recip = fe_exp_chain(p.z, 1);
    Fe x = fe_reduce(fe_mul(p.x, recip));
    Fe y = fe_reduce(fe_mul(p.y, recip));
    fe_to_bytes(y, out);
    out[31] = (uint8_t)((out[31] & 127u) | ((x.h0 & 1ULL) << 7));
}

static int ge_from_bytes(const uint8_t b[32], Ge *out) {
    uint64_t sign = (uint64_t)((b[31] >> 7) & 1u);
    Fe y = fe_from_bytes(b);
    Fe yr = fe_reduce(y);
    if ((y.h0 ^ yr.h0) | (y.h1 ^ yr.h1) | (y.h2 ^ yr.h2) | (y.h3 ^ yr.h3) | (y.h4 ^ yr.h4)) {
        return 0;
    }
    Fe y2 = fe_sq(y);
    Fe u = fe_sub(y2, FE_ONE);
    Fe v = fe_add(fe_mul(FE_D, y2), FE_ONE);
    Fe v3 = fe_mul(fe_sq(v), v);
    Fe v7 = fe_mul(fe_sq(v3), v);
    Fe uv3 = fe_mul(u, v3);
    Fe x = fe_mul(uv3, fe_exp_chain(fe_mul(u, v7), 0));
    Fe vx2 = fe_mul(v, fe_sq(x));
    if (!fe_eq(vx2, u)) {
        if (fe_eq(vx2, fe_neg(u))) {
            x = fe_mul(x, FE_SQRTM1);
        } else {
            return 0;
        }
    }
    Fe xr = fe_reduce(x);
    if (fe_eq(xr, FE_ZERO) && sign == 1ULL) {
        return 0;
    }
    if ((xr.h0 & 1ULL) != sign) {
        xr = fe_neg(xr);
    }
    out->x = xr;
    out->y = y;
    out->z = FE_ONE;
    out->t = fe_mul(xr, y);
    return 1;
}

/* Scalar arithmetic mod L in 21-bit limbs */
static const int64_t L_LO[6] = {1430509LL, 1626855LL, 1442968LL, 997804LL, 1960495LL, 683900LL};
static const uint8_t L_BYTES[32] = {
    237, 211, 245, 92, 26, 99, 18, 88, 214, 156, 247, 162, 222, 249, 222, 20,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16
};

static int sc_is_canonical(const uint8_t s[32]) {
    for (int i = 31; i >= 0; i--) {
        if (s[i] < L_BYTES[i]) return 1;
        if (s[i] > L_BYTES[i]) return 0;
    }
    return 0;
}

static void sc_reduce_limbs(int64_t s[25], uint8_t out[32]) {
    for (int i = 24; i >= 12; i--) {
        int64_t q = s[i];
        s[i] = 0;
        for (int j = 0; j < 6; j++) {
            s[i - 12 + j] -= q * L_LO[j];
        }
        for (int k = 0; k < i; k++) {
            int64_t lo = s[k] & (int64_t)M21;
            int64_t c = (s[k] - lo) / 2097152LL;
            s[k] = lo;
            s[k + 1] += c;
        }
    }
    while (s[12] < 0) {
        s[12] += 1;
        for (int j = 0; j < 6; j++) s[j] += L_LO[j];
        for (int k = 0; k < 12; k++) {
            int64_t lo = s[k] & (int64_t)M21;
            int64_t c = (s[k] - lo) / 2097152LL;
            s[k] = lo;
            s[k + 1] += c;
        }
    }
    for (int pass = 0; pass < 2; pass++) {
        int64_t t[13];
        for (int k = 0; k < 13; k++) t[k] = s[k];
        t[12] -= 1;
        for (int j = 0; j < 6; j++) t[j] -= L_LO[j];
        for (int k = 0; k < 12; k++) {
            int64_t lo = t[k] & (int64_t)M21;
            int64_t c = (t[k] - lo) / 2097152LL;
            t[k] = lo;
            t[k + 1] += c;
        }
        if (t[12] >= 0) {
            for (int k = 0; k < 13; k++) s[k] = t[k];
        }
    }
    memset(out, 0, 32);
    for (int i = 0; i < 13; i++) {
        uint64_t v = (uint64_t)s[i];
        int bit = i * 21;
        int by = bit / 8;
        int sh = bit % 8;
        if (by < 32) out[by] |= (uint8_t)((v << sh) & 0xFFu);
        if (by + 1 < 32) out[by + 1] |= (uint8_t)((v >> (8 - sh)) & 0xFFu);
        if (by + 2 < 32) out[by + 2] |= (uint8_t)((v >> (16 - sh)) & 0xFFu);
        if (sh > 3 && by + 3 < 32) out[by + 3] |= (uint8_t)((v >> (24 - sh)) & 0xFFu);
    }
}

static void bytes_to_21bit(const uint8_t *b, int nbytes, int64_t *limbs, int nlimbs) {
    for (int i = 0; i < nlimbs; i++) {
        int bit = i * 21;
        int by = bit / 8;
        int sh = bit % 8;
        uint64_t w = 0;
        for (int k = 0; k < 4; k++) {
            if (by + k < nbytes) w |= ((uint64_t)b[by + k]) << (k * 8);
        }
        limbs[i] = (int64_t)((w >> sh) & M21);
    }
}

static void sc_reduce(const uint8_t in[64], uint8_t out[32]) {
    int64_t s[25];
    bytes_to_21bit(in, 64, s, 25);
    sc_reduce_limbs(s, out);
}

static void sc_muladd(const uint8_t a[32], const uint8_t b[32], const uint8_t c[32], uint8_t out[32]) {
    int64_t la[13], lb[13], lc[13], prod[25];
    bytes_to_21bit(a, 32, la, 13);
    bytes_to_21bit(b, 32, lb, 13);
    bytes_to_21bit(c, 32, lc, 13);
    for (int i = 0; i < 25; i++) prod[i] = (i < 13) ? lc[i] : 0;
    for (int i = 0; i < 13; i++) {
        for (int j = 0; j < 13; j++) {
            if (i + j < 25) prod[i + j] += la[i] * lb[j];
        }
    }
    for (int k = 0; k < 24; k++) {
        int64_t lo = prod[k] & (int64_t)M21;
        int64_t car = (prod[k] - lo) / 2097152LL;
        prod[k] = lo;
        prod[k + 1] += car;
    }
    sc_reduce_limbs(prod, out);
}

/* RFC 8032 Ed25519 keygen, sign, verify */
static void ed25519_pubkey(const uint8_t seed[32], const Ge btab[16], uint8_t pk[32]) {
    uint8_t h[64];
    sha512(seed, 32, h);
    h[0] &= 248u;
    h[31] &= 127u;
    h[31] |= 64u;
    Ge a = ge_scalarmult_tab(h, btab);
    ge_to_bytes(a, pk);
}

static void ed25519_sign(const uint8_t seed[32], const uint8_t pk[32],
                         const uint8_t *msg, size_t mlen, const Ge btab[16], uint8_t sig[64]) {
    uint8_t h[64], r_hash[64], k_hash[64], r_sc[32], k_sc[32];
    sha512(seed, 32, h);
    h[0] &= 248u;
    h[31] &= 127u;
    h[31] |= 64u;
    uint8_t buf[256];
    memcpy(buf, h + 32, 32);
    if (mlen > 0) memcpy(buf + 32, msg, mlen);
    sha512(buf, 32 + mlen, r_hash);
    sc_reduce(r_hash, r_sc);
    Ge r_pt = ge_scalarmult_tab(r_sc, btab);
    ge_to_bytes(r_pt, sig);
    memcpy(buf, sig, 32);
    memcpy(buf + 32, pk, 32);
    if (mlen > 0) memcpy(buf + 64, msg, mlen);
    sha512(buf, 64 + mlen, k_hash);
    sc_reduce(k_hash, k_sc);
    sc_muladd(k_sc, h, r_sc, sig + 32);
}

static int ed25519_verify(const uint8_t pk[32], const uint8_t *msg, size_t mlen,
                          const uint8_t sig[64], const Ge btab[16]) {
    if (!sc_is_canonical(sig + 32)) return 0;
    Ge a_pt, r_pt;
    if (!ge_from_bytes(pk, &a_pt)) return 0;
    if (!ge_from_bytes(sig, &r_pt)) return 0;
    uint8_t buf[256], k_hash[64], k_sc[32];
    memcpy(buf, sig, 32);
    memcpy(buf + 32, pk, 32);
    if (mlen > 0) memcpy(buf + 64, msg, mlen);
    sha512(buf, 64 + mlen, k_hash);
    sc_reduce(k_hash, k_sc);
    Ge lhs = ge_scalarmult_tab(sig + 32, btab);
    Ge rhs = ge_add(r_pt, ge_scalarmult(k_sc, a_pt));
    return fe_eq(fe_mul(lhs.x, rhs.z), fe_mul(rhs.x, lhs.z)) &&
           fe_eq(fe_mul(lhs.y, rhs.z), fe_mul(rhs.y, lhs.z));
}

static void from_hex(const char *s, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint8_t c0 = (uint8_t)s[i * 2], c1 = (uint8_t)s[i * 2 + 1];
        uint8_t h0 = (c0 >= 'a') ? (uint8_t)(c0 - 'a' + 10) : (uint8_t)(c0 - '0');
        uint8_t h1 = (c1 >= 'a') ? (uint8_t)(c1 - 'a' + 10) : (uint8_t)(c1 - '0');
        out[i] = (uint8_t)((h0 << 4) | h1);
    }
}

static int verify_rfc8032(const Ge btab[16]) {
    uint8_t sk1[32], pk1[32], exp_pk1[32], sig1[64], exp_sig1[64];
    from_hex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60", sk1, 32);
    from_hex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a", exp_pk1, 32);
    from_hex("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
             "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b", exp_sig1, 64);
    ed25519_pubkey(sk1, btab, pk1);
    ed25519_sign(sk1, pk1, NULL, 0, btab, sig1);
    int ok1 = (memcmp(pk1, exp_pk1, 32) == 0) && (memcmp(sig1, exp_sig1, 64) == 0) &&
              ed25519_verify(pk1, NULL, 0, sig1, btab);
    uint8_t bad_sig[64];
    memcpy(bad_sig, sig1, 64);
    bad_sig[0] ^= 1u;
    int ok_tamper = !ed25519_verify(pk1, NULL, 0, bad_sig, btab);

    uint8_t sk2[32], pk2[32], exp_pk2[32], sig2[64], exp_sig2[64], msg2[1] = {0x72u};
    from_hex("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb", sk2, 32);
    from_hex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c", exp_pk2, 32);
    from_hex("92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
             "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00", exp_sig2, 64);
    ed25519_pubkey(sk2, btab, pk2);
    ed25519_sign(sk2, pk2, msg2, 1, btab, sig2);
    int ok2 = (memcmp(pk2, exp_pk2, 32) == 0) && (memcmp(sig2, exp_sig2, 64) == 0) &&
              ed25519_verify(pk2, msg2, 1, sig2, btab);
    return (ok1 && ok_tamper && ok2) ? 1 : 0;
}

static inline uint64_t fnv64_bytes(uint64_t h, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        h = (h ^ (uint64_t)b[i]) * FNV64_PRIME;
    }
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_msgs = scale * 8;
    Ge btab[16];
    ge_precomp(ge_base(), btab);
    int rfc_pass = verify_rfc8032(btab);

    uint8_t prev_sig[64];
    uint8_t last_pk[32];
    memset(prev_sig, 0, sizeof(prev_sig));
    memset(last_pk, 0, sizeof(last_pk));
    int verified = 0;
    uint64_t ck = FNV64_OFFSET;

    for (int m = 0; m < num_msgs; m++) {
        uint8_t seed[32], msg[64], pk[32], sig[64];
        for (int i = 0; i < 32; i++) {
            seed[i] = (uint8_t)((m * 37 + i * 17 + (int)prev_sig[i] + 13) & 255);
        }
        for (int i = 0; i < 64; i++) {
            msg[i] = (uint8_t)((m * 53 + i * 29 + (int)prev_sig[32 + (i & 31)] + 7) & 255);
        }
        ed25519_pubkey(seed, btab, pk);
        ed25519_sign(seed, pk, msg, 64, btab, sig);
        if (ed25519_verify(pk, msg, 64, sig, btab)) {
            verified++;
        }
        ck = fnv64_bytes(ck, pk, 32);
        ck = fnv64_bytes(ck, sig, 64);
        memcpy(prev_sig, sig, 64);
        memcpy(last_pk, pk, 32);
    }

    static const char HEX[] = "0123456789abcdef";
    char pk_hex[65], sig_hex[33];
    for (int i = 0; i < 32; i++) {
        pk_hex[i * 2] = HEX[(last_pk[i] >> 4) & 15u];
        pk_hex[i * 2 + 1] = HEX[last_pk[i] & 15u];
    }
    pk_hex[64] = '\0';
    for (int i = 0; i < 16; i++) {
        sig_hex[i * 2] = HEX[(prev_sig[i] >> 4) & 15u];
        sig_hex[i * 2 + 1] = HEX[prev_sig[i] & 15u];
    }
    sig_hex[32] = '\0';

    printf("ed25519_sig scale=%d msgs=%d scalar_muls=%d msg_bytes=64\n",
           scale, num_msgs, num_msgs * 4);
    printf("result rfc_pass=%d verified=%d last_pk=%s last_sig_lo=%s fnv64=%016llx\n",
           rfc_pass, verified, pk_hex, sig_hex, (unsigned long long)ck);
    return (rfc_pass == 1 && verified == num_msgs) ? 0 : 1;
}
