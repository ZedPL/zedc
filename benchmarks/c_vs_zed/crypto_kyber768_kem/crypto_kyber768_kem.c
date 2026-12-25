/* Deterministic FIPS 203 ML-KEM-768 (Kyber) Benchmark (C99 Reference).
 * Full NTT ring R_q = Z_3329[X]/(X^256+1), Keccak-f[1600] SHA3/SHAKE sponge,
 * 3x3 polynomial matrix multiplication, deterministic KeyGen/Encaps/Decaps +
 * implicit-rejection round-trip, and 64-bit FNV-1a checksum.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define KEM_N 256
#define KEM_Q 3329
#define KEM_K 3
#define KEM_EK_BYTES (384 * KEM_K + 32)
#define KEM_DK_PKE_BYTES (384 * KEM_K)
#define KEM_DK_BYTES (KEM_DK_PKE_BYTES + KEM_EK_BYTES + 64)
#define KEM_CT_BYTES (320 * KEM_K + 128)
#define KEM_SS_BYTES 32
#define TRIALS_PER_SCALE 8

static const uint64_t ZETAS_PACKED[32] = {
    0x21369950A3ECULL, 0x8CA91FD8EDD5ULL, 0x8B6E29A6E755ULL, 0xDBC23E34EBC2ULL,
    0x97F9082D3A3DULL, 0x77E1BEDB24C3ULL, 0xA60ADCBF9557ULL, 0x1DD73399B1FAULL,
    0xBF75D8A8CCC7ULL, 0x1F86E6DD32F3ULL, 0x5666C07F8A04ULL, 0xDBD87E3761AEULL,
    0xB3E6F17A64ABULL, 0x44970927386BULL, 0x52B21CBC1672ULL, 0x305AA53D79C0ULL,
    0xB4BA2B9AE3B1ULL, 0x869E0EB6731DULL, 0x7158B1A4B9A6ULL, 0xE75E266346DDULL,
    0x76DC87B0A70AULL, 0xC5F5A6DCB4F7ULL, 0x95D498A841CAULL, 0x7B57649499A2ULL,
    0xA62A5BC49B31ULL, 0x9802472FBD2AULL, 0x2C9CC2778341ULL, 0x18535D8DC496ULL,
    0xB1A30220635FULL, 0x9DE49A4AA21AULL, 0xBDFBE46CC794ULL, 0xE5CDF224CBBEULL,
};

static const uint32_t KECCAK_RC_LO[24] = {
    0x00000001u, 0x00008082u, 0x0000808Au, 0x80008000u, 0x0000808Bu, 0x80000001u,
    0x80008081u, 0x00008009u, 0x0000008Au, 0x00000088u, 0x80008009u, 0x8000000Au,
    0x8000808Bu, 0x0000008Bu, 0x00008089u, 0x00008003u, 0x00008002u, 0x00000080u,
    0x0000800Au, 0x8000000Au, 0x80008081u, 0x00008080u, 0x80000001u, 0x80008008u,
};
static const uint32_t KECCAK_RC_HI_BITS = 0xBBE0CCu;

static const int KECCAK_RHO[25] = {
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
};

static const int KECCAK_PI[25] = {
    0, 10, 20, 5, 15, 16, 1, 11, 21, 6, 7, 17, 2, 12, 22, 23, 8, 18, 3, 13, 14, 24, 9, 19, 4,
};

static inline uint32_t xs32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static inline uint64_t fnv64_bytes(uint64_t h, const uint8_t *buf, int len) {
    for (int i = 0; i < len; i++) {
        h ^= (uint64_t)buf[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static void keccak_f1600(uint32_t st[50]) {
    uint32_t c_lo[5], c_hi[5], d_lo[5], d_hi[5], b[50];
    for (int r = 0; r < 24; r++) {
        for (int x = 0; x < 5; x++) {
            c_lo[x] = st[2 * x] ^ st[2 * (x + 5)] ^ st[2 * (x + 10)] ^ st[2 * (x + 15)] ^ st[2 * (x + 20)];
            c_hi[x] = st[2 * x + 1] ^ st[2 * (x + 5) + 1] ^ st[2 * (x + 10) + 1] ^
                      st[2 * (x + 15) + 1] ^ st[2 * (x + 20) + 1];
        }
        for (int x = 0; x < 5; x++) {
            int xm = (x + 4) % 5;
            int xp = (x + 1) % 5;
            uint32_t rlo = (c_lo[xp] << 1) | (c_hi[xp] >> 31);
            uint32_t rhi = (c_hi[xp] << 1) | (c_lo[xp] >> 31);
            d_lo[x] = c_lo[xm] ^ rlo;
            d_hi[x] = c_hi[xm] ^ rhi;
        }
        for (int i = 0; i < 25; i++) {
            int x = i % 5;
            uint32_t lo = st[2 * i] ^ d_lo[x];
            uint32_t hi = st[2 * i + 1] ^ d_hi[x];
            int sh = KECCAK_RHO[i];
            uint32_t nlo, nhi;
            if (sh == 0) {
                nlo = lo;
                nhi = hi;
            } else if (sh < 32) {
                nlo = (lo << sh) | (hi >> (32 - sh));
                nhi = (hi << sh) | (lo >> (32 - sh));
            } else if (sh == 32) {
                nlo = hi;
                nhi = lo;
            } else {
                int s2 = sh - 32;
                nlo = (hi << s2) | (lo >> (32 - s2));
                nhi = (lo << s2) | (hi >> (32 - s2));
            }
            int dst = KECCAK_PI[i];
            b[2 * dst] = nlo;
            b[2 * dst + 1] = nhi;
        }
        for (int y = 0; y < 5; y++) {
            int row = y * 5;
            for (int x = 0; x < 5; x++) {
                int i0 = 2 * (row + x);
                int i1 = 2 * (row + ((x + 1) % 5));
                int i2 = 2 * (row + ((x + 2) % 5));
                st[i0] = b[i0] ^ ((~b[i1]) & b[i2]);
                st[i0 + 1] = b[i0 + 1] ^ ((~b[i1 + 1]) & b[i2 + 1]);
            }
        }
        st[0] ^= KECCAK_RC_LO[r];
        st[1] ^= ((KECCAK_RC_HI_BITS >> r) & 1u) << 31;
    }
}

static void sponge_absorb(uint32_t st[50], const uint8_t *msg, int mlen, int rate, uint8_t ds) {
    memset(st, 0, 50 * sizeof(uint32_t));
    int pos = 0;
    while (mlen - pos >= rate) {
        for (int i = 0; i < rate; i++) {
            int w = i >> 2;
            int sh = (i & 3) << 3;
            st[w] ^= ((uint32_t)msg[pos + i]) << sh;
        }
        keccak_f1600(st);
        pos += rate;
    }
    int rem = mlen - pos;
    for (int i = 0; i < rem; i++) {
        int w = i >> 2;
        int sh = (i & 3) << 3;
        st[w] ^= ((uint32_t)msg[pos + i]) << sh;
    }
    st[rem >> 2] ^= ((uint32_t)ds) << ((rem & 3) << 3);
    int last = rate - 1;
    st[last >> 2] ^= 0x80u << ((last & 3) << 3);
    keccak_f1600(st);
}

static void sponge_squeeze(uint32_t st[50], int rate, uint8_t *out, int olen) {
    int pos = 0;
    while (pos < olen) {
        int take = olen - pos;
        if (take > rate) take = rate;
        for (int i = 0; i < take; i++) {
            out[pos + i] = (uint8_t)((st[i >> 2] >> ((i & 3) << 3)) & 0xFFu);
        }
        pos += take;
        if (pos < olen) keccak_f1600(st);
    }
}

static void sha3_hash(const uint8_t *msg, int mlen, int rate, uint8_t ds, uint8_t *out, int olen) {
    uint32_t st[50];
    sponge_absorb(st, msg, mlen, rate, ds);
    sponge_squeeze(st, rate, out, olen);
}

static inline int32_t zeta_mont_at(int k) {
    uint64_t w = ZETAS_PACKED[k >> 2];
    return (int32_t)((w >> ((k & 3) * 12)) & 0xFFFULL) - 2048;
}

static inline int32_t ct_is_neg(int32_t x) {
    return 1 - (((x + 0x40000000) >> 30) & 1);
}

static inline int32_t mont_red(int32_t a) {
    int32_t u = (a * -3327) & 0xFFFF;
    int32_t t = u - ((u & 0x8000) << 1);
    int32_t diff = a - t * KEM_Q;
    return ((diff + 0x40000000) >> 16) - 0x4000;
}

static inline int32_t barrett_red(int32_t a) {
    int32_t num = 20159 * a + 0x2000000;
    int32_t t = ((num + 0x40000000) >> 26) - 16;
    return a - t * KEM_Q;
}

static inline int32_t csubq(int32_t a) {
    int32_t r1 = a + ct_is_neg(a) * KEM_Q;
    int32_t d = r1 - KEM_Q;
    return d + ct_is_neg(d) * KEM_Q;
}

static inline int32_t fqmul(int32_t a, int32_t b) { return mont_red(a * b); }
static inline int32_t to_mont(int32_t a) { return mont_red(a * 1353); }

static void ntt_poly(int32_t a[KEM_N]) {
    int k = 1;
    for (int span = 128; span >= 2; span >>= 1) {
        for (int start = 0; start < KEM_N; start += 2 * span) {
            int32_t z = zeta_mont_at(k++);
            for (int j = 0; j < span; j++) {
                int32_t t = fqmul(z, a[start + j + span]);
                int32_t aj = a[start + j];
                a[start + j + span] = aj - t;
                a[start + j] = aj + t;
            }
        }
    }
    for (int i = 0; i < KEM_N; i++) a[i] = csubq(barrett_red(a[i]));
}

static void inv_ntt_poly(int32_t a[KEM_N]) {
    int k = 127;
    for (int span = 2; span <= 128; span <<= 1) {
        for (int start = 0; start < KEM_N; start += 2 * span) {
            int32_t z = zeta_mont_at(k--);
            for (int j = 0; j < span; j++) {
                int32_t t = a[start + j];
                int32_t hi = a[start + j + span];
                a[start + j] = barrett_red(t + hi);
                a[start + j + span] = fqmul(z, hi - t);
            }
        }
    }
    for (int i = 0; i < KEM_N; i++) a[i] = csubq(fqmul(a[i], 512));
}

static void mul_ntt_acc(int32_t dst[KEM_N], const int32_t a[KEM_N], const int32_t b[KEM_N], int add_to_dst) {
    for (int i = 0; i < 64; i++) {
        int32_t zm = zeta_mont_at(64 + i);
        int idx = i * 4;
        for (int p = 0; p < 2; p++) {
            int o = idx + p * 2;
            int32_t g = (p == 0) ? zm : -zm;
            int32_t a0m = to_mont(a[o]);
            int32_t a1m = to_mont(a[o + 1]);
            int32_t c0 = csubq(barrett_red(fqmul(a0m, b[o]) + fqmul(fqmul(a1m, b[o + 1]), g)));
            int32_t c1 = csubq(barrett_red(fqmul(a0m, b[o + 1]) + fqmul(a1m, b[o])));
            dst[o] = add_to_dst ? csubq(dst[o] + c0) : c0;
            dst[o + 1] = add_to_dst ? csubq(dst[o + 1] + c1) : c1;
        }
    }
}

static void sample_ntt(int32_t out[KEM_N], const uint8_t rho[32], uint8_t j_byte, uint8_t i_byte) {
    uint8_t seed[34];
    memcpy(seed, rho, 32);
    seed[32] = j_byte;
    seed[33] = i_byte;
    uint32_t st[50];
    sponge_absorb(st, seed, 34, 168, 0x1Fu);
    uint8_t blk[168];
    int cnt = 0;
    while (cnt < KEM_N) {
        for (int b = 0; b < 168; b++) {
            blk[b] = (uint8_t)((st[b >> 2] >> ((b & 3) << 3)) & 0xFFu);
        }
        for (int p = 0; p < 168 && cnt < KEM_N; p += 3) {
            int32_t d1 = (int32_t)blk[p] | (((int32_t)(blk[p + 1] & 0x0Fu)) << 8);
            int32_t d2 = ((int32_t)(blk[p + 1] >> 4)) | (((int32_t)blk[p + 2]) << 4);
            if (d1 < KEM_Q) out[cnt++] = d1;
            if (d2 < KEM_Q && cnt < KEM_N) out[cnt++] = d2;
        }
        if (cnt < KEM_N) keccak_f1600(st);
    }
}

static void sample_cbd2(int32_t out[KEM_N], const uint8_t sigma[32], uint8_t nonce) {
    uint8_t seed[33], buf[128];
    memcpy(seed, sigma, 32);
    seed[32] = nonce;
    sha3_hash(seed, 33, 136, 0x1Fu, buf, 128);
    for (int i = 0; i < 128; i++) {
        uint32_t b = buf[i];
        int32_t x0 = (int32_t)((b & 1u) + ((b >> 1) & 1u));
        int32_t y0 = (int32_t)(((b >> 2) & 1u) + ((b >> 3) & 1u));
        int32_t x1 = (int32_t)(((b >> 4) & 1u) + ((b >> 5) & 1u));
        int32_t y1 = (int32_t)(((b >> 6) & 1u) + ((b >> 7) & 1u));
        out[2 * i] = csubq(x0 - y0);
        out[2 * i + 1] = csubq(x1 - y1);
    }
}

static inline int32_t compress_d(int32_t x, int d) {
    return (((x << d) + 1664) / KEM_Q) & ((1 << d) - 1);
}

static inline int32_t decompress_d(int32_t y, int d) {
    return (y * KEM_Q + (1 << (d - 1))) >> d;
}

static void encode12(uint8_t *out, const int32_t f[KEM_N]) {
    for (int i = 0; i < 128; i++) {
        int32_t a = f[2 * i], b = f[2 * i + 1];
        out[3 * i] = (uint8_t)(a & 0xFF);
        out[3 * i + 1] = (uint8_t)(((a >> 8) & 0x0F) | ((b & 0x0F) << 4));
        out[3 * i + 2] = (uint8_t)((b >> 4) & 0xFF);
    }
}

static void decode12(int32_t out[KEM_N], const uint8_t *in) {
    for (int i = 0; i < 128; i++) {
        int32_t b0 = in[3 * i], b1 = in[3 * i + 1], b2 = in[3 * i + 2];
        out[2 * i] = (b0 | ((b1 & 0x0F) << 8)) % KEM_Q;
        out[2 * i + 1] = ((b1 >> 4) | (b2 << 4)) % KEM_Q;
    }
}

static void encode10_comp(uint8_t *out, const int32_t f[KEM_N]) {
    for (int i = 0; i < 64; i++) {
        int32_t c0 = compress_d(f[4 * i], 10);
        int32_t c1 = compress_d(f[4 * i + 1], 10);
        int32_t c2 = compress_d(f[4 * i + 2], 10);
        int32_t c3 = compress_d(f[4 * i + 3], 10);
        out[5 * i] = (uint8_t)(c0 & 0xFF);
        out[5 * i + 1] = (uint8_t)(((c0 >> 8) & 0x03) | ((c1 & 0x3F) << 2));
        out[5 * i + 2] = (uint8_t)(((c1 >> 6) & 0x0F) | ((c2 & 0x0F) << 4));
        out[5 * i + 3] = (uint8_t)(((c2 >> 4) & 0x3F) | ((c3 & 0x03) << 6));
        out[5 * i + 4] = (uint8_t)((c3 >> 2) & 0xFF);
    }
}

static void decode10_decomp(int32_t out[KEM_N], const uint8_t *in) {
    for (int i = 0; i < 64; i++) {
        int32_t b0 = in[5 * i], b1 = in[5 * i + 1], b2 = in[5 * i + 2], b3 = in[5 * i + 3], b4 = in[5 * i + 4];
        out[4 * i] = decompress_d(b0 | ((b1 & 0x03) << 8), 10);
        out[4 * i + 1] = decompress_d((b1 >> 2) | ((b2 & 0x0F) << 6), 10);
        out[4 * i + 2] = decompress_d((b2 >> 4) | ((b3 & 0x3F) << 4), 10);
        out[4 * i + 3] = decompress_d((b3 >> 6) | (b4 << 2), 10);
    }
}

static void encode4_comp(uint8_t *out, const int32_t f[KEM_N]) {
    for (int i = 0; i < 128; i++) {
        int32_t c0 = compress_d(f[2 * i], 4);
        int32_t c1 = compress_d(f[2 * i + 1], 4);
        out[i] = (uint8_t)(c0 | (c1 << 4));
    }
}

static void decode4_decomp(int32_t out[KEM_N], const uint8_t *in) {
    for (int i = 0; i < 128; i++) {
        out[2 * i] = decompress_d(in[i] & 0x0F, 4);
        out[2 * i + 1] = decompress_d((in[i] >> 4) & 0x0F, 4);
    }
}

static void encode1_comp(uint8_t out[32], const int32_t f[KEM_N]) {
    for (int i = 0; i < 32; i++) {
        uint8_t byte = 0;
        for (int b = 0; b < 8; b++) {
            byte |= (uint8_t)(compress_d(f[8 * i + b], 1) << b);
        }
        out[i] = byte;
    }
}

static void decode1_decomp(int32_t out[KEM_N], const uint8_t in[32]) {
    for (int i = 0; i < 32; i++) {
        for (int b = 0; b < 8; b++) {
            out[8 * i + b] = decompress_d((in[i] >> b) & 1, 1);
        }
    }
}

static void kpke_keygen(uint8_t ek[KEM_EK_BYTES], uint8_t dk_pke[KEM_DK_PKE_BYTES], const uint8_t d[32]) {
    uint8_t din[33], g[64];
    memcpy(din, d, 32);
    din[32] = (uint8_t)KEM_K;
    sha3_hash(din, 33, 72, 0x06u, g, 64);
    const uint8_t *rho = g;
    const uint8_t *sigma = g + 32;
    int32_t s[KEM_K][KEM_N], e[KEM_K][KEM_N], t[KEM_K][KEM_N], a_ij[KEM_N];
    for (int i = 0; i < KEM_K; i++) {
        sample_cbd2(s[i], sigma, (uint8_t)i);
        ntt_poly(s[i]);
        encode12(dk_pke + 384 * i, s[i]);
    }
    for (int i = 0; i < KEM_K; i++) {
        sample_cbd2(e[i], sigma, (uint8_t)(KEM_K + i));
        ntt_poly(e[i]);
    }
    for (int i = 0; i < KEM_K; i++) {
        for (int j = 0; j < KEM_K; j++) {
            sample_ntt(a_ij, rho, (uint8_t)j, (uint8_t)i);
            mul_ntt_acc(t[i], a_ij, s[j], j > 0);
        }
        for (int c = 0; c < KEM_N; c++) t[i][c] = csubq(t[i][c] + e[i][c]);
        encode12(ek + 384 * i, t[i]);
    }
    memcpy(ek + 384 * KEM_K, rho, 32);
}

static void kpke_encrypt(uint8_t ct[KEM_CT_BYTES], const uint8_t ek[KEM_EK_BYTES], const uint8_t m[32],
                         const uint8_t r[32]) {
    int32_t t_hat[KEM_K][KEM_N], y[KEM_K][KEM_N], u[KEM_K][KEM_N], e1[KEM_N], e2[KEM_N], v[KEM_N], mu[KEM_N];
    int32_t a_ji[KEM_N];
    const uint8_t *rho = ek + 384 * KEM_K;
    for (int i = 0; i < KEM_K; i++) {
        decode12(t_hat[i], ek + 384 * i);
        sample_cbd2(y[i], r, (uint8_t)i);
        ntt_poly(y[i]);
    }
    for (int i = 0; i < KEM_K; i++) {
        for (int j = 0; j < KEM_K; j++) {
            sample_ntt(a_ji, rho, (uint8_t)i, (uint8_t)j);
            mul_ntt_acc(u[i], a_ji, y[j], j > 0);
        }
        inv_ntt_poly(u[i]);
        sample_cbd2(e1, r, (uint8_t)(KEM_K + i));
        for (int c = 0; c < KEM_N; c++) u[i][c] = csubq(u[i][c] + e1[c]);
        encode10_comp(ct + 320 * i, u[i]);
    }
    for (int j = 0; j < KEM_K; j++) mul_ntt_acc(v, t_hat[j], y[j], j > 0);
    inv_ntt_poly(v);
    sample_cbd2(e2, r, (uint8_t)(2 * KEM_K));
    decode1_decomp(mu, m);
    for (int c = 0; c < KEM_N; c++) v[c] = csubq(csubq(v[c] + e2[c]) + mu[c]);
    encode4_comp(ct + 320 * KEM_K, v);
}

static void kpke_decrypt(uint8_t m[32], const uint8_t dk_pke[KEM_DK_PKE_BYTES], const uint8_t ct[KEM_CT_BYTES]) {
    int32_t s_hat[KEM_N], u[KEM_N], v[KEM_N], acc[KEM_N];
    for (int i = 0; i < KEM_K; i++) {
        decode12(s_hat, dk_pke + 384 * i);
        decode10_decomp(u, ct + 320 * i);
        ntt_poly(u);
        mul_ntt_acc(acc, s_hat, u, i > 0);
    }
    inv_ntt_poly(acc);
    decode4_decomp(v, ct + 320 * KEM_K);
    for (int c = 0; c < KEM_N; c++) v[c] = csubq(v[c] - acc[c]);
    encode1_comp(m, v);
}

static void mlkem_keygen(uint8_t ek[KEM_EK_BYTES], uint8_t dk[KEM_DK_BYTES], const uint8_t d[32],
                         const uint8_t z[32]) {
    kpke_keygen(ek, dk, d);
    memcpy(dk + KEM_DK_PKE_BYTES, ek, KEM_EK_BYTES);
    sha3_hash(ek, KEM_EK_BYTES, 136, 0x06u, dk + KEM_DK_PKE_BYTES + KEM_EK_BYTES, 32);
    memcpy(dk + KEM_DK_PKE_BYTES + KEM_EK_BYTES + 32, z, 32);
}

static void mlkem_encaps(uint8_t ss[KEM_SS_BYTES], uint8_t ct[KEM_CT_BYTES], const uint8_t ek[KEM_EK_BYTES],
                         const uint8_t m[32]) {
    uint8_t buf[64], kr[64];
    memcpy(buf, m, 32);
    sha3_hash(ek, KEM_EK_BYTES, 136, 0x06u, buf + 32, 32);
    sha3_hash(buf, 64, 72, 0x06u, kr, 64);
    memcpy(ss, kr, 32);
    kpke_encrypt(ct, ek, m, kr + 32);
}

static void mlkem_decaps(uint8_t ss[KEM_SS_BYTES], const uint8_t dk[KEM_DK_BYTES], const uint8_t ct[KEM_CT_BYTES]) {
    const uint8_t *ek = dk + KEM_DK_PKE_BYTES;
    const uint8_t *h = ek + KEM_EK_BYTES;
    const uint8_t *z = h + 32;
    uint8_t mp[32], buf[64], kr[64], ct2[KEM_CT_BYTES], zc[32 + KEM_CT_BYTES], kbar[32];
    kpke_decrypt(mp, dk, ct);
    memcpy(buf, mp, 32);
    memcpy(buf + 32, h, 32);
    sha3_hash(buf, 64, 72, 0x06u, kr, 64);
    memcpy(zc, z, 32);
    memcpy(zc + 32, ct, KEM_CT_BYTES);
    sha3_hash(zc, 32 + KEM_CT_BYTES, 136, 0x1Fu, kbar, 32);
    kpke_encrypt(ct2, ek, mp, kr + 32);
    uint32_t diff = 0;
    for (int i = 0; i < KEM_CT_BYTES; i++) diff |= (uint32_t)(ct[i] ^ ct2[i]);
    uint8_t mask = (uint8_t)((diff == 0) ? 0u : 0xFFu);
    for (int i = 0; i < KEM_SS_BYTES; i++) ss[i] = (uint8_t)((kr[i] & (uint8_t)(~mask)) | (kbar[i] & mask));
}

static void fill_seed(uint8_t out[32], uint32_t *rng) {
    for (int i = 0; i < 32; i++) {
        *rng = xs32(*rng);
        out[i] = (uint8_t)(*rng & 0xFFu);
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int trials = TRIALS_PER_SCALE * scale;
    uint32_t rng = 0x203768A5u;
    uint64_t fnv = 14695981039346656037ULL;
    uint32_t ss_xor = 0;
    int ok_match = 0;
    int ok_reject = 0;
    uint8_t d[32], z[32], m[32], ek[KEM_EK_BYTES], dk[KEM_DK_BYTES];
    uint8_t ct[KEM_CT_BYTES], ct_bad[KEM_CT_BYTES], ss_enc[32], ss_dec[32], ss_rej[32];

    for (int t = 0; t < trials; t++) {
        fill_seed(d, &rng);
        fill_seed(z, &rng);
        fill_seed(m, &rng);
        mlkem_keygen(ek, dk, d, z);
        mlkem_encaps(ss_enc, ct, ek, m);
        mlkem_decaps(ss_dec, dk, ct);
        int same = (memcmp(ss_enc, ss_dec, 32) == 0);
        if (same) ok_match++;

        memcpy(ct_bad, ct, KEM_CT_BYTES);
        ct_bad[(t * 37) % KEM_CT_BYTES] ^= 1u;
        mlkem_decaps(ss_rej, dk, ct_bad);
        if (memcmp(ss_enc, ss_rej, 32) != 0) ok_reject++;

        for (int i = 0; i < 8; i++) {
            uint32_t w = (uint32_t)ss_dec[4 * i] | ((uint32_t)ss_dec[4 * i + 1] << 8) |
                         ((uint32_t)ss_dec[4 * i + 2] << 16) | ((uint32_t)ss_dec[4 * i + 3] << 24);
            ss_xor ^= w;
        }
        fnv = fnv64_bytes(fnv, ek, KEM_EK_BYTES);
        fnv = fnv64_bytes(fnv, ct, KEM_CT_BYTES);
        fnv = fnv64_bytes(fnv, ss_enc, 32);
        fnv = fnv64_bytes(fnv, ss_dec, 32);
        fnv = fnv64_bytes(fnv, ss_rej, 32);
    }

    printf("crypto_kyber768_kem scale=%d trials=%d n=%d q=%d k=%d\n", scale, trials, KEM_N, KEM_Q, KEM_K);
    printf("result ok_match=%d ok_reject=%d ek_bytes=%d ct_bytes=%d ss_xor=%08x fnv64=%016llx\n", ok_match,
           ok_reject, trials * KEM_EK_BYTES, trials * KEM_CT_BYTES, ss_xor, (unsigned long long)fnv);
    return 0;
}
