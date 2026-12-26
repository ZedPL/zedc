/*
 * ML-KEM (Kyber, FIPS 203) q=3329 256-Point NTT Polynomial Multiplication,
 * Montgomery/Barrett Reduction & CBD (eta=2, eta=3) Sampling Benchmark (C99).
 *
 * Ring: R_q = Z_3329[X] / (X^256 + 1), primitive 256th root zeta = 17.
 * Workload per round (ROUNDS_PER_SCALE * scale rounds):
 *   - Deterministic xorshift32 byte generation -> 4x CBD_eta2 + 4x CBD_eta3 polynomials
 *   - 4x4 ML-KEM-1024 matrix-vector multiply in NTT domain: t_hat = A_hat * s_hat + e_hat
 *   - Inner product u_hat = s_hat^T * t_hat + e2_hat
 *   - 4x inverse NTT (Gentleman-Sande) + 1x inner-product inverse NTT + poly_tomont/Barrett
 *   - Polynomial compression/decompression (d=10 and d=4) + 64-bit FNV-1a digest folding
 *
 * Startup algebraic self-tests (KATs):
 *   1) INTT(NTT(f)) * R^-1 == f (mod 3329) across all 256 coefficients
 *   2) INTT(basemul(NTT(a), NTT(b))) == schoolbook_negacyclic(a, b) (mod 3329) across all 256 coeffs
 *
 * Bit-exact C99 counterpart to `crypto_mlkem_ntt_poly_mul.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    MLKEM_N = 256,
    MLKEM_Q = 3329,
    MLKEM_K = 4,
    MLKEM_QINV = -3327,
    MLKEM_F_INV = 1441,
    MLKEM_MONT_R2 = 1353,
    ROUNDS_PER_SCALE = 256,
    CBD2_BYTES = 128,
    CBD3_BYTES = 192
};

static const uint32_t RNG_SEED0 = 0x20263329U;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline int32_t s16_wrap(int32_t x) {
    int32_t m = x & 65535;
    return (m >= 32768) ? (m - 65536) : m;
}

static inline int32_t mont_reduce(int32_t a) {
    int32_t t = s16_wrap(s16_wrap(a) * MLKEM_QINV);
    return (a - t * MLKEM_Q) / 65536;
}

static inline int32_t fqmul(int32_t a, int32_t b) {
    return mont_reduce(a * b);
}

static inline int32_t barrett_reduce(int32_t a) {
    int32_t t = (20159 * a + 1107296256) / 67108864 - 16;
    return a - t * MLKEM_Q;
}

static inline int32_t mod_q(int32_t x) {
    int32_t r = x % MLKEM_Q;
    return (r < 0) ? (r + MLKEM_Q) : r;
}

static inline int32_t compress_d(int32_t x, int32_t d) {
    int32_t c = mod_q(x);
    return (((c << d) + 1664) / MLKEM_Q) & ((1 << d) - 1);
}

static inline int32_t decompress_d(int32_t y, int32_t d) {
    return (y * MLKEM_Q + (1 << (d - 1))) >> d;
}

static inline uint32_t xorshift32(uint32_t s) {
    uint32_t x = (s == 0U) ? 2654435769U : s;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return x;
}

static inline uint64_t fnv64_u16(uint64_t h, int32_t v) {
    uint32_t uv = (uint32_t)v & 65535U;
    h ^= (uint64_t)(uv & 255U);
    h *= FNV64_PRIME;
    h ^= (uint64_t)((uv >> 8) & 255U);
    h *= FNV64_PRIME;
    return h;
}

static inline int32_t bitrev7(int32_t x) {
    int32_t r = 0;
    for (int i = 0; i < 7; i++) {
        r = (r << 1) | ((x >> i) & 1);
    }
    return r;
}

static int32_t pow_mod_q(int32_t base, int32_t exp) {
    int32_t acc = 1;
    int32_t b = mod_q(base);
    int32_t e = exp;
    while (e > 0) {
        if (e & 1) {
            acc = (acc * b) % MLKEM_Q;
        }
        b = (b * b) % MLKEM_Q;
        e >>= 1;
    }
    return acc;
}

static void build_zetas(int32_t zetas[128]) {
    for (int i = 0; i < 128; i++) {
        int32_t p = pow_mod_q(17, bitrev7(i));
        int32_t m = (p * 65536) % MLKEM_Q;
        zetas[i] = (m > 1664) ? (m - MLKEM_Q) : m;
    }
}

static void poly_reduce(int32_t *r) {
    for (int i = 0; i < MLKEM_N; i++) {
        r[i] = barrett_reduce(r[i]);
    }
}

static void poly_tomont(int32_t *r) {
    for (int i = 0; i < MLKEM_N; i++) {
        r[i] = fqmul(r[i], MLKEM_MONT_R2);
    }
}

static void poly_ntt(int32_t *r, const int32_t zetas[128]) {
    int k = 1;
    for (int len = 128; len >= 2; len >>= 1) {
        for (int start = 0; start < MLKEM_N; start += 2 * len) {
            int32_t zeta = zetas[k++];
            for (int j = start; j < start + len; j++) {
                int32_t t = fqmul(zeta, r[j + len]);
                r[j + len] = r[j] - t;
                r[j] = r[j] + t;
            }
        }
    }
    poly_reduce(r);
}

static void poly_invntt(int32_t *r, const int32_t zetas[128]) {
    int k = 127;
    for (int len = 2; len <= 128; len <<= 1) {
        for (int start = 0; start < MLKEM_N; start += 2 * len) {
            int32_t zeta = zetas[k--];
            for (int j = start; j < start + len; j++) {
                int32_t t = r[j];
                r[j] = barrett_reduce(t + r[j + len]);
                r[j + len] = fqmul(zeta, r[j + len] - t);
            }
        }
    }
    for (int j = 0; j < MLKEM_N; j++) {
        r[j] = fqmul(r[j], MLKEM_F_INV);
    }
}

static void poly_basemul(int32_t *r, const int32_t *a, const int32_t *b, const int32_t zetas[128]) {
    for (int i = 0; i < 64; i++) {
        int32_t zeta = zetas[64 + i];
        int idx = 4 * i;
        int32_t a0 = a[idx];
        int32_t a1 = a[idx + 1];
        int32_t b0 = b[idx];
        int32_t b1 = b[idx + 1];
        r[idx] = fqmul(fqmul(a1, b1), zeta) + fqmul(a0, b0);
        r[idx + 1] = fqmul(a0, b1) + fqmul(a1, b0);

        int32_t a2 = a[idx + 2];
        int32_t a3 = a[idx + 3];
        int32_t b2 = b[idx + 2];
        int32_t b3 = b[idx + 3];
        r[idx + 2] = fqmul(fqmul(a3, b3), -zeta) + fqmul(a2, b2);
        r[idx + 3] = fqmul(a2, b3) + fqmul(a3, b2);
    }
}

static void poly_basemul_acc(int32_t *acc, const int32_t *a, const int32_t *b, const int32_t zetas[128]) {
    for (int i = 0; i < 64; i++) {
        int32_t zeta = zetas[64 + i];
        int idx = 4 * i;
        int32_t a0 = a[idx];
        int32_t a1 = a[idx + 1];
        int32_t b0 = b[idx];
        int32_t b1 = b[idx + 1];
        acc[idx] += fqmul(fqmul(a1, b1), zeta) + fqmul(a0, b0);
        acc[idx + 1] += fqmul(a0, b1) + fqmul(a1, b0);

        int32_t a2 = a[idx + 2];
        int32_t a3 = a[idx + 3];
        int32_t b2 = b[idx + 2];
        int32_t b3 = b[idx + 3];
        acc[idx + 2] += fqmul(fqmul(a3, b3), -zeta) + fqmul(a2, b2);
        acc[idx + 3] += fqmul(a2, b3) + fqmul(a3, b2);
    }
}

static uint32_t fill_prng_bytes(uint8_t *buf, int n, uint32_t rng) {
    for (int i = 0; i < n; i += 4) {
        rng = xorshift32(rng);
        buf[i] = (uint8_t)(rng & 255U);
        buf[i + 1] = (uint8_t)((rng >> 8) & 255U);
        buf[i + 2] = (uint8_t)((rng >> 16) & 255U);
        buf[i + 3] = (uint8_t)((rng >> 24) & 255U);
    }
    return rng;
}

static void poly_cbd2(int32_t *r, const uint8_t *buf) {
    for (int i = 0; i < 32; i++) {
        uint32_t t = (uint32_t)buf[4 * i]
                   | ((uint32_t)buf[4 * i + 1] << 8)
                   | ((uint32_t)buf[4 * i + 2] << 16)
                   | ((uint32_t)buf[4 * i + 3] << 24);
        uint32_t d = t & 0x55555555U;
        d += (t >> 1) & 0x55555555U;
        for (int j = 0; j < 8; j++) {
            int32_t a = (int32_t)((d >> (4 * j)) & 3U);
            int32_t b = (int32_t)((d >> (4 * j + 2)) & 3U);
            r[8 * i + j] = a - b;
        }
    }
}

static void poly_cbd3(int32_t *r, const uint8_t *buf) {
    for (int i = 0; i < 64; i++) {
        uint32_t t = (uint32_t)buf[3 * i]
                   | ((uint32_t)buf[3 * i + 1] << 8)
                   | ((uint32_t)buf[3 * i + 2] << 16);
        uint32_t d = t & 0x00249249U;
        d += (t >> 1) & 0x00249249U;
        d += (t >> 2) & 0x00249249U;
        for (int j = 0; j < 4; j++) {
            int32_t a = (int32_t)((d >> (6 * j)) & 7U);
            int32_t b = (int32_t)((d >> (6 * j + 3)) & 7U);
            r[4 * i + j] = a - b;
        }
    }
}

static void poly_schoolbook_negacyclic(int32_t *out, const int32_t *a, const int32_t *b) {
    for (int i = 0; i < MLKEM_N; i++) {
        out[i] = 0;
    }
    for (int i = 0; i < MLKEM_N; i++) {
        for (int j = 0; j < MLKEM_N; j++) {
            int32_t prod = a[i] * b[j];
            if (i + j < MLKEM_N) {
                out[i + j] += prod;
            } else {
                out[i + j - MLKEM_N] -= prod;
            }
        }
    }
    for (int i = 0; i < MLKEM_N; i++) {
        out[i] = mod_q(out[i]);
    }
}

static int run_kats(const int32_t zetas[128], uint64_t *fnv_io, int64_t *ntt_ops_io) {
    int32_t f[MLKEM_N], f_ntt[MLKEM_N];
    int32_t a[MLKEM_N], b[MLKEM_N], a_hat[MLKEM_N], b_hat[MLKEM_N];
    int32_t c_ntt[MLKEM_N], c_ref[MLKEM_N];
    uint32_t rng = 0x12345678U;

    for (int i = 0; i < MLKEM_N; i++) {
        rng = xorshift32(rng);
        f[i] = (int32_t)(rng % (uint32_t)MLKEM_Q);
        f_ntt[i] = f[i];
        rng = xorshift32(rng);
        a[i] = (int32_t)(rng % (uint32_t)MLKEM_Q);
        a_hat[i] = a[i];
        rng = xorshift32(rng);
        b[i] = (int32_t)(rng % (uint32_t)MLKEM_Q);
        b_hat[i] = b[i];
    }

    poly_ntt(f_ntt, zetas);
    poly_invntt(f_ntt, zetas);
    *ntt_ops_io += 2;
    int kat1_ok = 1;
    for (int i = 0; i < MLKEM_N; i++) {
        int32_t got = mod_q(mont_reduce(f_ntt[i]));
        if (got != f[i]) {
            kat1_ok = 0;
        }
        *fnv_io = fnv64_u16(*fnv_io, got);
    }

    poly_schoolbook_negacyclic(c_ref, a, b);
    poly_ntt(a_hat, zetas);
    poly_ntt(b_hat, zetas);
    poly_basemul(c_ntt, a_hat, b_hat, zetas);
    poly_invntt(c_ntt, zetas);
    *ntt_ops_io += 3;
    int kat2_ok = 1;
    for (int i = 0; i < MLKEM_N; i++) {
        int32_t got = mod_q(c_ntt[i]);
        if (got != c_ref[i]) {
            kat2_ok = 0;
        }
        *fnv_io = fnv64_u16(*fnv_io, got);
    }

    return kat1_ok + kat2_ok;
}

typedef struct {
    int32_t mat_a[MLKEM_K * MLKEM_K * MLKEM_N];
    int32_t s_hat[MLKEM_K * MLKEM_N];
    int32_t e_hat[MLKEM_K * MLKEM_N];
    int32_t t_hat[MLKEM_K * MLKEM_N];
    int32_t u_poly[MLKEM_N];
    int32_t e2_poly[MLKEM_N];
    uint8_t byte_buf[CBD3_BYTES];
} BenchWs;

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) {
            scale = (int)v;
        }
    }
    int rounds = ROUNDS_PER_SCALE * scale;
    int32_t zetas[128];
    build_zetas(zetas);

    BenchWs *ws = (BenchWs *)calloc(1, sizeof(BenchWs));
    if (!ws) {
        return 1;
    }

    uint64_t fnv = FNV64_OFFSET;
    int64_t ntt_ops = 0;
    int64_t basemul_ops = 0;
    int64_t cbd_ops = 0;
    int64_t coeff_sum = 0;
    int kat_pass = run_kats(zetas, &fnv, &ntt_ops);

    uint32_t rng = RNG_SEED0;
    for (int i = 0; i < MLKEM_K * MLKEM_K * MLKEM_N; i++) {
        rng = xorshift32(rng);
        ws->mat_a[i] = (int32_t)(rng % (uint32_t)MLKEM_Q);
    }

    for (int rd = 0; rd < rounds; rd++) {
        for (int i = 0; i < MLKEM_K; i++) {
            rng = fill_prng_bytes(ws->byte_buf, CBD2_BYTES, rng);
            poly_cbd2(ws->s_hat + i * MLKEM_N, ws->byte_buf);
            poly_ntt(ws->s_hat + i * MLKEM_N, zetas);

            rng = fill_prng_bytes(ws->byte_buf, CBD3_BYTES, rng);
            poly_cbd3(ws->e_hat + i * MLKEM_N, ws->byte_buf);
            poly_ntt(ws->e_hat + i * MLKEM_N, zetas);
            cbd_ops += 2;
            ntt_ops += 2;
        }

        for (int i = 0; i < MLKEM_K; i++) {
            int32_t *ti = ws->t_hat + i * MLKEM_N;
            poly_basemul(ti, ws->mat_a + (i * MLKEM_K) * MLKEM_N, ws->s_hat, zetas);
            for (int j = 1; j < MLKEM_K; j++) {
                poly_basemul_acc(
                    ti,
                    ws->mat_a + (i * MLKEM_K + j) * MLKEM_N,
                    ws->s_hat + j * MLKEM_N,
                    zetas
                );
            }
            basemul_ops += MLKEM_K;
            poly_reduce(ti);
            poly_tomont(ti);
            for (int c = 0; c < MLKEM_N; c++) {
                ti[c] = barrett_reduce(ti[c] + ws->e_hat[i * MLKEM_N + c]);
            }
        }

        poly_basemul(ws->u_poly, ws->s_hat, ws->t_hat, zetas);
        for (int i = 1; i < MLKEM_K; i++) {
            poly_basemul_acc(ws->u_poly, ws->s_hat + i * MLKEM_N, ws->t_hat + i * MLKEM_N, zetas);
        }
        basemul_ops += MLKEM_K;
        poly_reduce(ws->u_poly);
        poly_invntt(ws->u_poly, zetas);
        ntt_ops += 1;

        rng = fill_prng_bytes(ws->byte_buf, CBD2_BYTES, rng);
        poly_cbd2(ws->e2_poly, ws->byte_buf);
        cbd_ops += 1;

        for (int i = 0; i < MLKEM_K; i++) {
            int32_t *ti = ws->t_hat + i * MLKEM_N;
            poly_invntt(ti, zetas);
            ntt_ops += 1;
            int32_t fold = 0;
            for (int c = 0; c < MLKEM_N; c++) {
                int32_t comp = compress_d(ti[c], 10);
                int32_t decomp = decompress_d(comp, 10);
                fold = (fold + decomp) % MLKEM_Q;
            }
            coeff_sum += fold;
            fnv = fnv64_u16(fnv, fold);
        }

        int32_t u_fold = 0;
        for (int c = 0; c < MLKEM_N; c++) {
            int32_t u_val = mod_q(ws->u_poly[c] + ws->e2_poly[c]);
            int32_t comp4 = compress_d(u_val, 4);
            int32_t decomp4 = decompress_d(comp4, 4);
            u_fold = (u_fold + decomp4) % MLKEM_Q;
            if ((c & 15) == 0) {
                int m_idx = ((rd * 16 + (c >> 4)) & (MLKEM_K * MLKEM_K - 1)) * MLKEM_N + c;
                ws->mat_a[m_idx] = mod_q(ws->mat_a[m_idx] + u_val);
            }
        }
        coeff_sum += u_fold;
        fnv = fnv64_u16(fnv, u_fold);
    }

    printf("crypto_mlkem_ntt_poly_mul scale=%d rounds=%d n=%d q=%d k=%d\n",
           scale, rounds, MLKEM_N, MLKEM_Q, MLKEM_K);
    printf("stats kat_pass=%d/2 ntt_ops=%lld basemul_ops=%lld cbd_ops=%lld\n",
           kat_pass, (long long)ntt_ops, (long long)basemul_ops, (long long)cbd_ops);
    printf("result coeff_sum=%lld fnv64=%016llx\n",
           (long long)coeff_sum, (unsigned long long)fnv);

    free(ws);
    return 0;
}
