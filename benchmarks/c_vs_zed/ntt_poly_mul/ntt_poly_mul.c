/*
 * Deterministic 64-bit Prime-Modulus NTT Polynomial Multiplier Benchmark (C99 Reference).
 *
 * Uses prime modulus p = 998244353 (119 * 2^23 + 1) and primitive root g = 3.
 * Performs iterative bit-reversal Cooley-Tukey forward NTT, pointwise modular product,
 * inverse NTT, and exact convolution verification (degree bound, 4-point Horner evaluation,
 * and 8 exact direct-convolution coefficient spot-checks) over N * 16 degree-2048
 * polynomial pairs (transform length 4096).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int64_t MOD = 998244353LL;
static const int64_t PRIM_ROOT = 3LL;
static const int POLY_LEN = 2048;
static const int NTT_LEN = 4096;
static const int NTT_LOG2 = 12;
static const int PAIRS_PER_SCALE = 16;

static const uint32_t LCG_SEED = 2463534242U;
static const uint32_t LCG_MUL = 1664525U;
static const uint32_t LCG_INC = 1013904223U;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFU)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFU);
    h = fnv64_byte(h, (u >> 8) & 0xFFU);
    h = fnv64_byte(h, (u >> 16) & 0xFFU);
    h = fnv64_byte(h, (u >> 24) & 0xFFU);
    return h;
}

static int64_t mod_pow(int64_t base, int64_t exp) {
    int64_t res = 1;
    int64_t b = base % MOD;
    int64_t e = exp;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            res = (res * b) % MOD;
        }
        b = (b * b) % MOD;
        e >>= 1;
    }
    return res;
}

static void build_bitrev(int *bitrev, int n, int logn) {
    for (int i = 0; i < n; i++) {
        int x = i;
        int r = 0;
        for (int b = 0; b < logn; b++) {
            r = (r << 1) | (x & 1);
            x >>= 1;
        }
        bitrev[i] = r;
    }
}

static void build_twiddles(int64_t *tw, int n, int64_t root) {
    tw[0] = 1;
    for (int half = 1; half < n; half <<= 1) {
        int len = half << 1;
        int64_t wlen = mod_pow(root, (MOD - 1) / (int64_t)len);
        int64_t w = 1;
        for (int j = 0; j < half; j++) {
            tw[half + j] = w;
            w = (w * wlen) % MOD;
        }
    }
}

static void ntt_transform(int64_t *a, const int *bitrev, const int64_t *tw, int is_inv, int64_t inv_n) {
    for (int i = 0; i < NTT_LEN; i++) {
        int j = bitrev[i];
        if (i < j) {
            int64_t tmp = a[i];
            a[i] = a[j];
            a[j] = tmp;
        }
    }
    for (int half = 1; half < NTT_LEN; half <<= 1) {
        int step = half << 1;
        for (int i = 0; i < NTT_LEN; i += step) {
            for (int j = 0; j < half; j++) {
                int64_t u = a[i + j];
                int64_t v = (a[i + j + half] * tw[half + j]) % MOD;
                int64_t s = u + v;
                if (s >= MOD) {
                    s -= MOD;
                }
                int64_t d = u - v;
                if (d < 0) {
                    d += MOD;
                }
                a[i + j] = s;
                a[i + j + half] = d;
            }
        }
    }
    if (is_inv) {
        for (int i = 0; i < NTT_LEN; i++) {
            a[i] = (a[i] * inv_n) % MOD;
        }
    }
}

static int64_t eval_poly(const int64_t *p, int len, int64_t x) {
    int64_t acc = 0;
    for (int i = len - 1; i >= 0; i--) {
        acc = (acc * x + p[i]) % MOD;
    }
    return acc;
}

static int64_t direct_conv_coeff(const int64_t *a, const int64_t *b, int k) {
    int start = (k >= POLY_LEN) ? (k - POLY_LEN + 1) : 0;
    int end = (k < POLY_LEN) ? k : (POLY_LEN - 1);
    int64_t acc = 0;
    for (int i = start; i <= end; i++) {
        acc = (acc + a[i] * b[k - i]) % MOD;
    }
    return acc;
}

static int verify_product(const int64_t *a_orig, const int64_t *b_orig, const int64_t *c_prod) {
    if (c_prod[NTT_LEN - 1] != 0) {
        return 0;
    }
    static const int64_t EVAL_PTS[4] = {1LL, 3LL, 17LL, 1000003LL};
    for (int i = 0; i < 4; i++) {
        int64_t r = EVAL_PTS[i];
        int64_t lhs = (eval_poly(a_orig, POLY_LEN, r) * eval_poly(b_orig, POLY_LEN, r)) % MOD;
        int64_t rhs = eval_poly(c_prod, NTT_LEN - 1, r);
        if (lhs != rhs) {
            return 0;
        }
    }
    static const int SPOT_IDXS[8] = {0, 1, 13, 511, 2047, 2048, 3071, 4094};
    for (int i = 0; i < 8; i++) {
        int k = SPOT_IDXS[i];
        if (direct_conv_coeff(a_orig, b_orig, k) != c_prod[k]) {
            return 0;
        }
    }
    return 1;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int pairs = scale * PAIRS_PER_SCALE;

    int *bitrev = (int *)malloc((size_t)NTT_LEN * sizeof(int));
    int64_t *fwd_tw = (int64_t *)malloc((size_t)NTT_LEN * sizeof(int64_t));
    int64_t *inv_tw = (int64_t *)malloc((size_t)NTT_LEN * sizeof(int64_t));
    int64_t *a_orig = (int64_t *)malloc((size_t)POLY_LEN * sizeof(int64_t));
    int64_t *b_orig = (int64_t *)malloc((size_t)POLY_LEN * sizeof(int64_t));
    int64_t *a_buf = (int64_t *)malloc((size_t)NTT_LEN * sizeof(int64_t));
    int64_t *b_buf = (int64_t *)malloc((size_t)NTT_LEN * sizeof(int64_t));
    int64_t *c_buf = (int64_t *)malloc((size_t)NTT_LEN * sizeof(int64_t));

    if (!bitrev || !fwd_tw || !inv_tw || !a_orig || !b_orig || !a_buf || !b_buf || !c_buf) {
        free(bitrev);
        free(fwd_tw);
        free(inv_tw);
        free(a_orig);
        free(b_orig);
        free(a_buf);
        free(b_buf);
        free(c_buf);
        return 1;
    }

    int64_t inv_root = mod_pow(PRIM_ROOT, MOD - 2);
    int64_t inv_n = mod_pow((int64_t)NTT_LEN, MOD - 2);
    build_bitrev(bitrev, NTT_LEN, NTT_LOG2);
    build_twiddles(fwd_tw, NTT_LEN, PRIM_ROOT);
    build_twiddles(inv_tw, NTT_LEN, inv_root);

    uint32_t rng = LCG_SEED;
    int verified = 0;
    int64_t coeff_sum = 0;
    uint64_t fnv_hash = FNV64_OFFSET;

    for (int p = 0; p < pairs; p++) {
        for (int i = 0; i < POLY_LEN; i++) {
            rng = rng * LCG_MUL + LCG_INC;
            int64_t va = (int64_t)((uint64_t)rng % (uint64_t)MOD);
            rng = rng * LCG_MUL + LCG_INC;
            int64_t vb = (int64_t)((uint64_t)rng % (uint64_t)MOD);
            a_orig[i] = va;
            b_orig[i] = vb;
            a_buf[i] = va;
            b_buf[i] = vb;
        }
        for (int i = POLY_LEN; i < NTT_LEN; i++) {
            a_buf[i] = 0;
            b_buf[i] = 0;
        }

        ntt_transform(a_buf, bitrev, fwd_tw, 0, inv_n);
        ntt_transform(b_buf, bitrev, fwd_tw, 0, inv_n);
        for (int i = 0; i < NTT_LEN; i++) {
            c_buf[i] = (a_buf[i] * b_buf[i]) % MOD;
        }
        ntt_transform(c_buf, bitrev, inv_tw, 1, inv_n);

        verified += verify_product(a_orig, b_orig, c_buf);
        for (int i = 0; i < NTT_LEN; i++) {
            int64_t v = c_buf[i];
            coeff_sum += v;
            if (coeff_sum >= MOD) {
                coeff_sum -= MOD;
            }
            fnv_hash = fnv64_u32(fnv_hash, (uint32_t)v);
        }
    }

    free(bitrev);
    free(fwd_tw);
    free(inv_tw);
    free(a_orig);
    free(b_orig);
    free(a_buf);
    free(b_buf);
    free(c_buf);

    printf("ntt_poly_mul scale=%d pairs=%d poly_len=%d ntt_len=%d mod=%lld root=%lld\n",
           scale, pairs, POLY_LEN, NTT_LEN, (long long)MOD, (long long)PRIM_ROOT);
    printf("result verified=%d/%d coeff_sum=%lld fnv64=%016llx\n",
           verified, pairs, (long long)coeff_sum, (unsigned long long)fnv_hash);
    return 0;
}
