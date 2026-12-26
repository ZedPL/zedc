/*
 * Batched LLM RMSNorm + Numerically Stable Log-Sum-Exp Softmax Benchmark (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - ROWS = 256, COLS = 512 (TENSOR_LEN = 131072 f64 elements), N_ITERS = 16
 *   - Per-iteration row pipeline across rows 0..<256:
 *       1. RMSNorm:
 *            ss      = sum_{j=0..511} x[r, j]^2
 *            inv_rms = 1.0 / sqrt(ss * (1.0 / 512.0) + RMS_EPS)
 *            y[j]    = x[r, j] * inv_rms * gamma[j]
 *       2. Numerically stable log-sum-exp Softmax:
 *            m       = max_{j=0..511} y[j]
 *            e[j]    = fast_exp_nonpos(y[j] - m), sum_e = sum_{j=0..511} e[j]
 *            lse[r]  = m + fast_log(sum_e)
 *            p[j]    = e[j] * (1.0 / sum_e)
 *       3. Residual state update + diagnostics:
 *            prob_l2 += sum_{j=0..511} p[j]^2
 *            x[r, j]  = x[r, j] * 0.75 + (p[j] * 512.0 - 1.0) * 0.25
 *   - Strict non-contracting IEEE-754 f64 arithmetic (-ffp-contract=off)
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum over lse + final tensor
 *
 * Bit-exact parity with Pure Zed (`ml_softmax_rmsnorm.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    ROWS = 256,
    COLS = 512,
    N_ITERS = 16,
    TENSOR_LEN = ROWS * COLS
};

static const double RMS_EPS = 1.0e-6;
static const double INV_COLS = 1.0 / 512.0;
static const double F_COLS = 512.0;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;
static const int64_t INIT_SEED = 95017LL;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double fast_exp_nonpos(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    int64_t k = (int64_t)(x * 1.4426950408889634 - 0.5);
    double dk = (double)k;
    double r = x - dk * (2977044471.0 / 4294967296.0) - dk * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0
                       + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0
                       + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0
               + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = -k;
    double base = 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc = acc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static double fast_log(double x) {
    if (x <= 0.0) {
        return -100.0;
    }
    double m = x;
    int64_t k = 0;
    while (m >= 1.4142135623730951) {
        m = m * 0.5;
        k = k + 1;
    }
    while (m < 0.7071067811865476) {
        m = m * 2.0;
        k = k - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double poly = 1.0
                  + u2 * (1.0 / 3.0
                          + u2 * (1.0 / 5.0
                                  + u2 * (1.0 / 7.0
                                          + u2 * (1.0 / 9.0 + u2 * (1.0 / 11.0)))));
    return 2.0 * u * poly + (double)k * 0.6931471805599453;
}

static uint64_t f64_to_u64_bits(double x) {
    if (x == 0.0) {
        return 0ULL;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static uint64_t fnv64_mix_u64(uint64_t h, uint64_t w) {
    return (h ^ w) * FNV64_PRIME;
}

static uint64_t fnv64_f64_slice(uint64_t h, const double *arr, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_mix_u64(h, f64_to_u64_bits(arr[i]));
    }
    return h;
}

static int64_t init_gamma(double *gamma, int64_t seed) {
    int64_t s = seed;
    for (int j = 0; j < COLS; j++) {
        s = lcg_next(s);
        double u = (double)(s & 4095LL) * (1.0 / 4096.0);
        gamma[j] = 0.85 + u * 0.30;
    }
    return s;
}

static int64_t init_tensor(double *x, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < TENSOR_LEN; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        x[i] = u * 1.5;
    }
    return s;
}

static void process_row(
    double *x_row,
    const double *gamma,
    double *row_buf,
    double *lse_out,
    double *prob_l2_out
) {
    double ss = 0.0;
    for (int j = 0; j < COLS; j++) {
        double v = x_row[j];
        ss = ss + v * v;
    }
    double inv_rms = 1.0 / sqrt(ss * INV_COLS + RMS_EPS);

    double y0 = x_row[0] * inv_rms * gamma[0];
    row_buf[0] = y0;
    double max_y = y0;
    for (int j = 1; j < COLS; j++) {
        double yj = x_row[j] * inv_rms * gamma[j];
        row_buf[j] = yj;
        if (yj > max_y) {
            max_y = yj;
        }
    }

    double sum_e = 0.0;
    for (int j = 0; j < COLS; j++) {
        double ej = fast_exp_nonpos(row_buf[j] - max_y);
        row_buf[j] = ej;
        sum_e = sum_e + ej;
    }

    double lse = max_y + fast_log(sum_e);
    double inv_sum = 1.0 / sum_e;

    double pl2 = 0.0;
    for (int j = 0; j < COLS; j++) {
        double pj = row_buf[j] * inv_sum;
        pl2 = pl2 + pj * pj;
        x_row[j] = x_row[j] * 0.75 + (pj * F_COLS - 1.0) * 0.25;
    }

    *lse_out = lse;
    *prob_l2_out = pl2;
}

int main(void) {
    double *x = (double *)calloc((size_t)TENSOR_LEN, sizeof(double));
    double *gamma = (double *)calloc((size_t)COLS, sizeof(double));
    double *row_buf = (double *)calloc((size_t)COLS, sizeof(double));
    double *lse_vec = (double *)calloc((size_t)ROWS, sizeof(double));

    if (!x || !gamma || !row_buf || !lse_vec) {
        free(x);
        free(gamma);
        free(row_buf);
        free(lse_vec);
        return 1;
    }

    int64_t seed = init_gamma(gamma, INIT_SEED);
    (void)init_tensor(x, seed);

    uint64_t fnv = FNV64_OFFSET;
    double lse_total = 0.0;
    double prob_l2_total = 0.0;

    for (int it = 0; it < N_ITERS; it++) {
        double iter_lse = 0.0;
        double iter_pl2 = 0.0;
        for (int r = 0; r < ROWS; r++) {
            double r_lse = 0.0;
            double r_pl2 = 0.0;
            process_row(x + r * COLS, gamma, row_buf, &r_lse, &r_pl2);
            lse_vec[r] = r_lse;
            iter_lse = iter_lse + r_lse;
            iter_pl2 = iter_pl2 + r_pl2;
        }
        lse_total = lse_total + iter_lse;
        prob_l2_total = prob_l2_total + iter_pl2;
        fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(iter_lse));
        fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(iter_pl2));
    }

    fnv = fnv64_f64_slice(fnv, lse_vec, ROWS);
    fnv = fnv64_f64_slice(fnv, x, TENSOR_LEN);

    uint64_t lse_bits = f64_to_u64_bits(lse_total);
    uint64_t pl2_bits = f64_to_u64_bits(prob_l2_total);

    printf("ml_softmax_rmsnorm rows=%d cols=%d iters=%d "
           "lse_bits=%016llx prob_l2_bits=%016llx checksum=%016llx\n",
           ROWS, COLS, N_ITERS,
           (unsigned long long)lse_bits,
           (unsigned long long)pl2_bits,
           (unsigned long long)fnv);

    free(x);
    free(gamma);
    free(row_buf);
    free(lse_vec);
    return 0;
}
