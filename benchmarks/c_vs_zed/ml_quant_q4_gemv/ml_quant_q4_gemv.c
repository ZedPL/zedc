/*
 * 4-Bit Block-Quantized Q4_0 LLM Matrix-Vector Multiply (Dequant + Dot) Benchmark (C99).
 *
 * Implements standard GGML Q4_0 block quantization (32 weights per block: 1 f64 scale +
 * 16 packed bytes = 4x32-bit words of 4-bit unsigned nibbles u in [0, 15], q = u - 8),
 * quantization RMSE/max-error verification, and multi-step autoregressive fused Q4_0
 * dequant-GEMV with RMSNorm + residual feedback.
 *
 * Bit-exact IEEE-754 parity counterpart to ml_quant_q4_gemv.zed.
 * Compile: gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror ml_quant_q4_gemv.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    ROWS = 1024,
    COLS = 1024,
    Q4_BLOCK = 32,
    BLOCKS_PER_ROW = COLS / Q4_BLOCK,
    TOTAL_BLOCKS = ROWS * BLOCKS_PER_ROW,
    WORDS_PER_BLOCK = 4,
    NIBBLES_PER_WORD = 8,
    TOTAL_WORDS = TOTAL_BLOCKS * WORDS_PER_BLOCK,
    N_STEPS = 32,
    LCG_MASK = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    WEIGHT_SEED = 135792468,
    INPUT_SEED = 246813579,
    Q4_BIAS = 8,
    Q4_MIN = -8,
    Q4_MAX = 7,
    NIBBLE_MASK = 15,
    NIBBLE_BITS = 4
};

static const double Q4_SCALE_DIV = 7.0;
static const double WEIGHT_SCALE = 0.000015625;
static const double INPUT_SCALE = 0.0005;
static const double RESIDUAL_ALPHA = 0.125;
static const double RMS_EPS = 1.0e-6;
static const double SCALE_E6 = 1.0e6;

static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;

static inline int32_t lcg_next(int32_t s) {
    uint64_t v = ((uint64_t)(s & LCG_MASK) * (uint64_t)LCG_MUL + (uint64_t)LCG_INC) & (uint64_t)LCG_MASK;
    return (int32_t)v;
}

static inline int64_t round_i64(double x) {
    return (x >= 0.0) ? (int64_t)(x + 0.5) : -(int64_t)(-x + 0.5);
}

static uint64_t fnv64_f64_range(uint64_t h, const double *a, int n) {
    for (int i = 0; i < n; ++i) {
        uint64_t bits = 0;
        if (a[i] != 0.0) {
            memcpy(&bits, &a[i], sizeof(bits));
        }
        h ^= bits;
        h *= FNV64_PRIME;
    }
    return h;
}

static uint64_t fnv64_u32_range(uint64_t h, const uint32_t *a, int n) {
    for (int i = 0; i < n; ++i) {
        h ^= (uint64_t)a[i];
        h *= FNV64_PRIME;
    }
    return h;
}

typedef struct {
    double *scales;
    uint32_t *words;
    double rmse;
    double max_abs_err;
} Q4Matrix;

static Q4Matrix init_q4_matrix(int32_t seed) {
    double *scales = (double *)malloc((size_t)TOTAL_BLOCKS * sizeof(double));
    uint32_t *words = (uint32_t *)malloc((size_t)TOTAL_WORDS * sizeof(uint32_t));
    if (!scales || !words) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int32_t st = seed;
    double buf[Q4_BLOCK];
    double sum_sq_err = 0.0;
    double max_abs_err = 0.0;

    for (int b = 0; b < TOTAL_BLOCKS; ++b) {
        double gain = 0.5 + (double)(b % 16) * 0.0625;
        double amax = 0.0;
        for (int j = 0; j < Q4_BLOCK; ++j) {
            int32_t s1 = lcg_next(st);
            int32_t s2 = lcg_next(s1);
            st = s2;
            int32_t r1 = (s1 % 2001) - 1000;
            int32_t r2 = (s2 % 2001) - 1000;
            double w = (double)(r1 + r2) * WEIGHT_SCALE * gain;
            double aw = (w < 0.0) ? -w : w;
            buf[j] = w;
            if (aw > amax) {
                amax = aw;
            }
        }

        double sc = amax / Q4_SCALE_DIV;
        double inv = (sc > 0.0) ? (1.0 / sc) : 0.0;
        scales[b] = sc;

        int wbase = b * WORDS_PER_BLOCK;
        for (int k = 0; k < WORDS_PER_BLOCK; ++k) {
            uint32_t word = 0;
            for (int lane = 0; lane < NIBBLES_PER_WORD; ++lane) {
                double w = buf[k * NIBBLES_PER_WORD + lane];
                int64_t q = round_i64(w * inv);
                if (q < Q4_MIN) {
                    q = Q4_MIN;
                } else if (q > Q4_MAX) {
                    q = Q4_MAX;
                }
                double dq = (double)q * sc;
                double err = dq - w;
                double aerr = (err < 0.0) ? -err : err;
                sum_sq_err = sum_sq_err + err * err;
                if (aerr > max_abs_err) {
                    max_abs_err = aerr;
                }
                uint32_t nib = (uint32_t)(q + Q4_BIAS) & (uint32_t)NIBBLE_MASK;
                word |= (nib << (lane * NIBBLE_BITS));
            }
            words[wbase + k] = word;
        }
    }

    Q4Matrix m;
    m.scales = scales;
    m.words = words;
    m.rmse = sqrt(sum_sq_err / (double)(ROWS * COLS));
    m.max_abs_err = max_abs_err;
    return m;
}

static void init_input_vec(double *x, int n, int32_t seed) {
    int32_t st = seed;
    for (int i = 0; i < n; ++i) {
        st = lcg_next(st);
        x[i] = (double)((st % 2001) - 1000) * INPUT_SCALE;
    }
}

static double q4_dot_block(const uint32_t *words, int wbase, const double *x, int xbase) {
    double acc = 0.0;
    for (int k = 0; k < WORDS_PER_BLOCK; ++k) {
        uint32_t word = words[wbase + k];
        int xoff = xbase + k * NIBBLES_PER_WORD;
        for (int lane = 0; lane < NIBBLES_PER_WORD; ++lane) {
            int nib = (int)((word >> (lane * NIBBLE_BITS)) & (uint32_t)NIBBLE_MASK);
            acc = acc + (double)(nib - Q4_BIAS) * x[xoff + lane];
        }
    }
    return acc;
}

static void q4_gemv(const Q4Matrix *mat, const double *x, double *y) {
    for (int r = 0; r < ROWS; ++r) {
        int bbase = r * BLOCKS_PER_ROW;
        double row_sum = 0.0;
        for (int b = 0; b < BLOCKS_PER_ROW; ++b) {
            int blk = bbase + b;
            double sc = mat->scales[blk];
            double bdot = q4_dot_block(mat->words, blk * WORDS_PER_BLOCK, x, b * Q4_BLOCK);
            row_sum = row_sum + sc * bdot;
        }
        y[r] = row_sum;
    }
}

static void rmsnorm_residual(const double *y, double *x, int n) {
    double ss = 0.0;
    for (int i = 0; i < n; ++i) {
        double v = y[i] + RESIDUAL_ALPHA * x[i];
        x[i] = v;
        ss = ss + v * v;
    }
    double inv_rms = 1.0 / sqrt(ss / (double)n + RMS_EPS);
    for (int i = 0; i < n; ++i) {
        x[i] = x[i] * inv_rms;
    }
}

int main(void) {
    Q4Matrix mat = init_q4_matrix(WEIGHT_SEED);
    double *x = (double *)malloc((size_t)COLS * sizeof(double));
    double *y = (double *)malloc((size_t)ROWS * sizeof(double));
    if (!x || !y) {
        fprintf(stderr, "allocation failed\n");
        free(mat.scales);
        free(mat.words);
        free(x);
        free(y);
        return 1;
    }

    init_input_vec(x, COLS, INPUT_SEED);

    uint64_t q4_h = fnv64_f64_range(FNV64_OFFSET, mat.scales, TOTAL_BLOCKS);
    q4_h = fnv64_u32_range(q4_h, mat.words, TOTAL_WORDS);

    uint64_t out_h = FNV64_OFFSET;
    for (int step = 0; step < N_STEPS; ++step) {
        q4_gemv(&mat, x, y);
        out_h = fnv64_f64_range(out_h, y, ROWS);
        rmsnorm_residual(y, x, ROWS);
    }

    double sum = 0.0;
    double ss = 0.0;
    int max_idx = 0;
    double max_val = y[0];
    for (int i = 0; i < ROWS; ++i) {
        double v = y[i];
        sum = sum + v;
        ss = ss + v * v;
        if (v > max_val) {
            max_val = v;
            max_idx = i;
        }
    }
    double norm = sqrt(ss);

    printf("ml_quant_q4_gemv rows=%d cols=%d blk=%d blocks=%d steps=%d\n",
           ROWS, COLS, Q4_BLOCK, TOTAL_BLOCKS, N_STEPS);
    printf("quant rmse_e6=%lld max_abs_err_e6=%lld q4_fnv64=%016llx\n",
           (long long)round_i64(mat.rmse * SCALE_E6),
           (long long)round_i64(mat.max_abs_err * SCALE_E6),
           (unsigned long long)q4_h);
    printf("gemv sum_e6=%lld norm_e6=%lld max_idx=%d max_e6=%lld out_fnv64=%016llx\n",
           (long long)round_i64(sum * SCALE_E6),
           (long long)round_i64(norm * SCALE_E6),
           max_idx,
           (long long)round_i64(max_val * SCALE_E6),
           (unsigned long long)out_h);

    free(mat.scales);
    free(mat.words);
    free(x);
    free(y);
    return 0;
}
