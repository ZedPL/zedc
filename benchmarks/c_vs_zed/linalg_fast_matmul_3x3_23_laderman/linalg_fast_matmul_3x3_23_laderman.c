/*
 * Deterministic Fast Bilinear Matrix Multiplication Benchmark:
 * Laderman's (1976) Exact 23-Multiplication 3x3 Non-Commutative Recursive Block GEMM
 * vs. Standard 27-Multiplication 3x3 Recursive Block GEMM (C99 Reference).
 *
 * Paired with `linalg_fast_matmul_4x4_48`:
 *   1. Recursive 3^k blocked GEMM at n = 243 (cutoff = 27: 243 -> 81 -> 27; 529 vs 729 leaves)
 *      in both IEEE-754 f64 (exact dyadic rationals) and exact int64.
 *   2. Batched 81x81 recursive 3^k blocked GEMM (cutoff = 9: 81 -> 27 -> 9; 529 vs 729 leaves)
 *      in both IEEE-754 f64 and exact int64, scaled linearly by `scale` (default 1).
 *   3. Elementwise Laderman-vs-Standard27 parity check (f64 max_err < 1e-9, exact 0 int64 err)
 *      with independent split-limb 64-bit FNV-1a checksums for f64, int64, and combined digest.
 *
 * Reference: J. D. Laderman, "A noncommutative algorithm for multiplying 3x3 matrices using
 * 23 multiplications", Bull. Amer. Math. Soc. 82 (1976), 126-128.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N243 = 243,
    CUT243 = 27,
    N81 = 81,
    CUT81 = 9,
    BATCH_243_PER_SCALE = 1,
    BATCH_81_PER_SCALE = 4,
    LCG_MASK = 2147483647
};

static const double ERR_TOL = 1.0e-9;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

/* ---- Laderman (1976) 3x3:23 CSR linear-combination tables ---- */

static const int U_OFF[24] = {
    0, 7, 9, 10, 13, 15, 16, 19, 21, 23, 30, 31,
    34, 36, 37, 39, 42, 44, 46, 47, 48, 49, 50, 51
};

static const int U_TERMS[51] = {
    1, 2, 3, -4, -5, -8, -9,
    1, -4,
    5,
    -1, 4, 5,
    4, 5,
    1,
    -1, 7, 8,
    -1, 7,
    7, 8,
    1, 2, 3, -5, -6, -7, -8,
    8,
    -3, 8, 9,
    3, -9,
    3,
    8, 9,
    -3, 5, 6,
    3, -6,
    5, 6,
    2,
    6,
    4,
    7,
    9
};

static const int V_OFF[24] = {
    0, 1, 3, 10, 13, 15, 16, 19, 21, 23, 24, 31,
    34, 36, 37, 39, 42, 44, 46, 47, 48, 49, 50, 51
};

static const int V_TERMS[51] = {
    5,
    -2, 5,
    -1, 2, 4, -5, -6, -7, 9,
    1, -2, 5,
    -1, 2,
    1,
    1, -3, 6,
    3, -6,
    -1, 3,
    6,
    -1, 3, 4, -5, -6, -7, 8,
    5, 7, -8,
    5, -8,
    7,
    -7, 8,
    6, 7, -9,
    6, -9,
    -7, 9,
    4,
    8,
    3,
    2,
    9
};

static const int W_OFF[10] = {
    0, 3, 10, 17, 24, 29, 34, 41, 46, 51
};

static const int W_TERMS[51] = {
    6, 14, 19,
    1, 4, 5, 6, 12, 14, 15,
    6, 7, 9, 10, 14, 16, 18,
    2, 3, 4, 6, 14, 16, 17,
    2, 4, 5, 6, 20,
    14, 16, 17, 18, 21,
    6, 7, 8, 11, 12, 13, 14,
    12, 13, 14, 15, 22,
    6, 7, 8, 9, 23
};

/* ---- Utility helpers ---- */

static inline double fabs_d(double x) { return x < 0.0 ? (0.0 - x) : x; }
static inline int64_t iabs64(int64_t x) { return x < 0 ? -x : x; }

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t b = ((uint64_t)v >> (k * 8)) & 255ULL;
        uint64_t x = (uint64_t)lo ^ b;
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) &
                       4294967295ULL;
        hi = (uint32_t)nhi;
        lo = (uint32_t)(p & 4294967295ULL);
    }
    Hash64 out = {hi, lo};
    return out;
}

static int parse_scale_arg(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc >= 1 && acc <= 64) ? acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_scale_arg(argv[i + 1], 1);
        }
    }
    if (argc > 1) return parse_scale_arg(argv[1], 1);
    return 1;
}

/* ---- Block split / merge & transposed-B leaf microkernels ---- */

static void split_blocks_f64(const double *mat, double *out, int n) {
    int q = n / 3;
    int q2 = q * q;
    for (int bi = 0; bi < 3; bi++) {
        for (int bj = 0; bj < 3; bj++) {
            int blk_base = (bi * 3 + bj) * q2;
            for (int r = 0; r < q; r++) {
                const double *src = mat + (bi * q + r) * n + bj * q;
                double *dst = out + blk_base + r * q;
                memcpy(dst, src, (size_t)q * sizeof(double));
            }
        }
    }
}

static void merge_blocks_f64(const double *blocks, double *dst, int n) {
    int q = n / 3;
    int q2 = q * q;
    for (int bi = 0; bi < 3; bi++) {
        for (int bj = 0; bj < 3; bj++) {
            int blk_base = (bi * 3 + bj) * q2;
            for (int r = 0; r < q; r++) {
                const double *src = blocks + blk_base + r * q;
                double *out = dst + (bi * q + r) * n + bj * q;
                memcpy(out, src, (size_t)q * sizeof(double));
            }
        }
    }
}

static void split_blocks_i64(const int64_t *mat, int64_t *out, int n) {
    int q = n / 3;
    int q2 = q * q;
    for (int bi = 0; bi < 3; bi++) {
        for (int bj = 0; bj < 3; bj++) {
            int blk_base = (bi * 3 + bj) * q2;
            for (int r = 0; r < q; r++) {
                const int64_t *src = mat + (bi * q + r) * n + bj * q;
                int64_t *dst = out + blk_base + r * q;
                memcpy(dst, src, (size_t)q * sizeof(int64_t));
            }
        }
    }
}

static void merge_blocks_i64(const int64_t *blocks, int64_t *dst, int n) {
    int q = n / 3;
    int q2 = q * q;
    for (int bi = 0; bi < 3; bi++) {
        for (int bj = 0; bj < 3; bj++) {
            int blk_base = (bi * 3 + bj) * q2;
            for (int r = 0; r < q; r++) {
                const int64_t *src = blocks + blk_base + r * q;
                int64_t *out = dst + (bi * q + r) * n + bj * q;
                memcpy(out, src, (size_t)q * sizeof(int64_t));
            }
        }
    }
}

static void leaf_mul_f64(
    int n,
    const double *a,
    const double *b,
    double *out,
    double *bt
) {
    for (int j = 0; j < n; j++) {
        for (int k = 0; k < n; k++) {
            bt[j * n + k] = b[k * n + j];
        }
    }
    for (int i = 0; i < n; i++) {
        const double *arow = a + i * n;
        double *crow = out + i * n;
        for (int j = 0; j < n; j++) {
            const double *brow = bt + j * n;
            double acc = 0.0;
            for (int k = 0; k < n; k++) {
                acc += arow[k] * brow[k];
            }
            crow[j] = acc;
        }
    }
}

static void leaf_mul_i64(
    int n,
    const int64_t *a,
    const int64_t *b,
    int64_t *out,
    int64_t *bt
) {
    for (int j = 0; j < n; j++) {
        for (int k = 0; k < n; k++) {
            bt[j * n + k] = b[k * n + j];
        }
    }
    for (int i = 0; i < n; i++) {
        const int64_t *arow = a + i * n;
        int64_t *crow = out + i * n;
        for (int j = 0; j < n; j++) {
            const int64_t *brow = bt + j * n;
            int64_t acc = 0;
            for (int k = 0; k < n; k++) {
                acc += arow[k] * brow[k];
            }
            crow[j] = acc;
        }
    }
}

/* ---- CSR linear-combination evaluators for Laderman U, V, W ---- */

static void eval_lincomb_f64(
    const double *inp,
    double *out,
    int n_out,
    int q2,
    const int *off,
    const int *terms
) {
    for (int o = 0; o < n_out; o++) {
        double *dst = out + o * q2;
        int lo = off[o];
        int hi = off[o + 1];
        int t0 = terms[lo];
        if (t0 > 0) {
            const double *src = inp + (t0 - 1) * q2;
            for (int k = 0; k < q2; k++) dst[k] = src[k];
        } else {
            const double *src = inp + (-t0 - 1) * q2;
            for (int k = 0; k < q2; k++) dst[k] = 0.0 - src[k];
        }
        for (int p = lo + 1; p < hi; p++) {
            int t = terms[p];
            if (t > 0) {
                const double *src = inp + (t - 1) * q2;
                for (int k = 0; k < q2; k++) dst[k] += src[k];
            } else {
                const double *src = inp + (-t - 1) * q2;
                for (int k = 0; k < q2; k++) dst[k] -= src[k];
            }
        }
    }
}

static void eval_lincomb_i64(
    const int64_t *inp,
    int64_t *out,
    int n_out,
    int q2,
    const int *off,
    const int *terms
) {
    for (int o = 0; o < n_out; o++) {
        int64_t *dst = out + o * q2;
        int lo = off[o];
        int hi = off[o + 1];
        int t0 = terms[lo];
        if (t0 > 0) {
            const int64_t *src = inp + (t0 - 1) * q2;
            for (int k = 0; k < q2; k++) dst[k] = src[k];
        } else {
            const int64_t *src = inp + (-t0 - 1) * q2;
            for (int k = 0; k < q2; k++) dst[k] = -src[k];
        }
        for (int p = lo + 1; p < hi; p++) {
            int t = terms[p];
            if (t > 0) {
                const int64_t *src = inp + (t - 1) * q2;
                for (int k = 0; k < q2; k++) dst[k] += src[k];
            } else {
                const int64_t *src = inp + (-t - 1) * q2;
                for (int k = 0; k < q2; k++) dst[k] -= src[k];
            }
        }
    }
}

/* ---- Recursive 3x3 Laderman 23-mul & Standard 27-mul GEMM ---- */

static void laderman_f64(
    const double *a,
    const double *b,
    double *out,
    int n,
    int cutoff,
    double *bt,
    int64_t *leaves
) {
    if (n <= cutoff || (n % 3) != 0) {
        leaf_mul_f64(n, a, b, out, bt);
        (*leaves)++;
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    double *a9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *b9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *ua = (double *)malloc((size_t)(23 * q2) * sizeof(double));
    double *vb = (double *)malloc((size_t)(23 * q2) * sizeof(double));
    double *pr = (double *)malloc((size_t)(23 * q2) * sizeof(double));
    double *c9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    split_blocks_f64(a, a9, n);
    split_blocks_f64(b, b9, n);
    eval_lincomb_f64(a9, ua, 23, q2, U_OFF, U_TERMS);
    eval_lincomb_f64(b9, vb, 23, q2, V_OFF, V_TERMS);
    for (int i = 0; i < 23; i++) {
        laderman_f64(ua + i * q2, vb + i * q2, pr + i * q2, q, cutoff, bt, leaves);
    }
    eval_lincomb_f64(pr, c9, 9, q2, W_OFF, W_TERMS);
    merge_blocks_f64(c9, out, n);
    free(a9);
    free(b9);
    free(ua);
    free(vb);
    free(pr);
    free(c9);
}

static void std27_f64(
    const double *a,
    const double *b,
    double *out,
    int n,
    int cutoff,
    double *bt,
    int64_t *leaves
) {
    if (n <= cutoff || (n % 3) != 0) {
        leaf_mul_f64(n, a, b, out, bt);
        (*leaves)++;
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    double *a9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *b9 = (double *)malloc((size_t)(9 * q2) * sizeof(double));
    double *c9 = (double *)calloc((size_t)(9 * q2), sizeof(double));
    double *tmp = (double *)malloc((size_t)q2 * sizeof(double));
    split_blocks_f64(a, a9, n);
    split_blocks_f64(b, b9, n);
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            double *dst = c9 + (i * 3 + j) * q2;
            for (int k = 0; k < 3; k++) {
                std27_f64(a9 + (i * 3 + k) * q2, b9 + (k * 3 + j) * q2, tmp, q, cutoff, bt, leaves);
                for (int p = 0; p < q2; p++) dst[p] += tmp[p];
            }
        }
    }
    merge_blocks_f64(c9, out, n);
    free(a9);
    free(b9);
    free(c9);
    free(tmp);
}

static void laderman_i64(
    const int64_t *a,
    const int64_t *b,
    int64_t *out,
    int n,
    int cutoff,
    int64_t *bt,
    int64_t *leaves
) {
    if (n <= cutoff || (n % 3) != 0) {
        leaf_mul_i64(n, a, b, out, bt);
        (*leaves)++;
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    int64_t *a9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *b9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *ua = (int64_t *)malloc((size_t)(23 * q2) * sizeof(int64_t));
    int64_t *vb = (int64_t *)malloc((size_t)(23 * q2) * sizeof(int64_t));
    int64_t *pr = (int64_t *)malloc((size_t)(23 * q2) * sizeof(int64_t));
    int64_t *c9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    split_blocks_i64(a, a9, n);
    split_blocks_i64(b, b9, n);
    eval_lincomb_i64(a9, ua, 23, q2, U_OFF, U_TERMS);
    eval_lincomb_i64(b9, vb, 23, q2, V_OFF, V_TERMS);
    for (int i = 0; i < 23; i++) {
        laderman_i64(ua + i * q2, vb + i * q2, pr + i * q2, q, cutoff, bt, leaves);
    }
    eval_lincomb_i64(pr, c9, 9, q2, W_OFF, W_TERMS);
    merge_blocks_i64(c9, out, n);
    free(a9);
    free(b9);
    free(ua);
    free(vb);
    free(pr);
    free(c9);
}

static void std27_i64(
    const int64_t *a,
    const int64_t *b,
    int64_t *out,
    int n,
    int cutoff,
    int64_t *bt,
    int64_t *leaves
) {
    if (n <= cutoff || (n % 3) != 0) {
        leaf_mul_i64(n, a, b, out, bt);
        (*leaves)++;
        return;
    }
    int q = n / 3;
    int q2 = q * q;
    int64_t *a9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *b9 = (int64_t *)malloc((size_t)(9 * q2) * sizeof(int64_t));
    int64_t *c9 = (int64_t *)calloc((size_t)(9 * q2), sizeof(int64_t));
    int64_t *tmp = (int64_t *)malloc((size_t)q2 * sizeof(int64_t));
    split_blocks_i64(a, a9, n);
    split_blocks_i64(b, b9, n);
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            int64_t *dst = c9 + (i * 3 + j) * q2;
            for (int k = 0; k < 3; k++) {
                std27_i64(a9 + (i * 3 + k) * q2, b9 + (k * 3 + j) * q2, tmp, q, cutoff, bt, leaves);
                for (int p = 0; p < q2; p++) dst[p] += tmp[p];
            }
        }
    }
    merge_blocks_i64(c9, out, n);
    free(a9);
    free(b9);
    free(c9);
    free(tmp);
}

/* ---- Batch runners ---- */

static void run_f64_suite(
    int n,
    int cutoff,
    int batch,
    int64_t seed_base,
    double *max_err_io,
    Hash64 *h_io,
    int64_t *lad_leaves,
    int64_t *std_leaves
) {
    int nn = n * n;
    double *a = (double *)malloc((size_t)nn * sizeof(double));
    double *b = (double *)malloc((size_t)nn * sizeof(double));
    double *c_lad = (double *)malloc((size_t)nn * sizeof(double));
    double *c_std = (double *)malloc((size_t)nn * sizeof(double));
    double *bt = (double *)malloc((size_t)nn * sizeof(double));
    double max_err = *max_err_io;
    Hash64 h = *h_io;
    for (int bi = 0; bi < batch; bi++) {
        int64_t s = lcg_next((seed_base + (int64_t)bi * 104729LL) & (int64_t)LCG_MASK);
        for (int k = 0; k < nn; k++) {
            s = lcg_next(s);
            a[k] = (double)((s % 63LL) - 31LL) * 0.0625;
        }
        for (int k = 0; k < nn; k++) {
            s = lcg_next(s);
            b[k] = (double)((s % 63LL) - 31LL) * 0.0625;
        }
        laderman_f64(a, b, c_lad, n, cutoff, bt, lad_leaves);
        std27_f64(a, b, c_std, n, cutoff, bt, std_leaves);
        for (int k = 0; k < nn; k++) {
            double err = fabs_d(c_lad[k] - c_std[k]);
            if (err > max_err) max_err = err;
            h = fnv64_i64(h, round_i64(c_lad[k] * 256.0));
        }
    }
    *max_err_io = max_err;
    *h_io = h;
    free(a);
    free(b);
    free(c_lad);
    free(c_std);
    free(bt);
}

static void run_i64_suite(
    int n,
    int cutoff,
    int batch,
    int64_t seed_base,
    int64_t *max_err_io,
    Hash64 *h_io,
    int64_t *lad_leaves,
    int64_t *std_leaves
) {
    int nn = n * n;
    int64_t *a = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *b = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *c_lad = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *c_std = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t *bt = (int64_t *)malloc((size_t)nn * sizeof(int64_t));
    int64_t max_err = *max_err_io;
    Hash64 h = *h_io;
    for (int bi = 0; bi < batch; bi++) {
        int64_t s = lcg_next((seed_base + (int64_t)bi * 104729LL) & (int64_t)LCG_MASK);
        for (int k = 0; k < nn; k++) {
            s = lcg_next(s);
            a[k] = (s % 31LL) - 15LL;
        }
        for (int k = 0; k < nn; k++) {
            s = lcg_next(s);
            b[k] = (s % 31LL) - 15LL;
        }
        laderman_i64(a, b, c_lad, n, cutoff, bt, lad_leaves);
        std27_i64(a, b, c_std, n, cutoff, bt, std_leaves);
        for (int k = 0; k < nn; k++) {
            int64_t err = iabs64(c_lad[k] - c_std[k]);
            if (err > max_err) max_err = err;
            h = fnv64_i64(h, c_lad[k]);
        }
    }
    *max_err_io = max_err;
    *h_io = h;
    free(a);
    free(b);
    free(c_lad);
    free(c_std);
    free(bt);
}

/* ---- Benchmark driver ---- */

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int n243_batch = BATCH_243_PER_SCALE * scale;
    int n81_batch = BATCH_81_PER_SCALE * scale;

    Hash64 hf = {3421674724U, 2216829733U};
    Hash64 hi = {3421674724U, 2216829733U};
    double f64_max_err = 0.0;
    int64_t i64_max_err = 0;
    int64_t lad_leaves = 0;
    int64_t std_leaves = 0;

    run_f64_suite(N243, CUT243, n243_batch, 135792468LL, &f64_max_err, &hf, &lad_leaves, &std_leaves);
    run_f64_suite(N81, CUT81, n81_batch, 246813579LL, &f64_max_err, &hf, &lad_leaves, &std_leaves);
    run_i64_suite(N243, CUT243, n243_batch, 357924681LL, &i64_max_err, &hi, &lad_leaves, &std_leaves);
    run_i64_suite(N81, CUT81, n81_batch, 468135792LL, &i64_max_err, &hi, &lad_leaves, &std_leaves);

    int64_t f64_err_e15 = round_i64(f64_max_err * 1.0e15);
    Hash64 hc = {3421674724U, 2216829733U};
    hc = fnv64_i64(hc, ((int64_t)hf.hi << 32) | (int64_t)hf.lo);
    hc = fnv64_i64(hc, ((int64_t)hi.hi << 32) | (int64_t)hi.lo);
    hc = fnv64_i64(hc, f64_err_e15);
    hc = fnv64_i64(hc, i64_max_err);
    hc = fnv64_i64(hc, lad_leaves);
    hc = fnv64_i64(hc, std_leaves);

    int ok = (f64_max_err < ERR_TOL && i64_max_err == 0 && lad_leaves < std_leaves) ? 1 : 0;

    printf("linalg_fast_matmul_3x3_23_laderman scale=%d n243=%d cut243=%d n81=%d cut81=%d"
           " n243_batch=%d n81_batch=%d lad_leaves=%lld std_leaves=%lld\n",
           scale, N243, CUT243, N81, CUT81, n243_batch, n81_batch,
           (long long)lad_leaves, (long long)std_leaves);
    printf("result f64_max_err_e15=%lld i64_max_err=%lld ok=%d"
           " f64_fnv64=%08x%08x i64_fnv64=%08x%08x fnv64=%08x%08x\n",
           (long long)f64_err_e15, (long long)i64_max_err, ok,
           hf.hi, hf.lo, hi.hi, hi.lo, hc.hi, hc.lo);

    return ok ? 0 : 1;
}
