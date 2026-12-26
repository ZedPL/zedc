/*
 * Sparse Matrix-Vector Multiplication (y = A * x) in CSR Format over f64 (C99).
 *
 * Constructs a deterministic 4,096x4,096 banded+random sparse matrix (~65k nonzeros)
 * in canonical Compressed Sparse Row (CSR) format (strictly ascending column indices
 * per row, diagonally dominant with ||A||_inf < 1), then executes 256 iterations of
 * CSR SpMV (`y = A * x`, followed by stationary forcing update `x = y + b` between
 * iterations) under `-ffp-contract=off`.
 *
 * Emits a deterministic single-line summary with exact IEEE-754 binary64 hex checksums
 * (`y_sum_hex`, `y_l2_hex`, `fnv64` over every element's exact 64-bit IEEE-754 pattern).
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`bench.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_ROWS 4096
#define BAND_HALF 4
#define RAND_PER_ROW 7
#define N_ITERS 256
#define DIAG_VAL 0.5
#define BAND_SCALE 0.0625
#define RAND_SCALE 0.03125
#define MATRIX_SEED 1357924681LL
#define VEC_SEED 987654321LL
#define FORCING_SEED 246813579LL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64Parts;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static U64Parts fnv_init(void) {
    U64Parts h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static U64Parts fnv_step_u32_pair(U64Parts h, uint32_t hi, uint32_t lo) {
    uint64_t xlo = (uint64_t)(h.lo ^ lo);
    uint64_t xhi = (uint64_t)(h.hi ^ hi);
    uint64_t plo = xlo * 435ULL;
    U64Parts out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static U64Parts fnv_step_i64(U64Parts h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    return fnv_step_u32_pair(h, (uint32_t)((uv >> 32) & 0xFFFFFFFFULL), (uint32_t)(uv & 0xFFFFFFFFULL));
}

static U64Parts f64_to_ieee_parts(double x) {
    U64Parts p;
    if (x == 0.0) {
        p.hi = 0U;
        p.lo = 0U;
        return p;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    p.hi = (uint32_t)((bits >> 32) & 0xFFFFFFFFULL);
    p.lo = (uint32_t)(bits & 0xFFFFFFFFULL);
    return p;
}

static int col_in_slice(const int64_t *cols, int64_t count, int64_t target) {
    for (int64_t i = 0; i < count; ++i) {
        if (cols[i] == target) {
            return 1;
        }
    }
    return 0;
}

static void sort_row_entries(int64_t *cols, double *vals, int64_t count) {
    for (int64_t i = 1; i < count; ++i) {
        int64_t key_c = cols[i];
        double key_v = vals[i];
        int64_t j = i - 1;
        while (j >= 0 && cols[j] > key_c) {
            cols[j + 1] = cols[j];
            vals[j + 1] = vals[j];
            --j;
        }
        cols[j + 1] = key_c;
        vals[j + 1] = key_v;
    }
}

static void build_csr_matrix(
    int64_t n,
    int64_t *row_ptr,
    int64_t *col_idx,
    double *vals,
    int64_t *out_nnz
) {
    int64_t s = MATRIX_SEED & 2147483647LL;
    int64_t pos = 0;
    int64_t tmp_cols[32];
    double tmp_vals[32];

    row_ptr[0] = 0;
    for (int64_t i = 0; i < n; ++i) {
        int64_t cnt = 0;
        for (int64_t d = -BAND_HALF; d <= BAND_HALF; ++d) {
            int64_t c = i + d;
            if (c >= 0 && c < n) {
                tmp_cols[cnt] = c;
                if (d == 0) {
                    tmp_vals[cnt] = DIAG_VAL;
                } else {
                    s = lcg_next(s);
                    tmp_vals[cnt] = (double)(s - 1073741824LL) * (1.0 / 2147483648.0) * BAND_SCALE;
                }
                ++cnt;
            }
        }
        for (int64_t r = 0; r < RAND_PER_ROW; ++r) {
            s = lcg_next(s);
            int64_t c = s % n;
            while (col_in_slice(tmp_cols, cnt, c)) {
                c = (c + 1) % n;
            }
            s = lcg_next(s);
            tmp_cols[cnt] = c;
            tmp_vals[cnt] = (double)(s - 1073741824LL) * (1.0 / 2147483648.0) * RAND_SCALE;
            ++cnt;
        }
        sort_row_entries(tmp_cols, tmp_vals, cnt);
        for (int64_t k = 0; k < cnt; ++k) {
            col_idx[pos] = tmp_cols[k];
            vals[pos] = tmp_vals[k];
            ++pos;
        }
        row_ptr[i + 1] = pos;
    }
    *out_nnz = pos;
}

static void fill_vector(double *dst, int64_t n, int64_t seed) {
    int64_t s = seed & 2147483647LL;
    for (int64_t i = 0; i < n; ++i) {
        s = lcg_next(s);
        dst[i] = (double)(s - 1073741824LL) * (1.0 / 2147483648.0);
    }
}

static void spmv_csr(
    const int64_t *row_ptr,
    const int64_t *col_idx,
    const double *vals,
    const double *x,
    double *y,
    int64_t n
) {
    for (int64_t i = 0; i < n; ++i) {
        int64_t start = row_ptr[i];
        int64_t end = row_ptr[i + 1];
        double acc = 0.0;
        int64_t k = start;
        while (k + 4 <= end) {
            acc = acc + vals[k] * x[col_idx[k]];
            acc = acc + vals[k + 1] * x[col_idx[k + 1]];
            acc = acc + vals[k + 2] * x[col_idx[k + 2]];
            acc = acc + vals[k + 3] * x[col_idx[k + 3]];
            k += 4;
        }
        while (k < end) {
            acc = acc + vals[k] * x[col_idx[k]];
            ++k;
        }
        y[i] = acc;
    }
}

static void add_forcing(const double *y, const double *b, double *x, int64_t n) {
    for (int64_t i = 0; i < n; ++i) {
        x[i] = y[i] + b[i];
    }
}

int main(void) {
    int64_t n = N_ROWS;
    int64_t max_nnz = n * (2 * BAND_HALF + 1 + RAND_PER_ROW);

    int64_t *row_ptr = (int64_t *)malloc((size_t)(n + 1) * sizeof(int64_t));
    int64_t *col_idx = (int64_t *)malloc((size_t)max_nnz * sizeof(int64_t));
    double *vals = (double *)malloc((size_t)max_nnz * sizeof(double));
    double *x = (double *)malloc((size_t)n * sizeof(double));
    double *y = (double *)malloc((size_t)n * sizeof(double));
    double *b = (double *)malloc((size_t)n * sizeof(double));
    if (!row_ptr || !col_idx || !vals || !x || !y || !b) {
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    int64_t nnz = 0;
    build_csr_matrix(n, row_ptr, col_idx, vals, &nnz);
    fill_vector(x, n, VEC_SEED);
    fill_vector(b, n, FORCING_SEED);

    for (int64_t iter = 0; iter < N_ITERS; ++iter) {
        spmv_csr(row_ptr, col_idx, vals, x, y, n);
        if (iter + 1 < N_ITERS) {
            add_forcing(y, b, x, n);
        }
    }

    U64Parts h = fnv_init();
    h = fnv_step_i64(h, n);
    h = fnv_step_i64(h, nnz);
    h = fnv_step_i64(h, N_ITERS);

    double y_sum = 0.0;
    double y_sq = 0.0;
    for (int64_t i = 0; i < n; ++i) {
        double v = y[i];
        y_sum = y_sum + v;
        y_sq = y_sq + v * v;
        U64Parts vp = f64_to_ieee_parts(v);
        h = fnv_step_u32_pair(h, vp.hi, vp.lo);
    }
    double y_l2 = sqrt(y_sq);
    U64Parts sum_p = f64_to_ieee_parts(y_sum);
    U64Parts l2_p = f64_to_ieee_parts(y_l2);
    h = fnv_step_u32_pair(h, sum_p.hi, sum_p.lo);
    h = fnv_step_u32_pair(h, l2_p.hi, l2_p.lo);

    printf(
        "w96_spmv_csr_f64 n=%" PRId64 " nnz=%" PRId64 " iters=%d"
        " y_sum_hex=%08" PRIx32 "%08" PRIx32
        " y_l2_hex=%08" PRIx32 "%08" PRIx32
        " ieee_fnv64=%08" PRIx32 "%08" PRIx32 "\n",
        n,
        nnz,
        N_ITERS,
        sum_p.hi,
        sum_p.lo,
        l2_p.hi,
        l2_p.lo,
        h.hi,
        h.lo
    );

    free(b);
    free(y);
    free(x);
    free(vals);
    free(col_idx);
    free(row_ptr);
    return 0;
}
