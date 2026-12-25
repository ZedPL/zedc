/*
 * Deterministic Sparse Linear Algebra Benchmark: 2D Poisson CSC Assembly +
 * Numeric Sparse LDLT / Cholesky Factorization + Forward/Backward Triangular Solve
 * (C99 Reference).
 *
 * Runs scale * SYSTEMS_PER_SCALE deterministic spatially-varying 2D Poisson-Helmholtz
 * SPD systems on an NX x NY grid (1x: 12 systems, 8x: 96 systems — exact O(N) scaling):
 *   1. Compressed Sparse Column (CSC) upper-triangular SPD matrix assembly with
 *      deterministic xorshift64 positive edge conductivities and reaction mass terms.
 *   2. Symbolic elimination-tree & column-count analysis (Davis LDL symbolic).
 *   3. Up-looking numeric sparse CSC LDL^T factorization with Cholesky diagonal trace.
 *   4. Multi-RHS forward (L y = b), diagonal (D z = y), and backward (L^T x = z)
 *      sparse triangular solves + exact symmetric CSC residual ||A x - b||_2 / ||b||_2.
 *   5. Exact IEEE-754 64-bit FNV-1a checksum over diagonal factors, solutions, and
 *      residuals — 100% bit-identical to Pure-Zed linalg_sparse_cholesky.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_NX = 32,
    GRID_NY = 32,
    GRID_N = GRID_NX * GRID_NY,
    NNZ_A = 3 * GRID_N - GRID_NX - GRID_NY,
    SYSTEMS_PER_SCALE = 12,
    RHS_PER_SYS = 4
};

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;
static const double INV_2_30 = 9.31322574615478515625e-10;
static const double RES_TOL = 1.0e-11;

static inline double max_f64(double a, double b) { return a > b ? a : b; }

static inline int64_t quant_round(double x, double sc) {
    double s = x * sc;
    return (int64_t)(s >= 0.0 ? s + 0.5 : s - 0.5);
}

static inline uint64_t xorshift64(uint64_t x) {
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

static inline uint64_t rng_seed(int sys_idx) {
    uint64_t s = ((uint64_t)2654435769ULL << 32) | (uint64_t)2135587861ULL;
    s ^= (uint64_t)(sys_idx + 1);
    s = xorshift64(s);
    s = xorshift64(s);
    s = xorshift64(s);
    return s;
}

static inline double rng_unit(uint64_t *state) {
    *state = xorshift64(*state);
    return (double)(*state & 1073741823ULL) * INV_2_30;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static inline uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0ULL;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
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

static void assemble_poisson_csc(
    uint64_t *rng,
    double *kx,
    double *ky,
    double *mass,
    int *ap,
    int *ai,
    double *ax
) {
    for (int i = 0; i < GRID_N; i++) {
        kx[i] = 0.5 + 2.0 * rng_unit(rng);
        ky[i] = 0.5 + 2.0 * rng_unit(rng);
        mass[i] = 0.05 + 0.20 * rng_unit(rng);
    }
    int pos = 0;
    for (int y = 0; y < GRID_NY; y++) {
        for (int x = 0; x < GRID_NX; x++) {
            int j = y * GRID_NX + x;
            ap[j] = pos;
            double diag = mass[j];
            if (y > 0) {
                int i = j - GRID_NX;
                double w = ky[i];
                ai[pos] = i;
                ax[pos] = 0.0 - w;
                pos++;
                diag = diag + w;
            }
            if (x > 0) {
                int i = j - 1;
                double w = kx[i];
                ai[pos] = i;
                ax[pos] = 0.0 - w;
                pos++;
                diag = diag + w;
            }
            if (x + 1 < GRID_NX) {
                diag = diag + kx[j];
            }
            if (y + 1 < GRID_NY) {
                diag = diag + ky[j];
            }
            ai[pos] = j;
            ax[pos] = diag;
            pos++;
        }
    }
    ap[GRID_N] = pos;
}

static int ldl_symbolic(
    int n,
    const int *ap,
    const int *ai,
    int *lp,
    int *parent,
    int *lnz,
    int *flag
) {
    for (int k = 0; k < n; k++) {
        parent[k] = -1;
        lnz[k] = 0;
        flag[k] = k;
        int p2 = ap[k + 1];
        for (int p = ap[k]; p < p2; p++) {
            int i = ai[p];
            if (i < k) {
                while (flag[i] != k) {
                    if (parent[i] == -1) {
                        parent[i] = k;
                    }
                    lnz[i] = lnz[i] + 1;
                    flag[i] = k;
                    i = parent[i];
                }
            }
        }
    }
    int total = 0;
    for (int k = 0; k < n; k++) {
        lp[k] = total;
        total += lnz[k];
    }
    lp[n] = total;
    return total;
}

static int ldl_numeric(
    int n,
    const int *ap,
    const int *ai,
    const double *ax,
    const int *lp,
    const int *parent,
    int *lnz,
    int *li,
    double *lx,
    double *d,
    double *y,
    int *pattern,
    int *flag
) {
    for (int k = 0; k < n; k++) {
        y[k] = 0.0;
        int top = n;
        flag[k] = k;
        lnz[k] = 0;
        int p2 = ap[k + 1];
        for (int p = ap[k]; p < p2; p++) {
            int i = ai[p];
            if (i <= k) {
                y[i] = y[i] + ax[p];
                int len = 0;
                while (flag[i] != k) {
                    pattern[len] = i;
                    len++;
                    flag[i] = k;
                    i = parent[i];
                }
                while (len > 0) {
                    len--;
                    top--;
                    pattern[top] = pattern[len];
                }
            }
        }
        double d_k = y[k];
        y[k] = 0.0;
        for (int idx = top; idx < n; idx++) {
            int i = pattern[idx];
            double yi = y[i];
            y[i] = 0.0;
            int p_end = lp[i] + lnz[i];
            for (int p = lp[i]; p < p_end; p++) {
                y[li[p]] = y[li[p]] - lx[p] * yi;
            }
            double l_ki = yi / d[i];
            d_k = d_k - l_ki * yi;
            li[p_end] = k;
            lx[p_end] = l_ki;
            lnz[i] = lnz[i] + 1;
        }
        if (d_k <= 0.0) {
            return 0;
        }
        d[k] = d_k;
    }
    return 1;
}

static void ldl_solve(
    int n,
    const int *lp,
    const int *li,
    const double *lx,
    const double *d,
    const double *b,
    double *x
) {
    for (int i = 0; i < n; i++) {
        x[i] = b[i];
    }
    for (int j = 0; j < n; j++) {
        double xj = x[j];
        int p2 = lp[j + 1];
        for (int p = lp[j]; p < p2; p++) {
            x[li[p]] = x[li[p]] - lx[p] * xj;
        }
    }
    for (int j = 0; j < n; j++) {
        x[j] = x[j] / d[j];
    }
    for (int j = n - 1; j >= 0; j--) {
        double xj = x[j];
        int p2 = lp[j + 1];
        for (int p = lp[j]; p < p2; p++) {
            xj = xj - lx[p] * x[li[p]];
        }
        x[j] = xj;
    }
}

static void sym_csc_residual(
    int n,
    const int *ap,
    const int *ai,
    const double *ax,
    const double *x,
    const double *b,
    double *r,
    double *rel_res_out,
    double *x_norm_out
) {
    for (int i = 0; i < n; i++) {
        r[i] = 0.0 - b[i];
    }
    for (int j = 0; j < n; j++) {
        double xj = x[j];
        double acc = 0.0;
        int p2 = ap[j + 1];
        for (int p = ap[j]; p < p2; p++) {
            int i = ai[p];
            double v = ax[p];
            if (i < j) {
                r[i] = r[i] + v * xj;
                acc = acc + v * x[i];
            } else {
                acc = acc + v * xj;
            }
        }
        r[j] = r[j] + acc;
    }
    double r2 = 0.0;
    double b2 = 0.0;
    double x2 = 0.0;
    for (int i = 0; i < n; i++) {
        r2 = r2 + r[i] * r[i];
        b2 = b2 + b[i] * b[i];
        x2 = x2 + x[i] * x[i];
    }
    *rel_res_out = sqrt(r2) / sqrt(b2);
    *x_norm_out = sqrt(x2);
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int total_systems = scale * SYSTEMS_PER_SCALE;
    int total_solves = total_systems * RHS_PER_SYS;

    double *kx = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *ky = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *mass = (double *)calloc((size_t)GRID_N, sizeof(double));
    int *ap = (int *)calloc((size_t)(GRID_N + 1), sizeof(int));
    int *ai = (int *)calloc((size_t)NNZ_A, sizeof(int));
    double *ax = (double *)calloc((size_t)NNZ_A, sizeof(double));
    int *lp = (int *)calloc((size_t)(GRID_N + 1), sizeof(int));
    int *parent = (int *)calloc((size_t)GRID_N, sizeof(int));
    int *lnz = (int *)calloc((size_t)GRID_N, sizeof(int));
    int *flag = (int *)calloc((size_t)GRID_N, sizeof(int));
    int *pattern = (int *)calloc((size_t)GRID_N, sizeof(int));
    double *d = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *y = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *b = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *x = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *r = (double *)calloc((size_t)GRID_N, sizeof(double));

    uint64_t rng0 = rng_seed(0);
    assemble_poisson_csc(&rng0, kx, ky, mass, ap, ai, ax);
    int nnz_l = ldl_symbolic(GRID_N, ap, ai, lp, parent, lnz, flag);

    int *li = (int *)calloc((size_t)nnz_l, sizeof(int));
    double *lx = (double *)calloc((size_t)nnz_l, sizeof(double));

    double chol_trace_sum = 0.0;
    double xnorm_sum = 0.0;
    double max_rel_res = 0.0;
    int spd_ok = 1;
    uint64_t h = FNV64_OFFSET;

    for (int sys = 0; sys < total_systems; sys++) {
        uint64_t rng = rng_seed(sys);
        assemble_poisson_csc(&rng, kx, ky, mass, ap, ai, ax);
        int sym_nnz = ldl_symbolic(GRID_N, ap, ai, lp, parent, lnz, flag);
        if (sym_nnz != nnz_l) {
            spd_ok = 0;
        }
        int ok = ldl_numeric(GRID_N, ap, ai, ax, lp, parent, lnz, li, lx, d, y, pattern, flag);
        if (!ok) {
            spd_ok = 0;
        }
        double tr = 0.0;
        for (int i = 0; i < GRID_N; i++) {
            tr = tr + sqrt(d[i]);
        }
        chol_trace_sum = chol_trace_sum + tr;
        for (int i = 0; i < GRID_N; i += 16) {
            h = fnv64_f64(h, d[i]);
        }
        for (int s = 0; s < RHS_PER_SYS; s++) {
            for (int i = 0; i < GRID_N; i++) {
                b[i] = 2.0 * rng_unit(&rng) - 1.0;
            }
            ldl_solve(GRID_N, lp, li, lx, d, b, x);
            double rel_res = 0.0;
            double x_norm = 0.0;
            sym_csc_residual(GRID_N, ap, ai, ax, x, b, r, &rel_res, &x_norm);
            xnorm_sum = xnorm_sum + x_norm;
            max_rel_res = max_f64(max_rel_res, rel_res);
            for (int i = 0; i < GRID_N; i += 32) {
                h = fnv64_f64(h, x[i]);
            }
            h = fnv64_f64(h, x_norm);
        }
    }

    h = fnv64_f64(fnv64_f64(fnv64_f64(h, chol_trace_sum), xnorm_sum), max_rel_res);
    int pass = spd_ok && (max_rel_res < RES_TOL) ? 1 : 0;

    free(kx); free(ky); free(mass);
    free(ap); free(ai); free(ax);
    free(lp); free(parent); free(lnz); free(flag); free(pattern);
    free(d); free(y); free(b); free(x); free(r);
    free(li); free(lx);

    printf("linalg_sparse_cholesky scale=%d systems=%d n=%d nnz_a=%d nnz_l=%d solves=%d\n",
           scale, total_systems, GRID_N, NNZ_A, nnz_l, total_solves);
    printf("result chol_trace_e6=%lld xnorm_e9=%lld max_rel_res_e15=%lld spd_ok=%d fnv64=%016llx\n",
           (long long)quant_round(chol_trace_sum, 1.0e6),
           (long long)quant_round(xnorm_sum, 1.0e9),
           (long long)quant_round(max_rel_res, 1.0e15),
           pass,
           (unsigned long long)h);
    return pass ? 0 : 1;
}
