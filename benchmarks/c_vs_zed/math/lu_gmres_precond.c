/*
 * Deterministic Banded LU + Right-Preconditioned Restarted GMRES(20) Benchmark (C99).
 *
 * Solves 16 deterministic non-symmetric 512x512 linear systems A x = b using:
 *   1. Dense 512x512 non-symmetric matrix assembly (dominant banded core + nonlocal coupling).
 *   2. Banded LU factorization with partial pivoting (half-bandwidth B = 16, LAPACK layout).
 *   3. Right-preconditioned restarted GMRES(20) with Modified Gram-Schmidt Arnoldi and
 *      incremental Givens rotations to relative residual ||b - A x||_2 / ||b||_2 < 1e-8.
 *   4. Bit-exact IEEE-754 FNV-1a 64-bit digest matching Pure-Zed `lu_gmres_precond.zed`.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N = 512,
    N_SQ = N * N,
    BAND = 16,
    U_STRIDE = 3 * BAND + 1,
    GMRES_M = 20,
    MAX_RESTARTS = 25,
    N_SYSTEMS = 16
};

static const double REL_TOL = 1.0e-8;
static const double BREAKDOWN_TOL = 1.0e-15;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

typedef struct {
    int iters;
    double final_res;
    int converged;
} SolveResult;

static inline double abs_f64(double x) { return x < 0.0 ? -x : x; }
static inline int min_int(int a, int b) { return a < b ? a : b; }
static inline int max_int(int a, int b) { return a > b ? a : b; }
static inline U64 fnv64_init(void) { U64 h = { 3421674724U, 2216829733U }; return h; }

static inline U64 fnv64_byte(U64 h, uint32_t b) {
    uint64_t lo = (uint64_t)(h.lo ^ (b & 255U));
    uint64_t lo_prod = lo * 435ULL;
    uint64_t hi_prod = (uint64_t)h.hi * 435ULL + lo * 256ULL + (lo_prod >> 32);
    U64 out = { (uint32_t)(hi_prod & 0xffffffffULL), (uint32_t)(lo_prod & 0xffffffffULL) };
    return out;
}

static inline U64 fnv64_u32(U64 h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    return fnv64_byte(h, v >> 24);
}

static inline U64 fnv64_f64(U64 h, double x) {
    uint64_t bits = 0ULL;
    if (x != 0.0) { memcpy(&bits, &x, sizeof(bits)); }
    h = fnv64_u32(h, (uint32_t)(bits & 0xffffffffULL));
    return fnv64_u32(h, (uint32_t)(bits >> 32));
}

static void assemble_system(int sys_idx, double *a_mat, double *b_vec) {
    double skew = 0.35 + 0.04 * (double)(sys_idx % 5);
    double off_base = 1.35 + 0.15 * (double)(sys_idx % 4);
    for (int i = 0; i < N; ++i) {
        double xi = ((double)i - 255.5) * 0.00390625;
        double wi = (double)(((i * 11 + sys_idx * 19) % 23) - 11) * 0.04;
        b_vec[i] = 1.0 + 0.5 * xi - 0.25 * xi * xi + wi;
        int row_off = i * N;
        for (int j = 0; j < N; ++j) {
            int d = i - j;
            int ad = d < 0 ? -d : d;
            double val = 0.0;
            if (ad == 0) {
                val = 4.2 + 0.012 * (double)((i * 7 + sys_idx * 13) % 11);
            } else if (ad <= BAND) {
                double kf = (double)ad;
                double denom = kf * kf + 0.6;
                double pert = 0.06 * (double)(((i * 3 + j * 5 + sys_idx * 7) % 9) - 4);
                if (d > 0) {
                    val = (-1.15 - skew + pert) / denom;
                } else {
                    val = (-0.65 + 0.5 * skew + pert) / denom;
                }
            } else {
                double kf = (double)ad;
                double denom = 0.015 * kf * kf + 3.5;
                double sgn = j > i ? 1.0 : -1.0;
                double pert = 0.055 * (double)(((i * 5 + j * 11 + sys_idx * 17) % 13) - 6);
                val = (off_base * sgn + pert) / denom;
            }
            a_mat[row_off + j] = val;
        }
    }
}

static void banded_lu_factor(
    const double *a_mat, double *u_band, double *l_band, int *piv
) {
    for (int k = 0; k < N * U_STRIDE; ++k) { u_band[k] = 0.0; }
    for (int k = 0; k < N * BAND; ++k) { l_band[k] = 0.0; }
    for (int i = 0; i < N; ++i) {
        int j_lo = max_int(0, i - BAND);
        int j_hi = min_int(N - 1, i + BAND);
        int a_row = i * N;
        int u_row = i * U_STRIDE;
        for (int j = j_lo; j <= j_hi; ++j) {
            u_band[u_row + (j - i + BAND)] = a_mat[a_row + j];
        }
    }

    for (int k = 0; k < N; ++k) {
        int i_max = min_int(N - 1, k + BAND);
        int j_max = min_int(N - 1, k + 2 * BAND);
        int p = k;
        double best = abs_f64(u_band[k * U_STRIDE + BAND]);
        for (int i = k + 1; i <= i_max; ++i) {
            double cand = abs_f64(u_band[i * U_STRIDE + (k - i + BAND)]);
            if (cand > best) {
                best = cand;
                p = i;
            }
        }
        piv[k] = p;
        if (p != k) {
            int uk_off = k * U_STRIDE;
            int up_off = p * U_STRIDE;
            for (int j = k; j <= j_max; ++j) {
                int ik = uk_off + (j - k + BAND);
                int ip = up_off + (j - p + BAND);
                double tmp = u_band[ik];
                u_band[ik] = u_band[ip];
                u_band[ip] = tmp;
            }
        }
        double diag = u_band[k * U_STRIDE + BAND];
        if (abs_f64(diag) > BREAKDOWN_TOL) {
            double inv_diag = 1.0 / diag;
            int uk_off = k * U_STRIDE;
            int lk_off = k * BAND;
            for (int i = k + 1; i <= i_max; ++i) {
                int ui_off = i * U_STRIDE;
                double mult = u_band[ui_off + (k - i + BAND)] * inv_diag;
                l_band[lk_off + (i - k - 1)] = mult;
                u_band[ui_off + (k - i + BAND)] = 0.0;
                for (int j = k + 1; j <= j_max; ++j) {
                    int idx = ui_off + (j - i + BAND);
                    u_band[idx] = u_band[idx] - mult * u_band[uk_off + (j - k + BAND)];
                }
            }
        }
    }
}

static void banded_lu_solve(
    const double *u_band, const double *l_band, const int *piv,
    const double *rhs, int rhs_off, double *z
) {
    for (int i = 0; i < N; ++i) { z[i] = rhs[rhs_off + i]; }
    for (int k = 0; k < N; ++k) {
        int p = piv[k];
        if (p != k) {
            double tmp = z[k];
            z[k] = z[p];
            z[p] = tmp;
        }
        double zk = z[k];
        int i_max = min_int(N - 1, k + BAND);
        int lk_off = k * BAND;
        for (int i = k + 1; i <= i_max; ++i) {
            z[i] = z[i] - l_band[lk_off + (i - k - 1)] * zk;
        }
    }
    for (int k = N - 1; k >= 0; --k) {
        int j_max = min_int(N - 1, k + 2 * BAND);
        int uk_off = k * U_STRIDE;
        double sum = z[k];
        for (int j = k + 1; j <= j_max; ++j) {
            sum = sum - u_band[uk_off + (j - k + BAND)] * z[j];
        }
        z[k] = sum / u_band[uk_off + BAND];
    }
}

static void dense_matvec(const double *a_mat, const double *x, double *y) {
    for (int i = 0; i < N; ++i) {
        int row_off = i * N;
        double sum = 0.0;
        for (int j = 0; j < N; ++j) {
            sum = sum + a_mat[row_off + j] * x[j];
        }
        y[i] = sum;
    }
}

static double vec_norm2(const double *x) {
    double s = 0.0;
    for (int i = 0; i < N; ++i) { s = s + x[i] * x[i]; }
    return sqrt(s);
}

static double vec_dot_off(const double *a, const double *b, int b_off) {
    double s = 0.0;
    for (int i = 0; i < N; ++i) { s = s + a[i] * b[b_off + i]; }
    return s;
}

static SolveResult gmres_solve(
    const double *a_mat, const double *u_band, const double *l_band, const int *piv,
    const double *b, double *x, double *r, double *v, double *z, double *w,
    double *h_mat, double *cs, double *sn, double *g, double *y_ls
) {
    for (int i = 0; i < N; ++i) { x[i] = 0.0; }
    double b_norm = vec_norm2(b);
    double abs_tol = REL_TOL * b_norm;
    int total_iters = 0;
    int converged = 0;

    for (int restart = 0; restart < MAX_RESTARTS; ++restart) {
        dense_matvec(a_mat, x, w);
        for (int i = 0; i < N; ++i) { r[i] = b[i] - w[i]; }
        double beta = vec_norm2(r);
        if (beta <= abs_tol) { converged = 1; break; }
        double inv_beta = 1.0 / beta;
        for (int i = 0; i < N; ++i) { v[i] = r[i] * inv_beta; }
        g[0] = beta;
        for (int i = 1; i <= GMRES_M; ++i) { g[i] = 0.0; }

        int k_done = 0;
        for (int j = 0; j < GMRES_M; ++j) {
            total_iters = total_iters + 1;
            banded_lu_solve(u_band, l_band, piv, v, j * N, z);
            dense_matvec(a_mat, z, w);

            for (int i = 0; i <= j; ++i) {
                int v_off = i * N;
                double hij = vec_dot_off(w, v, v_off);
                h_mat[i * GMRES_M + j] = hij;
                for (int t = 0; t < N; ++t) { w[t] = w[t] - hij * v[v_off + t]; }
            }
            double h_sub = vec_norm2(w);
            h_mat[(j + 1) * GMRES_M + j] = h_sub;
            int v_next = (j + 1) * N;
            double inv_h = h_sub > BREAKDOWN_TOL ? (1.0 / h_sub) : 0.0;
            for (int t = 0; t < N; ++t) { v[v_next + t] = w[t] * inv_h; }

            for (int i = 0; i < j; ++i) {
                double h0 = h_mat[i * GMRES_M + j];
                double h1 = h_mat[(i + 1) * GMRES_M + j];
                h_mat[i * GMRES_M + j] = cs[i] * h0 + sn[i] * h1;
                h_mat[(i + 1) * GMRES_M + j] = -sn[i] * h0 + cs[i] * h1;
            }
            double a_diag = h_mat[j * GMRES_M + j];
            double b_sub = h_mat[(j + 1) * GMRES_M + j];
            double denom = sqrt(a_diag * a_diag + b_sub * b_sub);
            cs[j] = denom == 0.0 ? 1.0 : a_diag / denom;
            sn[j] = denom == 0.0 ? 0.0 : b_sub / denom;
            h_mat[j * GMRES_M + j] = cs[j] * a_diag + sn[j] * b_sub;
            h_mat[(j + 1) * GMRES_M + j] = 0.0;
            g[j + 1] = -sn[j] * g[j];
            g[j] = cs[j] * g[j];

            k_done = j + 1;
            if (abs_f64(g[j + 1]) <= abs_tol) { converged = 1; break; }
        }

        for (int i = k_done - 1; i >= 0; --i) {
            double sum = g[i];
            for (int col = i + 1; col < k_done; ++col) {
                sum = sum - h_mat[i * GMRES_M + col] * y_ls[col];
            }
            y_ls[i] = sum / h_mat[i * GMRES_M + i];
        }
        for (int t = 0; t < N; ++t) { w[t] = 0.0; }
        for (int i = 0; i < k_done; ++i) {
            double yi = y_ls[i];
            int v_off = i * N;
            for (int t = 0; t < N; ++t) { w[t] = w[t] + yi * v[v_off + t]; }
        }
        banded_lu_solve(u_band, l_band, piv, w, 0, z);
        for (int t = 0; t < N; ++t) { x[t] = x[t] + z[t]; }
        if (converged) { break; }
    }

    dense_matvec(a_mat, x, w);
    for (int i = 0; i < N; ++i) { r[i] = b[i] - w[i]; }
    double final_rel = vec_norm2(r) / b_norm;
    SolveResult sr = { total_iters, final_rel, final_rel < REL_TOL ? 1 : 0 };
    return sr;
}

int main(void) {
    double *a_mat = (double *)calloc((size_t)N_SQ, sizeof(double));
    double *u_band = (double *)calloc((size_t)(N * U_STRIDE), sizeof(double));
    double *l_band = (double *)calloc((size_t)(N * BAND), sizeof(double));
    int *piv = (int *)calloc((size_t)N, sizeof(int));
    double *b = (double *)calloc((size_t)N, sizeof(double));
    double *x = (double *)calloc((size_t)N, sizeof(double));
    double *r = (double *)calloc((size_t)N, sizeof(double));
    double *v = (double *)calloc((size_t)((GMRES_M + 1) * N), sizeof(double));
    double *z = (double *)calloc((size_t)N, sizeof(double));
    double *w = (double *)calloc((size_t)N, sizeof(double));
    double h_mat[(GMRES_M + 1) * GMRES_M];
    double cs[GMRES_M], sn[GMRES_M], g[GMRES_M + 1], y_ls[GMRES_M];

    int total_iters = 0;
    int all_conv = 1;
    double sum_res = 0.0;
    U64 h = fnv64_init();

    for (int s = 0; s < N_SYSTEMS; ++s) {
        assemble_system(s, a_mat, b);
        banded_lu_factor(a_mat, u_band, l_band, piv);
        SolveResult sr = gmres_solve(
            a_mat, u_band, l_band, piv, b, x, r, v, z, w, h_mat, cs, sn, g, y_ls
        );
        total_iters = total_iters + sr.iters;
        sum_res = sum_res + sr.final_res;
        if (!sr.converged) { all_conv = 0; }
        for (int i = 0; i < N; i += 8) { h = fnv64_f64(h, x[i]); }
    }

    int64_t residual_e9 = (int64_t)(sum_res * 1.0e9 + 0.5);
    h = fnv64_u32(h, (uint32_t)total_iters);
    h = fnv64_u32(h, (uint32_t)residual_e9);

    printf(
        "lu_gmres_precond systems=%d n=%d band=%d restart=%d "
        "total_iters=%d residual_e9=%lld fnv64=%08x%08x\n",
        N_SYSTEMS, N, BAND, GMRES_M, total_iters, (long long)residual_e9,
        (unsigned)h.hi, (unsigned)h.lo
    );

    free(a_mat); free(u_band); free(l_band); free(piv);
    free(b); free(x); free(r); free(v); free(z); free(w);
    return all_conv ? 0 : 1;
}
