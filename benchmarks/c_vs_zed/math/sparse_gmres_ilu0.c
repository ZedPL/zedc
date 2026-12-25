/*
 * Deterministic CSR Sparse GMRES(20) with ILU(0) Preconditioner Benchmark (C99 Reference).
 *
 * Solves `scale * BASE_SYSTEMS` deterministic 2D convection-diffusion-reaction PDEs on a
 * 64x64 interior grid (n = 4096, 5-point stencil, nnz = 20224) using:
 *   1. Sorted Compressed Sparse Row (CSR) assembly with spatially varying diffusion,
 *      swirling upwind convection, and reaction stabilization (nonsymmetric M-matrix).
 *   2. In-place CSR ILU(0) incomplete LU factorization preserving exact sparsity pattern.
 *   3. Right-preconditioned restarted GMRES(20) with Modified Gram-Schmidt Arnoldi and
 *      incremental Givens rotations to relative residual ||b - A x||_2 / ||b||_2 < 1e-10.
 *   4. Bit-exact IEEE-754 FNV-1a 64-bit digest over solutions, iterations, and residuals
 *      matching Pure-Zed `sparse_gmres_ilu0.zed` byte-for-byte.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    GRID_NX = 64,
    GRID_NY = 64,
    GRID_N = GRID_NX * GRID_NY,
    NNZ_A = 5 * GRID_N - 2 * GRID_NX - 2 * GRID_NY,
    GMRES_M = 20,
    MAX_RESTARTS = 40,
    BASE_SYSTEMS = 4
};

static const double REL_TOL = 1.0e-10;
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
static inline double max_f64(double a, double b) { return a > b ? a : b; }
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

static void fmt_sci(double x, char *buf, size_t cap) {
    if (x == 0.0) { snprintf(buf, cap, "0.000000e+00"); return; }
    int neg = x < 0.0;
    double m = neg ? -x : x;
    int exp10 = 0;
    while (m >= 10.0 && exp10 < 308) { m = m * 0.1; exp10 = exp10 + 1; }
    while (m < 1.0 && exp10 > -308) { m = m * 10.0; exp10 = exp10 - 1; }
    int64_t digits = (int64_t)(m * 1000000.0 + 0.5);
    if (digits >= 10000000LL) { digits = digits / 10LL; exp10 = exp10 + 1; }
    int64_t d0 = digits / 1000000LL;
    int64_t frac = digits % 1000000LL;
    char esign = exp10 < 0 ? '-' : '+';
    int aexp = exp10 < 0 ? -exp10 : exp10;
    snprintf(buf, cap, "%s%lld.%06llde%c%02d", neg ? "-" : "", (long long)d0, (long long)frac, esign, aexp);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) { return def_val; }
    int acc = 0;
    for (const char *p = s; *p; ++p) {
        if (*p < '0' || *p > '9' || acc > 100000) { return def_val; }
        acc = acc * 10 + (*p - '0');
    }
    return acc > 0 ? acc : def_val;
}

static void assemble_conv_diff_csr(
    int sys_idx, int *row_ptr, int *col_idx, int *diag_idx, double *a_val, double *b_vec
) {
    double c_scale = 1.6 + 0.15 * (double)(sys_idx % 5);
    double drift_x = 0.25 * (double)((sys_idx % 3) - 1);
    double drift_y = 0.20 * (double)(((sys_idx + 1) % 3) - 1);
    int pos = 0;
    row_ptr[0] = 0;

    for (int iy = 0; iy < GRID_NY; ++iy) {
        double yn = ((double)iy - 31.5) * 0.03125;
        for (int ix = 0; ix < GRID_NX; ++ix) {
            double xn = ((double)ix - 31.5) * 0.03125;
            int r = iy * GRID_NX + ix;
            double dx = 1.0 + 0.025 * (double)(((ix + iy + sys_idx * 3) % 7) - 3);
            double dy = 1.0 + 0.025 * (double)(((ix * 2 + iy + sys_idx * 5) % 7) - 3);
            double vx = c_scale * yn + drift_x;
            double vy = -c_scale * xn + drift_y;
            double sig = 0.015 + 0.002 * (double)((sys_idx * 5 + ix + iy) % 5);

            double c_south = -dy;
            double c_west = -dx;
            double c_diag = 2.0 * dx + 2.0 * dy + sig;
            double c_east = -dx;
            double c_north = -dy;
            if (vx >= 0.0) { c_diag = c_diag + vx; c_west = c_west - vx; }
            else { c_diag = c_diag - vx; c_east = c_east + vx; }
            if (vy >= 0.0) { c_diag = c_diag + vy; c_south = c_south - vy; }
            else { c_diag = c_diag - vy; c_north = c_north + vy; }

            if (iy > 0) { col_idx[pos] = r - GRID_NX; a_val[pos] = c_south; pos = pos + 1; }
            if (ix > 0) { col_idx[pos] = r - 1; a_val[pos] = c_west; pos = pos + 1; }
            diag_idx[r] = pos;
            col_idx[pos] = r;
            a_val[pos] = c_diag;
            pos = pos + 1;
            if (ix + 1 < GRID_NX) { col_idx[pos] = r + 1; a_val[pos] = c_east; pos = pos + 1; }
            if (iy + 1 < GRID_NY) { col_idx[pos] = r + GRID_NX; a_val[pos] = c_north; pos = pos + 1; }
            row_ptr[r + 1] = pos;

            double wave = (double)(((ix * 7 + iy * 13 + sys_idx * 17) % 19) - 9) * 0.05;
            b_vec[r] = 1.0 + 0.4 * xn - 0.3 * yn + wave;
        }
    }
}

static void ilu0_factor(
    int n, const int *row_ptr, const int *col_idx, const int *diag_idx, const double *a_val, double *lu_val
) {
    for (int k = 0; k < NNZ_A; ++k) { lu_val[k] = a_val[k]; }
    for (int i = 0; i < n; ++i) {
        int rs = row_ptr[i], di = diag_idx[i], re = row_ptr[i + 1];
        for (int p = rs; p < di; ++p) {
            int k = col_idx[p], dk = diag_idx[k], ke = row_ptr[k + 1];
            double lik = lu_val[p] / lu_val[dk];
            lu_val[p] = lik;
            for (int q = dk + 1; q < ke; ++q) {
                int cq = col_idx[q];
                double ukq = lu_val[q];
                for (int r = p + 1; r < re; ++r) {
                    if (col_idx[r] == cq) {
                        lu_val[r] = lu_val[r] - lik * ukq;
                        break;
                    }
                }
            }
        }
    }
}

static void ilu0_solve(
    int n, const int *row_ptr, const int *col_idx, const int *diag_idx,
    const double *lu_val, const double *rhs, int rhs_off, double *z
) {
    for (int i = 0; i < n; ++i) {
        double sum = rhs[rhs_off + i];
        int rs = row_ptr[i], di = diag_idx[i];
        for (int p = rs; p < di; ++p) { sum = sum - lu_val[p] * z[col_idx[p]]; }
        z[i] = sum;
    }
    for (int i = n - 1; i >= 0; --i) {
        double sum = z[i];
        int di = diag_idx[i], re = row_ptr[i + 1];
        for (int p = di + 1; p < re; ++p) { sum = sum - lu_val[p] * z[col_idx[p]]; }
        z[i] = sum / lu_val[di];
    }
}

static void csr_matvec(
    int n, const int *row_ptr, const int *col_idx, const double *a_val, const double *x, double *y
) {
    for (int i = 0; i < n; ++i) {
        double sum = 0.0;
        int rs = row_ptr[i], re = row_ptr[i + 1];
        for (int p = rs; p < re; ++p) { sum = sum + a_val[p] * x[col_idx[p]]; }
        y[i] = sum;
    }
}

static double vec_norm2(const double *x, int n) {
    double s = 0.0;
    for (int i = 0; i < n; ++i) { s = s + x[i] * x[i]; }
    return sqrt(s);
}

static double vec_dot_off(const double *a, const double *b, int b_off, int n) {
    double s = 0.0;
    for (int i = 0; i < n; ++i) { s = s + a[i] * b[b_off + i]; }
    return s;
}

static SolveResult gmres_ilu0_solve(
    int n, const int *row_ptr, const int *col_idx, const int *diag_idx,
    const double *a_val, const double *lu_val, const double *b,
    double *x, double *r, double *v, double *z, double *w,
    double *h_mat, double *cs, double *sn, double *g, double *y_ls
) {
    for (int i = 0; i < n; ++i) { x[i] = 0.0; }
    double b_norm = vec_norm2(b, n);
    double abs_tol = REL_TOL * b_norm;
    int total_iters = 0;
    int converged = 0;

    for (int restart = 0; restart < MAX_RESTARTS; ++restart) {
        csr_matvec(n, row_ptr, col_idx, a_val, x, w);
        for (int i = 0; i < n; ++i) { r[i] = b[i] - w[i]; }
        double beta = vec_norm2(r, n);
        if (beta <= abs_tol) { converged = 1; break; }
        double inv_beta = 1.0 / beta;
        for (int i = 0; i < n; ++i) { v[i] = r[i] * inv_beta; }
        g[0] = beta;
        for (int i = 1; i <= GMRES_M; ++i) { g[i] = 0.0; }

        int k_done = 0;
        for (int j = 0; j < GMRES_M; ++j) {
            total_iters = total_iters + 1;
            ilu0_solve(n, row_ptr, col_idx, diag_idx, lu_val, v, j * n, z);
            csr_matvec(n, row_ptr, col_idx, a_val, z, w);

            for (int i = 0; i <= j; ++i) {
                int v_off = i * n;
                double hij = vec_dot_off(w, v, v_off, n);
                h_mat[i * GMRES_M + j] = hij;
                for (int t = 0; t < n; ++t) { w[t] = w[t] - hij * v[v_off + t]; }
            }
            double h_sub = vec_norm2(w, n);
            h_mat[(j + 1) * GMRES_M + j] = h_sub;
            int v_next = (j + 1) * n;
            double inv_h = h_sub > BREAKDOWN_TOL ? (1.0 / h_sub) : 0.0;
            for (int t = 0; t < n; ++t) { v[v_next + t] = w[t] * inv_h; }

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
        for (int t = 0; t < n; ++t) { w[t] = 0.0; }
        for (int i = 0; i < k_done; ++i) {
            double yi = y_ls[i];
            int v_off = i * n;
            for (int t = 0; t < n; ++t) { w[t] = w[t] + yi * v[v_off + t]; }
        }
        ilu0_solve(n, row_ptr, col_idx, diag_idx, lu_val, w, 0, z);
        for (int t = 0; t < n; ++t) { x[t] = x[t] + z[t]; }
        if (converged) { break; }
    }

    csr_matvec(n, row_ptr, col_idx, a_val, x, w);
    for (int i = 0; i < n; ++i) { r[i] = b[i] - w[i]; }
    double final_rel = vec_norm2(r, n) / b_norm;
    SolveResult sr = { total_iters, final_rel, final_rel < REL_TOL ? 1 : 0 };
    return sr;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int total_systems = BASE_SYSTEMS * scale;

    int *row_ptr = (int *)calloc((size_t)(GRID_N + 1), sizeof(int));
    int *col_idx = (int *)calloc((size_t)NNZ_A, sizeof(int));
    int *diag_idx = (int *)calloc((size_t)GRID_N, sizeof(int));
    double *a_val = (double *)calloc((size_t)NNZ_A, sizeof(double));
    double *lu_val = (double *)calloc((size_t)NNZ_A, sizeof(double));
    double *b = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *x = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *r = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *v = (double *)calloc((size_t)((GMRES_M + 1) * GRID_N), sizeof(double));
    double *z = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *w = (double *)calloc((size_t)GRID_N, sizeof(double));
    double h_mat[(GMRES_M + 1) * GMRES_M];
    double cs[GMRES_M], sn[GMRES_M], g[GMRES_M + 1], y_ls[GMRES_M];

    int total_iters = 0, last_iters = 0, all_conv = 1;
    double last_res = 0.0, max_res = 0.0;
    U64 h_sol = fnv64_init();

    for (int s = 0; s < total_systems; ++s) {
        assemble_conv_diff_csr(s, row_ptr, col_idx, diag_idx, a_val, b);
        ilu0_factor(GRID_N, row_ptr, col_idx, diag_idx, a_val, lu_val);
        SolveResult sr = gmres_ilu0_solve(
            GRID_N, row_ptr, col_idx, diag_idx, a_val, lu_val, b,
            x, r, v, z, w, h_mat, cs, sn, g, y_ls
        );
        total_iters = total_iters + sr.iters;
        last_iters = sr.iters;
        last_res = sr.final_res;
        max_res = max_f64(max_res, sr.final_res);
        if (!sr.converged) { all_conv = 0; }
        for (int i = 0; i < GRID_N; i += 16) { h_sol = fnv64_f64(h_sol, x[i]); }
    }

    U64 h_all = fnv64_u32(fnv64_u32(fnv64_init(), h_sol.lo), h_sol.hi);
    h_all = fnv64_u32(h_all, (uint32_t)total_iters);
    h_all = fnv64_f64(h_all, last_res);
    h_all = fnv64_f64(h_all, max_res);

    char last_res_s[32], max_res_s[32];
    fmt_sci(last_res, last_res_s, sizeof(last_res_s));
    fmt_sci(max_res, max_res_s, sizeof(max_res_s));

    printf(
        "bench=sparse_gmres_ilu0 scale=%d systems=%d grid=%dx%d n=%d nnz=%d restart=%d\n"
        "metrics total_iters=%d last_iters=%d final_res=%s max_res=%s converged=%d\n"
        "digest sol_fnv64=%08x%08x all_fnv64=%08x%08x\n",
        scale, total_systems, GRID_NX, GRID_NY, GRID_N, NNZ_A, GMRES_M,
        total_iters, last_iters, last_res_s, max_res_s, all_conv,
        h_sol.hi, h_sol.lo, h_all.hi, h_all.lo
    );

    free(row_ptr); free(col_idx); free(diag_idx); free(a_val); free(lu_val);
    free(b); free(x); free(r); free(v); free(z); free(w);
    return all_conv ? 0 : 1;
}
