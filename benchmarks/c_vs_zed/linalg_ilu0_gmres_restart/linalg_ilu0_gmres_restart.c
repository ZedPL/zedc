/*
 * Sparse CSR ILU(0) Preconditioner Factorization + Restarted GMRES(20) Krylov Linear Solver
 * Benchmark (C99 Reference).
 *
 * Solves `8 * scale` deterministic non-symmetric 2D convection-diffusion-reaction PDE systems
 * on a 32x32 grid (N = 1024, 9-point CSR stencil, NNZ = 8836), each with 2 right-hand sides:
 *   1. Deterministic split-32 xorshift64 field & 9-point CSR assembly
 *   2. In-place IKJ sparse CSR ILU(0) incomplete LU factorization
 *   3. Right-preconditioned restarted GMRES(20) with Modified Gram-Schmidt & Givens rotations
 *   4. Exact unpreconditioned CSR residual verification and bit-exact IEEE-754 64-bit FNV-1a
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_NX 32
#define GRID_NY 32
#define GRID_N 1024
#define NNZ_A 8836
#define SYSTEMS_PER_SCALE 8
#define RHS_PER_SYS 2
#define GMRES_M 20
#define MAX_RESTARTS 6
#define RES_TOL 1.0e-10
#define INV_2_30 9.31322574615478515625e-10
#define FNV64_OFFSET 14695981039346656037ULL
#define FNV64_PRIME 1099511628211ULL

static inline uint64_t xorshift64_step(uint64_t x) {
    x ^= (x << 13);
    x ^= (x >> 7);
    x ^= (x << 17);
    return x;
}

static inline uint64_t rng_seed(int sys_idx) {
    uint64_t hi = 2654435769ULL;
    uint64_t lo = (2135587861ULL ^ (uint64_t)(sys_idx + 1)) & 0xFFFFFFFFULL;
    uint64_t s = (hi << 32) | lo;
    s = xorshift64_step(s);
    s = xorshift64_step(s);
    s = xorshift64_step(s);
    return s;
}

static inline double rng_unit(uint64_t *rng) {
    *rng = xorshift64_step(*rng);
    return (double)(*rng & 0x3FFFFFFFULL) * INV_2_30;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFU);
        h *= FNV64_PRIME;
    }
    return h;
}

static inline uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
}

static inline int64_t quant_round(double x, double sc) {
    double v = x * sc;
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline double abs_f64(double x) {
    return x < 0.0 ? -x : x;
}

static inline double max_f64(double a, double b) {
    return a > b ? a : b;
}

static void assemble_convdiff_csr(
    uint64_t *rng,
    int *row_ptr,
    int *col_idx,
    int *diag_ptr,
    double *val
) {
    int p = 0;
    row_ptr[0] = 0;
    for (int iy = 0; iy < GRID_NY; iy++) {
        double fy = ((double)iy + 0.5) / (double)GRID_NY;
        for (int ix = 0; ix < GRID_NX; ix++) {
            double fx = ((double)ix + 0.5) / (double)GRID_NX;
            int row = iy * GRID_NX + ix;

            double u1 = rng_unit(rng);
            double u2 = rng_unit(rng);
            double u3 = rng_unit(rng);
            double u4 = rng_unit(rng);
            double u5 = rng_unit(rng);
            double u6 = rng_unit(rng);

            double kx = 0.35 + 0.85 * u1;
            double ky = 0.35 + 0.85 * u2;
            double kxy = 0.08 * (2.0 * u3 - 1.0);
            double vx = 8.5 * (fy - 0.5) + 1.4 * (2.0 * u4 - 1.0);
            double vy = -8.5 * (fx - 0.5) + 1.4 * (2.0 * u5 - 1.0);
            double sig = 0.015 + 0.025 * u6;

            double vx_pos = vx > 0.0 ? vx : 0.0;
            double vx_neg = vx < 0.0 ? -vx : 0.0;
            double vy_pos = vy > 0.0 ? vy : 0.0;
            double vy_neg = vy < 0.0 ? -vy : 0.0;

            double d_diag = 2.0 * kx + 2.0 * ky + 0.24 * (kx + ky) + vx_pos + vx_neg + vy_pos + vy_neg + sig;

            if (iy > 0) {
                if (ix > 0) {
                    col_idx[p] = row - GRID_NX - 1;
                    val[p] = -0.12 * kx + kxy;
                    p++;
                }
                col_idx[p] = row - GRID_NX;
                val[p] = -ky - vy_pos;
                p++;
                if (ix + 1 < GRID_NX) {
                    col_idx[p] = row - GRID_NX + 1;
                    val[p] = -0.12 * ky - kxy;
                    p++;
                }
            }
            if (ix > 0) {
                col_idx[p] = row - 1;
                val[p] = -kx - vx_pos;
                p++;
            }

            diag_ptr[row] = p;
            col_idx[p] = row;
            val[p] = d_diag;
            p++;

            if (ix + 1 < GRID_NX) {
                col_idx[p] = row + 1;
                val[p] = -kx - vx_neg;
                p++;
            }
            if (iy + 1 < GRID_NY) {
                if (ix > 0) {
                    col_idx[p] = row + GRID_NX - 1;
                    val[p] = -0.12 * ky - kxy;
                    p++;
                }
                col_idx[p] = row + GRID_NX;
                val[p] = -ky - vy_neg;
                p++;
                if (ix + 1 < GRID_NX) {
                    col_idx[p] = row + GRID_NX + 1;
                    val[p] = -0.12 * kx + kxy;
                    p++;
                }
            }
            row_ptr[row + 1] = p;
        }
    }
}

static int ilu0_factor(
    int n,
    const int *row_ptr,
    const int *col_idx,
    const int *diag_ptr,
    const double *val,
    double *lu,
    int *iw
) {
    int nnz = row_ptr[n];
    for (int p = 0; p < nnz; p++) {
        lu[p] = val[p];
    }
    for (int i = 0; i < n; i++) {
        iw[i] = -1;
    }

    int ok = 1;
    for (int i = 0; i < n; i++) {
        int rs = row_ptr[i];
        int re = row_ptr[i + 1];
        int dp = diag_ptr[i];
        for (int p = rs; p < re; p++) {
            iw[col_idx[p]] = p;
        }
        for (int p = rs; p < dp; p++) {
            int k = col_idx[p];
            int k_dp = diag_ptr[k];
            double piv = lu[k_dp];
            if (abs_f64(piv) < 1.0e-15) {
                ok = 0;
                continue;
            }
            double lik = lu[p] / piv;
            lu[p] = lik;
            int k_re = row_ptr[k + 1];
            for (int q = k_dp + 1; q < k_re; q++) {
                int pos = iw[col_idx[q]];
                if (pos >= 0) {
                    lu[pos] = lu[pos] - lik * lu[q];
                }
            }
        }
        if (abs_f64(lu[dp]) < 1.0e-15) {
            ok = 0;
        }
        for (int p = rs; p < re; p++) {
            iw[col_idx[p]] = -1;
        }
    }
    return ok;
}

static void ilu0_solve(
    int n,
    const int *row_ptr,
    const int *col_idx,
    const int *diag_ptr,
    const double *lu,
    const double *rhs,
    double *out
) {
    for (int i = 0; i < n; i++) {
        double s = rhs[i];
        int rs = row_ptr[i];
        int dp = diag_ptr[i];
        for (int p = rs; p < dp; p++) {
            s = s - lu[p] * out[col_idx[p]];
        }
        out[i] = s;
    }
    for (int i = n - 1; i >= 0; i--) {
        double s = out[i];
        int dp = diag_ptr[i];
        int re = row_ptr[i + 1];
        for (int p = dp + 1; p < re; p++) {
            s = s - lu[p] * out[col_idx[p]];
        }
        out[i] = s / lu[dp];
    }
}

static void csr_matvec(
    int n,
    const int *row_ptr,
    const int *col_idx,
    const double *val,
    const double *x,
    double *y
) {
    for (int i = 0; i < n; i++) {
        double s = 0.0;
        int rs = row_ptr[i];
        int re = row_ptr[i + 1];
        for (int p = rs; p < re; p++) {
            s = s + val[p] * x[col_idx[p]];
        }
        y[i] = s;
    }
}

static double vec_dot(int n, const double *a, const double *b) {
    double s = 0.0;
    for (int i = 0; i < n; i++) {
        s = s + a[i] * b[i];
    }
    return s;
}

static double vec_norm(int n, const double *a) {
    return sqrt(vec_dot(n, a, a));
}

typedef struct {
    int iters;
    int restarts;
    int converged;
    double rel_res;
    double x_norm;
} GmresStats;

static GmresStats gmres_restart_solve(
    int n,
    const int *row_ptr,
    const int *col_idx,
    const int *diag_ptr,
    const double *val,
    const double *lu,
    const double *b,
    double *x,
    double *r,
    double *z,
    double *w,
    double *v_basis,
    double *h_mat,
    double *cs,
    double *sn,
    double *g_vec,
    double *y_vec
) {
    for (int i = 0; i < n; i++) {
        x[i] = 0.0;
    }
    double b_norm = vec_norm(n, b);
    double tol_abs = RES_TOL * b_norm;
    int total_iters = 0;
    int restarts_used = 0;
    int converged = 0;

    for (int cycle = 0; cycle < MAX_RESTARTS && !converged; cycle++) {
        csr_matvec(n, row_ptr, col_idx, val, x, w);
        for (int i = 0; i < n; i++) {
            r[i] = b[i] - w[i];
        }
        double beta = vec_norm(n, r);
        if (beta <= tol_abs) {
            converged = 1;
            break;
        }
        restarts_used = cycle + 1;

        double inv_beta = 1.0 / beta;
        for (int i = 0; i < n; i++) {
            v_basis[i] = r[i] * inv_beta;
        }
        for (int k = 0; k <= GMRES_M; k++) {
            g_vec[k] = 0.0;
        }
        g_vec[0] = beta;

        int k_used = 0;
        for (int j = 0; j < GMRES_M; j++) {
            const double *vj = v_basis + j * n;
            ilu0_solve(n, row_ptr, col_idx, diag_ptr, lu, vj, z);
            csr_matvec(n, row_ptr, col_idx, val, z, w);

            for (int k = 0; k <= j; k++) {
                const double *vk = v_basis + k * n;
                double hkj = vec_dot(n, w, vk);
                h_mat[k * GMRES_M + j] = hkj;
                for (int i = 0; i < n; i++) {
                    w[i] = w[i] - hkj * vk[i];
                }
            }

            double h_next = vec_norm(n, w);
            h_mat[(j + 1) * GMRES_M + j] = h_next;
            if (h_next > 1.0e-14) {
                double inv_h = 1.0 / h_next;
                double *vnext = v_basis + (j + 1) * n;
                for (int i = 0; i < n; i++) {
                    vnext[i] = w[i] * inv_h;
                }
            }

            for (int k = 0; k < j; k++) {
                double t0 = cs[k] * h_mat[k * GMRES_M + j] + sn[k] * h_mat[(k + 1) * GMRES_M + j];
                double t1 = -sn[k] * h_mat[k * GMRES_M + j] + cs[k] * h_mat[(k + 1) * GMRES_M + j];
                h_mat[k * GMRES_M + j] = t0;
                h_mat[(k + 1) * GMRES_M + j] = t1;
            }

            double hjj = h_mat[j * GMRES_M + j];
            double r_hyp = sqrt(hjj * hjj + h_next * h_next);
            if (r_hyp > 1.0e-30) {
                cs[j] = hjj / r_hyp;
                sn[j] = h_next / r_hyp;
            } else {
                cs[j] = 1.0;
                sn[j] = 0.0;
            }
            h_mat[j * GMRES_M + j] = r_hyp;
            h_mat[(j + 1) * GMRES_M + j] = 0.0;

            double g_next = -sn[j] * g_vec[j];
            g_vec[j] = cs[j] * g_vec[j];
            g_vec[j + 1] = g_next;

            total_iters++;
            k_used = j + 1;
            if (abs_f64(g_next) <= tol_abs) {
                converged = 1;
                break;
            }
        }

        for (int k = k_used - 1; k >= 0; k--) {
            double s = g_vec[k];
            for (int j = k + 1; j < k_used; j++) {
                s = s - h_mat[k * GMRES_M + j] * y_vec[j];
            }
            y_vec[k] = s / h_mat[k * GMRES_M + k];
        }

        for (int i = 0; i < n; i++) {
            r[i] = 0.0;
        }
        for (int k = 0; k < k_used; k++) {
            double yk = y_vec[k];
            const double *vk = v_basis + k * n;
            for (int i = 0; i < n; i++) {
                r[i] = r[i] + yk * vk[i];
            }
        }
        ilu0_solve(n, row_ptr, col_idx, diag_ptr, lu, r, z);
        for (int i = 0; i < n; i++) {
            x[i] = x[i] + z[i];
        }
    }

    csr_matvec(n, row_ptr, col_idx, val, x, w);
    for (int i = 0; i < n; i++) {
        r[i] = b[i] - w[i];
    }
    double rel_res = vec_norm(n, r) / b_norm;
    double x_norm = vec_norm(n, x);

    GmresStats st;
    st.iters = total_iters;
    st.restarts = restarts_used;
    st.converged = converged && (rel_res < RES_TOL);
    st.rel_res = rel_res;
    st.x_norm = x_norm;
    return st;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) {
            scale = (int)v;
        }
    }

    int total_systems = SYSTEMS_PER_SCALE * scale;
    int total_solves = total_systems * RHS_PER_SYS;

    int *row_ptr = (int *)calloc((size_t)(GRID_N + 1), sizeof(int));
    int *col_idx = (int *)calloc((size_t)NNZ_A, sizeof(int));
    int *diag_ptr = (int *)calloc((size_t)GRID_N, sizeof(int));
    int *iw = (int *)calloc((size_t)GRID_N, sizeof(int));
    double *val = (double *)calloc((size_t)NNZ_A, sizeof(double));
    double *lu = (double *)calloc((size_t)NNZ_A, sizeof(double));
    double *b = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *x = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *r = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *z = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *w = (double *)calloc((size_t)GRID_N, sizeof(double));
    double *v_basis = (double *)calloc((size_t)((GMRES_M + 1) * GRID_N), sizeof(double));
    double *h_mat = (double *)calloc((size_t)((GMRES_M + 1) * GMRES_M), sizeof(double));
    double *cs = (double *)calloc((size_t)GMRES_M, sizeof(double));
    double *sn = (double *)calloc((size_t)GMRES_M, sizeof(double));
    double *g_vec = (double *)calloc((size_t)(GMRES_M + 1), sizeof(double));
    double *y_vec = (double *)calloc((size_t)GMRES_M, sizeof(double));

    double diag_sum = 0.0;
    double xnorm_sum = 0.0;
    double max_rel_res = 0.0;
    int total_iters = 0;
    int total_restarts = 0;
    int all_ok = 1;
    uint64_t h = FNV64_OFFSET;

    for (int sys = 0; sys < total_systems; sys++) {
        uint64_t rng = rng_seed(sys);
        assemble_convdiff_csr(&rng, row_ptr, col_idx, diag_ptr, val);
        int ok = ilu0_factor(GRID_N, row_ptr, col_idx, diag_ptr, val, lu, iw);
        if (!ok) {
            all_ok = 0;
        }
        double ds = 0.0;
        for (int i = 0; i < GRID_N; i++) {
            ds = ds + lu[diag_ptr[i]];
        }
        diag_sum = diag_sum + ds;
        for (int i = 0; i < GRID_N; i += 16) {
            h = fnv64_f64(h, lu[diag_ptr[i]]);
        }

        for (int s = 0; s < RHS_PER_SYS; s++) {
            for (int i = 0; i < GRID_N; i++) {
                b[i] = 2.0 * rng_unit(&rng) - 1.0;
            }
            GmresStats gs = gmres_restart_solve(
                GRID_N, row_ptr, col_idx, diag_ptr, val, lu, b, x, r, z, w,
                v_basis, h_mat, cs, sn, g_vec, y_vec
            );
            total_iters += gs.iters;
            total_restarts += gs.restarts;
            if (!gs.converged) {
                all_ok = 0;
            }
            xnorm_sum = xnorm_sum + gs.x_norm;
            max_rel_res = max_f64(max_rel_res, gs.rel_res);
            for (int i = 0; i < GRID_N; i += 32) {
                h = fnv64_f64(h, x[i]);
            }
            h = fnv64_u32(h, (uint32_t)gs.iters);
            h = fnv64_f64(h, gs.x_norm);
        }
    }

    h = fnv64_f64(fnv64_f64(fnv64_f64(h, diag_sum), xnorm_sum), max_rel_res);
    int pass = all_ok && (max_rel_res < RES_TOL) ? 1 : 0;

    free(row_ptr); free(col_idx); free(diag_ptr); free(iw);
    free(val); free(lu); free(b); free(x); free(r); free(z); free(w);
    free(v_basis); free(h_mat); free(cs); free(sn); free(g_vec); free(y_vec);

    printf("linalg_ilu0_gmres_restart scale=%d systems=%d n=%d nnz=%d restart=%d solves=%d\n",
           scale, total_systems, GRID_N, NNZ_A, GMRES_M, total_solves);
    printf("stats total_iters=%d total_restarts=%d ilu_diag_e6=%lld xnorm_e9=%lld max_rel_res_e14=%lld ok=%d fnv64=%016llx\n",
           total_iters, total_restarts,
           (long long)quant_round(diag_sum, 1.0e6),
           (long long)quant_round(xnorm_sum, 1.0e9),
           (long long)quant_round(max_rel_res, 1.0e14),
           pass,
           (unsigned long long)h);

    return pass ? 0 : 1;
}
