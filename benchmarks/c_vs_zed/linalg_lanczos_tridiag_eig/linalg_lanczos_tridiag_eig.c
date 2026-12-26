/*
 * Symmetric Sparse Lanczos Tridiagonalization + Implicit QR Shift Eigenvalues Benchmark (C99).
 *
 * Constructs `scale * 2` deterministic 2D anisotropic disordered 9-point stencil Hamiltonians
 * on a 24x24 grid (N = 576, NNZ = 4900) in CSR format, runs M = 64 steps of Lanczos
 * tridiagonalization with two-pass full reorthogonalization, computes all M tridiagonal
 * eigenvalues and eigenvectors via implicit symmetric QR shifts (Wilkinson shift, Golub-Van Loan
 * Algorithm 8.3.2), verifies basis orthogonality, tridiagonal eigen-residuals, trace invariance,
 * and extreme Ritz eigenpair residuals, and emits a bit-exact IEEE-754 64-bit FNV-1a checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GRID_GX 24
#define GRID_GY 24
#define MAT_N (GRID_GX * GRID_GY)
#define MAT_NNZ 4900
#define KRYLOV_M 64
#define TRIALS_PER_SCALE 2
#define QR_MAX_ITER 60

#define INV_2_30 9.31322574615478515625e-10
#define ORTHO_TOL 1.0e-11
#define TRI_RES_TOL 1.0e-10
#define TRACE_TOL 1.0e-10

static double abs_f64(double x) {
    return x < 0.0 ? -x : x;
}

static double max_f64(double a, double b) {
    return a > b ? a : b;
}

static double pythag(double a, double b) {
    double aa = abs_f64(a);
    double ab = abs_f64(b);
    if (aa > ab) {
        double r = ab / aa;
        return aa * sqrt(1.0 + r * r);
    }
    if (ab == 0.0) {
        return 0.0;
    }
    double r = aa / ab;
    return ab * sqrt(1.0 + r * r);
}

static int64_t quant_round(double x, double sc) {
    double v = x * sc;
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static uint64_t xorshift64(uint64_t x) {
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

static uint64_t rng_seed(int trial) {
    uint64_t hi = 2654435769ULL;
    uint64_t lo = 2135587861ULL ^ (uint64_t)(trial + 1);
    uint64_t s0 = (hi << 32) | (lo & 0xffffffffULL);
    return xorshift64(xorshift64(xorshift64(s0)));
}

static double rng_u01(uint64_t *rng) {
    *rng = xorshift64(*rng);
    return (double)(*rng & 0x3fffffffULL) * INV_2_30;
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xffU);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xffffffffULL));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
}

static void assemble_csr(
    uint64_t *rng,
    double *eh,
    double *ev,
    double *ed1,
    double *ed2,
    double *pot,
    int *row_ptr,
    int *col_idx,
    double *vals
) {
    int n_eh = GRID_GY * (GRID_GX - 1);
    int n_ev = (GRID_GY - 1) * GRID_GX;
    int n_ed = (GRID_GY - 1) * (GRID_GX - 1);

    for (int i = 0; i < n_eh; i++) {
        eh[i] = -(0.5 + 0.5 * rng_u01(rng));
    }
    for (int i = 0; i < n_ev; i++) {
        ev[i] = -(0.5 + 0.5 * rng_u01(rng));
    }
    for (int i = 0; i < n_ed; i++) {
        ed1[i] = -(0.15 + 0.25 * rng_u01(rng));
    }
    for (int i = 0; i < n_ed; i++) {
        ed2[i] = -(0.15 + 0.25 * rng_u01(rng));
    }
    for (int y = 0; y < GRID_GY; y++) {
        double dy = (double)(y - 11);
        for (int x = 0; x < GRID_GX; x++) {
            double dx = (double)(x - 11);
            pot[y * GRID_GX + x] = 0.25 + 1.75 * rng_u01(rng) + 0.002 * (dx * dx + dy * dy);
        }
    }

    int p = 0;
    for (int y = 0; y < GRID_GY; y++) {
        for (int x = 0; x < GRID_GX; x++) {
            int row = y * GRID_GX + x;
            row_ptr[row] = p;
            double diag_acc = pot[row];

            if (y > 0 && x > 0) {
                double w = ed1[(y - 1) * (GRID_GX - 1) + (x - 1)];
                col_idx[p] = (y - 1) * GRID_GX + (x - 1);
                vals[p] = w;
                diag_acc -= w;
                p++;
            }
            if (y > 0) {
                double w = ev[(y - 1) * GRID_GX + x];
                col_idx[p] = (y - 1) * GRID_GX + x;
                vals[p] = w;
                diag_acc -= w;
                p++;
            }
            if (y > 0 && x + 1 < GRID_GX) {
                double w = ed2[(y - 1) * (GRID_GX - 1) + x];
                col_idx[p] = (y - 1) * GRID_GX + (x + 1);
                vals[p] = w;
                diag_acc -= w;
                p++;
            }
            if (x > 0) {
                double w = eh[y * (GRID_GX - 1) + (x - 1)];
                col_idx[p] = y * GRID_GX + (x - 1);
                vals[p] = w;
                diag_acc -= w;
                p++;
            }

            int diag_pos = p;
            col_idx[p] = row;
            vals[p] = 0.0;
            p++;

            if (x + 1 < GRID_GX) {
                double w = eh[y * (GRID_GX - 1) + x];
                col_idx[p] = y * GRID_GX + (x + 1);
                vals[p] = w;
                diag_acc -= w;
                p++;
            }
            if (y + 1 < GRID_GY && x > 0) {
                double w = ed2[y * (GRID_GX - 1) + (x - 1)];
                col_idx[p] = (y + 1) * GRID_GX + (x - 1);
                vals[p] = w;
                diag_acc -= w;
                p++;
            }
            if (y + 1 < GRID_GY) {
                double w = ev[y * GRID_GX + x];
                col_idx[p] = (y + 1) * GRID_GX + x;
                vals[p] = w;
                diag_acc -= w;
                p++;
            }
            if (y + 1 < GRID_GY && x + 1 < GRID_GX) {
                double w = ed1[y * (GRID_GX - 1) + x];
                col_idx[p] = (y + 1) * GRID_GX + (x + 1);
                vals[p] = w;
                diag_acc -= w;
                p++;
            }
            vals[diag_pos] = diag_acc;
        }
    }
    row_ptr[MAT_N] = p;
}

static void csr_spmv(
    const int *row_ptr,
    const int *col_idx,
    const double *vals,
    const double *x,
    int x_off,
    double *y
) {
    for (int i = 0; i < MAT_N; i++) {
        int start = row_ptr[i];
        int end = row_ptr[i + 1];
        double sum = 0.0;
        for (int p = start; p < end; p++) {
            sum += vals[p] * x[x_off + col_idx[p]];
        }
        y[i] = sum;
    }
}

static double vec_dot_off(const double *a, int a_off, const double *b, int b_off, int n) {
    double s = 0.0;
    for (int i = 0; i < n; i++) {
        s += a[a_off + i] * b[b_off + i];
    }
    return s;
}

static void lanczos_tridiag(
    uint64_t *rng,
    const int *row_ptr,
    const int *col_idx,
    const double *vals,
    double *q,
    double *w,
    double *alpha,
    double *beta
) {
    double nrm2 = 0.0;
    for (int i = 0; i < MAT_N; i++) {
        double v = rng_u01(rng) - 0.5;
        q[i] = v;
        nrm2 += v * v;
    }
    double inv_nrm = 1.0 / sqrt(nrm2);
    for (int i = 0; i < MAT_N; i++) {
        q[i] *= inv_nrm;
    }
    beta[0] = 0.0;

    for (int j = 0; j < KRYLOV_M; j++) {
        int qj_off = j * MAT_N;
        csr_spmv(row_ptr, col_idx, vals, q, qj_off, w);

        if (j > 0) {
            double bj = beta[j];
            int qprev_off = (j - 1) * MAT_N;
            for (int i = 0; i < MAT_N; i++) {
                w[i] -= bj * q[qprev_off + i];
            }
        }

        double aj = vec_dot_off(q, qj_off, w, 0, MAT_N);
        for (int i = 0; i < MAT_N; i++) {
            w[i] -= aj * q[qj_off + i];
        }

        /* Two-pass full reorthogonalization against Q[:, 0..j] */
        for (int pass = 0; pass < 2; pass++) {
            for (int k = 0; k <= j; k++) {
                int qk_off = k * MAT_N;
                double h = vec_dot_off(q, qk_off, w, 0, MAT_N);
                for (int i = 0; i < MAT_N; i++) {
                    w[i] -= h * q[qk_off + i];
                }
                if (k == j) {
                    aj += h;
                }
            }
        }
        alpha[j] = aj;

        double b = sqrt(vec_dot_off(w, 0, w, 0, MAT_N));
        if (j + 1 < KRYLOV_M) {
            beta[j + 1] = b;
            double inv_b = 1.0 / b;
            int qnext_off = (j + 1) * MAT_N;
            for (int i = 0; i < MAT_N; i++) {
                q[qnext_off + i] = w[i] * inv_b;
            }
        } else {
            beta[KRYLOV_M] = b;
        }
    }
}

static int tridiag_qr_eig(
    const double *alpha,
    const double *beta,
    double *d,
    double *e,
    double *z,
    int *total_iters
) {
    for (int i = 0; i < KRYLOV_M; i++) {
        d[i] = alpha[i];
        e[i] = (i + 1 < KRYLOV_M) ? beta[i + 1] : 0.0;
    }
    for (int col = 0; col < KRYLOV_M; col++) {
        int base = col * KRYLOV_M;
        for (int row = 0; row < KRYLOV_M; row++) {
            z[base + row] = (col == row) ? 1.0 : 0.0;
        }
    }

    int ok = 1;
    int it_acc = 0;
    for (int l = 0; l < KRYLOV_M; l++) {
        int iter = 0;
        for (;;) {
            int m = l;
            while (m < KRYLOV_M - 1) {
                double dd = abs_f64(d[m]) + abs_f64(d[m + 1]);
                if (abs_f64(e[m]) <= 1.0e-15 * dd) {
                    break;
                }
                m++;
            }
            if (m == l) {
                break;
            }
            if (iter >= QR_MAX_ITER) {
                ok = 0;
                break;
            }
            iter++;
            it_acc++;

            double g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            double r = pythag(g, 1.0);
            g = d[m] - d[l] + e[l] / (g + (g >= 0.0 ? r : -r));
            double s = 1.0;
            double c = 1.0;
            double p = 0.0;
            int broke = 0;

            for (int i = m - 1; i >= l; i--) {
                double f = s * e[i];
                double b = c * e[i];
                r = pythag(f, g);
                e[i + 1] = r;
                if (r == 0.0) {
                    d[i + 1] -= p;
                    e[m] = 0.0;
                    broke = 1;
                    break;
                }
                s = f / r;
                c = g / r;
                g = d[i + 1] - p;
                r = (d[i] - g) * s + 2.0 * c * b;
                p = s * r;
                d[i + 1] = g + p;
                g = c * r - b;

                int ci = i * KRYLOV_M;
                int ci1 = (i + 1) * KRYLOV_M;
                for (int k = 0; k < KRYLOV_M; k++) {
                    double zj = z[ci + k];
                    double zk = z[ci1 + k];
                    z[ci1 + k] = s * zj + c * zk;
                    z[ci + k] = c * zj - s * zk;
                }
            }
            if (!broke) {
                d[l] -= p;
                e[l] = g;
                e[m] = 0.0;
            }
        }
    }
    *total_iters += it_acc;
    return ok;
}

static void sort_eig_order(const double *d, int *ord) {
    for (int i = 0; i < KRYLOV_M; i++) {
        ord[i] = i;
    }
    for (int i = 0; i < KRYLOV_M; i++) {
        int best = i;
        double bv = d[ord[i]];
        for (int j = i + 1; j < KRYLOV_M; j++) {
            double v = d[ord[j]];
            if (v < bv) {
                best = j;
                bv = v;
            }
        }
        if (best != i) {
            int tmp = ord[i];
            ord[i] = ord[best];
            ord[best] = tmp;
        }
    }
}

static double verify_ortho(const double *q) {
    double max_err = 0.0;
    for (int i = 0; i < KRYLOV_M; i++) {
        int qi_off = i * MAT_N;
        for (int j = i; j < KRYLOV_M; j++) {
            double dot = vec_dot_off(q, qi_off, q, j * MAT_N, MAT_N);
            double target = (i == j) ? 1.0 : 0.0;
            double err = abs_f64(dot - target);
            if (err > max_err) {
                max_err = err;
            }
        }
    }
    return max_err;
}

static double verify_tridiag_eig(
    const double *alpha,
    const double *beta,
    const double *d,
    const double *z
) {
    double max_res = 0.0;
    for (int col = 0; col < KRYLOV_M; col++) {
        int base = col * KRYLOV_M;
        double lam = d[col];
        double r2 = 0.0;
        for (int i = 0; i < KRYLOV_M; i++) {
            double tv = alpha[i] * z[base + i];
            if (i > 0) {
                tv += beta[i] * z[base + i - 1];
            }
            if (i + 1 < KRYLOV_M) {
                tv += beta[i + 1] * z[base + i + 1];
            }
            double diff = tv - lam * z[base + i];
            r2 += diff * diff;
        }
        double rn = sqrt(r2);
        if (rn > max_res) {
            max_res = rn;
        }
    }
    return max_res;
}

static double ritz_residual(
    const int *row_ptr,
    const int *col_idx,
    const double *vals,
    const double *q,
    const double *z,
    int col,
    double lam,
    double *u,
    double *au
) {
    int base = col * KRYLOV_M;
    for (int i = 0; i < MAT_N; i++) {
        u[i] = 0.0;
    }
    for (int j = 0; j < KRYLOV_M; j++) {
        double zj = z[base + j];
        int qj_off = j * MAT_N;
        for (int i = 0; i < MAT_N; i++) {
            u[i] += zj * q[qj_off + i];
        }
    }
    csr_spmv(row_ptr, col_idx, vals, u, 0, au);
    double r2 = 0.0;
    for (int i = 0; i < MAT_N; i++) {
        double diff = au[i] - lam * u[i];
        r2 += diff * diff;
    }
    return sqrt(r2);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    long v = strtol(argv[1], NULL, 10);
    if (v > 0 && v <= 1000000) {
        return (int)v;
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_trials = TRIALS_PER_SCALE * scale;

    double *eh = (double *)calloc((size_t)(GRID_GY * (GRID_GX - 1)), sizeof(double));
    double *ev = (double *)calloc((size_t)((GRID_GY - 1) * GRID_GX), sizeof(double));
    double *ed1 = (double *)calloc((size_t)((GRID_GY - 1) * (GRID_GX - 1)), sizeof(double));
    double *ed2 = (double *)calloc((size_t)((GRID_GY - 1) * (GRID_GX - 1)), sizeof(double));
    double *pot = (double *)calloc((size_t)MAT_N, sizeof(double));
    int *row_ptr = (int *)calloc((size_t)(MAT_N + 1), sizeof(int));
    int *col_idx = (int *)calloc((size_t)MAT_NNZ, sizeof(int));
    double *vals = (double *)calloc((size_t)MAT_NNZ, sizeof(double));

    double *q = (double *)calloc((size_t)(KRYLOV_M * MAT_N), sizeof(double));
    double *w = (double *)calloc((size_t)MAT_N, sizeof(double));
    double *u = (double *)calloc((size_t)MAT_N, sizeof(double));
    double *au = (double *)calloc((size_t)MAT_N, sizeof(double));
    double *alpha = (double *)calloc((size_t)KRYLOV_M, sizeof(double));
    double *beta = (double *)calloc((size_t)(KRYLOV_M + 1), sizeof(double));
    double *d = (double *)calloc((size_t)KRYLOV_M, sizeof(double));
    double *e = (double *)calloc((size_t)KRYLOV_M, sizeof(double));
    double *z = (double *)calloc((size_t)(KRYLOV_M * KRYLOV_M), sizeof(double));
    int *ord = (int *)calloc((size_t)KRYLOV_M, sizeof(int));

    uint64_t h = 14695981039346656037ULL;
    double lam_min_sum = 0.0;
    double lam_max_sum = 0.0;
    double ritz_res_sum = 0.0;
    double max_ortho_err = 0.0;
    double max_tri_res = 0.0;
    double max_trace_err = 0.0;
    int total_qr_iters = 0;
    int all_ok = 1;

    for (int t = 0; t < total_trials; t++) {
        uint64_t rng = rng_seed(t);
        assemble_csr(&rng, eh, ev, ed1, ed2, pot, row_ptr, col_idx, vals);
        lanczos_tridiag(&rng, row_ptr, col_idx, vals, q, w, alpha, beta);

        int qr_ok = tridiag_qr_eig(alpha, beta, d, e, z, &total_qr_iters);
        sort_eig_order(d, ord);

        double tr_t = 0.0;
        double tr_l = 0.0;
        for (int i = 0; i < KRYLOV_M; i++) {
            tr_t += alpha[i];
            tr_l += d[ord[i]];
        }
        double tr_err = abs_f64(tr_t - tr_l);
        double o_err = verify_ortho(q);
        double tri_res = verify_tridiag_eig(alpha, beta, d, z);

        int c_min = ord[0];
        int c_max = ord[KRYLOV_M - 1];
        double l_min = d[c_min];
        double l_max = d[c_max];
        double r_min = ritz_residual(row_ptr, col_idx, vals, q, z, c_min, l_min, u, au);
        double r_max = ritz_residual(row_ptr, col_idx, vals, q, z, c_max, l_max, u, au);

        lam_min_sum += l_min;
        lam_max_sum += l_max;
        ritz_res_sum += r_min + r_max;
        max_ortho_err = max_f64(max_ortho_err, o_err);
        max_tri_res = max_f64(max_tri_res, tri_res);
        max_trace_err = max_f64(max_trace_err, tr_err);
        if (!qr_ok || row_ptr[MAT_N] != MAT_NNZ) {
            all_ok = 0;
        }

        for (int i = 0; i < KRYLOV_M; i++) {
            h = fnv64_f64(h, d[ord[i]]);
        }
        h = fnv64_f64(h, r_min);
        h = fnv64_f64(h, r_max);
    }

    h = fnv64_f64(h, lam_min_sum);
    h = fnv64_f64(h, lam_max_sum);
    h = fnv64_f64(h, ritz_res_sum);

    int pass = all_ok && max_ortho_err < ORTHO_TOL && max_tri_res < TRI_RES_TOL &&
               max_trace_err < TRACE_TOL;

    printf("linalg_lanczos_tridiag_eig scale=%d trials=%d n=%d nnz=%d m=%d qr_iters=%d\n",
           scale, total_trials, MAT_N, MAT_NNZ, KRYLOV_M, total_qr_iters);
    printf("result lam_min_e6=%lld lam_max_e6=%lld ritz_res_e12=%lld ortho_e15=%lld tri_res_e15=%lld ok=%d fnv64=%016llx\n",
           (long long)quant_round(lam_min_sum, 1.0e6),
           (long long)quant_round(lam_max_sum, 1.0e6),
           (long long)quant_round(ritz_res_sum, 1.0e12),
           (long long)quant_round(max_ortho_err, 1.0e15),
           (long long)quant_round(max_tri_res, 1.0e15),
           pass ? 1 : 0,
           (unsigned long long)h);

    free(eh);
    free(ev);
    free(ed1);
    free(ed2);
    free(pot);
    free(row_ptr);
    free(col_idx);
    free(vals);
    free(q);
    free(w);
    free(u);
    free(au);
    free(alpha);
    free(beta);
    free(d);
    free(e);
    free(z);
    free(ord);
    return pass ? 0 : 1;
}
