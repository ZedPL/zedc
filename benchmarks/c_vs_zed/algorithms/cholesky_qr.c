/* Dense Cholesky (LL^T) + Householder QR Factorization & Solve Benchmark (C99 Reference).
 *
 * Deterministic SPD diagonally-dominant matrix generation (1x: N=48, 8x: N=96, O(N^3) FLOPs):
 *   1. Cholesky factorization A = L L^T + forward/backward triangular solve
 *   2. Householder QR factorization A = Q R + back-substitution solve R x = Q^T b
 *   3. Residual & orthogonality verification (||Ax_c - b||_2, ||Ax_q - b||_2,
 *      ||x_c - x_q||_2, ||Q^T Q - I||_F < 1e-10)
 *   4. Bit-exact IEEE-754 64-bit FNV-1a checksums of factors (L, Q, R) and solutions
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static double newton_sqrt(double s) {
    if (s <= 0.0) return 0.0;
    double g = (s >= 1.0) ? s : 1.0;
    for (int i = 0; i < 60; i++) {
        g = 0.5 * (g + s / g);
    }
    return g;
}

static uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    uint32_t lo = (uint32_t)(bits & 0xFFFFFFFFu);
    uint32_t hi = (uint32_t)(bits >> 32);
    h = fnv64_byte(h, lo & 0xFFu);
    h = fnv64_byte(h, (lo >> 8) & 0xFFu);
    h = fnv64_byte(h, (lo >> 16) & 0xFFu);
    h = fnv64_byte(h, (lo >> 24) & 0xFFu);
    h = fnv64_byte(h, hi & 0xFFu);
    h = fnv64_byte(h, (hi >> 8) & 0xFFu);
    h = fnv64_byte(h, (hi >> 16) & 0xFFu);
    h = fnv64_byte(h, (hi >> 24) & 0xFFu);
    return h;
}

static uint64_t fnv64_arr(uint64_t h, const double *a, int len) {
    for (int i = 0; i < len; i++) {
        h = fnv64_f64(h, a[i]);
    }
    return h;
}

static void build_spd_system(int n, double *a, double *b) {
    double diag_base = 0.25 * (double)n + 2.0;
    for (int i = 0; i < n; i++) {
        b[i] = (double)(((i * 13 + 5) % 29) - 14) * 0.25;
        for (int j = 0; j < n; j++) {
            if (i == j) {
                a[i * n + j] = diag_base + 0.125 * (double)(i % 7);
            } else {
                int lo = (i < j) ? i : j;
                int hi = (i < j) ? j : i;
                int v = ((lo * 17 + hi * 31 + 7) % 23) - 11;
                a[i * n + j] = (double)v * 0.02;
            }
        }
    }
}

static void cholesky_factor(int n, const double *a, double *l) {
    for (int i = 0; i < n * n; i++) l[i] = 0.0;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j <= i; j++) {
            double sum = a[i * n + j];
            for (int k = 0; k < j; k++) {
                sum = sum - l[i * n + k] * l[j * n + k];
            }
            if (i == j) {
                l[i * n + i] = newton_sqrt(sum);
            } else {
                l[i * n + j] = sum / l[j * n + j];
            }
        }
    }
}

static void cholesky_solve(int n, const double *l, const double *b, double *y, double *x) {
    for (int i = 0; i < n; i++) {
        double sum = b[i];
        for (int k = 0; k < i; k++) {
            sum = sum - l[i * n + k] * y[k];
        }
        y[i] = sum / l[i * n + i];
    }
    for (int i = n - 1; i >= 0; i--) {
        double sum = y[i];
        for (int k = i + 1; k < n; k++) {
            sum = sum - l[k * n + i] * x[k];
        }
        x[i] = sum / l[i * n + i];
    }
}

static void householder_qr(
    int n,
    const double *a,
    const double *b,
    double *q,
    double *r,
    double *qtb,
    double *v
) {
    for (int i = 0; i < n * n; i++) {
        r[i] = a[i];
        q[i] = 0.0;
    }
    for (int i = 0; i < n; i++) {
        q[i * n + i] = 1.0;
        qtb[i] = b[i];
        v[i] = 0.0;
    }
    for (int k = 0; k < n - 1; k++) {
        double norm2 = 0.0;
        for (int i = k; i < n; i++) {
            double rik = r[i * n + k];
            norm2 = norm2 + rik * rik;
        }
        double norm = newton_sqrt(norm2);
        if (norm > 0.0) {
            double rkk = r[k * n + k];
            double alpha = (rkk >= 0.0) ? (0.0 - norm) : norm;
            v[k] = rkk - alpha;
            for (int i = k + 1; i < n; i++) {
                v[i] = r[i * n + k];
            }
            double v2 = 0.0;
            for (int i = k; i < n; i++) {
                v2 = v2 + v[i] * v[i];
            }
            if (v2 > 0.0) {
                double beta = 2.0 / v2;
                for (int j = k; j < n; j++) {
                    double dot = 0.0;
                    for (int i = k; i < n; i++) {
                        dot = dot + v[i] * r[i * n + j];
                    }
                    double s = beta * dot;
                    for (int i = k; i < n; i++) {
                        r[i * n + j] = r[i * n + j] - s * v[i];
                    }
                }
                double dot_b = 0.0;
                for (int i = k; i < n; i++) {
                    dot_b = dot_b + v[i] * qtb[i];
                }
                double sb = beta * dot_b;
                for (int i = k; i < n; i++) {
                    qtb[i] = qtb[i] - sb * v[i];
                }
                for (int row = 0; row < n; row++) {
                    double dot_q = 0.0;
                    for (int i = k; i < n; i++) {
                        dot_q = dot_q + q[row * n + i] * v[i];
                    }
                    double sq = beta * dot_q;
                    for (int i = k; i < n; i++) {
                        q[row * n + i] = q[row * n + i] - sq * v[i];
                    }
                }
            }
        }
    }
}

static void upper_backsub(int n, const double *r, const double *qtb, double *x) {
    for (int i = n - 1; i >= 0; i--) {
        double sum = qtb[i];
        for (int j = i + 1; j < n; j++) {
            sum = sum - r[i * n + j] * x[j];
        }
        x[i] = sum / r[i * n + i];
    }
}

static double residual_l2(int n, const double *a, const double *x, const double *b) {
    double acc = 0.0;
    for (int i = 0; i < n; i++) {
        double ax = 0.0;
        for (int j = 0; j < n; j++) {
            ax = ax + a[i * n + j] * x[j];
        }
        double d = ax - b[i];
        acc = acc + d * d;
    }
    return newton_sqrt(acc);
}

static double vec_diff_l2(int n, const double *u, const double *v) {
    double acc = 0.0;
    for (int i = 0; i < n; i++) {
        double d = u[i] - v[i];
        acc = acc + d * d;
    }
    return newton_sqrt(acc);
}

static double ortho_frobenius(int n, const double *q) {
    double acc = 0.0;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            double dot = 0.0;
            for (int k = 0; k < n; k++) {
                dot = dot + q[k * n + i] * q[k * n + j];
            }
            double target = (i == j) ? 1.0 : 0.0;
            double d = dot - target;
            acc = acc + d * d;
        }
    }
    return newton_sqrt(acc);
}

int main(int argc, char **argv) {
    int arg = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) arg = v;
    }
    int n = (arg == 1) ? 48 : (arg == 8) ? 96 : (arg >= 16) ? arg : 48;

    size_t nn = (size_t)n * (size_t)n;
    double *a = (double *)malloc(nn * sizeof(double));
    double *l = (double *)malloc(nn * sizeof(double));
    double *q = (double *)malloc(nn * sizeof(double));
    double *r = (double *)malloc(nn * sizeof(double));
    double *b = (double *)malloc((size_t)n * sizeof(double));
    double *y = (double *)malloc((size_t)n * sizeof(double));
    double *x_chol = (double *)malloc((size_t)n * sizeof(double));
    double *qtb = (double *)malloc((size_t)n * sizeof(double));
    double *v = (double *)malloc((size_t)n * sizeof(double));
    double *x_qr = (double *)malloc((size_t)n * sizeof(double));
    if (!a || !l || !q || !r || !b || !y || !x_chol || !qtb || !v || !x_qr) {
        return 2;
    }

    int64_t t0 = now_ns();
    build_spd_system(n, a, b);
    cholesky_factor(n, a, l);
    cholesky_solve(n, l, b, y, x_chol);
    householder_qr(n, a, b, q, r, qtb, v);
    upper_backsub(n, r, qtb, x_qr);
    double chol_res = residual_l2(n, a, x_chol, b);
    double qr_res = residual_l2(n, a, x_qr, b);
    double sol_diff = vec_diff_l2(n, x_chol, x_qr);
    double ortho_err = ortho_frobenius(n, q);
    int64_t t1 = now_ns();

    int ok = (chol_res < 1.0e-10 && qr_res < 1.0e-10 && sol_diff < 1.0e-10 && ortho_err < 1.0e-10)
             ? 1 : 0;
    uint64_t h_l = fnv64_arr(FNV64_OFFSET, l, n * n);
    uint64_t h_xc = fnv64_arr(FNV64_OFFSET, x_chol, n);
    uint64_t h_qr = fnv64_arr(fnv64_arr(FNV64_OFFSET, q, n * n), r, n * n);
    uint64_t h_xq = fnv64_arr(FNV64_OFFSET, x_qr, n);
    uint64_t h_all = fnv64_arr(
        fnv64_arr(
            fnv64_arr(fnv64_arr(fnv64_arr(FNV64_OFFSET, l, n * n), x_chol, n), q, n * n),
            r,
            n * n),
        x_qr,
        n);

    printf("bench=cholesky_qr scale=%d n=%d ok=%d\n", arg, n, ok);
    printf("result chol_l_fnv64=%016llx chol_x_fnv64=%016llx qr_fnv64=%016llx qr_x_fnv64=%016llx all_fnv64=%016llx\n",
           (unsigned long long)h_l,
           (unsigned long long)h_xc,
           (unsigned long long)h_qr,
           (unsigned long long)h_xq,
           (unsigned long long)h_all);
    fprintf(stderr, "chol_res=%.3e qr_res=%.3e sol_diff=%.3e ortho_err=%.3e elapsed_ns=%lld\n",
            chol_res, qr_res, sol_diff, ortho_err, (long long)(t1 - t0));

    free(a);
    free(l);
    free(q);
    free(r);
    free(b);
    free(y);
    free(x_chol);
    free(qtb);
    free(v);
    free(x_qr);
    return ok ? 0 : 1;
}
