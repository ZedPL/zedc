/* C99 (-O3) Iterative Cooley-Tukey Radix-2 FFT & Partial-Pivoting LU Solve Benchmark:
 * 1. Iterative radix-2 FFT for N = 4096, 16384, 65536 (with Parseval energy check < 1e-11).
 * 2. Partial-pivoting LU decomposition & linear solve Ax = b (M = 128, residual < 1e-11).
 */

#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static const double PI = 3.14159265358979323846;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static int64_t round_i64(double x) {
    return (x >= 0.0) ? (int64_t)(x + 0.5) : (int64_t)(x - 0.5);
}

/* --- 1. Iterative Cooley-Tukey Radix-2 FFT --- */

static void run_fft(int64_t n, int64_t *out_chk, int64_t *out_ok) {
    double *re = (double *)malloc((size_t)n * sizeof(double));
    double *im = (double *)malloc((size_t)n * sizeof(double));
    double inv_n = 1.0 / (double)n;
    double e_in = 0.0;

    for (int64_t i = 0; i < n; i++) {
        double t = (double)i * inv_n;
        double r = sin(2.0 * PI * t * 7.0) + 0.5 * cos(2.0 * PI * t * 23.0)
                   + 0.25 * (double)(((i * 17 + 3) % 13) - 6) / 6.0;
        double m = 0.125 * cos(2.0 * PI * t * 11.0);
        re[i] = r;
        im[i] = m;
        e_in += r * r + m * m;
    }

    /* Bit-reversal permutation */
    int64_t j = 0;
    for (int64_t i = 1; i < n; i++) {
        int64_t bit = n >> 1;
        while ((j & bit) != 0) {
            j ^= bit;
            bit >>= 1;
        }
        j ^= bit;
        if (i < j) {
            double tr = re[i]; re[i] = re[j]; re[j] = tr;
            double ti = im[i]; im[i] = im[j]; im[j] = ti;
        }
    }

    /* Iterative butterfly stages */
    for (int64_t len = 2; len <= n; len <<= 1) {
        int64_t half = len >> 1;
        double ang = -2.0 * PI / (double)len;
        double wlen_r = cos(ang);
        double wlen_i = sin(ang);
        for (int64_t i = 0; i < n; i += len) {
            double wr = 1.0;
            double wi = 0.0;
            for (int64_t k = 0; k < half; k++) {
                int64_t p = i + k;
                int64_t q = p + half;
                double ur = re[p];
                double ui = im[p];
                double vr = re[q] * wr - im[q] * wi;
                double vi = re[q] * wi + im[q] * wr;
                re[p] = ur + vr;
                im[p] = ui + vi;
                re[q] = ur - vr;
                im[q] = ui - vi;
                double nwr = wr * wlen_r - wi * wlen_i;
                double nwi = wr * wlen_i + wi * wlen_r;
                wr = nwr;
                wi = nwi;
            }
        }
    }

    double mag_sum = 0.0;
    double e_out = 0.0;
    for (int64_t i = 0; i < n; i++) {
        double m2 = re[i] * re[i] + im[i] * im[i];
        e_out += m2;
        mag_sum += sqrt(m2) * inv_n;
    }
    double parseval_err = fabs(e_out * inv_n - e_in) / (e_in + 1e-30);
    *out_chk = round_i64(mag_sum * 1000000.0);
    *out_ok = (parseval_err < 1e-11) ? 1 : 0;

    free(re);
    free(im);
}

/* --- 2. Partial-Pivoting LU Decomposition & Linear Solve (Ax = b) --- */

static double mat_entry(int64_t r, int64_t c) {
    if (r == c) {
        return 12.0 + (double)(r % 7) * 0.5;
    }
    return (double)(((r * 13 + c * 7 + 5) % 19) - 9) * 0.05;
}

static double rhs_entry(int64_t r) {
    return (double)(((r * 11 + 3) % 23) - 11) * 0.25;
}

static void run_lu_solve(int64_t m, int64_t *out_chk, double *out_res, int64_t *out_ok) {
    double *lu = (double *)malloc((size_t)(m * m) * sizeof(double));
    int64_t *piv = (int64_t *)malloc((size_t)m * sizeof(int64_t));
    double *b = (double *)malloc((size_t)m * sizeof(double));
    double *y = (double *)malloc((size_t)m * sizeof(double));
    double *x = (double *)malloc((size_t)m * sizeof(double));

    for (int64_t r = 0; r < m; r++) {
        piv[r] = r;
        b[r] = rhs_entry(r);
        for (int64_t c = 0; c < m; c++) {
            lu[r * m + c] = mat_entry(r, c);
        }
    }

    /* Partial-pivoting LU factorization */
    for (int64_t k = 0; k < m; k++) {
        int64_t p = k;
        double max_v = fabs(lu[k * m + k]);
        for (int64_t r = k + 1; r < m; r++) {
            double v = fabs(lu[r * m + k]);
            if (v > max_v) {
                max_v = v;
                p = r;
            }
        }
        if (p != k) {
            int64_t tp = piv[k]; piv[k] = piv[p]; piv[p] = tp;
            for (int64_t c = 0; c < m; c++) {
                double tv = lu[k * m + c];
                lu[k * m + c] = lu[p * m + c];
                lu[p * m + c] = tv;
            }
        }
        double diag = lu[k * m + k];
        for (int64_t r = k + 1; r < m; r++) {
            double fac = lu[r * m + k] / diag;
            lu[r * m + k] = fac;
            for (int64_t c = k + 1; c < m; c++) {
                lu[r * m + c] -= fac * lu[k * m + c];
            }
        }
    }

    /* Forward substitution: L y = P b */
    for (int64_t r = 0; r < m; r++) {
        double sum = b[piv[r]];
        for (int64_t c = 0; c < r; c++) {
            sum -= lu[r * m + c] * y[c];
        }
        y[r] = sum;
    }

    /* Backward substitution: U x = y */
    for (int64_t r = m - 1; r >= 0; r--) {
        double sum = y[r];
        for (int64_t c = r + 1; c < m; c++) {
            sum -= lu[r * m + c] * x[c];
        }
        x[r] = sum / lu[r * m + r];
    }

    /* Verify infinity-norm residual max_r | (Ax)_r - b_r | < 1e-11 */
    double max_res = 0.0;
    double wsum = 0.0;
    for (int64_t r = 0; r < m; r++) {
        double ax = 0.0;
        for (int64_t c = 0; c < m; c++) {
            ax += mat_entry(r, c) * x[c];
        }
        double err = fabs(ax - b[r]);
        if (err > max_res) max_res = err;
        wsum += x[r] * (double)(r + 1);
    }

    *out_chk = round_i64(wsum * 1000000.0);
    *out_res = max_res;
    *out_ok = (max_res < 1e-11) ? 1 : 0;

    free(lu);
    free(piv);
    free(b);
    free(y);
    free(x);
}

int main(int argc, char **argv) {
    int reps = 1;
    if (argc > 1) { int v = atoi(argv[1]); if (v > 0) reps = v; }
    int64_t t0 = now_ns();
    int64_t c4 = 0, ok4 = 0, c16 = 0, ok16 = 0;
    int64_t lu_chk = 0, lu_ok = 0;
    double lu_res = 0.0;
    for (int it = 0; it < reps; it++) {
        run_fft(4096, &c4, &ok4);
        run_fft(16384, &c16, &ok16);
        run_lu_solve(128, &lu_chk, &lu_res, &lu_ok);
    }
    int64_t t1 = now_ns();
    printf("fft_lu reps=%d\n", reps);
    printf("fft_4096_chk=%lld ok=%lld\n", (long long)c4, (long long)ok4);
    printf("fft_16384_chk=%lld ok=%lld\n", (long long)c16, (long long)ok16);
    printf("lu_128_chk=%lld residual_ok=%lld\n", (long long)lu_chk, (long long)lu_ok);
    fprintf(stderr, "residual=%.3e elapsed_us=%lld\n", lu_res, (long long)((t1 - t0) / 1000));
    return 0;
}
