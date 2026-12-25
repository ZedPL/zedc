/* Tiled f64 GEMM benchmark (C = A * B) for N = 64, 128, 256.
 * Compile: gcc -O3 -std=c99 -Wall -Wextra -Werror gemm.c -o gemm_c
 */
#define _POSIX_C_SOURCE 200809L

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define GEMM_TILE 16

static int64_t clock_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static void init_matrix(double *m, int n, int64_t seed0) {
    int64_t seed = seed0;
    int total = n * n;
    for (int i = 0; i < total; ++i) {
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        int64_t centered = (seed % 2001LL) - 1000LL;
        m[i] = (double)centered * 0.001;
    }
}

static void gemm_tiled(const double *a, const double *b, double *c, int n) {
    int total = n * n;
    for (int i = 0; i < total; ++i) {
        c[i] = 0.0;
    }
    for (int ii = 0; ii < n; ii += GEMM_TILE) {
        int i_end = ii + GEMM_TILE < n ? ii + GEMM_TILE : n;
        for (int jj = 0; jj < n; jj += GEMM_TILE) {
            int j_end = jj + GEMM_TILE < n ? jj + GEMM_TILE : n;
            for (int kk = 0; kk < n; kk += GEMM_TILE) {
                int k_end = kk + GEMM_TILE < n ? kk + GEMM_TILE : n;
                for (int i = ii; i < i_end; ++i) {
                    int row_off = i * n;
                    for (int j = jj; j < j_end; ++j) {
                        double acc = c[row_off + j];
                        for (int k = kk; k < k_end; ++k) {
                            acc += a[row_off + k] * b[k * n + j];
                        }
                        c[row_off + j] = acc;
                    }
                }
            }
        }
    }
}

static void run_case(int n) {
    size_t count = (size_t)n * (size_t)n;
    double *a = (double *)malloc(count * sizeof(double));
    double *b = (double *)malloc(count * sizeof(double));
    double *c = (double *)malloc(count * sizeof(double));
    if (!a || !b || !c) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    init_matrix(a, n, 1234567LL + (int64_t)n * 31LL);
    init_matrix(b, n, 7654321LL + (int64_t)n * 17LL);

    int64_t t0 = clock_now_ns();
    gemm_tiled(a, b, c, n);
    int64_t t1 = clock_now_ns();

    double sum = 0.0;
    double wsum = 0.0;
    for (int idx = 0; idx < n * n; ++idx) {
        double v = c[idx];
        sum += v;
        double w = (double)((idx % 17) - 8) * 0.125 + 1.0;
        wsum += v * w;
    }
    double trace = 0.0;
    for (int i = 0; i < n; ++i) {
        trace += c[i * n + i];
    }

    int64_t dt_ns = t1 - t0;
    double ms = (double)dt_ns * 1e-6;
    double flops = 2.0 * (double)n * (double)n * (double)n;
    double gflops = dt_ns > 0 ? flops / (double)dt_ns : 0.0;

    printf("GEMM N=%d sum=%.12f wsum=%.12f trace=%.12f\n", n, sum, wsum, trace);
    fprintf(stderr, "GEMM N=%d time_ms=%.4f gflops=%.4f\n", n, ms, gflops);

    free(a);
    free(b);
    free(c);
}

int main(int argc, char **argv) {
    int n = 128;
    if (argc > 1) { int v = atoi(argv[1]); if (v > 0) n = v; }
    run_case(n);
    return 0;
}
