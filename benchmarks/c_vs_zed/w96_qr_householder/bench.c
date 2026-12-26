/*
 * Dense 128x128 Householder QR Decomposition Benchmark (C99).
 *
 * Factorizes ITERS deterministic 128x128 dense f64 matrices stored in
 * column-major order using in-place Householder reflections (compiled with
 * -O3 -ffp-contract=off) and computes a bit-exact IEEE-754 64-bit FNV-1a
 * hex checksum over all diagonal entries of R.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MAT_N = 128,
    MAT_NN = 16384,
    ITERS = 16
};

#define M31 2147483647ULL
#define M16 65535ULL
#define LCG_MUL 1103515245ULL
#define LCG_INC 12345ULL
#define SEED_BASE 197654321ULL
#define SEED_STRIDE 104729ULL
#define FNV_OFFSET 14695981039346656037ULL
#define FNV_PRIME 1099511628211ULL

static inline uint64_t lcg_next(uint64_t s) {
    return ((s & M31) * LCG_MUL + LCG_INC) & M31;
}

static inline uint64_t fnv_step(uint64_t h, uint64_t v) {
    return (h ^ v) * FNV_PRIME;
}

static inline uint64_t fnv_f64_bits(uint64_t h, double x) {
    uint64_t bits = 0ULL;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    return (h ^ bits) * FNV_PRIME;
}

static void fill_matrix(double *r, uint64_t seed) {
    const double inv = 1.0 / 32768.0;
    const double half = 32767.5;
    const double diag_shift = 4.0;
    uint64_t rng = seed;
    for (int j = 0; j < MAT_N; ++j) {
        int col = j * MAT_N;
        for (int i = 0; i < MAT_N; ++i) {
            rng = lcg_next(rng);
            double v = ((double)(rng & M16) - half) * inv;
            if (i == j) {
                v = v + diag_shift;
            }
            r[col + i] = v;
        }
    }
}

static void householder_qr(double *r, double *tau) {
    for (int k = 0; k < MAT_N; ++k) {
        int col_k = k * MAT_N;
        double x0 = r[col_k + k];
        double sigma = 0.0;
        int i = k + 1;
        while (i + 4 <= MAT_N) {
            double v0 = r[col_k + i];
            double v1 = r[col_k + i + 1];
            double v2 = r[col_k + i + 2];
            double v3 = r[col_k + i + 3];
            sigma = (((sigma + v0 * v0) + v1 * v1) + v2 * v2) + v3 * v3;
            i += 4;
        }
        while (i < MAT_N) {
            double vi = r[col_k + i];
            sigma = sigma + vi * vi;
            i += 1;
        }
        if (sigma == 0.0) {
            tau[k] = 0.0;
            continue;
        }
        double norm = sqrt(x0 * x0 + sigma);
        double alpha = (x0 <= 0.0) ? norm : (0.0 - norm);
        double inv_v0 = 1.0 / (x0 - alpha);
        double tau_k = (alpha - x0) / alpha;
        r[col_k + k] = alpha;
        tau[k] = tau_k;

        i = k + 1;
        while (i + 4 <= MAT_N) {
            r[col_k + i] = r[col_k + i] * inv_v0;
            r[col_k + i + 1] = r[col_k + i + 1] * inv_v0;
            r[col_k + i + 2] = r[col_k + i + 2] * inv_v0;
            r[col_k + i + 3] = r[col_k + i + 3] * inv_v0;
            i += 4;
        }
        while (i < MAT_N) {
            r[col_k + i] = r[col_k + i] * inv_v0;
            i += 1;
        }

        for (int j = k + 1; j < MAT_N; ++j) {
            int col_j = j * MAT_N;
            double dot = r[col_j + k];
            i = k + 1;
            while (i + 4 <= MAT_N) {
                double t0 = r[col_k + i] * r[col_j + i];
                double t1 = r[col_k + i + 1] * r[col_j + i + 1];
                double t2 = r[col_k + i + 2] * r[col_j + i + 2];
                double t3 = r[col_k + i + 3] * r[col_j + i + 3];
                dot = (((dot + t0) + t1) + t2) + t3;
                i += 4;
            }
            while (i < MAT_N) {
                dot = dot + r[col_k + i] * r[col_j + i];
                i += 1;
            }
            double s = tau_k * dot;
            r[col_j + k] = r[col_j + k] - s;
            i = k + 1;
            while (i + 4 <= MAT_N) {
                r[col_j + i] = r[col_j + i] - s * r[col_k + i];
                r[col_j + i + 1] = r[col_j + i + 1] - s * r[col_k + i + 1];
                r[col_j + i + 2] = r[col_j + i + 2] - s * r[col_k + i + 2];
                r[col_j + i + 3] = r[col_j + i + 3] - s * r[col_k + i + 3];
                i += 4;
            }
            while (i < MAT_N) {
                r[col_j + i] = r[col_j + i] - s * r[col_k + i];
                i += 1;
            }
        }
    }
}

int main(void) {
    double *r = (double *)calloc((size_t)MAT_NN, sizeof(double));
    double *tau = (double *)calloc((size_t)MAT_N, sizeof(double));
    if (!r || !tau) {
        free(r);
        free(tau);
        return 1;
    }

    uint64_t h = fnv_step(fnv_step(FNV_OFFSET, (uint64_t)MAT_N), (uint64_t)ITERS);
    for (int it = 0; it < ITERS; ++it) {
        uint64_t seed = (SEED_BASE + (uint64_t)(it + 1) * SEED_STRIDE) & M31;
        fill_matrix(r, seed);
        householder_qr(r, tau);
        for (int k = 0; k < MAT_N; ++k) {
            h = fnv_f64_bits(h, r[k * MAT_N + k]);
        }
    }

    printf("w96_qr_householder n=%d iters=%d diag_r_fnv64=%016llx\n",
           MAT_N, ITERS, (unsigned long long)h);

    free(r);
    free(tau);
    return 0;
}
