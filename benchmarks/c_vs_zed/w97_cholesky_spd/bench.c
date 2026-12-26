/*
 * Dense 160x160 Symmetric Positive-Definite Cholesky Factorization (A = L * L^T)
 * and Triangular Solve (L * y = b, L^T * x = y) Benchmark (C99).
 *
 * Deterministic workload (fixed split-32 Xorshift64 seed, zero external inputs):
 *   - Generates TRIALS dense 160x160 strictly diagonally dominant symmetric
 *     positive-definite matrices A and dense right-hand-side vectors b.
 *   - Performs row-oriented Cholesky-Banachiewicz factorization A = L * L^T,
 *     forward substitution L * y = b, and backward substitution L^T * x = y.
 *   - Evaluates exact residual r = A * x - b and accumulates IEEE-754 binary64
 *     bit-exact FNV-1a 64-bit checksums and norms under -ffp-contract=off.
 *
 * Bit-exact parity with Pure Zed (`bench.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum {
    N = 160,
    NN = N * N,
    TRIALS = 32
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static inline U64 xorshift64_step(U64 s) {
    uint32_t sh_hi1 = ((s.hi & 524287u) << 13) | (s.lo >> 19);
    uint32_t sh_lo1 = (s.lo & 524287u) << 13;
    uint32_t hi1 = s.hi ^ sh_hi1;
    uint32_t lo1 = s.lo ^ sh_lo1;

    uint32_t sh_hi2 = hi1 >> 7;
    uint32_t sh_lo2 = (lo1 >> 7) | ((hi1 & 127u) << 25);
    uint32_t hi2 = hi1 ^ sh_hi2;
    uint32_t lo2 = lo1 ^ sh_lo2;

    uint32_t sh_hi3 = ((hi2 & 32767u) << 17) | (lo2 >> 15);
    uint32_t sh_lo3 = (lo2 & 32767u) << 17;
    U64 out;
    out.hi = hi2 ^ sh_hi3;
    out.lo = lo2 ^ sh_lo3;
    return out;
}

static inline double rng_to_f64(U64 s) {
    return ((double)s.hi * 2097152.0 + (double)(s.lo >> 11)) * 1.1102230246251565e-16;
}

static inline U64 f64_to_u64_bits(double x) {
    U64 out;
    if (x == 0.0) {
        out.hi = 0u;
        out.lo = 0u;
        return out;
    }
    uint64_t u = 0;
    memcpy(&u, &x, sizeof(u));
    out.hi = (uint32_t)(u >> 32);
    out.lo = (uint32_t)(u & 0xffffffffu);
    return out;
}

static inline U64 fnv64_mix(U64 h, U64 v) {
    uint64_t xlo = (uint64_t)(h.lo ^ v.lo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(h.hi ^ v.hi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 0xffffffffULL;
    U64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 0xffffffffULL);
    return out;
}

static inline double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static U64 generate_spd_system(double *a0, double *b0, U64 rng) {
    for (int i = 0; i < N; i++) {
        int ri = i * N;
        for (int j = 0; j < i; j++) {
            rng = xorshift64_step(rng);
            double v = (rng_to_f64(rng) * 2.0 - 1.0) * 0.25;
            a0[ri + j] = v;
            a0[j * N + i] = v;
        }
        rng = xorshift64_step(rng);
        a0[ri + i] = 48.0 + rng_to_f64(rng) * 4.0;
        rng = xorshift64_step(rng);
        b0[i] = rng_to_f64(rng) * 4.0 - 2.0;
    }
    return rng;
}

static void cholesky_factor(const double *a0, double *lmat) {
    for (int i = 0; i < N; i++) {
        int ri = i * N;
        for (int j = 0; j < i; j++) {
            int rj = j * N;
            double s = a0[ri + j];
            for (int k = 0; k < j; k++) {
                s = s - lmat[ri + k] * lmat[rj + k];
            }
            lmat[ri + j] = s / lmat[rj + j];
        }
        double d = a0[ri + i];
        for (int k = 0; k < i; k++) {
            double lik = lmat[ri + k];
            d = d - lik * lik;
        }
        lmat[ri + i] = sqrt(d);
    }
}

static void cholesky_solve(const double *lmat, const double *b0, double *y, double *x) {
    for (int i = 0; i < N; i++) {
        int ri = i * N;
        double s = b0[i];
        for (int j = 0; j < i; j++) {
            s = s - lmat[ri + j] * y[j];
        }
        y[i] = s / lmat[ri + i];
    }
    for (int ii = 0; ii < N; ii++) {
        int i = N - 1 - ii;
        double s = y[i];
        for (int j = i + 1; j < N; j++) {
            s = s - lmat[j * N + i] * x[j];
        }
        x[i] = s / lmat[i * N + i];
    }
}

int main(void) {
    static double a0[NN];
    static double lmat[NN];
    static double b0[N];
    static double y[N];
    static double x[N];

    U64 rng = {2654435769u, 2246822507u};
    U64 diag_fnv = {3421674724u, 2216829733u};
    U64 sol_fnv = {3421674724u, 2216829733u};
    U64 res_fnv = {3421674724u, 2216829733u};

    double max_res_inf = 0.0;
    double total_res_l1 = 0.0;
    double total_sol_sum = 0.0;

    for (int t = 0; t < TRIALS; t++) {
        rng = generate_spd_system(a0, b0, rng);
        cholesky_factor(a0, lmat);
        cholesky_solve(lmat, b0, y, x);

        for (int i = 0; i < N; i++) {
            diag_fnv = fnv64_mix(diag_fnv, f64_to_u64_bits(lmat[i * N + i]));
            double ax = 0.0;
            int ri = i * N;
            for (int j = 0; j < N; j++) {
                ax = ax + a0[ri + j] * x[j];
            }
            double r = ax - b0[i];
            double ar = fabs_d(r);
            if (ar > max_res_inf) {
                max_res_inf = ar;
            }
            total_res_l1 = total_res_l1 + ar;
            total_sol_sum = total_sol_sum + x[i];
            sol_fnv = fnv64_mix(sol_fnv, f64_to_u64_bits(x[i]));
            res_fnv = fnv64_mix(res_fnv, f64_to_u64_bits(r));
        }
    }

    U64 inf_b = f64_to_u64_bits(max_res_inf);
    U64 l1_b = f64_to_u64_bits(total_res_l1);
    U64 sol_b = f64_to_u64_bits(total_sol_sum);

    printf("w97_cholesky_spd n=%d trials=%d res_inf_bits=%08" PRIx32 "%08" PRIx32
           " res_l1_bits=%08" PRIx32 "%08" PRIx32 " sol_sum_bits=%08" PRIx32 "%08" PRIx32
           " diag_fnv64=%08" PRIx32 "%08" PRIx32 " sol_fnv64=%08" PRIx32 "%08" PRIx32
           " res_fnv64=%08" PRIx32 "%08" PRIx32 "\n",
           N, TRIALS,
           inf_b.hi, inf_b.lo,
           l1_b.hi, l1_b.lo,
           sol_b.hi, sol_b.lo,
           diag_fnv.hi, diag_fnv.lo,
           sol_fnv.hi, sol_fnv.lo,
           res_fnv.hi, res_fnv.lo);
    return 0;
}
