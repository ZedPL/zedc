/*
 * Dense 128x128 LU Factorization with Partial Pivoting and Triangular Back-Substitution (C99).
 *
 * Deterministic workload (fixed split-32 Xorshift64 seed, zero external inputs):
 *   - Generates TRIALS dense 128x128 linear systems A*x = b with permuted diagonal
 *     dominance so every factorization is well-conditioned yet exercises heavy
 *     partial pivoting.
 *   - Performs in-place PA = LU factorization with partial pivoting, forward
 *     substitution (L*y = P*b), and triangular back-substitution (U*x = y).
 *   - Evaluates exact residual r = A*x - b and accumulates IEEE-754 binary64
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
    N = 128,
    NN = N * N,
    TRIALS = 64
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

static U64 generate_system(double *a0, double *b0, U64 rng, int trial) {
    for (int i = 0; i < N; i++) {
        int dom_col = (i * 37 + 13 + trial * 11) & 127;
        int row = i * N;
        for (int j = 0; j < N; j++) {
            rng = xorshift64_step(rng);
            double v = rng_to_f64(rng) * 2.0 - 1.0;
            if (j == dom_col) {
                v = v + 16.0;
            }
            a0[row + j] = v;
        }
        rng = xorshift64_step(rng);
        b0[i] = rng_to_f64(rng) * 4.0 - 2.0;
    }
    return rng;
}

static int lu_factor_partial_pivot(double *lu, int *piv) {
    int swaps = 0;
    for (int i = 0; i < N; i++) {
        piv[i] = i;
    }
    for (int k = 0; k < N; k++) {
        int p = k;
        double max_abs = fabs_d(lu[k * N + k]);
        for (int i = k + 1; i < N; i++) {
            double v = fabs_d(lu[i * N + k]);
            if (v > max_abs) {
                max_abs = v;
                p = i;
            }
        }
        if (p != k) {
            int tmp_p = piv[k];
            piv[k] = piv[p];
            piv[p] = tmp_p;
            int rk = k * N;
            int rp = p * N;
            for (int j = 0; j < N; j++) {
                double tmp = lu[rk + j];
                lu[rk + j] = lu[rp + j];
                lu[rp + j] = tmp;
            }
            swaps++;
        }
        double diag = lu[k * N + k];
        int rk = k * N;
        for (int i = k + 1; i < N; i++) {
            int ri = i * N;
            double factor = lu[ri + k] / diag;
            lu[ri + k] = factor;
            for (int j = k + 1; j < N; j++) {
                lu[ri + j] = lu[ri + j] - factor * lu[rk + j];
            }
        }
    }
    return swaps;
}

static void lu_solve(const double *lu, const int *piv, const double *b0, double *y, double *x) {
    for (int i = 0; i < N; i++) {
        y[i] = b0[piv[i]];
    }
    for (int i = 0; i < N; i++) {
        double s = y[i];
        int ri = i * N;
        for (int j = 0; j < i; j++) {
            s = s - lu[ri + j] * y[j];
        }
        y[i] = s;
    }
    for (int ii = 0; ii < N; ii++) {
        int i = N - 1 - ii;
        double s = y[i];
        int ri = i * N;
        for (int j = i + 1; j < N; j++) {
            s = s - lu[ri + j] * x[j];
        }
        x[i] = s / lu[ri + i];
    }
}

int main(void) {
    static double a0[NN];
    static double lu[NN];
    static double b0[N];
    static double y[N];
    static double x[N];
    static int piv[N];

    U64 rng = {2654435769u, 2246822507u};
    U64 res_fnv = {3421674724u, 2216829733u};
    U64 sol_fnv = {3421674724u, 2216829733u};

    int total_swaps = 0;
    double max_res_inf = 0.0;
    double total_res_l1 = 0.0;
    double total_sol_sum = 0.0;

    for (int t = 0; t < TRIALS; t++) {
        rng = generate_system(a0, b0, rng, t);
        for (int idx = 0; idx < NN; idx++) {
            lu[idx] = a0[idx];
        }
        total_swaps += lu_factor_partial_pivot(lu, piv);
        lu_solve(lu, piv, b0, y, x);

        for (int i = 0; i < N; i++) {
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
            res_fnv = fnv64_mix(res_fnv, f64_to_u64_bits(r));
            sol_fnv = fnv64_mix(sol_fnv, f64_to_u64_bits(x[i]));
        }
    }

    U64 inf_b = f64_to_u64_bits(max_res_inf);
    U64 l1_b = f64_to_u64_bits(total_res_l1);
    U64 sol_b = f64_to_u64_bits(total_sol_sum);

    printf("w96_lu_pivot_dense n=%d trials=%d swaps=%d res_inf_bits=%08" PRIx32 "%08" PRIx32
           " res_l1_bits=%08" PRIx32 "%08" PRIx32 " sol_sum_bits=%08" PRIx32 "%08" PRIx32
           " res_fnv64=%08" PRIx32 "%08" PRIx32 " sol_fnv64=%08" PRIx32 "%08" PRIx32 "\n",
           N, TRIALS, total_swaps,
           inf_b.hi, inf_b.lo,
           l1_b.hi, l1_b.lo,
           sol_b.hi, sol_b.lo,
           res_fnv.hi, res_fnv.lo,
           sol_fnv.hi, sol_fnv.lo);
    return 0;
}
