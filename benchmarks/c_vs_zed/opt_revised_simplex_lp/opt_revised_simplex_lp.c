/*
 * Exact Revised Simplex LP Solver with Bland Anti-Cycling Rule (C99 Reference).
 *
 * Solves standard-form maximization LPs:
 *     maximize   c^T x
 *     subject to A x <= b,  x >= 0
 *
 * Uses the Revised Simplex Method maintaining the explicit m x m basis inverse B^{-1}
 * updated via rank-1 Gauss-Jordan pivot steps, dual multiplier pricing y^T = c_B^T B^{-1},
 * and Bland's anti-cycling rule (smallest variable index for entering column, and
 * smallest basic variable index tie-breaker in the minimum ratio test).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs, CLI scale default = 1):
 *   - Beale's classic 1955 cycling LP (m = 3, n = 4, exact optimum z* = 1.25)
 *   - 64 * scale seeded structured resource-allocation LPs (m = 32, n = 48)
 *
 * Verifies primal feasibility, strong duality (|z_P - z_D|), and computes an exact
 * 64-bit FNV-1a checksum over all optimal objectives, primal solutions, basis indices,
 * and pivot counts.
 *
 * Compile:
 *   gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
 *       benchmarks/c_vs_zed/opt_revised_simplex_lp/opt_revised_simplex_lp.c \
 *       -o /tmp/opt_revised_simplex_lp_c -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    LP_M = 32,
    LP_N = 48,
    BASE_INSTANCES = 64,
    MAX_PIVOTS = 4096,
    LCG_MASK = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345
};

static const double EPS_RC = 1.0e-9;
static const double EPS_PIV = 1.0e-10;
static const double EPS_TIE = 1.0e-12;
static const double EPS_ZERO = 1.0e-15;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int status; /* 0 = optimal, 1 = unbounded, 2 = max_pivots */
    int pivots;
    double obj_p;
    double obj_d;
    double max_pviol;
    double dual_gap;
} SolveResult;

static Hash64 hash64_init(void) {
    Hash64 h;
    h.hi = 3421674724u;
    h.lo = 2216829733u;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)h.lo ^ (uv & 0xffffffffull);
    uint64_t xhi = (uint64_t)h.hi ^ ((uv >> 32) & 0xffffffffull);
    uint64_t plo = xlo * 435ull;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ull + xlo * 256ull + (plo >> 32)) & 0xffffffffull);
    out.lo = (uint32_t)(plo & 0xffffffffull);
    return out;
}

static int64_t lcg_next(int64_t s) {
    return (((s & (int64_t)LCG_MASK) * (int64_t)LCG_MUL) + (int64_t)LCG_INC) & (int64_t)LCG_MASK;
}

static double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static int parse_pos_int(const char *s, int fallback) {
    if (s == NULL || s[0] == '\0') {
        return fallback;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') {
            return fallback;
        }
        acc = acc * 10 + (int64_t)(b - '0');
        if (acc > 100000) {
            acc = 100000;
        }
    }
    return acc > 0 ? (int)acc : fallback;
}

static SolveResult solve_revised_simplex(
    int m,
    int n,
    const double *a,
    const double *b,
    const double *c,
    double *binv,
    double *xb,
    int *basis,
    int *is_basic,
    double *y,
    double *d,
    double *piv_row,
    double *x_sol
) {
    int n_tot = n + m;
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < m; j++) {
            binv[i * m + j] = (i == j) ? 1.0 : 0.0;
        }
        xb[i] = b[i];
        basis[i] = n + i;
    }
    for (int j = 0; j < n_tot; j++) {
        is_basic[j] = (j >= n) ? 1 : 0;
    }

    int status = 2;
    int pivots = 0;

    for (int iter = 0; iter < MAX_PIVOTS; iter++) {
        /* 1. Compute dual multipliers y^T = c_B^T * B^{-1} */
        for (int j = 0; j < m; j++) {
            double acc = 0.0;
            for (int i = 0; i < m; i++) {
                int bv = basis[i];
                if (bv < n) {
                    acc = acc + c[bv] * binv[i * m + j];
                }
            }
            y[j] = acc;
        }

        /* 2. Bland's pricing rule: smallest nonbasic index j with reduced cost > EPS_RC */
        int enter = -1;
        for (int j = 0; j < n_tot; j++) {
            if (is_basic[j] == 0) {
                double rc = 0.0;
                if (j < n) {
                    double dot = 0.0;
                    for (int i = 0; i < m; i++) {
                        dot = dot + y[i] * a[i * n + j];
                    }
                    rc = c[j] - dot;
                } else {
                    rc = 0.0 - y[j - n];
                }
                if (rc > EPS_RC) {
                    enter = j;
                    break;
                }
            }
        }

        if (enter < 0) {
            status = 0;
            break;
        }

        /* 3. Compute entering direction d = B^{-1} * A_{:, enter} */
        for (int i = 0; i < m; i++) {
            if (enter < n) {
                double acc = 0.0;
                int row_off = i * m;
                for (int k = 0; k < m; k++) {
                    acc = acc + binv[row_off + k] * a[k * n + enter];
                }
                d[i] = acc;
            } else {
                d[i] = binv[i * m + (enter - n)];
            }
        }

        /* 4. Minimum ratio test with Bland's tie-break (smallest basis[i]) */
        int leave = -1;
        double best_ratio = 0.0;
        int best_var = n_tot + 1;
        for (int i = 0; i < m; i++) {
            double di = d[i];
            if (di > EPS_PIV) {
                double num = xb[i] < 0.0 ? 0.0 : xb[i];
                double ratio = num / di;
                int bvar = basis[i];
                if (leave < 0) {
                    leave = i;
                    best_ratio = ratio;
                    best_var = bvar;
                } else if (ratio < best_ratio - EPS_TIE) {
                    leave = i;
                    best_ratio = ratio;
                    best_var = bvar;
                } else if (abs_f64(ratio - best_ratio) <= EPS_TIE && bvar < best_var) {
                    leave = i;
                    best_ratio = ratio;
                    best_var = bvar;
                }
            }
        }

        if (leave < 0) {
            status = 1;
            break;
        }

        /* 5. Rank-1 Gauss-Jordan pivot update on B^{-1} and x_B */
        double inv_piv = 1.0 / d[leave];
        double step = xb[leave] * inv_piv;
        int leave_off = leave * m;
        for (int k = 0; k < m; k++) {
            double pv = binv[leave_off + k] * inv_piv;
            binv[leave_off + k] = pv;
            piv_row[k] = pv;
        }
        for (int i = 0; i < m; i++) {
            if (i != leave) {
                double factor = d[i];
                if (abs_f64(factor) > EPS_ZERO) {
                    xb[i] = xb[i] - factor * step;
                    int row_off = i * m;
                    for (int k = 0; k < m; k++) {
                        binv[row_off + k] = binv[row_off + k] - factor * piv_row[k];
                    }
                }
            }
        }
        xb[leave] = step;

        int old_var = basis[leave];
        is_basic[old_var] = 0;
        is_basic[enter] = 1;
        basis[leave] = enter;
        pivots = pivots + 1;
    }

    /* 6. Reconstruct primal x, compute primal/dual objectives and feasibility residuals */
    for (int j = 0; j < n; j++) {
        x_sol[j] = 0.0;
    }
    for (int i = 0; i < m; i++) {
        int bv = basis[i];
        if (bv < n) {
            x_sol[bv] = xb[i];
        }
    }

    double obj_p = 0.0;
    for (int j = 0; j < n; j++) {
        obj_p = obj_p + c[j] * x_sol[j];
    }

    for (int j = 0; j < m; j++) {
        double acc = 0.0;
        for (int i = 0; i < m; i++) {
            int bv = basis[i];
            if (bv < n) {
                acc = acc + c[bv] * binv[i * m + j];
            }
        }
        y[j] = acc;
    }

    double obj_d = 0.0;
    for (int i = 0; i < m; i++) {
        obj_d = obj_d + y[i] * b[i];
    }

    double max_pviol = 0.0;
    for (int i = 0; i < m; i++) {
        double lhs = 0.0;
        int row_off = i * n;
        for (int j = 0; j < n; j++) {
            lhs = lhs + a[row_off + j] * x_sol[j];
        }
        double viol = lhs - b[i];
        if (viol > max_pviol) {
            max_pviol = viol;
        }
    }

    SolveResult res;
    res.status = status;
    res.pivots = pivots;
    res.obj_p = obj_p;
    res.obj_d = obj_d;
    res.max_pviol = max_pviol;
    res.dual_gap = abs_f64(obj_p - obj_d);
    return res;
}

static void generate_instance(int inst, double *a, double *b, double *c) {
    int64_t rng = lcg_next(135792468 + (int64_t)inst * 104729);
    for (int j = 0; j < LP_N; j++) {
        rng = lcg_next(rng);
        c[j] = (double)(10 + (int)(rng % 90)) * 0.25;
    }
    for (int i = 0; i < LP_M; i++) {
        int row_off = i * LP_N;
        for (int j = 0; j < LP_N; j++) {
            rng = lcg_next(rng);
            int r = (int)(rng % 100);
            if (i == (j % LP_M)) {
                a[row_off + j] = (double)(4 + (int)(rng % 13)) * 0.25;
            } else if (r < 35) {
                rng = lcg_next(rng);
                a[row_off + j] = (double)(1 + (int)(rng % 16)) * 0.25;
            } else {
                a[row_off + j] = 0.0;
            }
        }
    }
    for (int i = 0; i < LP_M; i++) {
        rng = lcg_next(rng);
        if ((i % 8 == 0) && (inst % 2 == 1)) {
            b[i] = (double)(20 + (int)(rng % 4) * 10);
        } else {
            b[i] = (double)(15 + (int)(rng % 85));
        }
    }
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_inst = scale * BASE_INSTANCES;

    double a[LP_M * LP_N];
    double b[LP_M];
    double c[LP_N];
    double binv[LP_M * LP_M];
    double xb[LP_M];
    int basis[LP_M];
    int is_basic[LP_N + LP_M];
    double y[LP_M];
    double d[LP_M];
    double piv_row[LP_M];
    double x_sol[LP_N];

    Hash64 h = hash64_init();

    /* 1. Beale's 1955 cycling LP (m = 3, n = 4, exact optimum = 1.25) */
    double beale_a[12] = {
        0.25, -8.0, -1.0, 9.0,
        0.5, -12.0, -0.5, 3.0,
        0.0, 0.0, 1.0, 0.0
    };
    double beale_b[3] = {0.0, 0.0, 1.0};
    double beale_c[4] = {0.75, -20.0, 0.5, -6.0};
    SolveResult beale = solve_revised_simplex(
        3, 4, beale_a, beale_b, beale_c,
        binv, xb, basis, is_basic, y, d, piv_row, x_sol
    );
    h = fnv_step(h, (int64_t)beale.status);
    h = fnv_step(h, (int64_t)beale.pivots);
    h = fnv_step(h, round_i64(beale.obj_p * SCALE_E6));
    for (int j = 0; j < 4; j++) {
        h = fnv_step(h, round_i64(x_sol[j] * SCALE_E6));
    }

    /* 2. Seeded batch of structured resource-allocation LPs */
    int opt_count = 0;
    int64_t total_pivots = 0;
    double obj_sum = 0.0;
    double max_gap = beale.dual_gap;
    double max_pviol = beale.max_pviol;

    for (int inst = 0; inst < n_inst; inst++) {
        generate_instance(inst, a, b, c);
        SolveResult r = solve_revised_simplex(
            LP_M, LP_N, a, b, c,
            binv, xb, basis, is_basic, y, d, piv_row, x_sol
        );
        if (r.status == 0) {
            opt_count = opt_count + 1;
        }
        total_pivots = total_pivots + (int64_t)r.pivots;
        obj_sum = obj_sum + r.obj_p;
        if (r.dual_gap > max_gap) {
            max_gap = r.dual_gap;
        }
        if (r.max_pviol > max_pviol) {
            max_pviol = r.max_pviol;
        }
        h = fnv_step(h, (int64_t)r.status);
        h = fnv_step(h, (int64_t)r.pivots);
        h = fnv_step(h, round_i64(r.obj_p * SCALE_E6));
        h = fnv_step(h, round_i64(r.obj_d * SCALE_E6));
        for (int i = 0; i < LP_M; i++) {
            h = fnv_step(h, (int64_t)basis[i]);
        }
        for (int j = 0; j < LP_N; j++) {
            h = fnv_step(h, round_i64(x_sol[j] * SCALE_E6));
        }
    }

    printf(
        "opt_revised_simplex_lp scale=%d inst=%d dim=%dx%d opt=%d pivots=%lld"
        " beale_piv=%d beale_obj_e6=%lld obj_sum_e6=%lld"
        " max_gap_e9=%lld max_pviol_e9=%lld chk=%08x%08x\n",
        scale,
        n_inst,
        LP_M,
        LP_N,
        opt_count,
        (long long)total_pivots,
        beale.pivots,
        (long long)round_i64(beale.obj_p * SCALE_E6),
        (long long)round_i64(obj_sum * SCALE_E6),
        (long long)round_i64(max_gap * SCALE_E9),
        (long long)round_i64(max_pviol * SCALE_E9),
        h.hi,
        h.lo
    );
    return 0;
}
