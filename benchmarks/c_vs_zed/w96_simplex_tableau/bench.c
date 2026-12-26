/*
 * Deterministic Revised Tabular Simplex LP Solver Benchmark (C99 Reference).
 *
 * Solves 64 deterministic bounded linear programs (32 decision variables x
 * 24 inequality constraints, Ax <= b, x >= 0, b > 0, A >= 0) per scale round
 * using dense tabular simplex pivoting with Bland's anti-cycling rule
 * (smallest-index entering variable, smallest-basic-variable-index tie-break
 * for leaving variable) under strict IEEE-754 f64 (-ffp-contract=off).
 *
 * Prints a single deterministic checksum line including the exact IEEE-754
 * optimal objective hex checksum (FNV-1a 64-bit) and exits 0.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    LP_N = 32,
    LP_M = 24,
    N_TOT = LP_N + LP_M,
    TAB_W = N_TOT + 1,
    TAB_H = LP_M + 1,
    RHS_COL = N_TOT,
    OBJ_ROW = LP_M,
    N_LPS = 64,
    MAX_PIVOTS = 1024
};

static const double EPS_RC = 1.0e-9;
static const double EPS_PIV = 1.0e-10;
static const double EPS_TIE = 1.0e-12;
static const double INV_65536 = 1.0 / 65536.0;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

static inline int64_t lcg_next(int64_t s) {
    return ((s & 0x7fffffffLL) * 1103515245LL + 12345LL) & 0x7fffffffLL;
}

static inline double abs_f64(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static inline uint64_t fnv_step_u64(uint64_t h, uint64_t v) {
    h ^= v;
    h *= 1099511628211ULL;
    return h;
}

static inline uint64_t f64_to_bits(double x) {
    if (x == 0.0) {
        return 0ULL;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static inline uint64_t fnv_f64_bits(uint64_t h, double x) {
    return fnv_step_u64(h, f64_to_bits(x));
}

typedef struct {
    int status;
    int pivots;
    double obj;
    double max_pviol;
} SolveResult;

static void generate_lp(
    int inst,
    int round_idx,
    double *a_mat,
    double *b_vec,
    double *c_vec
) {
    int64_t rng = (int64_t)(135792468LL + (int64_t)(inst + 1) * 26544357LL +
                            (int64_t)(round_idx + 1) * 104729LL) &
                  0x7fffffffLL;

    for (int i = 0; i < LP_M; ++i) {
        int row_off = i * LP_N;
        for (int j = 0; j < LP_N; ++j) {
            rng = lcg_next(rng);
            double r = (double)(rng & 65535LL) * INV_65536;
            int primary = (i == (j % LP_M)) || (i == ((j * 7 + inst + 3) % LP_M));
            double val = 0.0;
            if (primary) {
                val = 0.5 + 1.5 * r;
            } else if (((rng >> 16) & 3LL) != 0LL) {
                val = 0.125 + 0.875 * r;
            }
            a_mat[row_off + j] = val;
        }
    }

    for (int i = 0; i < LP_M; ++i) {
        rng = lcg_next(rng);
        double r = (double)(rng & 65535LL) * INV_65536;
        b_vec[i] = 2.0 + 10.0 * r;
    }

    for (int j = 0; j < LP_N; ++j) {
        rng = lcg_next(rng);
        double r = (double)(rng & 65535LL) * INV_65536;
        c_vec[j] = -1.0 + 11.0 * r;
    }
}

static SolveResult solve_simplex_bland(
    const double *a_mat,
    const double *b_vec,
    const double *c_vec,
    double *tab,
    double *piv_row,
    int *basis,
    double *x_sol
) {
    /* Initialize dense tableau: [A | I | b] and objective row [-c | 0 | 0]. */
    for (int i = 0; i < LP_M; ++i) {
        int trow = i * TAB_W;
        int arow = i * LP_N;
        for (int j = 0; j < LP_N; ++j) {
            tab[trow + j] = a_mat[arow + j];
        }
        for (int s = 0; s < LP_M; ++s) {
            tab[trow + LP_N + s] = (s == i) ? 1.0 : 0.0;
        }
        tab[trow + RHS_COL] = b_vec[i];
        basis[i] = LP_N + i;
    }

    int obj_off = OBJ_ROW * TAB_W;
    for (int j = 0; j < LP_N; ++j) {
        tab[obj_off + j] = 0.0 - c_vec[j];
    }
    for (int s = 0; s < LP_M; ++s) {
        tab[obj_off + LP_N + s] = 0.0;
    }
    tab[obj_off + RHS_COL] = 0.0;

    int status = 2; /* 0 = optimal, 1 = unbounded, 2 = max pivots reached */
    int pivots = 0;

    for (int iter = 0; iter < MAX_PIVOTS; ++iter) {
        /* Bland's rule: smallest column index with reduced cost < -EPS_RC. */
        int enter_col = -1;
        for (int j = 0; j < N_TOT; ++j) {
            if (tab[obj_off + j] < (0.0 - EPS_RC)) {
                enter_col = j;
                break;
            }
        }
        if (enter_col < 0) {
            status = 0;
            break;
        }

        /* Ratio test with Bland's rule tie-breaking (smallest basic var index). */
        int leave_row = -1;
        double best_ratio = 1.0e300;
        int best_bvar = N_TOT + 1;

        for (int i = 0; i < LP_M; ++i) {
            double a_ie = tab[i * TAB_W + enter_col];
            if (a_ie > EPS_PIV) {
                double rhs = tab[i * TAB_W + RHS_COL];
                double ratio = (rhs <= 0.0 ? 0.0 : rhs) / a_ie;
                int bvar = basis[i];
                if (leave_row < 0) {
                    leave_row = i;
                    best_ratio = ratio;
                    best_bvar = bvar;
                } else if (ratio < best_ratio - EPS_TIE) {
                    leave_row = i;
                    best_ratio = ratio;
                    best_bvar = bvar;
                } else if (abs_f64(ratio - best_ratio) <= EPS_TIE && bvar < best_bvar) {
                    leave_row = i;
                    best_ratio = ratio;
                    best_bvar = bvar;
                }
            }
        }

        if (leave_row < 0) {
            status = 1;
            break;
        }

        /* Normalize pivot row and cache in piv_row[]. */
        int prow = leave_row * TAB_W;
        double inv_piv = 1.0 / tab[prow + enter_col];
        for (int k = 0; k < TAB_W; ++k) {
            double v = tab[prow + k] * inv_piv;
            piv_row[k] = v;
            tab[prow + k] = v;
        }
        piv_row[enter_col] = 1.0;
        tab[prow + enter_col] = 1.0;

        /* Gauss-Jordan elimination over all other rows including objective row. */
        for (int r = 0; r < TAB_H; ++r) {
            if (r == leave_row) {
                continue;
            }
            int roff = r * TAB_W;
            double factor = tab[roff + enter_col];
            if (factor != 0.0) {
                for (int k = 0; k < TAB_W; ++k) {
                    tab[roff + k] = tab[roff + k] - factor * piv_row[k];
                }
                tab[roff + enter_col] = 0.0;
            }
        }

        basis[leave_row] = enter_col;
        pivots = pivots + 1;
    }

    /* Extract primal solution x_sol[0..LP_N-1]. */
    for (int j = 0; j < LP_N; ++j) {
        x_sol[j] = 0.0;
    }
    for (int i = 0; i < LP_M; ++i) {
        int bvar = basis[i];
        if (bvar >= 0 && bvar < LP_N) {
            double val = tab[i * TAB_W + RHS_COL];
            x_sol[bvar] = val > 0.0 ? val : 0.0;
        }
    }

    /* Compute max primal constraint violation max(0, (Ax - b)_i). */
    double max_pviol = 0.0;
    for (int i = 0; i < LP_M; ++i) {
        double lhs = 0.0;
        int arow = i * LP_N;
        for (int j = 0; j < LP_N; ++j) {
            lhs = lhs + a_mat[arow + j] * x_sol[j];
        }
        double viol = lhs - b_vec[i];
        if (viol > max_pviol) {
            max_pviol = viol;
        }
    }

    SolveResult out;
    out.status = status;
    out.pivots = pivots;
    out.obj = tab[obj_off + RHS_COL];
    out.max_pviol = max_pviol;
    return out;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int v = 0;
    for (int i = 0; s[i]; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        v = v * 10 + (s[i] - '0');
        if (v > 10000) {
            return 10000;
        }
    }
    return v > 0 ? v : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;

    double a_mat[LP_M * LP_N];
    double b_vec[LP_M];
    double c_vec[LP_N];
    double tab[TAB_H * TAB_W];
    double piv_row[TAB_W];
    int basis[LP_M];
    double x_sol[LP_N];

    uint64_t obj_chk = 0xcbf29ce484222325ULL;
    uint64_t sol_chk = 0xcbf29ce484222325ULL;
    int opt_count = 0;
    int total_pivots = 0;
    double obj_sum = 0.0;
    double max_pviol = 0.0;

    for (int r = 0; r < scale; ++r) {
        for (int inst = 0; inst < N_LPS; ++inst) {
            generate_lp(inst, r, a_mat, b_vec, c_vec);
            SolveResult res = solve_simplex_bland(a_mat, b_vec, c_vec, tab, piv_row, basis, x_sol);

            obj_chk = fnv_f64_bits(obj_chk, res.obj);
            sol_chk = fnv_step_u64(sol_chk, (uint64_t)(int64_t)res.status);
            sol_chk = fnv_step_u64(sol_chk, (uint64_t)(int64_t)res.pivots);
            for (int i = 0; i < LP_M; ++i) {
                sol_chk = fnv_step_u64(sol_chk, (uint64_t)(int64_t)basis[i]);
            }
            for (int j = 0; j < LP_N; ++j) {
                sol_chk = fnv_f64_bits(sol_chk, x_sol[j]);
            }

            if (res.status == 0) {
                opt_count = opt_count + 1;
            }
            total_pivots = total_pivots + res.pivots;
            obj_sum = obj_sum + res.obj;
            if (res.max_pviol > max_pviol) {
                max_pviol = res.max_pviol;
            }
        }
    }

    printf(
        "w96_simplex_tableau scale=%d n_lp=%d dim=%dx%d opt=%d pivots=%d"
        " obj_sum_e6=%lld max_pviol_e9=%lld obj_chk=%016llx sol_chk=%016llx\n",
        scale,
        scale * N_LPS,
        LP_N,
        LP_M,
        opt_count,
        total_pivots,
        (long long)round_i64(obj_sum * SCALE_E6),
        (long long)round_i64(max_pviol * SCALE_E9),
        (unsigned long long)obj_chk,
        (unsigned long long)sol_chk
    );
    return 0;
}
