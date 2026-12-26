/*
 * Deterministic Two-Phase Simplex Tableau Pivot Solver Benchmark (C99 Reference).
 *
 * Solves a deterministic batch of 64 feasible bounded linear programs (24 decision variables
 * x 16 mixed constraints: 8 <= capacity, 4 >= demand, 4 = balance) repeated `scale * BASE_BATCHES`
 * rounds using a dense two-phase simplex tableau with Dantzig pricing + Bland anti-cycling
 * fallback and smallest-basis-index tie-breaking.
 *
 * Each LP is constructed around a strictly positive interior feasible witness x* > 0 with
 * strictly positive <= capacity rows, guaranteeing feasibility (Phase I objective = 0) and
 * boundedness (finite Phase II optimum z* = c^T x).
 *
 * Compile:
 *   gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
 *       benchmarks/c_vs_zed/opt_simplex_tableau/opt_simplex_tableau.c \
 *       -o /tmp/opt_simplex_tableau_c -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    LP_N = 24,
    LP_M = 16,
    M_LE = 8,
    M_GE = 4,
    M_EQ = 4,
    N_SLACK = M_LE + M_GE,
    N_ART = M_GE + M_EQ,
    N_REAL = LP_N + N_SLACK,
    N_TOT = LP_N + N_SLACK + N_ART,
    TAB_W = N_TOT + 1,
    TAB_H = LP_M + 1,
    RHS_COL = N_TOT,
    OBJ_ROW = LP_M,
    BATCH_SIZE = 64,
    BASE_BATCHES = 16,
    MAX_PIVOTS = 512,
    BLAND_AFTER = 128,
    LCG_MASK = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345
};

static const double EPS_RC = 1.0e-9;
static const double EPS_PIV = 1.0e-10;
static const double EPS_TIE = 1.0e-12;
static const double EPS_ZERO = 1.0e-14;
static const double SCALE_E6 = 1.0e6;
static const double SCALE_E9 = 1.0e9;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int status;
    int p1_pivots;
    int p2_pivots;
    double obj;
    double p1_obj;
    double max_pviol;
    double obj_gap;
} SolveResult;

static inline double abs_f64(double x) {
    return x < 0.0 ? -x : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)LCG_MASK;
}

static inline Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xffffffffu));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xffffffffu));
    uint64_t plo = xlo * 435u;
    uint64_t nhi = (xhi * 435u + xlo * 256u + (plo >> 32)) & 0xffffffffu;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 0xffffffffu);
    return out;
}

static int parse_pos_int(const char *s, int fallback) {
    if (!s || !*s) {
        return fallback;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; ++p) {
        if (*p < '0' || *p > '9') {
            return fallback;
        }
        acc = acc * 10 + (*p - '0');
        if (acc > 100000) {
            acc = 100000;
        }
    }
    return acc > 0 ? (int)acc : fallback;
}

static void pivot_tableau(double *tab, int *basis, int piv_r, int piv_c, int active_cols) {
    int piv_off = piv_r * TAB_W;
    double piv = tab[piv_off + piv_c];
    double inv_piv = 1.0 / piv;
    for (int j = 0; j < active_cols; ++j) {
        tab[piv_off + j] = tab[piv_off + j] * inv_piv;
    }
    tab[piv_off + RHS_COL] = tab[piv_off + RHS_COL] * inv_piv;
    tab[piv_off + piv_c] = 1.0;

    for (int i = 0; i < TAB_H; ++i) {
        if (i == piv_r) {
            continue;
        }
        int row_off = i * TAB_W;
        double f = tab[row_off + piv_c];
        if (abs_f64(f) > EPS_ZERO) {
            for (int j = 0; j < active_cols; ++j) {
                tab[row_off + j] = tab[row_off + j] - f * tab[piv_off + j];
            }
            tab[row_off + RHS_COL] = tab[row_off + RHS_COL] - f * tab[piv_off + RHS_COL];
        }
        tab[row_off + piv_c] = 0.0;
    }
    basis[piv_r] = piv_c;
}

static int choose_entering(const double *tab, int active_cols, int use_bland) {
    int obj_off = OBJ_ROW * TAB_W;
    if (use_bland) {
        for (int j = 0; j < active_cols; ++j) {
            if (tab[obj_off + j] < -EPS_RC) {
                return j;
            }
        }
        return -1;
    }
    int best_j = -1;
    double best_val = -EPS_RC;
    for (int j = 0; j < active_cols; ++j) {
        double v = tab[obj_off + j];
        if (v < best_val - EPS_TIE) {
            best_val = v;
            best_j = j;
        }
    }
    return best_j;
}

static int choose_leaving(const double *tab, const int *basis, int piv_c) {
    int best_r = -1;
    double best_ratio = 0.0;
    int best_bv = 1000000000;
    for (int i = 0; i < LP_M; ++i) {
        int row_off = i * TAB_W;
        double aij = tab[row_off + piv_c];
        if (aij > EPS_PIV) {
            double rhs = tab[row_off + RHS_COL];
            if (rhs < 0.0) {
                rhs = 0.0;
            }
            double ratio = rhs / aij;
            int bv = basis[i];
            if (best_r < 0 || ratio < best_ratio - EPS_TIE ||
                (abs_f64(ratio - best_ratio) <= EPS_TIE && bv < best_bv)) {
                best_r = i;
                best_ratio = ratio;
                best_bv = bv;
            }
        }
    }
    return best_r;
}

static int run_simplex_phase(double *tab, int *basis, int active_cols, int *out_pivots) {
    int pivots = 0;
    while (pivots < MAX_PIVOTS) {
        int use_bland = pivots >= BLAND_AFTER ? 1 : 0;
        int piv_c = choose_entering(tab, active_cols, use_bland);
        if (piv_c < 0) {
            *out_pivots = pivots;
            return 0;
        }
        int piv_r = choose_leaving(tab, basis, piv_c);
        if (piv_r < 0) {
            *out_pivots = pivots;
            return 1;
        }
        pivot_tableau(tab, basis, piv_r, piv_c, active_cols);
        pivots += 1;
    }
    *out_pivots = pivots;
    return 2;
}

static void generate_instance(
    int inst,
    int round_idx,
    double *a_buf,
    double *b_buf,
    double *c_buf,
    double *x_wit
) {
    int64_t rng = (int64_t)(1337 + inst * 7919 + round_idx * 104729) & (int64_t)LCG_MASK;

    for (int j = 0; j < LP_N; ++j) {
        rng = lcg_next(rng);
        x_wit[j] = 0.4 + (double)(rng % 15) * 0.1;
    }

    for (int j = 0; j < LP_N; ++j) {
        rng = lcg_next(rng);
        c_buf[j] = (double)((rng % 33) - 8) * 0.25;
    }

    for (int i = 0; i < LP_M; ++i) {
        int row_off = i * LP_N;
        double dot = 0.0;
        for (int j = 0; j < LP_N; ++j) {
            rng = lcg_next(rng);
            double aij = 0.0;
            if (i < M_LE) {
                aij = 0.25 + (double)(rng % 12) * 0.25;
            } else {
                int sel = (int)(rng % 100);
                if (sel < 65 || j == i || j == (i + 7) % LP_N) {
                    rng = lcg_next(rng);
                    aij = 0.25 + (double)(rng % 10) * 0.25;
                }
            }
            a_buf[row_off + j] = aij;
            dot += aij * x_wit[j];
        }
        rng = lcg_next(rng);
        if (i < M_LE) {
            double slack = 1.5 + (double)(rng % 13) * 0.25;
            b_buf[i] = dot + slack;
        } else if (i < M_LE + M_GE) {
            double frac = 0.65 + (double)(rng % 20) * 0.01;
            b_buf[i] = dot * frac;
        } else {
            b_buf[i] = dot;
        }
    }
}

static SolveResult solve_two_phase(
    const double *a_buf,
    const double *b_buf,
    const double *c_buf,
    double *tab,
    int *basis,
    double *x_sol
) {
    SolveResult res;
    res.status = 2;
    res.p1_pivots = 0;
    res.p2_pivots = 0;
    res.obj = 0.0;
    res.p1_obj = 0.0;
    res.max_pviol = 0.0;
    res.obj_gap = 0.0;

    for (int idx = 0; idx < TAB_H * TAB_W; ++idx) {
        tab[idx] = 0.0;
    }

    for (int i = 0; i < LP_M; ++i) {
        int row_off = i * TAB_W;
        int a_off = i * LP_N;
        for (int j = 0; j < LP_N; ++j) {
            tab[row_off + j] = a_buf[a_off + j];
        }
        tab[row_off + RHS_COL] = b_buf[i];
        if (i < M_LE) {
            int scol = LP_N + i;
            tab[row_off + scol] = 1.0;
            basis[i] = scol;
        } else if (i < M_LE + M_GE) {
            int k = i - M_LE;
            int scol = LP_N + M_LE + k;
            int acol = N_REAL + k;
            tab[row_off + scol] = -1.0;
            tab[row_off + acol] = 1.0;
            basis[i] = acol;
        } else {
            int k = i - (M_LE + M_GE);
            int acol = N_REAL + M_GE + k;
            tab[row_off + acol] = 1.0;
            basis[i] = acol;
        }
    }

    /* Phase I objective: maximize -sum(u_k) => initial row M has +1 on artificials, then subtract art rows. */
    int obj_off = OBJ_ROW * TAB_W;
    for (int k = 0; k < N_ART; ++k) {
        tab[obj_off + N_REAL + k] = 1.0;
    }
    for (int i = M_LE; i < LP_M; ++i) {
        int row_off = i * TAB_W;
        for (int j = 0; j < N_TOT; ++j) {
            tab[obj_off + j] = tab[obj_off + j] - tab[row_off + j];
        }
        tab[obj_off + RHS_COL] = tab[obj_off + RHS_COL] - tab[row_off + RHS_COL];
    }

    int p1_piv = 0;
    int st1 = run_simplex_phase(tab, basis, N_TOT, &p1_piv);
    res.p1_pivots = p1_piv;
    res.p1_obj = tab[obj_off + RHS_COL];
    if (st1 != 0 || abs_f64(res.p1_obj) > 1.0e-6) {
        res.status = 3;
        return res;
    }

    /* Drive out any degenerate artificial variables still in the basis. */
    for (int i = 0; i < LP_M; ++i) {
        if (basis[i] >= N_REAL) {
            int row_off = i * TAB_W;
            int best_c = -1;
            double best_abs = EPS_PIV;
            for (int j = 0; j < N_REAL; ++j) {
                double av = abs_f64(tab[row_off + j]);
                if (av > best_abs) {
                    best_abs = av;
                    best_c = j;
                }
            }
            if (best_c >= 0) {
                pivot_tableau(tab, basis, i, best_c, N_REAL);
                res.p1_pivots += 1;
            }
        }
    }

    /* Phase II objective: maximize c^T x => row M starts as -c_j, eliminate basic cols. */
    for (int j = 0; j < TAB_W; ++j) {
        tab[obj_off + j] = 0.0;
    }
    for (int j = 0; j < LP_N; ++j) {
        tab[obj_off + j] = -c_buf[j];
    }
    for (int i = 0; i < LP_M; ++i) {
        int bv = basis[i];
        if (bv < LP_N) {
            double f = tab[obj_off + bv];
            if (abs_f64(f) > EPS_ZERO) {
                int row_off = i * TAB_W;
                for (int j = 0; j < N_REAL; ++j) {
                    tab[obj_off + j] = tab[obj_off + j] - f * tab[row_off + j];
                }
                tab[obj_off + RHS_COL] = tab[obj_off + RHS_COL] - f * tab[row_off + RHS_COL];
            }
            tab[obj_off + bv] = 0.0;
        }
    }

    int p2_piv = 0;
    int st2 = run_simplex_phase(tab, basis, N_REAL, &p2_piv);
    res.p2_pivots = p2_piv;
    res.status = st2;
    res.obj = tab[obj_off + RHS_COL];

    for (int j = 0; j < LP_N; ++j) {
        x_sol[j] = 0.0;
    }
    for (int i = 0; i < LP_M; ++i) {
        int bv = basis[i];
        if (bv >= 0 && bv < LP_N) {
            x_sol[bv] = tab[i * TAB_W + RHS_COL];
        }
    }

    double max_pviol = 0.0;
    for (int j = 0; j < LP_N; ++j) {
        if (x_sol[j] < 0.0 && -x_sol[j] > max_pviol) {
            max_pviol = -x_sol[j];
        }
    }
    for (int i = 0; i < LP_M; ++i) {
        int a_off = i * LP_N;
        double lhs = 0.0;
        for (int j = 0; j < LP_N; ++j) {
            lhs += a_buf[a_off + j] * x_sol[j];
        }
        double viol = 0.0;
        if (i < M_LE) {
            viol = lhs - b_buf[i];
        } else if (i < M_LE + M_GE) {
            viol = b_buf[i] - lhs;
        } else {
            viol = abs_f64(lhs - b_buf[i]);
        }
        if (viol > max_pviol) {
            max_pviol = viol;
        }
    }
    double obj_chk = 0.0;
    for (int j = 0; j < LP_N; ++j) {
        obj_chk += c_buf[j] * x_sol[j];
    }
    res.max_pviol = max_pviol;
    res.obj_gap = abs_f64(obj_chk - res.obj);
    return res;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_batches = scale * BASE_BATCHES;

    double a_buf[LP_M * LP_N];
    double b_buf[LP_M];
    double c_buf[LP_N];
    double x_wit[LP_N];
    double tab[TAB_H * TAB_W];
    int basis[LP_M];
    double x_sol[LP_N];

    Hash64 h;
    h.hi = 3421674724u;
    h.lo = 2216829733u;

    int opt_count = 0;
    int total_p1 = 0;
    int total_p2 = 0;
    double obj_sum = 0.0;
    double batch0_obj_sum = 0.0;
    double max_pviol = 0.0;
    double max_gap = 0.0;

    for (int r = 0; r < n_batches; ++r) {
        for (int inst = 0; inst < BATCH_SIZE; ++inst) {
            generate_instance(inst, r, a_buf, b_buf, c_buf, x_wit);
            SolveResult sol = solve_two_phase(a_buf, b_buf, c_buf, tab, basis, x_sol);

            h = fnv_step(h, sol.status);
            h = fnv_step(h, sol.p1_pivots);
            h = fnv_step(h, sol.p2_pivots);
            h = fnv_step(h, round_i64(sol.obj * SCALE_E6));
            for (int i = 0; i < LP_M; ++i) {
                h = fnv_step(h, basis[i]);
            }
            for (int j = 0; j < LP_N; ++j) {
                h = fnv_step(h, round_i64(x_sol[j] * SCALE_E6));
            }

            if (sol.status == 0) {
                opt_count += 1;
            }
            total_p1 += sol.p1_pivots;
            total_p2 += sol.p2_pivots;
            obj_sum += sol.obj;
            if (r == 0) {
                batch0_obj_sum += sol.obj;
            }
            if (sol.max_pviol > max_pviol) {
                max_pviol = sol.max_pviol;
            }
            if (sol.obj_gap > max_gap) {
                max_gap = sol.obj_gap;
            }
        }
    }

    printf(
        "opt_simplex_tableau scale=%d batches=%d inst=%d dim=%dx%d opt=%d p1_piv=%d p2_piv=%d"
        " batch0_obj_e6=%lld obj_sum_e6=%lld max_pviol_e9=%lld max_gap_e9=%lld chk=%08x%08x\n",
        scale,
        n_batches,
        BATCH_SIZE,
        LP_N,
        LP_M,
        opt_count,
        total_p1,
        total_p2,
        (long long)round_i64(batch0_obj_sum * SCALE_E6),
        (long long)round_i64(obj_sum * SCALE_E6),
        (long long)round_i64(max_pviol * SCALE_E9),
        (long long)round_i64(max_gap * SCALE_E9),
        h.hi,
        h.lo
    );
    return 0;
}
