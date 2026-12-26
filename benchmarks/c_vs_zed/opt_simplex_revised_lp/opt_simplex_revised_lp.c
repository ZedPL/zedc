/*
 * Revised Simplex Linear Programming Solver with Bland Anti-Cycling Pivot Selection
 *
 * Solves `scale * LPS_PER_SCALE` structured linear programs in standard equality form:
 *   max  c^T x   s.t.  A x + s = b,  x >= 0, s >= 0   (m = 32 constraints, n = 48 vars, n+m = 80)
 *
 * Pipeline per LP instance:
 *   1. Deterministic structured LP generation with mixed-sign balance rows, strictly positive
 *      aggregate capacity rows (guaranteeing primal feasibility and compactness), and exact
 *      zero-RHS degenerate rows to exercise Bland anti-cycling tie-breaking
 *   2. Revised Simplex Phase II starting from the slack basis B = {n, ..., n+m-1}, B^-1 = I_m:
 *        - BTRAN: dual multipliers y^T = c_B^T B^-1
 *        - Bland pricing: smallest nonbasic variable index j with reduced cost c_j - y^T A_{:,j} > eps
 *        - FTRAN: pivot column d = B^-1 A_{:,e}
 *        - Bland ratio test: minimum ratio x_{B,i}/d_i breaking ties by smallest basic variable index
 *        - Rank-1 elementary basis inverse update on B^-1 + primal basic vector update
 *        - Periodic exact Gauss-Jordan basis reinversion (partial pivoting) every 16 pivots
 *   3. Exact primal/dual KKT verification (primal residual, dual residual, strong duality gap)
 *      and split-limb 64-bit FNV-1a digest matching Zed (`opt_simplex_revised_lp.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    M = 32,
    N = 48,
    NVAR = 80,
    MAX_PIVOTS = 512,
    REINV_EVERY = 16,
    LPS_PER_SCALE = 256,
    LCG_MASK = 2147483647
};

static const double INV_2P31 = 1.0 / 2147483648.0;
static const double EPS_RC = 1.0e-9;
static const double EPS_PIV = 1.0e-10;
static const double EPS_TIE = 1.0e-11;
static const double EPS_ZERO = 1.0e-12;
static const double EPS_SING = 1.0e-12;
static const double HUGE_LP = 1.0e30;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t status;
    int64_t pivots;
    int64_t degen_pivots;
    int64_t bland_ties;
    int64_t reinvs;
    double obj;
    double dual_obj;
    double primal_res;
    double dual_res;
    double gap;
    Hash64 fnv;
} SolveRes;

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static inline double lcg_u01(int64_t s) {
    return (double)s * INV_2P31;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t b = ((uint64_t)v >> (k * 8)) & 255ULL;
        uint64_t x = (uint64_t)lo ^ b;
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & 4294967295ULL;
        hi = (uint32_t)nhi;
        lo = (uint32_t)(p & 4294967295ULL);
    }
    Hash64 out = {hi, lo};
    return out;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
    }
    if (argc > 1) return parse_pos_int(argv[1], 1);
    return 1;
}

static void gen_lp(int inst_idx, double *a_col, double *rhs, double *c) {
    int64_t s = lcg_next(((int64_t)135792468 + (int64_t)inst_idx * 104729LL) & (int64_t)LCG_MASK);
    for (int j = 0; j < N; j++) {
        for (int i = 0; i < M; i++) {
            s = lcg_next(s);
            double u = lcg_u01(s);
            double v = 0.0;
            if (i >= M - 4) {
                v = 0.5 + u * 2.0;
            } else {
                s = lcg_next(s);
                double w = lcg_u01(s);
                if (((i + j) % 5) == 0 || w < 0.45) {
                    if (i < 6 && u < 0.35) {
                        v = -0.25 - u * 1.5;
                    } else {
                        v = 0.25 + u * 2.5;
                    }
                }
            }
            a_col[j * M + i] = v;
        }
    }
    for (int i_s = 0; i_s < M; i_s++) {
        int col = N + i_s;
        for (int i = 0; i < M; i++) {
            a_col[col * M + i] = (i == i_s) ? 1.0 : 0.0;
        }
    }
    for (int i = 0; i < M; i++) {
        s = lcg_next(s);
        double u = lcg_u01(s);
        if (i >= M - 4) {
            rhs[i] = 18.0 + u * 14.0;
        } else if (i < 4 && (((inst_idx + i) % 2) == 0)) {
            rhs[i] = 0.0;
        } else {
            rhs[i] = 2.0 + u * 12.0;
        }
    }
    for (int j = 0; j < N; j++) {
        s = lcg_next(s);
        double u = lcg_u01(s);
        c[j] = -1.5 + u * 11.5;
    }
    for (int j = N; j < NVAR; j++) {
        c[j] = 0.0;
    }
}

static int reinvert_basis(
    const double *a_col,
    const int *basis,
    const double *rhs,
    double *b_inv,
    double *xb
) {
    double mat[M * M];
    double inv[M * M];
    for (int row = 0; row < M; row++) {
        for (int col = 0; col < M; col++) {
            mat[row * M + col] = a_col[basis[col] * M + row];
            inv[row * M + col] = (row == col) ? 1.0 : 0.0;
        }
    }
    for (int col = 0; col < M; col++) {
        int piv_row = col;
        double best_abs = fabs_d(mat[col * M + col]);
        for (int r = col + 1; r < M; r++) {
            double v = fabs_d(mat[r * M + col]);
            if (v > best_abs) {
                best_abs = v;
                piv_row = r;
            }
        }
        if (best_abs <= EPS_SING) {
            return 0;
        }
        if (piv_row != col) {
            for (int k = 0; k < M; k++) {
                double t1 = mat[col * M + k];
                mat[col * M + k] = mat[piv_row * M + k];
                mat[piv_row * M + k] = t1;
                double t2 = inv[col * M + k];
                inv[col * M + k] = inv[piv_row * M + k];
                inv[piv_row * M + k] = t2;
            }
        }
        double inv_p = 1.0 / mat[col * M + col];
        for (int k = 0; k < M; k++) {
            mat[col * M + k] *= inv_p;
            inv[col * M + k] *= inv_p;
        }
        for (int r = 0; r < M; r++) {
            if (r == col) continue;
            double fac = mat[r * M + col];
            if (fac != 0.0) {
                for (int k = 0; k < M; k++) {
                    mat[r * M + k] -= fac * mat[col * M + k];
                    inv[r * M + k] -= fac * inv[col * M + k];
                }
            }
        }
    }
    for (int i = 0; i < M * M; i++) {
        b_inv[i] = inv[i];
    }
    for (int i = 0; i < M; i++) {
        double acc = 0.0;
        for (int k = 0; k < M; k++) {
            acc += b_inv[i * M + k] * rhs[k];
        }
        xb[i] = (acc < 0.0 && acc > -EPS_ZERO) ? 0.0 : acc;
    }
    return 1;
}

static void compute_dual(const double *c, const int *basis, const double *b_inv, double *y) {
    for (int k = 0; k < M; k++) {
        double acc = 0.0;
        for (int i = 0; i < M; i++) {
            acc += c[basis[i]] * b_inv[i * M + k];
        }
        y[k] = acc;
    }
}

static SolveRes solve_lp(int inst_idx, Hash64 h0) {
    double a_col[NVAR * M];
    double rhs[M];
    double c[NVAR];
    double b_inv[M * M];
    double xb[M];
    double y[M];
    double d[M];
    int basis[M];
    int in_basis[NVAR];

    gen_lp(inst_idx, a_col, rhs, c);

    for (int i = 0; i < M; i++) {
        basis[i] = N + i;
        xb[i] = rhs[i];
        for (int k = 0; k < M; k++) {
            b_inv[i * M + k] = (i == k) ? 1.0 : 0.0;
        }
    }
    for (int j = 0; j < NVAR; j++) {
        in_basis[j] = (j >= N) ? 1 : 0;
    }

    int64_t status = 0;
    int64_t pivots = 0;
    int64_t degen_pivots = 0;
    int64_t bland_ties = 0;
    int64_t reinvs = 0;

    for (int iter = 0; iter < MAX_PIVOTS && status == 0; iter++) {
        compute_dual(c, basis, b_inv, y);

        int enter = -1;
        for (int j = 0; j < NVAR && enter < 0; j++) {
            if (in_basis[j] == 0) {
                double dot = 0.0;
                int base = j * M;
                for (int i = 0; i < M; i++) {
                    dot += y[i] * a_col[base + i];
                }
                double rc = c[j] - dot;
                if (rc > EPS_RC) {
                    enter = j;
                }
            }
        }
        if (enter < 0) {
            status = 1;
            break;
        }

        int e_base = enter * M;
        for (int i = 0; i < M; i++) {
            double acc = 0.0;
            int r_base = i * M;
            for (int k = 0; k < M; k++) {
                acc += b_inv[r_base + k] * a_col[e_base + k];
            }
            d[i] = acc;
        }

        int leave = -1;
        double best_ratio = HUGE_LP;
        int best_bvar = NVAR + 1;
        for (int i = 0; i < M; i++) {
            double di = d[i];
            if (di > EPS_PIV) {
                double xi = xb[i] > 0.0 ? xb[i] : 0.0;
                double ratio = xi / di;
                int bvar = basis[i];
                if (leave < 0) {
                    leave = i;
                    best_ratio = ratio;
                    best_bvar = bvar;
                } else if (ratio < best_ratio - EPS_TIE) {
                    leave = i;
                    best_ratio = ratio;
                    best_bvar = bvar;
                } else if (fabs_d(ratio - best_ratio) <= EPS_TIE) {
                    bland_ties++;
                    if (bvar < best_bvar) {
                        leave = i;
                        best_ratio = ratio;
                        best_bvar = bvar;
                    }
                }
            }
        }
        if (leave < 0) {
            status = 2;
            break;
        }

        double piv_val = d[leave];
        double step = xb[leave] > 0.0 ? (xb[leave] / piv_val) : 0.0;
        if (step <= EPS_ZERO) {
            degen_pivots++;
        }
        for (int i = 0; i < M; i++) {
            if (i == leave) {
                xb[i] = step;
            } else {
                double nv = xb[i] - d[i] * step;
                xb[i] = (nv < 0.0 && nv > -EPS_ZERO) ? 0.0 : nv;
            }
        }

        double inv_p = 1.0 / piv_val;
        int l_base = leave * M;
        for (int k = 0; k < M; k++) {
            b_inv[l_base + k] *= inv_p;
        }
        for (int i = 0; i < M; i++) {
            if (i == leave) continue;
            double fac = d[i];
            if (fac != 0.0) {
                int r_base = i * M;
                for (int k = 0; k < M; k++) {
                    b_inv[r_base + k] -= fac * b_inv[l_base + k];
                }
            }
        }

        int old_var = basis[leave];
        in_basis[old_var] = 0;
        in_basis[enter] = 1;
        basis[leave] = enter;
        pivots++;

        if ((pivots % REINV_EVERY) == 0) {
            if (reinvert_basis(a_col, basis, rhs, b_inv, xb)) {
                reinvs++;
            } else {
                status = 3;
                break;
            }
        }
    }

    compute_dual(c, basis, b_inv, y);

    double obj = 0.0;
    double dual_obj = 0.0;
    for (int i = 0; i < M; i++) {
        obj += c[basis[i]] * xb[i];
        dual_obj += y[i] * rhs[i];
    }
    double gap = fabs_d(obj - dual_obj);

    double primal_res = 0.0;
    for (int i = 0; i < M; i++) {
        double lhs = 0.0;
        for (int k = 0; k < M; k++) {
            lhs += a_col[basis[k] * M + i] * xb[k];
        }
        double err = fabs_d(lhs - rhs[i]);
        if (err > primal_res) primal_res = err;
    }

    double dual_res = 0.0;
    for (int j = 0; j < NVAR; j++) {
        double dot = 0.0;
        int base = j * M;
        for (int i = 0; i < M; i++) {
            dot += y[i] * a_col[base + i];
        }
        double viol = c[j] - dot;
        if (viol > dual_res) dual_res = viol;
    }

    Hash64 h = fnv64_i64(h0, status);
    h = fnv64_i64(h, pivots);
    h = fnv64_i64(h, degen_pivots);
    h = fnv64_i64(h, bland_ties);
    h = fnv64_i64(h, reinvs);
    for (int i = 0; i < M; i++) {
        h = fnv64_i64(h, (int64_t)basis[i]);
    }
    h = fnv64_i64(h, round_i64(obj * 1000000.0));
    h = fnv64_i64(h, round_i64(dual_obj * 1000000.0));
    h = fnv64_i64(h, round_i64(primal_res * 1000000000.0));
    h = fnv64_i64(h, round_i64(dual_res * 1000000000.0));

    SolveRes res = {
        status, pivots, degen_pivots, bland_ties, reinvs,
        obj, dual_obj, primal_res, dual_res, gap, h
    };
    return res;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int total_lps = scale * LPS_PER_SCALE;

    int64_t optimal = 0;
    int64_t pivots = 0;
    int64_t degen_pivots = 0;
    int64_t bland_ties = 0;
    int64_t reinvs = 0;
    double sum_obj = 0.0;
    double max_primal_res = 0.0;
    double max_dual_res = 0.0;
    double max_gap = 0.0;
    Hash64 fnv = {3421674724U, 2216829733U};

    for (int idx = 0; idx < total_lps; idx++) {
        SolveRes r = solve_lp(idx, fnv);
        if (r.status == 1) optimal++;
        pivots += r.pivots;
        degen_pivots += r.degen_pivots;
        bland_ties += r.bland_ties;
        reinvs += r.reinvs;
        sum_obj += r.obj;
        if (r.primal_res > max_primal_res) max_primal_res = r.primal_res;
        if (r.dual_res > max_dual_res) max_dual_res = r.dual_res;
        if (r.gap > max_gap) max_gap = r.gap;
        fnv = r.fnv;
    }

    printf(
        "opt_simplex_revised_lp scale=%d lps=%d m=%d n=%d reinv_every=%d\n"
        "simplex optimal=%lld pivots=%lld degen=%lld bland_ties=%lld reinvs=%lld\n"
        "kkt sum_obj_e4=%lld max_pres_e12=%lld max_dres_e12=%lld max_gap_e12=%lld fnv64=%08x%08x\n",
        scale,
        total_lps,
        M,
        N,
        REINV_EVERY,
        (long long)optimal,
        (long long)pivots,
        (long long)degen_pivots,
        (long long)bland_ties,
        (long long)reinvs,
        (long long)round_i64(sum_obj * 10000.0),
        (long long)round_i64(max_primal_res * 1000000000000.0),
        (long long)round_i64(max_dual_res * 1000000000000.0),
        (long long)round_i64(max_gap * 1000000000000.0),
        fnv.hi,
        fnv.lo
    );
    return 0;
}
