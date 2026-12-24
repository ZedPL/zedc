/*
 * Deterministic Revised Primal/Dual Simplex Linear Programming Benchmark (C99 Reference).
 *
 * Solves N * 16 deterministic 24-variable x 16-constraint linear programs (1x: N=1 -> 16 LPs,
 * 8x: N=8 -> 128 LPs — exact O(N) scaling):
 *   - Even LP IDs: primal-feasible maximization LPs (max c^T x s.t. A x <= b, x >= 0) solved
 *     via dense-tableau Primal Simplex with Bland's anti-cycling pivot rule.
 *   - Odd LP IDs: dual-feasible minimization LPs recast as max (-d)^T x s.t. (-G) x <= -h, x >= 0
 *     solved via dense-tableau Dual Simplex with Bland's anti-cycling pivot rule.
 *   - Post-solve verification against untouched (A, b, c): primal feasibility residual, dual
 *     feasibility residual, and primal-dual strong duality gap |c^T x - b^T y|.
 *   - Exact IEEE-754 64-bit FNV-1a checksum over primal/dual solutions, objectives, gaps, and
 *     pivot counts — 100% bit-identical to Pure-Zed simplex_lp.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_VARS = 24,
    M_CONS = 16,
    W_VARS = 40,
    COLS = 41,
    ROWS = 17,
    TAB_SIZE = 697,
    A_SIZE = 384,
    LPS_PER_SCALE = 16,
    MAX_PIVOTS = 512
};

static const double EPS = 1.0e-11;
static const double TIE_EPS = 1.0e-12;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline double abs_f64(double x) { return x < 0.0 ? 0.0 - x : x; }
static inline double max_f64(double a, double b) { return a > b ? a : b; }

static inline int64_t quant_round(double x, double sc) {
    double s = x * sc;
    return (int64_t)(s >= 0.0 ? s + 0.5 : s - 0.5);
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static inline uint64_t fnv64_f64(uint64_t h, double x) {
    if (x == 0.0) {
        return fnv64_u32(fnv64_u32(h, 0u), 0u);
    }
    uint64_t bits = 0;
    memcpy(&bits, &x, sizeof(bits));
    h = fnv64_u32(h, (uint32_t)(bits & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
}

static void fnv64_hex(uint64_t h, char out[17]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        out[i] = HEX[(h >> ((15 - i) * 4)) & 0xFu];
    }
    out[16] = '\0';
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char ch = s[i];
        if (ch < '0' || ch > '9' || acc > 1000000) {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(ch - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

static void gen_lp(double *a, double *b, double *c, double *tab, int *basis, int lp_id) {
    int is_dual = lp_id & 1;
    double sign = is_dual ? -1.0 : 1.0;
    int64_t sd = (104729LL + (int64_t)lp_id * 2654435LL) & 2147483647LL;

    for (int idx = 0; idx < TAB_SIZE; idx++) {
        tab[idx] = 0.0;
    }

    for (int i = 0; i < M_CONS; i++) {
        int a_row = i * N_VARS;
        int t_row = i * COLS;
        for (int j = 0; j < N_VARS; j++) {
            sd = lcg_next(sd);
            double u = (double)((sd >> 15) & 65535) / 65536.0;
            double diag = ((j & 15) == i) ? 1.5 : 0.0;
            double val = sign * (0.25 + 3.0 * u + diag);
            a[a_row + j] = val;
            tab[t_row + j] = val;
        }
        tab[t_row + N_VARS + i] = 1.0;
        sd = lcg_next(sd);
        double ub = (double)((sd >> 15) & 65535) / 65536.0;
        double bi = sign * (12.0 + 18.0 * ub + 0.5 * (double)(i + 1));
        b[i] = bi;
        tab[t_row + W_VARS] = bi;
        basis[i] = N_VARS + i;
    }

    int obj_row = M_CONS * COLS;
    for (int j = 0; j < N_VARS; j++) {
        sd = lcg_next(sd);
        double uc = (double)((sd >> 15) & 65535) / 65536.0;
        double cj = sign * (1.0 + 9.0 * uc + 0.125 * (double)(j & 7));
        c[j] = cj;
        tab[obj_row + j] = 0.0 - cj;
    }
}

static void pivot_tableau(double *tab, int *basis, int r, int e) {
    int prow = r * COLS;
    double inv_piv = 1.0 / tab[prow + e];
    for (int j = 0; j < COLS; j++) {
        tab[prow + j] = tab[prow + j] * inv_piv;
    }
    tab[prow + e] = 1.0;

    for (int i = 0; i < ROWS; i++) {
        if (i != r) {
            int irow = i * COLS;
            double factor = tab[irow + e];
            if (factor != 0.0) {
                for (int j = 0; j < COLS; j++) {
                    tab[irow + j] = tab[irow + j] - factor * tab[prow + j];
                }
                tab[irow + e] = 0.0;
            }
        }
    }
    basis[r] = e;
}

static int find_dual_leave_row(const double *tab, const int *basis) {
    int best_r = -1;
    int best_b = 1000000;
    for (int i = 0; i < M_CONS; i++) {
        double rhs = tab[i * COLS + W_VARS];
        if (rhs < 0.0 - EPS && basis[i] < best_b) {
            best_b = basis[i];
            best_r = i;
        }
    }
    return best_r;
}

static int find_dual_enter_col(const double *tab, int r) {
    int prow = r * COLS;
    int obj_row = M_CONS * COLS;
    int best_e = -1;
    double best_ratio = 1.0e300;
    for (int j = 0; j < W_VARS; j++) {
        double a_rj = tab[prow + j];
        if (a_rj < 0.0 - EPS) {
            double ratio = tab[obj_row + j] / (0.0 - a_rj);
            if (best_e < 0 || ratio < best_ratio - TIE_EPS) {
                best_ratio = ratio;
                best_e = j;
            }
        }
    }
    return best_e;
}

static int find_primal_enter_col(const double *tab) {
    int obj_row = M_CONS * COLS;
    for (int j = 0; j < W_VARS; j++) {
        if (tab[obj_row + j] < 0.0 - EPS) {
            return j;
        }
    }
    return -1;
}

static int find_primal_leave_row(const double *tab, const int *basis, int e) {
    int best_r = -1;
    double best_ratio = 1.0e300;
    int best_b = 1000000;
    for (int i = 0; i < M_CONS; i++) {
        double a_ie = tab[i * COLS + e];
        if (a_ie > EPS) {
            double ratio = tab[i * COLS + W_VARS] / a_ie;
            if (best_r < 0 || ratio < best_ratio - TIE_EPS ||
                (abs_f64(ratio - best_ratio) <= TIE_EPS && basis[i] < best_b)) {
                best_ratio = ratio;
                best_b = basis[i];
                best_r = i;
            }
        }
    }
    return best_r;
}

typedef struct {
    int status;
    int primal_pivots;
    int dual_pivots;
} SolveResult;

static SolveResult solve_lp(double *tab, int *basis, int is_dual) {
    SolveResult res = {0, 0, 0};
    if (is_dual) {
        for (int it = 0; it < MAX_PIVOTS; it++) {
            int r = find_dual_leave_row(tab, basis);
            if (r < 0) {
                res.status = 1;
                return res;
            }
            int e = find_dual_enter_col(tab, r);
            if (e < 0) {
                res.status = 2;
                return res;
            }
            pivot_tableau(tab, basis, r, e);
            res.dual_pivots++;
        }
        return res;
    }
    for (int it = 0; it < MAX_PIVOTS; it++) {
        int e = find_primal_enter_col(tab);
        if (e < 0) {
            res.status = 1;
            return res;
        }
        int r = find_primal_leave_row(tab, basis, e);
        if (r < 0) {
            res.status = 3;
            return res;
        }
        pivot_tableau(tab, basis, r, e);
        res.primal_pivots++;
    }
    return res;
}

typedef struct {
    double p_obj;
    double d_obj;
    double gap;
    double p_viol;
    double d_viol;
} VerifyResult;

static VerifyResult verify_lp(const double *a, const double *b, const double *c,
                              const double *tab, const int *basis, double *x, double *y) {
    for (int j = 0; j < N_VARS; j++) {
        x[j] = 0.0;
    }
    for (int i = 0; i < M_CONS; i++) {
        int bv = basis[i];
        if (bv >= 0 && bv < N_VARS) {
            x[bv] = tab[i * COLS + W_VARS];
        }
    }
    int obj_row = M_CONS * COLS;
    for (int i = 0; i < M_CONS; i++) {
        y[i] = tab[obj_row + N_VARS + i];
    }

    double p_viol = 0.0;
    double p_obj = 0.0;
    for (int j = 0; j < N_VARS; j++) {
        if (x[j] < 0.0) {
            p_viol = max_f64(p_viol, 0.0 - x[j]);
        }
        p_obj += c[j] * x[j];
    }
    for (int i = 0; i < M_CONS; i++) {
        double ax = 0.0;
        int a_row = i * N_VARS;
        for (int j = 0; j < N_VARS; j++) {
            ax += a[a_row + j] * x[j];
        }
        double v = ax - b[i];
        if (v > p_viol) {
            p_viol = v;
        }
    }

    double d_viol = 0.0;
    double d_obj = 0.0;
    for (int i = 0; i < M_CONS; i++) {
        if (y[i] < 0.0) {
            d_viol = max_f64(d_viol, 0.0 - y[i]);
        }
        d_obj += b[i] * y[i];
    }
    for (int j = 0; j < N_VARS; j++) {
        double aty = 0.0;
        for (int i = 0; i < M_CONS; i++) {
            aty += a[i * N_VARS + j] * y[i];
        }
        double v = c[j] - aty;
        if (v > d_viol) {
            d_viol = v;
        }
    }

    VerifyResult vr;
    vr.p_obj = p_obj;
    vr.d_obj = d_obj;
    vr.gap = abs_f64(p_obj - d_obj);
    vr.p_viol = p_viol;
    vr.d_viol = d_viol;
    return vr;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_lps = scale * LPS_PER_SCALE;

    double a[A_SIZE];
    double b[M_CONS];
    double c[N_VARS];
    double tab[TAB_SIZE];
    int basis[M_CONS];
    double x[N_VARS];
    double y[M_CONS];

    int optimal_count = 0;
    int primal_pivots = 0;
    int dual_pivots = 0;
    double obj_sum = 0.0;
    double max_gap = 0.0;
    double max_pviol = 0.0;
    double max_dviol = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int lp = 0; lp < n_lps; lp++) {
        gen_lp(a, b, c, tab, basis, lp);
        SolveResult sr = solve_lp(tab, basis, lp & 1);
        VerifyResult vr = verify_lp(a, b, c, tab, basis, x, y);

        if (sr.status == 1) {
            optimal_count++;
        }
        primal_pivots += sr.primal_pivots;
        dual_pivots += sr.dual_pivots;
        obj_sum += vr.p_obj;
        max_gap = max_f64(max_gap, vr.gap);
        max_pviol = max_f64(max_pviol, vr.p_viol);
        max_dviol = max_f64(max_dviol, vr.d_viol);

        h = fnv64_u32(h, (uint32_t)sr.status);
        h = fnv64_u32(h, (uint32_t)(sr.primal_pivots + sr.dual_pivots));
        h = fnv64_f64(h, vr.p_obj);
        h = fnv64_f64(h, vr.d_obj);
        for (int j = 0; j < N_VARS; j++) {
            h = fnv64_f64(h, x[j]);
        }
        for (int i = 0; i < M_CONS; i++) {
            h = fnv64_f64(h, y[i]);
        }
    }

    h = fnv64_f64(h, obj_sum);
    h = fnv64_f64(h, max_gap);
    h = fnv64_f64(h, max_pviol);
    h = fnv64_f64(h, max_dviol);

    char hex[17];
    fnv64_hex(h, hex);
    printf("simplex_lp scale=%d lps=%d vars=%d cons=%d opt=%d p_piv=%d d_piv=%d\n",
           scale, n_lps, N_VARS, M_CONS, optimal_count, primal_pivots, dual_pivots);
    printf("result obj_sum_e6=%lld max_gap_e15=%lld max_pviol_e15=%lld max_dviol_e15=%lld fnv64=%s\n",
           (long long)quant_round(obj_sum, 1.0e6),
           (long long)quant_round(max_gap, 1.0e15),
           (long long)quant_round(max_pviol, 1.0e15),
           (long long)quant_round(max_dviol, 1.0e15),
           hex);
    return 0;
}
