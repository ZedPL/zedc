/* Dual Simplex LP Solver with Steepest-Edge Pricing and Forrest-Tomlin Eta-File LU Updates (C99).
 *
 * Solves standard-form minimization linear programs:
 *   minimize   c^T x
 *   subject to A x + s = b,   x >= 0, s >= 0
 * where c >= 0 (initial slack basis B = I_m is dual-feasible) and covering rows have b_i < 0
 * (primal-infeasible).
 *
 * Algorithmic components:
 *   - Dual steepest-edge row pricing (Forrest-Goldfarb 1992 exact beta_i = ||rho_i||_2^2 updates)
 *   - Dual ratio test with deterministic smallest-index tie-breaking
 *   - Dense P*B = L*U factorization with partial pivoting
 *   - Forrest-Tomlin (1972) cyclic row/column shift + row-spike elimination eta-file updates
 *   - Periodic LU refactorization + primal/dual residual & strong-duality verification
 *
 * Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define LP_M 48
#define LP_N 72
#define LP_TOT (LP_N + LP_M)
#define LP_M_COV 32
#define BASE_INSTANCES 64
#define MAX_PIVOTS 2048
#define MAX_ETA 12

#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL

#define EPS_FEAS 1.0e-8
#define EPS_PIV 1.0e-9
#define EPS_U_PIV 1.0e-7
#define EPS_BETA 1.0e-12
#define EPS_DUAL_CLAMP 1.0e-10
#define SCALE_E6 1.0e6
#define SCALE_E9 1.0e9

typedef struct {
    double lu_l[LP_M * LP_M];
    double lu_u[LP_M * LP_M];
    double eta_mu[MAX_ETA * LP_M];
    int eta_s[MAX_ETA];
    int row_perm[LP_M];
    int col_perm[LP_M];
    int inv_col_perm[LP_M];
    int n_eta;

    int basis[LP_M];
    int is_basic[LP_TOT];
    double xb[LP_M];
    double beta[LP_M];
    double rc[LP_TOT];
    double y[LP_M];
    double rho[LP_M];
    double tau[LP_M];
    double alpha[LP_M];
    double u_spike[LP_M];
    double piv_row[LP_TOT];
    double tmp[LP_M];
    double x_sol[LP_N];
} DualWs;

typedef struct {
    int status;
    int pivots;
    int ft_updates;
    int refacts;
    double obj_p;
    double obj_d;
    double dual_gap;
    double max_pviol;
    double max_dviol;
} SolveRes;

static int64_t lcg_next(int64_t s) {
    return (s * LCG_MUL + LCG_INC) & LCG_MASK;
}

static double lcg_unit(int64_t s) {
    return (double)(s & 65535LL) / 65536.0;
}

static int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static void get_col(int m, int n, const double *a, int var, double *dst) {
    if (var < n) {
        int base = var * m;
        for (int i = 0; i < m; i++) {
            dst[i] = a[base + i];
        }
    } else {
        int row = var - n;
        for (int i = 0; i < m; i++) {
            dst[i] = (i == row) ? 1.0 : 0.0;
        }
    }
}

static double col_cost(int n, const double *c, int var) {
    return (var < n) ? c[var] : 0.0;
}

static int lu_refactor(int m, int n, const double *a, DualWs *ws) {
    for (int i = 0; i < m; i++) {
        ws->row_perm[i] = i;
        ws->col_perm[i] = i;
        ws->inv_col_perm[i] = i;
        for (int j = 0; j < m; j++) {
            ws->lu_l[i * m + j] = (i == j) ? 1.0 : 0.0;
            ws->lu_u[i * m + j] = 0.0;
        }
    }
    for (int k = 0; k < m; k++) {
        int var = ws->basis[k];
        if (var < n) {
            int base = var * m;
            for (int i = 0; i < m; i++) {
                ws->lu_u[i * m + k] = a[base + i];
            }
        } else {
            ws->lu_u[(var - n) * m + k] = 1.0;
        }
    }

    for (int k = 0; k < m; k++) {
        int piv = k;
        double best = fabs(ws->lu_u[k * m + k]);
        for (int i = k + 1; i < m; i++) {
            double v = fabs(ws->lu_u[i * m + k]);
            if (v > best) {
                best = v;
                piv = i;
            }
        }
        if (best < 1.0e-12) {
            ws->n_eta = 0;
            return 0;
        }
        if (piv != k) {
            int tp = ws->row_perm[k];
            ws->row_perm[k] = ws->row_perm[piv];
            ws->row_perm[piv] = tp;
            for (int c = k; c < m; c++) {
                double tu = ws->lu_u[k * m + c];
                ws->lu_u[k * m + c] = ws->lu_u[piv * m + c];
                ws->lu_u[piv * m + c] = tu;
            }
            for (int c = 0; c < k; c++) {
                double tl = ws->lu_l[k * m + c];
                ws->lu_l[k * m + c] = ws->lu_l[piv * m + c];
                ws->lu_l[piv * m + c] = tl;
            }
        }
        double diag = ws->lu_u[k * m + k];
        for (int i = k + 1; i < m; i++) {
            double mult = ws->lu_u[i * m + k] / diag;
            ws->lu_l[i * m + k] = mult;
            ws->lu_u[i * m + k] = 0.0;
            for (int c = k + 1; c < m; c++) {
                ws->lu_u[i * m + c] -= mult * ws->lu_u[k * m + c];
            }
        }
    }
    ws->n_eta = 0;
    return 1;
}

static void ftran_core(int m, DualWs *ws, const double *rhs, double *spike_out, double *sol_out) {
    double *w = ws->tmp;
    for (int i = 0; i < m; i++) {
        w[i] = rhs[ws->row_perm[i]];
    }
    for (int i = 0; i < m; i++) {
        double s = w[i];
        int row_off = i * m;
        for (int j = 0; j < i; j++) {
            s -= ws->lu_l[row_off + j] * w[j];
        }
        w[i] = s;
    }
    for (int t = 0; t < ws->n_eta; t++) {
        int s_idx = ws->eta_s[t];
        double t0 = w[s_idx];
        for (int j = s_idx; j < m - 1; j++) {
            w[j] = w[j + 1];
        }
        int mu_off = t * m;
        double acc = t0;
        for (int j = s_idx; j < m - 1; j++) {
            acc -= ws->eta_mu[mu_off + j] * w[j];
        }
        w[m - 1] = acc;
    }
    if (spike_out != NULL) {
        for (int i = 0; i < m; i++) {
            spike_out[i] = w[i];
        }
    }
    for (int i = m - 1; i >= 0; i--) {
        double s = w[i];
        int row_off = i * m;
        for (int c = i + 1; c < m; c++) {
            s -= ws->lu_u[row_off + c] * w[c];
        }
        w[i] = s / ws->lu_u[row_off + i];
    }
    for (int c = 0; c < m; c++) {
        sol_out[ws->col_perm[c]] = w[c];
    }
}

static void btran_core(int m, DualWs *ws, const double *rhs, double *sol_out) {
    double *w = ws->tmp;
    for (int c = 0; c < m; c++) {
        w[c] = rhs[ws->col_perm[c]];
    }
    for (int j = 0; j < m; j++) {
        int row_off = j * m;
        double vj = w[j] / ws->lu_u[row_off + j];
        w[j] = vj;
        for (int c = j + 1; c < m; c++) {
            w[c] -= ws->lu_u[row_off + c] * vj;
        }
    }
    for (int t = ws->n_eta - 1; t >= 0; t--) {
        int s_idx = ws->eta_s[t];
        int mu_off = t * m;
        double vm = w[m - 1];
        for (int j = s_idx; j < m - 1; j++) {
            w[j] -= ws->eta_mu[mu_off + j] * vm;
        }
        for (int j = m - 1; j > s_idx; j--) {
            w[j] = w[j - 1];
        }
        w[s_idx] = vm;
    }
    for (int i = m - 1; i >= 0; i--) {
        double vi = w[i];
        int row_off = i * m;
        for (int j = 0; j < i; j++) {
            w[j] -= ws->lu_l[row_off + j] * vi;
        }
    }
    for (int i = 0; i < m; i++) {
        sol_out[ws->row_perm[i]] = w[i];
    }
}

/* Forrest-Tomlin update replacing basis position r with pre-transformed spike u_spike.
 * Returns 1 if update succeeded, 0 if refactorization is required.
 */
static int forrest_tomlin_update(int m, DualWs *ws, int r) {
    if (ws->n_eta >= MAX_ETA) {
        return 0;
    }
    int s = ws->inv_col_perm[r];
    /* Step 1: Cyclic column shift s..m-1 left by 1, inserting u_spike into column m-1 */
    for (int i = 0; i < m; i++) {
        int row_off = i * m;
        for (int c = s; c < m - 1; c++) {
            ws->lu_u[row_off + c] = ws->lu_u[row_off + c + 1];
        }
        ws->lu_u[row_off + (m - 1)] = ws->u_spike[i];
    }
    for (int c = s; c < m - 1; c++) {
        int bidx = ws->col_perm[c + 1];
        ws->col_perm[c] = bidx;
        ws->inv_col_perm[bidx] = c;
    }
    ws->col_perm[m - 1] = r;
    ws->inv_col_perm[r] = m - 1;

    /* Step 2: Cyclic row shift s..m-1 up by 1, moving row spike to row m-1 */
    for (int c = 0; c < m; c++) {
        ws->tmp[c] = ws->lu_u[s * m + c];
    }
    for (int i = s; i < m - 1; i++) {
        int dst = i * m;
        int src = (i + 1) * m;
        for (int c = 0; c < m; c++) {
            ws->lu_u[dst + c] = ws->lu_u[src + c];
        }
    }
    int last_off = (m - 1) * m;
    for (int c = 0; c < m; c++) {
        ws->lu_u[last_off + c] = ws->tmp[c];
    }

    /* Step 3: Eliminate row spike in row m-1 across columns s..m-2, recording eta multipliers */
    int t = ws->n_eta;
    int mu_off = t * m;
    ws->eta_s[t] = s;
    for (int j = 0; j < s; j++) {
        ws->eta_mu[mu_off + j] = 0.0;
    }
    for (int j = s; j < m - 1; j++) {
        double mult = ws->lu_u[last_off + j] / ws->lu_u[j * m + j];
        ws->eta_mu[mu_off + j] = mult;
        ws->lu_u[last_off + j] = 0.0;
        int j_off = j * m;
        for (int c = j + 1; c < m; c++) {
            ws->lu_u[last_off + c] -= mult * ws->lu_u[j_off + c];
        }
    }
    ws->eta_mu[mu_off + (m - 1)] = 0.0;
    ws->n_eta = t + 1;

    if (fabs(ws->lu_u[last_off + (m - 1)]) < EPS_U_PIV) {
        return 0;
    }
    return 1;
}

static void refresh_state(int m, int n, const double *a, const double *b, const double *c, DualWs *ws) {
    int tot = n + m;
    ftran_core(m, ws, b, NULL, ws->xb);
    for (int i = 0; i < m; i++) {
        ws->alpha[i] = col_cost(n, c, ws->basis[i]);
    }
    btran_core(m, ws, ws->alpha, ws->y);
    for (int j = 0; j < tot; j++) {
        if (ws->is_basic[j] != 0) {
            ws->rc[j] = 0.0;
        } else {
            double dot = 0.0;
            if (j < n) {
                int base = j * m;
                for (int i = 0; i < m; i++) {
                    dot += ws->y[i] * a[base + i];
                }
            } else {
                dot = ws->y[j - n];
            }
            double dj = col_cost(n, c, j) - dot;
            if (dj < 0.0 && dj > -EPS_DUAL_CLAMP) {
                dj = 0.0;
            }
            ws->rc[j] = dj;
        }
    }
}

static SolveRes solve_dual_simplex(int m, int n, const double *a, const double *b, const double *c, DualWs *ws) {
    int tot = n + m;
    for (int i = 0; i < m; i++) {
        ws->basis[i] = n + i;
        ws->xb[i] = b[i];
        ws->beta[i] = 1.0;
    }
    for (int j = 0; j < tot; j++) {
        ws->is_basic[j] = (j >= n) ? 1 : 0;
        ws->rc[j] = (j < n) ? c[j] : 0.0;
    }
    lu_refactor(m, n, a, ws);
    int refacts = 1;
    int ft_updates = 0;
    int pivots = 0;
    int status = 2;

    for (int iter = 0; iter < MAX_PIVOTS; iter++) {
        /* 1. Dual steepest-edge leaving row selection */
        int leave_r = -1;
        double best_score = -1.0;
        for (int i = 0; i < m; i++) {
            double xi = ws->xb[i];
            if (xi < -EPS_FEAS) {
                double bi = ws->beta[i];
                double denom = (bi > EPS_BETA) ? bi : EPS_BETA;
                double score = (xi * xi) / denom;
                if (score > best_score) {
                    best_score = score;
                    leave_r = i;
                }
            }
        }
        if (leave_r < 0) {
            status = 0;
            break;
        }

        /* 2. BTRAN for rho = B^{-T} e_{leave_r} */
        for (int i = 0; i < m; i++) {
            ws->alpha[i] = (i == leave_r) ? 1.0 : 0.0;
        }
        btran_core(m, ws, ws->alpha, ws->rho);

        /* Recompute exact beta_r = ||rho||_2^2 */
        double beta_r = 0.0;
        for (int i = 0; i < m; i++) {
            beta_r += ws->rho[i] * ws->rho[i];
        }
        if (beta_r < EPS_BETA) {
            beta_r = EPS_BETA;
        }
        ws->beta[leave_r] = beta_r;

        /* 3. Compute pivot row alpha_{r,j} = rho^T a_j and dual ratio test */
        int enter_q = -1;
        double best_theta = 1.0e300;
        for (int j = 0; j < tot; j++) {
            if (ws->is_basic[j] != 0) {
                ws->piv_row[j] = 0.0;
            } else {
                double arj = 0.0;
                if (j < n) {
                    int base = j * m;
                    for (int i = 0; i < m; i++) {
                        arj += ws->rho[i] * a[base + i];
                    }
                } else {
                    arj = ws->rho[j - n];
                }
                ws->piv_row[j] = arj;
                if (arj < -EPS_PIV) {
                    double dj = ws->rc[j];
                    if (dj < 0.0) {
                        dj = 0.0;
                    }
                    double theta = dj / (-arj);
                    if (theta < best_theta) {
                        best_theta = theta;
                        enter_q = j;
                    }
                }
            }
        }
        if (enter_q < 0) {
            status = 1;
            break;
        }

        /* 4. FTRAN for pivot column alpha = B^{-1} a_q and Forrest-Tomlin spike u_spike */
        get_col(m, n, a, enter_q, ws->y);
        ftran_core(m, ws, ws->y, ws->u_spike, ws->alpha);
        double piv_val = ws->alpha[leave_r];
        if (fabs(piv_val) < EPS_PIV) {
            lu_refactor(m, n, a, ws);
            refacts++;
            refresh_state(m, n, a, b, c, ws);
            continue;
        }

        /* 5. FTRAN for tau = B^{-1} rho (Forrest-Goldfarb dual steepest-edge update) */
        ftran_core(m, ws, ws->rho, NULL, ws->tau);

        /* 6. Update primal basic values x_B, dual reduced costs rc, and steepest-edge weights beta */
        double delta_x = ws->xb[leave_r] / piv_val;
        double theta_step = -ws->rc[enter_q] / piv_val;
        if (theta_step < 0.0) {
            theta_step = 0.0;
        }
        double inv_piv = 1.0 / piv_val;
        for (int i = 0; i < m; i++) {
            if (i == leave_r) {
                ws->xb[i] = delta_x;
                double nb = beta_r * inv_piv * inv_piv;
                ws->beta[i] = (nb > EPS_BETA) ? nb : EPS_BETA;
            } else {
                double ai = ws->alpha[i];
                ws->xb[i] -= delta_x * ai;
                double ratio = ai * inv_piv;
                double nb = ws->beta[i] - 2.0 * ratio * ws->tau[i] + ratio * ratio * beta_r;
                ws->beta[i] = (nb > EPS_BETA) ? nb : EPS_BETA;
            }
        }
        int leave_var = ws->basis[leave_r];
        for (int j = 0; j < tot; j++) {
            if (ws->is_basic[j] == 0) {
                double dj = ws->rc[j] + theta_step * ws->piv_row[j];
                if (dj < 0.0 && dj > -EPS_DUAL_CLAMP) {
                    dj = 0.0;
                }
                ws->rc[j] = dj;
            }
        }
        ws->rc[enter_q] = 0.0;
        ws->rc[leave_var] = theta_step;
        ws->is_basic[leave_var] = 0;
        ws->is_basic[enter_q] = 1;
        ws->basis[leave_r] = enter_q;

        /* 7. Forrest-Tomlin eta-file LU basis update (or refactorize if full / ill-conditioned) */
        if (forrest_tomlin_update(m, ws, leave_r) != 0) {
            ft_updates++;
        } else {
            lu_refactor(m, n, a, ws);
            refacts++;
            refresh_state(m, n, a, b, c, ws);
        }
        pivots++;
    }

    /* Final clean refactorization and residual/duality verification */
    lu_refactor(m, n, a, ws);
    refresh_state(m, n, a, b, c, ws);

    for (int j = 0; j < n; j++) {
        ws->x_sol[j] = 0.0;
    }
    double max_pviol = 0.0;
    double obj_p = 0.0;
    for (int i = 0; i < m; i++) {
        double xi = ws->xb[i];
        if (xi < 0.0 && -xi > max_pviol) {
            max_pviol = -xi;
        }
        int var = ws->basis[i];
        if (var < n) {
            ws->x_sol[var] = xi;
            obj_p += c[var] * xi;
        }
    }
    double obj_d = 0.0;
    for (int i = 0; i < m; i++) {
        obj_d += ws->y[i] * b[i];
    }
    double max_dviol = 0.0;
    for (int j = 0; j < tot; j++) {
        if (ws->is_basic[j] == 0 && ws->rc[j] < 0.0 && -ws->rc[j] > max_dviol) {
            max_dviol = -ws->rc[j];
        }
    }

    SolveRes res;
    res.status = status;
    res.pivots = pivots;
    res.ft_updates = ft_updates;
    res.refacts = refacts;
    res.obj_p = obj_p;
    res.obj_d = obj_d;
    res.dual_gap = fabs(obj_p - obj_d);
    res.max_pviol = max_pviol;
    res.max_dviol = max_dviol;
    return res;
}

static void generate_instance(int inst, int m, int n, double *a, double *b, double *c) {
    int64_t rng = ((int64_t)(inst + 1) * 104729LL + 987654321LL) & LCG_MASK;
    double x_wit[LP_N];
    for (int j = 0; j < n; j++) {
        rng = lcg_next(rng);
        x_wit[j] = 0.6 + 1.4 * lcg_unit(rng);
        rng = lcg_next(rng);
        c[j] = 1.0 + 9.0 * lcg_unit(rng);
    }
    for (int j = 0; j < n; j++) {
        int base = j * m;
        for (int i = 0; i < m; i++) {
            rng = lcg_next(rng);
            int mask = (int)(rng & 7LL);
            if (mask < 3 || ((i + j + inst) % 11 == 0)) {
                rng = lcg_next(rng);
                double mag = 0.25 + 2.25 * lcg_unit(rng);
                a[base + i] = (i < LP_M_COV) ? -mag : mag;
            } else {
                a[base + i] = 0.0;
            }
        }
    }
    for (int i = 0; i < m; i++) {
        int j_diag = (i * 3 + inst) % n;
        if (fabs(a[j_diag * m + i]) < 0.5) {
            a[j_diag * m + i] = (i < LP_M_COV) ? -1.5 : 1.5;
        }
        double row_sum = 0.0;
        for (int j = 0; j < n; j++) {
            row_sum += a[j * m + i] * x_wit[j];
        }
        rng = lcg_next(rng);
        if (i < LP_M_COV) {
            /* row_sum < 0; scale by [0.40, 0.75] so -A_cov x_wit <= -d (feasible!) */
            double frac = 0.40 + 0.35 * lcg_unit(rng);
            b[i] = row_sum * frac;
        } else {
            /* row_sum > 0; scale by [1.10, 1.50] so A_cap x_wit <= u (feasible!) */
            double mult = 1.10 + 0.40 * lcg_unit(rng);
            b[i] = row_sum * mult;
        }
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) {
            scale = (int)v;
        }
    }
    int n_inst = BASE_INSTANCES * scale;
    DualWs *ws = (DualWs *)calloc(1, sizeof(DualWs));
    double *a = (double *)calloc((size_t)(LP_M * LP_N), sizeof(double));
    double *b = (double *)calloc((size_t)LP_M, sizeof(double));
    double *c = (double *)calloc((size_t)LP_N, sizeof(double));

    uint64_t h = 14695981039346656037ULL;
    int opt_count = 0;
    int64_t total_pivots = 0;
    int64_t total_ft = 0;
    int64_t total_refacts = 0;
    double obj_sum = 0.0;
    double max_gap = 0.0;
    double max_pviol = 0.0;
    double max_dviol = 0.0;

    for (int inst = 0; inst < n_inst; inst++) {
        generate_instance(inst, LP_M, LP_N, a, b, c);
        SolveRes sol = solve_dual_simplex(LP_M, LP_N, a, b, c, ws);

        h = fnv64_step(h, (int64_t)sol.status);
        h = fnv64_step(h, (int64_t)sol.pivots);
        h = fnv64_step(h, (int64_t)sol.ft_updates);
        h = fnv64_step(h, (int64_t)sol.refacts);
        h = fnv64_step(h, round_i64(sol.obj_p * SCALE_E6));
        h = fnv64_step(h, round_i64(sol.obj_d * SCALE_E6));
        for (int i = 0; i < LP_M; i++) {
            h = fnv64_step(h, (int64_t)ws->basis[i]);
        }
        for (int j = 0; j < LP_N; j++) {
            h = fnv64_step(h, round_i64(ws->x_sol[j] * SCALE_E6));
        }

        if (sol.status == 0) {
            opt_count++;
        }
        total_pivots += sol.pivots;
        total_ft += sol.ft_updates;
        total_refacts += sol.refacts;
        obj_sum += sol.obj_p;
        if (sol.dual_gap > max_gap) {
            max_gap = sol.dual_gap;
        }
        if (sol.max_pviol > max_pviol) {
            max_pviol = sol.max_pviol;
        }
        if (sol.max_dviol > max_dviol) {
            max_dviol = sol.max_dviol;
        }
    }

    printf("opt_dual_simplex_eta_lu scale=%d inst=%d dim=%dx%d opt=%d pivots=%lld ft_eta=%lld refacts=%lld obj_sum_e6=%lld max_gap_e9=%lld max_pviol_e9=%lld max_dviol_e9=%lld chk=%016llx\n",
           scale, n_inst, LP_M, LP_N, opt_count,
           (long long)total_pivots, (long long)total_ft, (long long)total_refacts,
           (long long)round_i64(obj_sum * SCALE_E6),
           (long long)round_i64(max_gap * SCALE_E9),
           (long long)round_i64(max_pviol * SCALE_E9),
           (long long)round_i64(max_dviol * SCALE_E9),
           (unsigned long long)h);

    free(ws);
    free(a);
    free(b);
    free(c);
    return 0;
}
