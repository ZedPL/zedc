/*
 * Limited-Memory BFGS (L-BFGS, m=8) with Two-Loop Recursion and Armijo Backtracking Line Search
 *
 * Minimizes `NUM_PROBS` high-dimensional coupled extended Rosenbrock + SPD tridiagonal
 * quadratic objectives of dimension `n = BASE_DIM * scale` (scale = 1..8):
 *   f(x) = sum_{k=0}^{n/2-1} [ alpha_r * (x_{2k+1} - x_{2k}^2)^2 + (1 - x_{2k})^2 ]
 *        + 0.5 * sum_{i=0}^{n-1} q_i * (x_i - t_i)^2
 *        + sum_{i=0}^{n-2} c_i * (x_i - t_i) * (x_{i+1} - t_{i+1})
 *
 * Pipeline per problem instance:
 *   1. Deterministic LCG generation of target shifts t_i, strictly diagonally dominant
 *      tridiagonal quadratic weights (q_i, c_i), and initial iterate x_0
 *   2. L-BFGS (m = 8) ring-buffer two-loop recursion with gamma = (s^T y)/(y^T y) scaling,
 *      descent safeguard with history reset, and Armijo backtracking line search
 *   3. Curvature safeguard s^T y > 1e-12 * ||s||^2 and split-limb 64-bit FNV-1a digest
 *      matching Pure-Zed (`opt_lbfgs_rosenbrock_ls.zed`) bit-for-bit.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_DIM = 256,
    NUM_PROBS = 4,
    M_HIST = 8,
    MAX_ITERS = 400,
    MAX_LS = 30,
    LCG_MASK = 2147483647
};

static const double INV_2P31 = 1.0 / 2147483648.0;
static const double G_TOL = 1.0e-7;
static const double ARMIJO_C1 = 1.0e-4;
static const double ARMIJO_TAU = 0.5;
static const double CURV_REL = 1.0e-12;
static const double CURV_ABS = 1.0e-20;
static const double YY_EPS = 1.0e-30;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t conv;
    int64_t iters;
    int64_t evals;
    int64_t ls_bt;
    int64_t skips;
    int64_t resets;
    double f0;
    double f_fin;
    double g_inf;
    Hash64 fnv;
} SolveRes;

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static inline double lcg_u01(int64_t s) {
    return (double)s * INV_2P31;
}

static inline double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t b = ((uint64_t)v >> (k * 8)) & 255ULL;
        uint64_t x = (uint64_t)lo ^ b;
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) &
                       4294967295ULL;
        hi = (uint32_t)nhi;
        lo = (uint32_t)(p & 4294967295ULL);
    }
    Hash64 out = {hi, lo};
    return out;
}

static int parse_scale_arg(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc >= 1 && acc <= 8) ? acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_scale_arg(argv[i + 1], 1);
        }
    }
    if (argc > 1) return parse_scale_arg(argv[1], 1);
    return 1;
}

static double alpha_for_prob(int prob_idx) {
    if (prob_idx == 0) return 10.0;
    if (prob_idx == 1) return 25.0;
    if (prob_idx == 2) return 50.0;
    return 100.0;
}

static void gen_problem(int prob_idx, int n, double *target, double *q_diag, double *q_coup,
                        double *x0) {
    int64_t s = lcg_next(((int64_t)987654321 + (int64_t)prob_idx * 104729LL + (int64_t)n * 31LL) &
                         (int64_t)LCG_MASK);
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        target[i] = 1.0 + 0.16 * (lcg_u01(s) - 0.5);
        s = lcg_next(s);
        q_diag[i] = 0.6 + 1.8 * lcg_u01(s);
        s = lcg_next(s);
        double base = (i % 2 == 0) ? -0.6 : 1.1;
        x0[i] = base + 0.24 * (lcg_u01(s) - 0.5);
    }
    for (int i = 0; i < n - 1; i++) {
        s = lcg_next(s);
        q_coup[i] = 0.36 * (lcg_u01(s) - 0.5);
    }
}

static double eval_obj(int n, double alpha_r, const double *target, const double *q_diag,
                       const double *q_coup, const double *x) {
    double f = 0.0;
    int half = n / 2;
    for (int k = 0; k < half; k++) {
        int i = k * 2;
        double xi = x[i];
        double d = x[i + 1] - xi * xi;
        double r = 1.0 - xi;
        f = f + alpha_r * d * d + r * r;
    }
    for (int i = 0; i < n; i++) {
        double u = x[i] - target[i];
        f = f + 0.5 * q_diag[i] * u * u;
    }
    for (int i = 0; i < n - 1; i++) {
        double ui = x[i] - target[i];
        double u1 = x[i + 1] - target[i + 1];
        f = f + q_coup[i] * ui * u1;
    }
    return f;
}

static double eval_obj_grad(int n, double alpha_r, const double *target, const double *q_diag,
                            const double *q_coup, const double *x, double *g) {
    double f = 0.0;
    for (int i = 0; i < n; i++) {
        g[i] = 0.0;
    }
    int half = n / 2;
    for (int k = 0; k < half; k++) {
        int i = k * 2;
        double xi = x[i];
        double d = x[i + 1] - xi * xi;
        double r = 1.0 - xi;
        f = f + alpha_r * d * d + r * r;
        g[i] = g[i] + (-4.0 * alpha_r * xi * d - 2.0 * r);
        g[i + 1] = g[i + 1] + 2.0 * alpha_r * d;
    }
    for (int i = 0; i < n; i++) {
        double u = x[i] - target[i];
        f = f + 0.5 * q_diag[i] * u * u;
        g[i] = g[i] + q_diag[i] * u;
    }
    for (int i = 0; i < n - 1; i++) {
        double ui = x[i] - target[i];
        double u1 = x[i + 1] - target[i + 1];
        f = f + q_coup[i] * ui * u1;
        g[i] = g[i] + q_coup[i] * u1;
        g[i + 1] = g[i + 1] + q_coup[i] * ui;
    }
    return f;
}

static double vec_dot(int n, const double *a, int a_off, const double *b, int b_off) {
    double acc = 0.0;
    for (int i = 0; i < n; i++) {
        acc = acc + a[a_off + i] * b[b_off + i];
    }
    return acc;
}

static double vec_inf_norm(int n, const double *a) {
    double mx = 0.0;
    for (int i = 0; i < n; i++) {
        double v = fabs_d(a[i]);
        if (v > mx) mx = v;
    }
    return mx;
}

static void lbfgs_two_loop(int n, int hist_cnt, int hist_head, const double *g,
                           const double *s_hist, const double *y_hist, const double *rho_hist,
                           double *q, double *p) {
    if (hist_cnt == 0) {
        for (int i = 0; i < n; i++) {
            p[i] = 0.0 - g[i];
        }
        return;
    }
    for (int i = 0; i < n; i++) {
        q[i] = g[i];
    }
    double alpha_buf[M_HIST];
    for (int k = 0; k < hist_cnt; k++) {
        int slot = (hist_head - 1 - k + M_HIST) % M_HIST;
        int off = slot * n;
        double a_k = rho_hist[slot] * vec_dot(n, s_hist, off, q, 0);
        alpha_buf[k] = a_k;
        for (int i = 0; i < n; i++) {
            q[i] = q[i] - a_k * y_hist[off + i];
        }
    }
    int last_slot = (hist_head - 1 + M_HIST) % M_HIST;
    int last_off = last_slot * n;
    double sy = vec_dot(n, s_hist, last_off, y_hist, last_off);
    double yy = vec_dot(n, y_hist, last_off, y_hist, last_off);
    double gamma = (yy > YY_EPS) ? (sy / yy) : 1.0;
    for (int i = 0; i < n; i++) {
        p[i] = gamma * q[i];
    }
    for (int k = hist_cnt - 1; k >= 0; k--) {
        int slot = (hist_head - 1 - k + M_HIST) % M_HIST;
        int off = slot * n;
        double beta = rho_hist[slot] * vec_dot(n, y_hist, off, p, 0);
        double diff = alpha_buf[k] - beta;
        for (int i = 0; i < n; i++) {
            p[i] = p[i] + diff * s_hist[off + i];
        }
    }
    for (int i = 0; i < n; i++) {
        p[i] = 0.0 - p[i];
    }
}

static SolveRes solve_instance(int prob_idx, int n, Hash64 h0) {
    double *target = (double *)malloc((size_t)n * sizeof(double));
    double *q_diag = (double *)malloc((size_t)n * sizeof(double));
    double *q_coup = (double *)malloc((size_t)(n - 1) * sizeof(double));
    double *x = (double *)malloc((size_t)n * sizeof(double));
    double *x_new = (double *)malloc((size_t)n * sizeof(double));
    double *g = (double *)malloc((size_t)n * sizeof(double));
    double *g_new = (double *)malloc((size_t)n * sizeof(double));
    double *q = (double *)malloc((size_t)n * sizeof(double));
    double *p = (double *)malloc((size_t)n * sizeof(double));
    double *s_hist = (double *)calloc((size_t)(M_HIST * n), sizeof(double));
    double *y_hist = (double *)calloc((size_t)(M_HIST * n), sizeof(double));
    double rho_hist[M_HIST];
    for (int i = 0; i < M_HIST; i++) rho_hist[i] = 0.0;

    double alpha_r = alpha_for_prob(prob_idx);
    gen_problem(prob_idx, n, target, q_diag, q_coup, x);

    double f = eval_obj_grad(n, alpha_r, target, q_diag, q_coup, x, g);
    double f0 = f;
    int64_t evals = 1;
    int64_t iters = 0;
    int64_t ls_bt = 0;
    int64_t skips = 0;
    int64_t resets = 0;
    int64_t conv = 0;
    int hist_cnt = 0;
    int hist_head = 0;

    for (int iter = 0; iter < MAX_ITERS; iter++) {
        double g_inf = vec_inf_norm(n, g);
        if (g_inf <= G_TOL) {
            conv = 1;
            break;
        }
        lbfgs_two_loop(n, hist_cnt, hist_head, g, s_hist, y_hist, rho_hist, q, p);
        double dg = vec_dot(n, g, 0, p, 0);
        if (dg >= 0.0) {
            hist_cnt = 0;
            hist_head = 0;
            resets = resets + 1;
            for (int i = 0; i < n; i++) p[i] = 0.0 - g[i];
            dg = vec_dot(n, g, 0, p, 0);
        }
        double step = (hist_cnt == 0) ? (1.0 / (1.0 + g_inf)) : 1.0;
        for (int ls = 0; ls < MAX_LS; ls++) {
            for (int i = 0; i < n; i++) {
                x_new[i] = x[i] + step * p[i];
            }
            double f_try = eval_obj(n, alpha_r, target, q_diag, q_coup, x_new);
            evals = evals + 1;
            if (f_try <= f + ARMIJO_C1 * step * dg) {
                break;
            }
            step = step * ARMIJO_TAU;
            ls_bt = ls_bt + 1;
        }
        double f_new = eval_obj_grad(n, alpha_r, target, q_diag, q_coup, x_new, g_new);
        evals = evals + 1;

        double sy = 0.0;
        double ss = 0.0;
        for (int i = 0; i < n; i++) {
            double si = x_new[i] - x[i];
            double yi = g_new[i] - g[i];
            sy = sy + si * yi;
            ss = ss + si * si;
        }
        if (sy > CURV_REL * ss && sy > CURV_ABS) {
            int off = hist_head * n;
            for (int i = 0; i < n; i++) {
                s_hist[off + i] = x_new[i] - x[i];
                y_hist[off + i] = g_new[i] - g[i];
            }
            rho_hist[hist_head] = 1.0 / sy;
            hist_head = (hist_head + 1) % M_HIST;
            if (hist_cnt < M_HIST) hist_cnt = hist_cnt + 1;
        } else {
            skips = skips + 1;
        }
        for (int i = 0; i < n; i++) {
            x[i] = x_new[i];
            g[i] = g_new[i];
        }
        f = f_new;
        iters = iters + 1;
    }

    double g_inf_fin = vec_inf_norm(n, g);
    if (g_inf_fin <= G_TOL) conv = 1;

    Hash64 h = fnv64_i64(h0, conv);
    h = fnv64_i64(h, iters);
    h = fnv64_i64(h, evals);
    h = fnv64_i64(h, ls_bt);
    h = fnv64_i64(h, skips);
    h = fnv64_i64(h, resets);
    h = fnv64_i64(h, round_i64(f * 1.0e8));
    h = fnv64_i64(h, round_i64(g_inf_fin * 1.0e9));
    for (int i = 0; i < n; i++) {
        h = fnv64_i64(h, round_i64(x[i] * 1.0e6));
    }

    SolveRes res = {conv, iters, evals, ls_bt, skips, resets, f0, f, g_inf_fin, h};
    free(target);
    free(q_diag);
    free(q_coup);
    free(x);
    free(x_new);
    free(g);
    free(g_new);
    free(q);
    free(p);
    free(s_hist);
    free(y_hist);
    return res;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int n = BASE_DIM * scale;
    Hash64 h = {3421674724U, 2216829733U};
    int64_t conv = 0;
    int64_t iters = 0;
    int64_t evals = 0;
    int64_t ls_bt = 0;
    int64_t skips = 0;
    int64_t resets = 0;
    double sum_f0 = 0.0;
    double sum_ffin = 0.0;
    double max_ginf = 0.0;

    for (int p = 0; p < NUM_PROBS; p++) {
        SolveRes r = solve_instance(p, n, h);
        conv = conv + r.conv;
        iters = iters + r.iters;
        evals = evals + r.evals;
        ls_bt = ls_bt + r.ls_bt;
        skips = skips + r.skips;
        resets = resets + r.resets;
        sum_f0 = sum_f0 + r.f0;
        sum_ffin = sum_ffin + r.f_fin;
        if (r.g_inf > max_ginf) max_ginf = r.g_inf;
        h = r.fnv;
    }

    printf("opt_lbfgs_rosenbrock_ls scale=%d n=%d probs=%d m=%d conv=%lld iters=%lld"
           " evals=%lld ls_bt=%lld skips=%lld resets=%lld f0_e4=%lld ffin_e8=%lld"
           " ginf_e9=%lld fnv64=%08x%08x\n",
           scale, n, NUM_PROBS, M_HIST, (long long)conv, (long long)iters, (long long)evals,
           (long long)ls_bt, (long long)skips, (long long)resets,
           (long long)round_i64(sum_f0 * 1.0e4), (long long)round_i64(sum_ffin * 1.0e8),
           (long long)round_i64(max_ginf * 1.0e9), h.hi, h.lo);
    return 0;
}
