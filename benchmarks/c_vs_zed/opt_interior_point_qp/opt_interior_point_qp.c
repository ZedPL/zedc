/*
 * Mehrotra Predictor-Corrector Primal-Dual Interior-Point QP Solver Benchmark (C99).
 *
 * Solves `scale * 64` strictly convex Quadratic Programs:
 *   min_x  0.5 * x^T Q x + c^T x   s.t.  G x + s = h,  s >= 0
 * with n = 24 variables and m = 48 inequality constraints (box + coupled linear constraints).
 * Each IPM iteration forms the SPD normal-equations matrix H = Q + G^T (S^-1 Z) G, computes
 * its dense Cholesky factorization L*L^T = H once, and reuses L for both the affine-scaling
 * predictor step and the Mehrotra second-order centering-corrector step, then verifies KKT
 * primal/dual feasibility, complementarity, and primal-dual objective gap.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N = 24,
    M = 48,
    MAX_ITERS = 40,
    QPS_PER_SCALE = 64,
    OFF_Q = 0,
    OFF_G = 576,
    OFF_H = 1728,
    OFF_L = 2304,
    OFF_C = 2880,
    OFF_B = 2904,
    OFF_X = 2952,
    OFF_S = 2976,
    OFF_Z = 3024,
    OFF_RD = 3072,
    OFF_RP = 3096,
    OFF_RS = 3144,
    OFF_DX = 3192,
    OFF_DS = 3216,
    OFF_DZ = 3264,
    OFF_DSA = 3312,
    OFF_DZA = 3360,
    OFF_RHS = 3408,
    OFF_W = 3432,
    BUF_LEN = 3480
};

static double fabs_d(double x) { return x < 0.0 ? 0.0 - x : x; }
static double fmin2(double a, double b) { return a < b ? a : b; }
static double fmax2(double a, double b) { return a > b ? a : b; }

static int64_t round_i64(double x) {
    double adj = x >= 0.0 ? x + 0.5 : x - 0.5;
    return (int64_t)adj;
}

static uint64_t fnv_fold_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (uv >> (k * 8)) & 255ULL;
        h ^= b;
        h *= 1099511628211ULL;
    }
    return h;
}

static uint32_t rng_next(uint32_t s) { return s * 1664525U + 1013904223U; }

static double rng_sym(uint32_t s) {
    uint32_t u = (s >> 16) & 65535U;
    return ((double)u - 32767.5) / 32767.5;
}

static uint32_t gen_qp(double *b, uint32_t seed) {
    for (int i = 0; i < N * N; i++) {
        seed = rng_next(seed);
        b[OFF_H + i] = rng_sym(seed);
    }
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) {
            double acc = 0.0;
            for (int k = 0; k < N; k++) {
                acc += b[OFF_H + k * N + i] * b[OFF_H + k * N + j];
            }
            double diag = (i == j) ? 1.5 : 0.0;
            b[OFF_Q + i * N + j] = acc / (double)N + diag;
        }
    }
    for (int i = 0; i < M * N; i++) {
        b[OFF_G + i] = 0.0;
    }
    for (int j = 0; j < N; j++) {
        b[OFF_G + j * N + j] = 1.0;
    }
    for (int j = 0; j < 16; j++) {
        b[OFF_G + (N + j) * N + j] = -1.0;
    }
    for (int i = 40; i < M; i++) {
        for (int j = 0; j < N; j++) {
            seed = rng_next(seed);
            b[OFF_G + i * N + j] = rng_sym(seed) * 0.6;
        }
    }
    for (int j = 0; j < N; j++) {
        seed = rng_next(seed);
        b[OFF_DX + j] = rng_sym(seed) * 0.35;
        seed = rng_next(seed);
        b[OFF_C + j] = rng_sym(seed) * 3.5;
    }
    for (int i = 0; i < M; i++) {
        double gx = 0.0;
        for (int j = 0; j < N; j++) {
            gx += b[OFF_G + i * N + j] * b[OFF_DX + j];
        }
        seed = rng_next(seed);
        double delta = 1.1 + rng_sym(seed) * 0.6;
        b[OFF_B + i] = gx + delta;
        b[OFF_S + i] = 1.5;
        b[OFF_Z + i] = 1.5;
    }
    for (int j = 0; j < N; j++) {
        b[OFF_X + j] = 0.0;
    }
    return seed;
}

static void compute_residuals(double *b, double *out_rd, double *out_rp, double *out_mu) {
    double nrd = 0.0;
    for (int i = 0; i < N; i++) {
        double acc = b[OFF_C + i];
        for (int j = 0; j < N; j++) {
            acc += b[OFF_Q + i * N + j] * b[OFF_X + j];
        }
        for (int k = 0; k < M; k++) {
            acc += b[OFF_G + k * N + i] * b[OFF_Z + k];
        }
        b[OFF_RD + i] = acc;
        nrd = fmax2(nrd, fabs_d(acc));
    }
    double nrp = 0.0;
    double sz = 0.0;
    for (int i = 0; i < M; i++) {
        double acc = b[OFF_S + i] - b[OFF_B + i];
        for (int j = 0; j < N; j++) {
            acc += b[OFF_G + i * N + j] * b[OFF_X + j];
        }
        b[OFF_RP + i] = acc;
        nrp = fmax2(nrp, fabs_d(acc));
        sz += b[OFF_S + i] * b[OFF_Z + i];
    }
    *out_rd = nrd;
    *out_rp = nrp;
    *out_mu = sz / (double)M;
}

static void factor_normal_eq(double *b) {
    for (int i = 0; i < M; i++) {
        b[OFF_W + i] = b[OFF_Z + i] / b[OFF_S + i];
    }
    for (int i = 0; i < N; i++) {
        for (int j = 0; j <= i; j++) {
            double acc = b[OFF_Q + i * N + j];
            for (int k = 0; k < M; k++) {
                acc += b[OFF_G + k * N + i] * b[OFF_W + k] * b[OFF_G + k * N + j];
            }
            if (i == j) {
                acc += 1.0e-12;
            }
            b[OFF_H + i * N + j] = acc;
        }
    }
    for (int i = 0; i < N; i++) {
        for (int j = 0; j <= i; j++) {
            double acc = b[OFF_H + i * N + j];
            for (int k = 0; k < j; k++) {
                acc -= b[OFF_L + i * N + k] * b[OFF_L + j * N + k];
            }
            if (i == j) {
                double d = acc > 1.0e-14 ? acc : 1.0e-14;
                b[OFF_L + i * N + j] = sqrt(d);
            } else {
                b[OFF_L + i * N + j] = acc / b[OFF_L + j * N + j];
            }
        }
    }
}

static void solve_kkt_step(double *b) {
    for (int j = 0; j < N; j++) {
        double acc = 0.0 - b[OFF_RD + j];
        for (int i = 0; i < M; i++) {
            double t = (0.0 - b[OFF_RS + i] + b[OFF_Z + i] * b[OFF_RP + i]) / b[OFF_S + i];
            acc -= b[OFF_G + i * N + j] * t;
        }
        b[OFF_RHS + j] = acc;
    }
    for (int i = 0; i < N; i++) {
        double acc = b[OFF_RHS + i];
        for (int k = 0; k < i; k++) {
            acc -= b[OFF_L + i * N + k] * b[OFF_RHS + k];
        }
        b[OFF_RHS + i] = acc / b[OFF_L + i * N + i];
    }
    for (int r = 0; r < N; r++) {
        int i = N - 1 - r;
        double acc = b[OFF_RHS + i];
        for (int k = i + 1; k < N; k++) {
            acc -= b[OFF_L + k * N + i] * b[OFF_DX + k];
        }
        b[OFF_DX + i] = acc / b[OFF_L + i * N + i];
    }
    for (int i = 0; i < M; i++) {
        double gx = 0.0;
        for (int j = 0; j < N; j++) {
            gx += b[OFF_G + i * N + j] * b[OFF_DX + j];
        }
        double dsi = 0.0 - b[OFF_RP + i] - gx;
        b[OFF_DS + i] = dsi;
        b[OFF_DZ + i] = (0.0 - b[OFF_RS + i] - b[OFF_Z + i] * dsi) / b[OFF_S + i];
    }
}

static double max_step_alpha(const double *b, int off_v, int off_dv, double tau) {
    double a = 1.0;
    for (int i = 0; i < M; i++) {
        double dv = b[off_dv + i];
        if (dv < 0.0) {
            double cand = tau * (0.0 - b[off_v + i]) / dv;
            a = fmin2(a, cand);
        }
    }
    return a;
}

static void mehrotra_iter(double *b, double mu) {
    factor_normal_eq(b);
    for (int i = 0; i < M; i++) {
        b[OFF_RS + i] = b[OFF_S + i] * b[OFF_Z + i];
    }
    solve_kkt_step(b);
    for (int i = 0; i < M; i++) {
        b[OFF_DSA + i] = b[OFF_DS + i];
        b[OFF_DZA + i] = b[OFF_DZ + i];
    }
    double a_aff = fmin2(max_step_alpha(b, OFF_S, OFF_DSA, 1.0), max_step_alpha(b, OFF_Z, OFF_DZA, 1.0));
    double mu_aff_sum = 0.0;
    for (int i = 0; i < M; i++) {
        double sn = b[OFF_S + i] + a_aff * b[OFF_DSA + i];
        double zn = b[OFF_Z + i] + a_aff * b[OFF_DZA + i];
        mu_aff_sum += sn * zn;
    }
    double ratio = mu > 1.0e-30 ? (mu_aff_sum / (double)M) / mu : 0.0;
    double r_clamped = ratio < 0.0 ? 0.0 : (ratio > 1.0 ? 1.0 : ratio);
    double sigma = r_clamped * r_clamped * r_clamped;
    for (int i = 0; i < M; i++) {
        b[OFF_RS + i] = b[OFF_S + i] * b[OFF_Z + i] + b[OFF_DSA + i] * b[OFF_DZA + i] - sigma * mu;
    }
    solve_kkt_step(b);
    double alpha = fmin2(max_step_alpha(b, OFF_S, OFF_DS, 0.995), max_step_alpha(b, OFF_Z, OFF_DZ, 0.995));
    for (int j = 0; j < N; j++) {
        b[OFF_X + j] += alpha * b[OFF_DX + j];
    }
    for (int i = 0; i < M; i++) {
        b[OFF_S + i] += alpha * b[OFF_DS + i];
        b[OFF_Z + i] += alpha * b[OFF_DZ + i];
    }
}

typedef struct {
    int iters;
    int converged;
    int active;
    double primal_obj;
    double kkt_err;
    double dual_gap;
} QpResult;

static QpResult solve_one_qp(double *b) {
    int iters = 0;
    int converged = 0;
    double nrd = 0.0, nrp = 0.0, mu = 0.0;
    for (int it = 0; it < MAX_ITERS; it++) {
        compute_residuals(b, &nrd, &nrp, &mu);
        double kkt = fmax2(fmax2(nrd, nrp), mu);
        if (kkt < 1.0e-9) {
            converged = 1;
            break;
        }
        mehrotra_iter(b, mu);
        iters++;
    }
    compute_residuals(b, &nrd, &nrp, &mu);
    double kkt = fmax2(fmax2(nrd, nrp), mu);
    if (kkt < 1.0e-9) {
        converged = 1;
    }
    double quad = 0.0;
    double lin = 0.0;
    for (int i = 0; i < N; i++) {
        double qxi = 0.0;
        for (int j = 0; j < N; j++) {
            qxi += b[OFF_Q + i * N + j] * b[OFF_X + j];
        }
        quad += b[OFF_X + i] * qxi;
        lin += b[OFF_C + i] * b[OFF_X + i];
    }
    double hz = 0.0;
    int active = 0;
    for (int i = 0; i < M; i++) {
        hz += b[OFF_B + i] * b[OFF_Z + i];
        if (b[OFF_S + i] < 1.0e-5 && b[OFF_Z + i] > 1.0e-5) {
            active++;
        }
    }
    double primal_obj = 0.5 * quad + lin;
    double dual_obj = -0.5 * quad - hz;
    QpResult res;
    res.iters = iters;
    res.converged = converged;
    res.active = active;
    res.primal_obj = primal_obj;
    res.kkt_err = kkt;
    res.dual_gap = fabs_d(primal_obj - dual_obj);
    return res;
}

static void fmt_fixed6(double v, char *out) {
    int64_t q = round_i64(v * 1000000.0);
    if (q == 0) {
        snprintf(out, 64, "0.000000");
        return;
    }
    int neg = q < 0;
    int64_t aq = neg ? -q : q;
    snprintf(out, 64, "%s%lld.%06lld", neg ? "-" : "", (long long)(aq / 1000000),
             (long long)(aq % 1000000));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        int d = s[i] - '0';
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return def_val;
        acc = acc * 10 + d;
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int num_qps = scale * QPS_PER_SCALE;
    double *buf = (double *)calloc(BUF_LEN, sizeof(double));
    if (!buf) return 1;

    uint32_t seed = 2463534242U;
    uint64_t hash = 14695981039346656037ULL;
    int total_iters = 0;
    int converged_qps = 0;
    int total_active = 0;
    double obj_sum = 0.0;
    double max_kkt = 0.0;
    double max_gap = 0.0;

    for (int q = 0; q < num_qps; q++) {
        seed = gen_qp(buf, seed);
        QpResult r = solve_one_qp(buf);
        total_iters += r.iters;
        converged_qps += r.converged;
        total_active += r.active;
        obj_sum += r.primal_obj;
        max_kkt = fmax2(max_kkt, r.kkt_err);
        max_gap = fmax2(max_gap, r.dual_gap);
        hash = fnv_fold_i64(hash, (int64_t)r.iters);
        hash = fnv_fold_i64(hash, (int64_t)r.active);
        hash = fnv_fold_i64(hash, round_i64(r.primal_obj * 1000000.0));
        for (int j = 0; j < N; j++) {
            hash = fnv_fold_i64(hash, round_i64(buf[OFF_X + j] * 1000000.0));
        }
    }

    char s_obj[64], s_kkt[64], s_gap[64];
    fmt_fixed6(obj_sum, s_obj);
    fmt_fixed6(max_kkt * 1.0e9, s_kkt);
    fmt_fixed6(max_gap * 1.0e9, s_gap);

    printf("opt_interior_point_qp scale=%d qps=%d n=%d m=%d max_iters=%d\n", scale, num_qps, N, M,
           MAX_ITERS);
    printf("result converged=%d total_iters=%d active=%d obj_sum=%s max_kkt_e9=%s max_gap_e9=%s "
           "fnv64=%016llx\n",
           converged_qps, total_iters, total_active, s_obj, s_kkt, s_gap, (unsigned long long)hash);

    free(buf);
    return 0;
}
