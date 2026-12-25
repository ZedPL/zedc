/* Sparse Mixture-of-Experts (MoE) Transformer Layer Benchmark (C99 Reference).
 *
 * Workload: Multi-layer MoE transformer block with RMSNorm, deterministic top-2 softmax
 *           router gating, sparse expert SwiGLU FFN matmuls (evaluating only the 2 routed
 *           experts per token), weighted residual combine, load-balance auxiliary loss,
 *           L2 norm aggregation, and IEEE-754 64-bit FNV-1a checksum verification.
 * Config:   T=64, D=32, D_ff=64, E=8, top_k=2, layers=2, batches=8*scale.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    SEQ_T = 64,
    D_MODEL = 32,
    D_FF = 64,
    N_EXPERTS = 8,
    LAYERS_PER_BATCH = 2,
    BATCHES_PER_SCALE = 8,
    TOK_SZ = SEQ_T * D_MODEL,
    WR_SZ = N_EXPERTS * D_MODEL,
    EXP_MAT = D_FF * D_MODEL,
    ALL_EXP = N_EXPERTS * EXP_MAT
};

static const double RMS_EPS = 1.0e-6;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = (x - (double)k * (2977044471.0 / 4294967296.0)) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = (k >= 0) ? k : (0 - k);
    double base = (k >= 0) ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0LL) {
            sc = sc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static uint64_t fnv64_f64_range(uint64_t h, const double *a, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t bits = 0;
        double x = a[i];
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        h = (h ^ bits) * FNV64_PRIME;
    }
    return h;
}

static int64_t fill_range(double *dst, int len, int64_t seed, double scale, double bias) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        dst[i] = bias + (double)((s % 2001LL) - 1000LL) * scale;
    }
    return s;
}

static double dot_vec(const double *a, int a_off, const double *b, int b_off, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        acc = acc + a[a_off + i] * b[b_off + i];
    }
    return acc;
}

static double l2_norm(const double *a, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        acc = acc + a[i] * a[i];
    }
    return sqrt(acc);
}

static void eval_expert_accum(const double *xn, const double *wg, const double *wu,
                              const double *wd, double *hid, double *y_row,
                              int exp_id, double weight) {
    int g_base = exp_id * EXP_MAT;
    for (int h = 0; h < D_FF; h++) {
        int row_off = g_base + h * D_MODEL;
        double gv = dot_vec(xn, 0, wg, row_off, D_MODEL);
        double uv = dot_vec(xn, 0, wu, row_off, D_MODEL);
        double silu = gv / (1.0 + fast_exp(0.0 - gv));
        hid[h] = silu * uv;
    }
    int d_base = exp_id * EXP_MAT;
    for (int d = 0; d < D_MODEL; d++) {
        double out_d = dot_vec(hid, 0, wd, d_base + d * D_FF, D_FF);
        y_row[d] = y_row[d] + weight * out_d;
    }
}

static double run_moe_layer(double *x, double *y, const double *gamma,
                            const double *wr, const double *br,
                            const double *wg, const double *wu, const double *wd,
                            int64_t *tot_counts) {
    double xn[D_MODEL];
    double logits[N_EXPERTS];
    double probs[N_EXPERTS];
    double hid[D_FF];
    double prob_sum[N_EXPERTS];
    int64_t layer_counts[N_EXPERTS];

    for (int e = 0; e < N_EXPERTS; e++) {
        prob_sum[e] = 0.0;
        layer_counts[e] = 0;
    }

    for (int t = 0; t < SEQ_T; t++) {
        int xoff = t * D_MODEL;
        double sq = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double v = x[xoff + d];
            sq = sq + v * v;
            y[xoff + d] = v;
        }
        double inv_rms = 1.0 / sqrt(sq / (double)D_MODEL + RMS_EPS);
        for (int d = 0; d < D_MODEL; d++) {
            xn[d] = x[xoff + d] * inv_rms * gamma[d];
        }

        double max_l = -1.0e30;
        for (int e = 0; e < N_EXPERTS; e++) {
            double lv = dot_vec(xn, 0, wr, e * D_MODEL, D_MODEL) + br[e];
            logits[e] = lv;
            if (lv > max_l) {
                max_l = lv;
            }
        }
        double psum = 0.0;
        for (int e = 0; e < N_EXPERTS; e++) {
            double pe = fast_exp(logits[e] - max_l);
            probs[e] = pe;
            psum = psum + pe;
        }
        double inv_p = 1.0 / psum;
        for (int e = 0; e < N_EXPERTS; e++) {
            probs[e] = probs[e] * inv_p;
            prob_sum[e] = prob_sum[e] + probs[e];
        }

        int e1 = 0;
        double p1 = -1.0;
        int e2 = 1;
        double p2 = -1.0;
        for (int e = 0; e < N_EXPERTS; e++) {
            double pe = probs[e];
            if (pe > p1) {
                e2 = e1;
                p2 = p1;
                e1 = e;
                p1 = pe;
            } else if (pe > p2) {
                e2 = e;
                p2 = pe;
            }
        }
        double w_sum = p1 + p2;
        double w1 = p1 / w_sum;
        double w2 = p2 / w_sum;

        layer_counts[e1] = layer_counts[e1] + 1;
        layer_counts[e2] = layer_counts[e2] + 1;
        tot_counts[e1] = tot_counts[e1] + 1;
        tot_counts[e2] = tot_counts[e2] + 1;

        eval_expert_accum(xn, wg, wu, wd, hid, &y[xoff], e1, w1);
        eval_expert_accum(xn, wg, wu, wd, hid, &y[xoff], e2, w2);
    }

    for (int i = 0; i < TOK_SZ; i++) {
        x[i] = y[i];
    }

    double aux = 0.0;
    double inv_disp = 1.0 / (double)(2 * SEQ_T);
    double inv_tok = 1.0 / (double)SEQ_T;
    for (int e = 0; e < N_EXPERTS; e++) {
        double fe = (double)layer_counts[e] * inv_disp;
        double pe = prob_sum[e] * inv_tok;
        aux = aux + fe * pe;
    }
    return (double)N_EXPERTS * aux;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    int64_t acc = 0;
    int ok = (s[0] != '\0');
    for (int i = 0; s[i] != '\0' && ok; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b >= '0' && b <= '9' && acc <= 100000) {
            acc = acc * 10 + (int64_t)(b - '0');
        } else {
            ok = 0;
        }
    }
    if (ok && acc > 0 && acc <= 1000000) {
        return (int)acc;
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int batches = BATCHES_PER_SCALE * scale;
    int total_layers = batches * LAYERS_PER_BATCH;

    double *x = (double *)malloc(sizeof(double) * TOK_SZ);
    double *y = (double *)malloc(sizeof(double) * TOK_SZ);
    double *gamma = (double *)malloc(sizeof(double) * D_MODEL);
    double *wr = (double *)malloc(sizeof(double) * WR_SZ);
    double *br = (double *)malloc(sizeof(double) * N_EXPERTS);
    double *wg = (double *)malloc(sizeof(double) * ALL_EXP);
    double *wu = (double *)malloc(sizeof(double) * ALL_EXP);
    double *wd = (double *)malloc(sizeof(double) * ALL_EXP);
    if (!x || !y || !gamma || !wr || !br || !wg || !wu || !wd) {
        free(x);
        free(y);
        free(gamma);
        free(wr);
        free(br);
        free(wg);
        free(wu);
        free(wd);
        return 1;
    }

    int64_t tot_counts[N_EXPERTS];
    for (int e = 0; e < N_EXPERTS; e++) {
        tot_counts[e] = 0;
    }

    double sum_l2 = 0.0;
    double sum_aux = 0.0;
    uint64_t h = FNV64_OFFSET;
    int64_t seed = 104729LL;

    for (int b = 0; b < batches; b++) {
        seed = fill_range(x, TOK_SZ, seed + 7919LL, 0.001, 0.0);
        for (int ly = 0; ly < LAYERS_PER_BATCH; ly++) {
            seed = fill_range(gamma, D_MODEL, seed + 1009LL, 0.0001, 1.0);
            seed = fill_range(wr, WR_SZ, seed + 2017LL, 0.0005, 0.0);
            seed = fill_range(br, N_EXPERTS, seed + 3023LL, 0.0001, 0.0);
            seed = fill_range(wg, ALL_EXP, seed + 4001LL, 0.00025, 0.0);
            seed = fill_range(wu, ALL_EXP, seed + 5003LL, 0.00025, 0.0);
            seed = fill_range(wd, ALL_EXP, seed + 6007LL, 0.0002, 0.0);
            double aux = run_moe_layer(x, y, gamma, wr, br, wg, wu, wd, tot_counts);
            sum_aux = sum_aux + aux;
        }
        sum_l2 = sum_l2 + l2_norm(x, TOK_SZ);
        h = fnv64_f64_range(h, x, TOK_SZ);
    }

    int64_t total_disp = 0;
    int64_t min_load = tot_counts[0];
    int64_t max_load = tot_counts[0];
    for (int e = 0; e < N_EXPERTS; e++) {
        int64_t c = tot_counts[e];
        total_disp = total_disp + c;
        if (c < min_load) {
            min_load = c;
        }
        if (c > max_load) {
            max_load = c;
        }
        h = fnv64_u32(h, (uint32_t)(c & 4294967295LL));
    }

    double mean_load = (double)total_disp / (double)N_EXPERTS;
    double imbalance = (double)max_load / mean_load;
    double mean_aux = sum_aux / (double)total_layers;

    printf("neural_moe_sparse_router scale=%d batches=%d layers=%d tokens=%d d_model=%d d_ff=%d experts=%d top_k=2\n",
           scale, batches, total_layers, SEQ_T, D_MODEL, D_FF, N_EXPERTS);
    printf("router dispatches=%lld min_load=%lld max_load=%lld imbalance_e6=%lld aux_loss_e6=%lld\n",
           (long long)total_disp,
           (long long)min_load,
           (long long)max_load,
           (long long)round_i64(imbalance * 1.0e6),
           (long long)round_i64(mean_aux * 1.0e6));
    printf("loads=%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld\n",
           (long long)tot_counts[0], (long long)tot_counts[1],
           (long long)tot_counts[2], (long long)tot_counts[3],
           (long long)tot_counts[4], (long long)tot_counts[5],
           (long long)tot_counts[6], (long long)tot_counts[7]);
    printf("metrics l2_norm_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(sum_l2 * 1.0e6),
           (unsigned long long)h);

    free(x);
    free(y);
    free(gamma);
    free(wr);
    free(br);
    free(wg);
    free(wu);
    free(wd);
    return 0;
}
