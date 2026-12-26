/*
 * Mixture-of-Experts Top-2 Softmax Gating Router + Grouped Sparse Expert GEMM (C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - 256 tokens x 96 hidden dim, 16 experts, Top-2 softmax gating, capacity=40, D_FF=192 SwiGLU
 *   - Pre-RMSNorm -> Router GEMM -> Stable Softmax + Top-2 Renorm + Switch Aux Loss
 *     -> CSR Grouped Gather -> Sparse Per-Expert SwiGLU GEMM -> Weighted Scatter-Add + Residual
 *   - Strict IEEE-754 non-contracting f64 arithmetic with 100% bit-exact Pure-Zed parity.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_TOKENS = 256,
    D_MODEL = 96,
    N_EXPERTS = 16,
    TOP_K = 2,
    D_FF = 192,
    EXPERT_CAP = 40,
    N_SLOTS = N_TOKENS * TOP_K,
    BASE_LAYERS = 2,
    X_LEN = N_TOKENS * D_MODEL,
    W_ROUTER_LEN = N_EXPERTS * D_MODEL,
    EXPERT_MAT_LEN = D_MODEL * D_FF,
    W_ALL_LEN = N_EXPERTS * EXPERT_MAT_LEN,
    INIT_SEED = 20260409
};

static const double RMS_EPS = 1.0e-5;
static const double NEG_INF = -1.0e30;

typedef struct {
    double *rms_w;
    double *w_router;
    double *w_gate;
    double *w_up;
    double *w_down;
} MoeWeights;

typedef struct {
    int routed;
    int dropped;
    double aux_loss;
} RouteStats;

typedef struct {
    double *x;
    double *x_norm;
    double *x_grp;
    double *h_act;
    double *logits;
    double *probs;
    double *prob_sum;
    int *tok_e;
    double *tok_w;
    int *counts;
    int *offs;
    int *cur;
    int *csr_tok;
    double *csr_w;
    int *expert_hist;
    int total_routed;
    int total_dropped;
    double aux_sum;
    uint64_t hh;
} MoeWork;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static double fast_sqrt(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double m = x;
    double sc = 1.0;
    while (m >= 2.0) {
        m *= 0.25;
        sc *= 2.0;
    }
    while (m < 0.5) {
        m *= 4.0;
        sc *= 0.5;
    }
    double cur = 0.5 * (m + 1.0);
    for (int i = 0; i < 6; i++) {
        cur = 0.5 * (cur + m / cur);
    }
    return cur * sc;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double kd = (double)k;
    double r = x - kd * (2977044471.0 / 4294967296.0) - kd * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
        + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1) != 0) {
            sc *= base;
        }
        e >>= 1;
        if (e > 0) {
            base *= base;
        }
    }
    return p * sc;
}

static int64_t init_mat(double *dst, int len, int64_t seed, double scale) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        dst[i] = u * scale;
    }
    return s;
}

static void rmsnorm_tokens(const double *x, const double *rms_w, double *x_norm) {
    double inv_d = 1.0 / (double)D_MODEL;
    for (int t = 0; t < N_TOKENS; t++) {
        int base = t * D_MODEL;
        double ss = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double v = x[base + d];
            ss += v * v;
        }
        double inv_rms = 1.0 / fast_sqrt(ss * inv_d + RMS_EPS);
        for (int d = 0; d < D_MODEL; d++) {
            x_norm[base + d] = x[base + d] * inv_rms * rms_w[d];
        }
    }
}

static void assign_slot(MoeWork *wk, int slot, int expert, double w, int *routed, int *dropped) {
    if (wk->counts[expert] < EXPERT_CAP) {
        wk->tok_e[slot] = expert;
        wk->tok_w[slot] = w;
        wk->counts[expert] += 1;
        *routed += 1;
    } else {
        wk->tok_e[slot] = -1;
        wk->tok_w[slot] = 0.0;
        *dropped += 1;
    }
}

static RouteStats route_topk_softmax(const double *x_norm, const double *w_router, MoeWork *wk) {
    for (int e = 0; e < N_EXPERTS; e++) {
        wk->counts[e] = 0;
        wk->prob_sum[e] = 0.0;
    }
    int routed = 0;
    int dropped = 0;
    for (int t = 0; t < N_TOKENS; t++) {
        int x_base = t * D_MODEL;
        double max_l = NEG_INF;
        for (int e = 0; e < N_EXPERTS; e++) {
            int w_base = e * D_MODEL;
            double acc = 0.0;
            for (int d = 0; d < D_MODEL; d++) {
                acc += x_norm[x_base + d] * w_router[w_base + d];
            }
            wk->logits[e] = acc;
            if (acc > max_l) {
                max_l = acc;
            }
        }
        double sum_e = 0.0;
        for (int e = 0; e < N_EXPERTS; e++) {
            double ev = fast_exp(wk->logits[e] - max_l);
            wk->probs[e] = ev;
            sum_e += ev;
        }
        double inv_sum = 1.0 / sum_e;
        int e0 = 0;
        int e1 = 1;
        double p0 = NEG_INF;
        double p1 = NEG_INF;
        for (int e = 0; e < N_EXPERTS; e++) {
            double pr = wk->probs[e] * inv_sum;
            wk->probs[e] = pr;
            wk->prob_sum[e] += pr;
            if (pr > p0) {
                e1 = e0;
                p1 = p0;
                e0 = e;
                p0 = pr;
            } else if (pr > p1) {
                e1 = e;
                p1 = pr;
            }
        }
        double inv_top = 1.0 / (p0 + p1);
        int slot0 = t * TOP_K;
        assign_slot(wk, slot0, e0, p0 * inv_top, &routed, &dropped);
        assign_slot(wk, slot0 + 1, e1, p1 * inv_top, &routed, &dropped);
    }
    double inv_routed = routed > 0 ? 1.0 / (double)routed : 0.0;
    double inv_tok = 1.0 / (double)N_TOKENS;
    double aux = 0.0;
    for (int e = 0; e < N_EXPERTS; e++) {
        aux += ((double)wk->counts[e] * inv_routed) * (wk->prob_sum[e] * inv_tok);
    }
    RouteStats rs = { routed, dropped, (double)N_EXPERTS * aux };
    return rs;
}

static void build_csr_dispatch(MoeWork *wk) {
    int pref = 0;
    for (int e = 0; e < N_EXPERTS; e++) {
        wk->offs[e] = pref;
        wk->cur[e] = pref;
        pref += wk->counts[e];
    }
    wk->offs[N_EXPERTS] = pref;
    for (int slot = 0; slot < N_SLOTS; slot++) {
        int e = wk->tok_e[slot];
        if (e >= 0) {
            int pos = wk->cur[e];
            wk->cur[e] = pos + 1;
            int t = slot / TOP_K;
            wk->csr_tok[pos] = t;
            wk->csr_w[pos] = wk->tok_w[slot];
            int src_base = t * D_MODEL;
            int dst_base = pos * D_MODEL;
            for (int d = 0; d < D_MODEL; d++) {
                wk->x_grp[dst_base + d] = wk->x_norm[src_base + d];
            }
        }
    }
}

static void run_grouped_expert_gemm(const MoeWeights *wt, MoeWork *wk) {
    for (int e = 0; e < N_EXPERTS; e++) {
        int s0 = wk->offs[e];
        int s1 = wk->offs[e + 1];
        int e_base = e * EXPERT_MAT_LEN;
        for (int p = s0; p < s1; p++) {
            int x_base = p * D_MODEL;
            for (int j = 0; j < D_FF; j++) {
                int w_base = e_base + j * D_MODEL;
                double g = 0.0;
                double u = 0.0;
                for (int d = 0; d < D_MODEL; d++) {
                    double xv = wk->x_grp[x_base + d];
                    g += xv * wt->w_gate[w_base + d];
                    u += xv * wt->w_up[w_base + d];
                }
                double silu = g / (1.0 + fast_exp(0.0 - g));
                wk->h_act[j] = silu * u;
            }
            int t = wk->csr_tok[p];
            double gw = wk->csr_w[p];
            int y_base = t * D_MODEL;
            for (int d = 0; d < D_MODEL; d++) {
                int wd_base = e_base + d * D_FF;
                double acc = 0.0;
                for (int j = 0; j < D_FF; j++) {
                    acc += wk->h_act[j] * wt->w_down[wd_base + j];
                }
                wk->x[y_base + d] += gw * acc;
            }
        }
    }
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    int64_t acc = 0;
    int ok = s[0] != '\0';
    for (int i = 0; s[i] != '\0' && ok; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && acc <= 1000000LL) {
            acc = acc * 10LL + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000LL) ? (int)acc : 1;
}

static void init_state(MoeWeights *wt, MoeWork *wk) {
    wt->rms_w = (double *)calloc((size_t)D_MODEL, sizeof(double));
    wt->w_router = (double *)calloc((size_t)W_ROUTER_LEN, sizeof(double));
    wt->w_gate = (double *)calloc((size_t)W_ALL_LEN, sizeof(double));
    wt->w_up = (double *)calloc((size_t)W_ALL_LEN, sizeof(double));
    wt->w_down = (double *)calloc((size_t)W_ALL_LEN, sizeof(double));
    wk->x = (double *)calloc((size_t)X_LEN, sizeof(double));
    wk->x_norm = (double *)calloc((size_t)X_LEN, sizeof(double));
    wk->x_grp = (double *)calloc((size_t)(N_SLOTS * D_MODEL), sizeof(double));
    wk->h_act = (double *)calloc((size_t)D_FF, sizeof(double));
    wk->logits = (double *)calloc((size_t)N_EXPERTS, sizeof(double));
    wk->probs = (double *)calloc((size_t)N_EXPERTS, sizeof(double));
    wk->prob_sum = (double *)calloc((size_t)N_EXPERTS, sizeof(double));
    wk->tok_e = (int *)calloc((size_t)N_SLOTS, sizeof(int));
    wk->tok_w = (double *)calloc((size_t)N_SLOTS, sizeof(double));
    wk->counts = (int *)calloc((size_t)N_EXPERTS, sizeof(int));
    wk->offs = (int *)calloc((size_t)(N_EXPERTS + 1), sizeof(int));
    wk->cur = (int *)calloc((size_t)N_EXPERTS, sizeof(int));
    wk->csr_tok = (int *)calloc((size_t)N_SLOTS, sizeof(int));
    wk->csr_w = (double *)calloc((size_t)N_SLOTS, sizeof(double));
    wk->expert_hist = (int *)calloc((size_t)N_EXPERTS, sizeof(int));
    wk->total_routed = 0;
    wk->total_dropped = 0;
    wk->aux_sum = 0.0;
    wk->hh = 14695981039346656037ULL;
    for (int d = 0; d < D_MODEL; d++) {
        wt->rms_w[d] = 0.95 + 0.1 * ((double)d / (double)D_MODEL);
    }
    int64_t s1 = init_mat(wt->w_router, W_ROUTER_LEN, INIT_SEED, 0.35);
    int64_t s2 = init_mat(wt->w_gate, W_ALL_LEN, s1, 0.125);
    int64_t s3 = init_mat(wt->w_up, W_ALL_LEN, s2, 0.125);
    int64_t s4 = init_mat(wt->w_down, W_ALL_LEN, s3, 0.125);
    (void)init_mat(wk->x, X_LEN, s4, 0.5);
}

static void free_state(MoeWeights *wt, MoeWork *wk) {
    free(wt->rms_w);
    free(wt->w_router);
    free(wt->w_gate);
    free(wt->w_up);
    free(wt->w_down);
    free(wk->x);
    free(wk->x_norm);
    free(wk->x_grp);
    free(wk->h_act);
    free(wk->logits);
    free(wk->probs);
    free(wk->prob_sum);
    free(wk->tok_e);
    free(wk->tok_w);
    free(wk->counts);
    free(wk->offs);
    free(wk->cur);
    free(wk->csr_tok);
    free(wk->csr_w);
    free(wk->expert_hist);
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int layers = BASE_LAYERS * scale;
    MoeWeights wt;
    MoeWork wk;
    init_state(&wt, &wk);

    for (int layer = 0; layer < layers; layer++) {
        rmsnorm_tokens(wk.x, wt.rms_w, wk.x_norm);
        RouteStats rs = route_topk_softmax(wk.x_norm, wt.w_router, &wk);
        build_csr_dispatch(&wk);
        run_grouped_expert_gemm(&wt, &wk);
        wk.total_routed += rs.routed;
        wk.total_dropped += rs.dropped;
        wk.aux_sum += rs.aux_loss;
        wk.hh = fnv64_step(wk.hh, round_i64(rs.aux_loss * 1.0e6));
        for (int e = 0; e < N_EXPERTS; e++) {
            wk.expert_hist[e] += wk.counts[e];
            wk.hh = fnv64_step(wk.hh, (int64_t)wk.counts[e]);
        }
    }

    double l2s = 0.0;
    for (int i = 0; i < X_LEN; i++) {
        double v = wk.x[i];
        l2s += v * v;
        wk.hh = fnv64_step(wk.hh, round_i64(v * 1.0e6));
    }
    double out_l2 = fast_sqrt(l2s);

    int max_load = wk.expert_hist[0];
    int min_load = wk.expert_hist[0];
    for (int e = 0; e < N_EXPERTS; e++) {
        int c = wk.expert_hist[e];
        if (c > max_load) {
            max_load = c;
        }
        if (c < min_load) {
            min_load = c;
        }
        wk.hh = fnv64_step(wk.hh, (int64_t)c);
    }

    printf("ml_moe_router_topk_gemm scale=%d layers=%d tokens=%d dim=%d experts=%d top_k=%d d_ff=%d cap=%d\n",
           scale, layers, N_TOKENS, D_MODEL, N_EXPERTS, TOP_K, D_FF, EXPERT_CAP);
    printf("stats routed=%d dropped=%d max_load=%d min_load=%d aux_loss_e6=%lld\n",
           wk.total_routed, wk.total_dropped, max_load, min_load, (long long)round_i64(wk.aux_sum * 1.0e6));
    printf("result out_l2_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(out_l2 * 1.0e6), (unsigned long long)wk.hh);

    free_state(&wt, &wk);
    return 0;
}
