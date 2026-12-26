/* Mixture-of-Experts Top-2 Softmax Router + Sparse SwiGLU GEMM Dispatch Benchmark (C99 Reference).
 *
 * Workload: 2-layer Mixtral-style Mixture-of-Experts FFN stack (N_LAYERS=2, N_TOKENS=256,
 *           N_EXPERTS=8, TOP_K=2, D_MODEL=128, D_FF=256) with pre-norm RMSNorm, dense router
 *           gating GEMM, numerically stable softmax + Switch load-balancing auxiliary loss,
 *           deterministic Top-2 expert selection & weight renormalization, CSR token-to-expert
 *           permutation, sparse per-expert SwiGLU GEMM dispatch, weighted scatter-add, and
 *           residual accumulation.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (pure-f64 sqrt/exp, no libm).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_LAYERS = 2,
    N_TOKENS = 256,
    N_EXPERTS = 8,
    TOP_K = 2,
    D_MODEL = 128,
    D_FF = 256,
    TOTAL_SLOTS = N_TOKENS * TOP_K,
    X_LEN = N_TOKENS * D_MODEL,

    OFF_RMS = 0,
    OFF_ROUTER = OFF_RMS + D_MODEL,
    OFF_EXPERTS = OFF_ROUTER + N_EXPERTS * D_MODEL,

    EXPERT_GATE_OFF = 0,
    EXPERT_UP_OFF = D_FF * D_MODEL,
    EXPERT_DOWN_OFF = 2 * D_FF * D_MODEL,
    EXPERT_STRIDE = 3 * D_FF * D_MODEL,

    LAYER_WEIGHT_LEN = OFF_EXPERTS + N_EXPERTS * EXPERT_STRIDE,
    TOTAL_WEIGHTS = N_LAYERS * LAYER_WEIGHT_LEN
};

static const double RMS_EPS = 1.0e-5;
static const double NEG_INF = -1.0e30;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int64_t dispatched_pairs;
    int64_t route_hash;
    int64_t max_expert_load;
    double sum_aux_loss;
    double sum_top1_prob;
    double sum_y_sq;
    uint64_t fnv64;
} Stats;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static double fast_sqrt(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double m = x;
    double sc = 1.0;
    while (m >= 4.0) {
        m = m * 0.25;
        sc = sc * 2.0;
    }
    while (m < 0.25) {
        m = m * 4.0;
        sc = sc * 0.5;
    }
    double v = 0.5 * (1.0 + m);
    for (int i = 0; i < 6; ++i) {
        v = 0.5 * (v + m / v);
    }
    return v * sc;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = (k >= 0) ? k : (0 - k);
    double base = (k >= 0) ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc = acc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static double silu_d(double x) {
    return x / (1.0 + fast_exp(0.0 - x));
}

static uint64_t fnv64_mix_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        double ax = fabs_d(x);
        int small = (ax < 0.0009765625 && ax > 0.0);
        double m = small ? (ax * 1024.0) : ax;
        int64_t e = small ? 1013 : 1023;
        while (m >= 2.0 && e < 2046) {
            m = m * 0.5;
            e += 1;
        }
        while (m > 0.0 && m < 1.0 && e > 0) {
            m = m * 2.0;
            e -= 1;
        }
        double t = ((e > 0) ? (m - 1.0) : (m * 0.5)) * 1048576.0;
        uint64_t mhi = ((uint64_t)(int64_t)t) & 1048575ULL;
        uint64_t whi = ((x < 0.0) ? 2147483648ULL : 0ULL) + (uint64_t)e * 1048576ULL + mhi;
        uint64_t wlo = ((uint64_t)(int64_t)((t - (double)mhi) * 4294967296.0)) & 4294967295ULL;
        bits = (whi << 32) | wlo;
    }
    return (h ^ bits) * FNV64_PRIME;
}

static uint64_t fnv64_range(uint64_t h, const double *a, int off, int len) {
    for (int i = 0; i < len; ++i) {
        h = fnv64_mix_f64(h, a[off + i]);
    }
    return h;
}

static double dot_slice(const double *a, int a_off, const double *b, int b_off, int len) {
    double acc = 0.0;
    for (int k = 0; k < len; ++k) {
        acc = acc + a[a_off + k] * b[b_off + k];
    }
    return acc;
}

static void init_weights(double *weights) {
    int64_t seed = 421337LL;
    double inv_rm = 1.0 / fast_sqrt((double)D_MODEL);
    double inv_ff = 1.0 / fast_sqrt((double)D_FF);
    for (int layer = 0; layer < N_LAYERS; ++layer) {
        int lbase = layer * LAYER_WEIGHT_LEN;
        for (int i = 0; i < D_MODEL; ++i) {
            seed = lcg_next(seed);
            double u = (double)(seed & 65535LL) / 32768.0 - 1.0;
            weights[lbase + OFF_RMS + i] = 0.9 + 0.2 * u;
        }
        for (int i = 0; i < N_EXPERTS * D_MODEL; ++i) {
            seed = lcg_next(seed);
            double u = (double)(seed & 65535LL) / 32768.0 - 1.0;
            weights[lbase + OFF_ROUTER + i] = u * inv_rm * 1.4;
        }
        for (int e = 0; e < N_EXPERTS; ++e) {
            int ebase = lbase + OFF_EXPERTS + e * EXPERT_STRIDE;
            double e_bias = 0.85 + 0.04 * (double)e;
            for (int i = 0; i < 2 * D_FF * D_MODEL; ++i) {
                seed = lcg_next(seed);
                double u = (double)(seed & 65535LL) / 32768.0 - 1.0;
                weights[ebase + i] = u * inv_rm * 0.55 * e_bias;
            }
            for (int i = 0; i < D_MODEL * D_FF; ++i) {
                seed = lcg_next(seed);
                double u = (double)(seed & 65535LL) / 32768.0 - 1.0;
                weights[ebase + EXPERT_DOWN_OFF + i] = u * inv_ff * 0.55 * e_bias;
            }
        }
    }
}

static void init_tokens(double *x, int pass) {
    int64_t seed = 918273LL + (int64_t)pass * 7919LL;
    for (int t = 0; t < N_TOKENS; ++t) {
        int x_off = t * D_MODEL;
        int cluster = (t + pass) & 7;
        for (int d = 0; d < D_MODEL; ++d) {
            seed = lcg_next(seed);
            double u = (double)(seed & 65535LL) / 32768.0 - 1.0;
            double mode = (((d & 7) == cluster) ? 0.35 : -0.05);
            x[x_off + d] = 0.45 * u + mode;
        }
    }
}

static void rms_norm_tokens(const double *x, const double *weights, int rms_off, double *x_norm) {
    for (int t = 0; t < N_TOKENS; ++t) {
        int off = t * D_MODEL;
        double sq = 0.0;
        for (int d = 0; d < D_MODEL; ++d) {
            double v = x[off + d];
            sq = sq + v * v;
        }
        double inv = 1.0 / fast_sqrt(sq / (double)D_MODEL + RMS_EPS);
        for (int d = 0; d < D_MODEL; ++d) {
            x_norm[off + d] = x[off + d] * inv * weights[rms_off + d];
        }
    }
}

static void route_topk(
    const double *x_norm,
    const double *weights,
    int router_off,
    int *top_e0,
    int *top_e1,
    double *top_w0,
    double *top_w1,
    int *e_counts,
    int *e_offsets,
    int *e_cursor,
    int *disp_tok,
    double *disp_w,
    Stats *st
) {
    double logits[N_EXPERTS];
    double probs[N_EXPERTS];
    double prob_sum[N_EXPERTS];
    for (int e = 0; e < N_EXPERTS; ++e) {
        e_counts[e] = 0;
        prob_sum[e] = 0.0;
    }

    for (int t = 0; t < N_TOKENS; ++t) {
        int x_off = t * D_MODEL;
        double max_l = NEG_INF;
        for (int e = 0; e < N_EXPERTS; ++e) {
            double lv = dot_slice(x_norm, x_off, weights, router_off + e * D_MODEL, D_MODEL);
            logits[e] = lv;
            if (lv > max_l) {
                max_l = lv;
            }
        }
        double sum_e = 0.0;
        for (int e = 0; e < N_EXPERTS; ++e) {
            double ev = fast_exp(logits[e] - max_l);
            probs[e] = ev;
            sum_e = sum_e + ev;
        }
        double inv_s = 1.0 / sum_e;
        int e0 = 0;
        double p0 = NEG_INF;
        int e1 = 1;
        double p1 = NEG_INF;
        for (int e = 0; e < N_EXPERTS; ++e) {
            double pe = probs[e] * inv_s;
            prob_sum[e] = prob_sum[e] + pe;
            if (pe > p0) {
                e1 = e0;
                p1 = p0;
                e0 = e;
                p0 = pe;
            } else if (pe > p1) {
                e1 = e;
                p1 = pe;
            }
        }
        double w_inv = 1.0 / (p0 + p1);
        top_e0[t] = e0;
        top_e1[t] = e1;
        top_w0[t] = p0 * w_inv;
        top_w1[t] = p1 * w_inv;
        e_counts[e0] += 1;
        e_counts[e1] += 1;
        st->sum_top1_prob = st->sum_top1_prob + p0;
        st->route_hash = ((st->route_hash * 131LL) + (int64_t)(e0 * N_EXPERTS + e1 + 1)) & 2147483647LL;
    }

    int acc_off = 0;
    double aux = 0.0;
    for (int e = 0; e < N_EXPERTS; ++e) {
        int c = e_counts[e];
        e_offsets[e] = acc_off;
        e_cursor[e] = acc_off;
        acc_off += c;
        if ((int64_t)c > st->max_expert_load) {
            st->max_expert_load = (int64_t)c;
        }
        double frac = (double)c / (double)TOTAL_SLOTS;
        double mean_p = prob_sum[e] / (double)N_TOKENS;
        aux = aux + frac * mean_p;
    }
    e_offsets[N_EXPERTS] = acc_off;
    st->sum_aux_loss = st->sum_aux_loss + (double)N_EXPERTS * aux;

    for (int t = 0; t < N_TOKENS; ++t) {
        int e0 = top_e0[t];
        int s0 = e_cursor[e0];
        disp_tok[s0] = t;
        disp_w[s0] = top_w0[t];
        e_cursor[e0] = s0 + 1;

        int e1 = top_e1[t];
        int s1 = e_cursor[e1];
        disp_tok[s1] = t;
        disp_w[s1] = top_w1[t];
        e_cursor[e1] = s1 + 1;
    }
}

static void dispatch_experts_swiglu(
    const double *x_norm,
    const double *weights,
    int experts_off,
    const int *e_offsets,
    const int *disp_tok,
    const double *disp_w,
    double *h_buf,
    double *y_acc,
    Stats *st
) {
    for (int i = 0; i < X_LEN; ++i) {
        y_acc[i] = 0.0;
    }
    for (int e = 0; e < N_EXPERTS; ++e) {
        int start = e_offsets[e];
        int end = e_offsets[e + 1];
        if (start >= end) {
            continue;
        }
        int ebase = experts_off + e * EXPERT_STRIDE;
        int gate_off = ebase + EXPERT_GATE_OFF;
        int up_off = ebase + EXPERT_UP_OFF;
        int down_off = ebase + EXPERT_DOWN_OFF;
        for (int slot = start; slot < end; ++slot) {
            int tok = disp_tok[slot];
            double wt = disp_w[slot];
            int x_off = tok * D_MODEL;
            for (int j = 0; j < D_FF; ++j) {
                int w_row = j * D_MODEL;
                double g = dot_slice(x_norm, x_off, weights, gate_off + w_row, D_MODEL);
                double u = dot_slice(x_norm, x_off, weights, up_off + w_row, D_MODEL);
                h_buf[j] = silu_d(g) * u;
            }
            for (int d = 0; d < D_MODEL; ++d) {
                double o = dot_slice(h_buf, 0, weights, down_off + d * D_FF, D_FF);
                y_acc[x_off + d] = y_acc[x_off + d] + wt * o;
            }
            st->dispatched_pairs += 1;
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        char c = s[i];
        if (c < '0' || c > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (int)(c - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    double *weights = (double *)malloc((size_t)TOTAL_WEIGHTS * sizeof(double));
    double *x = (double *)malloc((size_t)X_LEN * sizeof(double));
    double *x_norm = (double *)malloc((size_t)X_LEN * sizeof(double));
    double *y_acc = (double *)malloc((size_t)X_LEN * sizeof(double));
    double *h_buf = (double *)malloc((size_t)D_FF * sizeof(double));
    double *top_w0 = (double *)malloc((size_t)N_TOKENS * sizeof(double));
    double *top_w1 = (double *)malloc((size_t)N_TOKENS * sizeof(double));
    double *disp_w = (double *)malloc((size_t)TOTAL_SLOTS * sizeof(double));
    int *top_e0 = (int *)malloc((size_t)N_TOKENS * sizeof(int));
    int *top_e1 = (int *)malloc((size_t)N_TOKENS * sizeof(int));
    int *e_counts = (int *)malloc((size_t)N_EXPERTS * sizeof(int));
    int *e_offsets = (int *)malloc((size_t)(N_EXPERTS + 1) * sizeof(int));
    int *e_cursor = (int *)malloc((size_t)N_EXPERTS * sizeof(int));
    int *disp_tok = (int *)malloc((size_t)TOTAL_SLOTS * sizeof(int));

    if (!weights || !x || !x_norm || !y_acc || !h_buf || !top_w0 || !top_w1 || !disp_w
        || !top_e0 || !top_e1 || !e_counts || !e_offsets || !e_cursor || !disp_tok) {
        return 1;
    }

    init_weights(weights);
    Stats st = {0, 17, 0, 0.0, 0.0, 0.0, FNV64_OFFSET};

    for (int pass = 0; pass < scale; ++pass) {
        init_tokens(x, pass);
        for (int layer = 0; layer < N_LAYERS; ++layer) {
            int lbase = layer * LAYER_WEIGHT_LEN;
            rms_norm_tokens(x, weights, lbase + OFF_RMS, x_norm);
            route_topk(
                x_norm, weights, lbase + OFF_ROUTER,
                top_e0, top_e1, top_w0, top_w1,
                e_counts, e_offsets, e_cursor, disp_tok, disp_w, &st
            );
            dispatch_experts_swiglu(
                x_norm, weights, lbase + OFF_EXPERTS,
                e_offsets, disp_tok, disp_w, h_buf, y_acc, &st
            );
            for (int i = 0; i < X_LEN; ++i) {
                x[i] = x[i] + y_acc[i];
            }
        }
        double y_sq = 0.0;
        for (int i = 0; i < X_LEN; ++i) {
            y_sq = y_sq + x[i] * x[i];
        }
        st.sum_y_sq = st.sum_y_sq + y_sq;
        st.fnv64 = fnv64_range(st.fnv64, x, 0, X_LEN);
    }

    printf(
        "ml_moe_topk_router_gemm scale=%d layers=%d tokens=%d experts=%d topk=%d d=%d ff=%d pairs=%lld\n"
        "stats route_hash=%lld max_load=%lld aux_e6=%lld top1_e6=%lld y_sq_e6=%lld fnv64=%016llx\n",
        scale, N_LAYERS, N_TOKENS, N_EXPERTS, TOP_K, D_MODEL, D_FF,
        (long long)st.dispatched_pairs,
        (long long)st.route_hash,
        (long long)st.max_expert_load,
        (long long)round_i64(st.sum_aux_loss * 1.0e6),
        (long long)round_i64(st.sum_top1_prob * 1.0e6),
        (long long)round_i64(st.sum_y_sq * 1.0e6),
        (unsigned long long)st.fnv64
    );

    free(weights);
    free(x);
    free(x_norm);
    free(y_acc);
    free(h_buf);
    free(top_w0);
    free(top_w1);
    free(disp_w);
    free(top_e0);
    free(top_e1);
    free(e_counts);
    free(e_offsets);
    free(e_cursor);
    free(disp_tok);
    return 0;
}
