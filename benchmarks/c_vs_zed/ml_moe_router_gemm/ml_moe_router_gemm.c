/*
 * Sparse Mixture-of-Experts (MoE) Top-2 Router + Expert SwiGLU FFN GEMM (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - 128 tokens x 64 hidden dim, 8 experts, top-2 deterministic gating, D_FF = 128 SwiGLU FFN
 *   - Pre-RMSNorm -> Router GEMM (128x64 @ 64x8) -> Top-2 gating + Switch aux load-balance loss
 *     -> Grouped token dispatch by expert -> Per-expert SwiGLU FFN GEMM -> Weighted combine + residual
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-O3 -ffp-contract=off) with bit-exact Zed parity
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_TOKENS = 128,
    D_MODEL = 64,
    N_EXPERTS = 8,
    TOP_K = 2,
    D_FF = 128,
    N_SLOTS = N_TOKENS * TOP_K,
    BASE_LAYERS = 4,
    INIT_SEED = 133742,
    X_LEN = N_TOKENS * D_MODEL,
    W_ROUTER_LEN = D_MODEL * N_EXPERTS,
    W_EXPERT_MAT = D_FF * D_MODEL,
    W_ALL_EXPERTS = N_EXPERTS * W_EXPERT_MAT,
    N_PARAMS = D_MODEL + W_ROUTER_LEN + 3 * W_ALL_EXPERTS
};

static const double RMS_EPS = 1.0e-5;
static const double INV_D = 0.015625;        /* 1.0 / 64.0 */
static const double INV_TOKENS = 0.0078125;  /* 1.0 / 128.0 */
static const double INV_SLOTS = 0.00390625;  /* 1.0 / 256.0 */
static const char HEX_CH[] = "0123456789abcdef";

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static int64_t f64_to_i64(double x) {
    return (int64_t)x;
}

static int64_t round_i64(double x) {
    return f64_to_i64(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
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
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : 0 - k;
    double base = k >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            sc = sc * base;
        }
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static double fast_sqrt(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double m = x;
    double sc = 1.0;
    while (m >= 2.0) {
        m = m * 0.25;
        sc = sc * 2.0;
    }
    while (m < 0.5) {
        m = m * 4.0;
        sc = sc * 0.5;
    }
    double g = 0.5 * (m + 1.0);
    for (int i = 0; i < 6; i++) {
        g = 0.5 * (g + m / g);
    }
    return g * sc;
}

static void f64_bits_hl(double x, uint32_t *whi_out, uint32_t *wlo_out) {
    if (x == 0.0) {
        *whi_out = 0U;
        *wlo_out = 0U;
        return;
    }
    double ax = fabs_d(x);
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? ax * 1024.0 : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
    int64_t mhi = f64_to_i64(t) & 1048575LL;
    int64_t whi = (x < 0.0 ? 2147483648LL : 0LL) + e * 1048576LL + mhi;
    int64_t wlo = f64_to_i64((t - (double)mhi) * 4294967296.0) & 4294967295LL;
    *whi_out = (uint32_t)whi;
    *wlo_out = (uint32_t)wlo;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t xhi = (uint64_t)(h.hi ^ whi);
    uint64_t nhi = (xhi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 4294967295ULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static Hash64 fnv64_f64_slice(Hash64 h, const double *buf, int n) {
    for (int i = 0; i < n; i++) {
        uint32_t whi = 0U;
        uint32_t wlo = 0U;
        f64_bits_hl(buf[i], &whi, &wlo);
        h = fnv64_mix(h, whi, wlo);
    }
    return h;
}

static void u32_to_hex(uint32_t v, char out[9]) {
    for (int i = 0; i < 8; i++) {
        int shift = (7 - i) * 4;
        out[i] = HEX_CH[(v >> shift) & 15U];
    }
    out[8] = '\0';
}

static int64_t init_mat(double *buf, int n, int64_t seed, double sc) {
    int64_t s = seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        buf[i] = u * sc;
    }
    return s;
}

static int parse_scale(int argc, char **argv) {
    const char *raw = NULL;
    if (argc >= 3 && strcmp(argv[1], "--scale") == 0) {
        raw = argv[2];
    } else if (argc >= 2) {
        raw = argv[1];
    }
    if (raw == NULL) {
        return 1;
    }
    int acc = 0;
    int digits = 0;
    for (size_t i = 0; raw[i] != '\0'; i++) {
        char c = raw[i];
        if (c >= '0' && c <= '9') {
            if (acc < 1000000) {
                acc = acc * 10 + (c - '0');
            }
            digits++;
        } else if ((c == 'x' || c == 'X') && raw[i + 1] == '\0' && digits > 0) {
            break;
        } else {
            return 1;
        }
    }
    if (digits > 0 && acc > 0 && acc <= 1000000) {
        return acc;
    }
    return 1;
}

typedef struct {
    double *rms_w;
    double *w_router;
    double *w_gate;
    double *w_up;
    double *w_down;
} MoeWeights;

typedef struct {
    double *x;
    double *x_norm;
    double *logits;
    int *top_e;
    double *top_w;
    int *counts;
    int *offsets;
    int *cursor;
    int *disp_tok;
    double *disp_wt;
    double *disp_x;
    double *ffn_h;
    double *disp_out;
    double *y;
    double *prob_sum;
    int *expert_hist;
} MoeWork;

static void rmsnorm_forward(const double *x, const double *rms_w, double *x_norm) {
    for (int t = 0; t < N_TOKENS; t++) {
        int base = t * D_MODEL;
        double ss = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double v = x[base + d];
            ss = ss + v * v;
        }
        double inv_rms = 1.0 / fast_sqrt(ss * INV_D + RMS_EPS);
        for (int d = 0; d < D_MODEL; d++) {
            x_norm[base + d] = x[base + d] * inv_rms * rms_w[d];
        }
    }
}

static void router_gemm(const double *x_norm, const double *w_router, double *logits) {
    for (int t = 0; t < N_TOKENS; t++) {
        int x_base = t * D_MODEL;
        int l_base = t * N_EXPERTS;
        for (int e = 0; e < N_EXPERTS; e++) {
            double acc = 0.0;
            for (int d = 0; d < D_MODEL; d++) {
                acc = acc + x_norm[x_base + d] * w_router[d * N_EXPERTS + e];
            }
            logits[l_base + e] = acc;
        }
    }
}

static double route_top2(const double *logits, MoeWork *wk) {
    for (int e = 0; e < N_EXPERTS; e++) {
        wk->counts[e] = 0;
        wk->prob_sum[e] = 0.0;
    }
    for (int t = 0; t < N_TOKENS; t++) {
        int l_base = t * N_EXPERTS;
        int e1 = 0;
        double l1 = logits[l_base];
        int e2 = 1;
        double l2 = logits[l_base + 1];
        if (l2 > l1) {
            e1 = 1;
            l1 = logits[l_base + 1];
            e2 = 0;
            l2 = logits[l_base];
        }
        for (int e = 2; e < N_EXPERTS; e++) {
            double v = logits[l_base + e];
            if (v > l1) {
                e2 = e1;
                l2 = l1;
                e1 = e;
                l1 = v;
            } else if (v > l2) {
                e2 = e;
                l2 = v;
            }
        }
        double d2 = fast_exp(l2 - l1);
        double inv_s = 1.0 / (1.0 + d2);
        wk->top_e[t * TOP_K] = e1;
        wk->top_e[t * TOP_K + 1] = e2;
        wk->top_w[t * TOP_K] = inv_s;
        wk->top_w[t * TOP_K + 1] = d2 * inv_s;
        wk->counts[e1] = wk->counts[e1] + 1;
        wk->counts[e2] = wk->counts[e2] + 1;

        double denom = 0.0;
        for (int e = 0; e < N_EXPERTS; e++) {
            denom = denom + fast_exp(logits[l_base + e] - l1);
        }
        double inv_denom = 1.0 / denom;
        for (int e = 0; e < N_EXPERTS; e++) {
            wk->prob_sum[e] = wk->prob_sum[e] + fast_exp(logits[l_base + e] - l1) * inv_denom;
        }
    }
    double aux_acc = 0.0;
    for (int e = 0; e < N_EXPERTS; e++) {
        double f_e = (double)wk->counts[e] * INV_SLOTS;
        double p_e = wk->prob_sum[e] * INV_TOKENS;
        aux_acc = aux_acc + f_e * p_e;
        wk->expert_hist[e] = wk->expert_hist[e] + wk->counts[e];
    }
    return (double)N_EXPERTS * aux_acc;
}

static void dispatch_tokens(MoeWork *wk) {
    wk->offsets[0] = 0;
    for (int e = 0; e < N_EXPERTS; e++) {
        wk->offsets[e + 1] = wk->offsets[e] + wk->counts[e];
        wk->cursor[e] = wk->offsets[e];
    }
    for (int t = 0; t < N_TOKENS; t++) {
        int src_base = t * D_MODEL;
        for (int k = 0; k < TOP_K; k++) {
            int idx = t * TOP_K + k;
            int e = wk->top_e[idx];
            int slot = wk->cursor[e];
            wk->cursor[e] = slot + 1;
            wk->disp_tok[slot] = t;
            wk->disp_wt[slot] = wk->top_w[idx];
            int dst_base = slot * D_MODEL;
            for (int d = 0; d < D_MODEL; d++) {
                wk->disp_x[dst_base + d] = wk->x_norm[src_base + d];
            }
        }
    }
}

static void experts_swiglu_gemm(const MoeWeights *wt, MoeWork *wk) {
    for (int e = 0; e < N_EXPERTS; e++) {
        int start = wk->offsets[e];
        int end = wk->offsets[e + 1];
        int e_base = e * W_EXPERT_MAT;
        for (int slot = start; slot < end; slot++) {
            int x_base = slot * D_MODEL;
            for (int h = 0; h < D_FF; h++) {
                int w_row = e_base + h * D_MODEL;
                double g_acc = 0.0;
                double u_acc = 0.0;
                for (int d = 0; d < D_MODEL; d++) {
                    double xv = wk->disp_x[x_base + d];
                    g_acc = g_acc + xv * wt->w_gate[w_row + d];
                    u_acc = u_acc + xv * wt->w_up[w_row + d];
                }
                double silu_g = g_acc / (1.0 + fast_exp(0.0 - g_acc));
                wk->ffn_h[h] = silu_g * u_acc;
            }
            for (int o = 0; o < D_MODEL; o++) {
                int wd_row = e_base + o * D_FF;
                double acc = 0.0;
                for (int h = 0; h < D_FF; h++) {
                    acc = acc + wk->ffn_h[h] * wt->w_down[wd_row + h];
                }
                wk->disp_out[x_base + o] = acc;
            }
        }
    }
}

static void combine_residual(MoeWork *wk) {
    for (int i = 0; i < X_LEN; i++) {
        wk->y[i] = wk->x[i];
    }
    for (int slot = 0; slot < N_SLOTS; slot++) {
        int t_base = wk->disp_tok[slot] * D_MODEL;
        int s_base = slot * D_MODEL;
        double w = wk->disp_wt[slot];
        for (int d = 0; d < D_MODEL; d++) {
            wk->y[t_base + d] = wk->y[t_base + d] + w * wk->disp_out[s_base + d];
        }
    }
    for (int i = 0; i < X_LEN; i++) {
        wk->x[i] = wk->y[i];
    }
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int layers = BASE_LAYERS * scale;

    MoeWeights wt;
    wt.rms_w = (double *)malloc((size_t)D_MODEL * sizeof(double));
    wt.w_router = (double *)malloc((size_t)W_ROUTER_LEN * sizeof(double));
    wt.w_gate = (double *)malloc((size_t)W_ALL_EXPERTS * sizeof(double));
    wt.w_up = (double *)malloc((size_t)W_ALL_EXPERTS * sizeof(double));
    wt.w_down = (double *)malloc((size_t)W_ALL_EXPERTS * sizeof(double));

    MoeWork wk;
    wk.x = (double *)malloc((size_t)X_LEN * sizeof(double));
    wk.x_norm = (double *)malloc((size_t)X_LEN * sizeof(double));
    wk.logits = (double *)malloc((size_t)(N_TOKENS * N_EXPERTS) * sizeof(double));
    wk.top_e = (int *)malloc((size_t)N_SLOTS * sizeof(int));
    wk.top_w = (double *)malloc((size_t)N_SLOTS * sizeof(double));
    wk.counts = (int *)malloc((size_t)N_EXPERTS * sizeof(int));
    wk.offsets = (int *)malloc((size_t)(N_EXPERTS + 1) * sizeof(int));
    wk.cursor = (int *)malloc((size_t)N_EXPERTS * sizeof(int));
    wk.disp_tok = (int *)malloc((size_t)N_SLOTS * sizeof(int));
    wk.disp_wt = (double *)malloc((size_t)N_SLOTS * sizeof(double));
    wk.disp_x = (double *)malloc((size_t)(N_SLOTS * D_MODEL) * sizeof(double));
    wk.ffn_h = (double *)malloc((size_t)D_FF * sizeof(double));
    wk.disp_out = (double *)malloc((size_t)(N_SLOTS * D_MODEL) * sizeof(double));
    wk.y = (double *)malloc((size_t)X_LEN * sizeof(double));
    wk.prob_sum = (double *)malloc((size_t)N_EXPERTS * sizeof(double));
    wk.expert_hist = (int *)calloc((size_t)N_EXPERTS, sizeof(int));

    for (int d = 0; d < D_MODEL; d++) {
        wt.rms_w[d] = 1.0;
    }
    int64_t seed = INIT_SEED;
    seed = init_mat(wt.w_router, W_ROUTER_LEN, seed, 0.25);
    seed = init_mat(wt.w_gate, W_ALL_EXPERTS, seed, 0.125);
    seed = init_mat(wt.w_up, W_ALL_EXPERTS, seed, 0.125);
    seed = init_mat(wt.w_down, W_ALL_EXPERTS, seed, 0.125);
    seed = init_mat(wk.x, X_LEN, seed, 0.5);
    (void)seed;

    Hash64 hh;
    hh.hi = 3421674724U;
    hh.lo = 2216829733U;
    double aux_sum = 0.0;
    for (int layer = 0; layer < layers; layer++) {
        rmsnorm_forward(wk.x, wt.rms_w, wk.x_norm);
        router_gemm(wk.x_norm, wt.w_router, wk.logits);
        double aux_loss = route_top2(wk.logits, &wk);
        aux_sum = aux_sum + aux_loss;
        dispatch_tokens(&wk);
        experts_swiglu_gemm(&wt, &wk);
        combine_residual(&wk);

        uint32_t ahi = 0U;
        uint32_t alo = 0U;
        f64_bits_hl(aux_loss, &ahi, &alo);
        hh = fnv64_mix(hh, ahi, alo);
    }

    double l2s = 0.0;
    for (int i = 0; i < X_LEN; i++) {
        l2s = l2s + wk.x[i] * wk.x[i];
    }
    double out_l2 = fast_sqrt(l2s);

    hh = fnv64_f64_slice(hh, wk.x, X_LEN);
    int total_routed = 0;
    int max_exp = 0;
    for (int e = 0; e < N_EXPERTS; e++) {
        total_routed = total_routed + wk.expert_hist[e];
        if (wk.expert_hist[e] > max_exp) {
            max_exp = wk.expert_hist[e];
        }
        hh = fnv64_mix(hh, 0U, (uint32_t)wk.expert_hist[e]);
    }

    int ok = (total_routed == layers * N_SLOTS) ? 1 : 0;
    int64_t l2_e6 = round_i64(out_l2 * 1.0e6);
    int64_t aux_e6 = round_i64(aux_sum * 1.0e6);

    uint32_t l2_hi = 0U;
    uint32_t l2_lo = 0U;
    f64_bits_hl(out_l2, &l2_hi, &l2_lo);
    char l2_hex_hi[9], l2_hex_lo[9], chk_hi[9], chk_lo[9];
    u32_to_hex(l2_hi, l2_hex_hi);
    u32_to_hex(l2_lo, l2_hex_lo);
    u32_to_hex(hh.hi, chk_hi);
    u32_to_hex(hh.lo, chk_lo);

    printf(
        "ml_moe_router_gemm scale=%d layers=%d tokens=%d dim=%d experts=%d top_k=%d d_ff=%d "
        "params=%d routed=%d max_exp=%d aux_e6=%lld out_l2_e6=%lld out_l2_bits=%s%s ok=%d "
        "checksum=%s%s\n",
        scale, layers, N_TOKENS, D_MODEL, N_EXPERTS, TOP_K, D_FF, N_PARAMS, total_routed,
        max_exp, (long long)aux_e6, (long long)l2_e6, l2_hex_hi, l2_hex_lo, ok, chk_hi, chk_lo);

    free(wt.rms_w);
    free(wt.w_router);
    free(wt.w_gate);
    free(wt.w_up);
    free(wt.w_down);
    free(wk.x);
    free(wk.x_norm);
    free(wk.logits);
    free(wk.top_e);
    free(wk.top_w);
    free(wk.counts);
    free(wk.offsets);
    free(wk.cursor);
    free(wk.disp_tok);
    free(wk.disp_wt);
    free(wk.disp_x);
    free(wk.ffn_h);
    free(wk.disp_out);
    free(wk.y);
    free(wk.prob_sum);
    free(wk.expert_hist);
    return 0;
}
