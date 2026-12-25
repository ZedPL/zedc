/* Sparse Mixture-of-Experts (MoE) Top-K Gating Router + Token Dispatch + SwiGLU FFN (C99).
 *
 * Workload: Multi-layer MoE transformer block with RMSNorm, noisy top-4 softmax router
 *           gating over 16 experts, router Z-loss, capacity-limited token-to-expert
 *           dispatch packing with overflow tracking, grouped expert SwiGLU FFN execution,
 *           always-active shared SwiGLU expert residual combine, load-balance auxiliary
 *           loss, L2 norm aggregation, and IEEE-754 64-bit FNV-1a checksum parity.
 * Config:   T=96, D=32, D_ff=64, D_shared=32, E=16, top_k=4, cap=30, layers=2, batches=4*scale.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    SEQ_T = 96,
    D_MODEL = 32,
    D_FF = 64,
    D_SHARED = 32,
    N_EXPERTS = 16,
    TOP_K = 4,
    CAPACITY = 30,
    LAYERS_PER_BATCH = 2,
    BATCHES_PER_SCALE = 4,
    TOK_SZ = SEQ_T * D_MODEL,
    WR_SZ = N_EXPERTS * D_MODEL,
    EXP_MAT = D_FF * D_MODEL,
    ALL_EXP = N_EXPERTS * EXP_MAT,
    SH_MAT = D_SHARED * D_MODEL,
    DISP_SZ = N_EXPERTS * CAPACITY
};

static const double RMS_EPS = 1.0e-6;
static const double SHARED_ALPHA = 0.25;
static const double LN2_HI = 2977044471.0 / 4294967296.0;
static const double LN2_LO = 1.9082149292705877e-10;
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
    double r = (x - (double)k * LN2_HI) - (double)k * LN2_LO;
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

static double fast_ln(double x) {
    if (x <= 0.0) {
        return -100.0;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 2.0 && e < 1024) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 1.0 && e > -1024) {
        m = m * 2.0;
        e = e - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double poly = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * (1.0 / 9.0 + u2 * (1.0 / 11.0)))));
    return 2.0 * u * poly + (double)e * (LN2_HI + LN2_LO);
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

static int64_t fill_range(double *dst, int len, int64_t seed, double sc, double bias) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        dst[i] = bias + (double)((s % 2001LL) - 1000LL) * sc;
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

typedef struct {
    double x[TOK_SZ];
    double y[TOK_SZ];
    double xn[TOK_SZ];
    double gamma[D_MODEL];
    double wr[WR_SZ];
    double br[N_EXPERTS];
    double wg[ALL_EXP];
    double wu[ALL_EXP];
    double wd[ALL_EXP];
    double swg[SH_MAT];
    double swu[SH_MAT];
    double swd[SH_MAT];
    double logits[N_EXPERTS];
    double probs[N_EXPERTS];
    double psum[N_EXPERTS];
    double hid[D_FF];
    double top_p[TOP_K];
    double disp_wt[DISP_SZ];
    int disp_tok[DISP_SZ];
    int slot_cnt[N_EXPERTS];
    int top_e[TOP_K];
} MoeWorkspace;

typedef struct {
    double sum_l2;
    double sum_aux;
    double sum_zloss;
    int64_t total_dropped;
    uint64_t hash;
    int64_t seed;
    int64_t total_cnt[N_EXPERTS];
} BenchState;

static void eval_swiglu_accum(const double *xn, int xn_off, const double *wg, const double *wu,
                              const double *wd, int base_off, int d_hid, double *hid,
                              double *y, int y_off, double weight) {
    for (int h = 0; h < d_hid; h++) {
        int roff = base_off + h * D_MODEL;
        double gv = dot_vec(xn, xn_off, wg, roff, D_MODEL);
        double uv = dot_vec(xn, xn_off, wu, roff, D_MODEL);
        double silu = gv / (1.0 + fast_exp(0.0 - gv));
        hid[h] = silu * uv;
    }
    for (int d = 0; d < D_MODEL; d++) {
        double out_d = dot_vec(hid, 0, wd, base_off + d * d_hid, d_hid);
        y[y_off + d] = y[y_off + d] + weight * out_d;
    }
}

static int64_t route_and_dispatch_token(MoeWorkspace *ws, int tok, int64_t seed,
                                        double *z_loss_acc, int64_t *dropped_acc,
                                        int64_t *total_cnt) {
    int toff = tok * D_MODEL;
    double sq = 0.0;
    for (int d = 0; d < D_MODEL; d++) {
        double v = ws->x[toff + d];
        sq = sq + v * v;
        ws->y[toff + d] = v;
    }
    double inv_rms = 1.0 / sqrt(sq / (double)D_MODEL + RMS_EPS);
    for (int d = 0; d < D_MODEL; d++) {
        ws->xn[toff + d] = ws->x[toff + d] * inv_rms * ws->gamma[d];
    }

    int64_t s = seed;
    double mx = -1.0e30;
    for (int e = 0; e < N_EXPERTS; e++) {
        s = lcg_next(s);
        double jitter = (double)((s % 2001LL) - 1000LL) * 0.0002;
        double skew = (double)((e % 4) - 1) * 0.08;
        double lv = dot_vec(ws->xn, toff, ws->wr, e * D_MODEL, D_MODEL) + ws->br[e] + skew + jitter;
        ws->logits[e] = lv;
        if (lv > mx) {
            mx = lv;
        }
    }

    double ps = 0.0;
    for (int e = 0; e < N_EXPERTS; e++) {
        double pe = fast_exp(ws->logits[e] - mx);
        ws->probs[e] = pe;
        ps = ps + pe;
    }
    double lse = mx + fast_ln(ps);
    *z_loss_acc = *z_loss_acc + lse * lse;

    double inv_p = 1.0 / ps;
    for (int e = 0; e < N_EXPERTS; e++) {
        double pe = ws->probs[e] * inv_p;
        ws->probs[e] = pe;
        ws->psum[e] = ws->psum[e] + pe;
    }

    int used_mask = 0;
    double w_sum = 0.0;
    for (int k = 0; k < TOP_K; k++) {
        int best_e = 0;
        double best_p = -1.0;
        for (int e = 0; e < N_EXPERTS; e++) {
            if ((used_mask & (1 << e)) == 0 && ws->probs[e] > best_p) {
                best_p = ws->probs[e];
                best_e = e;
            }
        }
        used_mask = used_mask | (1 << best_e);
        ws->top_e[k] = best_e;
        ws->top_p[k] = best_p;
        w_sum = w_sum + best_p;
    }

    double inv_w = 1.0 / w_sum;
    for (int k = 0; k < TOP_K; k++) {
        int e = ws->top_e[k];
        double w = ws->top_p[k] * inv_w;
        int slot = ws->slot_cnt[e];
        if (slot < CAPACITY) {
            int idx = e * CAPACITY + slot;
            ws->disp_tok[idx] = tok;
            ws->disp_wt[idx] = w;
            ws->slot_cnt[e] = slot + 1;
            total_cnt[e] = total_cnt[e] + 1;
        } else {
            *dropped_acc = *dropped_acc + 1;
        }
    }
    return s;
}

static int64_t run_moe_layer(MoeWorkspace *ws, BenchState *st, int64_t seed) {
    for (int e = 0; e < N_EXPERTS; e++) {
        ws->psum[e] = 0.0;
        ws->slot_cnt[e] = 0;
    }
    int64_t s = seed;
    double z_loss_sum = 0.0;
    for (int t = 0; t < SEQ_T; t++) {
        s = route_and_dispatch_token(ws, t, s, &z_loss_sum, &st->total_dropped, st->total_cnt);
    }

    int total_routed = 0;
    for (int e = 0; e < N_EXPERTS; e++) {
        int cnt = ws->slot_cnt[e];
        total_routed = total_routed + cnt;
        int base_off = e * EXP_MAT;
        for (int sl = 0; sl < cnt; sl++) {
            int idx = e * CAPACITY + sl;
            int tok = ws->disp_tok[idx];
            double w = ws->disp_wt[idx];
            eval_swiglu_accum(ws->xn, tok * D_MODEL, ws->wg, ws->wu, ws->wd,
                              base_off, D_FF, ws->hid, ws->y, tok * D_MODEL, w);
        }
    }

    for (int t = 0; t < SEQ_T; t++) {
        eval_swiglu_accum(ws->xn, t * D_MODEL, ws->swg, ws->swu, ws->swd,
                          0, D_SHARED, ws->hid, ws->y, t * D_MODEL, SHARED_ALPHA);
    }

    for (int i = 0; i < TOK_SZ; i++) {
        ws->x[i] = ws->y[i];
    }

    double inv_disp = (total_routed > 0) ? (1.0 / (double)total_routed) : 0.0;
    double inv_tok = 1.0 / (double)SEQ_T;
    double aux = 0.0;
    for (int e = 0; e < N_EXPERTS; e++) {
        double fe = (double)ws->slot_cnt[e] * inv_disp;
        double pe = ws->psum[e] * inv_tok;
        aux = aux + fe * pe;
    }
    st->sum_aux = st->sum_aux + (double)N_EXPERTS * aux;
    st->sum_zloss = st->sum_zloss + z_loss_sum * inv_tok;
    return s;
}

static void run_batch(MoeWorkspace *ws, BenchState *st) {
    int64_t s = fill_range(ws->x, TOK_SZ, st->seed + 7919LL, 0.001, 0.0);
    for (int ly = 0; ly < LAYERS_PER_BATCH; ly++) {
        s = fill_range(ws->gamma, D_MODEL, s + 1009LL, 0.0001, 1.0);
        s = fill_range(ws->wr, WR_SZ, s + 2017LL, 0.0005, 0.0);
        s = fill_range(ws->br, N_EXPERTS, s + 3023LL, 0.0002, 0.0);
        s = fill_range(ws->wg, ALL_EXP, s + 4001LL, 0.00025, 0.0);
        s = fill_range(ws->wu, ALL_EXP, s + 5003LL, 0.00025, 0.0);
        s = fill_range(ws->wd, ALL_EXP, s + 6007LL, 0.0002, 0.0);
        s = fill_range(ws->swg, SH_MAT, s + 7001LL, 0.0003, 0.0);
        s = fill_range(ws->swu, SH_MAT, s + 8009LL, 0.0003, 0.0);
        s = fill_range(ws->swd, SH_MAT, s + 9001LL, 0.00025, 0.0);
        s = run_moe_layer(ws, st, s);
    }
    st->hash = fnv64_f64_range(st->hash, ws->x, TOK_SZ);
    st->sum_l2 = st->sum_l2 + l2_norm(ws->x, TOK_SZ);
    st->seed = s;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9' || acc > 100000LL) {
            return def_val;
        }
        acc = acc * 10LL + (int64_t)(c - '0');
    }
    return (acc > 0LL && acc <= 1000000LL) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int batches = BATCHES_PER_SCALE * scale;
    int total_layers = batches * LAYERS_PER_BATCH;

    MoeWorkspace *ws = (MoeWorkspace *)calloc(1, sizeof(MoeWorkspace));
    if (!ws) {
        return 1;
    }
    BenchState st;
    memset(&st, 0, sizeof(st));
    st.hash = FNV64_OFFSET;
    st.seed = 2654435761LL & 2147483647LL;

    for (int b = 0; b < batches; b++) {
        run_batch(ws, &st);
    }

    int64_t td = 0;
    int64_t mn = st.total_cnt[0];
    int64_t mx = st.total_cnt[0];
    uint64_t h = st.hash;
    for (int e = 0; e < N_EXPERTS; e++) {
        int64_t c = st.total_cnt[e];
        td = td + c;
        if (c < mn) {
            mn = c;
        }
        if (c > mx) {
            mx = c;
        }
        h = fnv64_u32(h, (uint32_t)c);
    }
    h = fnv64_u32(h, (uint32_t)st.total_dropped);

    double mean_load = (double)td / (double)N_EXPERTS;
    double imbalance = (double)mx / mean_load;
    double mean_aux = st.sum_aux / (double)total_layers;
    double mean_zloss = st.sum_zloss / (double)total_layers;

    printf("neural_moe_router_topk scale=%d batches=%d layers=%d tokens=%d d_model=%d"
           " d_ff=%d d_shared=%d experts=%d top_k=%d cap=%d\n",
           scale, batches, total_layers, SEQ_T, D_MODEL, D_FF, D_SHARED, N_EXPERTS, TOP_K, CAPACITY);
    printf("router dispatches=%lld dropped=%lld min_load=%lld max_load=%lld"
           " imbalance_e6=%lld aux_loss_e6=%lld z_loss_e6=%lld\n",
           (long long)td, (long long)st.total_dropped, (long long)mn, (long long)mx,
           (long long)round_i64(imbalance * 1.0e6), (long long)round_i64(mean_aux * 1.0e6),
           (long long)round_i64(mean_zloss * 1.0e6));
    printf("loads=");
    for (int e = 0; e < N_EXPERTS; e++) {
        printf("%s%lld", (e > 0) ? "," : "", (long long)st.total_cnt[e]);
    }
    printf("\n");
    printf("metrics l2_norm_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(st.sum_l2 * 1.0e6), (unsigned long long)h);

    free(ws);
    return 0;
}
