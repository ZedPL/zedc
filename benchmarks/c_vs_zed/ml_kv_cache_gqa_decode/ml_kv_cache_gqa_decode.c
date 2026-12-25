/* Autoregressive Grouped-Query Attention (GQA) + RoPE + SwiGLU KV-Cache Decode Benchmark (C99 Reference).
 *
 * Workload: 2-layer Llama-style decoder-only Transformer with RMSNorm, Grouped-Query Attention
 *           (8 Q heads, 2 KV heads, group ratio 4, head_dim=8), Rotary Position Embeddings (RoPE),
 *           SwiGLU MLP (d_model=64, d_ff=128), and incremental KV-cache autoregressive decoding
 *           (8-token prompt prefill + 40 decode steps = 48 seq len across 4*scale sequences).
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_LAYERS = 2,
    D_MODEL = 64,
    N_Q_HEADS = 8,
    N_KV_HEADS = 2,
    GQA_GROUP = N_Q_HEADS / N_KV_HEADS,
    HEAD_DIM = 8,
    HALF_HD = HEAD_DIM / 2,
    KV_DIM = N_KV_HEADS * HEAD_DIM,
    D_FF = 128,
    VOCAB = 64,
    PREFILL_LEN = 8,
    DECODE_LEN = 40,
    MAX_SEQ = PREFILL_LEN + DECODE_LEN,
    SEQS_PER_SCALE = 4,

    /* Weight flat arena offsets (W_SIZE = 78528) */
    W_EMB = 0,
    W_LAYERS = 4096,
    LAYER_STRIDE = 34944,
    L_GAMMA_ATTN = 0,
    L_WQ = 64,
    L_WK = 4160,
    L_WV = 5184,
    L_WO = 6208,
    L_GAMMA_FFN = 10304,
    L_WGATE = 10368,
    L_WUP = 18560,
    L_WDOWN = 26752,
    W_GAMMA_FINAL = 73984,
    W_LM = 74048,
    W_ROPE_COS = 78144,
    W_ROPE_SIN = 78336,
    W_SIZE = 78528,

    /* State + KV-cache flat arena offsets (ST_SIZE = 3728) */
    S_X = 0,
    S_XN = 64,
    S_Q = 128,
    S_K = 192,
    S_V = 208,
    S_ATTN_OUT = 224,
    S_SCORES = 288,
    S_GATE = 336,
    S_UP = 464,
    S_LOGITS = 592,
    S_KCACHE = 656,
    S_VCACHE = 2192,
    KV_LAYER_STRIDE = N_KV_HEADS * MAX_SEQ * HEAD_DIM,
    KV_HEAD_STRIDE = MAX_SEQ * HEAD_DIM,
    ST_SIZE = 3728
};

static const double RMS_EPS = 1.0e-5;
static const double NEG_INF = -1.0e30;
static const double PIO2_HI = 1.57079632673412561417;
static const double PIO2_LO = 6.07710050650619224932e-11;
static const double INV_PIO2 = 0.63661977236758134308;
static const double LN_10000 = 9.21034037197618273607;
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

static void fast_sincos(double theta, double *out_cos, double *out_sin) {
    int64_t k = round_i64(theta * INV_PIO2);
    double r = (theta - (double)k * PIO2_HI) - (double)k * PIO2_LO;
    double r2 = r * r;
    double sr_hi = (1.0 / 362880.0) + r2 * ((-1.0 / 39916800.0) + r2 * (1.0 / 6227020800.0));
    double sr = r * (1.0 + r2 * ((-1.0 / 6.0) + r2 * ((1.0 / 120.0) + r2 * ((-1.0 / 5040.0) + r2 * sr_hi))));
    double cr_hi = (1.0 / 40320.0) + r2 * ((-1.0 / 3628800.0) + r2 * (1.0 / 479001600.0));
    double cr = 1.0 + r2 * (-0.5 + r2 * ((1.0 / 24.0) + r2 * ((-1.0 / 720.0) + r2 * cr_hi)));
    int64_t q = k & 3LL;
    if (q == 0) {
        *out_cos = cr;
        *out_sin = sr;
    } else if (q == 1) {
        *out_cos = 0.0 - sr;
        *out_sin = cr;
    } else if (q == 2) {
        *out_cos = 0.0 - cr;
        *out_sin = 0.0 - sr;
    } else {
        *out_cos = sr;
        *out_sin = 0.0 - cr;
    }
}

static uint64_t fnv64_u64(uint64_t h, uint64_t v) {
    return (h ^ v) * FNV64_PRIME;
}

static uint64_t fnv64_range(uint64_t h, const double *a, int off, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t bits = 0;
        double x = a[off + i];
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        h = (h ^ bits) * FNV64_PRIME;
    }
    return h;
}

static double l2_norm(const double *a, int off, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        double v = a[off + i];
        acc = acc + v * v;
    }
    return sqrt(acc);
}

static void init_weights(double *w) {
    int64_t s = 135792468LL;
    for (int i = 0; i < W_ROPE_COS; i++) {
        s = lcg_next(s);
        w[i] = (double)((s % 2001LL) - 1000LL) * 0.00018;
    }
    for (int l = 0; l < N_LAYERS; l++) {
        int base = W_LAYERS + l * LAYER_STRIDE;
        for (int i = 0; i < D_MODEL; i++) {
            s = lcg_next(s);
            w[base + L_GAMMA_ATTN + i] = 1.0 + (double)((s % 201LL) - 100LL) * 0.001;
            s = lcg_next(s);
            w[base + L_GAMMA_FFN + i] = 1.0 + (double)((s % 201LL) - 100LL) * 0.001;
        }
    }
    for (int i = 0; i < D_MODEL; i++) {
        s = lcg_next(s);
        w[W_GAMMA_FINAL + i] = 1.0 + (double)((s % 201LL) - 100LL) * 0.001;
    }
    for (int pos = 0; pos < MAX_SEQ; pos++) {
        for (int p = 0; p < HALF_HD; p++) {
            double inv_freq = fast_exp((0.0 - LN_10000) * ((double)(2 * p) / (double)HEAD_DIM));
            double c = 0.0;
            double sn = 0.0;
            fast_sincos((double)pos * inv_freq, &c, &sn);
            w[W_ROPE_COS + pos * HALF_HD + p] = c;
            w[W_ROPE_SIN + pos * HALF_HD + p] = sn;
        }
    }
}

static void rmsnorm(const double *w, double *st, int in_off, int g_off, int out_off) {
    double ss = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        double v = st[in_off + i];
        ss = ss + v * v;
    }
    double inv_rms = 1.0 / sqrt(ss / (double)D_MODEL + RMS_EPS);
    for (int i = 0; i < D_MODEL; i++) {
        st[out_off + i] = st[in_off + i] * inv_rms * w[g_off + i];
    }
}

static void matvec(const double *w, double *st, int w_off, int x_off, int y_off, int rows, int cols) {
    for (int r = 0; r < rows; r++) {
        double acc = 0.0;
        int row_off = w_off + r * cols;
        for (int c = 0; c < cols; c++) {
            acc = acc + w[row_off + c] * st[x_off + c];
        }
        st[y_off + r] = acc;
    }
}

static void apply_rope(const double *w, double *st, int vec_off, int n_heads, int pos) {
    int trig_off = pos * HALF_HD;
    for (int h = 0; h < n_heads; h++) {
        int h_off = vec_off + h * HEAD_DIM;
        for (int p = 0; p < HALF_HD; p++) {
            double c = w[W_ROPE_COS + trig_off + p];
            double s = w[W_ROPE_SIN + trig_off + p];
            double x0 = st[h_off + p];
            double x1 = st[h_off + HALF_HD + p];
            st[h_off + p] = x0 * c - x1 * s;
            st[h_off + HALF_HD + p] = x0 * s + x1 * c;
        }
    }
}

static void gqa_attention(double *st, int layer, int pos, double inv_sd) {
    int l_kv = layer * KV_LAYER_STRIDE;
    for (int kv = 0; kv < N_KV_HEADS; kv++) {
        int dst = l_kv + kv * KV_HEAD_STRIDE + pos * HEAD_DIM;
        for (int d = 0; d < HEAD_DIM; d++) {
            st[S_KCACHE + dst + d] = st[S_K + kv * HEAD_DIM + d];
            st[S_VCACHE + dst + d] = st[S_V + kv * HEAD_DIM + d];
        }
    }
    int seq_len = pos + 1;
    for (int qh = 0; qh < N_Q_HEADS; qh++) {
        int kvh = qh / GQA_GROUP;
        int q_off = S_Q + qh * HEAD_DIM;
        int kv_base = l_kv + kvh * KV_HEAD_STRIDE;
        double mx = NEG_INF;
        for (int t = 0; t < seq_len; t++) {
            int k_off = S_KCACHE + kv_base + t * HEAD_DIM;
            double dot = 0.0;
            for (int d = 0; d < HEAD_DIM; d++) {
                dot = dot + st[q_off + d] * st[k_off + d];
            }
            double sc = dot * inv_sd;
            st[S_SCORES + t] = sc;
            if (sc > mx) {
                mx = sc;
            }
        }
        double rsum = 0.0;
        for (int t = 0; t < seq_len; t++) {
            double e = fast_exp(st[S_SCORES + t] - mx);
            st[S_SCORES + t] = e;
            rsum = rsum + e;
        }
        double inv_sum = 1.0 / rsum;
        for (int t = 0; t < seq_len; t++) {
            st[S_SCORES + t] = st[S_SCORES + t] * inv_sum;
        }
        int out_off = S_ATTN_OUT + qh * HEAD_DIM;
        for (int d = 0; d < HEAD_DIM; d++) {
            double acc = 0.0;
            for (int t = 0; t < seq_len; t++) {
                acc = acc + st[S_SCORES + t] * st[S_VCACHE + kv_base + t * HEAD_DIM + d];
            }
            st[out_off + d] = acc;
        }
    }
}

static void transformer_layer(const double *w, double *st, int layer, int pos, double inv_sd) {
    int base = W_LAYERS + layer * LAYER_STRIDE;
    rmsnorm(w, st, S_X, base + L_GAMMA_ATTN, S_XN);
    matvec(w, st, base + L_WQ, S_XN, S_Q, D_MODEL, D_MODEL);
    matvec(w, st, base + L_WK, S_XN, S_K, KV_DIM, D_MODEL);
    matvec(w, st, base + L_WV, S_XN, S_V, KV_DIM, D_MODEL);
    apply_rope(w, st, S_Q, N_Q_HEADS, pos);
    apply_rope(w, st, S_K, N_KV_HEADS, pos);
    gqa_attention(st, layer, pos, inv_sd);
    matvec(w, st, base + L_WO, S_ATTN_OUT, S_XN, D_MODEL, D_MODEL);
    for (int i = 0; i < D_MODEL; i++) {
        st[S_X + i] = st[S_X + i] + st[S_XN + i];
    }
    rmsnorm(w, st, S_X, base + L_GAMMA_FFN, S_XN);
    matvec(w, st, base + L_WGATE, S_XN, S_GATE, D_FF, D_MODEL);
    matvec(w, st, base + L_WUP, S_XN, S_UP, D_FF, D_MODEL);
    for (int i = 0; i < D_FF; i++) {
        double g = st[S_GATE + i];
        double silu = g / (1.0 + fast_exp(0.0 - g));
        st[S_GATE + i] = silu * st[S_UP + i];
    }
    matvec(w, st, base + L_WDOWN, S_GATE, S_XN, D_MODEL, D_FF);
    for (int i = 0; i < D_MODEL; i++) {
        st[S_X + i] = st[S_X + i] + st[S_XN + i];
    }
}

static int decode_token_step(const double *w, double *st, int tok, int pos, double inv_sd,
                             double *out_top_logit) {
    int emb_off = W_EMB + tok * D_MODEL;
    for (int i = 0; i < D_MODEL; i++) {
        st[S_X + i] = w[emb_off + i];
    }
    for (int l = 0; l < N_LAYERS; l++) {
        transformer_layer(w, st, l, pos, inv_sd);
    }
    rmsnorm(w, st, S_X, W_GAMMA_FINAL, S_XN);
    matvec(w, st, W_LM, S_XN, S_LOGITS, VOCAB, D_MODEL);
    int best = 0;
    double best_v = st[S_LOGITS];
    for (int v = 1; v < VOCAB; v++) {
        double lv = st[S_LOGITS + v];
        if (lv > best_v) {
            best_v = lv;
            best = v;
        }
    }
    *out_top_logit = best_v;
    return best;
}

typedef struct {
    int64_t tokens_decoded;
    int64_t tok_id_sum;
    double sum_top_logit;
    double sum_x_norm;
    double sum_kv_norm;
    uint64_t fnv;
} Stats;

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_seqs = SEQS_PER_SCALE * scale;
    double inv_sd = 1.0 / sqrt((double)HEAD_DIM);
    double *w = (double *)calloc((size_t)W_SIZE, sizeof(double));
    double *st = (double *)calloc((size_t)ST_SIZE, sizeof(double));
    if (!w || !st) {
        free(w);
        free(st);
        return 1;
    }
    init_weights(w);
    Stats stats = {0, 0, 0.0, 0.0, 0.0, FNV64_OFFSET};
    for (int seq = 0; seq < n_seqs; seq++) {
        memset(st, 0, (size_t)ST_SIZE * sizeof(double));
        int64_t pseed = 104729LL + (int64_t)seq * 7919LL;
        pseed = lcg_next(pseed);
        int cur_tok = (int)(pseed % VOCAB);
        for (int pos = 0; pos < MAX_SEQ; pos++) {
            double top_logit = 0.0;
            int pred_tok = decode_token_step(w, st, cur_tok, pos, inv_sd, &top_logit);
            if (pos + 1 < PREFILL_LEN) {
                pseed = lcg_next(pseed);
                cur_tok = (int)(pseed % VOCAB);
            } else {
                stats.tokens_decoded += 1;
                stats.tok_id_sum += pred_tok;
                stats.sum_top_logit += top_logit;
                stats.fnv = fnv64_u64(stats.fnv, (uint64_t)pred_tok);
                cur_tok = pred_tok;
            }
        }
        stats.sum_x_norm += l2_norm(st, S_X, D_MODEL);
        stats.sum_kv_norm += l2_norm(st, S_KCACHE, 2 * N_LAYERS * KV_LAYER_STRIDE);
        stats.fnv = fnv64_range(stats.fnv, st, S_LOGITS, VOCAB);
        stats.fnv = fnv64_range(stats.fnv, st, S_KCACHE, 2 * N_LAYERS * KV_LAYER_STRIDE);
    }
    printf("ml_kv_cache_gqa_decode scale=%d seqs=%d layers=%d d=%d qh=%d kvh=%d seq=%d decoded=%lld\n",
           scale, n_seqs, N_LAYERS, D_MODEL, N_Q_HEADS, N_KV_HEADS, MAX_SEQ,
           (long long)stats.tokens_decoded);
    printf("stats tok_sum=%lld top_logit_e6=%lld x_norm_e6=%lld kv_norm_e6=%lld fnv64=%016llx\n",
           (long long)stats.tok_id_sum, (long long)round_i64(stats.sum_top_logit * 1.0e6),
           (long long)round_i64(stats.sum_x_norm * 1.0e6),
           (long long)round_i64(stats.sum_kv_norm * 1.0e6),
           (unsigned long long)stats.fnv);
    free(w);
    free(st);
    return 0;
}
