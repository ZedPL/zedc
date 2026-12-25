/* Llama-3 Style Transformer Decoder Block Benchmark (C99 Reference).
 *
 * Workload: Multi-layer Llama-3 transformer decoder with Grouped-Query Attention (GQA 4:1,
 *           N_HEADS=8, N_KV_HEADS=2, HEAD_DIM=32), Rotary Position Embeddings (RoPE, theta=500000),
 *           pre-norm RMSNorm, SwiGLU feed-forward network (D_MODEL=256, D_FF=768), causal KV cache
 *           prefill + autoregressive greedy decode (PREFILL_LEN=32, DECODE_STEPS=96, N_LAYERS=2),
 *           and vocabulary projection head (V_OUT=64).
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (pure-f64 sqrt/exp/ln/sincos).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_LAYERS = 2,
    D_MODEL = 256,
    N_HEADS = 8,
    N_KV_HEADS = 2,
    GQA_GROUP = N_HEADS / N_KV_HEADS,
    HEAD_DIM = D_MODEL / N_HEADS,
    HALF_HD = HEAD_DIM / 2,
    KV_DIM = N_KV_HEADS * HEAD_DIM,
    D_FF = 768,
    V_OUT = 64,
    PREFILL_LEN = 32,
    DECODE_STEPS = 96,
    MAX_SEQ = PREFILL_LEN + DECODE_STEPS,

    /* Flat weight buffer offsets per layer */
    OFF_RMS_ATTN = 0,
    OFF_WQ = OFF_RMS_ATTN + D_MODEL,
    OFF_WK = OFF_WQ + D_MODEL * D_MODEL,
    OFF_WV = OFF_WK + KV_DIM * D_MODEL,
    OFF_WO = OFF_WV + KV_DIM * D_MODEL,
    OFF_RMS_FFN = OFF_WO + D_MODEL * D_MODEL,
    OFF_WGATE = OFF_RMS_FFN + D_MODEL,
    OFF_WUP = OFF_WGATE + D_FF * D_MODEL,
    OFF_WDOWN = OFF_WUP + D_FF * D_MODEL,
    LAYER_WEIGHT_LEN = OFF_WDOWN + D_MODEL * D_FF,

    TOTAL_LAYER_WEIGHTS = N_LAYERS * LAYER_WEIGHT_LEN,
    KV_LAYER_ELEMS = MAX_SEQ * KV_DIM,
    TOTAL_KV_ELEMS = N_LAYERS * KV_LAYER_ELEMS,
    ROPE_ELEMS = MAX_SEQ * HALF_HD,
    VOCAB_WEIGHT_LEN = V_OUT * D_MODEL,

    /* Reusable scratch workspace offsets */
    WS_XNORM = 0,
    WS_Q = WS_XNORM + D_MODEL,
    WS_K = WS_Q + D_MODEL,
    WS_V = WS_K + KV_DIM,
    WS_ATTN = WS_V + KV_DIM,
    WS_SCORES = WS_ATTN + D_MODEL,
    WS_GATE = WS_SCORES + MAX_SEQ,
    WS_UP = WS_GATE + D_FF,
    WS_PROJ = WS_UP + D_FF,
    WS_LOGITS = WS_PROJ + D_MODEL,
    WS_LEN = WS_LOGITS + V_OUT
};

static const double ROPE_THETA = 500000.0;
static const double RMS_EPS = 1.0e-5;
static const double NEG_INF = -1.0e30;
static const double LN2_VAL = 0.69314718055994530942;
static const double SQRT2_VAL = 1.41421356237309504880;
static const double SQRT_HALF_VAL = 0.70710678118654752440;
static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI_VAL = 6.28318530717958647692;
static const double HALF_PI_VAL = 1.57079632679489661923;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int64_t tokens_done;
    int64_t kv_writes;
    int64_t gqa_dots;
    int64_t tok_hash;
    double sum_h_sq;
    double sum_lse;
    double max_attn_w;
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
    double g = 0.5 * (1.0 + m);
    for (int i = 0; i < 6; ++i) {
        g = 0.5 * (g + m / g);
    }
    return g * sc;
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
        if ((e & 1) != 0) {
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
        return NEG_INF;
    }
    double m = x;
    int64_t k = 0;
    while (m >= SQRT2_VAL) {
        m = m * 0.5;
        k += 1;
    }
    while (m < SQRT_HALF_VAL) {
        m = m * 2.0;
        k -= 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double tail = 1.0 / 13.0 + u2 * (1.0 / 15.0 + u2 * (1.0 / 17.0));
    double t1 = 1.0 / 7.0 + u2 * (1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * tail));
    double poly = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * t1));
    return 2.0 * u * poly + (double)k * LN2_VAL;
}

static void fast_sincos(double angle, double *out_sin, double *out_cos) {
    int64_t turns = round_i64(angle / TWO_PI_VAL);
    double r = angle - (double)turns * TWO_PI_VAL;
    double sign_c = 1.0;
    if (r > HALF_PI_VAL) {
        r = PI_VAL - r;
        sign_c = -1.0;
    } else if (r < 0.0 - HALF_PI_VAL) {
        r = (0.0 - PI_VAL) - r;
        sign_c = -1.0;
    }
    double r2 = r * r;
    double s_tail = 1.0 / 362880.0 - r2 * (1.0 / 39916800.0 - r2 * (1.0 / 6227020800.0));
    double s_poly = 1.0 - r2 * (1.0 / 6.0 - r2 * (1.0 / 120.0 - r2 * (1.0 / 5040.0 - r2 * s_tail)));
    double c_tail = 1.0 / 40320.0 - r2 * (1.0 / 3628800.0 - r2 * (1.0 / 479001600.0));
    double c_poly = 1.0 - r2 * (0.5 - r2 * (1.0 / 24.0 - r2 * (1.0 / 720.0 - r2 * c_tail)));
    *out_sin = r * s_poly;
    *out_cos = sign_c * c_poly;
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

static void init_rope_tables(double *rope_cos, double *rope_sin) {
    double ln_theta = fast_ln(ROPE_THETA);
    for (int j = 0; j < HALF_HD; ++j) {
        double exp_arg = (0.0 - (2.0 * (double)j / (double)HEAD_DIM)) * ln_theta;
        double inv_freq = fast_exp(exp_arg);
        for (int pos = 0; pos < MAX_SEQ; ++pos) {
            double s = 0.0;
            double c = 1.0;
            fast_sincos((double)pos * inv_freq, &s, &c);
            rope_cos[pos * HALF_HD + j] = c;
            rope_sin[pos * HALF_HD + j] = s;
        }
    }
}

static int64_t fill_mat(double *buf, int off, int len, double scale, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < len; ++i) {
        s = lcg_next(s);
        buf[off + i] = (double)((s % 2001) - 1000) * scale;
    }
    return s;
}

static int64_t fill_rms(double *buf, int off, int len, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < len; ++i) {
        s = lcg_next(s);
        buf[off + i] = 1.0 + (double)((s % 201) - 100) * 0.001;
    }
    return s;
}

static void init_weights(
    double *layer_w,
    double *rms_final,
    double *vocab_w
) {
    int64_t s = 4201337LL;
    double sc_d = 0.00004;
    double sc_ff = 0.000025;
    for (int l = 0; l < N_LAYERS; ++l) {
        int base = l * LAYER_WEIGHT_LEN;
        s = fill_rms(layer_w, base + OFF_RMS_ATTN, D_MODEL, s);
        s = fill_mat(layer_w, base + OFF_WQ, D_MODEL * D_MODEL, sc_d, s);
        s = fill_mat(layer_w, base + OFF_WK, KV_DIM * D_MODEL, sc_d, s);
        s = fill_mat(layer_w, base + OFF_WV, KV_DIM * D_MODEL, sc_d, s);
        s = fill_mat(layer_w, base + OFF_WO, D_MODEL * D_MODEL, sc_d, s);
        s = fill_rms(layer_w, base + OFF_RMS_FFN, D_MODEL, s);
        s = fill_mat(layer_w, base + OFF_WGATE, D_FF * D_MODEL, sc_ff, s);
        s = fill_mat(layer_w, base + OFF_WUP, D_FF * D_MODEL, sc_ff, s);
        s = fill_mat(layer_w, base + OFF_WDOWN, D_MODEL * D_FF, sc_ff, s);
    }
    s = fill_rms(rms_final, 0, D_MODEL, s);
    (void)fill_mat(vocab_w, 0, VOCAB_WEIGHT_LEN, sc_d, s);
}

static void embed_token(double *x, int tok_id, int pos, int pass_idx) {
    int64_t s = ((int64_t)tok_id * 1315423911LL + (int64_t)pos * 2654435761LL
        + (int64_t)pass_idx * 97531LL) & 2147483647LL;
    double pos_bias = 0.0015 * (double)((pos & 15) - 7);
    for (int i = 0; i < D_MODEL; ++i) {
        s = lcg_next(s);
        x[i] = (double)((s % 2001) - 1000) * 0.0004 + pos_bias;
    }
}

static void rms_norm(
    const double *x,
    const double *w,
    int w_off,
    double *out,
    int out_off
) {
    double ss = 0.0;
    for (int i = 0; i < D_MODEL; ++i) {
        double v = x[i];
        ss = ss + v * v;
    }
    double inv_rms = 1.0 / fast_sqrt(ss / (double)D_MODEL + RMS_EPS);
    for (int i = 0; i < D_MODEL; ++i) {
        out[out_off + i] = x[i] * inv_rms * w[w_off + i];
    }
}

static void matvec(
    const double *mat,
    int mat_off,
    const double *vec,
    int vec_off,
    double *out,
    int out_off,
    int rows,
    int cols
) {
    for (int r = 0; r < rows; ++r) {
        int row_off = mat_off + r * cols;
        double acc = 0.0;
        for (int c = 0; c < cols; ++c) {
            acc = acc + mat[row_off + c] * vec[vec_off + c];
        }
        out[out_off + r] = acc;
    }
}

static void apply_rope(
    double *vec,
    int vec_off,
    int n_heads,
    const double *rope_cos,
    const double *rope_sin,
    int pos
) {
    int rope_off = pos * HALF_HD;
    for (int h = 0; h < n_heads; ++h) {
        int h_off = vec_off + h * HEAD_DIM;
        for (int j = 0; j < HALF_HD; ++j) {
            double c = rope_cos[rope_off + j];
            double s = rope_sin[rope_off + j];
            double x0 = vec[h_off + 2 * j];
            double x1 = vec[h_off + 2 * j + 1];
            vec[h_off + 2 * j] = x0 * c - x1 * s;
            vec[h_off + 2 * j + 1] = x0 * s + x1 * c;
        }
    }
}

static void run_decoder_layer(
    double *x,
    const double *layer_w,
    const double *rope_cos,
    const double *rope_sin,
    double *k_cache,
    double *v_cache,
    double *ws,
    int layer,
    int pos,
    double inv_sqrt_hd,
    Stats *st
) {
    int wbase = layer * LAYER_WEIGHT_LEN;
    int kv_layer_base = layer * KV_LAYER_ELEMS;
    int kv_pos_off = kv_layer_base + pos * KV_DIM;

    /* 1. Pre-attention RMSNorm */
    rms_norm(x, layer_w, wbase + OFF_RMS_ATTN, ws, WS_XNORM);

    /* 2. Q, K, V projections */
    matvec(layer_w, wbase + OFF_WQ, ws, WS_XNORM, ws, WS_Q, D_MODEL, D_MODEL);
    matvec(layer_w, wbase + OFF_WK, ws, WS_XNORM, ws, WS_K, KV_DIM, D_MODEL);
    matvec(layer_w, wbase + OFF_WV, ws, WS_XNORM, ws, WS_V, KV_DIM, D_MODEL);

    /* 3. RoPE rotary embeddings on Q and K */
    apply_rope(ws, WS_Q, N_HEADS, rope_cos, rope_sin, pos);
    apply_rope(ws, WS_K, N_KV_HEADS, rope_cos, rope_sin, pos);

    /* 4. Append K and V to layer KV cache */
    for (int i = 0; i < KV_DIM; ++i) {
        k_cache[kv_pos_off + i] = ws[WS_K + i];
        v_cache[kv_pos_off + i] = ws[WS_V + i];
    }
    st->kv_writes += KV_DIM;

    /* 5. Grouped-Query Attention (GQA 4:1) with causal softmax over 0..=pos */
    int seq_len = pos + 1;
    for (int h = 0; h < N_HEADS; ++h) {
        int kv_h = h / GQA_GROUP;
        int q_off = WS_Q + h * HEAD_DIM;
        double m_max = NEG_INF;
        for (int t = 0; t < seq_len; ++t) {
            int k_off = kv_layer_base + t * KV_DIM + kv_h * HEAD_DIM;
            double dot = 0.0;
            for (int d = 0; d < HEAD_DIM; ++d) {
                dot = dot + ws[q_off + d] * k_cache[k_off + d];
            }
            double sc = dot * inv_sqrt_hd;
            ws[WS_SCORES + t] = sc;
            if (sc > m_max) {
                m_max = sc;
            }
        }
        st->gqa_dots += (int64_t)seq_len * (int64_t)HEAD_DIM;

        double sum_p = 0.0;
        for (int t = 0; t < seq_len; ++t) {
            double e = fast_exp(ws[WS_SCORES + t] - m_max);
            ws[WS_SCORES + t] = e;
            sum_p = sum_p + e;
        }
        double inv_sum = 1.0 / sum_p;
        int a_off = WS_ATTN + h * HEAD_DIM;
        for (int d = 0; d < HEAD_DIM; ++d) {
            ws[a_off + d] = 0.0;
        }
        for (int t = 0; t < seq_len; ++t) {
            double prob = ws[WS_SCORES + t] * inv_sum;
            if (prob > st->max_attn_w) {
                st->max_attn_w = prob;
            }
            int v_off = kv_layer_base + t * KV_DIM + kv_h * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; ++d) {
                ws[a_off + d] = ws[a_off + d] + prob * v_cache[v_off + d];
            }
        }
    }

    /* 6. Output projection + residual add */
    matvec(layer_w, wbase + OFF_WO, ws, WS_ATTN, ws, WS_PROJ, D_MODEL, D_MODEL);
    for (int i = 0; i < D_MODEL; ++i) {
        x[i] = x[i] + ws[WS_PROJ + i];
    }

    /* 7. Pre-FFN RMSNorm + SwiGLU FFN + residual add */
    rms_norm(x, layer_w, wbase + OFF_RMS_FFN, ws, WS_XNORM);
    matvec(layer_w, wbase + OFF_WGATE, ws, WS_XNORM, ws, WS_GATE, D_FF, D_MODEL);
    matvec(layer_w, wbase + OFF_WUP, ws, WS_XNORM, ws, WS_UP, D_FF, D_MODEL);
    for (int i = 0; i < D_FF; ++i) {
        ws[WS_GATE + i] = silu_d(ws[WS_GATE + i]) * ws[WS_UP + i];
    }
    matvec(layer_w, wbase + OFF_WDOWN, ws, WS_GATE, ws, WS_PROJ, D_MODEL, D_FF);
    for (int i = 0; i < D_MODEL; ++i) {
        x[i] = x[i] + ws[WS_PROJ + i];
    }
}

static int parse_pos_int(const char *s, int fallback) {
    if (s == NULL || s[0] == '\0') {
        return fallback;
    }
    int v = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return fallback;
        }
        v = v * 10 + (s[i] - '0');
    }
    return (v > 0) ? v : fallback;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;

    double *layer_w = (double *)calloc((size_t)TOTAL_LAYER_WEIGHTS, sizeof(double));
    double *rms_final = (double *)calloc((size_t)D_MODEL, sizeof(double));
    double *vocab_w = (double *)calloc((size_t)VOCAB_WEIGHT_LEN, sizeof(double));
    double *rope_cos = (double *)calloc((size_t)ROPE_ELEMS, sizeof(double));
    double *rope_sin = (double *)calloc((size_t)ROPE_ELEMS, sizeof(double));
    double *k_cache = (double *)calloc((size_t)TOTAL_KV_ELEMS, sizeof(double));
    double *v_cache = (double *)calloc((size_t)TOTAL_KV_ELEMS, sizeof(double));
    double *x = (double *)calloc((size_t)D_MODEL, sizeof(double));
    double *ws = (double *)calloc((size_t)WS_LEN, sizeof(double));

    if (!layer_w || !rms_final || !vocab_w || !rope_cos || !rope_sin || !k_cache || !v_cache || !x || !ws) {
        free(layer_w);
        free(rms_final);
        free(vocab_w);
        free(rope_cos);
        free(rope_sin);
        free(k_cache);
        free(v_cache);
        free(x);
        free(ws);
        return 1;
    }

    init_rope_tables(rope_cos, rope_sin);
    init_weights(layer_w, rms_final, vocab_w);
    double inv_sqrt_hd = 1.0 / fast_sqrt((double)HEAD_DIM);

    Stats st;
    st.tokens_done = 0;
    st.kv_writes = 0;
    st.gqa_dots = 0;
    st.tok_hash = 17;
    st.sum_h_sq = 0.0;
    st.sum_lse = 0.0;
    st.max_attn_w = 0.0;
    st.fnv64 = FNV64_OFFSET;

    for (int pass = 0; pass < scale; ++pass) {
        int cur_tok = (pass * 7 + 3) % V_OUT;
        for (int pos = 0; pos < MAX_SEQ; ++pos) {
            if (pos < PREFILL_LEN) {
                cur_tok = (pos * 13 + pass * 5 + 1) % V_OUT;
            }
            embed_token(x, cur_tok, pos, pass);
            for (int l = 0; l < N_LAYERS; ++l) {
                run_decoder_layer(
                    x, layer_w, rope_cos, rope_sin, k_cache, v_cache, ws, l, pos, inv_sqrt_hd, &st
                );
            }
            st.tokens_done += 1;

            /* Final RMSNorm + vocab logits */
            rms_norm(x, rms_final, 0, ws, WS_XNORM);
            matvec(vocab_w, 0, ws, WS_XNORM, ws, WS_LOGITS, V_OUT, D_MODEL);

            double max_l = ws[WS_LOGITS];
            int best_tok = 0;
            for (int v = 1; v < V_OUT; ++v) {
                double lv = ws[WS_LOGITS + v];
                if (lv > max_l) {
                    max_l = lv;
                    best_tok = v;
                }
            }
            double sum_e = 0.0;
            for (int v = 0; v < V_OUT; ++v) {
                sum_e = sum_e + fast_exp(ws[WS_LOGITS + v] - max_l);
            }
            st.sum_lse = st.sum_lse + (max_l + fast_ln(sum_e));

            if (pos >= PREFILL_LEN) {
                cur_tok = best_tok;
                st.tok_hash = (st.tok_hash * 131LL + (int64_t)best_tok + 1LL) & 2147483647LL;
            }

            double h_sq = 0.0;
            for (int i = 0; i < D_MODEL; ++i) {
                double xi = x[i];
                h_sq = h_sq + xi * xi;
            }
            st.sum_h_sq = st.sum_h_sq + h_sq;
        }
        st.fnv64 = fnv64_range(st.fnv64, x, 0, D_MODEL);
        st.fnv64 = fnv64_range(st.fnv64, ws, WS_LOGITS, V_OUT);
        st.fnv64 = fnv64_range(st.fnv64, k_cache, 0, TOTAL_KV_ELEMS);
        st.fnv64 = fnv64_range(st.fnv64, v_cache, 0, TOTAL_KV_ELEMS);
    }

    printf(
        "ml_llama3_gqa_rope_swiglu scale=%d layers=%d d=%d ff=%d heads=%d kv_heads=%d"
        " seq=%d tokens=%lld kv_writes=%lld gqa_dots=%lld\n"
        "stats tok_hash=%lld h_sq_e6=%lld lse_e6=%lld max_attn_e6=%lld fnv64=%016llx\n",
        scale,
        N_LAYERS,
        D_MODEL,
        D_FF,
        N_HEADS,
        N_KV_HEADS,
        MAX_SEQ,
        (long long)st.tokens_done,
        (long long)st.kv_writes,
        (long long)st.gqa_dots,
        (long long)st.tok_hash,
        (long long)round_i64(st.sum_h_sq * 1.0e6),
        (long long)round_i64(st.sum_lse * 1.0e6),
        (long long)round_i64(st.max_attn_w * 1.0e6),
        (unsigned long long)st.fnv64
    );

    free(layer_w);
    free(rms_final);
    free(vocab_w);
    free(rope_cos);
    free(rope_sin);
    free(k_cache);
    free(v_cache);
    free(x);
    free(ws);
    return 0;
}
