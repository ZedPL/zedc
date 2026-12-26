/*
 * Llama-Style Transformer Block Forward Pass Benchmark (C99 Reference).
 *
 * Implements a 2-layer Llama-style Transformer block forward pass in deterministic
 * IEEE-754 f64: Pre-Attention RMSNorm, Q/K/V projections, Rotary Position Embeddings
 * (RoPE, theta=10000), Causal Grouped-Query Attention (GQA 4:1, 8 Q heads, 2 KV heads,
 * head_dim=16), Output projection + Residual, Pre-FFN RMSNorm, SwiGLU MLP (d_model=128,
 * d_ff=352) + Residual, and Final RMSNorm over deterministic sequences (scale=1..8).
 */


#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_LAYERS = 2,
    SEQ_LEN = 64,
    D_MODEL = 128,
    N_Q_HEADS = 8,
    N_KV_HEADS = 2,
    GQA_GROUP = 4,
    HEAD_DIM = 16,
    HALF_HD = 8,
    KV_DIM = 32,
    D_FF = 352,
    SEQS_PER_SCALE = 4,
    X_LEN = SEQ_LEN * D_MODEL,
    KV_LEN = SEQ_LEN * KV_DIM,
    ROPE_LEN = SEQ_LEN * HALF_HD,

    OFF_RMS_ATTN = 0,
    OFF_WQ = 128,
    OFF_WK = 16512,
    OFF_WV = 20608,
    OFF_WO = 24704,
    OFF_RMS_FFN = 41088,
    OFF_WGATE = 41216,
    OFF_WUP = 86272,
    OFF_WDOWN = 131328,
    LAYER_STRIDE = 176384,
    OFF_RMS_FINAL = N_LAYERS * LAYER_STRIDE,
    TOTAL_WEIGHTS = OFF_RMS_FINAL + D_MODEL
};

static const double RMS_EPS = 1.0e-6;
static const double INV_SQRT_HD = 0.25;
static const double LN_ROPE_THETA = 9.210340371976184;
static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;

typedef struct {
    double sum_out_sq;
    double sum_out_val;
    double sum_attn_peak;
    double sum_rope_norm;
    double sum_swiglu_abs;
    uint32_t hh;
    uint32_t hl;
} Stats;

typedef struct {
    double *x;
    double *xn;
    double *q;
    double *k;
    double *v;
    double *scores;
    double *ctx;
    double *ff;
    Stats st;
} Work;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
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
    double kd = (double)k;
    double r = x - kd * (2977044471.0 / 4294967296.0) - kd * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
        + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
        + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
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

static double fast_sqrt(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 4.0) {
        m = m * 0.25;
        e = e + 1;
    }
    while (m < 0.25) {
        m = m * 4.0;
        e = e - 1;
    }
    double g = 0.5 * (m + 1.0);
    for (int i = 0; i < 6; i++) {
        g = 0.5 * (g + m / g);
    }
    int64_t ae = e >= 0 ? e : -e;
    double base = e >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (ae > 0) {
        if ((ae & 1LL) != 0) {
            sc = sc * base;
        }
        ae = ae >> 1;
        if (ae > 0) {
            base = base * base;
        }
    }
    return g * sc;
}

static double trig_reduce(double x) {
    int64_t q = round_i64(x / TWO_PI);
    double r = x - (double)q * TWO_PI;
    if (r > PI_VAL) {
        r = r - TWO_PI;
    } else if (r < 0.0 - PI_VAL) {
        r = r + TWO_PI;
    }
    return r;
}

static double fast_sin(double x) {
    double r = trig_reduce(x);
    double sign = 1.0;
    if (r < 0.0) {
        r = 0.0 - r;
        sign = -1.0;
    }
    if (r > HALF_PI) {
        r = PI_VAL - r;
    }
    double r2 = r * r;
    double t1 = -1.0 / 39916800.0 + r2 * (1.0 / 6227020800.0);
    double t2 = 1.0 / 120.0 + r2 * (-1.0 / 5040.0 + r2 * (1.0 / 362880.0 + r2 * t1));
    return sign * r * (1.0 + r2 * (-1.0 / 6.0 + r2 * t2));
}

static double fast_cos(double x) {
    double r = fabs_d(trig_reduce(x));
    double sign = 1.0;
    if (r > HALF_PI) {
        r = PI_VAL - r;
        sign = -1.0;
    }
    double r2 = r * r;
    double t1 = 1.0 / 479001600.0;
    double t2 = 1.0 / 24.0 + r2 * (-1.0 / 720.0 + r2 * (1.0 / 40320.0 + r2 * (-1.0 / 3628800.0 + r2 * t1)));
    return sign * (1.0 + r2 * (-0.5 + r2 * t2));
}

static void fnv64_mix(uint32_t *hi, uint32_t *lo, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(*lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(*hi ^ whi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32))
        & 4294967295ULL;
    *hi = (uint32_t)nhi;
    *lo = (uint32_t)(plo & 4294967295ULL);
}

static void fnv64_range(Stats *st, const double *a, int len) {
    uint32_t hi = st->hh;
    uint32_t lo = st->hl;
    for (int i = 0; i < len; i++) {
        double x = a[i];
        int64_t q = round_i64(x * 1000000.0);
        uint32_t sign_bit = q < 0 ? 1U : 0U;
        uint64_t mag = q < 0 ? (uint64_t)(-q) : (uint64_t)q;
        uint32_t whi = (uint32_t)(((mag >> 32) & 2147483647ULL) | ((uint64_t)sign_bit << 31));
        uint32_t wlo = (uint32_t)(mag & 4294967295ULL);
        fnv64_mix(&hi, &lo, whi, wlo);
    }
    st->hh = hi;
    st->hl = lo;
}

static void init_weights(double *w) {
    int64_t s = 42424242LL;
    for (int layer = 0; layer < N_LAYERS; layer++) {
        int base = layer * LAYER_STRIDE;
        for (int i = 0; i < D_MODEL; i++) {
            s = lcg_next(s);
            w[base + OFF_RMS_ATTN + i] = 0.85 + 0.30 * ((double)(s & 65535LL) / 65536.0);
        }
        for (int i = 0; i < D_MODEL * D_MODEL; i++) {
            s = lcg_next(s);
            w[base + OFF_WQ + i] = (((double)(s & 65535LL) / 32768.0) - 1.0) * 0.08;
        }
        for (int i = 0; i < KV_DIM * D_MODEL; i++) {
            s = lcg_next(s);
            w[base + OFF_WK + i] = (((double)(s & 65535LL) / 32768.0) - 1.0) * 0.08;
        }
        for (int i = 0; i < KV_DIM * D_MODEL; i++) {
            s = lcg_next(s);
            w[base + OFF_WV + i] = (((double)(s & 65535LL) / 32768.0) - 1.0) * 0.08;
        }
        for (int i = 0; i < D_MODEL * D_MODEL; i++) {
            s = lcg_next(s);
            w[base + OFF_WO + i] = (((double)(s & 65535LL) / 32768.0) - 1.0) * 0.07;
        }
        for (int i = 0; i < D_MODEL; i++) {
            s = lcg_next(s);
            w[base + OFF_RMS_FFN + i] = 0.85 + 0.30 * ((double)(s & 65535LL) / 65536.0);
        }
        for (int i = 0; i < D_FF * D_MODEL; i++) {
            s = lcg_next(s);
            w[base + OFF_WGATE + i] = (((double)(s & 65535LL) / 32768.0) - 1.0) * 0.07;
        }
        for (int i = 0; i < D_FF * D_MODEL; i++) {
            s = lcg_next(s);
            w[base + OFF_WUP + i] = (((double)(s & 65535LL) / 32768.0) - 1.0) * 0.07;
        }
        for (int i = 0; i < D_MODEL * D_FF; i++) {
            s = lcg_next(s);
            w[base + OFF_WDOWN + i] = (((double)(s & 65535LL) / 32768.0) - 1.0) * 0.05;
        }
    }
    for (int i = 0; i < D_MODEL; i++) {
        s = lcg_next(s);
        w[OFF_RMS_FINAL + i] = 0.90 + 0.20 * ((double)(s & 65535LL) / 65536.0);
    }
}

static void init_rope(double *rope_cos, double *rope_sin) {
    double inv_freq[HALF_HD];
    for (int p = 0; p < HALF_HD; p++) {
        double expo = (0.0 - 2.0 * (double)p / (double)HEAD_DIM) * LN_ROPE_THETA;
        inv_freq[p] = fast_exp(expo);
    }
    for (int t = 0; t < SEQ_LEN; t++) {
        for (int p = 0; p < HALF_HD; p++) {
            double ang = (double)t * inv_freq[p];
            rope_cos[t * HALF_HD + p] = fast_cos(ang);
            rope_sin[t * HALF_HD + p] = fast_sin(ang);
        }
    }
}

static void rmsnorm_seq(const double *x, const double *w, int w_off, double *xn) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int base = t * D_MODEL;
        double ss = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double v = x[base + d];
            ss = ss + v * v;
        }
        double inv_rms = 1.0 / fast_sqrt(ss / (double)D_MODEL + RMS_EPS);
        for (int d = 0; d < D_MODEL; d++) {
            xn[base + d] = x[base + d] * inv_rms * w[w_off + d];
        }
    }
}

static void matmul_rows(
    const double *inp,
    const double *w,
    int w_off,
    int in_dim,
    int out_dim,
    double *out
) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int x_base = t * in_dim;
        int o_base = t * out_dim;
        for (int o = 0; o < out_dim; o++) {
            int r_base = w_off + o * in_dim;
            double acc = 0.0;
            for (int d = 0; d < in_dim; d++) {
                acc = acc + inp[x_base + d] * w[r_base + d];
            }
            out[o_base + o] = acc;
        }
    }
}

static double apply_rope(
    double *buf,
    int n_heads,
    int stride,
    const double *rope_cos,
    const double *rope_sin
) {
    double norm_acc = 0.0;
    for (int t = 0; t < SEQ_LEN; t++) {
        int r_base = t * HALF_HD;
        for (int h = 0; h < n_heads; h++) {
            int h_base = t * stride + h * HEAD_DIM;
            for (int p = 0; p < HALF_HD; p++) {
                double c = rope_cos[r_base + p];
                double s = rope_sin[r_base + p];
                double x0 = buf[h_base + 2 * p];
                double x1 = buf[h_base + 2 * p + 1];
                double y0 = x0 * c - x1 * s;
                double y1 = x0 * s + x1 * c;
                buf[h_base + 2 * p] = y0;
                buf[h_base + 2 * p + 1] = y1;
                norm_acc = norm_acc + y0 * y0 + y1 * y1;
            }
        }
    }
    return norm_acc;
}

static double causal_gqa(
    const double *q,
    const double *k,
    const double *v,
    double *scores,
    double *ctx
) {
    double peak_sum = 0.0;
    for (int h = 0; h < N_Q_HEADS; h++) {
        int kvh = h / GQA_GROUP;
        for (int tq = 0; tq < SEQ_LEN; tq++) {
            int q_base = tq * D_MODEL + h * HEAD_DIM;
            double max_s = -1.0e30;
            for (int tk = 0; tk <= tq; tk++) {
                int k_base = tk * KV_DIM + kvh * HEAD_DIM;
                double dot = 0.0;
                for (int d = 0; d < HEAD_DIM; d++) {
                    dot = dot + q[q_base + d] * k[k_base + d];
                }
                double sc = dot * INV_SQRT_HD;
                scores[tk] = sc;
                if (sc > max_s) {
                    max_s = sc;
                }
            }
            double sum_w = 0.0;
            for (int tk = 0; tk <= tq; tk++) {
                double e = fast_exp(scores[tk] - max_s);
                scores[tk] = e;
                sum_w = sum_w + e;
            }
            double inv_sum = 1.0 / sum_w;
            double row_peak = 0.0;
            for (int tk = 0; tk <= tq; tk++) {
                double prob = scores[tk] * inv_sum;
                scores[tk] = prob;
                if (prob > row_peak) {
                    row_peak = prob;
                }
            }
            peak_sum = peak_sum + row_peak;
            for (int d = 0; d < HEAD_DIM; d++) {
                double acc = 0.0;
                for (int tk = 0; tk <= tq; tk++) {
                    acc = acc + scores[tk] * v[tk * KV_DIM + kvh * HEAD_DIM + d];
                }
                ctx[q_base + d] = acc;
            }
        }
    }
    return peak_sum;
}

static void add_proj_residual(const double *inp, const double *w, int w_off, double *x) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int base = t * D_MODEL;
        for (int o = 0; o < D_MODEL; o++) {
            int r_base = w_off + o * D_MODEL;
            double acc = 0.0;
            for (int d = 0; d < D_MODEL; d++) {
                acc = acc + inp[base + d] * w[r_base + d];
            }
            x[base + o] = x[base + o] + acc;
        }
    }
}

static double swiglu_mlp_residual(
    const double *xn,
    const double *w,
    int base_w,
    double *ff,
    double *x
) {
    double swiglu_abs = 0.0;
    for (int t = 0; t < SEQ_LEN; t++) {
        int x_base = t * D_MODEL;
        for (int j = 0; j < D_FF; j++) {
            int g_base = base_w + OFF_WGATE + j * D_MODEL;
            int u_base = base_w + OFF_WUP + j * D_MODEL;
            double g = 0.0;
            double u = 0.0;
            for (int d = 0; d < D_MODEL; d++) {
                double xv = xn[x_base + d];
                g = g + xv * w[g_base + d];
                u = u + xv * w[u_base + d];
            }
            double silu_g = g / (1.0 + fast_exp(0.0 - g));
            double hv = silu_g * u;
            ff[j] = hv;
            swiglu_abs = swiglu_abs + fabs_d(hv);
        }
        for (int o = 0; o < D_MODEL; o++) {
            int d_base = base_w + OFF_WDOWN + o * D_FF;
            double acc = 0.0;
            for (int j = 0; j < D_FF; j++) {
                acc = acc + ff[j] * w[d_base + j];
            }
            x[x_base + o] = x[x_base + o] + acc;
        }
    }
    return swiglu_abs;
}

static void run_sequence(
    const double *w,
    const double *rope_cos,
    const double *rope_sin,
    int seq_id,
    Work *wk
) {
    int64_t s = 1337LL + (int64_t)seq_id * 9973LL;
    for (int i = 0; i < X_LEN; i++) {
        s = lcg_next(s);
        wk->x[i] = (((double)(s & 65535LL) / 32768.0) - 1.0) * 0.5;
    }
    for (int layer = 0; layer < N_LAYERS; layer++) {
        int base = layer * LAYER_STRIDE;
        rmsnorm_seq(wk->x, w, base + OFF_RMS_ATTN, wk->xn);
        matmul_rows(wk->xn, w, base + OFF_WQ, D_MODEL, D_MODEL, wk->q);
        matmul_rows(wk->xn, w, base + OFF_WK, D_MODEL, KV_DIM, wk->k);
        matmul_rows(wk->xn, w, base + OFF_WV, D_MODEL, KV_DIM, wk->v);
        double rq = apply_rope(wk->q, N_Q_HEADS, D_MODEL, rope_cos, rope_sin);
        double rk = apply_rope(wk->k, N_KV_HEADS, KV_DIM, rope_cos, rope_sin);
        wk->st.sum_rope_norm = wk->st.sum_rope_norm + rq + rk;
        double pk = causal_gqa(wk->q, wk->k, wk->v, wk->scores, wk->ctx);
        wk->st.sum_attn_peak = wk->st.sum_attn_peak + pk;
        add_proj_residual(wk->ctx, w, base + OFF_WO, wk->x);
        rmsnorm_seq(wk->x, w, base + OFF_RMS_FFN, wk->xn);
        double sw = swiglu_mlp_residual(wk->xn, w, base, wk->ff, wk->x);
        wk->st.sum_swiglu_abs = wk->st.sum_swiglu_abs + sw;
    }
    rmsnorm_seq(wk->x, w, OFF_RMS_FINAL, wk->xn);
    double l2 = 0.0;
    double sv = 0.0;
    for (int i = 0; i < X_LEN; i++) {
        double v = wk->xn[i];
        l2 = l2 + v * v;
        sv = sv + v;
    }
    wk->st.sum_out_sq = wk->st.sum_out_sq + l2;
    wk->st.sum_out_val = wk->st.sum_out_val + sv;
    fnv64_range(&wk->st, wk->xn, X_LEN);
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
    }
    if (acc >= 1 && acc <= 8) {
        return (int)acc;
    }
    return def_val;
}

static int parse_scale(int argc, char **argv) {
    int sc = 1;
    int i = 1;
    while (i < argc) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            sc = parse_pos_int(argv[i + 1], 1);
            i += 2;
        } else {
            if (i == 1) {
                sc = parse_pos_int(argv[i], 1);
            }
            i += 1;
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_seqs = scale * SEQS_PER_SCALE;
    double *weights = (double *)malloc((size_t)TOTAL_WEIGHTS * sizeof(double));
    double *rope_cos = (double *)malloc((size_t)ROPE_LEN * sizeof(double));
    double *rope_sin = (double *)malloc((size_t)ROPE_LEN * sizeof(double));
    Work wk;
    wk.x = (double *)calloc((size_t)X_LEN, sizeof(double));
    wk.xn = (double *)calloc((size_t)X_LEN, sizeof(double));
    wk.q = (double *)calloc((size_t)X_LEN, sizeof(double));
    wk.k = (double *)calloc((size_t)KV_LEN, sizeof(double));
    wk.v = (double *)calloc((size_t)KV_LEN, sizeof(double));
    wk.scores = (double *)calloc((size_t)SEQ_LEN, sizeof(double));
    wk.ctx = (double *)calloc((size_t)X_LEN, sizeof(double));
    wk.ff = (double *)calloc((size_t)D_FF, sizeof(double));
    wk.st.sum_out_sq = 0.0;
    wk.st.sum_out_val = 0.0;
    wk.st.sum_attn_peak = 0.0;
    wk.st.sum_rope_norm = 0.0;
    wk.st.sum_swiglu_abs = 0.0;
    wk.st.hh = 3421674724U;
    wk.st.hl = 2216829733U;
    if (!weights || !rope_cos || !rope_sin || !wk.x || !wk.xn || !wk.q || !wk.k || !wk.v
        || !wk.scores || !wk.ctx || !wk.ff) {
        return 1;
    }
    init_weights(weights);
    init_rope(rope_cos, rope_sin);
    for (int seq_id = 0; seq_id < total_seqs; seq_id++) {
        run_sequence(weights, rope_cos, rope_sin, seq_id, &wk);
    }
    printf(
        "ml_rope_swiglu_llama_block scale=%d seqs=%d layers=%d seq=%d d=%d qh=%d kvh=%d ff=%d"
        " l2_e6=%lld mean_e6=%lld attn_peak_e6=%lld rope_e6=%lld swiglu_e6=%lld fnv64=%08x%08x\n",
        scale,
        total_seqs,
        N_LAYERS,
        SEQ_LEN,
        D_MODEL,
        N_Q_HEADS,
        N_KV_HEADS,
        D_FF,
        (long long)round_i64(wk.st.sum_out_sq * 1.0e6),
        (long long)round_i64(wk.st.sum_out_val * 1.0e6),
        (long long)round_i64(wk.st.sum_attn_peak * 1.0e6),
        (long long)round_i64(wk.st.sum_rope_norm * 1.0e6),
        (long long)round_i64(wk.st.sum_swiglu_abs * 1.0e6),
        wk.st.hh,
        wk.st.hl
    );
    free(weights);
    free(rope_cos);
    free(rope_sin);
    free(wk.x);
    free(wk.xn);
    free(wk.q);
    free(wk.k);
    free(wk.v);
    free(wk.scores);
    free(wk.ctx);
    free(wk.ff);
    return 0;
}
