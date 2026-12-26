/*
 * Transformer RoPE + RMSNorm + Causal MHA + SwiGLU FFN Block Benchmark
 * (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - SEQ_LEN = 256, D_MODEL = 128, HIDDEN_DIM = 256, N_HEADS = 4,
 *     HEAD_DIM = 32, HALF_HD = 16, N_LAYERS = 2
 *   - Precomputed RoPE rotary cos/sin tables (theta = 10000.0)
 *   - Per-layer forward pass:
 *       1. Pre-Attention RMSNorm over all tokens
 *       2. Q, K, V linear projections (128 -> 128)
 *       3. Split-half RoPE rotary position embedding on Q and K
 *       4. Causal Multi-Head Self-Attention with numerically-stable softmax
 *       5. Output projection (128 -> 128) + residual add
 *       6. Pre-FFN RMSNorm + SwiGLU FFN (128 -> 256 -> 128) + residual add
 *   - Final RMSNorm over all tokens
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-ffp-contract=off)
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum and bit-cast L2 norm
 *
 * Bit-exact parity with Pure Zed (`ml_rotary_rope_swiglu_block.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    SEQ_LEN = 256,
    D_MODEL = 128,
    HIDDEN_DIM = 256,
    N_HEADS = 4,
    HEAD_DIM = 32,
    HALF_HD = 16,
    N_LAYERS = 2,
    X_LEN = SEQ_LEN * D_MODEL,
    ROPE_LEN = SEQ_LEN * HALF_HD,
    RMS_LAYER_LEN = N_LAYERS * D_MODEL,
    PROJ_LEN = D_MODEL * D_MODEL,
    FFN_LEN = HIDDEN_DIM * D_MODEL
};

static const double RMS_EPS = 1.0e-6;
static const double INV_D_MODEL = 1.0 / 128.0;
static const double INV_SQRT_HD = 0.17677669529663687;
static const double LN_ROPE_THETA = 9.210340371976184;
static const double PI_VAL = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;
static const int64_t INIT_SEED = 75109LL;

typedef struct {
    double *cos_tab;
    double *sin_tab;
    double *rms_attn;
    double *rms_ffn;
    double *rms_final;
    double *w_q;
    double *w_k;
    double *w_v;
    double *w_o;
    double *w_gate;
    double *w_up;
    double *w_down;
} BlockModel;

typedef struct {
    double *x;
    double *xn;
    double *q;
    double *k;
    double *v;
    double *ctx;
    double *scores;
    double *vec_d;
    double *gate;
    double *up;
    double *h;
} BlockWork;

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
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0
                       + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0
                       + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0
               + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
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

static double trig_reduce(double x) {
    int64_t q = round_i64(x / TWO_PI);
    double r = x - (double)q * TWO_PI;
    if (r > PI_VAL) {
        return r - TWO_PI;
    }
    if (r < 0.0 - PI_VAL) {
        return r + TWO_PI;
    }
    return r;
}

static double fast_sin(double x) {
    double r0 = trig_reduce(x);
    double sign = r0 < 0.0 ? -1.0 : 1.0;
    double r1 = r0 < 0.0 ? 0.0 - r0 : r0;
    double r = r1 > HALF_PI ? PI_VAL - r1 : r1;
    double r2 = r * r;
    double t1 = -1.0 / 39916800.0 + r2 * (1.0 / 6227020800.0);
    double t2 = 1.0 / 120.0 + r2 * (-1.0 / 5040.0 + r2 * (1.0 / 362880.0 + r2 * t1));
    return sign * r * (1.0 + r2 * (-1.0 / 6.0 + r2 * t2));
}

static double fast_cos(double x) {
    double r0 = fabs_d(trig_reduce(x));
    double sign = r0 > HALF_PI ? -1.0 : 1.0;
    double r = r0 > HALF_PI ? PI_VAL - r0 : r0;
    double r2 = r * r;
    double t1 = 1.0 / 479001600.0;
    double t2 = 1.0 / 24.0
                + r2 * (-1.0 / 720.0
                        + r2 * (1.0 / 40320.0 + r2 * (-1.0 / 3628800.0 + r2 * t1)));
    return sign * (1.0 + r2 * (-0.5 + r2 * t2));
}

static uint64_t f64_to_u64_bits(double x) {
    if (x == 0.0) {
        return 0ULL;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static uint64_t fnv64_mix_u64(uint64_t h, uint64_t w) {
    return (h ^ w) * FNV64_PRIME;
}

static uint64_t fnv64_f64_slice(uint64_t h, const double *arr, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_mix_u64(h, f64_to_u64_bits(arr[i]));
    }
    return h;
}

static int64_t fill_weights(double *dst, int n, int64_t seed, double scale) {
    int64_t s = seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        dst[i] = u * scale;
    }
    return s;
}

static int64_t fill_rms(double *dst, int n, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 4095LL) * (1.0 / 4096.0);
        dst[i] = 0.85 + u * 0.30;
    }
    return s;
}

static void init_rope_tables(double *cos_tab, double *sin_tab) {
    for (int pos = 0; pos < SEQ_LEN; pos++) {
        int base = pos * HALF_HD;
        for (int p = 0; p < HALF_HD; p++) {
            double inv_freq = fast_exp(0.0 - LN_ROPE_THETA * ((double)p * 0.0625));
            double angle = (double)pos * inv_freq;
            cos_tab[base + p] = fast_cos(angle);
            sin_tab[base + p] = fast_sin(angle);
        }
    }
}

static void rmsnorm_seq(
    const double *x,
    const double *rms_w,
    double *out,
    int rms_off
) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int x_off = t * D_MODEL;
        double ss = 0.0;
        for (int i = 0; i < D_MODEL; i++) {
            double xi = x[x_off + i];
            ss = ss + xi * xi;
        }
        double inv_rms = 1.0 / sqrt(ss * INV_D_MODEL + RMS_EPS);
        for (int i = 0; i < D_MODEL; i++) {
            out[x_off + i] = x[x_off + i] * inv_rms * rms_w[rms_off + i];
        }
    }
}

static void matmul_seq(
    const double *in,
    const double *w,
    double *out,
    int out_dim,
    int in_dim
) {
    for (int t = 0; t < SEQ_LEN; t++) {
        const double *x_row = in + t * in_dim;
        double *y_row = out + t * out_dim;
        for (int r = 0; r < out_dim; r++) {
            const double *w_row = w + r * in_dim;
            double acc = 0.0;
            for (int c = 0; c < in_dim; c++) {
                acc = acc + w_row[c] * x_row[c];
            }
            y_row[r] = acc;
        }
    }
}

static void apply_rope(
    double *tensor,
    const double *cos_tab,
    const double *sin_tab
) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int rope_off = t * HALF_HD;
        for (int h = 0; h < N_HEADS; h++) {
            int head_off = t * D_MODEL + h * HEAD_DIM;
            for (int p = 0; p < HALF_HD; p++) {
                double c = cos_tab[rope_off + p];
                double s = sin_tab[rope_off + p];
                double x0 = tensor[head_off + p];
                double x1 = tensor[head_off + HALF_HD + p];
                tensor[head_off + p] = x0 * c - x1 * s;
                tensor[head_off + HALF_HD + p] = x0 * s + x1 * c;
            }
        }
    }
}

static void causal_mha(
    const double *q,
    const double *k,
    const double *v,
    double *scores,
    double *ctx
) {
    for (int h = 0; h < N_HEADS; h++) {
        int h_off = h * HEAD_DIM;
        for (int t = 0; t < SEQ_LEN; t++) {
            int q_off = t * D_MODEL + h_off;
            double max_s = -1.0e30;
            for (int j = 0; j <= t; j++) {
                int k_off = j * D_MODEL + h_off;
                double dot = 0.0;
                for (int d = 0; d < HEAD_DIM; d++) {
                    dot = dot + q[q_off + d] * k[k_off + d];
                }
                double sc = dot * INV_SQRT_HD;
                scores[j] = sc;
                if (sc > max_s) {
                    max_s = sc;
                }
            }
            double sum_p = 0.0;
            for (int j = 0; j <= t; j++) {
                double p = fast_exp(scores[j] - max_s);
                scores[j] = p;
                sum_p = sum_p + p;
            }
            double inv_sum = 1.0 / sum_p;
            for (int j = 0; j <= t; j++) {
                scores[j] = scores[j] * inv_sum;
            }
            for (int d = 0; d < HEAD_DIM; d++) {
                double acc = 0.0;
                for (int j = 0; j <= t; j++) {
                    acc = acc + scores[j] * v[j * D_MODEL + h_off + d];
                }
                ctx[q_off + d] = acc;
            }
        }
    }
}

static void matvec(
    const double *w,
    const double *x,
    double *y,
    int x_off,
    int rows,
    int cols
) {
    for (int r = 0; r < rows; r++) {
        int base = r * cols;
        double acc = 0.0;
        for (int c = 0; c < cols; c++) {
            acc = acc + w[base + c] * x[x_off + c];
        }
        y[r] = acc;
    }
}

static void run_layer(const BlockModel *m, BlockWork *w, int layer) {
    int rms_off = layer * D_MODEL;

    rmsnorm_seq(w->x, m->rms_attn, w->xn, rms_off);
    matmul_seq(w->xn, m->w_q, w->q, D_MODEL, D_MODEL);
    matmul_seq(w->xn, m->w_k, w->k, D_MODEL, D_MODEL);
    matmul_seq(w->xn, m->w_v, w->v, D_MODEL, D_MODEL);

    apply_rope(w->q, m->cos_tab, m->sin_tab);
    apply_rope(w->k, m->cos_tab, m->sin_tab);

    causal_mha(w->q, w->k, w->v, w->scores, w->ctx);

    for (int t = 0; t < SEQ_LEN; t++) {
        int off = t * D_MODEL;
        matvec(m->w_o, w->ctx, w->vec_d, off, D_MODEL, D_MODEL);
        for (int i = 0; i < D_MODEL; i++) {
            w->x[off + i] = w->x[off + i] + w->vec_d[i];
        }
    }

    rmsnorm_seq(w->x, m->rms_ffn, w->xn, rms_off);

    for (int t = 0; t < SEQ_LEN; t++) {
        int off = t * D_MODEL;
        matvec(m->w_gate, w->xn, w->gate, off, HIDDEN_DIM, D_MODEL);
        matvec(m->w_up, w->xn, w->up, off, HIDDEN_DIM, D_MODEL);
        for (int j = 0; j < HIDDEN_DIM; j++) {
            double g = w->gate[j];
            double sig = 1.0 / (1.0 + fast_exp(0.0 - g));
            double silu = g * sig;
            w->h[j] = silu * w->up[j];
        }
        matvec(m->w_down, w->h, w->vec_d, 0, D_MODEL, HIDDEN_DIM);
        for (int i = 0; i < D_MODEL; i++) {
            w->x[off + i] = w->x[off + i] + w->vec_d[i];
        }
    }
}

static double slice_l2(const double *a, int n) {
    double acc = 0.0;
    for (int i = 0; i < n; i++) {
        acc = acc + a[i] * a[i];
    }
    return acc;
}

int main(void) {
    BlockModel m;
    m.cos_tab = (double *)calloc((size_t)ROPE_LEN, sizeof(double));
    m.sin_tab = (double *)calloc((size_t)ROPE_LEN, sizeof(double));
    m.rms_attn = (double *)calloc((size_t)RMS_LAYER_LEN, sizeof(double));
    m.rms_ffn = (double *)calloc((size_t)RMS_LAYER_LEN, sizeof(double));
    m.rms_final = (double *)calloc((size_t)D_MODEL, sizeof(double));
    m.w_q = (double *)calloc((size_t)PROJ_LEN, sizeof(double));
    m.w_k = (double *)calloc((size_t)PROJ_LEN, sizeof(double));
    m.w_v = (double *)calloc((size_t)PROJ_LEN, sizeof(double));
    m.w_o = (double *)calloc((size_t)PROJ_LEN, sizeof(double));
    m.w_gate = (double *)calloc((size_t)FFN_LEN, sizeof(double));
    m.w_up = (double *)calloc((size_t)FFN_LEN, sizeof(double));
    m.w_down = (double *)calloc((size_t)FFN_LEN, sizeof(double));

    BlockWork w;
    w.x = (double *)calloc((size_t)X_LEN, sizeof(double));
    w.xn = (double *)calloc((size_t)X_LEN, sizeof(double));
    w.q = (double *)calloc((size_t)X_LEN, sizeof(double));
    w.k = (double *)calloc((size_t)X_LEN, sizeof(double));
    w.v = (double *)calloc((size_t)X_LEN, sizeof(double));
    w.ctx = (double *)calloc((size_t)X_LEN, sizeof(double));
    w.scores = (double *)calloc((size_t)SEQ_LEN, sizeof(double));
    w.vec_d = (double *)calloc((size_t)D_MODEL, sizeof(double));
    w.gate = (double *)calloc((size_t)HIDDEN_DIM, sizeof(double));
    w.up = (double *)calloc((size_t)HIDDEN_DIM, sizeof(double));
    w.h = (double *)calloc((size_t)HIDDEN_DIM, sizeof(double));

    if (!m.cos_tab || !m.sin_tab || !m.rms_attn || !m.rms_ffn || !m.rms_final
        || !m.w_q || !m.w_k || !m.w_v || !m.w_o
        || !m.w_gate || !m.w_up || !m.w_down
        || !w.x || !w.xn || !w.q || !w.k || !w.v || !w.ctx
        || !w.scores || !w.vec_d || !w.gate || !w.up || !w.h) {
        return 1;
    }

    init_rope_tables(m.cos_tab, m.sin_tab);

    int64_t seed = INIT_SEED;
    seed = fill_rms(m.rms_attn, RMS_LAYER_LEN, seed);
    seed = fill_rms(m.rms_ffn, RMS_LAYER_LEN, seed);
    seed = fill_rms(m.rms_final, D_MODEL, seed);
    seed = fill_weights(m.w_q, PROJ_LEN, seed, 0.0625);
    seed = fill_weights(m.w_k, PROJ_LEN, seed, 0.0625);
    seed = fill_weights(m.w_v, PROJ_LEN, seed, 0.0625);
    seed = fill_weights(m.w_o, PROJ_LEN, seed, 0.0625);
    seed = fill_weights(m.w_gate, FFN_LEN, seed, 0.046875);
    seed = fill_weights(m.w_up, FFN_LEN, seed, 0.046875);
    seed = fill_weights(m.w_down, FFN_LEN, seed, 0.046875);
    seed = fill_weights(w.x, X_LEN, seed, 0.25);
    (void)seed;

    uint64_t fnv = FNV64_OFFSET;
    double l2_sum = 0.0;

    for (int layer = 0; layer < N_LAYERS; layer++) {
        run_layer(&m, &w, layer);
        double l2 = slice_l2(w.x, X_LEN);
        l2_sum = l2_sum + l2;
        fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(l2));
    }

    rmsnorm_seq(w.x, m.rms_final, w.xn, 0);
    double final_l2 = slice_l2(w.xn, X_LEN);
    l2_sum = l2_sum + final_l2;
    fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(final_l2));
    fnv = fnv64_f64_slice(fnv, w.xn, X_LEN);

    uint64_t l2_bits = f64_to_u64_bits(l2_sum);
    printf("ml_rotary_rope_swiglu_block seq=%d d=%d hidden=%d heads=%d layers=%d "
           "l2_bits=%016llx checksum=%016llx\n",
           SEQ_LEN, D_MODEL, HIDDEN_DIM, N_HEADS, N_LAYERS,
           (unsigned long long)l2_bits,
           (unsigned long long)fnv);

    free(m.cos_tab);
    free(m.sin_tab);
    free(m.rms_attn);
    free(m.rms_ffn);
    free(m.rms_final);
    free(m.w_q);
    free(m.w_k);
    free(m.w_v);
    free(m.w_o);
    free(m.w_gate);
    free(m.w_up);
    free(m.w_down);
    free(w.x);
    free(w.xn);
    free(w.q);
    free(w.k);
    free(w.v);
    free(w.ctx);
    free(w.scores);
    free(w.vec_d);
    free(w.gate);
    free(w.up);
    free(w.h);
    return 0;
}
