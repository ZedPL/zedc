/*
 * Deterministic RWKV Linear-Attention WKV Time-Mixing + Channel-Mixing
 * Recurrent Transformer Inference Benchmark (C99 Reference Implementation).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_LAYERS 4
#define D_MODEL 64
#define D_FFN 224
#define V_SIZE 64
#define BASE_TOKENS 64

#define W_EMB 0
#define W_HEAD 4096
#define W_FLN_G 8192
#define W_FLN_B 8256
#define W_LAYERS 8320
#define LAYER_W_STRIDE 49856
#define TOTAL_W (W_LAYERS + N_LAYERS * LAYER_W_STRIDE)

#define OFF_LN1_G 0
#define OFF_LN1_B 64
#define OFF_MU_R 128
#define OFF_MU_K 192
#define OFF_MU_V 256
#define OFF_W_DEC 320
#define OFF_U_BON 384
#define OFF_LN2_G 448
#define OFF_LN2_B 512
#define OFF_MU_CK 576
#define OFF_MU_CR 640
#define OFF_WR 704
#define OFF_WK 4800
#define OFF_WV 8896
#define OFF_WO 12992
#define OFF_WCK 17088
#define OFF_WCV 31424
#define OFF_WCR 45760

#define LAYER_ST_STRIDE 320
#define TOTAL_ST (N_LAYERS * LAYER_ST_STRIDE)
#define ST_TM_PREV 0
#define ST_AA 64
#define ST_BB 128
#define ST_PP 192
#define ST_CM_PREV 256

#define TOTAL_BUF 1024
#define BUF_X 0
#define BUF_XN 64
#define BUF_XR 128
#define BUF_XK 192
#define BUF_XV 256
#define BUF_R 320
#define BUF_K 384
#define BUF_V 448
#define BUF_WKV 512
#define BUF_FFN 576
#define BUF_LOGITS 800

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static int64_t f64_to_i64(double x) {
    if (!isfinite(x)) return 0;
    return (int64_t)x;
}

static int64_t round_i64(double x) {
    return f64_to_i64(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return (((s & 2147483647LL) * 1103515245LL) + 12345LL) & 2147483647LL;
}

static double fast_exp(double x) {
    if (x < -300.0) return 0.0;
    if (x > 300.0) return 1.0e130;
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) acc *= base;
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) base *= base;
    }
    return p * acc;
}

static double sigmoid_d(double x) {
    if (x >= 0.0) {
        return 1.0 / (1.0 + fast_exp(0.0 - x));
    }
    double ex = fast_exp(x);
    return ex / (1.0 + ex);
}

static Hash64 fnv64_byte(Hash64 h, uint8_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)b);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32))
                   & 0xFFFFFFFFULL;
    Hash64 out = {(uint32_t)nhi, (uint32_t)(plo & 0xFFFFFFFFULL)};
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    for (int k = 0; k < 8; k++) {
        h = fnv64_byte(h, (uint8_t)(((uint64_t)v >> (k * 8)) & 255ULL));
    }
    return h;
}

static int parse_scale(const char *s) {
    int64_t acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (size_t i = 0; ok && s[i] != '\0'; i++) {
        int b = (unsigned char)s[i] - 48;
        if (b >= 0 && b <= 9 && acc <= 1000000) {
            acc = acc * 10 + b;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

static int64_t fill_range(double *a, int off, int len, int64_t seed, double sc, double bias) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        a[off + i] = (double)(s % 2001 - 1000) * sc + bias;
    }
    return s;
}

static void init_weights(double *w) {
    int64_t s = 20260424;
    s = fill_range(w, W_EMB, V_SIZE * D_MODEL, s, 0.0005, 0.0);
    s = fill_range(w, W_HEAD, V_SIZE * D_MODEL, s, 0.000125, 0.0);
    s = fill_range(w, W_FLN_G, D_MODEL, s, 0.0001, 1.0);
    s = fill_range(w, W_FLN_B, D_MODEL, s, 0.00005, 0.0);
    for (int l = 0; l < N_LAYERS; l++) {
        int base = W_LAYERS + l * LAYER_W_STRIDE;
        s = fill_range(w, base + OFF_LN1_G, D_MODEL, s, 0.0001, 1.0);
        s = fill_range(w, base + OFF_LN1_B, D_MODEL, s, 0.00005, 0.0);
        s = fill_range(w, base + OFF_MU_R, D_MODEL, s, 0.00035, 0.5);
        s = fill_range(w, base + OFF_MU_K, D_MODEL, s, 0.00035, 0.5);
        s = fill_range(w, base + OFF_MU_V, D_MODEL, s, 0.00035, 0.5);
        for (int i = 0; i < D_MODEL; i++) {
            s = lcg_next(s);
            double raw = (double)(s % 2001 - 1000) * 0.002 - 2.5;
            w[base + OFF_W_DEC + i] = 0.0 - fast_exp(raw);
        }
        s = fill_range(w, base + OFF_U_BON, D_MODEL, s, 0.0004, 0.0);
        s = fill_range(w, base + OFF_LN2_G, D_MODEL, s, 0.0001, 1.0);
        s = fill_range(w, base + OFF_LN2_B, D_MODEL, s, 0.00005, 0.0);
        s = fill_range(w, base + OFF_MU_CK, D_MODEL, s, 0.00035, 0.5);
        s = fill_range(w, base + OFF_MU_CR, D_MODEL, s, 0.00035, 0.5);
        s = fill_range(w, base + OFF_WR, D_MODEL * D_MODEL, s, 0.000125, 0.0);
        s = fill_range(w, base + OFF_WK, D_MODEL * D_MODEL, s, 0.000125, 0.0);
        s = fill_range(w, base + OFF_WV, D_MODEL * D_MODEL, s, 0.000125, 0.0);
        s = fill_range(w, base + OFF_WO, D_MODEL * D_MODEL, s, 0.000125, 0.0);
        s = fill_range(w, base + OFF_WCK, D_FFN * D_MODEL, s, 0.000125, 0.0);
        s = fill_range(w, base + OFF_WCV, D_MODEL * D_FFN, s, 0.000066, 0.0);
        s = fill_range(w, base + OFF_WCR, D_MODEL * D_MODEL, s, 0.000125, 0.0);
    }
}

static void init_state(double *st) {
    for (int i = 0; i < TOTAL_ST; i++) {
        st[i] = 0.0;
    }
    for (int l = 0; l < N_LAYERS; l++) {
        int pp_off = l * LAYER_ST_STRIDE + ST_PP;
        for (int i = 0; i < D_MODEL; i++) {
            st[pp_off + i] = -1.0e30;
        }
    }
}

static void layer_norm(const double *w, double *buf, int in_off, int out_off, int g_off, int b_off) {
    double sum = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        sum += buf[in_off + i];
    }
    double mean = sum / (double)D_MODEL;
    double var = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        double d = buf[in_off + i] - mean;
        var += d * d;
    }
    double inv_std = 1.0 / sqrt(var / (double)D_MODEL + 1.0e-5);
    for (int i = 0; i < D_MODEL; i++) {
        buf[out_off + i] = (buf[in_off + i] - mean) * inv_std * w[g_off + i] + w[b_off + i];
    }
}

static void matvec(const double *w, double *buf, int w_off, int x_off, int y_off, int rows, int cols) {
    for (int r = 0; r < rows; r++) {
        double acc = 0.0;
        int row_off = w_off + r * cols;
        for (int c = 0; c < cols; c++) {
            acc += w[row_off + c] * buf[x_off + c];
        }
        buf[y_off + r] = acc;
    }
}

static void matvec_sqrelu(const double *w, double *buf, int w_off, int x_off, int y_off, int rows, int cols) {
    for (int r = 0; r < rows; r++) {
        double acc = 0.0;
        int row_off = w_off + r * cols;
        for (int c = 0; c < cols; c++) {
            acc += w[row_off + c] * buf[x_off + c];
        }
        buf[y_off + r] = acc > 0.0 ? acc * acc : 0.0;
    }
}

static void matvec_add(const double *w, double *buf, int w_off, int x_off, int y_off, int rows, int cols) {
    for (int r = 0; r < rows; r++) {
        double acc = 0.0;
        int row_off = w_off + r * cols;
        for (int c = 0; c < cols; c++) {
            acc += w[row_off + c] * buf[x_off + c];
        }
        buf[y_off + r] += acc;
    }
}

static void matvec_gated_add(
    const double *w, double *buf, int w_off, int x_off, int gate_off, int y_off, int rows, int cols
) {
    for (int r = 0; r < rows; r++) {
        double acc = 0.0;
        int row_off = w_off + r * cols;
        for (int c = 0; c < cols; c++) {
            acc += w[row_off + c] * buf[x_off + c];
        }
        buf[y_off + r] += sigmoid_d(buf[gate_off + r]) * acc;
    }
}

static void time_mixing(const double *w, double *st, double *buf, int wb, int sb) {
    layer_norm(w, buf, BUF_X, BUF_XN, wb + OFF_LN1_G, wb + OFF_LN1_B);
    for (int i = 0; i < D_MODEL; i++) {
        double xn = buf[BUF_XN + i];
        double prev = st[sb + ST_TM_PREV + i];
        double mr = w[wb + OFF_MU_R + i];
        double mk = w[wb + OFF_MU_K + i];
        double mv = w[wb + OFF_MU_V + i];
        buf[BUF_XR + i] = mr * xn + (1.0 - mr) * prev;
        buf[BUF_XK + i] = mk * xn + (1.0 - mk) * prev;
        buf[BUF_XV + i] = mv * xn + (1.0 - mv) * prev;
        st[sb + ST_TM_PREV + i] = xn;
    }
    matvec(w, buf, wb + OFF_WR, BUF_XR, BUF_R, D_MODEL, D_MODEL);
    matvec(w, buf, wb + OFF_WK, BUF_XK, BUF_K, D_MODEL, D_MODEL);
    matvec(w, buf, wb + OFF_WV, BUF_XV, BUF_V, D_MODEL, D_MODEL);
    for (int i = 0; i < D_MODEL; i++) {
        double kk = buf[BUF_K + i];
        double vv = buf[BUF_V + i];
        double aa = st[sb + ST_AA + i];
        double bb = st[sb + ST_BB + i];
        double pp = st[sb + ST_PP + i];
        double ww = w[wb + OFF_U_BON + i] + kk;
        double p = pp > ww ? pp : ww;
        double e1 = fast_exp(pp - p);
        double e2 = fast_exp(ww - p);
        double wkv = (e1 * aa + e2 * vv) / (e1 * bb + e2);
        buf[BUF_WKV + i] = sigmoid_d(buf[BUF_R + i]) * wkv;

        double ww2 = pp + w[wb + OFF_W_DEC + i];
        double p2 = ww2 > kk ? ww2 : kk;
        double e1b = fast_exp(ww2 - p2);
        double e2b = fast_exp(kk - p2);
        st[sb + ST_AA + i] = e1b * aa + e2b * vv;
        st[sb + ST_BB + i] = e1b * bb + e2b;
        st[sb + ST_PP + i] = p2;
    }
    matvec_add(w, buf, wb + OFF_WO, BUF_WKV, BUF_X, D_MODEL, D_MODEL);
}

static void channel_mixing(const double *w, double *st, double *buf, int wb, int sb) {
    layer_norm(w, buf, BUF_X, BUF_XN, wb + OFF_LN2_G, wb + OFF_LN2_B);
    for (int i = 0; i < D_MODEL; i++) {
        double xn = buf[BUF_XN + i];
        double prev = st[sb + ST_CM_PREV + i];
        double mck = w[wb + OFF_MU_CK + i];
        double mcr = w[wb + OFF_MU_CR + i];
        buf[BUF_XK + i] = mck * xn + (1.0 - mck) * prev;
        buf[BUF_XR + i] = mcr * xn + (1.0 - mcr) * prev;
        st[sb + ST_CM_PREV + i] = xn;
    }
    matvec_sqrelu(w, buf, wb + OFF_WCK, BUF_XK, BUF_FFN, D_FFN, D_MODEL);
    matvec(w, buf, wb + OFF_WCR, BUF_XR, BUF_R, D_MODEL, D_MODEL);
    matvec_gated_add(w, buf, wb + OFF_WCV, BUF_FFN, BUF_R, BUF_X, D_MODEL, D_FFN);
}

static void softmax_pick(const double *buf, int *out_tok, double *out_prob, double *out_max_l) {
    double mx = buf[BUF_LOGITS];
    int best = 0;
    for (int i = 1; i < V_SIZE; i++) {
        double v = buf[BUF_LOGITS + i];
        if (v > mx) {
            mx = v;
            best = i;
        }
    }
    double z = 0.0;
    for (int i = 0; i < V_SIZE; i++) {
        z += fast_exp(buf[BUF_LOGITS + i] - mx);
    }
    *out_tok = best;
    *out_prob = 1.0 / z;
    *out_max_l = mx;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int n_tokens = BASE_TOKENS * scale;

    double *w = (double *)malloc((size_t)TOTAL_W * sizeof(double));
    double *st = (double *)malloc((size_t)TOTAL_ST * sizeof(double));
    double *buf = (double *)calloc((size_t)TOTAL_BUF, sizeof(double));
    if (!w || !st || !buf) {
        free(w);
        free(st);
        free(buf);
        return 1;
    }
    init_weights(w);
    init_state(st);

    Hash64 h = {3421674724U, 2216829733U};
    int tok = 7;
    double sum_prob = 0.0;
    double sum_logit = 0.0;

    for (int t = 0; t < n_tokens; t++) {
        int emb_off = W_EMB + tok * D_MODEL;
        for (int i = 0; i < D_MODEL; i++) {
            double pos = (double)((t * 17 + i * 31) % 29 - 14) * 0.015;
            buf[BUF_X + i] = w[emb_off + i] + pos;
        }
        for (int l = 0; l < N_LAYERS; l++) {
            int wb = W_LAYERS + l * LAYER_W_STRIDE;
            int sb = l * LAYER_ST_STRIDE;
            time_mixing(w, st, buf, wb, sb);
            channel_mixing(w, st, buf, wb, sb);
        }
        layer_norm(w, buf, BUF_X, BUF_XN, W_FLN_G, W_FLN_B);
        matvec(w, buf, W_HEAD, BUF_XN, BUF_LOGITS, V_SIZE, D_MODEL);

        int next_tok = 0;
        double top1_p = 0.0;
        double max_l = 0.0;
        softmax_pick(buf, &next_tok, &top1_p, &max_l);
        sum_prob += top1_p;
        sum_logit += max_l;
        h = fnv64_i64(fnv64_i64(h, (int64_t)next_tok), round_i64(max_l * 1000000.0));
        tok = next_tok;
    }

    double wkv_sq = 0.0;
    for (int l = 0; l < N_LAYERS; l++) {
        int sb = l * LAYER_ST_STRIDE;
        for (int i = 0; i < D_MODEL; i++) {
            double aa = st[sb + ST_AA + i];
            double bb = st[sb + ST_BB + i];
            wkv_sq += aa * aa + bb * bb;
            h = fnv64_i64(h, round_i64(aa * 1000000.0));
        }
    }
    double x_sq = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        double xi = buf[BUF_X + i];
        x_sq += xi * xi;
        h = fnv64_i64(h, round_i64(xi * 1000000.0));
    }

    int64_t avg_p_e6 = round_i64((sum_prob / (double)n_tokens) * 1000000.0);
    int64_t avg_l_e6 = round_i64((sum_logit / (double)n_tokens) * 1000000.0);
    int64_t wkv_l2_e6 = round_i64(sqrt(wkv_sq) * 1000000.0);
    int64_t x_l2_e6 = round_i64(sqrt(x_sq) * 1000000.0);

    printf(
        "neural_rwkv_wkv_recurrence scale=%d layers=%d d_model=%d d_ffn=%d vocab=%d tokens=%d\n"
        "result last_tok=%d avg_top1_e6=%lld avg_logit_e6=%lld wkv_l2_e6=%lld x_l2_e6=%lld fnv64=%08x%08x\n",
        scale, N_LAYERS, D_MODEL, D_FFN, V_SIZE, n_tokens,
        tok, (long long)avg_p_e6, (long long)avg_l_e6,
        (long long)wkv_l2_e6, (long long)x_l2_e6, h.hi, h.lo
    );

    free(w);
    free(st);
    free(buf);
    return 0;
}
