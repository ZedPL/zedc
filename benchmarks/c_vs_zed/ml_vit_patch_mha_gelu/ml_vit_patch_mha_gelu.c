/*
 * Vision Transformer (ViT) Patch Embedding + Multi-Head Self-Attention + GELU MLP Forward Pass (C99).
 *
 * 2-layer Pre-LN Vision Transformer on deterministic 48x48x3 RGB images with 6x6 patch projection
 * (64 patches + [CLS] = 65 tokens), d_model=96, 6 attention heads (head_dim=16), tanh-approx GELU
 * MLP (d_ff=384, 4x expansion), final LayerNorm, and 16-class softmax classification head.
 * Bit-for-bit IEEE-754 parity reference for ml_vit_patch_mha_gelu.zed.
 */


#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    IMG_H = 48,
    IMG_W = 48,
    IMG_C = 3,
    IMG_LEN = 6912,
    PATCH = 6,
    GRID_H = 8,
    GRID_W = 8,
    N_PATCHES = 64,
    PATCH_DIM = 108,
    SEQ_LEN = 65,
    D_MODEL = 96,
    N_HEADS = 6,
    HEAD_DIM = 16,
    D_FF = 384,
    N_LAYERS = 2,
    N_CLASSES = 16,
    IMGS_PER_SCALE = 8,
    X_LEN = 6240,

    W_PATCH_W = 0,
    W_PATCH_B = 10368,
    W_CLS_TOK = 10464,
    W_POS_EMB = 10560,
    W_LAYERS = 16800,

    L_LN1_G = 0,
    L_LN1_B = 96,
    L_WQ = 192,
    L_BQ = 9408,
    L_WK = 9504,
    L_BK = 18720,
    L_WV = 18816,
    L_BV = 28032,
    L_WO = 28128,
    L_BO = 37344,
    L_LN2_G = 37440,
    L_LN2_B = 37536,
    L_W1 = 37632,
    L_B1 = 74496,
    L_W2 = 74880,
    L_B2 = 111744,
    LAYER_STRIDE = 111840,

    W_FINAL_LN_G = 240480,
    W_FINAL_LN_B = 240576,
    W_HEAD_W = 240672,
    W_HEAD_B = 242208,
    TOTAL_WEIGHTS = 242224
};

static const double LN_EPS = 1.0e-5;
static const double INV_SQRT_DK = 0.25;
static const double SQRT_2_OVER_PI = 0.7978845608028654;
static const double GELU_C = 0.044715;
static const double NEG_INF = -1.0e30;

typedef struct {
    int64_t class_hash;
    double sum_top1_prob;
    double sum_margin;
    double sum_attn_ent;
    double sum_cls_sq;
    uint32_t hh;
    uint32_t hl;
} Stats;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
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
    for (int i = 0; i < 6; i++) {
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
    double kd = (double)k;
    double r = x - kd * (2977044471.0 / 4294967296.0) - kd * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc = acc * base;
        }
        e >>= 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static double fast_tanh(double x) {
    double ax = fabs_d(x);
    double e = fast_exp(0.0 - 2.0 * ax);
    double t = (1.0 - e) / (1.0 + e);
    return x < 0.0 ? 0.0 - t : t;
}

static double gelu_d(double x) {
    double x3 = x * x * x;
    double u = SQRT_2_OVER_PI * (x + GELU_C * x3);
    return 0.5 * x * (1.0 + fast_tanh(u));
}

static void fnv64_mix(uint32_t *hi, uint32_t *lo, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(*lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t xhi = (uint64_t)(*hi ^ whi);
    uint64_t nhi = (xhi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 4294967295ULL;
    *hi = (uint32_t)nhi;
    *lo = (uint32_t)(plo & 4294967295ULL);
}

static void fnv64_range(uint32_t *hh, uint32_t *hl, const double *a, int off, int len) {
    uint32_t hi = *hh;
    uint32_t lo = *hl;
    for (int i = 0; i < len; i++) {
        double x = a[off + i];
        double ax = fabs_d(x);
        int small = (ax < 0.0009765625 && ax > 0.0);
        double m = small ? ax * 1024.0 : ax;
        int e = small ? 1013 : 1023;
        while (m >= 2.0 && e < 2046) {
            m = m * 0.5;
            e += 1;
        }
        while (m > 0.0 && m < 1.0 && e > 0) {
            m = m * 2.0;
            e -= 1;
        }
        double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
        uint32_t mhi = (uint32_t)((int64_t)t & 1048575LL);
        uint32_t whi = 0;
        uint32_t wlo = 0;
        if (x != 0.0) {
            whi = (x < 0.0 ? 2147483648U : 0U) + (uint32_t)e * 1048576U + mhi;
            wlo = (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0) & 4294967295LL);
        }
        fnv64_mix(&hi, &lo, whi, wlo);
    }
    *hh = hi;
    *hl = lo;
}

static double dot_slice(const double *a, int a_off, const double *b, int b_off, int len) {
    double acc = 0.0;
    for (int k = 0; k < len; k++) {
        acc = acc + a[a_off + k] * b[b_off + k];
    }
    return acc;
}

static double *init_weights(void) {
    double *w = (double *)malloc((size_t)TOTAL_WEIGHTS * sizeof(double));
    if (!w) {
        return NULL;
    }
    int64_t s = 918273645LL;
    for (int i = 0; i < TOTAL_WEIGHTS; i++) {
        s = lcg_next(s);
        int64_t u = (s >> 15) & 65535LL;
        double v = ((double)u - 32768.0) * (1.0 / 32768.0);
        int is_gamma = 0;
        if (i >= W_FINAL_LN_G && i < W_FINAL_LN_B) {
            is_gamma = 1;
        } else if (i >= W_LAYERS && i < W_FINAL_LN_G) {
            int rem = (i - W_LAYERS) % LAYER_STRIDE;
            if ((rem >= L_LN1_G && rem < L_LN1_B) || (rem >= L_LN2_G && rem < L_LN2_B)) {
                is_gamma = 1;
            }
        }
        w[i] = is_gamma ? 1.0 + v * 0.08 : v * 0.14;
    }
    return w;
}

static void gen_image(double *img, int img_id) {
    int64_t s = 265443576LL + (int64_t)img_id * 104729LL;
    double fx = 0.15 + (double)(img_id % 7) * 0.07;
    double fy = 0.19 + (double)((img_id * 3) % 5) * 0.09;
    for (int y = 0; y < IMG_H; y++) {
        double yn = ((double)y - 23.5) * (1.0 / 24.0);
        for (int x = 0; x < IMG_W; x++) {
            double xn = ((double)x - 23.5) * (1.0 / 24.0);
            double wave = fast_tanh(fx * xn * 3.0 + fy * yn * 2.5);
            for (int c = 0; c < IMG_C; c++) {
                s = lcg_next(s);
                int64_t u = (s >> 16) & 32767LL;
                double noise = ((double)u - 16384.0) * (1.0 / 65536.0);
                double bias = c == 0 ? 0.25 * xn : (c == 1 ? -0.20 * yn : 0.15 * (xn * yn));
                img[(y * IMG_W + x) * IMG_C + c] = 0.65 * wave + bias + noise;
            }
        }
    }
}

static void patch_embed(const double *w, const double *img, double *patch_buf, double *x) {
    for (int d = 0; d < D_MODEL; d++) {
        x[d] = w[W_CLS_TOK + d] + w[W_POS_EMB + d];
    }
    for (int py = 0; py < GRID_H; py++) {
        for (int px = 0; px < GRID_W; px++) {
            int tok = 1 + py * GRID_W + px;
            int idx = 0;
            for (int dy = 0; dy < PATCH; dy++) {
                int y = py * PATCH + dy;
                for (int dx = 0; dx < PATCH; dx++) {
                    int xcoord = px * PATCH + dx;
                    int pix = (y * IMG_W + xcoord) * IMG_C;
                    patch_buf[idx] = img[pix];
                    patch_buf[idx + 1] = img[pix + 1];
                    patch_buf[idx + 2] = img[pix + 2];
                    idx += 3;
                }
            }
            int x_off = tok * D_MODEL;
            for (int d = 0; d < D_MODEL; d++) {
                double acc = w[W_PATCH_B + d] + dot_slice(w, W_PATCH_W + d * PATCH_DIM, patch_buf, 0, PATCH_DIM);
                x[x_off + d] = acc + w[W_POS_EMB + x_off + d];
            }
        }
    }
}

static void layer_norm_seq(const double *x, const double *w, int g_off, int b_off, double *out) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int row = t * D_MODEL;
        double sum = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            sum = sum + x[row + d];
        }
        double mean = sum * (1.0 / (double)D_MODEL);
        double var_sum = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double diff = x[row + d] - mean;
            var_sum = var_sum + diff * diff;
        }
        double inv_std = 1.0 / fast_sqrt(var_sum * (1.0 / (double)D_MODEL) + LN_EPS);
        for (int d = 0; d < D_MODEL; d++) {
            out[row + d] = ((x[row + d] - mean) * inv_std) * w[g_off + d] + w[b_off + d];
        }
    }
}

static void linear_seq(
    const double *xn,
    const double *w,
    int w_off,
    int b_off,
    int in_dim,
    int out_dim,
    double *out
) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int in_row = t * in_dim;
        int out_row = t * out_dim;
        for (int o = 0; o < out_dim; o++) {
            out[out_row + o] = w[b_off + o] + dot_slice(w, w_off + o * in_dim, xn, in_row, in_dim);
        }
    }
}

static double run_mha(
    const double *q,
    const double *k,
    const double *v,
    double *scores,
    double *ctx
) {
    double ent_sum = 0.0;
    for (int h = 0; h < N_HEADS; h++) {
        int h_off = h * HEAD_DIM;
        for (int i = 0; i < SEQ_LEN; i++) {
            int qi = i * D_MODEL + h_off;
            double mx = NEG_INF;
            for (int j = 0; j < SEQ_LEN; j++) {
                int kj = j * D_MODEL + h_off;
                double sc = dot_slice(q, qi, k, kj, HEAD_DIM) * INV_SQRT_DK;
                scores[j] = sc;
                if (sc > mx) {
                    mx = sc;
                }
            }
            double denom = 0.0;
            for (int j = 0; j < SEQ_LEN; j++) {
                double e = fast_exp(scores[j] - mx);
                scores[j] = e;
                denom = denom + e;
            }
            double inv_d = 1.0 / denom;
            double row_sq = 0.0;
            for (int j = 0; j < SEQ_LEN; j++) {
                double p = scores[j] * inv_d;
                scores[j] = p;
                row_sq = row_sq + p * p;
            }
            if (i == 0) {
                ent_sum = ent_sum + (1.0 - row_sq);
            }
            int ci = i * D_MODEL + h_off;
            for (int d = 0; d < HEAD_DIM; d++) {
                double acc = 0.0;
                for (int j = 0; j < SEQ_LEN; j++) {
                    acc = acc + scores[j] * v[j * D_MODEL + h_off + d];
                }
                ctx[ci + d] = acc;
            }
        }
    }
    return ent_sum;
}

static void add_residual_proj(
    double *x,
    const double *src,
    const double *w,
    int w_off,
    int b_off,
    int in_dim
) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int s_row = t * in_dim;
        int x_row = t * D_MODEL;
        for (int d = 0; d < D_MODEL; d++) {
            double v = w[b_off + d] + dot_slice(w, w_off + d * in_dim, src, s_row, in_dim);
            x[x_row + d] = x[x_row + d] + v;
        }
    }
}

static void run_gelu_mlp(double *x, const double *xn, const double *w, int lbase, double *ff) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int x_row = t * D_MODEL;
        for (int j = 0; j < D_FF; j++) {
            double h = w[lbase + L_B1 + j] + dot_slice(w, lbase + L_W1 + j * D_MODEL, xn, x_row, D_MODEL);
            ff[j] = gelu_d(h);
        }
        for (int d = 0; d < D_MODEL; d++) {
            double v = w[lbase + L_B2 + d] + dot_slice(w, lbase + L_W2 + d * D_FF, ff, 0, D_FF);
            x[x_row + d] = x[x_row + d] + v;
        }
    }
}

static void run_image(
    const double *w,
    int img_id,
    double *img,
    double *patch_buf,
    double *x,
    double *xn,
    double *q,
    double *k,
    double *v,
    double *scores,
    double *ctx,
    double *ff,
    double *cls_ln,
    double *logits,
    double *probs,
    Stats *st
) {
    gen_image(img, img_id);
    patch_embed(w, img, patch_buf, x);

    double attn_ent = 0.0;
    for (int layer = 0; layer < N_LAYERS; layer++) {
        int lbase = W_LAYERS + layer * LAYER_STRIDE;
        layer_norm_seq(x, w, lbase + L_LN1_G, lbase + L_LN1_B, xn);
        linear_seq(xn, w, lbase + L_WQ, lbase + L_BQ, D_MODEL, D_MODEL, q);
        linear_seq(xn, w, lbase + L_WK, lbase + L_BK, D_MODEL, D_MODEL, k);
        linear_seq(xn, w, lbase + L_WV, lbase + L_BV, D_MODEL, D_MODEL, v);
        attn_ent = attn_ent + run_mha(q, k, v, scores, ctx);
        add_residual_proj(x, ctx, w, lbase + L_WO, lbase + L_BO, D_MODEL);

        layer_norm_seq(x, w, lbase + L_LN2_G, lbase + L_LN2_B, xn);
        run_gelu_mlp(x, xn, w, lbase, ff);
    }

    double sum = 0.0;
    for (int d = 0; d < D_MODEL; d++) {
        sum = sum + x[d];
    }
    double mean = sum * (1.0 / (double)D_MODEL);
    double var_sum = 0.0;
    for (int d = 0; d < D_MODEL; d++) {
        double diff = x[d] - mean;
        var_sum = var_sum + diff * diff;
    }
    double inv_std = 1.0 / fast_sqrt(var_sum * (1.0 / (double)D_MODEL) + LN_EPS);
    double cls_sq = 0.0;
    for (int d = 0; d < D_MODEL; d++) {
        double val = ((x[d] - mean) * inv_std) * w[W_FINAL_LN_G + d] + w[W_FINAL_LN_B + d];
        cls_ln[d] = val;
        cls_sq = cls_sq + val * val;
    }

    double mx = NEG_INF;
    for (int c = 0; c < N_CLASSES; c++) {
        double z = w[W_HEAD_B + c] + dot_slice(w, W_HEAD_W + c * D_MODEL, cls_ln, 0, D_MODEL);
        logits[c] = z;
        if (z > mx) {
            mx = z;
        }
    }
    double denom = 0.0;
    for (int c = 0; c < N_CLASSES; c++) {
        double e = fast_exp(logits[c] - mx);
        probs[c] = e;
        denom = denom + e;
    }
    double inv_d = 1.0 / denom;
    int top1_c = 0;
    double top1_p = -1.0;
    double top2_p = -1.0;
    for (int c = 0; c < N_CLASSES; c++) {
        double p = probs[c] * inv_d;
        probs[c] = p;
        if (p > top1_p) {
            top2_p = top1_p;
            top1_p = p;
            top1_c = c;
        } else if (p > top2_p) {
            top2_p = p;
        }
    }

    st->class_hash = (st->class_hash * 131LL + (int64_t)top1_c + 7LL) & 2147483647LL;
    st->sum_top1_prob = st->sum_top1_prob + top1_p;
    st->sum_margin = st->sum_margin + (top1_p - top2_p);
    st->sum_attn_ent = st->sum_attn_ent + attn_ent;
    st->sum_cls_sq = st->sum_cls_sq + cls_sq;
    fnv64_range(&st->hh, &st->hl, cls_ln, 0, D_MODEL);
    fnv64_range(&st->hh, &st->hl, probs, 0, N_CLASSES);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < 48 || b > 57 || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(b - 48);
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

static int parse_scale(int argc, char **argv) {
    int scale = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            i += 1;
        } else if (i == 1) {
            scale = parse_pos_int(argv[i], 1);
        }
    }
    return scale;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_imgs = scale * IMGS_PER_SCALE;

    double *weights = init_weights();
    double *img = (double *)calloc((size_t)IMG_LEN, sizeof(double));
    double *patch_buf = (double *)calloc((size_t)PATCH_DIM, sizeof(double));
    double *x = (double *)calloc((size_t)X_LEN, sizeof(double));
    double *xn = (double *)calloc((size_t)X_LEN, sizeof(double));
    double *q = (double *)calloc((size_t)X_LEN, sizeof(double));
    double *k = (double *)calloc((size_t)X_LEN, sizeof(double));
    double *v = (double *)calloc((size_t)X_LEN, sizeof(double));
    double *scores = (double *)calloc((size_t)SEQ_LEN, sizeof(double));
    double *ctx = (double *)calloc((size_t)X_LEN, sizeof(double));
    double *ff = (double *)calloc((size_t)D_FF, sizeof(double));
    double *cls_ln = (double *)calloc((size_t)D_MODEL, sizeof(double));
    double *logits = (double *)calloc((size_t)N_CLASSES, sizeof(double));
    double *probs = (double *)calloc((size_t)N_CLASSES, sizeof(double));

    if (!weights || !img || !patch_buf || !x || !xn || !q || !k || !v || !scores || !ctx || !ff
        || !cls_ln || !logits || !probs) {
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    Stats st = { 17LL, 0.0, 0.0, 0.0, 0.0, 3421674724U, 2216829733U };
    for (int img_id = 0; img_id < total_imgs; img_id++) {
        run_image(weights, img_id, img, patch_buf, x, xn, q, k, v, scores, ctx, ff, cls_ln, logits, probs, &st);
    }

    printf(
        "ml_vit_patch_mha_gelu scale=%d imgs=%d layers=%d seq=%d d=%d heads=%d ff=%d classes=%d\n"
        "stats class_hash=%lld top1_e6=%lld margin_e6=%lld attn_ent_e6=%lld cls_sq_e6=%lld fnv64=%08x%08x\n",
        scale,
        total_imgs,
        N_LAYERS,
        SEQ_LEN,
        D_MODEL,
        N_HEADS,
        D_FF,
        N_CLASSES,
        (long long)st.class_hash,
        (long long)round_i64(st.sum_top1_prob * 1.0e6),
        (long long)round_i64(st.sum_margin * 1.0e6),
        (long long)round_i64(st.sum_attn_ent * 1.0e6),
        (long long)round_i64(st.sum_cls_sq * 1.0e6),
        st.hh,
        st.hl
    );

    free(probs);
    free(logits);
    free(cls_ln);
    free(ff);
    free(ctx);
    free(scores);
    free(v);
    free(k);
    free(q);
    free(xn);
    free(x);
    free(patch_buf);
    free(img);
    free(weights);
    return 0;
}
