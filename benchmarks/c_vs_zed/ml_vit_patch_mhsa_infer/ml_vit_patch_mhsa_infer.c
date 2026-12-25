/* Vision Transformer (ViT) Patch Embedding + LayerNorm + MHSA + GELU MLP Inference (C99 Reference).
 *
 * Workload: 3-layer Pre-LN Vision Transformer (ViT-Micro) forward inference on deterministic 32x32x3
 *           RGB images with 4x4 non-overlapping patch extraction (64 patches + 1 [CLS] = 65 tokens),
 *           d_model=64, 4 attention heads (head_dim=16), GELU MLP (d_ff=192), final LayerNorm,
 *           and 10-class linear classification head + softmax.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (hardware sqrt + identical fast_exp).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    IMG_H = 32,
    IMG_W = 32,
    IMG_C = 3,
    IMG_SIZE = IMG_H * IMG_W * IMG_C,
    PATCH = 4,
    GRID_H = IMG_H / PATCH,
    GRID_W = IMG_W / PATCH,
    N_PATCHES = GRID_H * GRID_W,
    PATCH_DIM = PATCH * PATCH * IMG_C,
    SEQ_LEN = N_PATCHES + 1,
    D_MODEL = 64,
    N_HEADS = 4,
    HEAD_DIM = D_MODEL / N_HEADS,
    D_FF = 192,
    N_LAYERS = 3,
    N_CLASSES = 10,
    IMGS_PER_SCALE = 12,

    /* Weight flat arena offsets (W_SIZE = 133322) */
    W_PATCH_W = 0,
    W_PATCH_B = 3072,
    W_CLS_TOK = 3136,
    W_POS_EMB = 3200,
    W_LAYERS = 7360,
    L_LN1_G = 0,
    L_LN1_B = 64,
    L_WQ = 128,
    L_BQ = 4224,
    L_WK = 4288,
    L_BK = 8384,
    L_WV = 8448,
    L_BV = 12544,
    L_WO = 12608,
    L_BO = 16704,
    L_LN2_G = 16768,
    L_LN2_B = 16832,
    L_W1 = 16896,
    L_B1 = 29184,
    L_W2 = 29376,
    L_B2 = 41664,
    LAYER_STRIDE = 41728,
    W_FINAL_G = 132544,
    W_FINAL_B = 132608,
    W_HEAD_W = 132672,
    W_HEAD_B = 133312,
    W_SIZE = 133322,

    /* Scratchpad flat arena offsets (B_SIZE = 28421) */
    B_IMG = 0,
    B_PATCH = 3072,
    B_X = 3120,
    B_XN = 7280,
    B_Q = 11440,
    B_K = 15600,
    B_V = 19760,
    B_CTX = 23920,
    B_SCORES = 28080,
    B_FF = 28145,
    B_CLS_N = 28337,
    B_LOGITS = 28401,
    B_PROBS = 28411,
    B_SIZE = 28421
};

static const double LN_EPS = 1.0e-5;
static const double SQRT_2_OVER_PI = 0.7978845608028654;
static const double GELU_COEFF = 0.044715;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int64_t cls_sum;
    double sum_top_prob;
    double sum_cls_norm;
    double sum_logit_sum;
    uint64_t fnv;
} Stats;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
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
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 +
                r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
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

static double fast_tanh(double z) {
    if (z >= 18.0) {
        return 1.0;
    }
    if (z <= -18.0) {
        return -1.0;
    }
    if (z >= 0.0) {
        double e = fast_exp(-2.0 * z);
        return (1.0 - e) / (1.0 + e);
    }
    double e = fast_exp(2.0 * z);
    return (e - 1.0) / (e + 1.0);
}

static double gelu(double x) {
    double inner = SQRT_2_OVER_PI * (x + GELU_COEFF * x * x * x);
    return 0.5 * x * (1.0 + fast_tanh(inner));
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
    int64_t s = 246813579LL;
    for (int i = 0; i < W_SIZE; i++) {
        s = lcg_next(s);
        w[i] = (double)((s % 2001LL) - 1000LL) * 0.00022;
    }
    for (int l = 0; l < N_LAYERS; l++) {
        int lb = W_LAYERS + l * LAYER_STRIDE;
        for (int i = 0; i < D_MODEL; i++) {
            s = lcg_next(s);
            w[lb + L_LN1_G + i] = 1.0 + (double)((s % 201LL) - 100LL) * 0.0005;
            s = lcg_next(s);
            w[lb + L_LN1_B + i] = (double)((s % 201LL) - 100LL) * 0.0003;
            s = lcg_next(s);
            w[lb + L_LN2_G + i] = 1.0 + (double)((s % 201LL) - 100LL) * 0.0005;
            s = lcg_next(s);
            w[lb + L_LN2_B + i] = (double)((s % 201LL) - 100LL) * 0.0003;
        }
    }
    for (int i = 0; i < D_MODEL; i++) {
        s = lcg_next(s);
        w[W_FINAL_G + i] = 1.0 + (double)((s % 201LL) - 100LL) * 0.0005;
        s = lcg_next(s);
        w[W_FINAL_B + i] = (double)((s % 201LL) - 100LL) * 0.0003;
    }
}

static void generate_image(double *buf, int img_idx) {
    int64_t s = 918273645LL + (int64_t)img_idx * 104729LL;
    double cx = (double)((img_idx * 7 + 5) % IMG_W);
    double cy = (double)((img_idx * 11 + 9) % IMG_H);
    for (int y = 0; y < IMG_H; y++) {
        double dy = ((double)y - cy) * 0.0625;
        for (int x = 0; x < IMG_W; x++) {
            double dx = ((double)x - cx) * 0.0625;
            double rad = 1.0 / (1.0 + dx * dx + dy * dy);
            int base = B_IMG + (y * IMG_W + x) * IMG_C;
            for (int c = 0; c < IMG_C; c++) {
                s = lcg_next(s);
                double noise = (double)((s % 1001LL) - 500LL) * 0.0008;
                double grad = ((double)((x + y * (c + 1) + img_idx * 3) & 31) - 15.5) * 0.03125;
                buf[base + c] = rad * (0.6 + 0.2 * (double)c) + grad + noise;
            }
        }
    }
}

static void patch_embed(const double *w, double *buf) {
    /* Token 0: [CLS] token + pos_embed[0] */
    for (int d = 0; d < D_MODEL; d++) {
        buf[B_X + d] = w[W_CLS_TOK + d] + w[W_POS_EMB + d];
    }
    /* Tokens 1..64: 8x8 patches of 4x4x3 projected via W_patch + b_patch + pos_embed */
    for (int py = 0; py < GRID_H; py++) {
        for (int px = 0; px < GRID_W; px++) {
            int p_idx = 0;
            for (int dy = 0; dy < PATCH; dy++) {
                int y = py * PATCH + dy;
                for (int dx = 0; dx < PATCH; dx++) {
                    int x = px * PATCH + dx;
                    int pix = B_IMG + (y * IMG_W + x) * IMG_C;
                    for (int c = 0; c < IMG_C; c++) {
                        buf[B_PATCH + p_idx] = buf[pix + c];
                        p_idx++;
                    }
                }
            }
            int tok = 1 + py * GRID_W + px;
            int out_off = B_X + tok * D_MODEL;
            int pos_off = W_POS_EMB + tok * D_MODEL;
            for (int d = 0; d < D_MODEL; d++) {
                int w_off = W_PATCH_W + d * PATCH_DIM;
                double acc = w[W_PATCH_B + d];
                for (int k = 0; k < PATCH_DIM; k++) {
                    acc = acc + w[w_off + k] * buf[B_PATCH + k];
                }
                buf[out_off + d] = acc + w[pos_off + d];
            }
        }
    }
}

static void layernorm_vec(const double *w, double *buf, int src_off, int dst_off, int g_off,
                          int b_off) {
    double sum = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        sum = sum + buf[src_off + i];
    }
    double mean = sum / (double)D_MODEL;
    double var_sum = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        double diff = buf[src_off + i] - mean;
        var_sum = var_sum + diff * diff;
    }
    double inv_std = 1.0 / sqrt(var_sum / (double)D_MODEL + LN_EPS);
    for (int i = 0; i < D_MODEL; i++) {
        buf[dst_off + i] = w[g_off + i] * ((buf[src_off + i] - mean) * inv_std) + w[b_off + i];
    }
}

static void layernorm_seq(const double *w, double *buf, int g_off, int b_off) {
    for (int t = 0; t < SEQ_LEN; t++) {
        layernorm_vec(w, buf, B_X + t * D_MODEL, B_XN + t * D_MODEL, g_off, b_off);
    }
}

static void linear_seq_d(const double *w, double *buf, int src_base, int dst_base, int w_base,
                         int b_base) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int x_off = src_base + t * D_MODEL;
        int y_off = dst_base + t * D_MODEL;
        for (int o = 0; o < D_MODEL; o++) {
            int row = w_base + o * D_MODEL;
            double acc = w[b_base + o];
            for (int k = 0; k < D_MODEL; k++) {
                acc = acc + w[row + k] * buf[x_off + k];
            }
            buf[y_off + o] = acc;
        }
    }
}

static void mhsa_block(const double *w, double *buf, int lb, double inv_sd) {
    layernorm_seq(w, buf, lb + L_LN1_G, lb + L_LN1_B);
    linear_seq_d(w, buf, B_XN, B_Q, lb + L_WQ, lb + L_BQ);
    linear_seq_d(w, buf, B_XN, B_K, lb + L_WK, lb + L_BK);
    linear_seq_d(w, buf, B_XN, B_V, lb + L_WV, lb + L_BV);
    for (int h = 0; h < N_HEADS; h++) {
        int h_off = h * HEAD_DIM;
        for (int qi = 0; qi < SEQ_LEN; qi++) {
            int q_off = B_Q + qi * D_MODEL + h_off;
            double max_s = -1.0e30;
            for (int ki = 0; ki < SEQ_LEN; ki++) {
                int k_off = B_K + ki * D_MODEL + h_off;
                double dot = 0.0;
                for (int j = 0; j < HEAD_DIM; j++) {
                    dot = dot + buf[q_off + j] * buf[k_off + j];
                }
                double sc = dot * inv_sd;
                buf[B_SCORES + ki] = sc;
                if (sc > max_s) {
                    max_s = sc;
                }
            }
            double sum_e = 0.0;
            for (int ki = 0; ki < SEQ_LEN; ki++) {
                double ex = fast_exp(buf[B_SCORES + ki] - max_s);
                buf[B_SCORES + ki] = ex;
                sum_e = sum_e + ex;
            }
            double inv_e = 1.0 / sum_e;
            int c_off = B_CTX + qi * D_MODEL + h_off;
            for (int j = 0; j < HEAD_DIM; j++) {
                double acc = 0.0;
                for (int ki = 0; ki < SEQ_LEN; ki++) {
                    double p = buf[B_SCORES + ki] * inv_e;
                    acc = acc + p * buf[B_V + ki * D_MODEL + h_off + j];
                }
                buf[c_off + j] = acc;
            }
        }
    }
    /* Output projection + residual */
    for (int t = 0; t < SEQ_LEN; t++) {
        int c_off = B_CTX + t * D_MODEL;
        int x_off = B_X + t * D_MODEL;
        for (int o = 0; o < D_MODEL; o++) {
            int row = lb + L_WO + o * D_MODEL;
            double acc = w[lb + L_BO + o];
            for (int k = 0; k < D_MODEL; k++) {
                acc = acc + w[row + k] * buf[c_off + k];
            }
            buf[x_off + o] = buf[x_off + o] + acc;
        }
    }
}

static void mlp_block(const double *w, double *buf, int lb) {
    layernorm_seq(w, buf, lb + L_LN2_G, lb + L_LN2_B);
    for (int t = 0; t < SEQ_LEN; t++) {
        int xn_off = B_XN + t * D_MODEL;
        int x_off = B_X + t * D_MODEL;
        for (int m = 0; m < D_FF; m++) {
            int row = lb + L_W1 + m * D_MODEL;
            double acc = w[lb + L_B1 + m];
            for (int k = 0; k < D_MODEL; k++) {
                acc = acc + w[row + k] * buf[xn_off + k];
            }
            buf[B_FF + m] = gelu(acc);
        }
        for (int o = 0; o < D_MODEL; o++) {
            int row = lb + L_W2 + o * D_FF;
            double acc = w[lb + L_B2 + o];
            for (int m = 0; m < D_FF; m++) {
                acc = acc + w[row + m] * buf[B_FF + m];
            }
            buf[x_off + o] = buf[x_off + o] + acc;
        }
    }
}

static void run_image(const double *w, double *buf, int img_idx, double inv_sd, Stats *st) {
    generate_image(buf, img_idx);
    patch_embed(w, buf);
    for (int l = 0; l < N_LAYERS; l++) {
        int lb = W_LAYERS + l * LAYER_STRIDE;
        mhsa_block(w, buf, lb, inv_sd);
        mlp_block(w, buf, lb);
    }
    layernorm_vec(w, buf, B_X, B_CLS_N, W_FINAL_G, W_FINAL_B);
    double max_l = -1.0e30;
    int pred = 0;
    double lsum = 0.0;
    for (int c = 0; c < N_CLASSES; c++) {
        int row = W_HEAD_W + c * D_MODEL;
        double acc = w[W_HEAD_B + c];
        for (int k = 0; k < D_MODEL; k++) {
            acc = acc + w[row + k] * buf[B_CLS_N + k];
        }
        buf[B_LOGITS + c] = acc;
        lsum = lsum + acc;
        if (c == 0 || acc > max_l) {
            max_l = acc;
            pred = c;
        }
    }
    double sum_e = 0.0;
    for (int c = 0; c < N_CLASSES; c++) {
        double ex = fast_exp(buf[B_LOGITS + c] - max_l);
        buf[B_PROBS + c] = ex;
        sum_e = sum_e + ex;
    }
    double inv_e = 1.0 / sum_e;
    for (int c = 0; c < N_CLASSES; c++) {
        buf[B_PROBS + c] = buf[B_PROBS + c] * inv_e;
    }
    st->cls_sum += pred;
    st->sum_top_prob += buf[B_PROBS + pred];
    st->sum_cls_norm += l2_norm(buf, B_CLS_N, D_MODEL);
    st->sum_logit_sum += lsum;
    st->fnv = fnv64_u64(st->fnv, (uint64_t)pred);
    st->fnv = fnv64_range(st->fnv, buf, B_LOGITS, N_CLASSES);
    st->fnv = fnv64_range(st->fnv, buf, B_PROBS, N_CLASSES);
    st->fnv = fnv64_range(st->fnv, buf, B_CLS_N, D_MODEL);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_imgs = IMGS_PER_SCALE * scale;
    double inv_sd = 1.0 / sqrt((double)HEAD_DIM);
    double *w = (double *)calloc((size_t)W_SIZE, sizeof(double));
    double *buf = (double *)calloc((size_t)B_SIZE, sizeof(double));
    if (!w || !buf) {
        free(w);
        free(buf);
        return 1;
    }
    init_weights(w);
    Stats st = {0, 0.0, 0.0, 0.0, FNV64_OFFSET};
    for (int i = 0; i < n_imgs; i++) {
        run_image(w, buf, i, inv_sd, &st);
    }
    printf("ml_vit_patch_mhsa_infer scale=%d imgs=%d layers=%d tokens=%d d=%d heads=%d ff=%d "
           "classes=%d\n",
           scale, n_imgs, N_LAYERS, SEQ_LEN, D_MODEL, N_HEADS, D_FF, N_CLASSES);
    printf("stats cls_sum=%lld top_prob_e6=%lld cls_norm_e6=%lld logit_sum_e6=%lld fnv64=%016llx\n",
           (long long)st.cls_sum, (long long)round_i64(st.sum_top_prob * 1.0e6),
           (long long)round_i64(st.sum_cls_norm * 1.0e6),
           (long long)round_i64(st.sum_logit_sum * 1.0e6), (unsigned long long)st.fnv);
    free(w);
    free(buf);
    return 0;
}
