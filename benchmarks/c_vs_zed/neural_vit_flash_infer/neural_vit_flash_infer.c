/* Vision Transformer (ViT) Forward Inference with Tiled FlashAttention Benchmark (C99 Reference).
 *
 * Workload: 2D Patch Embedding + Sinusoidal Positional Encoding + Multi-Head Tiled
 *           FlashAttention (online softmax) + Pre-LayerNorm + GELU MLP + Classification Head.
 * Config:   img=3x24x24, patch=4x4 (36 patches + 1 CLS = 37 tokens), D=32, H=4, Dh=8,
 *           MLP=64, L=2, classes=10, Br=8, Bc=8, images=16*scale.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    IMG_C = 3,
    IMG_H = 24,
    IMG_W = 24,
    IMG_SZ = IMG_C * IMG_H * IMG_W,
    PATCH_SZ = 4,
    GRID = 6,
    N_PATCHES = GRID * GRID,
    PATCH_DIM = IMG_C * PATCH_SZ * PATCH_SZ,
    SEQ_LEN = N_PATCHES + 1,
    D_MODEL = 32,
    N_HEADS = 4,
    HEAD_D = 8,
    TILE_BR = 8,
    TILE_BC = 8,
    N_TILES = (SEQ_LEN + TILE_BR - 1) / TILE_BR,
    MLP_DIM = 64,
    N_LAYERS = 2,
    N_CLASSES = 10,
    IMAGES_PER_SCALE = 16,

    W_PATCH = 0,
    W_BPATCH = 1536,
    W_CLS_TOK = 1568,
    W_LAYERS = 1600,
    L_LN1_G = 0,
    L_LN1_B = 32,
    L_WQKV = 64,
    L_BQKV = 3136,
    L_WO = 3232,
    L_BO = 4256,
    L_LN2_G = 4288,
    L_LN2_B = 4320,
    L_WFC1 = 4352,
    L_BFC1 = 6400,
    L_WFC2 = 6464,
    L_BFC2 = 8512,
    L_STRIDE = 8544,
    W_LNF_G = 18688,
    W_LNF_B = 18720,
    W_HEAD = 18752,
    W_BHEAD = 19072,
    W_TOTAL = 19082,

    WS_IMG = 0,
    WS_X = 1728,
    WS_XN = 2912,
    WS_Q = 4096,
    WS_K = 5280,
    WS_V = 6464,
    WS_AO = 7648,
    WS_MLP = 8832,
    WS_SC = 11200,
    WS_PV = 11208,
    WS_M = 11216,
    WS_L = 11224,
    WS_LOGITS = 11232,
    WS_TOTAL = 11242
};

static const double NEG_INF = -1.0e30;
static const double LN_EPS = 1.0e-5;
static const double PI = 3.14159265358979323846;
static const double TWO_PI = 6.28318530717958647692;
static const double HALF_PI = 1.57079632679489661923;
static const double LN_10000 = 9.21034037197618273607;
static const double SQRT_2_OVER_PI = 0.7978845608028654;
static const double GELU_COEFF = 0.044715;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fmax_d(double a, double b) {
    return (a > b) ? a : b;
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

static double fast_tanh(double x) {
    if (x >= 0.0) {
        double e = fast_exp(0.0 - 2.0 * x);
        return (1.0 - e) / (1.0 + e);
    }
    double e = fast_exp(2.0 * x);
    return (e - 1.0) / (e + 1.0);
}

static double gelu(double x) {
    double inner = SQRT_2_OVER_PI * (x + GELU_COEFF * x * x * x);
    return 0.5 * x * (1.0 + fast_tanh(inner));
}

static void fast_sincos(double angle, double *sv_out, double *cv_out) {
    int64_t q = round_i64(angle / TWO_PI);
    double r = angle - (double)q * TWO_PI;
    double u = r;
    double cs = 1.0;
    if (r > HALF_PI) {
        u = PI - r;
        cs = -1.0;
    } else if (r < 0.0 - HALF_PI) {
        u = (0.0 - PI) - r;
        cs = -1.0;
    }
    double u2 = u * u;
    double ps = 1.0 - u2 * (1.0 / 72.0) * (1.0 - u2 * (1.0 / 110.0));
    double pc = 1.0 - u2 * (1.0 / 56.0) * (1.0 - u2 * (1.0 / 90.0));
    *sv_out = u * (1.0 - u2 * (1.0 / 6.0) * (1.0 - u2 * (1.0 / 20.0) * (1.0 - u2 * (1.0 / 42.0) * ps)));
    *cv_out = cs * (1.0 - u2 * 0.5 * (1.0 - u2 * (1.0 / 12.0) * (1.0 - u2 * (1.0 / 30.0) * pc)));
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h = (h ^ ((uint64_t)((v >> (k * 8)) & 255U))) * FNV64_PRIME;
    }
    return h;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    uint32_t wlo = (uint32_t)(bits & 0xFFFFFFFFULL);
    uint32_t whi = (uint32_t)(bits >> 32);
    return fnv64_u32(fnv64_u32(h, wlo), whi);
}

static void init_weights(double *w) {
    int64_t s = 135792468;
    for (int i = 0; i < W_TOTAL; i++) {
        s = lcg_next(s);
        w[i] = (double)((s % 2001) - 1000) * 0.00018;
    }
    for (int l = 0; l < N_LAYERS; l++) {
        int base = W_LAYERS + l * L_STRIDE;
        for (int d = 0; d < D_MODEL; d++) {
            w[base + L_LN1_G + d] = 1.0;
            w[base + L_LN1_B + d] = 0.0;
            w[base + L_LN2_G + d] = 1.0;
            w[base + L_LN2_B + d] = 0.0;
        }
    }
    for (int d = 0; d < D_MODEL; d++) {
        w[W_LNF_G + d] = 1.0;
        w[W_LNF_B + d] = 0.0;
    }
}

static void init_pos_enc(double *pe) {
    for (int pos = 0; pos < SEQ_LEN; pos++) {
        for (int k = 0; k < D_MODEL / 2; k++) {
            double inv_freq = fast_exp((0.0 - (double)(2 * k) / (double)D_MODEL) * LN_10000);
            double sv = 0.0;
            double cv = 0.0;
            fast_sincos((double)pos * inv_freq, &sv, &cv);
            pe[pos * D_MODEL + 2 * k] = sv * 0.1;
            pe[pos * D_MODEL + 2 * k + 1] = cv * 0.1;
        }
    }
}

static void gen_image(double *ws, int img_idx) {
    int64_t s = 424242 + (int64_t)img_idx * 10007;
    double phase = (double)(img_idx % 7) * 0.35;
    for (int c = 0; c < IMG_C; c++) {
        for (int y = 0; y < IMG_H; y++) {
            for (int x = 0; x < IMG_W; x++) {
                s = lcg_next(s);
                double noise = (double)((s % 1001) - 500) * 0.001;
                double grad = ((double)y * 0.04 + (double)x * 0.03 + (double)c * 0.25 + phase) - 0.8;
                ws[WS_IMG + (c * IMG_H + y) * IMG_W + x] = grad + noise;
            }
        }
    }
}

static void patch_embed(double *ws, const double *w, const double *pe) {
    for (int d = 0; d < D_MODEL; d++) {
        ws[WS_X + d] = w[W_CLS_TOK + d] + pe[d];
    }
    for (int py = 0; py < GRID; py++) {
        for (int px = 0; px < GRID; px++) {
            int tok = 1 + py * GRID + px;
            int x_off = WS_X + tok * D_MODEL;
            int pe_off = tok * D_MODEL;
            for (int d = 0; d < D_MODEL; d++) {
                int w_off = W_PATCH + d * PATCH_DIM;
                double acc = w[W_BPATCH + d];
                int fi = 0;
                for (int c = 0; c < IMG_C; c++) {
                    for (int dy = 0; dy < PATCH_SZ; dy++) {
                        int row_off = WS_IMG + (c * IMG_H + py * PATCH_SZ + dy) * IMG_W + px * PATCH_SZ;
                        for (int dx = 0; dx < PATCH_SZ; dx++) {
                            acc = acc + ws[row_off + dx] * w[w_off + fi];
                            fi++;
                        }
                    }
                }
                ws[x_off + d] = acc + pe[pe_off + d];
            }
        }
    }
}

static void layernorm_row(double *ws, int dst_off, int src_off, const double *w, int g_off, int b_off) {
    double sum = 0.0;
    for (int d = 0; d < D_MODEL; d++) {
        sum = sum + ws[src_off + d];
    }
    double mean = sum / (double)D_MODEL;
    double vs = 0.0;
    for (int d = 0; d < D_MODEL; d++) {
        double diff = ws[src_off + d] - mean;
        vs = vs + diff * diff;
    }
    double inv_std = 1.0 / sqrt(vs / (double)D_MODEL + LN_EPS);
    for (int d = 0; d < D_MODEL; d++) {
        ws[dst_off + d] = (ws[src_off + d] - mean) * inv_std * w[g_off + d] + w[b_off + d];
    }
}

static void layernorm_all(double *ws, const double *w, int g_off, int b_off) {
    for (int t = 0; t < SEQ_LEN; t++) {
        layernorm_row(ws, WS_XN + t * D_MODEL, WS_X + t * D_MODEL, w, g_off, b_off);
    }
}

static void project_qkv(double *ws, const double *w, int lbase) {
    int w_off = lbase + L_WQKV;
    int b_off = lbase + L_BQKV;
    for (int t = 0; t < SEQ_LEN; t++) {
        int x_off = WS_XN + t * D_MODEL;
        for (int o = 0; o < D_MODEL * 3; o++) {
            double acc = w[b_off + o];
            int row = w_off + o * D_MODEL;
            for (int d = 0; d < D_MODEL; d++) {
                acc = acc + ws[x_off + d] * w[row + d];
            }
            if (o < D_MODEL) {
                ws[WS_Q + t * D_MODEL + o] = acc;
            } else if (o < D_MODEL * 2) {
                ws[WS_K + t * D_MODEL + (o - D_MODEL)] = acc;
            } else {
                ws[WS_V + t * D_MODEL + (o - D_MODEL * 2)] = acc;
            }
        }
    }
}

static void flash_attn_row(double *ws, int gi, int r, int k0, int bc_len, int h_off, double inv_sd) {
    double mt = NEG_INF;
    int q_off = WS_Q + gi * D_MODEL + h_off;
    for (int c = 0; c < bc_len; c++) {
        int k_off = WS_K + (k0 + c) * D_MODEL + h_off;
        double acc = 0.0;
        for (int d = 0; d < HEAD_D; d++) {
            acc = acc + ws[q_off + d] * ws[k_off + d];
        }
        double sc = acc * inv_sd;
        ws[WS_SC + c] = sc;
        mt = fmax_d(mt, sc);
    }
    double m_prev = ws[WS_M + r];
    double m_new = fmax_d(m_prev, mt);
    double alpha = (m_prev > NEG_INF * 0.5) ? fast_exp(m_prev - m_new) : 0.0;
    double rsum = 0.0;
    for (int c = 0; c < bc_len; c++) {
        double pv = fast_exp(ws[WS_SC + c] - m_new);
        ws[WS_PV + c] = pv;
        rsum = rsum + pv;
    }
    double l_new = alpha * ws[WS_L + r] + rsum;
    int o_off = WS_AO + gi * D_MODEL + h_off;
    for (int d = 0; d < HEAD_D; d++) {
        double acc = alpha * ws[o_off + d];
        for (int c = 0; c < bc_len; c++) {
            acc = acc + ws[WS_PV + c] * ws[WS_V + (k0 + c) * D_MODEL + h_off + d];
        }
        ws[o_off + d] = acc;
    }
    ws[WS_M + r] = m_new;
    ws[WS_L + r] = l_new;
}

static int flash_attn_all(double *ws, double inv_sd) {
    int tiles = 0;
    for (int hd = 0; hd < N_HEADS; hd++) {
        int h_off = hd * HEAD_D;
        for (int ti = 0; ti < N_TILES; ti++) {
            int q0 = ti * TILE_BR;
            int br_len = (q0 + TILE_BR <= SEQ_LEN) ? TILE_BR : (SEQ_LEN - q0);
            for (int r = 0; r < br_len; r++) {
                ws[WS_M + r] = NEG_INF;
                ws[WS_L + r] = 0.0;
                int o_off = WS_AO + (q0 + r) * D_MODEL + h_off;
                for (int d = 0; d < HEAD_D; d++) {
                    ws[o_off + d] = 0.0;
                }
            }
            for (int tj = 0; tj < N_TILES; tj++) {
                int k0 = tj * TILE_BC;
                int bc_len = (k0 + TILE_BC <= SEQ_LEN) ? TILE_BC : (SEQ_LEN - k0);
                for (int r = 0; r < br_len; r++) {
                    flash_attn_row(ws, q0 + r, r, k0, bc_len, h_off, inv_sd);
                }
                tiles++;
            }
            for (int r = 0; r < br_len; r++) {
                double inv_l = 1.0 / ws[WS_L + r];
                int o_off = WS_AO + (q0 + r) * D_MODEL + h_off;
                for (int d = 0; d < HEAD_D; d++) {
                    ws[o_off + d] = ws[o_off + d] * inv_l;
                }
            }
        }
    }
    return tiles;
}

static void proj_out_residual(double *ws, const double *w, int lbase) {
    int w_off = lbase + L_WO;
    int b_off = lbase + L_BO;
    for (int t = 0; t < SEQ_LEN; t++) {
        int a_off = WS_AO + t * D_MODEL;
        int x_off = WS_X + t * D_MODEL;
        for (int o = 0; o < D_MODEL; o++) {
            double acc = w[b_off + o];
            int row = w_off + o * D_MODEL;
            for (int d = 0; d < D_MODEL; d++) {
                acc = acc + ws[a_off + d] * w[row + d];
            }
            ws[x_off + o] = ws[x_off + o] + acc;
        }
    }
}

static void mlp_block_residual(double *ws, const double *w, int lbase) {
    int w1 = lbase + L_WFC1;
    int b1 = lbase + L_BFC1;
    int w2 = lbase + L_WFC2;
    int b2 = lbase + L_BFC2;
    for (int t = 0; t < SEQ_LEN; t++) {
        int x_off = WS_XN + t * D_MODEL;
        int h_off = WS_MLP + t * MLP_DIM;
        for (int h = 0; h < MLP_DIM; h++) {
            double acc = w[b1 + h];
            int row = w1 + h * D_MODEL;
            for (int d = 0; d < D_MODEL; d++) {
                acc = acc + ws[x_off + d] * w[row + d];
            }
            ws[h_off + h] = gelu(acc);
        }
    }
    for (int t = 0; t < SEQ_LEN; t++) {
        int h_off = WS_MLP + t * MLP_DIM;
        int x_off = WS_X + t * D_MODEL;
        for (int o = 0; o < D_MODEL; o++) {
            double acc = w[b2 + o];
            int row = w2 + o * MLP_DIM;
            for (int h = 0; h < MLP_DIM; h++) {
                acc = acc + ws[h_off + h] * w[row + h];
            }
            ws[x_off + o] = ws[x_off + o] + acc;
        }
    }
}

static void classify_head(double *ws, const double *w) {
    layernorm_row(ws, WS_XN, WS_X, w, W_LNF_G, W_LNF_B);
    for (int c = 0; c < N_CLASSES; c++) {
        double acc = w[W_BHEAD + c];
        int row = W_HEAD + c * D_MODEL;
        for (int d = 0; d < D_MODEL; d++) {
            acc = acc + ws[WS_XN + d] * w[row + d];
        }
        ws[WS_LOGITS + c] = acc;
    }
}

static void fmt_e6(char *buf, size_t n, double x) {
    int64_t v = round_i64(x * 1000000.0);
    const char *sg = (v < 0) ? "-" : "";
    int64_t av = (v < 0) ? (0 - v) : v;
    snprintf(buf, n, "%s%lld.%06lld", sg, (long long)(av / 1000000), (long long)(av % 1000000));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_imgs = IMAGES_PER_SCALE * scale;
    double *w = (double *)calloc((size_t)W_TOTAL, sizeof(double));
    double *pe = (double *)calloc((size_t)(SEQ_LEN * D_MODEL), sizeof(double));
    double *ws = (double *)calloc((size_t)WS_TOTAL, sizeof(double));
    if (!w || !pe || !ws) {
        free(w);
        free(pe);
        free(ws);
        return 1;
    }
    init_weights(w);
    init_pos_enc(pe);
    double inv_sd = 1.0 / sqrt((double)HEAD_D);
    uint64_t fnv = FNV64_OFFSET;
    double l2_sum = 0.0;
    double last_l2 = 0.0;
    int total_tiles = 0;
    int top1_sum = 0;
    for (int img = 0; img < n_imgs; img++) {
        gen_image(ws, img);
        patch_embed(ws, w, pe);
        for (int l = 0; l < N_LAYERS; l++) {
            int lbase = W_LAYERS + l * L_STRIDE;
            layernorm_all(ws, w, lbase + L_LN1_G, lbase + L_LN1_B);
            project_qkv(ws, w, lbase);
            total_tiles += flash_attn_all(ws, inv_sd);
            proj_out_residual(ws, w, lbase);
            layernorm_all(ws, w, lbase + L_LN2_G, lbase + L_LN2_B);
            mlp_block_residual(ws, w, lbase);
        }
        classify_head(ws, w);
        double sq = 0.0;
        int best_c = 0;
        double best_v = ws[WS_LOGITS];
        for (int c = 0; c < N_CLASSES; c++) {
            double lv = ws[WS_LOGITS + c];
            sq = sq + lv * lv;
            fnv = fnv64_f64(fnv, lv);
            if (lv > best_v) {
                best_v = lv;
                best_c = c;
            }
        }
        last_l2 = sqrt(sq);
        l2_sum = l2_sum + last_l2;
        top1_sum += best_c;
        fnv = fnv64_u32(fnv, (uint32_t)best_c);
    }
    int idx[N_CLASSES];
    for (int c = 0; c < N_CLASSES; c++) {
        idx[c] = c;
    }
    for (int i = 0; i < 3; i++) {
        int best = i;
        for (int j = i + 1; j < N_CLASSES; j++) {
            if (ws[WS_LOGITS + idx[j]] > ws[WS_LOGITS + idx[best]]) {
                best = j;
            }
        }
        int tmp = idx[i];
        idx[i] = idx[best];
        idx[best] = tmp;
    }
    char b0[32], b1[32], b2[32], bl[32], bs[32];
    fmt_e6(b0, sizeof(b0), ws[WS_LOGITS + idx[0]]);
    fmt_e6(b1, sizeof(b1), ws[WS_LOGITS + idx[1]]);
    fmt_e6(b2, sizeof(b2), ws[WS_LOGITS + idx[2]]);
    fmt_e6(bl, sizeof(bl), last_l2);
    fmt_e6(bs, sizeof(bs), l2_sum);
    printf("neural_vit_flash_infer scale=%d images=%d seq=%d d_model=%d heads=%d layers=%d tiles=%d\n",
           scale, n_imgs, SEQ_LEN, D_MODEL, N_HEADS, N_LAYERS, total_tiles);
    printf("top_logits top1=c%d:%s top2=c%d:%s top3=c%d:%s top1_sum=%d\n",
           idx[0], b0, idx[1], b1, idx[2], b2, top1_sum);
    printf("metrics l2_norm=%s l2_norm_sum=%s fnv64=%016llx\n",
           bl, bs, (unsigned long long)fnv);
    free(w);
    free(pe);
    free(ws);
    return 0;
}
