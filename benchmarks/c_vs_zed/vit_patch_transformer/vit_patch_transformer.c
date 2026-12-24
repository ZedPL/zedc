/*
 * Vision Transformer (ViT) 2D Patch Embedding + Sinusoidal PE + Multi-Head Self-Attention
 * + LayerNorm + GELU MLP Forward & Backward Training Step Benchmark (ISO C99 Reference).
 *
 * Architecture:
 *   Image(C=3, H=8, W=8) -> 2D Patchify(P=4 => 2x2=4 patches, P_DIM=48) -> Linear Embed(48->16)
 *   + Learnable [CLS] Token (S=5 tokens) + 2D Sinusoidal Positional Encoding
 *   -> Pre-LN Transformer Encoder Block:
 *        LN1 -> Multi-Head Self-Attention (H=2, D_H=8) -> Residual
 *        LN2 -> GELU MLP (16->32->16) -> Residual
 *   -> Final LN on [CLS] -> Linear Classifier (16->4) -> Softmax Cross-Entropy Loss.
 *
 * Exact analytical backpropagation, global L2 gradient norm clipping (max_norm=0.5),
 * and Adam optimizer (lr=0.01, beta1=0.9, beta2=0.999, eps=1e-8).
 * Pure IEEE-754 polynomial exp/log/sin/cos/tanh + hardware sqrt for bit-exact parity with Pure-Zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int BATCH_SIZE = 4;
static const int IMG_C = 3;
static const int IMG_H = 8;
static const int IMG_W = 8;
static const int PATCH_P = 4;
static const int GRID_H = 2;
static const int GRID_W = 2;
static const int N_PATCH = 4;
static const int P_DIM = 48;
static const int SEQ_LEN = 5;
static const int D_MODEL = 16;
static const int N_HEADS = 2;
static const int D_HEAD = 8;
static const int D_FF = 32;
static const int N_CLASSES = 4;

static const int OFF_WPATCH = 0;
static const int OFF_BPATCH = 768;
static const int OFF_CLS = 784;
static const int OFF_LN1_G = 800;
static const int OFF_LN1_B = 816;
static const int OFF_WQ = 832;
static const int OFF_WK = 1088;
static const int OFF_WV = 1344;
static const int OFF_WO = 1600;
static const int OFF_LN2_G = 1856;
static const int OFF_LN2_B = 1872;
static const int OFF_W1 = 1888;
static const int OFF_B1 = 2400;
static const int OFF_W2 = 2432;
static const int OFF_B2 = 2944;
static const int OFF_LNF_G = 2960;
static const int OFF_LNF_B = 2976;
static const int OFF_WHEAD = 2992;
static const int OFF_BHEAD = 3056;
static const int N_PARAMS = 3060;

static const int WS_PATCH = 0;
static const int WS_X0 = 192;
static const int WS_LN1 = 272;
static const int WS_LN1_STAT = 352;
static const int WS_Q = 362;
static const int WS_K = 442;
static const int WS_V = 522;
static const int WS_ATTN = 602;
static const int WS_CTX = 652;
static const int WS_X1 = 732;
static const int WS_LN2 = 812;
static const int WS_LN2_STAT = 892;
static const int WS_HPRE = 902;
static const int WS_HACT = 1062;
static const int WS_X2 = 1222;
static const int WS_LNF = 1302;
static const int WS_LNF_STAT = 1318;
static const int WS_DLOGITS = 1320;
static const int WS_DX = 1324;
static const int WS_D2 = 1404;
static const int WS_DH = 1484;
static const int WS_DQ = 1644;
static const int WS_DK = 1724;
static const int WS_DV = 1804;
static const int WS_DATTN = 1884;
static const int WS_SZ = 1952;

static const double LN2 = 0.693147180559945309417232121458176568;
static const double INV_LN2 = 1.442695040888963407359924681001892137;
static const double SQRT_2_OVER_PI = 0.797884560802865355879892119868763736;
static const double GELU_C = 0.044715;
static const double LN_EPS = 1.0e-5;
static const double LR = 0.01;
static const double BETA1 = 0.9;
static const double BETA2 = 0.999;
static const double ADAM_EPS = 1.0e-8;
static const double MAX_GRAD_NORM = 0.5;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double *imgs;
    int *labels;
    double *pe;
} VitDataset;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v & 0xFFu);
    h = fnv64_byte(h, (v >> 8) & 0xFFu);
    h = fnv64_byte(h, (v >> 16) & 0xFFu);
    h = fnv64_byte(h, (v >> 24) & 0xFFu);
    return h;
}

static inline uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        union {
            double d;
            uint64_t u;
        } cvt;
        cvt.d = x;
        bits = cvt.u;
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
}

static uint64_t fnv64_arr(const double *a, int len) {
    uint64_t h = FNV64_OFFSET;
    for (int i = 0; i < len; i++) {
        h = fnv64_f64(h, a[i]);
    }
    return h;
}

static inline int64_t quant_round(double x, double sc) {
    double v = x * sc;
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static inline int lcg_next(int s) {
    return (int)(((int64_t)(s & 0x7FFFFFFF) * 1103515245LL + 12345LL) & 0x7FFFFFFFLL);
}

static double poly_exp(double x) {
    if (x < -40.0) {
        return 0.0;
    }
    double sc = x * INV_LN2;
    int k = (int)(sc >= 0.0 ? (sc + 0.5) : (sc - 0.5));
    double r = x - (double)k * LN2;
    double p3 = 1.0 + r * (1.0 / 6.0) * (1.0 + r * (1.0 / 7.0) * (1.0 + r * (1.0 / 8.0) * (1.0 + r * (1.0 / 9.0))));
    double p6 = 1.0 + r * (1.0 / 3.0) * (1.0 + r * (1.0 / 4.0) * (1.0 + r * (1.0 / 5.0) * p3));
    double p8 = 1.0 + r * (1.0 + r * 0.5 * p6);
    int n = (k < 0) ? -k : k;
    double f = (k < 0) ? 0.5 : 2.0;
    double p = p8;
    for (int i = 0; i < n; i++) {
        p = p * f;
    }
    return p;
}

static double poly_log(double x) {
    double m = x;
    int k = 0;
    while (m > 1.4142135623730951) {
        m = m * 0.5;
        k = k + 1;
    }
    while (m < 0.7071067811865476) {
        m = m * 2.0;
        k = k - 1;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double p = 1.0 / 9.0 + t2 * (1.0 / 11.0);
    double q = 1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * p);
    double r = 1.0 + t2 * (1.0 / 3.0 + t2 * q);
    return 2.0 * t * r + (double)k * LN2;
}

static double poly_sin(double r) {
    double x2 = r * r;
    double p = 1.0 - x2 * (1.0 / 72.0) * (1.0 - x2 * (1.0 / 110.0));
    double q = 1.0 - x2 * (1.0 / 20.0) * (1.0 - x2 * (1.0 / 42.0) * p);
    return r * (1.0 - x2 * (1.0 / 6.0) * q);
}

static double poly_cos(double r) {
    double x2 = r * r;
    double p = 1.0 - x2 * (1.0 / 56.0) * (1.0 - x2 * (1.0 / 90.0));
    double q = 1.0 - x2 * (1.0 / 12.0) * (1.0 - x2 * (1.0 / 30.0) * p);
    return 1.0 - x2 * 0.5 * q;
}

static double tanh_f64(double x) {
    if (x >= 0.0) {
        double e = poly_exp(0.0 - 2.0 * x);
        return (1.0 - e) / (1.0 + e);
    }
    double e = poly_exp(2.0 * x);
    return (e - 1.0) / (e + 1.0);
}

static double gelu_val(double x) {
    double u = SQRT_2_OVER_PI * (x + GELU_C * x * x * x);
    return 0.5 * x * (1.0 + tanh_f64(u));
}

static double gelu_grad(double x) {
    double x2 = x * x;
    double u = SQRT_2_OVER_PI * (x + GELU_C * x * x2);
    double t = tanh_f64(u);
    double sech2 = 1.0 - t * t;
    double du = SQRT_2_OVER_PI * (1.0 + 3.0 * GELU_C * x2);
    return 0.5 * (1.0 + t) + 0.5 * x * sech2 * du;
}

static VitDataset build_dataset(void) {
    VitDataset ds;
    int img_sz = IMG_C * IMG_H * IMG_W;
    ds.imgs = (double *)malloc((size_t)(BATCH_SIZE * img_sz) * sizeof(double));
    ds.labels = (int *)malloc((size_t)BATCH_SIZE * sizeof(int));
    ds.pe = (double *)malloc((size_t)(SEQ_LEN * D_MODEL) * sizeof(double));
    for (int b = 0; b < BATCH_SIZE; b++) {
        ds.labels[b] = b % N_CLASSES;
        for (int c = 0; c < IMG_C; c++) {
            for (int y = 0; y < IMG_H; y++) {
                for (int x = 0; x < IMG_W; x++) {
                    int idx = b * img_sz + (c * IMG_H + y) * IMG_W + x;
                    double fy = (double)(y - 3) * 0.22;
                    double fx = (double)(x - 3) * 0.22;
                    double v = 0.0;
                    if (b == 0) {
                        v = (c == 0 ? 0.8 : -0.3) * fy + 0.25 * fx;
                    } else if (b == 1) {
                        v = (c == 1 ? 0.8 : -0.25) * fx - 0.30 * fy;
                    } else if (b == 2) {
                        v = ((y < 4 && x < 4) || (y >= 4 && x >= 4) ? 0.65 : -0.65) + 0.15 * (double)c;
                    } else {
                        v = (c == 2 ? 0.75 : -0.20) * (fx * fy) + 0.20 * (double)(y - x) * 0.15;
                    }
                    ds.imgs[idx] = v;
                }
            }
        }
    }
    for (int i = 0; i < SEQ_LEN * D_MODEL; i++) {
        ds.pe[i] = 0.0;
    }
    double freqs[4] = {1.0, 0.31622776601683794, 0.1, 0.03162277660168379};
    for (int py = 0; py < GRID_H; py++) {
        for (int px = 0; px < GRID_W; px++) {
            int tok = 1 + py * GRID_W + px;
            for (int k = 0; k < 4; k++) {
                double ay = (double)(py + 1) * freqs[k];
                double ax = (double)(px + 1) * freqs[k];
                ds.pe[tok * D_MODEL + k * 2] = poly_sin(ay);
                ds.pe[tok * D_MODEL + k * 2 + 1] = poly_cos(ay);
                ds.pe[tok * D_MODEL + 8 + k * 2] = poly_sin(ax);
                ds.pe[tok * D_MODEL + 8 + k * 2 + 1] = poly_cos(ax);
            }
        }
    }
    return ds;
}

static int fill_rand(double *p, int off, int count, double scale, int seed) {
    for (int i = 0; i < count; i++) {
        seed = lcg_next(seed);
        p[off + i] = ((double)(seed & 65535) / 32768.0 - 1.0) * scale;
    }
    return seed;
}

static void init_params(double *p) {
    for (int i = 0; i < N_PARAMS; i++) {
        p[i] = 0.0;
    }
    for (int d = 0; d < D_MODEL; d++) {
        p[OFF_LN1_G + d] = 1.0;
        p[OFF_LN2_G + d] = 1.0;
        p[OFF_LNF_G + d] = 1.0;
    }
    int s = 246813;
    s = fill_rand(p, OFF_WPATCH, D_MODEL * P_DIM, 0.14, s);
    s = fill_rand(p, OFF_CLS, D_MODEL, 0.10, s);
    s = fill_rand(p, OFF_WQ, D_MODEL * D_MODEL, 0.20, s);
    s = fill_rand(p, OFF_WK, D_MODEL * D_MODEL, 0.20, s);
    s = fill_rand(p, OFF_WV, D_MODEL * D_MODEL, 0.20, s);
    s = fill_rand(p, OFF_WO, D_MODEL * D_MODEL, 0.20, s);
    s = fill_rand(p, OFF_W1, D_FF * D_MODEL, 0.18, s);
    s = fill_rand(p, OFF_W2, D_MODEL * D_FF, 0.18, s);
    (void)fill_rand(p, OFF_WHEAD, N_CLASSES * D_MODEL, 0.22, s);
}

static void mat_fwd(double *ws, int x_off, int out_off, const double *p, int w_off, int b_off,
                    int n_tok, int d_in, int d_out) {
    for (int t = 0; t < n_tok; t++) {
        for (int o = 0; o < d_out; o++) {
            double acc = (b_off >= 0) ? p[b_off + o] : 0.0;
            int wr = w_off + o * d_in;
            int xr = x_off + t * d_in;
            for (int i = 0; i < d_in; i++) {
                acc = acc + p[wr + i] * ws[xr + i];
            }
            ws[out_off + t * d_out + o] = acc;
        }
    }
}

static void mat_bwd(double *ws, double *g, int x_off, int dy_off, int dx_off, const double *p,
                    int w_off, int b_off, int n_tok, int d_in, int d_out, int accum_dx) {
    if (dx_off >= 0 && accum_dx == 0) {
        for (int i = 0; i < n_tok * d_in; i++) {
            ws[dx_off + i] = 0.0;
        }
    }
    for (int t = 0; t < n_tok; t++) {
        int xr = x_off + t * d_in;
        int dxr = dx_off + t * d_in;
        for (int o = 0; o < d_out; o++) {
            double dy = ws[dy_off + t * d_out + o];
            if (b_off >= 0) {
                g[b_off + o] = g[b_off + o] + dy;
            }
            int wr = w_off + o * d_in;
            for (int i = 0; i < d_in; i++) {
                g[wr + i] = g[wr + i] + dy * ws[xr + i];
                if (dx_off >= 0) {
                    ws[dxr + i] = ws[dxr + i] + p[wr + i] * dy;
                }
            }
        }
    }
}

static void ln_fwd(double *ws, int x_off, int out_off, int stat_off, const double *p, int g_off,
                   int b_off, int n_tok) {
    for (int t = 0; t < n_tok; t++) {
        int xr = x_off + t * D_MODEL;
        int orow = out_off + t * D_MODEL;
        double sum = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            sum = sum + ws[xr + d];
        }
        double mean = sum / (double)D_MODEL;
        double vsum = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double diff = ws[xr + d] - mean;
            vsum = vsum + diff * diff;
        }
        double inv_std = 1.0 / sqrt(vsum / (double)D_MODEL + LN_EPS);
        ws[stat_off + t * 2] = mean;
        ws[stat_off + t * 2 + 1] = inv_std;
        for (int d = 0; d < D_MODEL; d++) {
            double xhat = (ws[xr + d] - mean) * inv_std;
            ws[orow + d] = xhat * p[g_off + d] + p[b_off + d];
        }
    }
}

static void ln_bwd(double *ws, double *g, int x_off, int dy_off, int dx_off, int stat_off,
                   const double *p, int g_off, int b_off, int n_tok, int accum_dx) {
    for (int t = 0; t < n_tok; t++) {
        int xr = x_off + t * D_MODEL;
        int dyr = dy_off + t * D_MODEL;
        int dxr = dx_off + t * D_MODEL;
        double mean = ws[stat_off + t * 2];
        double inv_std = ws[stat_off + t * 2 + 1];
        double sum1 = 0.0;
        double sum2 = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double xhat = (ws[xr + d] - mean) * inv_std;
            double dy = ws[dyr + d];
            g[b_off + d] = g[b_off + d] + dy;
            g[g_off + d] = g[g_off + d] + dy * xhat;
            double dxhat = dy * p[g_off + d];
            sum1 = sum1 + dxhat;
            sum2 = sum2 + dxhat * xhat;
        }
        double sc = inv_std / (double)D_MODEL;
        for (int d = 0; d < D_MODEL; d++) {
            double xhat = (ws[xr + d] - mean) * inv_std;
            double dxhat = ws[dyr + d] * p[g_off + d];
            double dxv = sc * ((double)D_MODEL * dxhat - sum1 - xhat * sum2);
            ws[dxr + d] = (accum_dx != 0) ? (ws[dxr + d] + dxv) : dxv;
        }
    }
}

static void extract_patches_and_embed(const VitDataset *ds, int b, const double *p, double *ws) {
    int img_base = b * IMG_C * IMG_H * IMG_W;
    for (int py = 0; py < GRID_H; py++) {
        for (int px = 0; px < GRID_W; px++) {
            int p_off = WS_PATCH + (py * GRID_W + px) * P_DIM;
            int k = 0;
            for (int c = 0; c < IMG_C; c++) {
                for (int dy = 0; dy < PATCH_P; dy++) {
                    for (int dx = 0; dx < PATCH_P; dx++) {
                        int iy = py * PATCH_P + dy;
                        int ix = px * PATCH_P + dx;
                        ws[p_off + k] = ds->imgs[img_base + (c * IMG_H + iy) * IMG_W + ix];
                        k = k + 1;
                    }
                }
            }
        }
    }
    for (int d = 0; d < D_MODEL; d++) {
        ws[WS_X0 + d] = p[OFF_CLS + d] + ds->pe[d];
    }
    mat_fwd(ws, WS_PATCH, WS_X0 + D_MODEL, p, OFF_WPATCH, OFF_BPATCH, N_PATCH, P_DIM, D_MODEL);
    for (int t = 1; t < SEQ_LEN; t++) {
        for (int d = 0; d < D_MODEL; d++) {
            int idx = t * D_MODEL + d;
            ws[WS_X0 + idx] = ws[WS_X0 + idx] + ds->pe[idx];
        }
    }
}

static void mhsa_fwd(const double *p, double *ws) {
    mat_fwd(ws, WS_LN1, WS_Q, p, OFF_WQ, -1, SEQ_LEN, D_MODEL, D_MODEL);
    mat_fwd(ws, WS_LN1, WS_K, p, OFF_WK, -1, SEQ_LEN, D_MODEL, D_MODEL);
    mat_fwd(ws, WS_LN1, WS_V, p, OFF_WV, -1, SEQ_LEN, D_MODEL, D_MODEL);
    double scale_a = 1.0 / sqrt((double)D_HEAD);
    for (int h = 0; h < N_HEADS; h++) {
        int base = h * D_HEAD;
        for (int i = 0; i < SEQ_LEN; i++) {
            int arow = WS_ATTN + (h * SEQ_LEN + i) * SEQ_LEN;
            double max_s = -1.0e30;
            for (int j = 0; j < SEQ_LEN; j++) {
                double dot = 0.0;
                for (int u = 0; u < D_HEAD; u++) {
                    dot = dot + ws[WS_Q + i * D_MODEL + base + u] * ws[WS_K + j * D_MODEL + base + u];
                }
                double sc = dot * scale_a;
                ws[arow + j] = sc;
                if (sc > max_s) {
                    max_s = sc;
                }
            }
            double esum = 0.0;
            for (int j = 0; j < SEQ_LEN; j++) {
                double ev = poly_exp(ws[arow + j] - max_s);
                ws[arow + j] = ev;
                esum = esum + ev;
            }
            double inv_e = 1.0 / esum;
            for (int j = 0; j < SEQ_LEN; j++) {
                ws[arow + j] = ws[arow + j] * inv_e;
            }
            for (int u = 0; u < D_HEAD; u++) {
                double acc = 0.0;
                for (int j = 0; j < SEQ_LEN; j++) {
                    acc = acc + ws[arow + j] * ws[WS_V + j * D_MODEL + base + u];
                }
                ws[WS_CTX + i * D_MODEL + base + u] = acc;
            }
        }
    }
    mat_fwd(ws, WS_CTX, WS_X1, p, OFF_WO, -1, SEQ_LEN, D_MODEL, D_MODEL);
    for (int i = 0; i < SEQ_LEN * D_MODEL; i++) {
        ws[WS_X1 + i] = ws[WS_X1 + i] + ws[WS_X0 + i];
    }
}

static void mhsa_bwd(const double *p, double *ws, double *g) {
    mat_bwd(ws, g, WS_CTX, WS_DX, WS_D2, p, OFF_WO, -1, SEQ_LEN, D_MODEL, D_MODEL, 0);
    for (int i = 0; i < SEQ_LEN * D_MODEL; i++) {
        ws[WS_DQ + i] = 0.0;
        ws[WS_DK + i] = 0.0;
        ws[WS_DV + i] = 0.0;
    }
    double scale_a = 1.0 / sqrt((double)D_HEAD);
    for (int h = 0; h < N_HEADS; h++) {
        int base = h * D_HEAD;
        for (int i = 0; i < SEQ_LEN; i++) {
            int arow = WS_ATTN + (h * SEQ_LEN + i) * SEQ_LEN;
            int darow = WS_DATTN + (h * SEQ_LEN + i) * SEQ_LEN;
            double dot_i = 0.0;
            for (int j = 0; j < SEQ_LEN; j++) {
                double da = 0.0;
                double aw = ws[arow + j];
                for (int u = 0; u < D_HEAD; u++) {
                    double dc = ws[WS_D2 + i * D_MODEL + base + u];
                    da = da + dc * ws[WS_V + j * D_MODEL + base + u];
                    ws[WS_DV + j * D_MODEL + base + u] = ws[WS_DV + j * D_MODEL + base + u] + aw * dc;
                }
                ws[darow + j] = da;
                dot_i = dot_i + aw * da;
            }
            for (int j = 0; j < SEQ_LEN; j++) {
                double dsc = ws[arow + j] * (ws[darow + j] - dot_i) * scale_a;
                for (int u = 0; u < D_HEAD; u++) {
                    ws[WS_DQ + i * D_MODEL + base + u] =
                        ws[WS_DQ + i * D_MODEL + base + u] + dsc * ws[WS_K + j * D_MODEL + base + u];
                    ws[WS_DK + j * D_MODEL + base + u] =
                        ws[WS_DK + j * D_MODEL + base + u] + dsc * ws[WS_Q + i * D_MODEL + base + u];
                }
            }
        }
    }
    mat_bwd(ws, g, WS_LN1, WS_DQ, WS_D2, p, OFF_WQ, -1, SEQ_LEN, D_MODEL, D_MODEL, 0);
    mat_bwd(ws, g, WS_LN1, WS_DK, WS_D2, p, OFF_WK, -1, SEQ_LEN, D_MODEL, D_MODEL, 1);
    mat_bwd(ws, g, WS_LN1, WS_DV, WS_D2, p, OFF_WV, -1, SEQ_LEN, D_MODEL, D_MODEL, 1);
}

static double fwd_sample(const VitDataset *ds, int b, const double *p, double *ws) {
    extract_patches_and_embed(ds, b, p, ws);
    ln_fwd(ws, WS_X0, WS_LN1, WS_LN1_STAT, p, OFF_LN1_G, OFF_LN1_B, SEQ_LEN);
    mhsa_fwd(p, ws);
    ln_fwd(ws, WS_X1, WS_LN2, WS_LN2_STAT, p, OFF_LN2_G, OFF_LN2_B, SEQ_LEN);
    mat_fwd(ws, WS_LN2, WS_HPRE, p, OFF_W1, OFF_B1, SEQ_LEN, D_MODEL, D_FF);
    for (int i = 0; i < SEQ_LEN * D_FF; i++) {
        ws[WS_HACT + i] = gelu_val(ws[WS_HPRE + i]);
    }
    mat_fwd(ws, WS_HACT, WS_X2, p, OFF_W2, OFF_B2, SEQ_LEN, D_FF, D_MODEL);
    for (int i = 0; i < SEQ_LEN * D_MODEL; i++) {
        ws[WS_X2 + i] = ws[WS_X2 + i] + ws[WS_X1 + i];
    }
    ln_fwd(ws, WS_X2, WS_LNF, WS_LNF_STAT, p, OFF_LNF_G, OFF_LNF_B, 1);
    mat_fwd(ws, WS_LNF, WS_DLOGITS, p, OFF_WHEAD, OFF_BHEAD, 1, D_MODEL, N_CLASSES);
    double max_l = ws[WS_DLOGITS];
    for (int c = 1; c < N_CLASSES; c++) {
        if (ws[WS_DLOGITS + c] > max_l) {
            max_l = ws[WS_DLOGITS + c];
        }
    }
    double esum = 0.0;
    for (int c = 0; c < N_CLASSES; c++) {
        esum = esum + poly_exp(ws[WS_DLOGITS + c] - max_l);
    }
    int y = ds->labels[b];
    double loss = (max_l + poly_log(esum)) - ws[WS_DLOGITS + y];
    double inv_b = 1.0 / (double)BATCH_SIZE;
    for (int c = 0; c < N_CLASSES; c++) {
        double prob = poly_exp(ws[WS_DLOGITS + c] - max_l) / esum;
        ws[WS_DLOGITS + c] = (prob - (c == y ? 1.0 : 0.0)) * inv_b;
    }
    return loss * inv_b;
}

static void bwd_sample(const double *p, double *ws, double *g) {
    mat_bwd(ws, g, WS_LNF, WS_DLOGITS, WS_D2, p, OFF_WHEAD, OFF_BHEAD, 1, D_MODEL, N_CLASSES, 0);
    for (int i = 0; i < SEQ_LEN * D_MODEL; i++) {
        ws[WS_DX + i] = 0.0;
    }
    ln_bwd(ws, g, WS_X2, WS_D2, WS_DX, WS_LNF_STAT, p, OFF_LNF_G, OFF_LNF_B, 1, 0);
    mat_bwd(ws, g, WS_HACT, WS_DX, WS_DH, p, OFF_W2, OFF_B2, SEQ_LEN, D_FF, D_MODEL, 0);
    for (int i = 0; i < SEQ_LEN * D_FF; i++) {
        ws[WS_DH + i] = ws[WS_DH + i] * gelu_grad(ws[WS_HPRE + i]);
    }
    mat_bwd(ws, g, WS_LN2, WS_DH, WS_D2, p, OFF_W1, OFF_B1, SEQ_LEN, D_MODEL, D_FF, 0);
    ln_bwd(ws, g, WS_X1, WS_D2, WS_DX, WS_LN2_STAT, p, OFF_LN2_G, OFF_LN2_B, SEQ_LEN, 1);
    mhsa_bwd(p, ws, g);
    ln_bwd(ws, g, WS_X0, WS_D2, WS_DX, WS_LN1_STAT, p, OFF_LN1_G, OFF_LN1_B, SEQ_LEN, 1);
    for (int d = 0; d < D_MODEL; d++) {
        g[OFF_CLS + d] = g[OFF_CLS + d] + ws[WS_DX + d];
    }
    mat_bwd(ws, g, WS_PATCH, WS_DX + D_MODEL, -1, p, OFF_WPATCH, OFF_BPATCH, N_PATCH, P_DIM, D_MODEL, 0);
}

static double run_batch(const VitDataset *ds, const double *p, double *g, double *ws) {
    for (int i = 0; i < N_PARAMS; i++) {
        g[i] = 0.0;
    }
    double loss_sum = 0.0;
    for (int b = 0; b < BATCH_SIZE; b++) {
        loss_sum = loss_sum + fwd_sample(ds, b, p, ws);
        bwd_sample(p, ws, g);
    }
    return loss_sum;
}

static int clip_and_adam_step(double *p, double *m, double *v, const double *g, double bc1, double bc2) {
    double sq_sum = 0.0;
    for (int i = 0; i < N_PARAMS; i++) {
        sq_sum = sq_sum + g[i] * g[i];
    }
    double gnorm = sqrt(sq_sum);
    int clipped = (gnorm > MAX_GRAD_NORM) ? 1 : 0;
    double cscale = (clipped == 1) ? (MAX_GRAD_NORM / gnorm) : 1.0;
    for (int i = 0; i < N_PARAMS; i++) {
        double gi = g[i] * cscale;
        double mi = BETA1 * m[i] + (1.0 - BETA1) * gi;
        double vi = BETA2 * v[i] + (1.0 - BETA2) * gi * gi;
        m[i] = mi;
        v[i] = vi;
        p[i] = p[i] - LR * (mi / bc1) / (sqrt(vi / bc2) + ADAM_EPS);
    }
    return clipped;
}

static double run_eval(const VitDataset *ds, const double *p, double *ws) {
    double loss_sum = 0.0;
    for (int b = 0; b < BATCH_SIZE; b++) {
        loss_sum = loss_sum + fwd_sample(ds, b, p, ws);
    }
    return loss_sum;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * 16;
    int mid_step = scale * 8;
    VitDataset ds = build_dataset();
    double *p = (double *)malloc((size_t)N_PARAMS * sizeof(double));
    double *m = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *v = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *g = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *ws = (double *)calloc((size_t)WS_SZ, sizeof(double));
    init_params(p);

    double b1p = 1.0;
    double b2p = 1.0;
    double init_loss = 0.0;
    double mid_loss = 0.0;
    double final_loss = 0.0;
    int clipped_steps = 0;
    uint64_t lhash = FNV64_OFFSET;
    for (int step = 0; step < steps; step++) {
        double bloss = run_batch(&ds, p, g, ws);
        b1p = b1p * BETA1;
        b2p = b2p * BETA2;
        clipped_steps = clipped_steps + clip_and_adam_step(p, m, v, g, 1.0 - b1p, 1.0 - b2p);
        if (step == 0) {
            init_loss = bloss;
        }
        if (step == mid_step) {
            mid_loss = bloss;
        }
        final_loss = bloss;
        lhash = fnv64_f64(lhash, bloss);
    }
    double eval_loss = run_eval(&ds, p, ws);
    uint64_t wh = fnv64_f64(fnv64_arr(p, N_PARAMS), eval_loss);
    uint64_t gh = fnv64_arr(g, N_PARAMS);

    printf("vit_patch_transformer scale=%d steps=%d batch=%d img=%dx%dx%d patch=%d seq=%d d=%d heads=%d ff=%d params=%d\n",
           scale, steps, BATCH_SIZE, IMG_C, IMG_H, IMG_W, PATCH_P, SEQ_LEN, D_MODEL, N_HEADS, D_FF, N_PARAMS);
    printf("trajectory init_loss_e6=%lld mid_loss_e6=%lld final_loss_e6=%lld eval_loss_e6=%lld clipped=%d\n",
           (long long)quant_round(init_loss, 1.0e6),
           (long long)quant_round(mid_loss, 1.0e6),
           (long long)quant_round(final_loss, 1.0e6),
           (long long)quant_round(eval_loss, 1.0e6),
           clipped_steps);
    printf("checksum loss_fnv64=%016llx w_fnv64=%016llx g_fnv64=%016llx\n",
           (unsigned long long)lhash,
           (unsigned long long)wh,
           (unsigned long long)gh);

    free(ws);
    free(g);
    free(v);
    free(m);
    free(p);
    free(ds.pe);
    free(ds.labels);
    free(ds.imgs);
    return 0;
}
