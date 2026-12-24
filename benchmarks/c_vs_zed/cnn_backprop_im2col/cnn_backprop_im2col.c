/*
 * Multi-Channel 2D CNN (im2col + GEMM + ReLU + GAP + Linear + Softmax)
 * Training & Inference Benchmark (ISO C99 Reference).
 *
 * Architecture:
 *   Input(3x8x8) -> im2col(27x36) + GEMM Conv2D(3->6, 3x3, valid -> 6x6x6) + ReLU
 *   -> im2col(54x16) + GEMM Conv2D(6->8, 3x3, valid -> 8x4x4) + ReLU
 *   -> GlobalAvgPool(8) -> Linear(8->4) -> Softmax Cross-Entropy
 *
 * Analytical backward pass via GEMM (dW, dcol) + col2im + ReLU/GAP masks,
 * SGD with momentum (lr=0.08, momentum=0.85), pure IEEE-754 poly exp/log.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int IN_C = 3;
static const int IN_H = 8;
static const int IN_W = 8;
static const int IMG_SZ = 192;

static const int C1 = 6;
static const int H1 = 6;
static const int W1 = 6;
static const int P1 = 36;
static const int K1_DIM = 27;
static const int COL1_SZ = 972;
static const int ACT1_SZ = 216;

static const int C2 = 8;
static const int P2 = 16;
static const int K2_DIM = 54;
static const int COL2_SZ = 864;
static const int ACT2_SZ = 128;

static const int NUM_CLASSES = 4;
static const int BATCH_SIZE = 16;

static const int OFF_W1 = 0;
static const int OFF_B1 = 162;
static const int OFF_W2 = 168;
static const int OFF_B2 = 600;
static const int OFF_WFC = 608;
static const int OFF_BFC = 640;
static const int N_PARAMS = 644;

static const double LR = 0.08;
static const double MOMENTUM = 0.85;
static const double LN2 = 0.693147180559945309417232121458176568;
static const double INV_LN2 = 1.442695040888963407359924681001892137;
static const double SQRT_HALF = 0.707106781186547524400844362104849039;
static const double SQRT_TWO = 1.414213562373095048801688724209698079;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double loss;
    int correct;
} SampleRes;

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
    double m = (x < 1.0e-15) ? 1.0e-15 : x;
    int e = 0;
    while (m < SQRT_HALF) {
        m = m * 2.0;
        e--;
    }
    while (m > SQRT_TWO) {
        m = m * 0.5;
        e++;
    }
    double t = (m - 1.0) / (m + 1.0);
    double u = t * t;
    double s2 = 1.0 / 7.0 + u * (1.0 / 9.0 + u * (1.0 / 11.0));
    double s5 = 1.0 + u * (1.0 / 3.0 + u * (1.0 / 5.0 + u * s2));
    return (double)e * LN2 + 2.0 * t * s5;
}

static double synth_pixel(int cls, int var, int c, int y, int x) {
    double base = 0.05;
    if (cls == 0) {
        if (c == 0) {
            base = (((y + var) & 1) == 0) ? 0.90 : 0.10;
        } else if (c == 1) {
            base = 0.15 + (double)y * 0.08;
        } else {
            base = 0.10;
        }
    } else if (cls == 1) {
        if (c == 1) {
            base = (((x + var) & 1) == 0) ? 0.90 : 0.10;
        } else if (c == 2) {
            base = 0.15 + (double)x * 0.08;
        } else {
            base = 0.10;
        }
    } else if (cls == 2) {
        int d1 = x - y;
        int d2 = x + y - 7;
        int on_diag = (d1 >= -1 && d1 <= 1) || (d2 >= -1 && d2 <= 1);
        if (c == 2) {
            base = on_diag ? 0.92 : 0.08;
        } else if (c == 0) {
            base = (x >= 2 && x <= 5 && y >= 2 && y <= 5) ? 0.65 : 0.10;
        } else {
            base = 0.12;
        }
    } else {
        int dy = 2 * y - 7;
        int dx = 2 * x - 7;
        int r2 = dy * dy + dx * dx;
        int on_ring = (r2 >= 10 && r2 <= 34);
        if (c == 0 || c == 1) {
            base = on_ring ? 0.85 : 0.10;
        } else {
            base = (((x + y + var) & 1) == 0) ? 0.70 : 0.15;
        }
    }
    int n = (y * 11 + x * 17 + c * 23 + cls * 7 + var * 5) & 15;
    return base + (double)n * 0.008;
}

static void build_dataset(double *imgs, int *labels) {
    for (int s = 0; s < BATCH_SIZE; s++) {
        int cls = s % NUM_CLASSES;
        int var = s / NUM_CLASSES;
        labels[s] = cls;
        int base = s * IMG_SZ;
        for (int c = 0; c < IN_C; c++) {
            for (int y = 0; y < IN_H; y++) {
                for (int x = 0; x < IN_W; x++) {
                    imgs[base + c * 64 + y * 8 + x] = synth_pixel(cls, var, c, y, x);
                }
            }
        }
    }
}

static void init_params(double *p) {
    for (int i = 0; i < N_PARAMS; i++) {
        p[i] = 0.0;
    }
    for (int i = 0; i < C1; i++) {
        p[OFF_B1 + i] = 0.05;
    }
    for (int i = 0; i < C2; i++) {
        p[OFF_B2 + i] = 0.05;
    }
    int seed = 246813;
    for (int i = 0; i < C1 * K1_DIM; i++) {
        seed = lcg_next(seed);
        p[OFF_W1 + i] = ((double)(seed & 65535) / 32768.0 - 1.0) * 0.24;
    }
    for (int i = 0; i < C2 * K2_DIM; i++) {
        seed = lcg_next(seed);
        p[OFF_W2 + i] = ((double)(seed & 65535) / 32768.0 - 1.0) * 0.18;
    }
    for (int i = 0; i < NUM_CLASSES * C2; i++) {
        seed = lcg_next(seed);
        p[OFF_WFC + i] = ((double)(seed & 65535) / 32768.0 - 1.0) * 0.25;
    }
}

/* im2col lowering for 3x3 valid convolution: out shape (in_c*9) x (oh*ow). */
static void im2col_3x3(const double *src, int src_off, int in_c, int ih, int iw, double *col) {
    int oh = ih - 2;
    int ow = iw - 2;
    int p_sz = oh * ow;
    int hw = ih * iw;
    for (int c = 0; c < in_c; c++) {
        int c_off = src_off + c * hw;
        for (int ky = 0; ky < 3; ky++) {
            for (int kx = 0; kx < 3; kx++) {
                int row = (c * 9 + ky * 3 + kx) * p_sz;
                for (int oy = 0; oy < oh; oy++) {
                    int in_row = c_off + (oy + ky) * iw + kx;
                    int out_row = row + oy * ow;
                    for (int ox = 0; ox < ow; ox++) {
                        col[out_row + ox] = src[in_row + ox];
                    }
                }
            }
        }
    }
}

/* col2im scatter-add for 3x3 valid convolution backward: dcol (in_c*9 x oh*ow) -> dsrc (in_c*ih*iw). */
static void col2im_3x3(const double *dcol, int in_c, int ih, int iw, double *dsrc) {
    int oh = ih - 2;
    int ow = iw - 2;
    int p_sz = oh * ow;
    int hw = ih * iw;
    for (int i = 0; i < in_c * hw; i++) {
        dsrc[i] = 0.0;
    }
    for (int c = 0; c < in_c; c++) {
        int c_off = c * hw;
        for (int ky = 0; ky < 3; ky++) {
            for (int kx = 0; kx < 3; kx++) {
                int row = (c * 9 + ky * 3 + kx) * p_sz;
                for (int oy = 0; oy < oh; oy++) {
                    int dst_row = c_off + (oy + ky) * iw + kx;
                    int col_row = row + oy * ow;
                    for (int ox = 0; ox < ow; ox++) {
                        dsrc[dst_row + ox] = dsrc[dst_row + ox] + dcol[col_row + ox];
                    }
                }
            }
        }
    }
}

/* Forward GEMM + bias + ReLU: out(m x n) = ReLU(W(m x k) * col(k x n) + b(m)). */
static void gemm_bias_relu(
    const double *params, int w_off, int b_off, const double *col,
    int m, int k_dim, int n, double *out
) {
    for (int i = 0; i < m; i++) {
        double bias = params[b_off + i];
        int w_row = w_off + i * k_dim;
        int o_row = i * n;
        for (int j = 0; j < n; j++) {
            double acc = bias;
            for (int k = 0; k < k_dim; k++) {
                acc = acc + params[w_row + k] * col[k * n + j];
            }
            out[o_row + j] = (acc > 0.0) ? acc : 0.0;
        }
    }
}

/* Global Average Pool over spatial dimension P2=16. */
static void gap_fwd(const double *a2, double *gap) {
    double inv_p2 = 1.0 / (double)P2;
    for (int c = 0; c < C2; c++) {
        double sum = 0.0;
        int off = c * P2;
        for (int p = 0; p < P2; p++) {
            sum = sum + a2[off + p];
        }
        gap[c] = sum * inv_p2;
    }
}

/* Linear classifier + Softmax Cross-Entropy forward. */
static SampleRes linear_softmax_fwd(const double *gap, const double *params, int label, double *dz) {
    double logits[4];
    double max_l = -1.0e30;
    int pred = 0;
    for (int c = 0; c < NUM_CLASSES; c++) {
        double acc = params[OFF_BFC + c];
        int wrow = OFF_WFC + c * C2;
        for (int j = 0; j < C2; j++) {
            acc = acc + params[wrow + j] * gap[j];
        }
        logits[c] = acc;
        if (acc > max_l) {
            max_l = acc;
            pred = c;
        }
    }
    double exps[4];
    double sum_e = 0.0;
    for (int c = 0; c < NUM_CLASSES; c++) {
        exps[c] = poly_exp(logits[c] - max_l);
        sum_e = sum_e + exps[c];
    }
    double loss = 0.0 - poly_log(exps[label] / sum_e);
    double inv_b = 1.0 / (double)BATCH_SIZE;
    for (int c = 0; c < NUM_CLASSES; c++) {
        double prob = exps[c] / sum_e;
        dz[c] = (prob - ((c == label) ? 1.0 : 0.0)) * inv_b;
    }
    SampleRes sr;
    sr.loss = loss;
    sr.correct = (pred == label) ? 1 : 0;
    return sr;
}

/* Linear backward -> grads(Wfc, bfc) and dgap. */
static void linear_bwd(
    const double *gap, const double *params, const double *dz, double *grads, double *dgap
) {
    for (int j = 0; j < C2; j++) {
        dgap[j] = 0.0;
    }
    for (int c = 0; c < NUM_CLASSES; c++) {
        double gz = dz[c];
        grads[OFF_BFC + c] = grads[OFF_BFC + c] + gz;
        int wrow = OFF_WFC + c * C2;
        for (int j = 0; j < C2; j++) {
            grads[wrow + j] = grads[wrow + j] + gz * gap[j];
            dgap[j] = dgap[j] + gz * params[wrow + j];
        }
    }
}

/* GAP + ReLU2 backward: dZ2(C2 x P2). */
static void gap_relu_bwd(const double *dgap, const double *a2, double *dz2) {
    double inv_p2 = 1.0 / (double)P2;
    for (int c = 0; c < C2; c++) {
        double v = dgap[c] * inv_p2;
        int off = c * P2;
        for (int p = 0; p < P2; p++) {
            dz2[off + p] = (a2[off + p] > 0.0) ? v : 0.0;
        }
    }
}

/* Conv backward weight/bias GEMM: dW += dZ * col^T, db += sum_p dZ. */
static void gemm_bwd_wb(
    const double *dz, const double *col, int m, int k_dim, int n,
    int w_off, int b_off, double *grads
) {
    for (int i = 0; i < m; i++) {
        int dz_row = i * n;
        double b_acc = grads[b_off + i];
        for (int j = 0; j < n; j++) {
            b_acc = b_acc + dz[dz_row + j];
        }
        grads[b_off + i] = b_acc;
        int w_row = w_off + i * k_dim;
        for (int k = 0; k < k_dim; k++) {
            int c_row = k * n;
            double acc = grads[w_row + k];
            for (int j = 0; j < n; j++) {
                acc = acc + dz[dz_row + j] * col[c_row + j];
            }
            grads[w_row + k] = acc;
        }
    }
}

/* Conv backward input GEMM: dcol(k x n) = W^T(k x m) * dZ(m x n). */
static void gemm_bwd_col(
    const double *params, int w_off, const double *dz, int m, int k_dim, int n, double *dcol
) {
    for (int k = 0; k < k_dim; k++) {
        int out_row = k * n;
        for (int j = 0; j < n; j++) {
            double acc = 0.0;
            for (int i = 0; i < m; i++) {
                acc = acc + params[w_off + i * k_dim + k] * dz[i * n + j];
            }
            dcol[out_row + j] = acc;
        }
    }
}

static void relu_mask_bwd(const double *da, const double *a, int len, double *dz) {
    for (int i = 0; i < len; i++) {
        dz[i] = (a[i] > 0.0) ? da[i] : 0.0;
    }
}

static void sgd_momentum_step(double *p, double *v, const double *g) {
    for (int i = 0; i < N_PARAMS; i++) {
        double vn = MOMENTUM * v[i] + g[i];
        v[i] = vn;
        p[i] = p[i] - LR * vn;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        if (acc > 1000000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * 16;

    double *imgs = (double *)malloc((size_t)(BATCH_SIZE * IMG_SZ) * sizeof(double));
    int *labels = (int *)malloc((size_t)BATCH_SIZE * sizeof(int));
    double *params = (double *)malloc((size_t)N_PARAMS * sizeof(double));
    double *vel = (double *)malloc((size_t)N_PARAMS * sizeof(double));
    double *grads = (double *)malloc((size_t)N_PARAMS * sizeof(double));

    double *col1 = (double *)malloc((size_t)COL1_SZ * sizeof(double));
    double *a1 = (double *)malloc((size_t)ACT1_SZ * sizeof(double));
    double *col2 = (double *)malloc((size_t)COL2_SZ * sizeof(double));
    double *a2 = (double *)malloc((size_t)ACT2_SZ * sizeof(double));
    double *gap = (double *)malloc((size_t)C2 * sizeof(double));
    double *dz = (double *)malloc((size_t)NUM_CLASSES * sizeof(double));
    double *dgap = (double *)malloc((size_t)C2 * sizeof(double));
    double *dz2 = (double *)malloc((size_t)ACT2_SZ * sizeof(double));
    double *dcol2 = (double *)malloc((size_t)COL2_SZ * sizeof(double));
    double *da1 = (double *)malloc((size_t)ACT1_SZ * sizeof(double));
    double *dz1 = (double *)malloc((size_t)ACT1_SZ * sizeof(double));

    if (!imgs || !labels || !params || !vel || !grads || !col1 || !a1 || !col2 ||
        !a2 || !gap || !dz || !dgap || !dz2 || !dcol2 || !da1 || !dz1) {
        return 1;
    }

    build_dataset(imgs, labels);
    init_params(params);
    for (int i = 0; i < N_PARAMS; i++) {
        vel[i] = 0.0;
        grads[i] = 0.0;
    }

    double init_loss = 0.0;
    double mid_loss = 0.0;
    double final_loss = 0.0;
    int mid_step = steps / 2;
    uint64_t loss_hash = FNV64_OFFSET;

    for (int st = 0; st < steps; st++) {
        for (int i = 0; i < N_PARAMS; i++) {
            grads[i] = 0.0;
        }
        double loss_sum = 0.0;
        for (int s = 0; s < BATCH_SIZE; s++) {
            im2col_3x3(imgs, s * IMG_SZ, IN_C, IN_H, IN_W, col1);
            gemm_bias_relu(params, OFF_W1, OFF_B1, col1, C1, K1_DIM, P1, a1);
            im2col_3x3(a1, 0, C1, H1, W1, col2);
            gemm_bias_relu(params, OFF_W2, OFF_B2, col2, C2, K2_DIM, P2, a2);
            gap_fwd(a2, gap);
            SampleRes sr = linear_softmax_fwd(gap, params, labels[s], dz);
            loss_sum = loss_sum + sr.loss;
            linear_bwd(gap, params, dz, grads, dgap);
            gap_relu_bwd(dgap, a2, dz2);
            gemm_bwd_wb(dz2, col2, C2, K2_DIM, P2, OFF_W2, OFF_B2, grads);
            gemm_bwd_col(params, OFF_W2, dz2, C2, K2_DIM, P2, dcol2);
            col2im_3x3(dcol2, C1, H1, W1, da1);
            relu_mask_bwd(da1, a1, ACT1_SZ, dz1);
            gemm_bwd_wb(dz1, col1, C1, K1_DIM, P1, OFF_W1, OFF_B1, grads);
        }
        double bloss = loss_sum / (double)BATCH_SIZE;
        loss_hash = fnv64_f64(loss_hash, bloss);
        if (st == 0) {
            init_loss = bloss;
        }
        if (st == mid_step) {
            mid_loss = bloss;
        }
        final_loss = bloss;
        sgd_momentum_step(params, vel, grads);
    }

    double infer_loss_sum = 0.0;
    int infer_correct = 0;
    for (int s = 0; s < BATCH_SIZE; s++) {
        im2col_3x3(imgs, s * IMG_SZ, IN_C, IN_H, IN_W, col1);
        gemm_bias_relu(params, OFF_W1, OFF_B1, col1, C1, K1_DIM, P1, a1);
        im2col_3x3(a1, 0, C1, H1, W1, col2);
        gemm_bias_relu(params, OFF_W2, OFF_B2, col2, C2, K2_DIM, P2, a2);
        gap_fwd(a2, gap);
        SampleRes sr = linear_softmax_fwd(gap, params, labels[s], dz);
        infer_loss_sum = infer_loss_sum + sr.loss;
        infer_correct = infer_correct + sr.correct;
    }
    double infer_loss = infer_loss_sum / (double)BATCH_SIZE;
    int infer_acc_pct = (infer_correct * 100) / BATCH_SIZE;

    uint64_t w_hash = fnv64_f64(fnv64_arr(params, N_PARAMS), infer_loss);
    uint64_t g_hash = fnv64_arr(grads, N_PARAMS);

    printf("cnn_backprop_im2col scale=%d steps=%d batch=%d in=3x8x8 c1=%d c2=%d classes=%d params=%d\n",
           scale, steps, BATCH_SIZE, C1, C2, NUM_CLASSES, N_PARAMS);
    printf("trajectory init_loss_e6=%lld mid_loss_e6=%lld final_loss_e6=%lld infer_loss_e6=%lld infer_acc_pct=%d\n",
           (long long)quant_round(init_loss, 1.0e6),
           (long long)quant_round(mid_loss, 1.0e6),
           (long long)quant_round(final_loss, 1.0e6),
           (long long)quant_round(infer_loss, 1.0e6),
           infer_acc_pct);
    printf("checksum loss_fnv64=%016llx w_fnv64=%016llx g_fnv64=%016llx\n",
           (unsigned long long)loss_hash,
           (unsigned long long)w_hash,
           (unsigned long long)g_hash);

    free(imgs);
    free(labels);
    free(params);
    free(vel);
    free(grads);
    free(col1);
    free(a1);
    free(col2);
    free(a2);
    free(gap);
    free(dz);
    free(dgap);
    free(dz2);
    free(dcol2);
    free(da1);
    free(dz1);
    return 0;
}
