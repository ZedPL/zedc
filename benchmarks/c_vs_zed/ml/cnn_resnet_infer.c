/* ResNet-Mini 2D CNN Inference (Im2Col + GEMM + BatchNorm2D + ReLU + Residual Skip Blocks).
 * Reference C99 implementation using pure IEEE-754 f64 arithmetic and hardware sqrtsd (via <math.h>
 * sqrt) for 100% bit-exact parity with Pure-Zed (`cnn_resnet_infer.zed`).
 *
 * Architecture (per image, CHW layout):
 *   Input   : 3 x 16 x 16
 *   Stem    : Conv2D(3->16, 3x3, s=1, p=1) + BN + ReLU                       -> 16 x 16 x 16
 *   Stage 1 : ResBlock(16->16, 3x3, s=1) [identity skip]                     -> 16 x 16 x 16
 *   Stage 2 : ResBlock(16->32, 3x3, s=2) [1x1 s=2 projection skip + BN]      -> 32 x 8 x 8
 *   Stage 3 : ResBlock(32->32, 3x3, s=1) [identity skip]                     -> 32 x 8 x 8
 *   Stage 4 : ResBlock(32->64, 3x3, s=2) [1x1 s=2 projection skip + BN]      -> 64 x 4 x 4
 *   Head    : GlobalAvgPool2D(64 x 4 x 4 -> 64) + Linear(64 -> 10)           -> 10 logits
 *   Params  : 97,402 f64 parameters (weights + BN gamma/beta/mean/var + FC bias)
 *   CLI     : argv[1] = scale (default 1 => 4 images; 8 => 32 images)
 *
 * Compile:
 *   gcc -O3 -ffp-contract=off -Wall -Wextra -Werror \
 *       benchmarks/c_vs_zed/ml/cnn_resnet_infer.c -o /tmp/cnn_resnet_infer_c -lm
 */
#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define IN_C 3
#define IN_H 16
#define IN_W 16
#define IN_SIZE (IN_C * IN_H * IN_W)

#define NUM_CLASSES 10
#define BASE_IMAGES 4
#define BN_EPS 1.0e-5
#define ARGMAX_MOD 1000000007LL

#define MAX_COL_LEN 36864
#define MAX_FEAT_LEN 4096
#define N_PARAMS 97402

#define FC_W_OFF 96752
#define FC_B_OFF 97392

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

typedef struct {
    int w_off;
    int bn_off;
    int cin;
    int cout;
    int kh;
    int kw;
    int stride;
    int pad;
} ConvSpec;

static const ConvSpec SPEC_STEM  = {     0,   432,  3, 16, 3, 3, 1, 1 };
static const ConvSpec SPEC_B1_C1 = {   496,  2800, 16, 16, 3, 3, 1, 1 };
static const ConvSpec SPEC_B1_C2 = {  2864,  5168, 16, 16, 3, 3, 1, 1 };
static const ConvSpec SPEC_B2_C1 = {  5232,  9840, 16, 32, 3, 3, 2, 1 };
static const ConvSpec SPEC_B2_C2 = {  9968, 19184, 32, 32, 3, 3, 1, 1 };
static const ConvSpec SPEC_B2_SK = { 19312, 19824, 16, 32, 1, 1, 2, 0 };
static const ConvSpec SPEC_B3_C1 = { 19952, 29168, 32, 32, 3, 3, 1, 1 };
static const ConvSpec SPEC_B3_C2 = { 29296, 38512, 32, 32, 3, 3, 1, 1 };
static const ConvSpec SPEC_B4_C1 = { 38640, 57072, 32, 64, 3, 3, 2, 1 };
static const ConvSpec SPEC_B4_C2 = { 57328, 94192, 64, 64, 3, 3, 1, 1 };
static const ConvSpec SPEC_B4_SK = { 94448, 96496, 32, 64, 1, 1, 2, 0 };

static inline int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static inline int64_t round_e6(double x) {
    double s = x * 1.0e6;
    return (int64_t)(s >= 0.0 ? s + 0.5 : s - 0.5);
}

static inline U64 fnv64_init(void) {
    U64 h = { 3421674724U, 2216829733U };
    return h;
}

static inline U64 fnv64_byte(U64 h, uint32_t b) {
    uint64_t lo = (uint64_t)(h.lo ^ (b & 255U));
    uint64_t lo_prod = lo * 435ULL;
    uint64_t hi_prod = (uint64_t)h.hi * 435ULL + lo * 256ULL + (lo_prod >> 32);
    U64 out = { (uint32_t)(hi_prod & 0xffffffffULL), (uint32_t)(lo_prod & 0xffffffffULL) };
    return out;
}

static inline U64 fnv64_u32(U64 h, uint32_t v) {
    h = fnv64_byte(h, v);
    h = fnv64_byte(h, v >> 8);
    h = fnv64_byte(h, v >> 16);
    h = fnv64_byte(h, v >> 24);
    return h;
}

static inline U64 fnv64_f64(U64 h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xffffffffULL));
    return fnv64_u32(h, (uint32_t)(bits >> 32));
}

static int64_t init_conv_bn_params(double *p, ConvSpec sp, int64_t seed) {
    int k_dim = sp.cin * sp.kh * sp.kw;
    int n_w = sp.cout * k_dim;
    double scale = 1.0 / sqrt((double)k_dim);
    for (int i = 0; i < n_w; ++i) {
        seed = lcg_next(seed);
        double u = (double)((seed % 2001LL) - 1000LL) * 0.001;
        p[sp.w_off + i] = u * scale;
    }
    for (int c = 0; c < sp.cout; ++c) {
        seed = lcg_next(seed);
        double g = 0.85 + (double)(seed % 301LL) * 0.001;
        seed = lcg_next(seed);
        double b = (double)((seed % 201LL) - 100LL) * 0.0005;
        seed = lcg_next(seed);
        double m = (double)((seed % 201LL) - 100LL) * 0.001;
        seed = lcg_next(seed);
        double v = 0.75 + (double)(seed % 501LL) * 0.001;
        p[sp.bn_off + c] = g;
        p[sp.bn_off + sp.cout + c] = b;
        p[sp.bn_off + 2 * sp.cout + c] = m;
        p[sp.bn_off + 3 * sp.cout + c] = v;
    }
    return seed;
}

static void init_all_params(double *p) {
    int64_t seed = 135792468LL;
    seed = init_conv_bn_params(p, SPEC_STEM, seed);
    seed = init_conv_bn_params(p, SPEC_B1_C1, seed);
    seed = init_conv_bn_params(p, SPEC_B1_C2, seed);
    seed = init_conv_bn_params(p, SPEC_B2_C1, seed);
    seed = init_conv_bn_params(p, SPEC_B2_C2, seed);
    seed = init_conv_bn_params(p, SPEC_B2_SK, seed);
    seed = init_conv_bn_params(p, SPEC_B3_C1, seed);
    seed = init_conv_bn_params(p, SPEC_B3_C2, seed);
    seed = init_conv_bn_params(p, SPEC_B4_C1, seed);
    seed = init_conv_bn_params(p, SPEC_B4_C2, seed);
    seed = init_conv_bn_params(p, SPEC_B4_SK, seed);
    double fc_scale = 1.0 / sqrt(64.0);
    for (int i = 0; i < NUM_CLASSES * 64; ++i) {
        seed = lcg_next(seed);
        p[FC_W_OFF + i] = (double)((seed % 2001LL) - 1000LL) * 0.001 * fc_scale;
    }
    for (int c = 0; c < NUM_CLASSES; ++c) {
        seed = lcg_next(seed);
        p[FC_B_OFF + c] = (double)((seed % 201LL) - 100LL) * 0.001;
    }
}

static void init_image(double *img, int idx) {
    int64_t seed = 7919LL * (int64_t)(idx + 1) + 104729LL;
    int pat = idx % NUM_CLASSES;
    for (int c = 0; c < IN_C; ++c) {
        for (int y = 0; y < IN_H; ++y) {
            for (int x = 0; x < IN_W; ++x) {
                seed = lcg_next(seed);
                double noise = (double)((seed % 1001LL) - 500LL) * 0.0008;
                double gx = (double)(x - 7) * 0.125;
                double gy = (double)(y - 7) * 0.125;
                double phase = (double)((pat + c * 3) % 7 - 3) * 0.25;
                double sig = gx * phase + gy * (0.5 - phase)
                    + (((x + y + pat) % 3 == c) ? 0.35 : -0.15);
                img[(c * IN_H + y) * IN_W + x] = sig + noise;
            }
        }
    }
}

static void im2col_rowmajor(
    const double *in, int cin, int in_h, int in_w,
    int kh, int kw, int stride, int pad,
    int out_h, int out_w, double *col
) {
    int k_dim = cin * kh * kw;
    int hw = in_h * in_w;
    for (int oh = 0; oh < out_h; ++oh) {
        int ih0 = oh * stride - pad;
        for (int ow = 0; ow < out_w; ++ow) {
            int iw0 = ow * stride - pad;
            int row_off = (oh * out_w + ow) * k_dim;
            int k = 0;
            for (int c = 0; c < cin; ++c) {
                int c_off = c * hw;
                for (int fy = 0; fy < kh; ++fy) {
                    int iy = ih0 + fy;
                    int y_ok = (iy >= 0 && iy < in_h);
                    int y_off = c_off + iy * in_w;
                    for (int fx = 0; fx < kw; ++fx) {
                        int ix = iw0 + fx;
                        if (y_ok && ix >= 0 && ix < in_w) {
                            col[row_off + k] = in[y_off + ix];
                        } else {
                            col[row_off + k] = 0.0;
                        }
                        k = k + 1;
                    }
                }
            }
        }
    }
}

static void conv_bn_layer(
    const double *params, ConvSpec sp,
    const double *in, int in_h, int in_w,
    double *col, double *out, int do_relu
) {
    int out_h = (in_h + 2 * sp.pad - sp.kh) / sp.stride + 1;
    int out_w = (in_w + 2 * sp.pad - sp.kw) / sp.stride + 1;
    int spatial = out_h * out_w;
    int k_dim = sp.cin * sp.kh * sp.kw;
    im2col_rowmajor(in, sp.cin, in_h, in_w, sp.kh, sp.kw, sp.stride, sp.pad, out_h, out_w, col);

    for (int oc = 0; oc < sp.cout; ++oc) {
        double gamma = params[sp.bn_off + oc];
        double beta = params[sp.bn_off + sp.cout + oc];
        double mean = params[sp.bn_off + 2 * sp.cout + oc];
        double var = params[sp.bn_off + 3 * sp.cout + oc];
        double inv_std = 1.0 / sqrt(var + BN_EPS);
        double bn_scale = gamma * inv_std;
        double bn_bias = beta - mean * bn_scale;
        int w_row = sp.w_off + oc * k_dim;
        int out_c = oc * spatial;

        const double *w_ptr = params + w_row;
        for (int p = 0; p < spatial; ++p) {
            const double *c_ptr = col + p * k_dim;
            double acc = 0.0;
            int k = 0;
            int k4 = k_dim - 3;
            for (; k < k4; k += 4) {
                double s0 = acc + w_ptr[k] * c_ptr[k];
                double s1 = s0 + w_ptr[k + 1] * c_ptr[k + 1];
                double s2 = s1 + w_ptr[k + 2] * c_ptr[k + 2];
                acc = s2 + w_ptr[k + 3] * c_ptr[k + 3];
            }
            for (; k < k_dim; ++k) {
                acc = acc + w_ptr[k] * c_ptr[k];
            }
            double y = acc * bn_scale + bn_bias;
            if (do_relu && y < 0.0) {
                y = 0.0;
            }
            out[out_c + p] = y;
        }
    }
}

static void add_relu_inplace(double *dst, const double *skip, int len) {
    for (int i = 0; i < len; ++i) {
        double v = dst[i] + skip[i];
        dst[i] = (v > 0.0) ? v : 0.0;
    }
}

static void gap_fc_head(const double *params, const double *feat, double *logits) {
    double pooled[64];
    for (int c = 0; c < 64; ++c) {
        double s = 0.0;
        int base = c * 16;
        for (int p = 0; p < 16; ++p) {
            s = s + feat[base + p];
        }
        pooled[c] = s * 0.0625;
    }
    for (int cls = 0; cls < NUM_CLASSES; ++cls) {
        double acc = params[FC_B_OFF + cls];
        int w_row = FC_W_OFF + cls * 64;
        for (int c = 0; c < 64; ++c) {
            acc = acc + params[w_row + c] * pooled[c];
        }
        logits[cls] = acc;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int acc = 0;
    for (const char *p = s; *p; ++p) {
        if (*p < '0' || *p > '9') {
            return def_val;
        }
        int d = *p - '0';
        if (acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_images = BASE_IMAGES * scale;

    double *params = (double *)calloc(N_PARAMS, sizeof(double));
    double *img = (double *)calloc(IN_SIZE, sizeof(double));
    double *col = (double *)calloc(MAX_COL_LEN, sizeof(double));
    double *buf_a = (double *)calloc(MAX_FEAT_LEN, sizeof(double));
    double *buf_b = (double *)calloc(MAX_FEAT_LEN, sizeof(double));
    double *buf_c = (double *)calloc(MAX_FEAT_LEN, sizeof(double));
    double *buf_s = (double *)calloc(MAX_FEAT_LEN, sizeof(double));
    double logits[NUM_CLASSES];

    int64_t t0 = now_ns();
    init_all_params(params);

    U64 h_logits = fnv64_init();
    double logit_sum = 0.0;
    double logit_l2_sq = 0.0;
    int64_t argmax_acc = 0;
    int last_argmax = 0;

    for (int i = 0; i < n_images; ++i) {
        init_image(img, i);
        conv_bn_layer(params, SPEC_STEM, img, 16, 16, col, buf_a, 1);
        conv_bn_layer(params, SPEC_B1_C1, buf_a, 16, 16, col, buf_b, 1);
        conv_bn_layer(params, SPEC_B1_C2, buf_b, 16, 16, col, buf_c, 0);
        add_relu_inplace(buf_c, buf_a, 4096);
        conv_bn_layer(params, SPEC_B2_C1, buf_c, 16, 16, col, buf_b, 1);
        conv_bn_layer(params, SPEC_B2_C2, buf_b, 8, 8, col, buf_a, 0);
        conv_bn_layer(params, SPEC_B2_SK, buf_c, 16, 16, col, buf_s, 0);
        add_relu_inplace(buf_a, buf_s, 2048);
        conv_bn_layer(params, SPEC_B3_C1, buf_a, 8, 8, col, buf_b, 1);
        conv_bn_layer(params, SPEC_B3_C2, buf_b, 8, 8, col, buf_c, 0);
        add_relu_inplace(buf_c, buf_a, 2048);
        conv_bn_layer(params, SPEC_B4_C1, buf_c, 8, 8, col, buf_b, 1);
        conv_bn_layer(params, SPEC_B4_C2, buf_b, 4, 4, col, buf_a, 0);
        conv_bn_layer(params, SPEC_B4_SK, buf_c, 8, 8, col, buf_s, 0);
        add_relu_inplace(buf_a, buf_s, 1024);
        gap_fc_head(params, buf_a, logits);

        int best_c = 0;
        double best_v = logits[0];
        for (int c = 0; c < NUM_CLASSES; ++c) {
            double v = logits[c];
            h_logits = fnv64_f64(h_logits, v);
            logit_sum = logit_sum + v;
            logit_l2_sq = logit_l2_sq + v * v;
            if (v > best_v) {
                best_v = v;
                best_c = c;
            }
        }
        argmax_acc = (argmax_acc * 131LL + (int64_t)(best_c + 1)) % ARGMAX_MOD;
        last_argmax = best_c;
    }

    double logit_l2 = sqrt(logit_l2_sq);
    U64 h_all = fnv64_u32(fnv64_u32(fnv64_init(), h_logits.lo), h_logits.hi);
    h_all = fnv64_f64(h_all, logit_sum);
    h_all = fnv64_f64(h_all, logit_l2);
    h_all = fnv64_u32(h_all, (uint32_t)argmax_acc);
    h_all = fnv64_u32(h_all, (uint32_t)last_argmax);
    int64_t t1 = now_ns();

    printf(
        "bench=cnn_resnet_infer scale=%d images=%d in=3x16x16 stages=16-32-64 classes=%d params=%d\n"
        "metrics logit_sum_e6=%lld logit_l2_e6=%lld last_argmax=%d argmax_acc=%lld\n"
        "digest logits_fnv64=%08x%08x all_fnv64=%08x%08x\n",
        scale, n_images, NUM_CLASSES, N_PARAMS,
        (long long)round_e6(logit_sum), (long long)round_e6(logit_l2),
        last_argmax, (long long)argmax_acc,
        h_logits.hi, h_logits.lo, h_all.hi, h_all.lo
    );
    fprintf(stderr, "cnn_resnet_infer_c scale=%d time_ms=%.4f\n", scale, (double)(t1 - t0) * 1e-6);

    free(params);
    free(img);
    free(col);
    free(buf_a);
    free(buf_b);
    free(buf_c);
    free(buf_s);
    return 0;
}
