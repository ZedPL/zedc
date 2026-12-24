/*
 * Deterministic CNN MNIST Training & Backprop Benchmark (C99 Reference).
 *
 * Architecture:
 *   Input(1x16x16) -> Conv2D(1->8, 3x3, valid -> 8x14x14) -> ReLU
 *   -> MaxPool2x2(s=2 -> 8x7x7 = 392) -> Dense(392->10)
 *   -> Softmax Cross-Entropy (pure IEEE-754 polynomial exp/log, no libm)
 *
 * Optimizer: SGD with momentum (lr=0.08, momentum=0.85) over N*8 deterministic
 * 16x16 batches (BATCH_SIZE=20, 2 stroke-shift variants per digit 0..9).
 * Verifies strictly decreasing batch loss and 64-bit IEEE-754 FNV-1a checksums
 * over trained weights and analytical gradients (dW_conv, db_conv, dW_fc, db_fc).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const int IMG_H = 16;
static const int IMG_W = 16;
static const int IMG_SZ = 256;
static const int OUT_C = 8;
static const int CONV_H = 14;
static const int CONV_W = 14;
static const int CONV_CH = 196;
static const int CONV_SZ = 1568;
static const int POOL_H = 7;
static const int POOL_W = 7;
static const int POOL_CH = 49;
static const int FLAT_DIM = 392;
static const int NUM_CLASSES = 10;
static const int BATCH_SIZE = 20;

static const int OFF_WC = 0;
static const int OFF_BC = 72;
static const int OFF_WFC = 80;
static const int OFF_BFC = 4000;
static const int N_PARAMS = 4010;

static const double LR = 0.08;
static const double MOMENTUM = 0.85;
static const double LN2 = 0.693147180559945309417232121458176568;
static const double INV_LN2 = 1.442695040888963407359924681001892137;
static const double SQRT_HALF = 0.707106781186547524400844362104849039;
static const double SQRT_TWO = 1.414213562373095048801688724209698079;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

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
        memcpy(&bits, &x, sizeof(bits));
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

/* Pure IEEE-754 polynomial exp(x) for x <= 0 (range reduction + degree-9 Taylor). */
static double poly_exp(double x) {
    if (x < -40.0) {
        return 0.0;
    }
    double scaled = x * INV_LN2;
    int k = (int)(scaled >= 0.0 ? (scaled + 0.5) : (scaled - 0.5));
    double r = x - (double)k * LN2;
    double p = 1.0 + r * (1.0 / 9.0);
    p = 1.0 + r * (1.0 / 8.0) * p;
    p = 1.0 + r * (1.0 / 7.0) * p;
    p = 1.0 + r * (1.0 / 6.0) * p;
    p = 1.0 + r * (1.0 / 5.0) * p;
    p = 1.0 + r * (1.0 / 4.0) * p;
    p = 1.0 + r * (1.0 / 3.0) * p;
    p = 1.0 + r * 0.5 * p;
    p = 1.0 + r * p;
    if (k < 0) {
        for (int i = 0; i < -k; i++) {
            p = p * 0.5;
        }
    } else {
        for (int i = 0; i < k; i++) {
            p = p * 2.0;
        }
    }
    return p;
}

/* Pure IEEE-754 polynomial ln(x) for x > 0 (range reduction + degree-11 atanh series). */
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
    double s = 1.0 / 11.0;
    s = 1.0 / 9.0 + u * s;
    s = 1.0 / 7.0 + u * s;
    s = 1.0 / 5.0 + u * s;
    s = 1.0 / 3.0 + u * s;
    s = 1.0 + u * s;
    return (double)e * LN2 + 2.0 * t * s;
}

/* 7-segment bitmask for digits 0..9: bit0=top,1=mid,2=bot,3=ul,4=ur,5=ll,6=lr. */
static int digit_mask(int d) {
    switch (d) {
        case 0: return 1 + 4 + 8 + 16 + 32 + 64;
        case 1: return 16 + 64;
        case 2: return 1 + 2 + 4 + 16 + 32;
        case 3: return 1 + 2 + 4 + 16 + 64;
        case 4: return 2 + 8 + 16 + 64;
        case 5: return 1 + 2 + 4 + 8 + 64;
        case 6: return 1 + 2 + 4 + 8 + 32 + 64;
        case 7: return 1 + 16 + 64;
        case 8: return 1 + 2 + 4 + 8 + 16 + 32 + 64;
        default: return 1 + 2 + 4 + 8 + 16 + 64;
    }
}

static double render_digit_pixel(int digit, int variant, int y, int x) {
    int sy = y - variant;
    int sx = x - variant;
    int mask = digit_mask(digit);
    int hit = 0;
    if ((mask & 1) && sy >= 2 && sy <= 3 && sx >= 4 && sx <= 11) hit = 1;
    if ((mask & 2) && sy >= 7 && sy <= 8 && sx >= 4 && sx <= 11) hit = 1;
    if ((mask & 4) && sy >= 12 && sy <= 13 && sx >= 4 && sx <= 11) hit = 1;
    if ((mask & 8) && sy >= 2 && sy <= 8 && sx >= 3 && sx <= 4) hit = 1;
    if ((mask & 16) && sy >= 2 && sy <= 8 && sx >= 11 && sx <= 12) hit = 1;
    if ((mask & 32) && sy >= 7 && sy <= 13 && sx >= 3 && sx <= 4) hit = 1;
    if ((mask & 64) && sy >= 7 && sy <= 13 && sx >= 11 && sx <= 12) hit = 1;
    double base = hit ? 0.90 : 0.05;
    double bg = (double)(((y * 7 + x * 13 + digit * 5 + variant * 3) & 7)) * 0.01;
    return base + bg;
}

static void build_dataset(double *imgs, int *labels) {
    for (int s = 0; s < BATCH_SIZE; s++) {
        int digit = s % NUM_CLASSES;
        int variant = s / NUM_CLASSES;
        labels[s] = digit;
        int base = s * IMG_SZ;
        for (int y = 0; y < IMG_H; y++) {
            for (int x = 0; x < IMG_W; x++) {
                imgs[base + y * IMG_W + x] = render_digit_pixel(digit, variant, y, x);
            }
        }
    }
}

static void init_params(double *params) {
    int seed = 133791;
    for (int i = 0; i < OUT_C * 9; i++) {
        seed = lcg_next(seed);
        double u = (double)(seed & 65535) / 32768.0 - 1.0;
        params[OFF_WC + i] = u * 0.25;
    }
    for (int i = 0; i < OUT_C; i++) {
        params[OFF_BC + i] = 0.05;
    }
    for (int i = 0; i < NUM_CLASSES * FLAT_DIM; i++) {
        seed = lcg_next(seed);
        double u = (double)(seed & 65535) / 32768.0 - 1.0;
        params[OFF_WFC + i] = u * 0.08;
    }
    for (int i = 0; i < NUM_CLASSES; i++) {
        params[OFF_BFC + i] = 0.0;
    }
}

static void conv2d_relu_fwd(const double *img, const double *params, double *conv_out) {
    for (int oc = 0; oc < OUT_C; oc++) {
        double bias = params[OFF_BC + oc];
        int wbase = OFF_WC + oc * 9;
        int obase = oc * CONV_CH;
        for (int oy = 0; oy < CONV_H; oy++) {
            for (int ox = 0; ox < CONV_W; ox++) {
                double sum = bias;
                for (int ky = 0; ky < 3; ky++) {
                    int row = (oy + ky) * IMG_W + ox;
                    int krow = wbase + ky * 3;
                    sum = sum + img[row] * params[krow];
                    sum = sum + img[row + 1] * params[krow + 1];
                    sum = sum + img[row + 2] * params[krow + 2];
                }
                conv_out[obase + oy * CONV_W + ox] = (sum > 0.0) ? sum : 0.0;
            }
        }
    }
}

static void maxpool2x2_fwd(const double *conv_out, double *pool_out, int *pool_arg) {
    for (int oc = 0; oc < OUT_C; oc++) {
        int cbase = oc * CONV_CH;
        int pbase = oc * POOL_CH;
        for (int py = 0; py < POOL_H; py++) {
            int r0 = cbase + (py * 2) * CONV_W;
            int r1 = r0 + CONV_W;
            for (int px = 0; px < POOL_W; px++) {
                int cx = px * 2;
                double v0 = conv_out[r0 + cx];
                double v1 = conv_out[r0 + cx + 1];
                double v2 = conv_out[r1 + cx];
                double v3 = conv_out[r1 + cx + 1];
                double best = v0;
                int arg = 0;
                if (v1 > best) { best = v1; arg = 1; }
                if (v2 > best) { best = v2; arg = 2; }
                if (v3 > best) { best = v3; arg = 3; }
                int pidx = pbase + py * POOL_W + px;
                pool_out[pidx] = best;
                pool_arg[pidx] = arg;
            }
        }
    }
}

typedef struct {
    double loss;
    int correct;
} SampleRes;

static SampleRes dense_softmax_fwd(
    const double *pool_out,
    const double *params,
    int label,
    double *dz
) {
    double logits[10];
    double max_l = -1.0e30;
    int pred = 0;
    for (int c = 0; c < NUM_CLASSES; c++) {
        double sum = params[OFF_BFC + c];
        int wrow = OFF_WFC + c * FLAT_DIM;
        for (int j = 0; j < FLAT_DIM; j++) {
            sum = sum + params[wrow + j] * pool_out[j];
        }
        logits[c] = sum;
        if (sum > max_l) {
            max_l = sum;
            pred = c;
        }
    }
    double exps[10];
    double sum_e = 0.0;
    for (int c = 0; c < NUM_CLASSES; c++) {
        double e = poly_exp(logits[c] - max_l);
        exps[c] = e;
        sum_e = sum_e + e;
    }
    double inv_b = 1.0 / (double)BATCH_SIZE;
    double p_true = exps[label] / sum_e;
    double loss = 0.0 - poly_log(p_true);
    for (int c = 0; c < NUM_CLASSES; c++) {
        double prob = exps[c] / sum_e;
        double target = (c == label) ? 1.0 : 0.0;
        dz[c] = (prob - target) * inv_b;
    }
    SampleRes res;
    res.loss = loss;
    res.correct = (pred == label) ? 1 : 0;
    return res;
}

static void dense_bwd(
    const double *pool_out,
    const double *params,
    const double *dz,
    double *grads,
    double *dpool
) {
    for (int j = 0; j < FLAT_DIM; j++) {
        dpool[j] = 0.0;
    }
    for (int c = 0; c < NUM_CLASSES; c++) {
        double g = dz[c];
        grads[OFF_BFC + c] = grads[OFF_BFC + c] + g;
        int wrow = OFF_WFC + c * FLAT_DIM;
        for (int j = 0; j < FLAT_DIM; j++) {
            grads[wrow + j] = grads[wrow + j] + g * pool_out[j];
            dpool[j] = dpool[j] + g * params[wrow + j];
        }
    }
}

static void maxpool_relu_bwd(
    const double *dpool,
    const int *pool_arg,
    const double *conv_out,
    double *dconv
) {
    for (int i = 0; i < CONV_SZ; i++) {
        dconv[i] = 0.0;
    }
    for (int oc = 0; oc < OUT_C; oc++) {
        int cbase = oc * CONV_CH;
        int pbase = oc * POOL_CH;
        for (int py = 0; py < POOL_H; py++) {
            for (int px = 0; px < POOL_W; px++) {
                int pidx = pbase + py * POOL_W + px;
                int arg = pool_arg[pidx];
                int cy = py * 2 + (arg >> 1);
                int cx = px * 2 + (arg & 1);
                int cidx = cbase + cy * CONV_W + cx;
                if (conv_out[cidx] > 0.0) {
                    dconv[cidx] = dpool[pidx];
                }
            }
        }
    }
}

static void conv2d_bwd(const double *img, const double *dconv, double *grads) {
    for (int oc = 0; oc < OUT_C; oc++) {
        int cbase = oc * CONV_CH;
        int wbase = OFF_WC + oc * 9;
        double gb = 0.0;
        for (int oy = 0; oy < CONV_H; oy++) {
            for (int ox = 0; ox < CONV_W; ox++) {
                double dc = dconv[cbase + oy * CONV_W + ox];
                if (dc != 0.0) {
                    gb = gb + dc;
                    for (int ky = 0; ky < 3; ky++) {
                        int row = (oy + ky) * IMG_W + ox;
                        int krow = wbase + ky * 3;
                        grads[krow] = grads[krow] + dc * img[row];
                        grads[krow + 1] = grads[krow + 1] + dc * img[row + 1];
                        grads[krow + 2] = grads[krow + 2] + dc * img[row + 2];
                    }
                }
            }
        }
        grads[OFF_BC + oc] = grads[OFF_BC + oc] + gb;
    }
}

static void sgd_momentum_step(double *params, double *vel, const double *grads) {
    for (int i = 0; i < N_PARAMS; i++) {
        double v = MOMENTUM * vel[i] + grads[i];
        vel[i] = v;
        params[i] = params[i] - LR * v;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int batches = scale * 8;

    double *imgs = (double *)malloc((size_t)(BATCH_SIZE * IMG_SZ) * sizeof(double));
    int *labels = (int *)malloc((size_t)BATCH_SIZE * sizeof(int));
    double *params = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *vel = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *grads = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *conv_out = (double *)calloc((size_t)CONV_SZ, sizeof(double));
    double *pool_out = (double *)calloc((size_t)FLAT_DIM, sizeof(double));
    int *pool_arg = (int *)calloc((size_t)FLAT_DIM, sizeof(int));
    double *dz = (double *)calloc((size_t)NUM_CLASSES, sizeof(double));
    double *dpool = (double *)calloc((size_t)FLAT_DIM, sizeof(double));
    double *dconv = (double *)calloc((size_t)CONV_SZ, sizeof(double));

    build_dataset(imgs, labels);
    init_params(params);

    double init_loss = 0.0;
    double prev_loss = 0.0;
    double final_loss = 0.0;
    int mono_dec = 1;
    int final_correct = 0;

    for (int b = 0; b < batches; b++) {
        for (int i = 0; i < N_PARAMS; i++) {
            grads[i] = 0.0;
        }
        double loss_sum = 0.0;
        int correct = 0;
        for (int s = 0; s < BATCH_SIZE; s++) {
            const double *img = imgs + s * IMG_SZ;
            conv2d_relu_fwd(img, params, conv_out);
            maxpool2x2_fwd(conv_out, pool_out, pool_arg);
            SampleRes sr = dense_softmax_fwd(pool_out, params, labels[s], dz);
            loss_sum = loss_sum + sr.loss;
            correct = correct + sr.correct;
            dense_bwd(pool_out, params, dz, grads, dpool);
            maxpool_relu_bwd(dpool, pool_arg, conv_out, dconv);
            conv2d_bwd(img, dconv, grads);
        }
        double batch_loss = loss_sum / (double)BATCH_SIZE;
        if (b == 0) {
            init_loss = batch_loss;
        } else if (batch_loss >= prev_loss) {
            mono_dec = 0;
        }
        prev_loss = batch_loss;
        final_loss = batch_loss;
        final_correct = correct;
        sgd_momentum_step(params, vel, grads);
    }

    uint64_t w_hash = fnv64_f64(fnv64_f64(fnv64_arr(params, N_PARAMS), init_loss), final_loss);
    uint64_t g_hash = fnv64_arr(grads, N_PARAMS);
    int acc_pct = (final_correct * 100) / BATCH_SIZE;

    printf("cnn_mnist_train scale=%d batches=%d batch_size=%d img=16x16 classes=%d params=%d\n",
           scale, batches, BATCH_SIZE, NUM_CLASSES, N_PARAMS);
    printf("result init_loss_e6=%lld final_loss_e6=%lld mono_dec=%d acc_pct=%d w_fnv64=%016llx g_fnv64=%016llx\n",
           (long long)quant_round(init_loss, 1.0e6),
           (long long)quant_round(final_loss, 1.0e6),
           mono_dec,
           acc_pct,
           (unsigned long long)w_hash,
           (unsigned long long)g_hash);

    free(imgs);
    free(labels);
    free(params);
    free(vel);
    free(grads);
    free(conv_out);
    free(pool_out);
    free(pool_arg);
    free(dz);
    free(dpool);
    free(dconv);
    return 0;
}
