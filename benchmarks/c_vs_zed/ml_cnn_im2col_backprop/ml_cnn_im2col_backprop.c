/*
 * 2D Convolution (im2col + GEMM) + ReLU + 2x2 MaxPool + Linear Classifier
 * Forward & Analytic Backward Gradient Descent Benchmark in f64 (C99).
 *
 * Bit-exact C99 counterpart to `ml_cnn_im2col_backprop.zed`.
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    C_IN = 3,
    H_IN = 16,
    W_IN = 16,
    IMG_LEN = 768,
    C_OUT = 8,
    KH = 3,
    KW = 3,
    PAD = 1,
    H_CONV = 16,
    W_CONV = 16,
    N_PATCH = 256,
    K_COL = 27,
    COL_LEN = 6912,
    CONV_LEN = 2048,
    H_POOL = 8,
    W_POOL = 8,
    POOL_LEN = 512,
    N_CLASSES = 6,
    OFF_W_CONV = 0,
    OFF_B_CONV = 216,
    OFF_W_FC = 224,
    OFF_B_FC = 3296,
    P_LEN = 3302,
    BATCH_SIZE = 4,
    STEPS_PER_SCALE = 24,
    LCG_MASK = 2147483647,
    SEED_INIT = 246813579,
    SEED_DATA = 135792468,
    SEED_STRIDE = 26544357
};

static const uint64_t U32_MASK = 4294967295ULL;
static const double LR = 0.08;
static const double MOMENTUM = 0.7;
static const double WEIGHT_DECAY = 1.0e-4;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static double lcg_uniform(int64_t s, double amp) {
    return ((double)(s & LCG_MASK) / 2147483648.0 * 2.0 - 1.0) * amp;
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
                + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1) != 0) {
            acc = acc * base;
        }
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static double fast_log(double x) {
    if (x <= 1.0e-300) {
        return -690.7755278982137;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 2.0) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 1.0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double p1 = 1.0 / 9.0 + t2 * (1.0 / 11.0 + t2 / 13.0);
    double poly = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * p1)));
    return 2.0 * t * poly + (double)e * 0.6931471805599453;
}

static Hash64 hash64_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(h.hi ^ whi) * 435ULL
                    + (xlo & 16777215ULL) * 256ULL
                    + (plo >> 32)) & U32_MASK;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & U32_MASK);
    return out;
}

static Hash64 fnv64_f64_bits(Hash64 h, double x) {
    double ax = fabs_d(x);
    int small = ax < 0.0009765625 && ax > 0.0;
    double m = small ? ax * 1024.0 : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
    uint32_t mhi = (uint32_t)((int64_t)t & 1048575LL);
    uint32_t whi = x == 0.0
        ? 0U
        : ((x < 0.0 ? 2147483648U : 0U) + (uint32_t)e * 1048576U + mhi);
    uint32_t wlo = x == 0.0
        ? 0U
        : (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0) & (int64_t)U32_MASK);
    return fnv64_mix(h, whi, wlo);
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    return fnv64_mix(h, (uint32_t)((uv >> 32) & U32_MASK), (uint32_t)(uv & U32_MASK));
}

static void init_params(double *params) {
    int64_t s = SEED_INIT;
    for (int64_t i = 0; i < P_LEN; ++i) {
        params[i] = 0.0;
    }
    for (int64_t i = 0; i < C_OUT * K_COL; ++i) {
        s = lcg_next(s);
        params[OFF_W_CONV + i] = lcg_uniform(s, 0.25);
    }
    for (int64_t i = 0; i < N_CLASSES * POOL_LEN; ++i) {
        s = lcg_next(s);
        params[OFF_W_FC + i] = lcg_uniform(s, 0.08);
    }
}

static double pattern_pixel(int64_t cls, int64_t c, int64_t y, int64_t x) {
    if (cls == 0) {
        double stripe = (y & 2) == 0 ? 0.8 : -0.4;
        return c == 0 ? stripe : stripe * 0.25;
    }
    if (cls == 1) {
        double stripe = (x & 2) == 0 ? 0.8 : -0.4;
        return c == 1 ? stripe : stripe * 0.25;
    }
    if (cls == 2) {
        double chk = ((x + y) & 2) == 0 ? 0.8 : -0.4;
        return c == 2 ? chk : chk * 0.25;
    }
    if (cls == 3) {
        double quad = ((y < 8) == (x < 8)) ? 0.75 : -0.45;
        return c != 2 ? quad : -quad * 0.3;
    }
    if (cls == 4) {
        double box = (y >= 4 && y < 12 && x >= 4 && x < 12) ? 0.85 : -0.35;
        return c != 0 ? box : -box * 0.3;
    }
    int64_t diff = x - y;
    double diag = (diff >= -2 && diff <= 2) ? 0.9 : -0.3;
    return c != 1 ? diag : -diag * 0.25;
}

static int64_t gen_sample(int64_t sample_idx, double *img) {
    int64_t cls = sample_idx % N_CLASSES;
    int64_t s = lcg_next((SEED_DATA + sample_idx * SEED_STRIDE) & LCG_MASK);
    for (int64_t c = 0; c < C_IN; ++c) {
        for (int64_t y = 0; y < H_IN; ++y) {
            for (int64_t x = 0; x < W_IN; ++x) {
                s = lcg_next(s);
                double base = pattern_pixel(cls, c, y, x);
                img[(c * H_IN + y) * W_IN + x] = base + lcg_uniform(s, 0.12);
            }
        }
    }
    return cls;
}

static void im2col_fwd(const double *img, double *col) {
    for (int64_t ic = 0; ic < C_IN; ++ic) {
        for (int64_t ky = 0; ky < KH; ++ky) {
            for (int64_t kx = 0; kx < KW; ++kx) {
                int64_t row = (ic * KH + ky) * KW + kx;
                int64_t row_off = row * N_PATCH;
                for (int64_t oy = 0; oy < H_CONV; ++oy) {
                    int64_t iy = oy + ky - PAD;
                    for (int64_t ox = 0; ox < W_CONV; ++ox) {
                        int64_t ix = ox + kx - PAD;
                        double v = 0.0;
                        if (iy >= 0 && iy < H_IN && ix >= 0 && ix < W_IN) {
                            v = img[(ic * H_IN + iy) * W_IN + ix];
                        }
                        col[row_off + oy * W_CONV + ox] = v;
                    }
                }
            }
        }
    }
}

static void conv_gemm_relu_fwd(
    const double *params,
    const double *col,
    double *conv_out,
    double *relu_out
) {
    for (int64_t oc = 0; oc < C_OUT; ++oc) {
        double bias = params[OFF_B_CONV + oc];
        int64_t w_off = OFF_W_CONV + oc * K_COL;
        int64_t out_off = oc * N_PATCH;
        for (int64_t n = 0; n < N_PATCH; ++n) {
            double acc = bias;
            for (int64_t k = 0; k < K_COL; ++k) {
                acc = acc + params[w_off + k] * col[k * N_PATCH + n];
            }
            conv_out[out_off + n] = acc;
            relu_out[out_off + n] = acc > 0.0 ? acc : 0.0;
        }
    }
}

static void maxpool_fwd(
    const double *relu_out,
    double *pool_out,
    int64_t *pool_argmax
) {
    for (int64_t oc = 0; oc < C_OUT; ++oc) {
        int64_t c_base = oc * N_PATCH;
        int64_t p_base = oc * H_POOL * W_POOL;
        for (int64_t py = 0; py < H_POOL; ++py) {
            for (int64_t px = 0; px < W_POOL; ++px) {
                int64_t i00 = c_base + (py * 2) * W_CONV + (px * 2);
                int64_t i01 = i00 + 1;
                int64_t i10 = i00 + W_CONV;
                int64_t i11 = i10 + 1;
                double best_v = relu_out[i00];
                int64_t best_i = i00;
                if (relu_out[i01] > best_v) {
                    best_v = relu_out[i01];
                    best_i = i01;
                }
                if (relu_out[i10] > best_v) {
                    best_v = relu_out[i10];
                    best_i = i10;
                }
                if (relu_out[i11] > best_v) {
                    best_v = relu_out[i11];
                    best_i = i11;
                }
                int64_t p_idx = p_base + py * W_POOL + px;
                pool_out[p_idx] = best_v;
                pool_argmax[p_idx] = best_i;
            }
        }
    }
}

static void linear_softmax_fwd(
    const double *params,
    const double *pool_out,
    int64_t label,
    double *prob,
    double *loss_out,
    int64_t *pred_out
) {
    double logits[N_CLASSES];
    double max_l = -1.0e30;
    int64_t pred = 0;
    for (int64_t c = 0; c < N_CLASSES; ++c) {
        double acc = params[OFF_B_FC + c];
        int64_t w_off = OFF_W_FC + c * POOL_LEN;
        for (int64_t j = 0; j < POOL_LEN; ++j) {
            acc = acc + params[w_off + j] * pool_out[j];
        }
        logits[c] = acc;
        if (c == 0 || acc > max_l) {
            max_l = acc;
            pred = c;
        }
    }
    double sum_e = 0.0;
    for (int64_t c = 0; c < N_CLASSES; ++c) {
        double e = fast_exp(logits[c] - max_l);
        prob[c] = e;
        sum_e = sum_e + e;
    }
    for (int64_t c = 0; c < N_CLASSES; ++c) {
        prob[c] = prob[c] / sum_e;
    }
    *loss_out = 0.0 - fast_log(prob[label]);
    *pred_out = pred;
}

static void linear_bwd(
    const double *params,
    const double *pool_out,
    const double *prob,
    int64_t label,
    double inv_batch,
    double *grad,
    double *dpool
) {
    double dlogits[N_CLASSES];
    for (int64_t c = 0; c < N_CLASSES; ++c) {
        double tgt = c == label ? 1.0 : 0.0;
        dlogits[c] = (prob[c] - tgt) * inv_batch;
        grad[OFF_B_FC + c] = grad[OFF_B_FC + c] + dlogits[c];
        int64_t w_off = OFF_W_FC + c * POOL_LEN;
        for (int64_t j = 0; j < POOL_LEN; ++j) {
            grad[w_off + j] = grad[w_off + j] + dlogits[c] * pool_out[j];
        }
    }
    for (int64_t j = 0; j < POOL_LEN; ++j) {
        double acc = 0.0;
        for (int64_t c = 0; c < N_CLASSES; ++c) {
            acc = acc + params[OFF_W_FC + c * POOL_LEN + j] * dlogits[c];
        }
        dpool[j] = acc;
    }
}

static void maxpool_relu_bwd(
    const double *conv_out,
    const int64_t *pool_argmax,
    const double *dpool,
    double *dconv
) {
    for (int64_t i = 0; i < CONV_LEN; ++i) {
        dconv[i] = 0.0;
    }
    for (int64_t p = 0; p < POOL_LEN; ++p) {
        int64_t idx = pool_argmax[p];
        dconv[idx] = dconv[idx] + dpool[p];
    }
    for (int64_t i = 0; i < CONV_LEN; ++i) {
        if (conv_out[i] <= 0.0) {
            dconv[i] = 0.0;
        }
    }
}

static void conv_gemm_bwd(
    const double *params,
    const double *col,
    const double *dconv,
    double *grad,
    double *dcol
) {
    for (int64_t oc = 0; oc < C_OUT; ++oc) {
        int64_t dc_off = oc * N_PATCH;
        double b_acc = 0.0;
        for (int64_t n = 0; n < N_PATCH; ++n) {
            b_acc = b_acc + dconv[dc_off + n];
        }
        grad[OFF_B_CONV + oc] = grad[OFF_B_CONV + oc] + b_acc;
        int64_t w_off = OFF_W_CONV + oc * K_COL;
        for (int64_t k = 0; k < K_COL; ++k) {
            int64_t col_off = k * N_PATCH;
            double w_acc = 0.0;
            for (int64_t n = 0; n < N_PATCH; ++n) {
                w_acc = w_acc + dconv[dc_off + n] * col[col_off + n];
            }
            grad[w_off + k] = grad[w_off + k] + w_acc;
        }
    }
    for (int64_t k = 0; k < K_COL; ++k) {
        int64_t dcol_off = k * N_PATCH;
        for (int64_t n = 0; n < N_PATCH; ++n) {
            double acc = 0.0;
            for (int64_t oc = 0; oc < C_OUT; ++oc) {
                acc = acc + params[OFF_W_CONV + oc * K_COL + k] * dconv[oc * N_PATCH + n];
            }
            dcol[dcol_off + n] = acc;
        }
    }
}

static double col2im_bwd(const double *dcol, double *dx) {
    for (int64_t i = 0; i < IMG_LEN; ++i) {
        dx[i] = 0.0;
    }
    for (int64_t ic = 0; ic < C_IN; ++ic) {
        for (int64_t ky = 0; ky < KH; ++ky) {
            for (int64_t kx = 0; kx < KW; ++kx) {
                int64_t row_off = ((ic * KH + ky) * KW + kx) * N_PATCH;
                for (int64_t oy = 0; oy < H_CONV; ++oy) {
                    int64_t iy = oy + ky - PAD;
                    if (iy >= 0 && iy < H_IN) {
                        for (int64_t ox = 0; ox < W_CONV; ++ox) {
                            int64_t ix = ox + kx - PAD;
                            if (ix >= 0 && ix < W_IN) {
                                int64_t idx = (ic * H_IN + iy) * W_IN + ix;
                                dx[idx] = dx[idx] + dcol[row_off + oy * W_CONV + ox];
                            }
                        }
                    }
                }
            }
        }
    }
    double energy = 0.0;
    for (int64_t i = 0; i < IMG_LEN; ++i) {
        energy = energy + dx[i] * dx[i];
    }
    return energy;
}

static double sgd_step(double *params, const double *grad, double *vel) {
    double gnorm_sq = 0.0;
    for (int64_t i = 0; i < P_LEN; ++i) {
        double g = grad[i];
        gnorm_sq = gnorm_sq + g * g;
        double g_eff = g + WEIGHT_DECAY * params[i];
        double v = MOMENTUM * vel[i] + g_eff;
        vel[i] = v;
        params[i] = params[i] - LR * v;
    }
    return sqrt(gnorm_sq);
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_steps = STEPS_PER_SCALE * scale;
    int64_t total_samples = total_steps * BATCH_SIZE;
    double inv_batch = 1.0 / (double)BATCH_SIZE;

    double *params = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *grad = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *vel = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *img = (double *)calloc((size_t)IMG_LEN, sizeof(double));
    double *col = (double *)calloc((size_t)COL_LEN, sizeof(double));
    double *conv_out = (double *)calloc((size_t)CONV_LEN, sizeof(double));
    double *relu_out = (double *)calloc((size_t)CONV_LEN, sizeof(double));
    double *pool_out = (double *)calloc((size_t)POOL_LEN, sizeof(double));
    int64_t *pool_argmax = (int64_t *)calloc((size_t)POOL_LEN, sizeof(int64_t));
    double *prob = (double *)calloc((size_t)N_CLASSES, sizeof(double));
    double *dpool = (double *)calloc((size_t)POOL_LEN, sizeof(double));
    double *dconv = (double *)calloc((size_t)CONV_LEN, sizeof(double));
    double *dcol = (double *)calloc((size_t)COL_LEN, sizeof(double));
    double *dx = (double *)calloc((size_t)IMG_LEN, sizeof(double));

    init_params(params);

    double init_loss = 0.0;
    double final_loss = 0.0;
    double dx_energy_sum = 0.0;
    double last_gnorm = 0.0;
    int64_t total_correct = 0;

    for (int64_t step = 0; step < total_steps; ++step) {
        for (int64_t i = 0; i < P_LEN; ++i) {
            grad[i] = 0.0;
        }
        double batch_loss = 0.0;
        for (int64_t b = 0; b < BATCH_SIZE; ++b) {
            int64_t sample_idx = step * BATCH_SIZE + b;
            int64_t label = gen_sample(sample_idx, img);
            im2col_fwd(img, col);
            conv_gemm_relu_fwd(params, col, conv_out, relu_out);
            maxpool_fwd(relu_out, pool_out, pool_argmax);
            double loss = 0.0;
            int64_t pred = 0;
            linear_softmax_fwd(params, pool_out, label, prob, &loss, &pred);
            batch_loss = batch_loss + loss;
            if (pred == label) {
                total_correct = total_correct + 1;
            }
            linear_bwd(params, pool_out, prob, label, inv_batch, grad, dpool);
            maxpool_relu_bwd(conv_out, pool_argmax, dpool, dconv);
            conv_gemm_bwd(params, col, dconv, grad, dcol);
            dx_energy_sum = dx_energy_sum + col2im_bwd(dcol, dx);
        }
        double avg_loss = batch_loss * inv_batch;
        if (step == 0) {
            init_loss = avg_loss;
        }
        final_loss = avg_loss;
        last_gnorm = sgd_step(params, grad, vel);
    }

    Hash64 h = hash64_init();
    for (int64_t i = 0; i < P_LEN; ++i) {
        h = fnv64_f64_bits(h, params[i]);
    }
    h = fnv64_f64_bits(h, init_loss);
    h = fnv64_f64_bits(h, final_loss);
    h = fnv64_f64_bits(h, dx_energy_sum);
    h = fnv64_f64_bits(h, last_gnorm);
    h = fnv64_i64(h, total_correct);
    h = fnv64_i64(h, total_samples);

    int64_t init_loss_e6 = round_i64(init_loss * 1.0e6);
    int64_t final_loss_e6 = round_i64(final_loss * 1.0e6);
    int64_t dx_energy_e6 = round_i64(dx_energy_sum * 1.0e6);
    int64_t gnorm_e6 = round_i64(last_gnorm * 1.0e6);
    int64_t ok = (final_loss < init_loss && final_loss > 0.0 && dx_energy_sum > 0.0
                  && last_gnorm > 0.0 && total_correct > 0)
                     ? 1
                     : 0;

    printf(
        "ml_cnn_im2col_backprop scale=%" PRId64 " steps=%" PRId64 " samples=%" PRId64
        " params=%" PRId64 " init_loss_e6=%" PRId64 " final_loss_e6=%" PRId64
        " correct=%" PRId64 " dx_energy_e6=%" PRId64 " gnorm_e6=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_steps,
        total_samples,
        (int64_t)P_LEN,
        init_loss_e6,
        final_loss_e6,
        total_correct,
        dx_energy_e6,
        gnorm_e6,
        ok,
        h.hi,
        h.lo
    );

    free(params);
    free(grad);
    free(vel);
    free(img);
    free(col);
    free(conv_out);
    free(relu_out);
    free(pool_out);
    free(pool_argmax);
    free(prob);
    free(dpool);
    free(dconv);
    free(dcol);
    free(dx);

    return ok ? 0 : 1;
}
