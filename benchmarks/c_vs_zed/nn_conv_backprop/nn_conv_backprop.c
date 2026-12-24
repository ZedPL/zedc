/* 2D Convolutional Neural Network Forward + Analytical Backprop + AdamW Benchmark (C99 Reference).
 *
 * Architecture: Conv2D(2->4, 3x3, pad=1) -> ReLU -> MaxPool2x2(s=2) -> Linear(256->4) -> MSE Loss
 * Optimizer:    AdamW (lr=0.01, beta1=0.9, beta2=0.999, eps=1e-8, weight_decay=0.01)
 * Scales:       1x = 8 training steps, 8x = 64 training steps (batch=4, in_c=2, out_c=4, 16x16)
 * Parity:       Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BATCH = 4,
    N_BATCHES = 4,
    N_SAMPLES = 16,
    IN_C = 2,
    OUT_C = 4,
    H_IN = 16,
    W_IN = 16,
    H_POOL = 8,
    W_POOL = 8,
    FLAT_DIM = 256,
    OUT_DIM = 4,
    OFF_WC = 0,
    OFF_BC = 72,
    OFF_WL = 76,
    OFF_BL = 1100,
    N_PARAMS = 1104
};

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483648LL;
}

static uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    uint32_t lo = (uint32_t)(bits & 0xFFFFFFFFu);
    uint32_t hi = (uint32_t)(bits >> 32);
    h = fnv64_byte(h, lo & 0xFFu);
    h = fnv64_byte(h, (lo >> 8) & 0xFFu);
    h = fnv64_byte(h, (lo >> 16) & 0xFFu);
    h = fnv64_byte(h, (lo >> 24) & 0xFFu);
    h = fnv64_byte(h, hi & 0xFFu);
    h = fnv64_byte(h, (hi >> 8) & 0xFFu);
    h = fnv64_byte(h, (hi >> 16) & 0xFFu);
    h = fnv64_byte(h, (hi >> 24) & 0xFFu);
    return h;
}

static uint64_t fnv64_arr(uint64_t h, const double *a, int len) {
    for (int i = 0; i < len; i++) {
        h = fnv64_f64(h, a[i]);
    }
    return h;
}

static int64_t round_i64(double x) {
    return (int64_t)(x + 0.5);
}

static void init_dataset(double *xs, double *ys) {
    int64_t seed = 4242421LL;
    for (int s = 0; s < N_SAMPLES; s++) {
        int cls = s % OUT_DIM;
        int cy = 4 + (cls / 2) * 8;
        int cx = 4 + (cls % 2) * 8;
        for (int c = 0; c < IN_C; c++) {
            for (int y = 0; y < H_IN; y++) {
                for (int x = 0; x < W_IN; x++) {
                    seed = lcg_next(seed);
                    double noise = (double)((seed % 201LL) - 100LL) * 0.001;
                    int dy = y - cy;
                    int dx = x - cx;
                    int d2 = dy * dy + dx * dx;
                    double sig = 0.0;
                    if (c == 0) {
                        sig = (d2 <= 16) ? (1.0 - (double)d2 * 0.05) : 0.0;
                    } else {
                        sig = ((y + x + cls) % 4 == 0) ? 0.5 : -0.25;
                    }
                    int idx = ((s * IN_C + c) * H_IN + y) * W_IN + x;
                    xs[idx] = sig + noise;
                }
            }
        }
        for (int o = 0; o < OUT_DIM; o++) {
            ys[s * OUT_DIM + o] = (o == cls) ? 1.0 : 0.0;
        }
    }
}

static void init_params(double *params) {
    int64_t seed = 13371337LL;
    for (int i = 0; i < N_PARAMS; i++) {
        if (i < OFF_BC) {
            seed = lcg_next(seed);
            params[i] = (double)((seed % 2001LL) - 1000LL) * 0.0002;
        } else if (i < OFF_WL) {
            params[i] = 0.0;
        } else if (i < OFF_BL) {
            seed = lcg_next(seed);
            params[i] = (double)((seed % 2001LL) - 1000LL) * 0.00005;
        } else {
            params[i] = 0.0;
        }
    }
}

static void conv2d_relu_fwd(
    const double *xs,
    int sample_off,
    const double *params,
    double *conv_out
) {
    for (int b = 0; b < BATCH; b++) {
        int s = sample_off + b;
        for (int oc = 0; oc < OUT_C; oc++) {
            double bias = params[OFF_BC + oc];
            for (int y = 0; y < H_IN; y++) {
                for (int x = 0; x < W_IN; x++) {
                    double acc = bias;
                    for (int ic = 0; ic < IN_C; ic++) {
                        for (int ky = 0; ky < 3; ky++) {
                            int iy = y + ky - 1;
                            if (iy >= 0 && iy < H_IN) {
                                for (int kx = 0; kx < 3; kx++) {
                                    int ix = x + kx - 1;
                                    if (ix >= 0 && ix < W_IN) {
                                        int x_idx = ((s * IN_C + ic) * H_IN + iy) * W_IN + ix;
                                        int w_idx = OFF_WC + ((oc * IN_C + ic) * 3 + ky) * 3 + kx;
                                        acc = acc + xs[x_idx] * params[w_idx];
                                    }
                                }
                            }
                        }
                    }
                    int o_idx = ((b * OUT_C + oc) * H_IN + y) * W_IN + x;
                    conv_out[o_idx] = (acc > 0.0) ? acc : 0.0;
                }
            }
        }
    }
}

static void maxpool2x2_fwd(
    const double *conv_out,
    double *pool_out,
    int *pool_arg
) {
    for (int b = 0; b < BATCH; b++) {
        for (int oc = 0; oc < OUT_C; oc++) {
            for (int py = 0; py < H_POOL; py++) {
                for (int px = 0; px < W_POOL; px++) {
                    int y0 = py * 2;
                    int x0 = px * 2;
                    int cbase = (b * OUT_C + oc) * H_IN;
                    double v0 = conv_out[(cbase + y0) * W_IN + x0];
                    double v1 = conv_out[(cbase + y0) * W_IN + (x0 + 1)];
                    double v2 = conv_out[(cbase + (y0 + 1)) * W_IN + x0];
                    double v3 = conv_out[(cbase + (y0 + 1)) * W_IN + (x0 + 1)];
                    double best_v = v0;
                    int best_k = 0;
                    if (v1 > best_v) {
                        best_v = v1;
                        best_k = 1;
                    }
                    if (v2 > best_v) {
                        best_v = v2;
                        best_k = 2;
                    }
                    if (v3 > best_v) {
                        best_v = v3;
                        best_k = 3;
                    }
                    int pidx = ((b * OUT_C + oc) * H_POOL + py) * W_POOL + px;
                    pool_out[pidx] = best_v;
                    pool_arg[pidx] = best_k;
                }
            }
        }
    }
}

static double linear_mse_fwd(
    const double *pool_out,
    const double *params,
    const double *ys,
    int sample_off,
    double *dpred
) {
    double inv_n = 1.0 / (double)(BATCH * OUT_DIM);
    double loss_sum = 0.0;
    for (int b = 0; b < BATCH; b++) {
        int s = sample_off + b;
        for (int o = 0; o < OUT_DIM; o++) {
            double acc = params[OFF_BL + o];
            for (int f = 0; f < FLAT_DIM; f++) {
                acc = acc + pool_out[b * FLAT_DIM + f] * params[OFF_WL + o * FLAT_DIM + f];
            }
            double diff = acc - ys[s * OUT_DIM + o];
            loss_sum = loss_sum + diff * diff;
            dpred[b * OUT_DIM + o] = (2.0 * inv_n) * diff;
        }
    }
    return loss_sum * inv_n;
}

static void linear_bwd(
    const double *pool_out,
    const double *params,
    const double *dpred,
    double *grads,
    double *dpool
) {
    for (int o = 0; o < OUT_DIM; o++) {
        double gb = 0.0;
        for (int b = 0; b < BATCH; b++) {
            gb = gb + dpred[b * OUT_DIM + o];
        }
        grads[OFF_BL + o] = gb;
        for (int f = 0; f < FLAT_DIM; f++) {
            double gw = 0.0;
            for (int b = 0; b < BATCH; b++) {
                gw = gw + dpred[b * OUT_DIM + o] * pool_out[b * FLAT_DIM + f];
            }
            grads[OFF_WL + o * FLAT_DIM + f] = gw;
        }
    }
    for (int b = 0; b < BATCH; b++) {
        for (int f = 0; f < FLAT_DIM; f++) {
            double dp = 0.0;
            for (int o = 0; o < OUT_DIM; o++) {
                dp = dp + dpred[b * OUT_DIM + o] * params[OFF_WL + o * FLAT_DIM + f];
            }
            dpool[b * FLAT_DIM + f] = dp;
        }
    }
}

static void conv2d_bwd(
    const double *xs,
    int sample_off,
    const double *conv_out,
    const int *pool_arg,
    const double *dpool,
    double *grads
) {
    for (int oc = 0; oc < OUT_C; oc++) {
        double gb = 0.0;
        for (int b = 0; b < BATCH; b++) {
            for (int py = 0; py < H_POOL; py++) {
                for (int px = 0; px < W_POOL; px++) {
                    int pidx = ((b * OUT_C + oc) * H_POOL + py) * W_POOL + px;
                    int k = pool_arg[pidx];
                    int y = py * 2 + (k / 2);
                    int x = px * 2 + (k % 2);
                    int cidx = ((b * OUT_C + oc) * H_IN + y) * W_IN + x;
                    if (conv_out[cidx] > 0.0) {
                        gb = gb + dpool[pidx];
                    }
                }
            }
        }
        grads[OFF_BC + oc] = gb;
        for (int ic = 0; ic < IN_C; ic++) {
            for (int ky = 0; ky < 3; ky++) {
                for (int kx = 0; kx < 3; kx++) {
                    double gw = 0.0;
                    for (int b = 0; b < BATCH; b++) {
                        int s = sample_off + b;
                        for (int py = 0; py < H_POOL; py++) {
                            for (int px = 0; px < W_POOL; px++) {
                                int pidx = ((b * OUT_C + oc) * H_POOL + py) * W_POOL + px;
                                int k = pool_arg[pidx];
                                int y = py * 2 + (k / 2);
                                int x = px * 2 + (k % 2);
                                int cidx = ((b * OUT_C + oc) * H_IN + y) * W_IN + x;
                                if (conv_out[cidx] > 0.0) {
                                    int iy = y + ky - 1;
                                    int ix = x + kx - 1;
                                    if (iy >= 0 && iy < H_IN && ix >= 0 && ix < W_IN) {
                                        int x_idx = ((s * IN_C + ic) * H_IN + iy) * W_IN + ix;
                                        gw = gw + dpool[pidx] * xs[x_idx];
                                    }
                                }
                            }
                        }
                    }
                    grads[OFF_WC + ((oc * IN_C + ic) * 3 + ky) * 3 + kx] = gw;
                }
            }
        }
    }
}

static void adamw_step(
    double *params,
    const double *grads,
    double *m_buf,
    double *v_buf,
    double b1_pow,
    double b2_pow
) {
    double lr = 0.01;
    double beta1 = 0.9;
    double beta2 = 0.999;
    double eps = 1.0e-8;
    double wd = 0.01;
    double bc1 = 1.0 - b1_pow;
    double bc2 = 1.0 - b2_pow;
    for (int i = 0; i < N_PARAMS; i++) {
        double g = grads[i];
        double m_new = beta1 * m_buf[i] + (1.0 - beta1) * g;
        double v_new = beta2 * v_buf[i] + (1.0 - beta2) * (g * g);
        m_buf[i] = m_new;
        v_buf[i] = v_new;
        double m_hat = m_new / bc1;
        double v_hat = v_new / bc2;
        double w = params[i];
        int is_w = (i < OFF_BC) || (i >= OFF_WL && i < OFF_BL);
        double decay = is_w ? (lr * wd * w) : 0.0;
        params[i] = w - decay - lr * m_hat / (sqrt(v_hat) + eps);
    }
}

static double l2_norm(const double *a, int len) {
    double s = 0.0;
    for (int i = 0; i < len; i++) {
        s = s + a[i] * a[i];
    }
    return sqrt(s);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    long long acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (long long)(s[i] - '0');
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = 8 * scale;

    static double xs[N_SAMPLES * IN_C * H_IN * W_IN];
    static double ys[N_SAMPLES * OUT_DIM];
    static double params[N_PARAMS];
    static double grads[N_PARAMS];
    static double m_buf[N_PARAMS];
    static double v_buf[N_PARAMS];
    static double conv_out[BATCH * OUT_C * H_IN * W_IN];
    static double pool_out[BATCH * FLAT_DIM];
    static int pool_arg[BATCH * FLAT_DIM];
    static double dpred[BATCH * OUT_DIM];
    static double dpool[BATCH * FLAT_DIM];

    init_dataset(xs, ys);
    init_params(params);
    memset(m_buf, 0, sizeof(m_buf));
    memset(v_buf, 0, sizeof(v_buf));

    double b1_pow = 1.0;
    double b2_pow = 1.0;
    double init_loss = 0.0;
    double final_loss = 0.0;

    for (int step = 0; step < steps; step++) {
        int sample_off = (step % N_BATCHES) * BATCH;
        conv2d_relu_fwd(xs, sample_off, params, conv_out);
        maxpool2x2_fwd(conv_out, pool_out, pool_arg);
        double loss = linear_mse_fwd(pool_out, params, ys, sample_off, dpred);
        if (step == 0) {
            init_loss = loss;
        }
        final_loss = loss;
        linear_bwd(pool_out, params, dpred, grads, dpool);
        conv2d_bwd(xs, sample_off, conv_out, pool_arg, dpool, grads);
        b1_pow = b1_pow * 0.9;
        b2_pow = b2_pow * 0.999;
        adamw_step(params, grads, m_buf, v_buf, b1_pow, b2_pow);
    }

    double weight_l2 = l2_norm(params, N_PARAMS);
    double grad_norm = l2_norm(grads, N_PARAMS);
    uint64_t h_w = fnv64_arr(FNV64_OFFSET, params, N_PARAMS);

    printf("nn_conv_backprop scale=%d steps=%d batch=%d in_c=%d out_c=%d img=%dx%d params=%d\n",
           scale, steps, BATCH, IN_C, OUT_C, H_IN, W_IN, N_PARAMS);
    printf("init_loss_e6=%lld final_loss_e6=%lld\n",
           (long long)round_i64(init_loss * 1.0e6),
           (long long)round_i64(final_loss * 1.0e6));
    printf("weight_l2_e6=%lld grad_norm_e6=%lld\n",
           (long long)round_i64(weight_l2 * 1.0e6),
           (long long)round_i64(grad_norm * 1.0e6));
    printf("weights_fnv64=%016llx\n", (unsigned long long)h_w);
    return 0;
}
