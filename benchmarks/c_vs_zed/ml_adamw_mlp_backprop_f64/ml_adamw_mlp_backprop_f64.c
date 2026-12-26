/*
 * 3-Layer MLP Forward + Backprop + AdamW Decoupled Weight Decay Benchmark (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - Architecture: 64 -> 128 (LeakyReLU) -> 64 (LeakyReLU) -> 16 (Softmax + Cross-Entropy)
 *   - Total parameters: 17,616 f64 values (W1, b1, W2, b2, W3, b3 in flat buffers)
 *   - Mini-batch size: BATCH = 32, training steps: N_STEPS = 64
 *   - Per-step pipeline:
 *       1. Deterministic synthetic multi-class mini-batch generation
 *       2. 3-layer MLP forward pass + numerically stable Softmax + Cross-Entropy loss
 *       3. Full reverse-mode backpropagation for dW3/db3, dW2/db2, dW1/db1
 *       4. AdamW update with bias-corrected moments and decoupled weight decay on weights
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-ffp-contract=off)
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum over step losses and final state
 *
 * Bit-exact parity with Pure Zed (`ml_adamw_mlp_backprop_f64.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    D_IN = 64,
    D_H1 = 128,
    D_H2 = 64,
    D_OUT = 16,
    BATCH = 32,
    N_STEPS = 64,
    W1_OFF = 0,
    W1_LEN = D_H1 * D_IN,
    B1_OFF = W1_OFF + W1_LEN,
    B1_LEN = D_H1,
    W2_OFF = B1_OFF + B1_LEN,
    W2_LEN = D_H2 * D_H1,
    B2_OFF = W2_OFF + W2_LEN,
    B2_LEN = D_H2,
    W3_OFF = B2_OFF + B2_LEN,
    W3_LEN = D_OUT * D_H2,
    B3_OFF = W3_OFF + W3_LEN,
    B3_LEN = D_OUT,
    N_PARAMS = B3_OFF + B3_LEN
};

static const double LEAKY = 0.01;
static const double INV_BATCH = 0.03125;
static const double LR = 0.003;
static const double BETA1 = 0.9;
static const double BETA2 = 0.999;
static const double ONE_MINUS_B1 = 0.1;
static const double ONE_MINUS_B2 = 0.001;
static const double EPS = 1.0e-8;
static const double WD = 0.01;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;
static const int64_t INIT_SEED = 75013LL;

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
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0
                       + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0
                       + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0
               + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc = acc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static double fast_log(double x) {
    if (x <= 0.0) {
        return -100.0;
    }
    double m = x;
    int64_t k = 0;
    while (m >= 1.4142135623730951) {
        m = m * 0.5;
        k = k + 1;
    }
    while (m < 0.7071067811865476) {
        m = m * 2.0;
        k = k - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double poly = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0
                  + u2 * (1.0 / 7.0 + u2 * (1.0 / 9.0 + u2 * (1.0 / 11.0)))));
    return 2.0 * u * poly + (double)k * 0.6931471805599453;
}

static double fast_sqrt(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double m = x;
    double scale = 1.0;
    while (m >= 2.0) {
        m = m * 0.25;
        scale = scale * 2.0;
    }
    while (m < 0.5) {
        m = m * 4.0;
        scale = scale * 0.5;
    }
    double g = 0.5 * (m + 1.0);
    for (int i = 0; i < 6; i++) {
        g = 0.5 * (g + m / g);
    }
    return g * scale;
}

static uint64_t f64_to_u64_bits(double x) {
    if (x == 0.0) {
        return 0ULL;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static uint64_t fnv64_mix_u64(uint64_t h, uint64_t w) {
    return (h ^ w) * FNV64_PRIME;
}

static uint64_t fnv64_f64_slice(uint64_t h, const double *arr, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_mix_u64(h, f64_to_u64_bits(arr[i]));
    }
    return h;
}

static int64_t init_weights(double *params, int off, int len, int64_t seed, double scale) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        params[off + i] = u * scale;
    }
    return s;
}

static int64_t gen_batch(double *x, int *y, int64_t seed) {
    int64_t s = seed;
    for (int b = 0; b < BATCH; b++) {
        s = lcg_next(s);
        int cls = (int)(s & 15LL);
        y[b] = cls;
        for (int i = 0; i < D_IN; i++) {
            s = lcg_next(s);
            double noise = ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 0.5;
            double sig = (i % D_OUT == cls) ? 0.35 : -0.05;
            x[b * D_IN + i] = noise + sig;
        }
    }
    return s;
}

static void linear_fwd_act(
    const double *in_buf,
    const double *params,
    int w_off,
    int b_off,
    double *z_out,
    double *h_out,
    int in_dim,
    int out_dim,
    int use_act
) {
    for (int b = 0; b < BATCH; b++) {
        int in_row = b * in_dim;
        int out_row = b * out_dim;
        for (int o = 0; o < out_dim; o++) {
            int w_row = w_off + o * in_dim;
            double acc = params[b_off + o];
            for (int i = 0; i < in_dim; i++) {
                acc = acc + in_buf[in_row + i] * params[w_row + i];
            }
            z_out[out_row + o] = acc;
            if (use_act) {
                h_out[out_row + o] = acc > 0.0 ? acc : LEAKY * acc;
            }
        }
    }
}

static double softmax_ce_bwd(
    const double *z3,
    const int *y,
    double *d3
) {
    double loss_sum = 0.0;
    for (int b = 0; b < BATCH; b++) {
        int row = b * D_OUT;
        double m = z3[row];
        for (int o = 1; o < D_OUT; o++) {
            if (z3[row + o] > m) {
                m = z3[row + o];
            }
        }
        double sum_e = 0.0;
        for (int o = 0; o < D_OUT; o++) {
            double e = fast_exp(z3[row + o] - m);
            d3[row + o] = e;
            sum_e = sum_e + e;
        }
        double inv_sum = 1.0 / sum_e;
        int tgt = y[b];
        loss_sum = loss_sum + (m - z3[row + tgt]) + fast_log(sum_e);
        for (int o = 0; o < D_OUT; o++) {
            double p = d3[row + o] * inv_sum;
            double diff = (o == tgt) ? (p - 1.0) : p;
            d3[row + o] = diff * INV_BATCH;
        }
    }
    return loss_sum * INV_BATCH;
}

static void linear_bwd_params(
    const double *d_out,
    const double *in_act,
    double *grads,
    int w_off,
    int b_off,
    int in_dim,
    int out_dim
) {
    for (int o = 0; o < out_dim; o++) {
        double gb = 0.0;
        for (int b = 0; b < BATCH; b++) {
            gb = gb + d_out[b * out_dim + o];
        }
        grads[b_off + o] = gb;
        int w_row = w_off + o * in_dim;
        for (int i = 0; i < in_dim; i++) {
            double gw = 0.0;
            for (int b = 0; b < BATCH; b++) {
                gw = gw + d_out[b * out_dim + o] * in_act[b * in_dim + i];
            }
            grads[w_row + i] = gw;
        }
    }
}

static void linear_bwd_input(
    const double *d_out,
    const double *params,
    const double *z_in,
    double *d_in,
    int w_off,
    int in_dim,
    int out_dim
) {
    for (int b = 0; b < BATCH; b++) {
        int out_row = b * out_dim;
        int in_row = b * in_dim;
        for (int i = 0; i < in_dim; i++) {
            double acc = 0.0;
            for (int o = 0; o < out_dim; o++) {
                acc = acc + d_out[out_row + o] * params[w_off + o * in_dim + i];
            }
            double z = z_in[in_row + i];
            d_in[in_row + i] = z > 0.0 ? acc : acc * LEAKY;
        }
    }
}

static void adamw_slice(
    double *params,
    const double *grads,
    double *m_buf,
    double *v_buf,
    int off,
    int len,
    double inv_bc1,
    double inv_bc2,
    double wd
) {
    for (int i = 0; i < len; i++) {
        int idx = off + i;
        double g = grads[idx];
        double m = BETA1 * m_buf[idx] + ONE_MINUS_B1 * g;
        double v = BETA2 * v_buf[idx] + ONE_MINUS_B2 * (g * g);
        m_buf[idx] = m;
        v_buf[idx] = v;
        double m_hat = m * inv_bc1;
        double v_hat = v * inv_bc2;
        double p = params[idx];
        double decayed = p - LR * wd * p;
        params[idx] = decayed - LR * m_hat / (fast_sqrt(v_hat) + EPS);
    }
}

int main(void) {
    double *params = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *grads = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *m_buf = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *v_buf = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *x = (double *)calloc((size_t)(BATCH * D_IN), sizeof(double));
    int *y = (int *)calloc((size_t)BATCH, sizeof(int));
    double *z1 = (double *)calloc((size_t)(BATCH * D_H1), sizeof(double));
    double *h1 = (double *)calloc((size_t)(BATCH * D_H1), sizeof(double));
    double *z2 = (double *)calloc((size_t)(BATCH * D_H2), sizeof(double));
    double *h2 = (double *)calloc((size_t)(BATCH * D_H2), sizeof(double));
    double *z3 = (double *)calloc((size_t)(BATCH * D_OUT), sizeof(double));
    double *d3 = (double *)calloc((size_t)(BATCH * D_OUT), sizeof(double));
    double *d2 = (double *)calloc((size_t)(BATCH * D_H2), sizeof(double));
    double *d1 = (double *)calloc((size_t)(BATCH * D_H1), sizeof(double));

    if (!params || !grads || !m_buf || !v_buf || !x || !y || !z1 || !h1
        || !z2 || !h2 || !z3 || !d3 || !d2 || !d1) {
        return 1;
    }

    int64_t seed = INIT_SEED;
    seed = init_weights(params, W1_OFF, W1_LEN, seed, 0.125);
    seed = init_weights(params, W2_OFF, W2_LEN, seed, 0.125);
    seed = init_weights(params, W3_OFF, W3_LEN, seed, 0.125);

    uint64_t fnv = FNV64_OFFSET;
    double b1_pow = 1.0;
    double b2_pow = 1.0;
    double first_loss = 0.0;
    double final_loss = 0.0;

    for (int step = 0; step < N_STEPS; step++) {
        seed = gen_batch(x, y, seed);
        linear_fwd_act(x, params, W1_OFF, B1_OFF, z1, h1, D_IN, D_H1, 1);
        linear_fwd_act(h1, params, W2_OFF, B2_OFF, z2, h2, D_H1, D_H2, 1);
        linear_fwd_act(h2, params, W3_OFF, B3_OFF, z3, z3, D_H2, D_OUT, 0);

        double loss = softmax_ce_bwd(z3, y, d3);
        if (step == 0) {
            first_loss = loss;
        }
        final_loss = loss;
        fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(loss));

        linear_bwd_params(d3, h2, grads, W3_OFF, B3_OFF, D_H2, D_OUT);
        linear_bwd_input(d3, params, z2, d2, W3_OFF, D_H2, D_OUT);
        linear_bwd_params(d2, h1, grads, W2_OFF, B2_OFF, D_H1, D_H2);
        linear_bwd_input(d2, params, z1, d1, W2_OFF, D_H1, D_H2);
        linear_bwd_params(d1, x, grads, W1_OFF, B1_OFF, D_IN, D_H1);

        b1_pow = b1_pow * BETA1;
        b2_pow = b2_pow * BETA2;
        double inv_bc1 = 1.0 / (1.0 - b1_pow);
        double inv_bc2 = 1.0 / (1.0 - b2_pow);

        adamw_slice(params, grads, m_buf, v_buf, W1_OFF, W1_LEN, inv_bc1, inv_bc2, WD);
        adamw_slice(params, grads, m_buf, v_buf, B1_OFF, B1_LEN, inv_bc1, inv_bc2, 0.0);
        adamw_slice(params, grads, m_buf, v_buf, W2_OFF, W2_LEN, inv_bc1, inv_bc2, WD);
        adamw_slice(params, grads, m_buf, v_buf, B2_OFF, B2_LEN, inv_bc1, inv_bc2, 0.0);
        adamw_slice(params, grads, m_buf, v_buf, W3_OFF, W3_LEN, inv_bc1, inv_bc2, WD);
        adamw_slice(params, grads, m_buf, v_buf, B3_OFF, B3_LEN, inv_bc1, inv_bc2, 0.0);
    }

    fnv = fnv64_f64_slice(fnv, params, N_PARAMS);
    fnv = fnv64_f64_slice(fnv, m_buf, N_PARAMS);
    fnv = fnv64_f64_slice(fnv, v_buf, N_PARAMS);

    uint64_t fl_bits = f64_to_u64_bits(first_loss);
    uint64_t el_bits = f64_to_u64_bits(final_loss);
    printf("ml_adamw_mlp_backprop_f64 batch=%d steps=%d params=%d "
           "first_loss_bits=%016llx final_loss_bits=%016llx checksum=%016llx\n",
           BATCH, N_STEPS, N_PARAMS,
           (unsigned long long)fl_bits,
           (unsigned long long)el_bits,
           (unsigned long long)fnv);

    free(params);
    free(grads);
    free(m_buf);
    free(v_buf);
    free(x);
    free(y);
    free(z1);
    free(h1);
    free(z2);
    free(h2);
    free(z3);
    free(d3);
    free(d2);
    free(d1);
    return 0;
}
