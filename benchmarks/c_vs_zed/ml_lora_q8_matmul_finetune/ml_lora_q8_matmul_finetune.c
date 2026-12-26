// Quantized INT8/Q8_0 base weight + FP64 LoRA low-rank adapter forward/backward/SGD
// fine-tuning benchmark (C99 reference, bit-exact IEEE-754 parity with Pure Zed).
//
// Two-layer Q8_0 quantized MLP (d_in=64, d_hid=128, d_out=64, q8_blk=32) with frozen
// symmetric per-block INT8 base weights (W1_q8, W2_q8) and trainable FP64 LoRA adapters
// (A1, B1, A2, B2; r=8, alpha=16), LeakyReLU activation, MSE loss, analytic backprop
// through transposed Q8_0 weights, global gradient clipping, and momentum SGD.

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    D_IN = 64,
    D_HID = 128,
    D_OUT = 64,
    LORA_R = 8,
    Q8_BLK = 32,
    BATCH = 8,
    STEPS_PER_SCALE = 24,

    W1_LEN = D_HID * D_IN,
    W2_LEN = D_OUT * D_HID,
    W1_BLKS = W1_LEN / Q8_BLK,
    W2_BLKS = W2_LEN / Q8_BLK,

    OFF_A1 = 0,
    OFF_B1 = LORA_R * D_IN,
    OFF_A2 = OFF_B1 + D_HID * LORA_R,
    OFF_B2 = OFF_A2 + LORA_R * D_HID,
    P_LEN = OFF_B2 + D_OUT * LORA_R,

    WS_X = 0,
    WS_H1 = WS_X + D_IN,
    WS_Z1 = WS_H1 + LORA_R,
    WS_A1 = WS_Z1 + D_HID,
    WS_H2 = WS_A1 + D_HID,
    WS_Y2 = WS_H2 + LORA_R,
    WS_TGT = WS_Y2 + D_OUT,
    WS_DY2 = WS_TGT + D_OUT,
    WS_DH2 = WS_DY2 + D_OUT,
    WS_DA1 = WS_DH2 + LORA_R,
    WS_DZ1 = WS_DA1 + D_HID,
    WS_DH1 = WS_DZ1 + D_HID,
    WS_LEN = WS_DH1 + LORA_R
};

static const double LORA_SCALE = 2.0; // alpha=16, r=8
static const double LEAKY_SLOPE = 0.1;
static const double LR_INIT = 0.5;
static const double MOMENTUM = 0.8;
static const double WEIGHT_DECAY = 1.0e-4;
static const double GRAD_CLIP = 2.0;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? -x : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double lcg_uniform(int64_t s, double amp) {
    return ((double)(s & 2147483647LL) / 2147483648.0 * 2.0 - 1.0) * amp;
}

static uint64_t fnv64_mix(uint64_t h, uint64_t w) {
    return (h ^ w) * 1099511628211ULL;
}

static uint64_t fnv64_f64_range(uint64_t h, const double *a, int off, int len) {
    for (int i = 0; i < len; i++) {
        double v = a[off + i];
        if (v == 0.0) {
            v = 0.0;
        }
        uint64_t bits = 0;
        memcpy(&bits, &v, sizeof(bits));
        h = fnv64_mix(h, bits);
    }
    return h;
}

static uint64_t fnv64_q8_range(uint64_t h, const int8_t *q, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t w = (uint64_t)((int64_t)q[i] + 128);
        h = fnv64_mix(h, w);
    }
    return h;
}

static double quantize_q8_0(const double *src, int8_t *dst_q, double *dst_d, int n_blks) {
    double max_err = 0.0;
    for (int b = 0; b < n_blks; b++) {
        int base = b * Q8_BLK;
        double amax = 0.0;
        for (int k = 0; k < Q8_BLK; k++) {
            double av = fabs_d(src[base + k]);
            if (av > amax) {
                amax = av;
            }
        }
        double d = amax / 127.0;
        double inv_d = d > 0.0 ? 1.0 / d : 0.0;
        dst_d[b] = d;
        for (int k = 0; k < Q8_BLK; k++) {
            int64_t qi = round_i64(src[base + k] * inv_d);
            if (qi > 127) {
                qi = 127;
            } else if (qi < -127) {
                qi = -127;
            }
            dst_q[base + k] = (int8_t)qi;
            double err = fabs_d(src[base + k] - d * (double)qi);
            if (err > max_err) {
                max_err = err;
            }
        }
    }
    return max_err;
}

static void init_matrix_fp(double *w, int len, int64_t seed, double amp) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        w[i] = lcg_uniform(s, amp);
    }
}

static void init_lora_params(double *lp) {
    for (int i = 0; i < P_LEN; i++) {
        lp[i] = 0.0;
    }
    int64_t s = 918273645LL;
    for (int i = 0; i < LORA_R * D_IN; i++) {
        s = lcg_next(s);
        lp[OFF_A1 + i] = lcg_uniform(s, 0.12);
    }
    for (int i = 0; i < LORA_R * D_HID; i++) {
        s = lcg_next(s);
        lp[OFF_A2 + i] = lcg_uniform(s, 0.12);
    }
}

static void init_teacher_deltas(double *t1, double *t2) {
    int64_t s = 55119933LL;
    for (int i = 0; i < LORA_R * D_IN; i++) {
        s = lcg_next(s);
        t1[i] = lcg_uniform(s, 0.18);
    }
    for (int i = 0; i < D_HID * LORA_R; i++) {
        s = lcg_next(s);
        t1[LORA_R * D_IN + i] = lcg_uniform(s, 0.18);
    }
    for (int i = 0; i < LORA_R * D_HID; i++) {
        s = lcg_next(s);
        t2[i] = lcg_uniform(s, 0.18);
    }
    for (int i = 0; i < D_OUT * LORA_R; i++) {
        s = lcg_next(s);
        t2[LORA_R * D_HID + i] = lcg_uniform(s, 0.18);
    }
}

static void q8_lora_linear_fwd(
    const int8_t *wq,
    const double *wd,
    const double *lp,
    int off_a,
    int off_b,
    const double *x,
    double *h,
    double *y,
    int out_dim,
    int in_dim
) {
    int blks_per_row = in_dim / Q8_BLK;
    for (int r = 0; r < LORA_R; r++) {
        double acc = 0.0;
        int a_row = off_a + r * in_dim;
        for (int j = 0; j < in_dim; j++) {
            acc = acc + lp[a_row + j] * x[j];
        }
        h[r] = acc;
    }
    for (int o = 0; o < out_dim; o++) {
        double base_acc = 0.0;
        int row_blk = o * blks_per_row;
        for (int b = 0; b < blks_per_row; b++) {
            int q_off = (row_blk + b) * Q8_BLK;
            int x_off = b * Q8_BLK;
            double blk_dot = 0.0;
            for (int k = 0; k < Q8_BLK; k++) {
                blk_dot = blk_dot + (double)wq[q_off + k] * x[x_off + k];
            }
            base_acc = base_acc + wd[row_blk + b] * blk_dot;
        }
        double lora_acc = 0.0;
        int b_row = off_b + o * LORA_R;
        for (int r = 0; r < LORA_R; r++) {
            lora_acc = lora_acc + lp[b_row + r] * h[r];
        }
        y[o] = base_acc + LORA_SCALE * lora_acc;
    }
}

static void make_sample(
    double *ws,
    const int8_t *w1_q,
    const double *w1_d,
    const int8_t *w2_q,
    const double *w2_d,
    const double *t1,
    const double *t2,
    int step,
    int batch_idx
) {
    int64_t s = 31337LL + (int64_t)(step % 4) * 997LL + (int64_t)batch_idx * 131LL;
    for (int j = 0; j < D_IN; j++) {
        s = lcg_next(s);
        ws[WS_X + j] = lcg_uniform(s, 0.8);
    }
    q8_lora_linear_fwd(w1_q, w1_d, t1, 0, LORA_R * D_IN, ws + WS_X, ws + WS_H1, ws + WS_Z1, D_HID, D_IN);
    for (int i = 0; i < D_HID; i++) {
        double z = ws[WS_Z1 + i];
        ws[WS_A1 + i] = z > 0.0 ? z : LEAKY_SLOPE * z;
    }
    q8_lora_linear_fwd(w2_q, w2_d, t2, 0, LORA_R * D_HID, ws + WS_A1, ws + WS_H2, ws + WS_TGT, D_OUT, D_HID);
}

static double sample_fwd_bwd(
    double *ws,
    const int8_t *w1_q,
    const double *w1_d,
    const int8_t *w2_q,
    const double *w2_d,
    const double *lp,
    double *lg
) {
    q8_lora_linear_fwd(w1_q, w1_d, lp, OFF_A1, OFF_B1, ws + WS_X, ws + WS_H1, ws + WS_Z1, D_HID, D_IN);
    for (int i = 0; i < D_HID; i++) {
        double z = ws[WS_Z1 + i];
        ws[WS_A1 + i] = z > 0.0 ? z : LEAKY_SLOPE * z;
    }
    q8_lora_linear_fwd(w2_q, w2_d, lp, OFF_A2, OFF_B2, ws + WS_A1, ws + WS_H2, ws + WS_Y2, D_OUT, D_HID);

    double inv_n = 1.0 / (double)(BATCH * D_OUT);
    double loss = 0.0;
    for (int o = 0; o < D_OUT; o++) {
        double diff = ws[WS_Y2 + o] - ws[WS_TGT + o];
        loss = loss + 0.5 * diff * diff;
        ws[WS_DY2 + o] = diff * inv_n;
    }
    loss = loss / (double)D_OUT;

    // Layer 2 LoRA grads: dB2, dh2, dA2
    for (int o = 0; o < D_OUT; o++) {
        double g_o = LORA_SCALE * ws[WS_DY2 + o];
        int b_row = OFF_B2 + o * LORA_R;
        for (int r = 0; r < LORA_R; r++) {
            lg[b_row + r] = lg[b_row + r] + g_o * ws[WS_H2 + r];
        }
    }
    for (int r = 0; r < LORA_R; r++) {
        double acc = 0.0;
        for (int o = 0; o < D_OUT; o++) {
            acc = acc + lp[OFF_B2 + o * LORA_R + r] * ws[WS_DY2 + o];
        }
        ws[WS_DH2 + r] = LORA_SCALE * acc;
    }
    for (int r = 0; r < LORA_R; r++) {
        double g_r = ws[WS_DH2 + r];
        int a_row = OFF_A2 + r * D_HID;
        for (int j = 0; j < D_HID; j++) {
            lg[a_row + j] = lg[a_row + j] + g_r * ws[WS_A1 + j];
        }
    }

    // Backprop to a1 through transposed Q8_0 W2 + LoRA A2
    int w2_bpr = D_HID / Q8_BLK;
    for (int j = 0; j < D_HID; j++) {
        int b_idx = j / Q8_BLK;
        double acc = 0.0;
        for (int o = 0; o < D_OUT; o++) {
            double w_oj = w2_d[o * w2_bpr + b_idx] * (double)w2_q[o * D_HID + j];
            acc = acc + w_oj * ws[WS_DY2 + o];
        }
        for (int r = 0; r < LORA_R; r++) {
            acc = acc + lp[OFF_A2 + r * D_HID + j] * ws[WS_DH2 + r];
        }
        ws[WS_DA1 + j] = acc;
        ws[WS_DZ1 + j] = ws[WS_Z1 + j] > 0.0 ? acc : LEAKY_SLOPE * acc;
    }

    // Layer 1 LoRA grads: dB1, dh1, dA1
    for (int o = 0; o < D_HID; o++) {
        double g_o = LORA_SCALE * ws[WS_DZ1 + o];
        int b_row = OFF_B1 + o * LORA_R;
        for (int r = 0; r < LORA_R; r++) {
            lg[b_row + r] = lg[b_row + r] + g_o * ws[WS_H1 + r];
        }
    }
    for (int r = 0; r < LORA_R; r++) {
        double acc = 0.0;
        for (int o = 0; o < D_HID; o++) {
            acc = acc + lp[OFF_B1 + o * LORA_R + r] * ws[WS_DZ1 + o];
        }
        ws[WS_DH1 + r] = LORA_SCALE * acc;
    }
    for (int r = 0; r < LORA_R; r++) {
        double g_r = ws[WS_DH1 + r];
        int a_row = OFF_A1 + r * D_IN;
        for (int j = 0; j < D_IN; j++) {
            lg[a_row + j] = lg[a_row + j] + g_r * ws[WS_X + j];
        }
    }

    return loss;
}

static double sgd_step(double *lp, const double *lg, double *vel, double lr) {
    double g2 = 0.0;
    for (int i = 0; i < P_LEN; i++) {
        double g = lg[i];
        g2 = g2 + g * g;
    }
    double gn = sqrt(g2);
    double clip = gn > GRAD_CLIP ? GRAD_CLIP / gn : 1.0;
    for (int i = 0; i < P_LEN; i++) {
        double g_eff = lg[i] * clip + WEIGHT_DECAY * lp[i];
        double nv = MOMENTUM * vel[i] + g_eff;
        vel[i] = nv;
        lp[i] = lp[i] - lr * nv;
    }
    return gn;
}

static double l2_norm(const double *a, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        acc = acc + a[i] * a[i];
    }
    return sqrt(acc);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    int64_t acc = 0;
    int ok = s[0] != '\0';
    for (int i = 0; s[i] != '\0' && ok; i++) {
        if (s[i] >= '0' && s[i] <= '9' && acc <= 100000) {
            acc = acc * 10 + (s[i] - '0');
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int steps = STEPS_PER_SCALE * scale;

    double *w1_fp = (double *)malloc((size_t)W1_LEN * sizeof(double));
    double *w2_fp = (double *)malloc((size_t)W2_LEN * sizeof(double));
    int8_t *w1_q = (int8_t *)malloc((size_t)W1_LEN * sizeof(int8_t));
    int8_t *w2_q = (int8_t *)malloc((size_t)W2_LEN * sizeof(int8_t));
    double *w1_d = (double *)malloc((size_t)W1_BLKS * sizeof(double));
    double *w2_d = (double *)malloc((size_t)W2_BLKS * sizeof(double));
    double *t1 = (double *)malloc((size_t)(LORA_R * D_IN + D_HID * LORA_R) * sizeof(double));
    double *t2 = (double *)malloc((size_t)(LORA_R * D_HID + D_OUT * LORA_R) * sizeof(double));
    double *lp = (double *)malloc((size_t)P_LEN * sizeof(double));
    double *lg = (double *)malloc((size_t)P_LEN * sizeof(double));
    double *vel = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *ws = (double *)calloc((size_t)WS_LEN, sizeof(double));

    init_matrix_fp(w1_fp, W1_LEN, 19088743LL, 0.22);
    init_matrix_fp(w2_fp, W2_LEN, 42198317LL, 0.22);
    double e1 = quantize_q8_0(w1_fp, w1_q, w1_d, W1_BLKS);
    double e2 = quantize_q8_0(w2_fp, w2_q, w2_d, W2_BLKS);
    double q8_max_err = e1 > e2 ? e1 : e2;
    init_teacher_deltas(t1, t2);
    init_lora_params(lp);

    double loss0 = 0.0;
    double loss_last = 0.0;
    double gn_sum = 0.0;

    for (int step = 0; step < steps; step++) {
        for (int i = 0; i < P_LEN; i++) {
            lg[i] = 0.0;
        }
        double step_loss = 0.0;
        for (int b = 0; b < BATCH; b++) {
            make_sample(ws, w1_q, w1_d, w2_q, w2_d, t1, t2, step, b);
            step_loss = step_loss + sample_fwd_bwd(ws, w1_q, w1_d, w2_q, w2_d, lp, lg);
        }
        step_loss = step_loss / (double)BATCH;
        if (step == 0) {
            loss0 = step_loss;
        }
        loss_last = step_loss;
        double lr = LR_INIT * (1.0 - 0.5 * (double)step / (double)steps);
        gn_sum = gn_sum + sgd_step(lp, lg, vel, lr);
    }

    double lora_l2 = l2_norm(lp, P_LEN);
    int ok = (loss0 > 0.0 && loss_last < loss0 && q8_max_err < 0.01 && lora_l2 > 0.0) ? 1 : 0;

    uint64_t h = 14695981039346656037ULL;
    h = fnv64_q8_range(h, w1_q, W1_LEN);
    h = fnv64_f64_range(h, w1_d, 0, W1_BLKS);
    h = fnv64_q8_range(h, w2_q, W2_LEN);
    h = fnv64_f64_range(h, w2_d, 0, W2_BLKS);
    h = fnv64_f64_range(h, lp, 0, P_LEN);
    h = fnv64_f64_range(h, vel, 0, P_LEN);

    printf(
        "ml_lora_q8_matmul_finetune scale=%d steps=%d batch=%d d_in=%d d_hid=%d d_out=%d r=%d"
        " q8_blk=%d q8_err_e6=%lld loss0_e6=%lld loss_last_e6=%lld grad_norm_e6=%lld"
        " lora_l2_e6=%lld ok=%d checksum=%016llx\n",
        scale,
        steps,
        BATCH,
        D_IN,
        D_HID,
        D_OUT,
        LORA_R,
        Q8_BLK,
        (long long)round_i64(q8_max_err * 1.0e6),
        (long long)round_i64(loss0 * 1.0e6),
        (long long)round_i64(loss_last * 1.0e6),
        (long long)round_i64(gn_sum * 1.0e6),
        (long long)round_i64(lora_l2 * 1.0e6),
        ok,
        (unsigned long long)h
    );

    free(w1_fp);
    free(w2_fp);
    free(w1_q);
    free(w2_q);
    free(w1_d);
    free(w2_d);
    free(t1);
    free(t2);
    free(lp);
    free(lg);
    free(vel);
    free(ws);
    return ok ? 0 : 1;
}
