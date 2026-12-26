/*
 * Multi-Layer Perceptron (64->128->64->16) Mini-Batch Training Stress Benchmark (C99 Reference).
 *
 * Self-contained deterministic mini-batch MLP trainer (18,000 parameters):
 *   - Linear(64->128) -> LayerNorm(128) -> GELU -> Linear(128->64) -> LayerNorm(64) -> GELU -> Linear(64->16)
 *   - Numerically-stable softmax cross-entropy loss over 16 classes
 *   - Exact analytical backpropagation through Linear, LayerNorm, GELU, and Softmax-CE
 *   - Global L2 gradient clipping + decoupled AdamW weight updates with warmup + cosine LR schedule
 *   - 32 deterministic mini-batches per scale (BATCH_SIZE=16)
 *   - Bit-exact IEEE-754 f64 FNV-1a checksum matching ml_mlp_adamw_minibatch_train.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    D_IN = 64,
    D_H1 = 128,
    D_H2 = 64,
    D_OUT = 16,
    BATCH_SIZE = 16,
    BATCHES_PER_SCALE = 32,
    LCG_MASK = 2147483647,

    /* Parameter offsets (total P_LEN = 18000) */
    OFF_W1 = 0,      /* 128 * 64 = 8192 */
    OFF_B1 = 8192,   /* 128 */
    OFF_G1 = 8320,   /* 128 */
    OFF_BE1 = 8448,  /* 128 */
    OFF_W2 = 8576,   /* 64 * 128 = 8192 */
    OFF_B2 = 16768,  /* 64 */
    OFF_G2 = 16832,  /* 64 */
    OFF_BE2 = 16896, /* 64 */
    OFF_W3 = 16960,  /* 16 * 64 = 1024 */
    OFF_B3 = 17984,  /* 16 */
    P_LEN = 18000,

    /* Activation buffer offsets (total ACT_LEN = 13856) */
    A_X = 0,        /* 16 * 64 = 1024 */
    A_Z1 = 1024,    /* 16 * 128 = 2048 */
    A_ZH1 = 3072,   /* 16 * 128 = 2048 */
    A_IS1 = 5120,   /* 16 */
    A_U1 = 5136,    /* 16 * 128 = 2048 */
    A_H1 = 7184,    /* 16 * 128 = 2048 */
    A_Z2 = 9232,    /* 16 * 64 = 1024 */
    A_ZH2 = 10256,  /* 16 * 64 = 1024 */
    A_IS2 = 11280,  /* 16 */
    A_U2 = 11296,   /* 16 * 64 = 1024 */
    A_H2 = 12320,   /* 16 * 64 = 1024 */
    A_Z3 = 13344,   /* 16 * 16 = 256 */
    A_PROB = 13600, /* 16 * 16 = 256 */
    ACT_LEN = 13856,

    /* Backward scratch offsets (total SCR_LEN = 9472) */
    S_DZ3 = 0,    /* 16 * 16 = 256 */
    S_DH2 = 256,  /* 16 * 64 = 1024 */
    S_DU2 = 1280, /* 16 * 64 = 1024 */
    S_DZ2 = 2304, /* 16 * 64 = 1024 */
    S_DH1 = 3328, /* 16 * 128 = 2048 */
    S_DU1 = 5376, /* 16 * 128 = 2048 */
    S_DZ1 = 7424, /* 16 * 128 = 2048 */
    SCR_LEN = 9472
};

static const double LN_EPS = 1.0e-5;
static const double LR_MAX = 0.015;
static const double LR_MIN = 0.0015;
static const double BETA1 = 0.9;
static const double BETA2 = 0.999;
static const double ADAM_EPS = 1.0e-8;
static const double WEIGHT_DECAY = 0.01;
static const double GRAD_CLIP = 1.0;
static const double PI_VAL = 3.141592653589793;
static const double GELU_C = 0.7978845608028654;
static const double GELU_A = 0.044715;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static double lcg_uniform(int64_t s, double amp) {
    return ((double)(s & LCG_MASK) / 2147483648.0 * 2.0 - 1.0) * amp;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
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
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0LL) {
            sc *= base;
        }
        e >>= 1;
        if (e > 0) {
            base *= base;
        }
    }
    return p * sc;
}

static double fast_log(double x) {
    if (x <= 1.0e-300) {
        return -690.7755278982137;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 2.0) {
        m *= 0.5;
        e++;
    }
    while (m < 1.0) {
        m *= 2.0;
        e--;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double p1 = 1.0 / 9.0 + t2 * (1.0 / 11.0 + t2 / 13.0);
    double poly = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * p1)));
    return 2.0 * t * poly + (double)e * 0.6931471805599453;
}

static double fast_tanh(double x) {
    if (x > 18.0) {
        return 1.0;
    }
    if (x < -18.0) {
        return -1.0;
    }
    if (x >= 0.0) {
        double e = fast_exp(-2.0 * x);
        return (1.0 - e) / (1.0 + e);
    }
    double e = fast_exp(2.0 * x);
    return (e - 1.0) / (e + 1.0);
}

static double fast_cos_unit(double progress) {
    double x0 = PI_VAL * progress;
    int flip = x0 > 1.5707963267948966;
    double x = flip ? (PI_VAL - x0) : x0;
    double x2 = x * x;
    double p0 = 1.0 / 40320.0 - x2 / 3628800.0;
    double p = 1.0 + x2 * (-0.5 + x2 * (1.0 / 24.0 + x2 * (-1.0 / 720.0 + x2 * p0)));
    return flip ? -p : p;
}

static double gelu_fwd(double u) {
    double u3 = u * u * u;
    double t = GELU_C * (u + GELU_A * u3);
    double th = fast_tanh(t);
    return 0.5 * u * (1.0 + th);
}

static double gelu_bwd_deriv(double u) {
    double u2 = u * u;
    double t = GELU_C * (u + GELU_A * u * u2);
    double th = fast_tanh(t);
    double sech2 = 1.0 - th * th;
    double dt = GELU_C * (1.0 + 3.0 * GELU_A * u2);
    return 0.5 * (1.0 + th) + 0.5 * u * sech2 * dt;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t hi_t = (uint64_t)(h.hi ^ whi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32);
    uint64_t nhi = hi_t & 4294967295ULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static Hash64 fnv64_f64_bits(Hash64 h, double x) {
    if (x == 0.0) {
        return fnv64_mix(h, 0U, 0U);
    }
    double ax = x < 0.0 ? -x : x;
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? ax * 1024.0 : ax;
    int e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m *= 0.5;
        e++;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m *= 2.0;
        e--;
    }
    double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
    uint32_t mhi = (uint32_t)((int64_t)t) & 1048575U;
    uint32_t sign = x < 0.0 ? 2147483648U : 0U;
    uint32_t whi = sign + (uint32_t)e * 1048576U + mhi;
    uint32_t wlo = (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0));
    return fnv64_mix(h, whi, wlo);
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    return fnv64_mix(h, (uint32_t)((u >> 32) & 4294967295ULL), (uint32_t)(u & 4294967295ULL));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc >= 1 ? (int)acc : def_val;
}

static int parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

static void init_params(double *p) {
    int64_t s = 135792468LL;
    double amp1 = 1.0 / sqrt((double)D_IN);
    double amp2 = 1.0 / sqrt((double)D_H1);
    double amp3 = 1.0 / sqrt((double)D_H2);

    for (int i = 0; i < D_H1 * D_IN; i++) {
        s = lcg_next(s);
        p[OFF_W1 + i] = lcg_uniform(s, amp1);
    }
    for (int i = 0; i < D_H1; i++) {
        p[OFF_B1 + i] = 0.0;
        p[OFF_G1 + i] = 1.0;
        p[OFF_BE1 + i] = 0.0;
    }
    for (int i = 0; i < D_H2 * D_H1; i++) {
        s = lcg_next(s);
        p[OFF_W2 + i] = lcg_uniform(s, amp2);
    }
    for (int i = 0; i < D_H2; i++) {
        p[OFF_B2 + i] = 0.0;
        p[OFF_G2 + i] = 1.0;
        p[OFF_BE2 + i] = 0.0;
    }
    for (int i = 0; i < D_OUT * D_H2; i++) {
        s = lcg_next(s);
        p[OFF_W3 + i] = lcg_uniform(s, amp3);
    }
    for (int i = 0; i < D_OUT; i++) {
        p[OFF_B3 + i] = 0.0;
    }
}

static void make_batch(int step, double *act, int *targets) {
    int64_t s = lcg_next((int64_t)(step + 1) * 7919LL + 104729LL);
    for (int b = 0; b < BATCH_SIZE; b++) {
        int cls = (step * 5 + b * 3) % D_OUT;
        targets[b] = cls;
        int xb = A_X + b * D_IN;
        for (int d = 0; d < D_IN; d++) {
            s = lcg_next(s);
            double sig = 0.0;
            if ((d % D_OUT) == cls) {
                sig += 0.75;
            }
            if (((d + 5) % D_OUT) == cls) {
                sig += 0.45;
            }
            if (((d + 11) % D_OUT) == cls) {
                sig -= 0.35;
            }
            act[xb + d] = sig + lcg_uniform(s, 0.30);
        }
    }
}

static void linear_fwd(
    const double *p,
    double *act,
    int x_off,
    int w_off,
    int b_off,
    int y_off,
    int in_dim,
    int out_dim
) {
    for (int b = 0; b < BATCH_SIZE; b++) {
        int xb = x_off + b * in_dim;
        int yb = y_off + b * out_dim;
        for (int j = 0; j < out_dim; j++) {
            int wb = w_off + j * in_dim;
            double acc = p[b_off + j];
            for (int i = 0; i < in_dim; i++) {
                acc += act[xb + i] * p[wb + i];
            }
            act[yb + j] = acc;
        }
    }
}

static void layernorm_fwd(
    const double *p,
    double *act,
    int x_off,
    int g_off,
    int be_off,
    int xh_off,
    int is_off,
    int y_off,
    int dim
) {
    double inv_d = 1.0 / (double)dim;
    for (int b = 0; b < BATCH_SIZE; b++) {
        int xb = x_off + b * dim;
        int xhb = xh_off + b * dim;
        int yb = y_off + b * dim;
        double mean = 0.0;
        for (int j = 0; j < dim; j++) {
            mean += act[xb + j];
        }
        mean *= inv_d;
        double var = 0.0;
        for (int j = 0; j < dim; j++) {
            double diff = act[xb + j] - mean;
            var += diff * diff;
        }
        var *= inv_d;
        double inv_std = 1.0 / sqrt(var + LN_EPS);
        act[is_off + b] = inv_std;
        for (int j = 0; j < dim; j++) {
            double xhat = (act[xb + j] - mean) * inv_std;
            act[xhb + j] = xhat;
            act[yb + j] = p[g_off + j] * xhat + p[be_off + j];
        }
    }
}

static void gelu_layer_fwd(double *act, int u_off, int h_off, int len) {
    for (int i = 0; i < len; i++) {
        act[h_off + i] = gelu_fwd(act[u_off + i]);
    }
}

static double forward_loss(const double *p, double *act, const int *targets, int *correct_out) {
    linear_fwd(p, act, A_X, OFF_W1, OFF_B1, A_Z1, D_IN, D_H1);
    layernorm_fwd(p, act, A_Z1, OFF_G1, OFF_BE1, A_ZH1, A_IS1, A_U1, D_H1);
    gelu_layer_fwd(act, A_U1, A_H1, BATCH_SIZE * D_H1);

    linear_fwd(p, act, A_H1, OFF_W2, OFF_B2, A_Z2, D_H1, D_H2);
    layernorm_fwd(p, act, A_Z2, OFF_G2, OFF_BE2, A_ZH2, A_IS2, A_U2, D_H2);
    gelu_layer_fwd(act, A_U2, A_H2, BATCH_SIZE * D_H2);

    linear_fwd(p, act, A_H2, OFF_W3, OFF_B3, A_Z3, D_H2, D_OUT);

    double loss_sum = 0.0;
    int correct = 0;
    for (int b = 0; b < BATCH_SIZE; b++) {
        int zb = A_Z3 + b * D_OUT;
        int pb = A_PROB + b * D_OUT;
        double mx = act[zb];
        int best_k = 0;
        for (int k = 1; k < D_OUT; k++) {
            double v = act[zb + k];
            if (v > mx) {
                mx = v;
                best_k = k;
            }
        }
        if (best_k == targets[b]) {
            correct++;
        }
        double denom = 0.0;
        for (int k = 0; k < D_OUT; k++) {
            double ev = fast_exp(act[zb + k] - mx);
            act[pb + k] = ev;
            denom += ev;
        }
        double inv_den = 1.0 / denom;
        for (int k = 0; k < D_OUT; k++) {
            act[pb + k] *= inv_den;
        }
        loss_sum -= fast_log(act[pb + targets[b]]);
    }
    *correct_out = correct;
    return loss_sum / (double)BATCH_SIZE;
}

static void linear_bwd(
    const double *p,
    const double *act,
    double *grad,
    double *scr,
    int x_off,
    int w_off,
    int b_off,
    int dy_off,
    int dx_off,
    int in_dim,
    int out_dim,
    int compute_dx
) {
    if (compute_dx) {
        memset(scr + dx_off, 0, (size_t)(BATCH_SIZE * in_dim) * sizeof(double));
    }
    for (int b = 0; b < BATCH_SIZE; b++) {
        int xb = x_off + b * in_dim;
        int dyb = dy_off + b * out_dim;
        int dxb = dx_off + b * in_dim;
        for (int j = 0; j < out_dim; j++) {
            double g = scr[dyb + j];
            grad[b_off + j] += g;
            int wb = w_off + j * in_dim;
            for (int i = 0; i < in_dim; i++) {
                grad[wb + i] += g * act[xb + i];
                if (compute_dx) {
                    scr[dxb + i] += g * p[wb + i];
                }
            }
        }
    }
}

static void gelu_layer_bwd(const double *act, double *scr, int u_off, int dh_off, int du_off, int len) {
    for (int i = 0; i < len; i++) {
        scr[du_off + i] = scr[dh_off + i] * gelu_bwd_deriv(act[u_off + i]);
    }
}

static void layernorm_bwd(
    const double *p,
    const double *act,
    double *grad,
    double *scr,
    int xh_off,
    int is_off,
    int g_off,
    int be_off,
    int dy_off,
    int dx_off,
    int dim
) {
    double inv_d = 1.0 / (double)dim;
    for (int b = 0; b < BATCH_SIZE; b++) {
        int xhb = xh_off + b * dim;
        int dyb = dy_off + b * dim;
        int dxb = dx_off + b * dim;
        double inv_std = act[is_off + b];
        double s1 = 0.0;
        double s2 = 0.0;
        for (int j = 0; j < dim; j++) {
            double dy = scr[dyb + j];
            double xhat = act[xhb + j];
            grad[g_off + j] += dy * xhat;
            grad[be_off + j] += dy;
            double dg = dy * p[g_off + j];
            s1 += dg;
            s2 += dg * xhat;
        }
        double scale = inv_std * inv_d;
        for (int j = 0; j < dim; j++) {
            double dg = scr[dyb + j] * p[g_off + j];
            scr[dxb + j] = scale * ((double)dim * dg - s1 - act[xhb + j] * s2);
        }
    }
}

static void backward_pass(const double *p, const double *act, double *grad, double *scr, const int *targets) {
    memset(grad, 0, (size_t)P_LEN * sizeof(double));
    double inv_b = 1.0 / (double)BATCH_SIZE;
    for (int b = 0; b < BATCH_SIZE; b++) {
        int pb = A_PROB + b * D_OUT;
        int dzb = S_DZ3 + b * D_OUT;
        int tgt = targets[b];
        for (int k = 0; k < D_OUT; k++) {
            scr[dzb + k] = (act[pb + k] - (k == tgt ? 1.0 : 0.0)) * inv_b;
        }
    }

    linear_bwd(p, act, grad, scr, A_H2, OFF_W3, OFF_B3, S_DZ3, S_DH2, D_H2, D_OUT, 1);
    gelu_layer_bwd(act, scr, A_U2, S_DH2, S_DU2, BATCH_SIZE * D_H2);
    layernorm_bwd(p, act, grad, scr, A_ZH2, A_IS2, OFF_G2, OFF_BE2, S_DU2, S_DZ2, D_H2);

    linear_bwd(p, act, grad, scr, A_H1, OFF_W2, OFF_B2, S_DZ2, S_DH1, D_H1, D_H2, 1);
    gelu_layer_bwd(act, scr, A_U1, S_DH1, S_DU1, BATCH_SIZE * D_H1);
    layernorm_bwd(p, act, grad, scr, A_ZH1, A_IS1, OFF_G1, OFF_BE1, S_DU1, S_DZ1, D_H1);

    linear_bwd(p, act, grad, scr, A_X, OFF_W1, OFF_B1, S_DZ1, 0, D_IN, D_H1, 0);
}

static int is_weight_param(int i) {
    return (i < OFF_B1) || (i >= OFF_W2 && i < OFF_B2) || (i >= OFF_W3 && i < OFF_B3);
}

static double adamw_step(double *p, const double *grad, double *m, double *v, int step, int total_steps) {
    double g2 = 0.0;
    for (int i = 0; i < P_LEN; i++) {
        g2 += grad[i] * grad[i];
    }
    double gnorm = sqrt(g2);
    double gscale = gnorm > GRAD_CLIP ? (GRAD_CLIP / gnorm) : 1.0;

    int warmup = total_steps > 4 ? (total_steps / 4) : 1;
    double lr = 0.0;
    if (step < warmup) {
        lr = LR_MAX * (double)(step + 1) / (double)warmup;
    } else {
        int denom = total_steps - warmup;
        double prog = denom > 0 ? (double)(step - warmup) / (double)denom : 1.0;
        lr = LR_MIN + 0.5 * (LR_MAX - LR_MIN) * (1.0 + fast_cos_unit(prog));
    }

    double b1p = 1.0;
    double b2p = 1.0;
    for (int k = 0; k <= step; k++) {
        b1p *= BETA1;
        b2p *= BETA2;
    }
    double inv_bc1 = 1.0 / (1.0 - b1p);
    double inv_bc2 = 1.0 / (1.0 - b2p);
    double decay = 1.0 - lr * WEIGHT_DECAY;

    for (int i = 0; i < P_LEN; i++) {
        double g = grad[i] * gscale;
        double mi = BETA1 * m[i] + (1.0 - BETA1) * g;
        double vi = BETA2 * v[i] + (1.0 - BETA2) * g * g;
        m[i] = mi;
        v[i] = vi;
        double mh = mi * inv_bc1;
        double vh = vi * inv_bc2;
        double base_p = is_weight_param(i) ? (p[i] * decay) : p[i];
        p[i] = base_p - lr * mh / (sqrt(vh) + ADAM_EPS);
    }
    return gnorm;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int total_batches = scale * BATCHES_PER_SCALE;

    double *p = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *grad = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *m = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *v = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *act = (double *)calloc((size_t)ACT_LEN, sizeof(double));
    double *scr = (double *)calloc((size_t)SCR_LEN, sizeof(double));
    if (!p || !grad || !m || !v || !act || !scr) {
        free(p);
        free(grad);
        free(m);
        free(v);
        free(act);
        free(scr);
        return 1;
    }

    init_params(p);
    int targets[BATCH_SIZE];
    double init_loss = 0.0;
    double final_loss = 0.0;
    double last_gnorm = 0.0;
    int last_correct = 0;

    for (int step = 0; step < total_batches; step++) {
        make_batch(step, act, targets);
        int corr = 0;
        double loss = forward_loss(p, act, targets, &corr);
        if (step == 0) {
            init_loss = loss;
        }
        final_loss = loss;
        last_correct = corr;
        backward_pass(p, act, grad, scr, targets);
        last_gnorm = adamw_step(p, grad, m, v, step, total_batches);
    }

    Hash64 h = {3421674724U, 2216829733U};
    for (int i = 0; i < P_LEN; i++) {
        h = fnv64_f64_bits(h, p[i]);
    }
    for (int i = 0; i < BATCH_SIZE * D_OUT; i++) {
        h = fnv64_f64_bits(h, act[A_PROB + i]);
    }
    h = fnv64_f64_bits(h, init_loss);
    h = fnv64_f64_bits(h, final_loss);
    h = fnv64_f64_bits(h, last_gnorm);
    h = fnv64_i64(h, (int64_t)last_correct);

    int64_t init_loss_e6 = round_i64(init_loss * 1.0e6);
    int64_t final_loss_e6 = round_i64(final_loss * 1.0e6);
    int64_t gnorm_e6 = round_i64(last_gnorm * 1.0e6);
    int64_t last_acc_bp = round_i64((double)last_correct * 10000.0 / (double)BATCH_SIZE);
    int ok = (final_loss < init_loss && final_loss > 0.0 && last_gnorm > 0.0) ? 1 : 0;

    printf(
        "ml_mlp_adamw_minibatch_train scale=%d batches=%d batch_size=%d params=%d"
        " init_loss_e6=%lld final_loss_e6=%lld gnorm_e6=%lld last_acc_bp=%lld ok=%d"
        " checksum=%08x%08x\n",
        scale,
        total_batches,
        BATCH_SIZE,
        P_LEN,
        (long long)init_loss_e6,
        (long long)final_loss_e6,
        (long long)gnorm_e6,
        (long long)last_acc_bp,
        ok,
        h.hi,
        h.lo
    );

    free(p);
    free(grad);
    free(m);
    free(v);
    free(act);
    free(scr);
    return ok ? 0 : 1;
}
