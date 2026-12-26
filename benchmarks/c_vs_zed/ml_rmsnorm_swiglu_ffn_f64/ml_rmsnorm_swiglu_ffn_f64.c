/*
 * LLaMA-style RMSNorm + SwiGLU Gated FFN Layer Benchmark (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - D_MODEL = 256, HIDDEN_DIM = 688, SEQ_LEN = 64, N_LAYERS = 4
 *   - Per-layer token pipeline across seq=64:
 *       1. RMSNorm: x_norm = x * (1 / sqrt(mean(x^2) + eps)) * rms_w[layer]
 *       2. SwiGLU gate & up projections:
 *            g = x_norm * W_gate^T  (256 -> 688)
 *            u = x_norm * W_up^T    (256 -> 688)
 *            h = (g / (1 + fast_exp(-g))) * u
 *       3. Down projection + residual add:
 *            x = x + h * W_down^T   (688 -> 256)
 *   - Strict non-contracting IEEE-754 f64 arithmetic (-ffp-contract=off)
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum and bit-cast norm/sum output
 *
 * Bit-exact parity with Pure Zed (`ml_rmsnorm_swiglu_ffn_f64.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    D_MODEL = 256,
    HIDDEN_DIM = 688,
    SEQ_LEN = 64,
    N_LAYERS = 4,
    X_LEN = SEQ_LEN * D_MODEL,
    RMS_LEN = N_LAYERS * D_MODEL,
    GATE_LEN = HIDDEN_DIM * D_MODEL,
    DOWN_LEN = D_MODEL * HIDDEN_DIM
};

static const double RMS_EPS = 1.0e-6;
static const double INV_D_MODEL = 1.0 / 256.0;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;
static const int64_t INIT_SEED = 73197LL;

typedef struct {
    double *rms_w;
    double *w_gate;
    double *w_up;
    double *w_down;
} FfnModel;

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

static int64_t fill_weights(double *dst, int n, int64_t seed, double scale) {
    int64_t s = seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        dst[i] = u * scale;
    }
    return s;
}

static int64_t init_model(FfnModel *m) {
    int64_t s = INIT_SEED;
    for (int i = 0; i < RMS_LEN; i++) {
        s = lcg_next(s);
        double u = (double)(s & 4095LL) * (1.0 / 4096.0);
        m->rms_w[i] = 0.85 + u * 0.30;
    }
    s = fill_weights(m->w_gate, GATE_LEN, s, 0.03125);
    s = fill_weights(m->w_up, GATE_LEN, s, 0.03125);
    s = fill_weights(m->w_down, DOWN_LEN, s, 0.03125);
    return s;
}

static void matvec(const double *w, const double *x, double *y, int rows, int cols) {
    for (int r = 0; r < rows; r++) {
        const double *wr = w + r * cols;
        double acc = 0.0;
        for (int c = 0; c < cols; c++) {
            acc = acc + wr[c] * x[c];
        }
        y[r] = acc;
    }
}

static void rmsnorm_token(
    const double *x_row,
    const double *rms_row,
    double *xn
) {
    double ss = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        ss = ss + x_row[i] * x_row[i];
    }
    double inv_rms = 1.0 / sqrt(ss * INV_D_MODEL + RMS_EPS);
    for (int i = 0; i < D_MODEL; i++) {
        xn[i] = x_row[i] * inv_rms * rms_row[i];
    }
}

static void swiglu_activate(const double *gate, const double *up, double *h) {
    for (int j = 0; j < HIDDEN_DIM; j++) {
        double g = gate[j];
        double sig = 1.0 / (1.0 + fast_exp(0.0 - g));
        double silu = g * sig;
        h[j] = silu * up[j];
    }
}

static void run_layer(
    const FfnModel *m,
    double *x,
    double *xn,
    double *gate,
    double *up,
    double *h,
    double *down,
    int layer
) {
    const double *rms_row = m->rms_w + layer * D_MODEL;
    for (int t = 0; t < SEQ_LEN; t++) {
        double *x_row = x + t * D_MODEL;
        rmsnorm_token(x_row, rms_row, xn);
        matvec(m->w_gate, xn, gate, HIDDEN_DIM, D_MODEL);
        matvec(m->w_up, xn, up, HIDDEN_DIM, D_MODEL);
        swiglu_activate(gate, up, h);
        matvec(m->w_down, h, down, D_MODEL, HIDDEN_DIM);
        for (int i = 0; i < D_MODEL; i++) {
            x_row[i] = x_row[i] + down[i];
        }
    }
}

int main(void) {
    FfnModel m;
    m.rms_w = (double *)calloc((size_t)RMS_LEN, sizeof(double));
    m.w_gate = (double *)calloc((size_t)GATE_LEN, sizeof(double));
    m.w_up = (double *)calloc((size_t)GATE_LEN, sizeof(double));
    m.w_down = (double *)calloc((size_t)DOWN_LEN, sizeof(double));

    double *x = (double *)calloc((size_t)X_LEN, sizeof(double));
    double *xn = (double *)calloc((size_t)D_MODEL, sizeof(double));
    double *gate = (double *)calloc((size_t)HIDDEN_DIM, sizeof(double));
    double *up = (double *)calloc((size_t)HIDDEN_DIM, sizeof(double));
    double *h = (double *)calloc((size_t)HIDDEN_DIM, sizeof(double));
    double *down = (double *)calloc((size_t)D_MODEL, sizeof(double));

    if (!m.rms_w || !m.w_gate || !m.w_up || !m.w_down
        || !x || !xn || !gate || !up || !h || !down) {
        return 1;
    }

    int64_t seed = init_model(&m);
    (void)fill_weights(x, X_LEN, seed, 0.25);

    uint64_t fnv = FNV64_OFFSET;
    double layer_l2_sum = 0.0;

    for (int layer = 0; layer < N_LAYERS; layer++) {
        run_layer(&m, x, xn, gate, up, h, down, layer);
        double l2 = 0.0;
        for (int i = 0; i < X_LEN; i++) {
            l2 = l2 + x[i] * x[i];
        }
        layer_l2_sum = layer_l2_sum + l2;
        fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(l2));
    }

    fnv = fnv64_f64_slice(fnv, x, X_LEN);
    uint64_t l2_bits = f64_to_u64_bits(layer_l2_sum);

    printf("ml_rmsnorm_swiglu_ffn_f64 d=%d hidden=%d seq=%d layers=%d "
           "l2_bits=%016llx checksum=%016llx\n",
           D_MODEL, HIDDEN_DIM, SEQ_LEN, N_LAYERS,
           (unsigned long long)l2_bits,
           (unsigned long long)fnv);

    free(m.rms_w);
    free(m.w_gate);
    free(m.w_up);
    free(m.w_down);
    free(x);
    free(xn);
    free(gate);
    free(up);
    free(h);
    free(down);
    return 0;
}
