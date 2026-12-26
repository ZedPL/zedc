/*
 * Fused LayerNorm + Exact Polynomial Tanh-GELU + Residual Projection + Post-RMSNorm
 * Transformer Block Benchmark (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - Activation tensor: SEQ_LEN = 512, D_MODEL = 256 (131,072 f64 elements)
 *   - Bottleneck FFN hidden dimension: HIDDEN_DIM = 128
 *   - Optional CLI scale argument (default 1): n_layers = scale * BASE_LAYERS
 *   - Fused per-token transformer block pipeline across 512 tokens:
 *       1. Pre-LayerNorm: y_ln = ((x - mean) / sqrt(var + eps_ln)) * ln_gamma + ln_beta
 *       2. Up-projection (256 -> 128) fused with Hendrycks-Gimpel tanh-GELU using
 *          exact Padé [7/6] rational polynomial + 4-step angle doubling (zero libm tanh/exp)
 *       3. Residual down-projection (128 -> 256) fused with Post-RMSNorm stabilization
 *   - Strict non-contracting IEEE-754 f64 arithmetic (-ffp-contract=off)
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum parity with Pure Zed
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    SEQ_LEN = 512,
    D_MODEL = 256,
    HIDDEN_DIM = 128,
    BASE_LAYERS = 1,
    X_LEN = SEQ_LEN * D_MODEL,
    W_UP_LEN = HIDDEN_DIM * D_MODEL,
    W_DOWN_LEN = D_MODEL * HIDDEN_DIM
};

static const double LN_EPS = 1.0e-5;
static const double RMS_EPS = 1.0e-6;
static const double INV_D_MODEL = 1.0 / 256.0;
static const double SQRT_2_OVER_PI = 0.7978845608028654;
static const double GELU_COEFF = 0.044715;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;
static const int64_t INIT_SEED = 8402026LL;

typedef struct {
    double *ln_gamma;
    double *ln_beta;
    double *rms_gamma;
    double *w_up;
    double *b_up;
    double *w_down;
    double *b_down;
} BlockWeights;

static int parse_pos_int(const char *s, int fallback) {
    if (!s || !s[0]) {
        return fallback;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return fallback;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000LL) {
            return fallback;
        }
    }
    return acc > 0 ? (int)acc : fallback;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double pade_tanh(double x) {
    if (x > 20.0) {
        return 1.0;
    }
    if (x < -20.0) {
        return -1.0;
    }
    double v = x * 0.0625;
    double v2 = v * v;
    double num = v * (135135.0 + v2 * (17325.0 + v2 * (378.0 + v2)));
    double den = 135135.0 + v2 * (62370.0 + v2 * (3150.0 + 28.0 * v2));
    double t = num / den;
    t = (2.0 * t) / (1.0 + t * t);
    t = (2.0 * t) / (1.0 + t * t);
    t = (2.0 * t) / (1.0 + t * t);
    t = (2.0 * t) / (1.0 + t * t);
    return t;
}

static double gelu_tanh_exact(double z) {
    double u = SQRT_2_OVER_PI * (z + GELU_COEFF * z * z * z);
    return 0.5 * z * (1.0 + pade_tanh(u));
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

static int64_t fill_centered(double *dst, int n, int64_t seed, double scale) {
    int64_t s = seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        dst[i] = u * scale;
    }
    return s;
}

static int64_t fill_gamma(double *dst, int n, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 4095LL) * (1.0 / 4096.0);
        dst[i] = 0.875 + u * 0.25;
    }
    return s;
}

static int64_t init_weights(BlockWeights *w) {
    int64_t s = INIT_SEED;
    s = fill_gamma(w->ln_gamma, D_MODEL, s);
    s = fill_centered(w->ln_beta, D_MODEL, s, 0.0625);
    s = fill_gamma(w->rms_gamma, D_MODEL, s);
    s = fill_centered(w->w_up, W_UP_LEN, s, 0.0625);
    s = fill_centered(w->b_up, HIDDEN_DIM, s, 0.03125);
    s = fill_centered(w->w_down, W_DOWN_LEN, s, 0.0625);
    s = fill_centered(w->b_down, D_MODEL, s, 0.03125);
    return s;
}

static void layernorm_token(
    const double *x_row,
    const double *ln_gamma,
    const double *ln_beta,
    double layer_scale,
    double *ln_buf
) {
    double sum = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        sum = sum + x_row[i];
    }
    double mean = sum * INV_D_MODEL;
    double var_sum = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        double d = x_row[i] - mean;
        var_sum = var_sum + d * d;
    }
    double inv_std = 1.0 / sqrt(var_sum * INV_D_MODEL + LN_EPS);
    for (int i = 0; i < D_MODEL; i++) {
        double norm = (x_row[i] - mean) * inv_std;
        ln_buf[i] = norm * (ln_gamma[i] * layer_scale) + ln_beta[i];
    }
}

static double up_proj_gelu_token(
    const double *w_up,
    const double *b_up,
    const double *ln_buf,
    double *hid_buf
) {
    double gelu_l2 = 0.0;
    for (int h = 0; h < HIDDEN_DIM; h++) {
        const double *wr = w_up + h * D_MODEL;
        double acc = b_up[h];
        for (int c = 0; c < D_MODEL; c++) {
            acc = acc + wr[c] * ln_buf[c];
        }
        double g = gelu_tanh_exact(acc);
        hid_buf[h] = g;
        gelu_l2 = gelu_l2 + g * g;
    }
    return gelu_l2;
}

static void residual_down_rmsnorm_token(
    const double *w_down,
    const double *b_down,
    const double *rms_gamma,
    const double *hid_buf,
    double *res_buf,
    double *x_row,
    double rms_scale
) {
    double ss = 0.0;
    for (int r = 0; r < D_MODEL; r++) {
        const double *wr = w_down + r * HIDDEN_DIM;
        double acc = b_down[r];
        for (int h = 0; h < HIDDEN_DIM; h++) {
            acc = acc + wr[h] * hid_buf[h];
        }
        double v = x_row[r] + acc;
        res_buf[r] = v;
        ss = ss + v * v;
    }
    double inv_rms = 1.0 / sqrt(ss * INV_D_MODEL + RMS_EPS);
    for (int r = 0; r < D_MODEL; r++) {
        x_row[r] = res_buf[r] * inv_rms * (rms_gamma[r] * rms_scale);
    }
}

static double run_layer(
    const BlockWeights *w,
    double *x,
    double *ln_buf,
    double *hid_buf,
    double *res_buf,
    int layer
) {
    double layer_scale = 1.0 + 0.015625 * (double)(layer & 7);
    double rms_scale = 1.0 - 0.0078125 * (double)(layer & 7);
    double layer_gelu_l2 = 0.0;
    for (int t = 0; t < SEQ_LEN; t++) {
        double *x_row = x + t * D_MODEL;
        layernorm_token(x_row, w->ln_gamma, w->ln_beta, layer_scale, ln_buf);
        layer_gelu_l2 = layer_gelu_l2 + up_proj_gelu_token(w->w_up, w->b_up, ln_buf, hid_buf);
        residual_down_rmsnorm_token(
            w->w_down, w->b_down, w->rms_gamma, hid_buf, res_buf, x_row, rms_scale
        );
    }
    return layer_gelu_l2;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int n_layers = scale * BASE_LAYERS;

    BlockWeights w;
    w.ln_gamma = (double *)calloc((size_t)D_MODEL, sizeof(double));
    w.ln_beta = (double *)calloc((size_t)D_MODEL, sizeof(double));
    w.rms_gamma = (double *)calloc((size_t)D_MODEL, sizeof(double));
    w.w_up = (double *)calloc((size_t)W_UP_LEN, sizeof(double));
    w.b_up = (double *)calloc((size_t)HIDDEN_DIM, sizeof(double));
    w.w_down = (double *)calloc((size_t)W_DOWN_LEN, sizeof(double));
    w.b_down = (double *)calloc((size_t)D_MODEL, sizeof(double));

    double *x = (double *)calloc((size_t)X_LEN, sizeof(double));
    double *ln_buf = (double *)calloc((size_t)D_MODEL, sizeof(double));
    double *hid_buf = (double *)calloc((size_t)HIDDEN_DIM, sizeof(double));
    double *res_buf = (double *)calloc((size_t)D_MODEL, sizeof(double));

    if (!w.ln_gamma || !w.ln_beta || !w.rms_gamma || !w.w_up || !w.b_up
        || !w.w_down || !w.b_down || !x || !ln_buf || !hid_buf || !res_buf) {
        return 1;
    }

    int64_t seed = init_weights(&w);
    (void)fill_centered(x, X_LEN, seed, 0.5);

    uint64_t fnv = FNV64_OFFSET;
    double total_l2 = 0.0;
    double total_gelu_l2 = 0.0;

    for (int layer = 0; layer < n_layers; layer++) {
        double gelu_l2 = run_layer(&w, x, ln_buf, hid_buf, res_buf, layer);
        double l2 = 0.0;
        for (int i = 0; i < X_LEN; i++) {
            l2 = l2 + x[i] * x[i];
        }
        total_l2 = total_l2 + l2;
        total_gelu_l2 = total_gelu_l2 + gelu_l2;
        fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(l2));
        fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(gelu_l2));
    }

    fnv = fnv64_f64_slice(fnv, x, X_LEN);
    uint64_t l2_bits = f64_to_u64_bits(total_l2);
    uint64_t gelu_bits = f64_to_u64_bits(total_gelu_l2);

    printf("ml_layernorm_gelu_fused scale=%d shape=%dx%d hidden=%d layers=%d "
           "l2_bits=%016llx gelu_bits=%016llx chk=%016llx\n",
           scale, SEQ_LEN, D_MODEL, HIDDEN_DIM, n_layers,
           (unsigned long long)l2_bits,
           (unsigned long long)gelu_bits,
           (unsigned long long)fnv);

    free(w.ln_gamma);
    free(w.ln_beta);
    free(w.rms_gamma);
    free(w.w_up);
    free(w.b_up);
    free(w.w_down);
    free(w.b_down);
    free(x);
    free(ln_buf);
    free(hid_buf);
    free(res_buf);
    return 0;
}
