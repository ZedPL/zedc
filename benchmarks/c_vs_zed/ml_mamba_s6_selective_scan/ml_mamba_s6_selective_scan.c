/* Mamba S6 Selective State-Space Scan Benchmark (C99 Reference).
 *
 * Workload: 2-layer Mamba S6 selective state-space model forward pass with pre-RMSNorm,
 *           expanded input projection (D_MODEL=64 -> 2*D_INNER=256), causal depthwise 1D
 *           convolution (K=4) + SiLU activation, input-dependent low-rank delta projection
 *           (DT_RANK=8) + softplus, input-dependent B/C projections (D_STATE=16), ZOH
 *           discretization (A_bar = exp(dt * A), B_bar = dt * B), multi-channel recurrent
 *           selective scan across D_INNER*D_STATE=2048 states per layer, D skip connection,
 *           SiLU output gating, output projection, residual add, and final RMSNorm.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (FP_CONTRACT OFF, sqrt only).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_LAYERS = 2,
    D_MODEL = 64,
    D_INNER = 128,
    D_CONV = 4,
    CONV_HIST = D_CONV - 1,
    DT_RANK = 8,
    D_STATE = 16,
    X_PROJ_DIM = DT_RANK + 2 * D_STATE,
    SEQ_LEN = 128,
    SEQS_PER_SCALE = 8,

    /* Weight flat arena offsets (W_SIZE = 67520) */
    L_GAMMA = 0,
    L_WIN = 64,
    L_WCONV = 16448,
    L_BCONV = 16960,
    L_WX = 17088,
    L_WDT = 22208,
    L_BDT = 23232,
    L_A = 23360,
    L_DSKIP = 25408,
    L_WOUT = 25536,
    LAYER_STRIDE = 33728,
    W_GAMMA_FINAL = 67456,
    W_SIZE = 67520,

    /* Mutable state + scratch flat arena offsets (ST_SIZE = 5736) */
    S_U = 0,
    S_UN = 64,
    S_XZ = 128,
    S_XACT = 384,
    S_XPROJ = 512,
    S_DT = 552,
    S_YGATED = 680,
    S_OUT = 808,
    S_CONV_HIST = 872,
    CONV_LAYER_STRIDE = D_INNER * CONV_HIST,
    S_SSM_H = 1640,
    SSM_LAYER_STRIDE = D_INNER * D_STATE,
    ST_SIZE = 5736
};

static const double RMS_EPS = 1.0e-5;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int64_t tokens;
    double sum_y_norm;
    double sum_h_norm;
    double sum_dt;
    uint64_t hash;
} Stats;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = (x - (double)k * (2977044471.0 / 4294967296.0)) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = (k >= 0) ? k : (0 - k);
    double base = (k >= 0) ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0LL) {
            sc = sc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static double fast_ln(double x) {
    if (x <= 0.0) {
        return -1.0e30;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 1.4142135623730951) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 0.7071067811865476) {
        m = m * 2.0;
        e = e - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p1 = (1.0 / 15.0) + u2 * ((1.0 / 17.0) + u2 * (1.0 / 19.0));
    double p2 = (1.0 / 9.0) + u2 * ((1.0 / 11.0) + u2 * ((1.0 / 13.0) + u2 * p1));
    double p = 1.0 + u2 * ((1.0 / 3.0) + u2 * ((1.0 / 5.0) + u2 * ((1.0 / 7.0) + u2 * p2)));
    return 2.0 * u * p + (double)e * 0.6931471805599453;
}

static double silu_d(double x) {
    if (x >= 0.0) {
        return x / (1.0 + fast_exp(0.0 - x));
    }
    double ex = fast_exp(x);
    return x * (ex / (1.0 + ex));
}

static double softplus_d(double x) {
    if (x > 20.0) {
        return x;
    }
    if (x < -20.0) {
        return fast_exp(x);
    }
    return fast_ln(1.0 + fast_exp(x));
}

static uint64_t fnv64_mix_f64(uint64_t h, double x) {
    uint64_t bits = 0ULL;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    return (h ^ bits) * FNV64_PRIME;
}

static uint64_t fnv64_range(uint64_t h, const double *a, int off, int len) {
    for (int i = 0; i < len; ++i) {
        h = fnv64_mix_f64(h, a[off + i]);
    }
    return h;
}

static double l2_norm(const double *a, int off, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; ++i) {
        double v = a[off + i];
        acc = acc + v * v;
    }
    return sqrt(acc);
}

static void init_weights(double *w) {
    int64_t s = 246813579LL;
    for (int i = 0; i < W_SIZE; ++i) {
        s = lcg_next(s);
        w[i] = (double)((s % 2001LL) - 1000LL) * 0.00016;
    }
    for (int l = 0; l < N_LAYERS; ++l) {
        int base = l * LAYER_STRIDE;
        for (int i = 0; i < D_MODEL; ++i) {
            s = lcg_next(s);
            w[base + L_GAMMA + i] = 1.0 + (double)((s % 201LL) - 100LL) * 0.001;
        }
        for (int d = 0; d < D_INNER; ++d) {
            s = lcg_next(s);
            w[base + L_BDT + d] = -1.6 + (double)((s % 2001LL) - 1000LL) * 0.0004;
            s = lcg_next(s);
            w[base + L_DSKIP + d] = 0.75 + (double)((s % 2001LL) - 1000LL) * 0.00025;
            for (int n = 0; n < D_STATE; ++n) {
                s = lcg_next(s);
                double a_log = -0.35 - 0.12 * (double)n + (double)((s % 2001LL) - 1000LL) * 0.0002;
                w[base + L_A + d * D_STATE + n] = 0.0 - fast_exp(a_log);
            }
        }
    }
    for (int i = 0; i < D_MODEL; ++i) {
        s = lcg_next(s);
        w[W_GAMMA_FINAL + i] = 1.0 + (double)((s % 201LL) - 100LL) * 0.001;
    }
}

static void rmsnorm(const double *w, double *st, int in_off, int g_off, int out_off) {
    double ss = 0.0;
    for (int i = 0; i < D_MODEL; ++i) {
        double v = st[in_off + i];
        ss = ss + v * v;
    }
    double inv_rms = 1.0 / sqrt(ss / (double)D_MODEL + RMS_EPS);
    for (int i = 0; i < D_MODEL; ++i) {
        st[out_off + i] = st[in_off + i] * inv_rms * w[g_off + i];
    }
}

static void matvec(const double *w, double *st, int w_off, int x_off, int y_off, int rows, int cols) {
    for (int r = 0; r < rows; ++r) {
        int row_off = w_off + r * cols;
        double acc = 0.0;
        for (int c = 0; c < cols; ++c) {
            acc = acc + w[row_off + c] * st[x_off + c];
        }
        st[y_off + r] = acc;
    }
}

static double mamba_layer_step(const double *w, double *st, int layer) {
    int lbase = layer * LAYER_STRIDE;
    int conv_base = S_CONV_HIST + layer * CONV_LAYER_STRIDE;
    int h_base = S_SSM_H + layer * SSM_LAYER_STRIDE;

    /* Stage 1 & 2: Pre-RMSNorm + in_proj -> [x_in (128), z_gate (128)] */
    rmsnorm(w, st, S_U, lbase + L_GAMMA, S_UN);
    matvec(w, st, lbase + L_WIN, S_UN, S_XZ, 2 * D_INNER, D_MODEL);

    /* Stage 3: Causal depthwise 1D conv (K=4) + SiLU + rolling history shift */
    for (int d = 0; d < D_INNER; ++d) {
        int h_off = conv_base + d * CONV_HIST;
        int wc_off = lbase + L_WCONV + d * D_CONV;
        double x0 = st[S_XZ + d];
        double h0 = st[h_off];
        double h1 = st[h_off + 1];
        double h2 = st[h_off + 2];
        double cv = w[lbase + L_BCONV + d] + w[wc_off] * x0 + w[wc_off + 1] * h0
            + w[wc_off + 2] * h1 + w[wc_off + 3] * h2;
        st[h_off + 2] = h1;
        st[h_off + 1] = h0;
        st[h_off] = x0;
        st[S_XACT + d] = silu_d(cv);
    }

    /* Stage 4: Input-dependent x_proj -> [dt_raw (8), B_t (16), C_t (16)] and dt_proj + softplus */
    matvec(w, st, lbase + L_WX, S_XACT, S_XPROJ, X_PROJ_DIM, D_INNER);
    double dt_acc = 0.0;
    for (int d = 0; d < D_INNER; ++d) {
        int row_off = lbase + L_WDT + d * DT_RANK;
        double acc = w[lbase + L_BDT + d];
        for (int r = 0; r < DT_RANK; ++r) {
            acc = acc + w[row_off + r] * st[S_XPROJ + r];
        }
        double dt_v = softplus_d(acc);
        st[S_DT + d] = dt_v;
        dt_acc = dt_acc + dt_v;
    }

    /* Stage 5 & 6a: Selective ZOH discretization + recurrent scan + skip + SiLU gate */
    int b_off = S_XPROJ + DT_RANK;
    int c_off = b_off + D_STATE;
    for (int d = 0; d < D_INNER; ++d) {
        double dt_d = st[S_DT + d];
        double x_d = st[S_XACT + d];
        int a_off = lbase + L_A + d * D_STATE;
        int sh_off = h_base + d * D_STATE;
        double y_ssm = 0.0;
        for (int n = 0; n < D_STATE; ++n) {
            double a_bar = fast_exp(dt_d * w[a_off + n]);
            double b_bar_x = dt_d * st[b_off + n] * x_d;
            double h_new = a_bar * st[sh_off + n] + b_bar_x;
            st[sh_off + n] = h_new;
            y_ssm = y_ssm + st[c_off + n] * h_new;
        }
        double y_skip = y_ssm + w[lbase + L_DSKIP + d] * x_d;
        st[S_YGATED + d] = y_skip * silu_d(st[S_XZ + D_INNER + d]);
    }

    /* Stage 6b: Output projection + residual add */
    matvec(w, st, lbase + L_WOUT, S_YGATED, S_OUT, D_MODEL, D_INNER);
    for (int i = 0; i < D_MODEL; ++i) {
        st[S_U + i] = st[S_U + i] + st[S_OUT + i];
    }
    return dt_acc;
}

static void run_sequence(const double *w, double *st, Stats *acc, int seq) {
    for (int i = 0; i < ST_SIZE; ++i) {
        st[i] = 0.0;
    }
    int64_t seed = 104729LL + (int64_t)seq * 7919LL;
    for (int t = 0; t < SEQ_LEN; ++t) {
        for (int i = 0; i < D_MODEL; ++i) {
            seed = lcg_next(seed);
            st[S_U + i] = (double)((seed % 2001LL) - 1000LL) * 0.00075;
        }
        for (int l = 0; l < N_LAYERS; ++l) {
            acc->sum_dt = acc->sum_dt + mamba_layer_step(w, st, l);
        }
        rmsnorm(w, st, S_U, W_GAMMA_FINAL, S_UN);
        acc->sum_y_norm = acc->sum_y_norm + l2_norm(st, S_UN, D_MODEL);
        acc->hash = fnv64_range(acc->hash, st, S_UN, D_MODEL);
        acc->tokens = acc->tokens + 1;
    }
    acc->sum_h_norm = acc->sum_h_norm + l2_norm(st, S_SSM_H, N_LAYERS * SSM_LAYER_STRIDE);
    acc->hash = fnv64_range(acc->hash, st, S_SSM_H, N_LAYERS * SSM_LAYER_STRIDE);
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc > 100000LL) {
            return def_val;
        }
        acc = acc * 10LL + (int64_t)(b - '0');
    }
    return (acc > 0LL && acc <= 1000000LL) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_seqs = SEQS_PER_SCALE * scale;
    double *w = (double *)malloc((size_t)W_SIZE * sizeof(double));
    double *st = (double *)malloc((size_t)ST_SIZE * sizeof(double));
    if (w == NULL || st == NULL) {
        free(w);
        free(st);
        return 1;
    }
    init_weights(w);
    Stats stats = {0, 0.0, 0.0, 0.0, FNV64_OFFSET};
    for (int seq = 0; seq < n_seqs; ++seq) {
        run_sequence(w, st, &stats, seq);
    }
    printf("ml_mamba_s6_selective_scan scale=%d seqs=%d layers=%d d=%d inner=%d state=%d seq=%d tokens=%lld\n",
           scale, n_seqs, N_LAYERS, D_MODEL, D_INNER, D_STATE, SEQ_LEN, (long long)stats.tokens);
    printf("stats y_norm_e6=%lld h_norm_e6=%lld dt_sum_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(stats.sum_y_norm * 1.0e6),
           (long long)round_i64(stats.sum_h_norm * 1.0e6),
           (long long)round_i64(stats.sum_dt * 1.0e6),
           (unsigned long long)stats.hash);
    free(st);
    free(w);
    return 0;
}
