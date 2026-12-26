/* Mamba Selective State-Space Model (SSM) Scan Benchmark (C99 Reference).
 *
 * Workload: 3-layer Mamba SSM forward pass with pre-RMSNorm, expanded split input projection
 *           (D_MODEL=48 -> 2*D_INNER=192 for x and z branches), causal depthwise 1D convolution
 *           (kernel_size=4) + SiLU activation, input-dependent low-rank delta projection
 *           (DT_RANK=6) + softplus, input-dependent B/C projections (D_STATE=16), exact ZOH
 *           discretization (A_bar = exp(dt * A), B_bar = dt * B * phi1(dt * A)), multi-channel
 *           selective recurrent scan across D_INNER*D_STATE=1536 states/layer (4608 total),
 *           D skip connection, SiLU multiplicative output gating, output projection, residual
 *           connection, and final RMSNorm.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (FP_CONTRACT OFF).
 */


#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_LAYERS = 3,
    D_MODEL = 48,
    D_INNER = 96,
    D_CONV = 4,
    CONV_HIST = D_CONV - 1,
    DT_RANK = 6,
    D_STATE = 16,
    X_PROJ_DIM = DT_RANK + 2 * D_STATE,
    SEQ_LEN = 192,
    SEQS_PER_SCALE = 6,

    /* Weight flat arena offsets (W_SIZE = 60960) */
    L_GAMMA = 0,
    L_WIN = 48,
    L_WCONV = 9264,
    L_BCONV = 9648,
    L_WX = 9744,
    L_WDT = 13392,
    L_BDT = 13968,
    L_A = 14064,
    L_DSKIP = 15600,
    L_WOUT = 15696,
    LAYER_STRIDE = 20304,
    W_GAMMA_FINAL = 60912,
    W_SIZE = 60960,

    /* Mutable state + scratch flat arena offsets (ST_SIZE = 6134) */
    S_U = 0,
    S_UN = 48,
    S_XZ = 96,
    S_XACT = 288,
    S_XPROJ = 384,
    S_DT = 422,
    S_YGATED = 518,
    S_OUT = 614,
    S_CONV_HIST = 662,
    CONV_LAYER_STRIDE = D_INNER * CONV_HIST,
    S_SSM_H = 1526,
    SSM_LAYER_STRIDE = D_INNER * D_STATE,
    ST_SIZE = 6134
};

static const double RMS_EPS = 1.0e-5;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int64_t tokens;
    double sum_y_norm;
    double sum_h_norm;
    double sum_dt;
    double sum_gate;
    uint64_t hash;
} Stats;

static int64_t f64_to_i64(double x) {
    return (int64_t)x;
}

static int64_t round_i64(double x) {
    return f64_to_i64((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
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
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 +
                r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = (k >= 0) ? k : (0 - k);
    double base = (k >= 0) ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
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
    double p1 = 1.0 / 15.0 + u2 * (1.0 / 17.0 + u2 * (1.0 / 19.0));
    double p2 = 1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * (1.0 / 13.0 + u2 * p1));
    double p = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * p2)));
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

static double zoh_phi1(double u, double exp_u) {
    if (fabs_d(u) < 1.0e-4) {
        return 1.0 + u * (0.5 + u * (1.0 / 6.0 + u * (1.0 / 24.0)));
    }
    return (exp_u - 1.0) / u;
}

static uint64_t fnv64_range(uint64_t h, const double *a, int off, int len) {
    for (int i = 0; i < len; ++i) {
        double x = a[off + i];
        uint64_t bits = 0ULL;
        if (x != 0.0) {
            double ax = fabs_d(x);
            int small = (ax < 0.0009765625 && ax > 0.0);
            double m = small ? (ax * 1024.0) : ax;
            int64_t e = small ? 1013 : 1023;
            while (m >= 2.0 && e < 2046) {
                m = m * 0.5;
                e = e + 1;
            }
            while (m > 0.0 && m < 1.0 && e > 0) {
                m = m * 2.0;
                e = e - 1;
            }
            double t = ((e > 0) ? (m - 1.0) : (m * 0.5)) * 1048576.0;
            uint64_t mhi = (uint64_t)(f64_to_i64(t) & 1048575LL);
            uint64_t whi = ((x < 0.0) ? 2147483648ULL : 0ULL) + (uint64_t)e * 1048576ULL + mhi;
            uint64_t wlo = (uint64_t)(f64_to_i64((t - (double)mhi) * 4294967296.0) & 4294967295LL);
            bits = (whi << 32) | wlo;
        }
        h = (h ^ bits) * FNV64_PRIME;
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

static int64_t init_layer_params(double *w, int64_t s, int layer) {
    int base = layer * LAYER_STRIDE;
    for (int i = 0; i < D_MODEL; ++i) {
        s = lcg_next(s);
        w[base + L_GAMMA + i] = 1.0 + (double)((s % 201LL) - 100LL) * 0.001;
    }
    for (int d = 0; d < D_INNER; ++d) {
        for (int k = 0; k < D_CONV; ++k) {
            s = lcg_next(s);
            w[base + L_WCONV + d * D_CONV + k] = (double)((s % 401LL) - 200LL) * 0.002;
        }
        s = lcg_next(s);
        w[base + L_BCONV + d] = (double)((s % 201LL) - 100LL) * 0.0015;
        s = lcg_next(s);
        w[base + L_BDT + d] = -2.1 + (double)(s % 161LL) * 0.009;
        s = lcg_next(s);
        w[base + L_DSKIP + d] = 0.7 + (double)(s % 121LL) * 0.005;
        for (int n = 0; n < D_STATE; ++n) {
            s = lcg_next(s);
            double log_a = fast_ln((double)(n + 1)) + (double)((s % 41LL) - 20LL) * 0.005;
            w[base + L_A + d * D_STATE + n] = 0.0 - fast_exp(log_a);
        }
    }
    for (int i = 0; i < 2 * D_INNER * D_MODEL; ++i) {
        s = lcg_next(s);
        w[base + L_WIN + i] = (double)((s % 601LL) - 300LL) * 0.0005;
    }
    for (int i = 0; i < X_PROJ_DIM * D_INNER; ++i) {
        s = lcg_next(s);
        w[base + L_WX + i] = (double)((s % 601LL) - 300LL) * 0.0004;
    }
    for (int i = 0; i < D_INNER * DT_RANK; ++i) {
        s = lcg_next(s);
        w[base + L_WDT + i] = (double)((s % 501LL) - 250LL) * 0.0012;
    }
    for (int i = 0; i < D_MODEL * D_INNER; ++i) {
        s = lcg_next(s);
        w[base + L_WOUT + i] = (double)((s % 601LL) - 300LL) * 0.0005;
    }
    return s;
}

static void init_weights(double *w) {
    int64_t s = 1357924681LL;
    for (int l = 0; l < N_LAYERS; ++l) {
        s = init_layer_params(w, s, l);
    }
    for (int i = 0; i < D_MODEL; ++i) {
        s = lcg_next(s);
        w[W_GAMMA_FINAL + i] = 1.0 + (double)((s % 201LL) - 100LL) * 0.001;
    }
}

static void rmsnorm(const double *w, double *st, int src_off, int g_off, int dst_off) {
    double ss = 0.0;
    for (int i = 0; i < D_MODEL; ++i) {
        double v = st[src_off + i];
        ss = ss + v * v;
    }
    double inv_rms = 1.0 / sqrt(ss / (double)D_MODEL + RMS_EPS);
    for (int i = 0; i < D_MODEL; ++i) {
        st[dst_off + i] = st[src_off + i] * inv_rms * w[g_off + i];
    }
}

static void matvec(const double *w, double *st, int w_off, int x_off, int dst_off, int rows, int cols) {
    for (int r = 0; r < rows; ++r) {
        int row_off = w_off + r * cols;
        double acc = 0.0;
        for (int c = 0; c < cols; ++c) {
            acc = acc + w[row_off + c] * st[x_off + c];
        }
        st[dst_off + r] = acc;
    }
}

static void causal_conv1d_silu(const double *w, double *st, int base, int layer) {
    int h_layer = S_CONV_HIST + layer * CONV_LAYER_STRIDE;
    for (int d = 0; d < D_INNER; ++d) {
        int hb = h_layer + d * CONV_HIST;
        int wb = base + L_WCONV + d * D_CONV;
        double h0 = st[hb];
        double h1 = st[hb + 1];
        double h2 = st[hb + 2];
        double x_cur = st[S_XZ + d];
        double conv = w[wb] * h0 + w[wb + 1] * h1 + w[wb + 2] * h2 + w[wb + 3] * x_cur + w[base + L_BCONV + d];
        st[hb] = h1;
        st[hb + 1] = h2;
        st[hb + 2] = x_cur;
        st[S_XACT + d] = silu_d(conv);
    }
}

static void ssm_selective_scan_step(
    const double *w,
    double *st,
    int base,
    int layer,
    double *dt_acc_out,
    double *gate_acc_out
) {
    int h_base = S_SSM_H + layer * SSM_LAYER_STRIDE;
    int b_off = S_XPROJ + DT_RANK;
    int c_off = b_off + D_STATE;
    double dt_sum = 0.0;
    double gate_sum = 0.0;
    for (int d = 0; d < D_INNER; ++d) {
        double dt = softplus_d(st[S_DT + d] + w[base + L_BDT + d]);
        double x_d = st[S_XACT + d];
        double z_d = st[S_XZ + D_INNER + d];
        int dn_base = d * D_STATE;
        double y_d = w[base + L_DSKIP + d] * x_d;
        for (int n = 0; n < D_STATE; ++n) {
            double u = dt * w[base + L_A + dn_base + n];
            double a_bar = fast_exp(u);
            double phi1 = zoh_phi1(u, a_bar);
            double b_bar = dt * st[b_off + n] * phi1;
            double h_new = a_bar * st[h_base + dn_base + n] + b_bar * x_d;
            st[h_base + dn_base + n] = h_new;
            y_d = y_d + h_new * st[c_off + n];
        }
        double g_d = silu_d(z_d);
        st[S_YGATED + d] = y_d * g_d;
        dt_sum = dt_sum + dt;
        gate_sum = gate_sum + fabs_d(g_d);
    }
    *dt_acc_out = dt_sum;
    *gate_acc_out = gate_sum;
}

static void mamba_layer_step(const double *w, double *st, int layer, double *dt_out, double *gate_out) {
    int base = layer * LAYER_STRIDE;
    rmsnorm(w, st, S_U, base + L_GAMMA, S_UN);
    matvec(w, st, base + L_WIN, S_UN, S_XZ, 2 * D_INNER, D_MODEL);
    causal_conv1d_silu(w, st, base, layer);
    matvec(w, st, base + L_WX, S_XACT, S_XPROJ, X_PROJ_DIM, D_INNER);
    matvec(w, st, base + L_WDT, S_XPROJ, S_DT, D_INNER, DT_RANK);
    ssm_selective_scan_step(w, st, base, layer, dt_out, gate_out);
    matvec(w, st, base + L_WOUT, S_YGATED, S_OUT, D_MODEL, D_INNER);
    for (int i = 0; i < D_MODEL; ++i) {
        st[S_U + i] = st[S_U + i] + st[S_OUT + i];
    }
}

static void run_sequence(const double *w, double *st, Stats *acc, int seq_id) {
    for (int i = S_CONV_HIST; i < ST_SIZE; ++i) {
        st[i] = 0.0;
    }
    int64_t seed = 42424241LL + (int64_t)seq_id * 1000003LL;
    for (int t = 0; t < SEQ_LEN; ++t) {
        for (int i = 0; i < D_MODEL; ++i) {
            seed = lcg_next(seed);
            double wave = (double)(((t + i * 5 + seq_id * 11) % 37) - 18) * 0.02;
            st[S_U + i] = (double)((seed % 1001LL) - 500LL) * 0.0012 + wave;
        }
        for (int l = 0; l < N_LAYERS; ++l) {
            double dta = 0.0;
            double ga = 0.0;
            mamba_layer_step(w, st, l, &dta, &ga);
            acc->sum_dt = acc->sum_dt + dta;
            acc->sum_gate = acc->sum_gate + ga;
        }
        rmsnorm(w, st, S_U, W_GAMMA_FINAL, S_UN);
        acc->tokens = acc->tokens + 1;
        acc->sum_y_norm = acc->sum_y_norm + l2_norm(st, S_UN, D_MODEL);
        acc->hash = fnv64_range(acc->hash, st, S_UN, D_MODEL);
    }
    int h_total = N_LAYERS * SSM_LAYER_STRIDE;
    acc->sum_h_norm = acc->sum_h_norm + l2_norm(st, S_SSM_H, h_total);
    acc->hash = fnv64_range(acc->hash, st, S_SSM_H, h_total);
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
        free(st);
        free(w);
        return 1;
    }
    init_weights(w);
    Stats stats = {0, 0.0, 0.0, 0.0, 0.0, FNV64_OFFSET};
    for (int seq = 0; seq < n_seqs; ++seq) {
        run_sequence(w, st, &stats, seq);
    }
    printf("ml_mamba_ssm_selective_scan scale=%d seqs=%d layers=%d d=%d inner=%d state=%d seq=%d tokens=%lld\n",
           scale, n_seqs, N_LAYERS, D_MODEL, D_INNER, D_STATE, SEQ_LEN, (long long)stats.tokens);
    printf("stats y_norm_e6=%lld h_norm_e6=%lld dt_sum_e6=%lld gate_sum_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(stats.sum_y_norm * 1.0e6),
           (long long)round_i64(stats.sum_h_norm * 1.0e6),
           (long long)round_i64(stats.sum_dt * 1.0e6),
           (long long)round_i64(stats.sum_gate * 1.0e6),
           (unsigned long long)stats.hash);
    free(st);
    free(w);
    return 0;
}
