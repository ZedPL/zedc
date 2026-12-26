/* Mamba Selective State-Space Model (SSM) Associative Blelloch Scan + SiLU Gating Benchmark (C99).
 *
 * 2-layer Mamba selective SSM forward pass over power-of-2 sequences (T=256):
 *   1. Pre-RMSNorm
 *   2. Expanded input projection (D_MODEL=64 -> x, z in R^{D_INNER=128})
 *   3. Causal depthwise 1D convolution (K=4) + SiLU activation
 *   4. Input-dependent low-rank delta projection (DT_RANK=8) + softplus, and B, C projections (N=16)
 *   5. ZOH discretization (a_t = exp(dt_t * A), b_t = dt_t * B_t * x_t)
 *   6. Associative Blelloch parallel-prefix scan (up-sweep + down-sweep) on the affine semigroup
 *      (a_L, b_L) * (a_R, b_R) = (a_R * a_L, a_R * b_L + b_R) with identity (1.0, 0.0)
 *   7. State readout C_t * h_t + D_skip * x_t, SiLU(z_t) output gating, output projection + residual
 *   8. Final RMSNorm and bit-exact 64-bit FNV-1a checksums over outputs and terminal SSM states.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_LAYERS 2
#define D_MODEL 64
#define D_INNER 128
#define D_CONV 4
#define DT_RANK 8
#define D_STATE 16
#define SEQ_LEN 256
#define SEQS_PER_SCALE 2

#define L_GAMMA 0
#define L_WX (L_GAMMA + D_MODEL)
#define L_WZ (L_WX + D_INNER * D_MODEL)
#define L_WCONV (L_WZ + D_INNER * D_MODEL)
#define L_BCONV (L_WCONV + D_INNER * D_CONV)
#define L_WDT_IN (L_BCONV + D_INNER)
#define L_WDT_OUT (L_WDT_IN + DT_RANK * D_INNER)
#define L_BDT (L_WDT_OUT + D_INNER * DT_RANK)
#define L_WB (L_BDT + D_INNER)
#define L_WC (L_WB + D_STATE * D_INNER)
#define L_A (L_WC + D_STATE * D_INNER)
#define L_DSKIP (L_A + D_INNER * D_STATE)
#define L_WOUT (L_DSKIP + D_INNER)
#define LAYER_STRIDE (L_WOUT + D_MODEL * D_INNER)
#define W_GAMMA_FINAL (N_LAYERS * LAYER_STRIDE)
#define W_SIZE (W_GAMMA_FINAL + D_MODEL)

#define RMS_EPS 1.0e-5

typedef struct {
    int64_t tokens;
    int64_t scan_ops;
    double sum_y_norm;
    double sum_h_norm;
    double sum_dt;
    double sum_gate;
    uint64_t out_hash;
    uint64_t state_hash;
} Stats;

typedef struct {
    double u[SEQ_LEN * D_MODEL];
    double un[SEQ_LEN * D_MODEL];
    double x[D_INNER * SEQ_LEN];
    double z[D_INNER * SEQ_LEN];
    double x_act[D_INNER * SEQ_LEN];
    double dt_mid[SEQ_LEN * DT_RANK];
    double dt[D_INNER * SEQ_LEN];
    double b_proj[D_STATE * SEQ_LEN];
    double c_proj[D_STATE * SEQ_LEN];
    double y_ssm[D_INNER * SEQ_LEN];
    double oa[SEQ_LEN];
    double ob[SEQ_LEN];
    double sa[SEQ_LEN];
    double sb[SEQ_LEN];
    double h_last[N_LAYERS * D_INNER * D_STATE];
} Workspace;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double fast_exp(double x) {
    if (x < -300.0) return 0.0;
    if (x > 300.0) return 1.0e130;
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) acc = acc * base;
        e = e >> 1;
        if (e > 0) base = base * base;
    }
    return p * acc;
}

static double fast_ln(double x) {
    if (x <= 0.0) return -1.0e30;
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
    if (x > 20.0) return x;
    if (x < -20.0) return fast_exp(x);
    return fast_ln(1.0 + fast_exp(x));
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv64_range(uint64_t h, const double *a, int off, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_step(h, round_i64(a[off + i] * 1.0e6));
    }
    return h;
}

static double l2_norm(const double *a, int off, int n) {
    double s = 0.0;
    for (int i = 0; i < n; i++) {
        double v = a[off + i];
        s = s + v * v;
    }
    return sqrt(s);
}

static void init_weights(double *w) {
    int64_t sd = 1357924681LL;
    for (int i = 0; i < W_SIZE; i++) w[i] = 0.0;
    for (int l = 0; l < N_LAYERS; l++) {
        int base = l * LAYER_STRIDE;
        for (int i = 0; i < D_MODEL; i++) {
            sd = lcg_next(sd);
            w[base + L_GAMMA + i] = 0.9 + 0.2 * ((double)(sd & 1023LL) / 1024.0);
        }
        for (int i = 0; i < D_INNER * D_MODEL; i++) {
            sd = lcg_next(sd);
            w[base + L_WX + i] = (((double)(sd & 2047LL) / 1024.0) - 1.0) * 0.125;
        }
        for (int i = 0; i < D_INNER * D_MODEL; i++) {
            sd = lcg_next(sd);
            w[base + L_WZ + i] = (((double)(sd & 2047LL) / 1024.0) - 1.0) * 0.125;
        }
        for (int i = 0; i < D_INNER * D_CONV; i++) {
            sd = lcg_next(sd);
            w[base + L_WCONV + i] = (((double)(sd & 2047LL) / 1024.0) - 1.0) * 0.25;
        }
        for (int i = 0; i < D_INNER; i++) {
            sd = lcg_next(sd);
            w[base + L_BCONV + i] = (((double)(sd & 1023LL) / 512.0) - 1.0) * 0.05;
        }
        for (int i = 0; i < DT_RANK * D_INNER; i++) {
            sd = lcg_next(sd);
            w[base + L_WDT_IN + i] = (((double)(sd & 2047LL) / 1024.0) - 1.0) * 0.08;
        }
        for (int i = 0; i < D_INNER * DT_RANK; i++) {
            sd = lcg_next(sd);
            w[base + L_WDT_OUT + i] = (((double)(sd & 2047LL) / 1024.0) - 1.0) * 0.18;
        }
        for (int i = 0; i < D_INNER; i++) {
            sd = lcg_next(sd);
            w[base + L_BDT + i] = -2.2 + 0.8 * ((double)(sd & 1023LL) / 1024.0);
        }
        for (int i = 0; i < D_STATE * D_INNER; i++) {
            sd = lcg_next(sd);
            w[base + L_WB + i] = (((double)(sd & 2047LL) / 1024.0) - 1.0) * 0.09;
        }
        for (int i = 0; i < D_STATE * D_INNER; i++) {
            sd = lcg_next(sd);
            w[base + L_WC + i] = (((double)(sd & 2047LL) / 1024.0) - 1.0) * 0.09;
        }
        for (int d = 0; d < D_INNER; d++) {
            for (int n = 0; n < D_STATE; n++) {
                sd = lcg_next(sd);
                double jitter = 0.9 + 0.2 * ((double)(sd & 255LL) / 256.0);
                w[base + L_A + d * D_STATE + n] = -((double)(n + 1) * 0.5) * jitter;
            }
        }
        for (int i = 0; i < D_INNER; i++) {
            sd = lcg_next(sd);
            w[base + L_DSKIP + i] = 0.8 + 0.4 * ((double)(sd & 1023LL) / 1024.0);
        }
        for (int i = 0; i < D_MODEL * D_INNER; i++) {
            sd = lcg_next(sd);
            w[base + L_WOUT + i] = (((double)(sd & 2047LL) / 1024.0) - 1.0) * 0.09;
        }
    }
    for (int i = 0; i < D_MODEL; i++) {
        sd = lcg_next(sd);
        w[W_GAMMA_FINAL + i] = 0.9 + 0.2 * ((double)(sd & 1023LL) / 1024.0);
    }
}

static void rmsnorm_seq(const double *w, int g_off, const double *src, double *dst) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int base = t * D_MODEL;
        double ms = 0.0;
        for (int j = 0; j < D_MODEL; j++) {
            double v = src[base + j];
            ms = ms + v * v;
        }
        double inv = 1.0 / sqrt(ms / (double)D_MODEL + RMS_EPS);
        for (int j = 0; j < D_MODEL; j++) {
            dst[base + j] = src[base + j] * inv * w[g_off + j];
        }
    }
}

static void project_in_and_conv(const double *w, int base, Workspace *ws) {
    for (int d = 0; d < D_INNER; d++) {
        int wx_row = base + L_WX + d * D_MODEL;
        int wz_row = base + L_WZ + d * D_MODEL;
        int row_off = d * SEQ_LEN;
        for (int t = 0; t < SEQ_LEN; t++) {
            int u_off = t * D_MODEL;
            double sx = 0.0;
            double sz = 0.0;
            for (int j = 0; j < D_MODEL; j++) {
                double uj = ws->un[u_off + j];
                sx = sx + w[wx_row + j] * uj;
                sz = sz + w[wz_row + j] * uj;
            }
            ws->x[row_off + t] = sx;
            ws->z[row_off + t] = sz;
        }
    }
    for (int d = 0; d < D_INNER; d++) {
        int c_off = base + L_WCONV + d * D_CONV;
        double bias = w[base + L_BCONV + d];
        int row_off = d * SEQ_LEN;
        for (int t = 0; t < SEQ_LEN; t++) {
            double acc = bias;
            for (int k = 0; k < D_CONV; k++) {
                int idx = t - k;
                if (idx >= 0) {
                    acc = acc + w[c_off + k] * ws->x[row_off + idx];
                }
            }
            ws->x_act[row_off + t] = silu_d(acc);
        }
    }
}

static double project_selective_params(const double *w, int base, Workspace *ws) {
    for (int t = 0; t < SEQ_LEN; t++) {
        for (int r = 0; r < DT_RANK; r++) {
            int w_row = base + L_WDT_IN + r * D_INNER;
            double acc = 0.0;
            for (int d = 0; d < D_INNER; d++) {
                acc = acc + w[w_row + d] * ws->x_act[d * SEQ_LEN + t];
            }
            ws->dt_mid[t * DT_RANK + r] = acc;
        }
    }
    double dt_acc = 0.0;
    for (int d = 0; d < D_INNER; d++) {
        int w_row = base + L_WDT_OUT + d * DT_RANK;
        double bias = w[base + L_BDT + d];
        int row_off = d * SEQ_LEN;
        for (int t = 0; t < SEQ_LEN; t++) {
            int m_off = t * DT_RANK;
            double acc = bias;
            for (int r = 0; r < DT_RANK; r++) {
                acc = acc + w[w_row + r] * ws->dt_mid[m_off + r];
            }
            double dt_v = softplus_d(acc);
            ws->dt[row_off + t] = dt_v;
            dt_acc = dt_acc + dt_v;
        }
    }
    for (int n = 0; n < D_STATE; n++) {
        int wb_row = base + L_WB + n * D_INNER;
        int wc_row = base + L_WC + n * D_INNER;
        int row_off = n * SEQ_LEN;
        for (int t = 0; t < SEQ_LEN; t++) {
            double sb = 0.0;
            double sc = 0.0;
            for (int d = 0; d < D_INNER; d++) {
                double xv = ws->x_act[d * SEQ_LEN + t];
                sb = sb + w[wb_row + d] * xv;
                sc = sc + w[wc_row + d] * xv;
            }
            ws->b_proj[row_off + t] = sb;
            ws->c_proj[row_off + t] = sc;
        }
    }
    return dt_acc;
}

static int64_t blelloch_ssm_scan_layer(const double *w, int base, int layer, Workspace *ws) {
    int64_t ops = 0;
    for (int d = 0; d < D_INNER; d++) {
        int d_off = d * SEQ_LEN;
        double d_skip = w[base + L_DSKIP + d];
        for (int t = 0; t < SEQ_LEN; t++) {
            ws->y_ssm[d_off + t] = d_skip * ws->x_act[d_off + t];
        }
        for (int n = 0; n < D_STATE; n++) {
            int n_off = n * SEQ_LEN;
            double a_dn = w[base + L_A + d * D_STATE + n];
            for (int t = 0; t < SEQ_LEN; t++) {
                double dt_v = ws->dt[d_off + t];
                double av = fast_exp(dt_v * a_dn);
                double bv = dt_v * ws->b_proj[n_off + t] * ws->x_act[d_off + t];
                ws->oa[t] = av;
                ws->ob[t] = bv;
                ws->sa[t] = av;
                ws->sb[t] = bv;
            }
            for (int stride = 1; stride < SEQ_LEN; stride = stride * 2) {
                int step = stride * 2;
                for (int i = 0; i < SEQ_LEN; i = i + step) {
                    int left = i + stride - 1;
                    int right = i + step - 1;
                    double aL = ws->sa[left];
                    double bL = ws->sb[left];
                    double aR = ws->sa[right];
                    double bR = ws->sb[right];
                    ws->sa[right] = aR * aL;
                    ws->sb[right] = aR * bL + bR;
                    ops = ops + 1;
                }
            }
            ws->sa[SEQ_LEN - 1] = 1.0;
            ws->sb[SEQ_LEN - 1] = 0.0;
            for (int stride = SEQ_LEN / 2; stride >= 1; stride = stride / 2) {
                int step = stride * 2;
                for (int i = 0; i < SEQ_LEN; i = i + step) {
                    int left = i + stride - 1;
                    int right = i + step - 1;
                    double tA = ws->sa[left];
                    double tB = ws->sb[left];
                    double rA = ws->sa[right];
                    double rB = ws->sb[right];
                    ws->sa[left] = rA;
                    ws->sb[left] = rB;
                    ws->sa[right] = tA * rA;
                    ws->sb[right] = tA * rB + tB;
                    ops = ops + 1;
                }
            }
            double h_fin = 0.0;
            for (int t = 0; t < SEQ_LEN; t++) {
                double ht = ws->oa[t] * ws->sb[t] + ws->ob[t];
                ws->y_ssm[d_off + t] = ws->y_ssm[d_off + t] + ws->c_proj[n_off + t] * ht;
                h_fin = ht;
            }
            ws->h_last[layer * (D_INNER * D_STATE) + d * D_STATE + n] = h_fin;
        }
    }
    return ops;
}

static double gate_and_project_out(const double *w, int base, Workspace *ws) {
    double gate_acc = 0.0;
    for (int d = 0; d < D_INNER; d++) {
        int row_off = d * SEQ_LEN;
        for (int t = 0; t < SEQ_LEN; t++) {
            double g = silu_d(ws->z[row_off + t]);
            ws->y_ssm[row_off + t] = ws->y_ssm[row_off + t] * g;
            gate_acc = gate_acc + g;
        }
    }
    for (int t = 0; t < SEQ_LEN; t++) {
        int u_off = t * D_MODEL;
        for (int m = 0; m < D_MODEL; m++) {
            int w_row = base + L_WOUT + m * D_INNER;
            double acc = 0.0;
            for (int d = 0; d < D_INNER; d++) {
                acc = acc + w[w_row + d] * ws->y_ssm[d * SEQ_LEN + t];
            }
            ws->u[u_off + m] = ws->u[u_off + m] + acc;
        }
    }
    return gate_acc;
}

static void run_sequence(const double *w, Workspace *ws, Stats *st, int seq_idx) {
    int64_t sd = 24681357LL + (int64_t)seq_idx * 999983LL;
    for (int t = 0; t < SEQ_LEN; t++) {
        int u_off = t * D_MODEL;
        for (int j = 0; j < D_MODEL; j++) {
            sd = lcg_next(sd);
            ws->u[u_off + j] = (((double)(sd & 2047LL) / 1024.0) - 1.0) * 0.75;
        }
    }
    for (int l = 0; l < N_LAYERS; l++) {
        int base = l * LAYER_STRIDE;
        rmsnorm_seq(w, base + L_GAMMA, ws->u, ws->un);
        project_in_and_conv(w, base, ws);
        st->sum_dt = st->sum_dt + project_selective_params(w, base, ws);
        st->scan_ops = st->scan_ops + blelloch_ssm_scan_layer(w, base, l, ws);
        st->sum_gate = st->sum_gate + gate_and_project_out(w, base, ws);
    }
    rmsnorm_seq(w, W_GAMMA_FINAL, ws->u, ws->un);
    for (int t = 0; t < SEQ_LEN; t++) {
        st->sum_y_norm = st->sum_y_norm + l2_norm(ws->un, t * D_MODEL, D_MODEL);
    }
    st->out_hash = fnv64_range(st->out_hash, ws->un, 0, SEQ_LEN * D_MODEL);
    int h_total = N_LAYERS * D_INNER * D_STATE;
    st->sum_h_norm = st->sum_h_norm + l2_norm(ws->h_last, 0, h_total);
    st->state_hash = fnv64_range(st->state_hash, ws->h_last, 0, h_total);
    st->tokens = st->tokens + SEQ_LEN;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int n_seqs = SEQS_PER_SCALE * scale;
    double *w = (double *)calloc(W_SIZE, sizeof(double));
    Workspace *ws = (Workspace *)calloc(1, sizeof(Workspace));
    if (!w || !ws) {
        free(w);
        free(ws);
        return 1;
    }
    init_weights(w);
    Stats st;
    st.tokens = 0;
    st.scan_ops = 0;
    st.sum_y_norm = 0.0;
    st.sum_h_norm = 0.0;
    st.sum_dt = 0.0;
    st.sum_gate = 0.0;
    st.out_hash = 14695981039346656037ULL;
    st.state_hash = 14695981039346656037ULL;

    for (int s = 0; s < n_seqs; s++) {
        run_sequence(w, ws, &st, s);
    }

    printf("ml_mamba_selective_ssm scale=%d seqs=%d layers=%d d=%d inner=%d state=%d seq=%d tokens=%lld scan_ops=%lld\n",
           scale, n_seqs, N_LAYERS, D_MODEL, D_INNER, D_STATE, SEQ_LEN,
           (long long)st.tokens, (long long)st.scan_ops);
    printf("result y_norm_e6=%lld h_norm_e6=%lld dt_sum_e6=%lld gate_sum_e6=%lld out_fnv64=%016llx state_fnv64=%016llx\n",
           (long long)round_i64(st.sum_y_norm * 1.0e6),
           (long long)round_i64(st.sum_h_norm * 1.0e6),
           (long long)round_i64(st.sum_dt * 1.0e6),
           (long long)round_i64(st.sum_gate * 1.0e6),
           (unsigned long long)st.out_hash,
           (unsigned long long)st.state_hash);

    free(w);
    free(ws);
    return 0;
}
