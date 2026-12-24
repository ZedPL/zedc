/* Multi-Head Transformer Block Forward + Analytical Backprop Benchmark (C99 Reference).
 *
 * Architecture: RMSNorm -> RoPE(Q,K) -> Causal Scaled Dot-Product Self-Attention -> Residual
 *               -> RMSNorm -> SwiGLU FFN -> Residual -> MSE Loss -> Full Analytical Backprop
 * Config:       S=32, D=64, H=4 (d_h=16), D_ff=128, 2*scale micro-steps (2-step grad accum + SGD)
 * Parity:       Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    SEQ_S = 32, D_MODEL = 64, N_HEADS = 4, D_HEAD = 16, HALF_DH = 8, D_FF = 128,
    SD = 2048, SDFF = 4096, DD = 4096, DFD = 8192, HSS = 4096,
    P_G1 = 0, P_WQ = 64, P_WK = 4160, P_WV = 8256, P_WO = 12352,
    P_G2 = 16448, P_WG = 16512, P_WU = 24704, P_WD = 32896, N_PARAMS = 41088,
    A_X = 0, A_RMS1 = 2048, A_XN1 = 2080, A_Q = 4128, A_K = 6176, A_V = 8224,
    A_PROBS = 10272, A_CTX = 14368, A_H1 = 16416, A_RMS2 = 18464, A_H1N = 18496,
    A_GATE = 20544, A_UP = 24640, A_ACT = 28736, A_Y = 32832, A_SCR = 34880, N_ACTS = 34912,
    G_DY = 0, G_DACT = 2048, G_DGATE = 6144, G_DUP = 10240, G_DH1N = 14336,
    G_DH1 = 16384, G_DCTX = 18432, G_DQ = 20480, G_DK = 22528, G_DV = 24576,
    G_DXN1 = 26624, G_DX = 28672, G_SCR = 30720, N_DACTS = 30752
};

static const double RMS_EPS = 1.0e-5;
static const double STEP_LR = 0.25;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double s;
    double c;
} SinCos;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483648LL;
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
    double p = 1.0 / 39916800.0 + r * (1.0 / 479001600.0);
    p = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * p);
    p = 1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p);
    p = 1.0 / 120.0 + r * (1.0 / 720.0 + r * p);
    p = 1.0 / 6.0 + r * (1.0 / 24.0 + r * p);
    p = 1.0 + r * (1.0 + r * (0.5 + r * p));
    int64_t e = (k >= 0) ? k : -k;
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

static SinCos fast_sincos(double x) {
    int64_t q = round_i64(x * 0.6366197723675814);
    double r = (x - (double)q * (3373259426.0 / 2147483648.0)) - (double)q * 6.07710050650619225e-11;
    double m = 0.0 - r * r;
    double sp = 1.0 / 6227020800.0 + m * (1.0 / 1307674368000.0);
    sp = 1.0 / 362880.0 + m * (1.0 / 39916800.0 + m * sp);
    sp = 1.0 / 120.0 + m * (1.0 / 5040.0 + m * sp);
    double sr = r * (1.0 + m * (1.0 / 6.0 + m * sp));
    double cp = 1.0 / 87178291200.0 + m * (1.0 / 20922789888000.0);
    cp = 1.0 / 3628800.0 + m * (1.0 / 479001600.0 + m * cp);
    cp = 1.0 / 720.0 + m * (1.0 / 40320.0 + m * cp);
    double cr = 1.0 + m * (0.5 + m * (1.0 / 24.0 + m * cp));
    int quad = (int)(q & 3LL);
    SinCos res;
    if (quad == 0) {
        res.s = sr;
        res.c = cr;
    } else if (quad == 1) {
        res.s = cr;
        res.c = 0.0 - sr;
    } else if (quad == 2) {
        res.s = 0.0 - sr;
        res.c = 0.0 - cr;
    } else {
        res.s = 0.0 - cr;
        res.c = sr;
    }
    return res;
}

static uint64_t fnv64_range(uint64_t h, const double *a, int off, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t bits = 0;
        double x = a[off + i];
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        h = (h ^ bits) * FNV64_PRIME;
    }
    return h;
}

static double l2_norm_range(const double *a, int off, int len) {
    double s = 0.0;
    for (int i = 0; i < len; i++) {
        double v = a[off + i];
        s = s + v * v;
    }
    return sqrt(s);
}

static void init_data(double *xs, double *ys, double *rcos, double *rsin) {
    int64_t sx = 104729LL;
    int64_t sy = 224737LL;
    for (int i = 0; i < 2 * SD; i++) {
        sx = lcg_next(sx);
        xs[i] = (double)((sx % 2001LL) - 1000LL) * 0.001;
        sy = lcg_next(sy);
        ys[i] = (double)((sy % 2001LL) - 1000LL) * 0.001;
    }
    for (int pos = 0; pos < SEQ_S; pos++) {
        for (int j = 0; j < HALF_DH; j++) {
            double inv_f = fast_exp((0.0 - 9.210340371976184) * (double)(2 * j) / (double)D_HEAD);
            SinCos sc = fast_sincos((double)pos * inv_f);
            rcos[pos * HALF_DH + j] = sc.c;
            rsin[pos * HALF_DH + j] = sc.s;
        }
    }
}

static void init_params(double *params) {
    int64_t seed = 13371337LL;
    for (int i = 0; i < N_PARAMS; i++) {
        seed = lcg_next(seed);
        if (i < P_WQ || (i >= P_G2 && i < P_WG)) {
            params[i] = 1.0 + (double)((seed % 201LL) - 100LL) * 0.001;
        } else if (i < P_G2) {
            params[i] = (double)((seed % 2001LL) - 1000LL) * 0.000125;
        } else {
            params[i] = (double)((seed % 2001LL) - 1000LL) * 0.0001;
        }
    }
}

static void mm_nt_acts(
    double *acts, int c_off, int a_off, const double *w, int w_off, int res_off, int m, int k, int n
) {
    for (int i = 0; i < m; i++) {
        int a_row = a_off + i * k;
        int c_row = c_off + i * n;
        for (int j = 0; j < n; j++) {
            int w_row = w_off + j * k;
            double acc = 0.0;
            for (int p = 0; p < k; p++) {
                acc = acc + acts[a_row + p] * w[w_row + p];
            }
            acts[c_row + j] = (res_off >= 0) ? (acts[res_off + i * n + j] + acc) : acc;
        }
    }
}

static void mm_tn_acc(
    double *grads, int g_off, const double *dy, int dy_off, const double *x, int x_off,
    int m, int out_d, int in_d
) {
    for (int o = 0; o < out_d; o++) {
        int g_row = g_off + o * in_d;
        for (int i = 0; i < in_d; i++) {
            double acc = 0.0;
            for (int s = 0; s < m; s++) {
                acc = acc + dy[dy_off + s * out_d + o] * x[x_off + s * in_d + i];
            }
            grads[g_row + i] = grads[g_row + i] + acc;
        }
    }
}

static void mm_nn_self(
    double *dacts, int dst_off, int a_off, const double *w, int w_off, int m, int k, int n, int acc_mode
) {
    for (int s = 0; s < m; s++) {
        int a_row = a_off + s * k;
        int d_row = dst_off + s * n;
        for (int i = 0; i < n; i++) {
            double acc = 0.0;
            for (int o = 0; o < k; o++) {
                acc = acc + dacts[a_row + o] * w[w_off + o * n + i];
            }
            dacts[d_row + i] = (acc_mode != 0) ? (dacts[d_row + i] + acc) : acc;
        }
    }
}

static void rmsnorm_fwd(
    double *acts, int x_off, const double *params, int g_off, int rms_off, int out_off
) {
    for (int s = 0; s < SEQ_S; s++) {
        int row = s * D_MODEL;
        double ss = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double v = acts[x_off + row + d];
            ss = ss + v * v;
        }
        double r = 1.0 / sqrt(ss / (double)D_MODEL + RMS_EPS);
        acts[rms_off + s] = r;
        for (int d = 0; d < D_MODEL; d++) {
            acts[out_off + row + d] = acts[x_off + row + d] * r * params[g_off + d];
        }
    }
}

static void apply_rope(double *buf, int base, const double *rcos, const double *rsin, double sign) {
    for (int s = 0; s < SEQ_S; s++) {
        for (int h = 0; h < N_HEADS; h++) {
            int hoff = base + s * D_MODEL + h * D_HEAD;
            for (int j = 0; j < HALF_DH; j++) {
                double c = rcos[s * HALF_DH + j];
                double sn = sign * rsin[s * HALF_DH + j];
                int i0 = hoff + 2 * j;
                double v0 = buf[i0];
                double v1 = buf[i0 + 1];
                buf[i0] = v0 * c - v1 * sn;
                buf[i0 + 1] = v0 * sn + v1 * c;
            }
        }
    }
}

static void attn_fwd(double *acts) {
    double inv_sqrt_dh = 1.0 / sqrt((double)D_HEAD);
    for (int h = 0; h < N_HEADS; h++) {
        int hoff = h * D_HEAD;
        for (int i = 0; i < SEQ_S; i++) {
            int poff = A_PROBS + (h * SEQ_S + i) * SEQ_S;
            double max_s = -1.0e30;
            for (int j = 0; j <= i; j++) {
                double dot = 0.0;
                for (int d = 0; d < D_HEAD; d++) {
                    dot = dot + acts[A_Q + i * D_MODEL + hoff + d] * acts[A_K + j * D_MODEL + hoff + d];
                }
                double sc = dot * inv_sqrt_dh;
                acts[A_SCR + j] = sc;
                if (j == 0 || sc > max_s) {
                    max_s = sc;
                }
            }
            double sum_e = 0.0;
            for (int j = 0; j <= i; j++) {
                double ev = fast_exp(acts[A_SCR + j] - max_s);
                acts[A_SCR + j] = ev;
                sum_e = sum_e + ev;
            }
            double inv_sum = 1.0 / sum_e;
            for (int j = 0; j <= i; j++) {
                acts[poff + j] = acts[A_SCR + j] * inv_sum;
            }
            for (int d = 0; d < D_HEAD; d++) {
                double acc = 0.0;
                for (int j = 0; j <= i; j++) {
                    acc = acc + acts[poff + j] * acts[A_V + j * D_MODEL + hoff + d];
                }
                acts[A_CTX + i * D_MODEL + hoff + d] = acc;
            }
        }
    }
}

static void block_fwd(
    double *acts, const double *xs, int mb_off, const double *params,
    const double *rcos, const double *rsin
) {
    for (int i = 0; i < SD; i++) {
        acts[A_X + i] = xs[mb_off + i];
    }
    rmsnorm_fwd(acts, A_X, params, P_G1, A_RMS1, A_XN1);
    mm_nt_acts(acts, A_Q, A_XN1, params, P_WQ, -1, SEQ_S, D_MODEL, D_MODEL);
    mm_nt_acts(acts, A_K, A_XN1, params, P_WK, -1, SEQ_S, D_MODEL, D_MODEL);
    mm_nt_acts(acts, A_V, A_XN1, params, P_WV, -1, SEQ_S, D_MODEL, D_MODEL);
    apply_rope(acts, A_Q, rcos, rsin, 1.0);
    apply_rope(acts, A_K, rcos, rsin, 1.0);
    attn_fwd(acts);
    mm_nt_acts(acts, A_H1, A_CTX, params, P_WO, A_X, SEQ_S, D_MODEL, D_MODEL);
    rmsnorm_fwd(acts, A_H1, params, P_G2, A_RMS2, A_H1N);
    mm_nt_acts(acts, A_GATE, A_H1N, params, P_WG, -1, SEQ_S, D_MODEL, D_FF);
    mm_nt_acts(acts, A_UP, A_H1N, params, P_WU, -1, SEQ_S, D_MODEL, D_FF);
    for (int i = 0; i < SDFF; i++) {
        double g = acts[A_GATE + i];
        double sig = 1.0 / (1.0 + fast_exp(0.0 - g));
        acts[A_ACT + i] = g * sig * acts[A_UP + i];
    }
    mm_nt_acts(acts, A_Y, A_ACT, params, P_WD, A_H1, SEQ_S, D_FF, D_MODEL);
}

static double mse_loss_grad(const double *acts, const double *ys, int mb_off, double *dacts) {
    double inv_sd = 1.0 / (double)SD;
    double scale_dy = 2.0 * inv_sd;
    double loss_sum = 0.0;
    for (int i = 0; i < SD; i++) {
        double diff = acts[A_Y + i] - ys[mb_off + i];
        loss_sum = loss_sum + diff * diff;
        dacts[G_DY + i] = scale_dy * diff;
    }
    return loss_sum * inv_sd;
}

static void rmsnorm_bwd_gamma(
    double *grads, int g_off, const double *dacts, int dy_off,
    const double *acts, int x_off, int rms_off
) {
    for (int d = 0; d < D_MODEL; d++) {
        double dg = 0.0;
        for (int s = 0; s < SEQ_S; s++) {
            dg = dg + dacts[dy_off + s * D_MODEL + d] * acts[x_off + s * D_MODEL + d] * acts[rms_off + s];
        }
        grads[g_off + d] = grads[g_off + d] + dg;
    }
}

static void rmsnorm_bwd_x(
    double *dacts, int dst_off, int res_off, int dy_off, const double *acts,
    int x_off, int rms_off, const double *params, int g_off
) {
    double inv_d = 1.0 / (double)D_MODEL;
    for (int s = 0; s < SEQ_S; s++) {
        int row = s * D_MODEL;
        double r = acts[rms_off + s];
        double dot = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            dot = dot + dacts[dy_off + row + d] * params[g_off + d] * acts[x_off + row + d];
        }
        double coeff = r * r * inv_d * dot;
        for (int d = 0; d < D_MODEL; d++) {
            double dh = r * (dacts[dy_off + row + d] * params[g_off + d] - coeff * acts[x_off + row + d]);
            dacts[dst_off + row + d] = dacts[res_off + row + d] + dh;
        }
    }
}

static void attn_bwd(double *dacts, const double *acts) {
    memset(dacts + G_DQ, 0, (size_t)(3 * SD) * sizeof(double));
    double inv_sqrt_dh = 1.0 / sqrt((double)D_HEAD);
    for (int h = 0; h < N_HEADS; h++) {
        int hoff = h * D_HEAD;
        for (int i = 0; i < SEQ_S; i++) {
            int poff = A_PROBS + (h * SEQ_S + i) * SEQ_S;
            double dot_p = 0.0;
            for (int j = 0; j <= i; j++) {
                double pij = acts[poff + j];
                double dpj = 0.0;
                for (int d = 0; d < D_HEAD; d++) {
                    double dc = dacts[G_DCTX + i * D_MODEL + hoff + d];
                    int vidx = j * D_MODEL + hoff + d;
                    dpj = dpj + dc * acts[A_V + vidx];
                    dacts[G_DV + vidx] = dacts[G_DV + vidx] + pij * dc;
                }
                dacts[G_SCR + j] = dpj;
                dot_p = dot_p + pij * dpj;
            }
            for (int j = 0; j <= i; j++) {
                double ds = acts[poff + j] * (dacts[G_SCR + j] - dot_p) * inv_sqrt_dh;
                for (int d = 0; d < D_HEAD; d++) {
                    int qi = i * D_MODEL + hoff + d;
                    int kj = j * D_MODEL + hoff + d;
                    dacts[G_DQ + qi] = dacts[G_DQ + qi] + ds * acts[A_K + kj];
                    dacts[G_DK + kj] = dacts[G_DK + kj] + ds * acts[A_Q + qi];
                }
            }
        }
    }
}

static void block_bwd(
    double *dacts, double *grads, const double *acts, const double *params,
    const double *rcos, const double *rsin
) {
    mm_tn_acc(grads, P_WD, dacts, G_DY, acts, A_ACT, SEQ_S, D_MODEL, D_FF);
    mm_nn_self(dacts, G_DACT, G_DY, params, P_WD, SEQ_S, D_MODEL, D_FF, 0);
    for (int i = 0; i < SDFF; i++) {
        double da = dacts[G_DACT + i];
        double g = acts[A_GATE + i];
        double sig = 1.0 / (1.0 + fast_exp(0.0 - g));
        double silu = g * sig;
        dacts[G_DGATE + i] = da * acts[A_UP + i] * (sig * (1.0 + g * (1.0 - sig)));
        dacts[G_DUP + i] = da * silu;
    }
    mm_tn_acc(grads, P_WG, dacts, G_DGATE, acts, A_H1N, SEQ_S, D_FF, D_MODEL);
    mm_tn_acc(grads, P_WU, dacts, G_DUP, acts, A_H1N, SEQ_S, D_FF, D_MODEL);
    mm_nn_self(dacts, G_DH1N, G_DGATE, params, P_WG, SEQ_S, D_FF, D_MODEL, 0);
    mm_nn_self(dacts, G_DH1N, G_DUP, params, P_WU, SEQ_S, D_FF, D_MODEL, 1);
    rmsnorm_bwd_gamma(grads, P_G2, dacts, G_DH1N, acts, A_H1, A_RMS2);
    rmsnorm_bwd_x(dacts, G_DH1, G_DY, G_DH1N, acts, A_H1, A_RMS2, params, P_G2);
    mm_tn_acc(grads, P_WO, dacts, G_DH1, acts, A_CTX, SEQ_S, D_MODEL, D_MODEL);
    mm_nn_self(dacts, G_DCTX, G_DH1, params, P_WO, SEQ_S, D_MODEL, D_MODEL, 0);
    attn_bwd(dacts, acts);
    apply_rope(dacts, G_DQ, rcos, rsin, -1.0);
    apply_rope(dacts, G_DK, rcos, rsin, -1.0);
    mm_tn_acc(grads, P_WQ, dacts, G_DQ, acts, A_XN1, SEQ_S, D_MODEL, D_MODEL);
    mm_tn_acc(grads, P_WK, dacts, G_DK, acts, A_XN1, SEQ_S, D_MODEL, D_MODEL);
    mm_tn_acc(grads, P_WV, dacts, G_DV, acts, A_XN1, SEQ_S, D_MODEL, D_MODEL);
    mm_nn_self(dacts, G_DXN1, G_DQ, params, P_WQ, SEQ_S, D_MODEL, D_MODEL, 0);
    mm_nn_self(dacts, G_DXN1, G_DK, params, P_WK, SEQ_S, D_MODEL, D_MODEL, 1);
    mm_nn_self(dacts, G_DXN1, G_DV, params, P_WV, SEQ_S, D_MODEL, D_MODEL, 1);
    rmsnorm_bwd_gamma(grads, P_G1, dacts, G_DXN1, acts, A_X, A_RMS1);
    rmsnorm_bwd_x(dacts, G_DX, G_DH1, G_DXN1, acts, A_X, A_RMS1, params, P_G1);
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
    int steps = 2 * scale;
    static double xs[2 * SD], ys[2 * SD], rcos[SEQ_S * HALF_DH], rsin[SEQ_S * HALF_DH];
    static double params[N_PARAMS], grads[N_PARAMS], acts[N_ACTS], dacts[N_DACTS];
    init_data(xs, ys, rcos, rsin);
    init_params(params);
    memset(grads, 0, sizeof(grads));
    memset(acts, 0, sizeof(acts));
    memset(dacts, 0, sizeof(dacts));
    double init_loss = 0.0;
    double final_loss = 0.0;
    for (int step = 0; step < steps; step++) {
        int mb_off = (step % 2) * SD;
        if (step % 2 == 0) {
            memset(grads, 0, sizeof(grads));
        }
        block_fwd(acts, xs, mb_off, params, rcos, rsin);
        double loss = mse_loss_grad(acts, ys, mb_off, dacts);
        if (step == 0) {
            init_loss = loss;
        }
        final_loss = loss;
        block_bwd(dacts, grads, acts, params, rcos, rsin);
        if (step % 2 == 1) {
            for (int i = 0; i < N_PARAMS; i++) {
                params[i] = params[i] - STEP_LR * grads[i];
            }
        }
    }
    double out_norm = l2_norm_range(acts, A_Y, SD);
    double grad_norm = l2_norm_range(grads, 0, N_PARAMS);
    double dx_norm = l2_norm_range(dacts, G_DX, SD);
    uint64_t h_w = fnv64_range(FNV64_OFFSET, params, 0, N_PARAMS);
    uint64_t h_g = fnv64_range(fnv64_range(FNV64_OFFSET, grads, 0, N_PARAMS), dacts, G_DX, SD);
    printf("transformer_attn scale=%d steps=%d S=%d D=%d H=%d D_ff=%d params=%d\n",
           scale, steps, SEQ_S, D_MODEL, N_HEADS, D_FF, N_PARAMS);
    printf("init_loss_e6=%lld final_loss_e6=%lld\n",
           (long long)round_i64(init_loss * 1.0e6), (long long)round_i64(final_loss * 1.0e6));
    printf("out_norm_e6=%lld grad_norm_e6=%lld dx_norm_e6=%lld\n",
           (long long)round_i64(out_norm * 1.0e6),
           (long long)round_i64(grad_norm * 1.0e6),
           (long long)round_i64(dx_norm * 1.0e6));
    printf("weights_fnv64=%016llx grads_fnv64=%016llx\n",
           (unsigned long long)h_w, (unsigned long long)h_g);
    return 0;
}
