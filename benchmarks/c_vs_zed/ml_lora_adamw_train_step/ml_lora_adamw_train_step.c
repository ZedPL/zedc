// Transformer LoRA (rank-r A*B adapters) forward + analytic backprop + AdamW decoupled weight decay
// + cosine LR schedule over multi-step mini-batches (C99 reference, bit-exact with Pure Zed).

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    D_MODEL = 64,
    N_HEADS = 4,
    HEAD_DIM = 16,
    LORA_R = 8,
    D_FF = 128,
    VOCAB = 64,
    SEQ_LEN = 16,
    BATCH = 4,

    // Frozen base weight offsets (total 41088 f64)
    OFF_ETOK = 0,
    OFF_G1 = 4096,
    OFF_WQ = 4160,
    OFF_WK = 8256,
    OFF_WV = 12352,
    OFF_WO = 16448,
    OFF_G2 = 20544,
    OFF_W1 = 20608,
    OFF_W2 = 28800,
    OFF_WLM = 36992,
    BW_LEN = 41088,

    // Trainable LoRA parameter offsets (total 7168 f64)
    OFF_AQ = 0,
    OFF_BQ = 512,
    OFF_AK = 1024,
    OFF_BK = 1536,
    OFF_AV = 2048,
    OFF_BV = 2560,
    OFF_AO = 3072,
    OFF_BO = 3584,
    OFF_A1 = 4096,
    OFF_B1 = 4608,
    OFF_A2 = 5632,
    OFF_B2 = 6656,
    P_LEN = 7168,

    // Activation & gradient workspace offsets (total 27552 f64)
    A_X0 = 0,
    A_U1 = 1024,
    A_IR1 = 2048,
    A_HQ = 2064,
    A_HK = 2192,
    A_HV = 2320,
    A_Q = 2448,
    A_K = 3472,
    A_V = 4496,
    A_P = 5520,
    A_C = 6544,
    A_HO = 7568,
    A_X1 = 7696,
    A_U2 = 8720,
    A_IR2 = 9744,
    A_H1 = 9760,
    A_Z1 = 9888,
    A_G = 11936,
    A_H2 = 13984,
    A_X2 = 14112,
    A_PROB = 15136,
    G_DX2 = 16160,
    G_DG = 17184,
    G_DZ1 = 19232,
    G_DU2 = 21280,
    G_DX1 = 22304,
    G_DC = 23328,
    G_DQ = 24352,
    G_DK = 25376,
    G_DV = 26400,
    G_DH = 27424,
    WS_LEN = 27552
};

static const double PI_VAL = 3.141592653589793;
static const double LORA_SCALE = 2.0; // alpha=16, r=8
static const double RMS_EPS = 1.0e-5;
static const double SQRT_2_OVER_PI = 0.7978845608028654;
static const double GELU_COEF = 0.044715;
static const double LR_MAX = 0.015;
static const double LR_MIN = 0.0015;
static const double WEIGHT_DECAY = 0.01;
static const double BETA1 = 0.9;
static const double BETA2 = 0.999;
static const double ADAM_EPS = 1.0e-8;
static const double GRAD_CLIP = 1.0;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double lcg_uniform(int64_t s, double amp) {
    double u = (double)(s & 2147483647LL) / 2147483648.0;
    return (u * 2.0 - 1.0) * amp;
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
        if ((e & 1LL) != 0) {
            sc = sc * base;
        }
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) {
            base = base * base;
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
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 1.0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double poly = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * (1.0 / 9.0 + t2 * (1.0 / 11.0 + t2 / 13.0)))));
    return 2.0 * t * poly + (double)e * 0.6931471805599453;
}

static double fast_cos_unit(double progress) {
    // cos(pi * progress) for progress in [0, 1] using symmetry around pi/2
    double x = PI_VAL * progress;
    double sign = 1.0;
    if (x > 1.5707963267948966) {
        x = PI_VAL - x;
        sign = -1.0;
    }
    double x2 = x * x;
    double p = 1.0 + x2 * (-0.5 + x2 * (1.0 / 24.0 + x2 * (-1.0 / 720.0 + x2 * (1.0 / 40320.0 - x2 / 3628800.0))));
    return sign * p;
}

static double fast_tanh(double x) {
    if (x > 18.0) {
        return 1.0;
    }
    if (x < -18.0) {
        return -1.0;
    }
    double e2 = fast_exp(2.0 * x);
    return (e2 - 1.0) / (e2 + 1.0);
}

static uint64_t fnv64_mix(uint64_t h, uint64_t w) {
    return (h ^ w) * 1099511628211ULL;
}

static uint64_t fnv64_range(uint64_t h, const double *a, int off, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t bits = 0;
        double v = a[off + i];
        if (v == 0.0) {
            v = 0.0;
        }
        memcpy(&bits, &v, sizeof(bits));
        h = fnv64_mix(h, bits);
    }
    return h;
}

static double l2_norm(const double *a, int off, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        double v = a[off + i];
        acc = acc + v * v;
    }
    return sqrt(acc);
}

static void init_base_weights(double *bw) {
    int64_t s = 19088743LL;
    for (int i = 0; i < BW_LEN; i++) {
        s = lcg_next(s);
        double amp = 0.08;
        if (i >= OFF_ETOK && i < OFF_G1) {
            amp = 0.15;
        } else if ((i >= OFF_G1 && i < OFF_WQ) || (i >= OFF_G2 && i < OFF_W1)) {
            bw[i] = 1.0 + lcg_uniform(s, 0.05);
            continue;
        }
        bw[i] = lcg_uniform(s, amp);
    }
}

static void init_lora_params(double *lp) {
    int64_t s = 918273645LL;
    for (int i = 0; i < P_LEN; i++) {
        lp[i] = 0.0;
    }
    int a_offs[6] = {OFF_AQ, OFF_AK, OFF_AV, OFF_AO, OFF_A1, OFF_A2};
    int a_lens[6] = {LORA_R * D_MODEL, LORA_R * D_MODEL, LORA_R * D_MODEL,
                     LORA_R * D_MODEL, LORA_R * D_MODEL, LORA_R * D_FF};
    for (int k = 0; k < 6; k++) {
        int off = a_offs[k];
        int len = a_lens[k];
        for (int i = 0; i < len; i++) {
            s = lcg_next(s);
            lp[off + i] = lcg_uniform(s, 0.12);
        }
    }
}

static void rmsnorm_fwd(double *ws, const double *bw, int x_off, int g_off, int u_off, int ir_off) {
    for (int t = 0; t < SEQ_LEN; t++) {
        double ms = 0.0;
        int base = t * D_MODEL;
        for (int d = 0; d < D_MODEL; d++) {
            double v = ws[x_off + base + d];
            ms = ms + v * v;
        }
        double inv = 1.0 / sqrt(ms / (double)D_MODEL + RMS_EPS);
        ws[ir_off + t] = inv;
        for (int d = 0; d < D_MODEL; d++) {
            ws[u_off + base + d] = ws[x_off + base + d] * inv * bw[g_off + d];
        }
    }
}

static void rmsnorm_bwd_add(double *ws, const double *bw, int du_off, int x_off, int g_off,
                            int ir_off, int dx_off) {
    for (int t = 0; t < SEQ_LEN; t++) {
        double inv = ws[ir_off + t];
        double inv3 = inv * inv * inv / (double)D_MODEL;
        int base = t * D_MODEL;
        double dot = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            dot = dot + ws[du_off + base + d] * bw[g_off + d] * ws[x_off + base + d];
        }
        for (int d = 0; d < D_MODEL; d++) {
            double dg = ws[du_off + base + d] * bw[g_off + d];
            double dx = dg * inv - ws[x_off + base + d] * dot * inv3;
            ws[dx_off + base + d] = ws[dx_off + base + d] + dx;
        }
    }
}

static void lora_linear_fwd(double *ws, const double *bw, const double *lp, int x_off, int w_off,
                            int a_off, int b_off, int h_off, int y_off, int in_d, int out_d,
                            int res_off) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int xb = x_off + t * in_d;
        int hb = h_off + t * LORA_R;
        for (int r = 0; r < LORA_R; r++) {
            double acc = 0.0;
            int ab = a_off + r * in_d;
            for (int i = 0; i < in_d; i++) {
                acc = acc + ws[xb + i] * lp[ab + i];
            }
            ws[hb + r] = acc;
        }
        int yb = y_off + t * out_d;
        int rb = res_off >= 0 ? res_off + t * out_d : -1;
        for (int o = 0; o < out_d; o++) {
            double acc = rb >= 0 ? ws[rb + o] : 0.0;
            int wb = w_off + o * in_d;
            for (int i = 0; i < in_d; i++) {
                acc = acc + ws[xb + i] * bw[wb + i];
            }
            double lacc = 0.0;
            int bb = b_off + o * LORA_R;
            for (int r = 0; r < LORA_R; r++) {
                lacc = lacc + ws[hb + r] * lp[bb + r];
            }
            ws[yb + o] = acc + LORA_SCALE * lacc;
        }
    }
}

static void lora_linear_bwd(double *ws, const double *bw, const double *lp, double *lg, int dy_off,
                            int x_off, int h_off, int w_off, int a_off, int b_off, int dx_off,
                            int in_d, int out_d, int need_dx) {
    // 1. dB += scale * dY^T * H
    for (int o = 0; o < out_d; o++) {
        int bb = b_off + o * LORA_R;
        for (int r = 0; r < LORA_R; r++) {
            double acc = 0.0;
            for (int t = 0; t < SEQ_LEN; t++) {
                acc = acc + ws[dy_off + t * out_d + o] * ws[h_off + t * LORA_R + r];
            }
            lg[bb + r] = lg[bb + r] + LORA_SCALE * acc;
        }
    }
    // 2. dH = scale * dY * B
    for (int t = 0; t < SEQ_LEN; t++) {
        int dyb = dy_off + t * out_d;
        int dhb = G_DH + t * LORA_R;
        for (int r = 0; r < LORA_R; r++) {
            double acc = 0.0;
            for (int o = 0; o < out_d; o++) {
                acc = acc + ws[dyb + o] * lp[b_off + o * LORA_R + r];
            }
            ws[dhb + r] = LORA_SCALE * acc;
        }
    }
    // 3. dA += dH^T * X
    for (int r = 0; r < LORA_R; r++) {
        int ab = a_off + r * in_d;
        for (int i = 0; i < in_d; i++) {
            double acc = 0.0;
            for (int t = 0; t < SEQ_LEN; t++) {
                acc = acc + ws[G_DH + t * LORA_R + r] * ws[x_off + t * in_d + i];
            }
            lg[ab + i] = lg[ab + i] + acc;
        }
    }
    // 4. Optional dX = dY * W + dH * A
    if (need_dx) {
        for (int t = 0; t < SEQ_LEN; t++) {
            int dyb = dy_off + t * out_d;
            int dhb = G_DH + t * LORA_R;
            int dxb = dx_off + t * in_d;
            for (int i = 0; i < in_d; i++) {
                double acc = 0.0;
                for (int o = 0; o < out_d; o++) {
                    acc = acc + ws[dyb + o] * bw[w_off + o * in_d + i];
                }
                for (int r = 0; r < LORA_R; r++) {
                    acc = acc + ws[dhb + r] * lp[a_off + r * in_d + i];
                }
                ws[dxb + i] = acc;
            }
        }
    }
}

static void attn_fwd(double *ws, double inv_sd) {
    for (int h = 0; h < N_HEADS; h++) {
        int h_off = h * HEAD_DIM;
        int p_head = A_P + h * SEQ_LEN * SEQ_LEN;
        for (int t = 0; t < SEQ_LEN; t++) {
            int p_row = p_head + t * SEQ_LEN;
            double mx = -1.0e30;
            for (int j = 0; j <= t; j++) {
                double sc = 0.0;
                int qb = A_Q + t * D_MODEL + h_off;
                int kb = A_K + j * D_MODEL + h_off;
                for (int c = 0; c < HEAD_DIM; c++) {
                    sc = sc + ws[qb + c] * ws[kb + c];
                }
                sc = sc * inv_sd;
                ws[p_row + j] = sc;
                if (sc > mx) {
                    mx = sc;
                }
            }
            double sum = 0.0;
            for (int j = 0; j <= t; j++) {
                double e = fast_exp(ws[p_row + j] - mx);
                ws[p_row + j] = e;
                sum = sum + e;
            }
            double inv_s = 1.0 / sum;
            for (int j = 0; j <= t; j++) {
                ws[p_row + j] = ws[p_row + j] * inv_s;
            }
            for (int j = t + 1; j < SEQ_LEN; j++) {
                ws[p_row + j] = 0.0;
            }
            int cb = A_C + t * D_MODEL + h_off;
            for (int c = 0; c < HEAD_DIM; c++) {
                double acc = 0.0;
                for (int j = 0; j <= t; j++) {
                    acc = acc + ws[p_row + j] * ws[A_V + j * D_MODEL + h_off + c];
                }
                ws[cb + c] = acc;
            }
        }
    }
}

static void attn_bwd(double *ws, double inv_sd) {
    for (int i = 0; i < SEQ_LEN * D_MODEL; i++) {
        ws[G_DQ + i] = 0.0;
        ws[G_DK + i] = 0.0;
        ws[G_DV + i] = 0.0;
    }
    for (int h = 0; h < N_HEADS; h++) {
        int h_off = h * HEAD_DIM;
        int p_head = A_P + h * SEQ_LEN * SEQ_LEN;
        for (int t = 0; t < SEQ_LEN; t++) {
            int p_row = p_head + t * SEQ_LEN;
            int dcb = G_DC + t * D_MODEL + h_off;
            double dp[SEQ_LEN];
            double dot = 0.0;
            for (int j = 0; j <= t; j++) {
                double p = ws[p_row + j];
                double acc = 0.0;
                int vb = A_V + j * D_MODEL + h_off;
                int dvb = G_DV + j * D_MODEL + h_off;
                for (int c = 0; c < HEAD_DIM; c++) {
                    double dc = ws[dcb + c];
                    acc = acc + dc * ws[vb + c];
                    ws[dvb + c] = ws[dvb + c] + p * dc;
                }
                dp[j] = acc;
                dot = dot + p * acc;
            }
            int qb = A_Q + t * D_MODEL + h_off;
            int dqb = G_DQ + t * D_MODEL + h_off;
            for (int j = 0; j <= t; j++) {
                double dsc = ws[p_row + j] * (dp[j] - dot) * inv_sd;
                int kb = A_K + j * D_MODEL + h_off;
                int dkb = G_DK + j * D_MODEL + h_off;
                for (int c = 0; c < HEAD_DIM; c++) {
                    ws[dqb + c] = ws[dqb + c] + dsc * ws[kb + c];
                    ws[dkb + c] = ws[dkb + c] + dsc * ws[qb + c];
                }
            }
        }
    }
}

static void gelu_fwd(double *ws) {
    for (int i = 0; i < SEQ_LEN * D_FF; i++) {
        double z = ws[A_Z1 + i];
        double u = SQRT_2_OVER_PI * (z + GELU_COEF * z * z * z);
        double th = fast_tanh(u);
        ws[A_G + i] = 0.5 * z * (1.0 + th);
    }
}

static void gelu_bwd(double *ws) {
    for (int i = 0; i < SEQ_LEN * D_FF; i++) {
        double z = ws[A_Z1 + i];
        double z2 = z * z;
        double u = SQRT_2_OVER_PI * (z + GELU_COEF * z * z2);
        double th = fast_tanh(u);
        double du = SQRT_2_OVER_PI * (1.0 + 3.0 * GELU_COEF * z2);
        double dgelu = 0.5 * (1.0 + th) + 0.5 * z * (1.0 - th * th) * du;
        ws[G_DZ1 + i] = ws[G_DG + i] * dgelu;
    }
}

static double seq_fwd_bwd(double *ws, const double *bw, const double *lp, double *lg,
                          const int *in_toks, const int *tgt_toks, double inv_sd) {
    // 1. Embedding lookup
    for (int t = 0; t < SEQ_LEN; t++) {
        int tok = in_toks[t];
        int eb = OFF_ETOK + tok * D_MODEL;
        int xb = A_X0 + t * D_MODEL;
        for (int d = 0; d < D_MODEL; d++) {
            ws[xb + d] = bw[eb + d];
        }
    }
    // 2. RMSNorm 1 + Q/K/V LoRA + Causal MHA + O LoRA + Residual 1
    rmsnorm_fwd(ws, bw, A_X0, OFF_G1, A_U1, A_IR1);
    lora_linear_fwd(ws, bw, lp, A_U1, OFF_WQ, OFF_AQ, OFF_BQ, A_HQ, A_Q, D_MODEL, D_MODEL, -1);
    lora_linear_fwd(ws, bw, lp, A_U1, OFF_WK, OFF_AK, OFF_BK, A_HK, A_K, D_MODEL, D_MODEL, -1);
    lora_linear_fwd(ws, bw, lp, A_U1, OFF_WV, OFF_AV, OFF_BV, A_HV, A_V, D_MODEL, D_MODEL, -1);
    attn_fwd(ws, inv_sd);
    lora_linear_fwd(ws, bw, lp, A_C, OFF_WO, OFF_AO, OFF_BO, A_HO, A_X1, D_MODEL, D_MODEL, A_X0);

    // 3. RMSNorm 2 + FFN W1 LoRA + GELU + FFN W2 LoRA + Residual 2
    rmsnorm_fwd(ws, bw, A_X1, OFF_G2, A_U2, A_IR2);
    lora_linear_fwd(ws, bw, lp, A_U2, OFF_W1, OFF_A1, OFF_B1, A_H1, A_Z1, D_MODEL, D_FF, -1);
    gelu_fwd(ws);
    lora_linear_fwd(ws, bw, lp, A_G, OFF_W2, OFF_A2, OFF_B2, A_H2, A_X2, D_FF, D_MODEL, A_X1);

    // 4. LM head + Cross-Entropy loss + dLogits -> dX2
    double inv_n = 1.0 / (double)(BATCH * SEQ_LEN);
    double loss = 0.0;
    for (int t = 0; t < SEQ_LEN; t++) {
        int xb = A_X2 + t * D_MODEL;
        int pb = A_PROB + t * VOCAB;
        double mx = -1.0e30;
        for (int v = 0; v < VOCAB; v++) {
            double acc = 0.0;
            int wb = OFF_WLM + v * D_MODEL;
            for (int d = 0; d < D_MODEL; d++) {
                acc = acc + ws[xb + d] * bw[wb + d];
            }
            ws[pb + v] = acc;
            if (acc > mx) {
                mx = acc;
            }
        }
        double sum = 0.0;
        for (int v = 0; v < VOCAB; v++) {
            double e = fast_exp(ws[pb + v] - mx);
            ws[pb + v] = e;
            sum = sum + e;
        }
        double inv_s = 1.0 / sum;
        int tgt = tgt_toks[t];
        for (int v = 0; v < VOCAB; v++) {
            ws[pb + v] = ws[pb + v] * inv_s;
        }
        loss = loss - fast_log(ws[pb + tgt]);
        for (int v = 0; v < VOCAB; v++) {
            double p = ws[pb + v];
            ws[pb + v] = (v == tgt ? p - 1.0 : p) * inv_n;
        }
        int dxb = G_DX2 + t * D_MODEL;
        for (int d = 0; d < D_MODEL; d++) {
            double acc = 0.0;
            for (int v = 0; v < VOCAB; v++) {
                acc = acc + ws[pb + v] * bw[OFF_WLM + v * D_MODEL + d];
            }
            ws[dxb + d] = acc;
        }
    }

    // 5. Analytic backprop through FFN -> RMSNorm 2 -> O -> MHA -> Q/K/V LoRA
    lora_linear_bwd(ws, bw, lp, lg, G_DX2, A_G, A_H2, OFF_W2, OFF_A2, OFF_B2, G_DG, D_FF, D_MODEL, 1);
    gelu_bwd(ws);
    lora_linear_bwd(ws, bw, lp, lg, G_DZ1, A_U2, A_H1, OFF_W1, OFF_A1, OFF_B1, G_DU2, D_MODEL, D_FF, 1);
    for (int i = 0; i < SEQ_LEN * D_MODEL; i++) {
        ws[G_DX1 + i] = ws[G_DX2 + i];
    }
    rmsnorm_bwd_add(ws, bw, G_DU2, A_X1, OFF_G2, A_IR2, G_DX1);
    lora_linear_bwd(ws, bw, lp, lg, G_DX1, A_C, A_HO, OFF_WO, OFF_AO, OFF_BO, G_DC, D_MODEL, D_MODEL, 1);
    attn_bwd(ws, inv_sd);
    lora_linear_bwd(ws, bw, lp, lg, G_DQ, A_U1, A_HQ, OFF_WQ, OFF_AQ, OFF_BQ, G_DU2, D_MODEL, D_MODEL, 0);
    lora_linear_bwd(ws, bw, lp, lg, G_DK, A_U1, A_HK, OFF_WK, OFF_AK, OFF_BK, G_DU2, D_MODEL, D_MODEL, 0);
    lora_linear_bwd(ws, bw, lp, lg, G_DV, A_U1, A_HV, OFF_WV, OFF_AV, OFF_BV, G_DU2, D_MODEL, D_MODEL, 0);

    return loss / (double)SEQ_LEN;
}

static double cosine_lr(int step, int total_steps) {
    int warmup = total_steps / 6;
    if (warmup < 1) {
        warmup = 1;
    }
    if (step < warmup) {
        return LR_MAX * (double)(step + 1) / (double)warmup;
    }
    int denom = total_steps - warmup;
    if (denom < 1) {
        denom = 1;
    }
    double prog = (double)(step - warmup) / (double)denom;
    return LR_MIN + 0.5 * (LR_MAX - LR_MIN) * (1.0 + fast_cos_unit(prog));
}

static double adamw_step(double *lp, double *lg, double *lm, double *lv, double lr, double bc1,
                         double bc2) {
    double gnorm = l2_norm(lg, 0, P_LEN);
    double gscale = gnorm > GRAD_CLIP ? GRAD_CLIP / gnorm : 1.0;
    double decay = 1.0 - lr * WEIGHT_DECAY;
    for (int i = 0; i < P_LEN; i++) {
        double g = lg[i] * gscale;
        double m = BETA1 * lm[i] + (1.0 - BETA1) * g;
        double v = BETA2 * lv[i] + (1.0 - BETA2) * g * g;
        lm[i] = m;
        lv[i] = v;
        double mh = m / bc1;
        double vh = v / bc2;
        lp[i] = lp[i] * decay - lr * mh / (sqrt(vh) + ADAM_EPS);
    }
    return gnorm;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int steps = 40 * scale;
    double inv_sd = 1.0 / sqrt((double)HEAD_DIM);

    double *bw = (double *)calloc((size_t)BW_LEN, sizeof(double));
    double *lp = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *lg = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *lm = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *lv = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *ws = (double *)calloc((size_t)WS_LEN, sizeof(double));
    if (!bw || !lp || !lg || !lm || !lv || !ws) {
        return 1;
    }

    init_base_weights(bw);
    init_lora_params(lp);

    double b1_pow = 1.0;
    double b2_pow = 1.0;
    double loss0 = 0.0;
    double loss_last = 0.0;
    double grad_norm_sum = 0.0;
    double lr_last = 0.0;

    for (int step = 0; step < steps; step++) {
        for (int i = 0; i < P_LEN; i++) {
            lg[i] = 0.0;
        }
        double step_loss = 0.0;
        for (int b = 0; b < BATCH; b++) {
            int in_toks[SEQ_LEN];
            int tgt_toks[SEQ_LEN];
            int64_t ds = 31337LL + (int64_t)(step % 8) * 997LL + (int64_t)b * 131LL;
            for (int t = 0; t < SEQ_LEN; t++) {
                ds = lcg_next(ds);
                int tok = (int)(ds % VOCAB);
                in_toks[t] = tok;
                tgt_toks[t] = (tok * 3 + t + 7) % VOCAB;
            }
            step_loss = step_loss + seq_fwd_bwd(ws, bw, lp, lg, in_toks, tgt_toks, inv_sd);
        }
        step_loss = step_loss / (double)BATCH;
        if (step == 0) {
            loss0 = step_loss;
        }
        loss_last = step_loss;

        b1_pow = b1_pow * BETA1;
        b2_pow = b2_pow * BETA2;
        double lr = cosine_lr(step, steps);
        lr_last = lr;
        double gn = adamw_step(lp, lg, lm, lv, lr, 1.0 - b1_pow, 1.0 - b2_pow);
        grad_norm_sum = grad_norm_sum + gn;
    }

    double lora_l2 = l2_norm(lp, 0, P_LEN);
    uint64_t h = 14695981039346656037ULL;
    h = fnv64_range(h, lp, 0, P_LEN);
    h = fnv64_range(h, lm, 0, P_LEN);
    h = fnv64_range(h, lv, 0, P_LEN);

    printf("ml_lora_adamw_train_step scale=%d steps=%d batch=%d seq=%d d=%d h=%d r=%d dff=%d vocab=%d params=%d\n",
           scale, steps, BATCH, SEQ_LEN, D_MODEL, N_HEADS, LORA_R, D_FF, VOCAB, P_LEN);
    printf("train loss0_e6=%lld loss_last_e6=%lld grad_norm_e6=%lld lr_last_e6=%lld lora_l2_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(loss0 * 1.0e6),
           (long long)round_i64(loss_last * 1.0e6),
           (long long)round_i64(grad_norm_sum * 1.0e6),
           (long long)round_i64(lr_last * 1.0e6),
           (long long)round_i64(lora_l2 * 1.0e6),
           (unsigned long long)h);

    free(bw);
    free(lp);
    free(lg);
    free(lm);
    free(lv);
    free(ws);
    return 0;
}
