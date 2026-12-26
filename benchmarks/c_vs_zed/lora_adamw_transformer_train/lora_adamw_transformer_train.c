/*
 * Backprop LoRA low-rank adapter fine-tuning loop with AdamW moments,
 * global L2 gradient norm clipping, warmup + cosine LR schedule, and
 * cross-entropy loss over a Pre-Norm Transformer block (C99 baseline).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    D_MODEL = 48,
    N_HEADS = 4,
    HEAD_DIM = 12,
    LORA_R = 6,
    D_FF = 96,
    VOCAB = 48,
    SEQ_LEN = 16,
    BATCH = 4,
    BASE_STEPS = 20,
    WARMUP_STEPS = 4,

    BW_EMB = 0,
    BW_POS = 2304,
    BW_G1 = 3072,
    BW_WQ = 3120,
    BW_WK = 5424,
    BW_WV = 7728,
    BW_WO = 10032,
    BW_G2 = 12336,
    BW_W1 = 12384,
    BW_W2 = 16992,
    BW_WLM = 21600,
    BW_LEN = 23904,

    P_AQ = 0,
    P_BQ = 288,
    P_AK = 576,
    P_BK = 864,
    P_AV = 1152,
    P_BV = 1440,
    P_AO = 1728,
    P_BO = 2016,
    P_A1 = 2304,
    P_B1 = 2592,
    P_A2 = 3168,
    P_B2 = 3744,
    P_LEN = 4032,

    W_X0 = 0,
    W_U1 = 768,
    W_IR1 = 1536,
    W_HQ = 1552,
    W_Q = 1648,
    W_HK = 2416,
    W_K = 2512,
    W_HV = 3280,
    W_V = 3376,
    W_ATTN = 4144,
    W_CTX = 5168,
    W_HO = 5936,
    W_X1 = 6032,
    W_U2 = 6800,
    W_IR2 = 7568,
    W_H1 = 7584,
    W_Z1 = 7680,
    W_A1 = 9216,
    W_H2 = 10752,
    W_X2 = 10848,
    W_PROB = 11616,
    W_DX2 = 12384,
    W_DA1 = 13152,
    W_DZ1 = 14688,
    W_DU2 = 16224,
    W_DX1 = 16992,
    W_DCTX = 17760,
    W_DQ = 18528,
    W_DK = 19296,
    W_DV = 20064,
    W_DH = 20832,
    W_DP = 20928,
    WS_LEN = 20944
};

static const double PI_VAL = 3.141592653589793;
static const double LORA_SCALE = 2.0;
static const double RMS_EPS = 1.0e-5;
static const double LR_MAX = 0.012;
static const double LR_MIN = 0.0012;
static const double WEIGHT_DECAY = 0.01;
static const double BETA1 = 0.9;
static const double BETA2 = 0.999;
static const double ADAM_EPS = 1.0e-8;
static const double MAX_GRAD_NORM = 0.15;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return (((s & 2147483647LL) * 1103515245LL) + 12345LL) & 2147483647LL;
}

static double lcg_uniform(int64_t s, double amp) {
    return ((double)(s & 2147483647LL) / 2147483648.0 * 2.0 - 1.0) * amp;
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
        if ((e & 1LL) != 0) acc *= base;
        e >>= 1;
        if (e > 0) base *= base;
    }
    return p * acc;
}

static double fast_log(double x) {
    if (x <= 1.0e-300) return -690.7755278982137;
    double m = x;
    int64_t e = 0;
    while (m >= 2.0) {
        m *= 0.5;
        e += 1;
    }
    while (m < 1.0) {
        m *= 2.0;
        e -= 1;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double p1 = 1.0 / 9.0 + t2 * (1.0 / 11.0 + t2 / 13.0);
    double poly = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * p1)));
    return 2.0 * t * poly + (double)e * 0.6931471805599453;
}

static double fast_cos_unit(double progress) {
    double x0 = PI_VAL * progress;
    int flip = x0 > 1.5707963267948966;
    double x = flip ? (PI_VAL - x0) : x0;
    double x2 = x * x;
    double p = 1.0 + x2 * (-0.5 + x2 * (1.0 / 24.0 + x2 * (-1.0 / 720.0 + x2 * (1.0 / 40320.0 - x2 / 3628800.0))));
    return flip ? -p : p;
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int64_t init_lora_slice(double *lp, int off, int len, int64_t s) {
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        lp[off + i] = lcg_uniform(s, 0.08);
    }
    return s;
}

static void init_weights(double *bw, double *lp) {
    int64_t s = 13379004LL;
    for (int i = 0; i < BW_LEN; i++) {
        s = lcg_next(s);
        bw[i] = lcg_uniform(s, 0.12);
    }
    for (int d = 0; d < D_MODEL; d++) {
        bw[BW_G1 + d] = 1.0;
        bw[BW_G2 + d] = 1.0;
    }
    for (int i = 0; i < P_LEN; i++) {
        lp[i] = 0.0;
    }
    s = init_lora_slice(lp, P_AQ, D_MODEL * LORA_R, s);
    s = init_lora_slice(lp, P_AK, D_MODEL * LORA_R, s);
    s = init_lora_slice(lp, P_AV, D_MODEL * LORA_R, s);
    s = init_lora_slice(lp, P_AO, D_MODEL * LORA_R, s);
    s = init_lora_slice(lp, P_A1, D_MODEL * LORA_R, s);
    (void)init_lora_slice(lp, P_A2, D_FF * LORA_R, s);
}

static void rmsnorm_fwd(double *ws, const double *bw, int x_off, int g_off, int u_off, int ir_off) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int xb = x_off + t * D_MODEL;
        int ub = u_off + t * D_MODEL;
        double ms = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double v = ws[xb + d];
            ms += v * v;
        }
        double inv = 1.0 / sqrt(ms / (double)D_MODEL + RMS_EPS);
        ws[ir_off + t] = inv;
        for (int d = 0; d < D_MODEL; d++) {
            ws[ub + d] = ws[xb + d] * inv * bw[g_off + d];
        }
    }
}

static void rmsnorm_bwd_add(
    double *ws,
    const double *bw,
    int du_off,
    int x_off,
    int g_off,
    int ir_off,
    int dx_off
) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int xb = x_off + t * D_MODEL;
        int dub = du_off + t * D_MODEL;
        int dxb = dx_off + t * D_MODEL;
        double inv = ws[ir_off + t];
        double dot = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            dot += ws[dub + d] * bw[g_off + d] * ws[xb + d];
        }
        double c = dot * inv * inv * inv / (double)D_MODEL;
        for (int d = 0; d < D_MODEL; d++) {
            ws[dxb + d] += ws[dub + d] * bw[g_off + d] * inv - ws[xb + d] * c;
        }
    }
}

static void lora_linear_fwd(
    double *ws,
    const double *bw,
    const double *lp,
    int x_off,
    int w_off,
    int a_off,
    int b_off,
    int h_off,
    int y_off,
    int in_dim,
    int out_dim,
    int add_res,
    int res_off
) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int xb = x_off + t * in_dim;
        int hb = h_off + t * LORA_R;
        int yb = y_off + t * out_dim;
        int rb = res_off + t * out_dim;
        for (int r = 0; r < LORA_R; r++) {
            double acc = 0.0;
            for (int i = 0; i < in_dim; i++) {
                acc += ws[xb + i] * lp[a_off + i * LORA_R + r];
            }
            ws[hb + r] = acc;
        }
        for (int o = 0; o < out_dim; o++) {
            double acc = add_res ? ws[rb + o] : 0.0;
            for (int i = 0; i < in_dim; i++) {
                acc += ws[xb + i] * bw[w_off + i * out_dim + o];
            }
            double lora = 0.0;
            for (int r = 0; r < LORA_R; r++) {
                lora += ws[hb + r] * lp[b_off + r * out_dim + o];
            }
            ws[yb + o] = acc + LORA_SCALE * lora;
        }
    }
}

static void lora_linear_bwd(
    double *ws,
    const double *bw,
    const double *lp,
    double *lg,
    int dy_off,
    int x_off,
    int h_off,
    int w_off,
    int a_off,
    int b_off,
    int dx_off,
    int in_dim,
    int out_dim,
    int need_dx
) {
    for (int r = 0; r < LORA_R; r++) {
        for (int o = 0; o < out_dim; o++) {
            double acc = 0.0;
            for (int t = 0; t < SEQ_LEN; t++) {
                acc += ws[h_off + t * LORA_R + r] * ws[dy_off + t * out_dim + o];
            }
            lg[b_off + r * out_dim + o] += LORA_SCALE * acc;
        }
    }
    for (int t = 0; t < SEQ_LEN; t++) {
        int dyb = dy_off + t * out_dim;
        int dhb = W_DH + t * LORA_R;
        for (int r = 0; r < LORA_R; r++) {
            double acc = 0.0;
            for (int o = 0; o < out_dim; o++) {
                acc += ws[dyb + o] * lp[b_off + r * out_dim + o];
            }
            ws[dhb + r] = LORA_SCALE * acc;
        }
    }
    for (int i = 0; i < in_dim; i++) {
        for (int r = 0; r < LORA_R; r++) {
            double acc = 0.0;
            for (int t = 0; t < SEQ_LEN; t++) {
                acc += ws[x_off + t * in_dim + i] * ws[W_DH + t * LORA_R + r];
            }
            lg[a_off + i * LORA_R + r] += acc;
        }
    }
    if (need_dx) {
        for (int t = 0; t < SEQ_LEN; t++) {
            int dyb = dy_off + t * out_dim;
            int dhb = W_DH + t * LORA_R;
            int dxb = dx_off + t * in_dim;
            for (int i = 0; i < in_dim; i++) {
                double acc = 0.0;
                for (int o = 0; o < out_dim; o++) {
                    acc += ws[dyb + o] * bw[w_off + i * out_dim + o];
                }
                for (int r = 0; r < LORA_R; r++) {
                    acc += ws[dhb + r] * lp[a_off + i * LORA_R + r];
                }
                ws[dxb + i] = acc;
            }
        }
    }
}

static void attn_fwd(double *ws, double inv_sd) {
    for (int h = 0; h < N_HEADS; h++) {
        int h_off = h * HEAD_DIM;
        int abase = W_ATTN + h * SEQ_LEN * SEQ_LEN;
        for (int i = 0; i < SEQ_LEN; i++) {
            int qb = W_Q + i * D_MODEL + h_off;
            int row = abase + i * SEQ_LEN;
            double mx = -1.0e30;
            for (int j = 0; j <= i; j++) {
                int kb = W_K + j * D_MODEL + h_off;
                double s = 0.0;
                for (int k = 0; k < HEAD_DIM; k++) {
                    s += ws[qb + k] * ws[kb + k];
                }
                s *= inv_sd;
                ws[row + j] = s;
                if (s > mx) mx = s;
            }
            double sum = 0.0;
            for (int j = 0; j <= i; j++) {
                double e = fast_exp(ws[row + j] - mx);
                ws[row + j] = e;
                sum += e;
            }
            double inv_sum = 1.0 / sum;
            for (int j = 0; j <= i; j++) {
                ws[row + j] *= inv_sum;
            }
            int cb = W_CTX + i * D_MODEL + h_off;
            for (int k = 0; k < HEAD_DIM; k++) {
                double acc = 0.0;
                for (int j = 0; j <= i; j++) {
                    acc += ws[row + j] * ws[W_V + j * D_MODEL + h_off + k];
                }
                ws[cb + k] = acc;
            }
        }
    }
}

static void attn_bwd(double *ws, double inv_sd) {
    for (int i = 0; i < SEQ_LEN * D_MODEL; i++) {
        ws[W_DQ + i] = 0.0;
        ws[W_DK + i] = 0.0;
        ws[W_DV + i] = 0.0;
    }
    for (int h = 0; h < N_HEADS; h++) {
        int h_off = h * HEAD_DIM;
        int abase = W_ATTN + h * SEQ_LEN * SEQ_LEN;
        for (int i = 0; i < SEQ_LEN; i++) {
            int row = abase + i * SEQ_LEN;
            int dcb = W_DCTX + i * D_MODEL + h_off;
            double dot_pd = 0.0;
            for (int j = 0; j <= i; j++) {
                int vb = W_V + j * D_MODEL + h_off;
                int dvb = W_DV + j * D_MODEL + h_off;
                double p = ws[row + j];
                double dp = 0.0;
                for (int k = 0; k < HEAD_DIM; k++) {
                    dp += ws[dcb + k] * ws[vb + k];
                    ws[dvb + k] += p * ws[dcb + k];
                }
                ws[W_DP + j] = dp;
                dot_pd += p * dp;
            }
            int qb = W_Q + i * D_MODEL + h_off;
            int dqb = W_DQ + i * D_MODEL + h_off;
            for (int j = 0; j <= i; j++) {
                double ds = ws[row + j] * (ws[W_DP + j] - dot_pd) * inv_sd;
                int kb = W_K + j * D_MODEL + h_off;
                int dkb = W_DK + j * D_MODEL + h_off;
                for (int k = 0; k < HEAD_DIM; k++) {
                    ws[dqb + k] += ds * ws[kb + k];
                    ws[dkb + k] += ds * ws[qb + k];
                }
            }
        }
    }
}

static double sample_fwd_bwd(
    double *ws,
    const double *bw,
    const double *lp,
    double *lg,
    int step,
    int b_idx,
    double inv_sd,
    double inv_bs
) {
    int tok[SEQ_LEN];
    int tgt[SEQ_LEN];
    int64_t seed = (int64_t)(step * 7919 + b_idx * 104729 + 31337);
    for (int t = 0; t < SEQ_LEN; t++) {
        seed = lcg_next(seed);
        tok[t] = (int)(seed % VOCAB);
        tgt[t] = (tok[t] * 7 + t * 3 + 5) % VOCAB;
    }
    for (int t = 0; t < SEQ_LEN; t++) {
        int eb = BW_EMB + tok[t] * D_MODEL;
        int pb = BW_POS + t * D_MODEL;
        int xb = W_X0 + t * D_MODEL;
        for (int d = 0; d < D_MODEL; d++) {
            ws[xb + d] = bw[eb + d] + bw[pb + d];
        }
    }

    rmsnorm_fwd(ws, bw, W_X0, BW_G1, W_U1, W_IR1);
    lora_linear_fwd(ws, bw, lp, W_U1, BW_WQ, P_AQ, P_BQ, W_HQ, W_Q, D_MODEL, D_MODEL, 0, 0);
    lora_linear_fwd(ws, bw, lp, W_U1, BW_WK, P_AK, P_BK, W_HK, W_K, D_MODEL, D_MODEL, 0, 0);
    lora_linear_fwd(ws, bw, lp, W_U1, BW_WV, P_AV, P_BV, W_HV, W_V, D_MODEL, D_MODEL, 0, 0);
    attn_fwd(ws, inv_sd);
    lora_linear_fwd(ws, bw, lp, W_CTX, BW_WO, P_AO, P_BO, W_HO, W_X1, D_MODEL, D_MODEL, 1, W_X0);

    rmsnorm_fwd(ws, bw, W_X1, BW_G2, W_U2, W_IR2);
    lora_linear_fwd(ws, bw, lp, W_U2, BW_W1, P_A1, P_B1, W_H1, W_Z1, D_MODEL, D_FF, 0, 0);
    for (int i = 0; i < SEQ_LEN * D_FF; i++) {
        double z = ws[W_Z1 + i];
        double sig = 1.0 / (1.0 + fast_exp(-z));
        ws[W_A1 + i] = z * sig;
    }
    lora_linear_fwd(ws, bw, lp, W_A1, BW_W2, P_A2, P_B2, W_H2, W_X2, D_FF, D_MODEL, 1, W_X1);

    double loss = 0.0;
    for (int t = 0; t < SEQ_LEN; t++) {
        int xb = W_X2 + t * D_MODEL;
        int pb = W_PROB + t * VOCAB;
        double mx = -1.0e30;
        for (int v = 0; v < VOCAB; v++) {
            double acc = 0.0;
            for (int d = 0; d < D_MODEL; d++) {
                acc += ws[xb + d] * bw[BW_WLM + d * VOCAB + v];
            }
            ws[pb + v] = acc;
            if (acc > mx) mx = acc;
        }
        double sum = 0.0;
        for (int v = 0; v < VOCAB; v++) {
            double e = fast_exp(ws[pb + v] - mx);
            ws[pb + v] = e;
            sum += e;
        }
        double inv_sum = 1.0 / sum;
        for (int v = 0; v < VOCAB; v++) {
            ws[pb + v] *= inv_sum;
        }
        loss -= fast_log(ws[pb + tgt[t]]);
    }

    for (int t = 0; t < SEQ_LEN; t++) {
        int pb = W_PROB + t * VOCAB;
        int dxb = W_DX2 + t * D_MODEL;
        for (int v = 0; v < VOCAB; v++) {
            double p = ws[pb + v];
            ws[pb + v] = (v == tgt[t] ? p - 1.0 : p) * inv_bs;
        }
        for (int d = 0; d < D_MODEL; d++) {
            double acc = 0.0;
            for (int v = 0; v < VOCAB; v++) {
                acc += ws[pb + v] * bw[BW_WLM + d * VOCAB + v];
            }
            ws[dxb + d] = acc;
        }
    }

    lora_linear_bwd(ws, bw, lp, lg, W_DX2, W_A1, W_H2, BW_W2, P_A2, P_B2, W_DA1, D_FF, D_MODEL, 1);
    for (int i = 0; i < SEQ_LEN * D_FF; i++) {
        double z = ws[W_Z1 + i];
        double sig = 1.0 / (1.0 + fast_exp(-z));
        double dsilu = sig * (1.0 + z * (1.0 - sig));
        ws[W_DZ1 + i] = ws[W_DA1 + i] * dsilu;
    }
    lora_linear_bwd(ws, bw, lp, lg, W_DZ1, W_U2, W_H1, BW_W1, P_A1, P_B1, W_DU2, D_MODEL, D_FF, 1);

    for (int i = 0; i < SEQ_LEN * D_MODEL; i++) {
        ws[W_DX1 + i] = ws[W_DX2 + i];
    }
    rmsnorm_bwd_add(ws, bw, W_DU2, W_X1, BW_G2, W_IR2, W_DX1);

    lora_linear_bwd(ws, bw, lp, lg, W_DX1, W_CTX, W_HO, BW_WO, P_AO, P_BO, W_DCTX, D_MODEL, D_MODEL, 1);
    attn_bwd(ws, inv_sd);
    lora_linear_bwd(ws, bw, lp, lg, W_DQ, W_U1, W_HQ, BW_WQ, P_AQ, P_BQ, W_DX1, D_MODEL, D_MODEL, 0);
    lora_linear_bwd(ws, bw, lp, lg, W_DK, W_U1, W_HK, BW_WK, P_AK, P_BK, W_DX1, D_MODEL, D_MODEL, 0);
    lora_linear_bwd(ws, bw, lp, lg, W_DV, W_U1, W_HV, BW_WV, P_AV, P_BV, W_DX1, D_MODEL, D_MODEL, 0);

    return loss * inv_bs;
}

static double cosine_lr(int step, int total_steps) {
    if (step < WARMUP_STEPS) {
        return LR_MAX * (double)(step + 1) / (double)WARMUP_STEPS;
    }
    int decay_steps = total_steps - WARMUP_STEPS;
    if (decay_steps <= 0) return LR_MIN;
    double prog = (double)(step - WARMUP_STEPS) / (double)decay_steps;
    return LR_MIN + 0.5 * (LR_MAX - LR_MIN) * (1.0 + fast_cos_unit(prog));
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int total_steps = BASE_STEPS * scale;
    double *bw = (double *)calloc(BW_LEN, sizeof(double));
    double *lp = (double *)calloc(P_LEN, sizeof(double));
    double *lg = (double *)calloc(P_LEN, sizeof(double));
    double *lm = (double *)calloc(P_LEN, sizeof(double));
    double *lv = (double *)calloc(P_LEN, sizeof(double));
    double *ws = (double *)calloc(WS_LEN, sizeof(double));
    if (!bw || !lp || !lg || !lm || !lv || !ws) {
        free(bw);
        free(lp);
        free(lg);
        free(lm);
        free(lv);
        free(ws);
        return 1;
    }

    init_weights(bw, lp);
    double inv_sd = 1.0 / sqrt((double)HEAD_DIM);
    double inv_bs = 1.0 / (double)(BATCH * SEQ_LEN);

    double b1_pow = 1.0;
    double b2_pow = 1.0;
    double init_loss = 0.0;
    double final_loss = 0.0;
    double gnorm_sum = 0.0;
    int64_t clip_count = 0;

    for (int step = 0; step < total_steps; step++) {
        for (int i = 0; i < P_LEN; i++) lg[i] = 0.0;
        double step_loss = 0.0;
        for (int b = 0; b < BATCH; b++) {
            step_loss += sample_fwd_bwd(ws, bw, lp, lg, step, b, inv_sd, inv_bs);
        }
        if (step == 0) init_loss = step_loss;
        final_loss = step_loss;

        double g2 = 0.0;
        for (int i = 0; i < P_LEN; i++) g2 += lg[i] * lg[i];
        double gnorm = sqrt(g2);
        gnorm_sum += gnorm;
        if (gnorm > MAX_GRAD_NORM) {
            double sc = MAX_GRAD_NORM / gnorm;
            for (int i = 0; i < P_LEN; i++) lg[i] *= sc;
            clip_count += 1;
        }

        double lr = cosine_lr(step, total_steps);
        b1_pow *= BETA1;
        b2_pow *= BETA2;
        double inv_bc1 = 1.0 / (1.0 - b1_pow);
        double inv_bc2 = 1.0 / (1.0 - b2_pow);
        double decay = 1.0 - lr * WEIGHT_DECAY;
        for (int i = 0; i < P_LEN; i++) {
            double g = lg[i];
            double m = BETA1 * lm[i] + (1.0 - BETA1) * g;
            double v = BETA2 * lv[i] + (1.0 - BETA2) * g * g;
            lm[i] = m;
            lv[i] = v;
            double mh = m * inv_bc1;
            double vh = v * inv_bc2;
            lp[i] = lp[i] * decay - lr * mh / (sqrt(vh) + ADAM_EPS);
        }
    }

    double p2 = 0.0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < P_LEN; i++) {
        p2 += lp[i] * lp[i];
        h = fnv64_step(h, round_i64(lp[i] * 1.0e8));
    }
    for (int i = 0; i < P_LEN; i++) {
        h = fnv64_step(h, round_i64(lm[i] * 1.0e8));
    }
    for (int i = 0; i < P_LEN; i++) {
        h = fnv64_step(h, round_i64(lv[i] * 1.0e10));
    }
    h = fnv64_step(h, round_i64(init_loss * 1.0e6));
    h = fnv64_step(h, round_i64(final_loss * 1.0e6));
    h = fnv64_step(h, clip_count);

    double param_l2 = sqrt(p2);
    printf(
        "lora_adamw_transformer_train scale=%d d=%d h=%d r=%d ff=%d vocab=%d seq=%d batch=%d steps=%d\n",
        scale, D_MODEL, N_HEADS, LORA_R, D_FF, VOCAB, SEQ_LEN, BATCH, total_steps
    );
    printf(
        "train init_loss_e6=%lld final_loss_e6=%lld clips=%lld gnorm_sum_e6=%lld\n",
        (long long)round_i64(init_loss * 1.0e6),
        (long long)round_i64(final_loss * 1.0e6),
        (long long)clip_count,
        (long long)round_i64(gnorm_sum * 1.0e6)
    );
    printf(
        "result param_l2_e6=%lld fnv64=%016llx\n",
        (long long)round_i64(param_l2 * 1.0e6),
        (unsigned long long)h
    );

    free(bw);
    free(lp);
    free(lg);
    free(lm);
    free(lv);
    free(ws);
    return 0;
}
