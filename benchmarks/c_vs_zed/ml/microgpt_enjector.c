/*
 * microgpt_enjector.c — Character-level microGPT Transformer (enjector/microgpt-c & microgpt-blood).
 *
 * Faithful 2-layer autoregressive character-level GPT:
 *   - Token + positional embeddings (vocab=27, n_embd=32, block_size=16)
 *   - Initial RMSNorm, 2 transformer blocks (pre-attn RMSNorm, 4-head causal self-attention
 *     with head_dim=8, output projection + residual, pre-MLP RMSNorm, 2-layer MLP 32->128->32
 *     with ReLU + residual), final RMSNorm, LM head (26,816 total parameters)
 *   - Cross-entropy loss, full exact reverse-mode backpropagation through all 26,816 weights
 *   - AdamW optimizer (decoupled weight decay + linear LR decay)
 *   - Deterministic temperature-scaled autoregressive sampling
 *
 * Bit-exact C99 reference matching benchmarks/c_vs_zed/ml/microgpt_enjector.zed byte-for-byte.
 * CLI: ./microgpt_enjector [scale]  (default scale=1 -> 384 steps; scale=8 -> 3072 steps).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    VOCAB_SIZE = 27,
    BOS_TOK = 26,
    N_LAYER = 2,
    N_EMBD = 32,
    N_HEAD = 4,
    HEAD_DIM = 8,
    MLP_DIM = 128,
    BLOCK_SIZE = 16,
    BASE_STEPS = 384,
    N_SAMPLES = 6,
    GEN_LEN = 12,

    P_WTE = 0,
    P_WPE = 864,
    P_LAYERS = 1376,
    LP_WQ = 0,
    LP_WK = 1024,
    LP_WV = 2048,
    LP_WO = 3072,
    LP_W1 = 4096,
    LP_W2 = 8192,
    LAYER_P_STRIDE = 12288,
    P_LM_HEAD = 25952,
    N_PARAMS = 26816,

    A_X0 = 0,
    A_R0 = 512,
    A_X_IN = 528,
    A_LAYERS = 1040,
    LA_R1 = 0,
    LA_XN1 = 16,
    LA_Q = 528,
    LA_K = 1040,
    LA_V = 1552,
    LA_ATTN_P = 2064,
    LA_ATTN_O = 3088,
    LA_X_MID = 3600,
    LA_R2 = 4112,
    LA_XN2 = 4128,
    LA_H_PRE = 4640,
    LA_H_ACT = 6688,
    LA_X_OUT = 8736,
    LAYER_A_STRIDE = 9248,
    A_RF = 19536,
    A_XF = 19552,
    A_LOGITS = 20064,
    A_PROBS = 20496,
    A_SCRATCH = 20928,
    ACT_LEN = 20960,

    G_DX = 0,
    G_DXN = 512,
    G_DQ = 1024,
    G_DK = 1536,
    G_DV = 2048,
    G_DATTN = 2560,
    G_DH = 3072,
    G_DLOGITS = 5120,
    G_DSCRATCH = 5552,
    DACT_LEN = 5584
};

static const double INV_N_EMBD = 0.03125;
static const double INV_SQRT_HD = 0.35355339059327373;
static const double RMS_EPS = 1.0e-5;
static const double BETA1 = 0.85;
static const double BETA2 = 0.99;
static const double ADAM_EPS = 1.0e-8;
static const double WEIGHT_DECAY = 0.01;
static const double LR_BASE = 0.01;
static const double INV_TEMP = 2.0;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const char *CORPUS =
    "emma olivia ava sophia isabella mia charlotte amelia harper evelyn abigail "
    "emily elizabeth mila ella avery sofia camila aria scarlett victoria madison "
    "luna grace chloe penelope layla riley zoey nora hannah lillian addison aubrey "
    "ellie stella natalie zoe leah hazel violet aurora savannah audrey brooklyn "
    "bella claire skylar lucy paisley everly anna caroline nova genesis emilia "
    "kennedy samantha maya willow kinsley naomi aaliyah elena";

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double exp_approx(double x) {
    if (x < -300.0) return 0.0;
    if (x > 300.0) return 1.0e130;
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
                 - (double)k * 1.9082149292705877e-10;
    double r2 = r * r;
    double ev = 1.0 + r2 * (1.0 / 9.0 + r2 * (1.0 / 1008.0));
    double od = r * (0.5 + r2 * (1.0 / 72.0 + r2 * (1.0 / 30240.0)));
    int64_t e = k >= 0 ? k : -k;
    double b = k >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) sc = sc * b;
        e = e >> 1;
        b = b * b;
    }
    return ((ev + od) / (ev - od)) * sc;
}

static double log_approx(double x) {
    if (x <= 0.0) return -1.0e30;
    double m = x;
    int64_t e = 0;
    while (m >= 1.4142135623730951 || m < 0.7071067811865476) {
        if (m >= 1.4142135623730951) {
            m = m * 0.5;
            e = e + 1;
        } else {
            m = m * 2.0;
            e = e - 1;
        }
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p1 = 1.0 / 11.0 + u2 * (1.0 / 13.0 + u2 * (1.0 / 15.0 + u2 * (1.0 / 17.0)));
    double p = 1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * (1.0 / 9.0 + u2 * p1)));
    return 2.0 * u * (1.0 + u2 * p)
         + (double)e * (2977044471.0 / 4294967296.0)
         + (double)e * 1.9082149292705877e-10;
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFu);
        h *= FNV64_PRIME;
    }
    return h;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint32_t whi = 0;
    uint32_t wlo = 0;
    if (x != 0.0) {
        double m = x < 0.0 ? -x : x;
        int64_t e = 1023;
        while ((m >= 2.0 && e < 2046) || (m > 0.0 && m < 1.0 && e > 0)) {
            if (m >= 2.0) {
                m = m * 0.5;
                e = e + 1;
            } else {
                m = m * 2.0;
                e = e - 1;
            }
        }
        double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
        int64_t mhi = ((int64_t)t) & 1048575LL;
        uint32_t sb = x < 0.0 ? 2147483648u : 0u;
        whi = sb + (uint32_t)(e * 1048576LL + mhi);
        wlo = (uint32_t)(((int64_t)((t - (double)mhi) * 4294967296.0)) & 4294967295LL);
    }
    return fnv64_u32(fnv64_u32(h, wlo), whi);
}

static int parse_corpus(int *toks, int *offs, int *lens) {
    int nt = 0;
    int nd = 0;
    int nc = 0;
    offs[0] = 0;
    toks[nt++] = BOS_TOK;
    for (const char *p = CORPUS; *p != '\0'; p++) {
        if (*p == ' ') {
            lens[nd++] = nc + 1;
            toks[nt++] = BOS_TOK;
            offs[nd] = nt;
            toks[nt++] = BOS_TOK;
            nc = 0;
        } else {
            toks[nt++] = (int)(*p - 'a');
            nc++;
        }
    }
    toks[nt++] = BOS_TOK;
    lens[nd++] = nc + 1;
    return nd;
}

static void init_params(double *params) {
    int64_t s = 42;
    for (int i = 0; i < N_PARAMS; i++) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        s = s3;
        double u1 = (double)(s1 & 1048575LL) * (1.0 / 1048576.0);
        double u2 = (double)(s2 & 1048575LL) * (1.0 / 1048576.0);
        double u3 = (double)(s3 & 1048575LL) * (1.0 / 1048576.0);
        params[i] = (u1 + u2 + u3 - 1.5) * 0.08;
    }
}

static void rms_fwd_pos(double *acts, int xo, int ro, int yo, int t) {
    int row = t * N_EMBD;
    double ss = 0.0;
    for (int d = 0; d < N_EMBD; d++) {
        double v = acts[xo + row + d];
        ss += v * v;
    }
    double r = 1.0 / sqrt(ss * INV_N_EMBD + RMS_EPS);
    acts[ro + t] = r;
    for (int d = 0; d < N_EMBD; d++) {
        acts[yo + row + d] = acts[xo + row + d] * r;
    }
}

static void linear_fwd_pos(double *acts, const double *params,
                           int dst_off, int src_off, int w_off, int res_off,
                           int t, int out_dim, int in_dim) {
    int sr = src_off + t * in_dim;
    int dr = dst_off + t * out_dim;
    int rr = res_off + t * out_dim;
    for (int o = 0; o < out_dim; o++) {
        int wr = w_off + o * in_dim;
        double acc = 0.0;
        for (int i = 0; i < in_dim; i++) {
            acc += acts[sr + i] * params[wr + i];
        }
        acts[dr + o] = (res_off >= 0) ? (acts[rr + o] + acc) : acc;
    }
}

static void attn_fwd_pos(double *acts, int la, int t) {
    int q_row = la + LA_Q + t * N_EMBD;
    int o_row = la + LA_ATTN_O + t * N_EMBD;
    for (int h = 0; h < N_HEAD; h++) {
        int hoff = h * HEAD_DIM;
        int poff = la + LA_ATTN_P + (h * BLOCK_SIZE + t) * BLOCK_SIZE;
        double ms = -1.0e30;
        for (int j = 0; j <= t; j++) {
            int kj = la + LA_K + j * N_EMBD + hoff;
            double sc = 0.0;
            for (int d = 0; d < HEAD_DIM; d++) {
                sc += acts[q_row + hoff + d] * acts[kj + d];
            }
            sc = sc * INV_SQRT_HD;
            acts[A_SCRATCH + j] = sc;
            if (sc > ms) ms = sc;
        }
        double se = 0.0;
        for (int j = 0; j <= t; j++) {
            double ev = exp_approx(acts[A_SCRATCH + j] - ms);
            acts[poff + j] = ev;
            se += ev;
        }
        double inv_se = 1.0 / se;
        for (int j = 0; j <= t; j++) {
            acts[poff + j] = acts[poff + j] * inv_se;
        }
        for (int d = 0; d < HEAD_DIM; d++) {
            double acc = 0.0;
            for (int j = 0; j <= t; j++) {
                acc += acts[poff + j] * acts[la + LA_V + j * N_EMBD + hoff + d];
            }
            acts[o_row + hoff + d] = acc;
        }
    }
}

static void forward_pos(double *acts, const double *params, int tok, int t) {
    int x0_row = A_X0 + t * N_EMBD;
    for (int d = 0; d < N_EMBD; d++) {
        acts[x0_row + d] = params[P_WTE + tok * N_EMBD + d] + params[P_WPE + t * N_EMBD + d];
    }
    rms_fwd_pos(acts, A_X0, A_R0, A_X_IN, t);

    for (int l = 0; l < N_LAYER; l++) {
        int la = A_LAYERS + l * LAYER_A_STRIDE;
        int lp = P_LAYERS + l * LAYER_P_STRIDE;
        int x_in = (l == 0) ? A_X_IN : (A_LAYERS + (l - 1) * LAYER_A_STRIDE + LA_X_OUT);

        rms_fwd_pos(acts, x_in, la + LA_R1, la + LA_XN1, t);
        linear_fwd_pos(acts, params, la + LA_Q, la + LA_XN1, lp + LP_WQ, -1, t, N_EMBD, N_EMBD);
        linear_fwd_pos(acts, params, la + LA_K, la + LA_XN1, lp + LP_WK, -1, t, N_EMBD, N_EMBD);
        linear_fwd_pos(acts, params, la + LA_V, la + LA_XN1, lp + LP_WV, -1, t, N_EMBD, N_EMBD);
        attn_fwd_pos(acts, la, t);
        linear_fwd_pos(acts, params, la + LA_X_MID, la + LA_ATTN_O, lp + LP_WO, x_in, t, N_EMBD, N_EMBD);

        rms_fwd_pos(acts, la + LA_X_MID, la + LA_R2, la + LA_XN2, t);
        linear_fwd_pos(acts, params, la + LA_H_PRE, la + LA_XN2, lp + LP_W1, -1, t, MLP_DIM, N_EMBD);
        int hpre_row = la + LA_H_PRE + t * MLP_DIM;
        int hact_row = la + LA_H_ACT + t * MLP_DIM;
        for (int m = 0; m < MLP_DIM; m++) {
            double hv = acts[hpre_row + m];
            acts[hact_row + m] = hv > 0.0 ? hv : 0.0;
        }
        linear_fwd_pos(acts, params, la + LA_X_OUT, la + LA_H_ACT, lp + LP_W2, la + LA_X_MID,
                       t, N_EMBD, MLP_DIM);
    }

    int x_last = A_LAYERS + (N_LAYER - 1) * LAYER_A_STRIDE + LA_X_OUT;
    rms_fwd_pos(acts, x_last, A_RF, A_XF, t);
    linear_fwd_pos(acts, params, A_LOGITS, A_XF, P_LM_HEAD, -1, t, VOCAB_SIZE, N_EMBD);
}

static double seq_forward(double *acts, const double *params,
                          const int *toks, int off, int n_pos) {
    double loss_sum = 0.0;
    for (int t = 0; t < n_pos; t++) {
        forward_pos(acts, params, toks[off + t], t);
        int lrow = A_LOGITS + t * VOCAB_SIZE;
        int prow = A_PROBS + t * VOCAB_SIZE;
        double mx = acts[lrow];
        for (int k = 1; k < VOCAB_SIZE; k++) {
            if (acts[lrow + k] > mx) mx = acts[lrow + k];
        }
        double se = 0.0;
        for (int k = 0; k < VOCAB_SIZE; k++) {
            double ev = exp_approx(acts[lrow + k] - mx);
            acts[prow + k] = ev;
            se += ev;
        }
        double inv_se = 1.0 / se;
        for (int k = 0; k < VOCAB_SIZE; k++) {
            acts[prow + k] = acts[prow + k] * inv_se;
        }
        int tgt = toks[off + t + 1];
        loss_sum += mx + log_approx(se) - acts[lrow + tgt];
    }
    return loss_sum / (double)n_pos;
}

static void rms_bwd_seq(double *dacts, const double *acts,
                        int dy_off, int xo, int ro, int dx_off,
                        int n_pos, int accum) {
    for (int t = 0; t < n_pos; t++) {
        int row = t * N_EMBD;
        double r = acts[ro + t];
        double dot = 0.0;
        for (int d = 0; d < N_EMBD; d++) {
            dot += dacts[dy_off + row + d] * acts[xo + row + d];
        }
        double coeff = r * r * INV_N_EMBD * dot;
        for (int d = 0; d < N_EMBD; d++) {
            double dx = r * (dacts[dy_off + row + d] - coeff * acts[xo + row + d]);
            dacts[dx_off + row + d] = accum ? (dacts[dx_off + row + d] + dx) : dx;
        }
    }
}

static void linear_bwd_seq(double *dacts, double *grads,
                           const double *acts, const double *params,
                           int dy_off, int x_off, int w_off, int dx_off,
                           int n_pos, int out_dim, int in_dim, int accum_dx) {
    if (!accum_dx) {
        memset(dacts + dx_off, 0, (size_t)(n_pos * in_dim) * sizeof(double));
    }
    for (int t = 0; t < n_pos; t++) {
        int dyr = dy_off + t * out_dim;
        int xr = x_off + t * in_dim;
        int dxr = dx_off + t * in_dim;
        for (int o = 0; o < out_dim; o++) {
            double g = dacts[dyr + o];
            int wr = w_off + o * in_dim;
            for (int i = 0; i < in_dim; i++) {
                dacts[dxr + i] += g * params[wr + i];
                grads[wr + i] += g * acts[xr + i];
            }
        }
    }
}

static void attn_bwd_seq(double *dacts, const double *acts, int la, int n_pos) {
    memset(dacts + G_DQ, 0, (size_t)(n_pos * N_EMBD) * sizeof(double));
    memset(dacts + G_DK, 0, (size_t)(n_pos * N_EMBD) * sizeof(double));
    memset(dacts + G_DV, 0, (size_t)(n_pos * N_EMBD) * sizeof(double));
    for (int h = 0; h < N_HEAD; h++) {
        int hoff = h * HEAD_DIM;
        for (int t = 0; t < n_pos; t++) {
            int poff = la + LA_ATTN_P + (h * BLOCK_SIZE + t) * BLOCK_SIZE;
            double dot_p = 0.0;
            for (int j = 0; j <= t; j++) {
                double p_tj = acts[poff + j];
                double dp = 0.0;
                for (int d = 0; d < HEAD_DIM; d++) {
                    double da = dacts[G_DATTN + t * N_EMBD + hoff + d];
                    dp += da * acts[la + LA_V + j * N_EMBD + hoff + d];
                    dacts[G_DV + j * N_EMBD + hoff + d] += p_tj * da;
                }
                dacts[G_DSCRATCH + j] = dp;
                dot_p += p_tj * dp;
            }
            for (int j = 0; j <= t; j++) {
                double ds = acts[poff + j] * (dacts[G_DSCRATCH + j] - dot_p) * INV_SQRT_HD;
                for (int d = 0; d < HEAD_DIM; d++) {
                    dacts[G_DQ + t * N_EMBD + hoff + d] += ds * acts[la + LA_K + j * N_EMBD + hoff + d];
                    dacts[G_DK + j * N_EMBD + hoff + d] += ds * acts[la + LA_Q + t * N_EMBD + hoff + d];
                }
            }
        }
    }
}

static void seq_backward(double *dacts, double *grads,
                         const double *acts, const double *params,
                         const int *toks, int off, int n_pos) {
    memset(grads, 0, (size_t)N_PARAMS * sizeof(double));
    double inv_n = 1.0 / (double)n_pos;
    for (int t = 0; t < n_pos; t++) {
        int prow = A_PROBS + t * VOCAB_SIZE;
        int drow = G_DLOGITS + t * VOCAB_SIZE;
        int tgt = toks[off + t + 1];
        for (int k = 0; k < VOCAB_SIZE; k++) {
            double y = (k == tgt) ? 1.0 : 0.0;
            dacts[drow + k] = (acts[prow + k] - y) * inv_n;
        }
    }

    linear_bwd_seq(dacts, grads, acts, params,
                   G_DLOGITS, A_XF, P_LM_HEAD, G_DXN,
                   n_pos, VOCAB_SIZE, N_EMBD, 0);

    int x_last = A_LAYERS + (N_LAYER - 1) * LAYER_A_STRIDE + LA_X_OUT;
    rms_bwd_seq(dacts, acts, G_DXN, x_last, A_RF, G_DX, n_pos, 0);

    for (int l = N_LAYER - 1; l >= 0; l--) {
        int la = A_LAYERS + l * LAYER_A_STRIDE;
        int lp = P_LAYERS + l * LAYER_P_STRIDE;
        int x_in = (l == 0) ? A_X_IN : (A_LAYERS + (l - 1) * LAYER_A_STRIDE + LA_X_OUT);

        linear_bwd_seq(dacts, grads, acts, params,
                       G_DX, la + LA_H_ACT, lp + LP_W2, G_DH,
                       n_pos, N_EMBD, MLP_DIM, 0);
        for (int t = 0; t < n_pos; t++) {
            int hpre_row = la + LA_H_PRE + t * MLP_DIM;
            int dh_row = G_DH + t * MLP_DIM;
            for (int m = 0; m < MLP_DIM; m++) {
                if (acts[hpre_row + m] <= 0.0) dacts[dh_row + m] = 0.0;
            }
        }
        linear_bwd_seq(dacts, grads, acts, params,
                       G_DH, la + LA_XN2, lp + LP_W1, G_DXN,
                       n_pos, MLP_DIM, N_EMBD, 0);
        rms_bwd_seq(dacts, acts, G_DXN, la + LA_X_MID, la + LA_R2, G_DX, n_pos, 1);

        linear_bwd_seq(dacts, grads, acts, params,
                       G_DX, la + LA_ATTN_O, lp + LP_WO, G_DATTN,
                       n_pos, N_EMBD, N_EMBD, 0);
        attn_bwd_seq(dacts, acts, la, n_pos);
        linear_bwd_seq(dacts, grads, acts, params,
                       G_DQ, la + LA_XN1, lp + LP_WQ, G_DXN,
                       n_pos, N_EMBD, N_EMBD, 0);
        linear_bwd_seq(dacts, grads, acts, params,
                       G_DK, la + LA_XN1, lp + LP_WK, G_DXN,
                       n_pos, N_EMBD, N_EMBD, 1);
        linear_bwd_seq(dacts, grads, acts, params,
                       G_DV, la + LA_XN1, lp + LP_WV, G_DXN,
                       n_pos, N_EMBD, N_EMBD, 1);
        rms_bwd_seq(dacts, acts, G_DXN, x_in, la + LA_R1, G_DX, n_pos, 1);
    }

    rms_bwd_seq(dacts, acts, G_DX, A_X0, A_R0, G_DXN, n_pos, 0);
    for (int t = 0; t < n_pos; t++) {
        int tok = toks[off + t];
        int dxr = G_DXN + t * N_EMBD;
        for (int d = 0; d < N_EMBD; d++) {
            double g = dacts[dxr + d];
            grads[P_WTE + tok * N_EMBD + d] += g;
            grads[P_WPE + t * N_EMBD + d] += g;
        }
    }
}

static void adamw_step(double *params, const double *grads,
                       double *m_buf, double *v_buf,
                       double lr_t, double inv_bc1, double inv_bc2) {
    double decay = 1.0 - lr_t * WEIGHT_DECAY;
    for (int i = 0; i < N_PARAMS; i++) {
        double g = grads[i];
        double mi = BETA1 * m_buf[i] + (1.0 - BETA1) * g;
        double vi = BETA2 * v_buf[i] + (1.0 - BETA2) * g * g;
        m_buf[i] = mi;
        v_buf[i] = vi;
        double m_hat = mi * inv_bc1;
        double v_hat = vi * inv_bc2;
        params[i] = params[i] * decay - lr_t * m_hat / (sqrt(v_hat) + ADAM_EPS);
    }
}

static void generate_samples(double *acts, const double *params, int *gen_toks) {
    int64_t rn = 1337;
    for (int s = 0; s < N_SAMPLES; s++) {
        int tok = BOS_TOK;
        for (int t = 0; t < GEN_LEN; t++) {
            forward_pos(acts, params, tok, t);
            int lrow = A_LOGITS + t * VOCAB_SIZE;
            double mx = acts[lrow];
            for (int k = 1; k < VOCAB_SIZE; k++) {
                if (acts[lrow + k] > mx) mx = acts[lrow + k];
            }
            double se = 0.0;
            for (int k = 0; k < VOCAB_SIZE; k++) {
                double ev = exp_approx((acts[lrow + k] - mx) * INV_TEMP);
                acts[A_SCRATCH + k] = ev;
                se += ev;
            }
            rn = lcg_next(rn);
            double u = (double)(rn % 1000000LL) * (1.0 / 1000000.0) * se;
            double cdf = 0.0;
            int ch = BOS_TOK;
            for (int k = 0; k < VOCAB_SIZE; k++) {
                cdf += acts[A_SCRATCH + k];
                if (ch == BOS_TOK && u < cdf) {
                    ch = k;
                }
            }
            gen_toks[s * GEN_LEN + t] = ch;
            tok = ch;
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc >= 1000000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = BASE_STEPS * scale;

    int toks[1024];
    int offs[128];
    int lens[128];
    int n_docs = parse_corpus(toks, offs, lens);

    double *params = (double *)calloc(N_PARAMS, sizeof(double));
    double *grads = (double *)calloc(N_PARAMS, sizeof(double));
    double *m_buf = (double *)calloc(N_PARAMS, sizeof(double));
    double *v_buf = (double *)calloc(N_PARAMS, sizeof(double));
    double *acts = (double *)calloc(ACT_LEN, sizeof(double));
    double *dacts = (double *)calloc(DACT_LEN, sizeof(double));
    int gen_toks[N_SAMPLES * GEN_LEN];
    if (!params || !grads || !m_buf || !v_buf || !acts || !dacts) return 1;

    init_params(params);

    double init_loss = 0.0;
    double final_loss = 0.0;
    double b1_pow = 1.0;
    double b2_pow = 1.0;
    for (int step = 0; step < steps; step++) {
        int doc_idx = step % n_docs;
        int off = offs[doc_idx];
        int n_pos = lens[doc_idx];
        if (n_pos > BLOCK_SIZE) n_pos = BLOCK_SIZE;
        double loss = seq_forward(acts, params, toks, off, n_pos);
        if (step == 0) init_loss = loss;
        final_loss = loss;
        seq_backward(dacts, grads, acts, params, toks, off, n_pos);
        b1_pow = b1_pow * BETA1;
        b2_pow = b2_pow * BETA2;
        double lr_t = LR_BASE * (1.0 - (double)step / (double)steps);
        adamw_step(params, grads, m_buf, v_buf, lr_t, 1.0 / (1.0 - b1_pow), 1.0 / (1.0 - b2_pow));
    }

    generate_samples(acts, params, gen_toks);

    double l2s = 0.0;
    uint64_t h_p = FNV64_OFFSET;
    for (int i = 0; i < N_PARAMS; i++) {
        l2s += params[i] * params[i];
        h_p = fnv64_f64(h_p, params[i]);
    }
    double l2 = sqrt(l2s);
    uint64_t h_all = fnv64_u32(fnv64_u32(FNV64_OFFSET, (uint32_t)(h_p & 0xFFFFFFFFu)),
                               (uint32_t)(h_p >> 32));
    h_all = fnv64_f64(fnv64_f64(fnv64_f64(h_all, init_loss), final_loss), l2);
    for (int i = 0; i < N_SAMPLES * GEN_LEN; i++) {
        h_all = fnv64_u32(h_all, (uint32_t)gen_toks[i]);
    }

    printf("microgpt_enjector scale=%d steps=%d layers=%d vocab=%d embd=%d heads=%d block=%d mlp=%d params=%d\n",
           scale, steps, N_LAYER, VOCAB_SIZE, N_EMBD, N_HEAD, BLOCK_SIZE, MLP_DIM, N_PARAMS);
    printf("loss init_e6=%lld final_e6=%lld param_l2_e6=%lld\n",
           (long long)round_i64(init_loss * 1.0e6),
           (long long)round_i64(final_loss * 1.0e6),
           (long long)round_i64(l2 * 1.0e6));
    for (int s = 0; s < N_SAMPLES; s++) {
        printf("gen%d tokens=", s);
        for (int t = 0; t < GEN_LEN; t++) {
            printf("%s%d", (t > 0) ? "," : "", gen_toks[s * GEN_LEN + t]);
        }
        printf(" text=");
        for (int t = 0; t < GEN_LEN; t++) {
            int id = gen_toks[s * GEN_LEN + t];
            putchar((id < 26) ? ('a' + id) : '.');
        }
        putchar('\n');
    }
    printf("checksum params_fnv64=%016llx all_fnv64=%016llx\n",
           (unsigned long long)h_p, (unsigned long long)h_all);

    free(params);
    free(grads);
    free(m_buf);
    free(v_buf);
    free(acts);
    free(dacts);
    return 0;
}
