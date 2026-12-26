/*
 * MicroGPT Character-Level Transformer Training & Greedy Inference Benchmark (C99).
 *
 * Self-contained character-level GPT-2-style pre-norm Transformer inspired by microgpt-c:
 *   - 27-token character vocabulary ('a'..'z' + BOS=26), 16 deterministic name sequences
 *   - Architecture: 2 layers, d_model=24, n_head=4, head_dim=6, mlp_dim=96, block_size=16
 *   - 15,648 f64 parameters: wte, wpe, initial RMSNorm, 2x (RMSNorm + Causal MHA +
 *     RMSNorm + ReLU MLP), final RMSNorm, and LM head
 *   - Full forward pass, analytic backward pass, L2 gradient clipping, and decoupled AdamW
 *   - Incremental KV-cache autoregressive greedy decoding after training
 *   - Bit-exact IEEE-754 f64 FNV-1a checksum matching ml_microgpt_train_infer.zed
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define VOCAB 27
#define BOS_TOK 26
#define BLOCK_SIZE 16
#define N_EMBD 24
#define N_HEAD 4
#define HEAD_DIM 6
#define N_LAYERS 2
#define MLP_DIM 96
#define CORPUS_SIZE 16
#define STEPS_PER_SCALE 64
#define GEN_PER_SCALE 8
#define MAX_GEN_LEN 15

#define LCG_MASK 2147483647LL
#define U32_MASK 4294967295ULL

/* Parameter layout (flat f64 array, total = 15,648) */
#define OFF_WTE 0
#define OFF_WPE 648
#define OFF_RMS0 1032
#define OFF_LAYERS 1056
#define LAYER_STRIDE 6960
#define L_RMS1 0
#define L_WQ 24
#define L_WK 600
#define L_WV 1176
#define L_WO 1752
#define L_RMS2 2328
#define L_FC1 2352
#define L_FC2 4656
#define OFF_RMSF 14976
#define OFF_WLM 15000
#define P_LEN 15648

/* Activation layout per layer (BLOCK_SIZE = 16, N_EMBD = 24, MLP_DIM = 96) */
#define AL_XIN 0
#define AL_XN1 384
#define AL_IR1 768
#define AL_Q 784
#define AL_K 1168
#define AL_V 1552
#define AL_P 1936
#define AL_C 2960
#define AL_XMID 3344
#define AL_XN2 3728
#define AL_IR2 4112
#define AL_HPRE 4128
#define AL_HACT 5664
#define ACT_LAYER_STRIDE 7200

/* Global activation buffer layout (total = 16,384) */
#define A_X0_RAW 0
#define A_IR0 384
#define A_LAYERS 400
#define A_XF_IN 14800
#define A_XF 15184
#define A_IRF 15568
#define A_PROB 15584
#define ACT_LEN 16016

/* Backward scratch buffer layout */
#define S_DX 0
#define S_DX_NEXT 384
#define S_DN 768
#define S_DC 1152
#define S_DQ 1536
#define S_DK 1920
#define S_DV 2304
#define S_DH 2688
#define S_DP 4224
#define SCR_LEN 4240

/* KV-cache layout for autoregressive greedy decoding */
#define KV_LAYER_STRIDE 768
#define KV_LEN (N_LAYERS * KV_LAYER_STRIDE)

#define RMS_EPS 1.0e-5
#define LR_MAX 0.015
#define LR_MIN 0.0015
#define BETA1 0.85
#define BETA2 0.99
#define ADAM_EPS 1.0e-8
#define WEIGHT_DECAY 0.01
#define GRAD_CLIP 1.0

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static const int CORPUS_LENS[CORPUS_SIZE] = {
    4, 6, 3, 8, 6, 3, 9, 6, 6, 6, 4, 4, 6, 6, 5, 5
};

static const int CORPUS_CHARS[CORPUS_SIZE][10] = {
    { 4, 12, 12,  0,  0,  0,  0,  0,  0,  0}, /* emma */
    {14, 11,  8, 21,  8,  0,  0,  0,  0,  0}, /* olivia */
    { 0, 21,  0,  0,  0,  0,  0,  0,  0,  0}, /* ava */
    { 8, 18,  0,  1,  4, 11, 11,  0,  0,  0}, /* isabella */
    {18, 14, 15,  7,  8,  0,  0,  0,  0,  0}, /* sophia */
    {12,  8,  0,  0,  0,  0,  0,  0,  0,  0}, /* mia */
    { 2,  7,  0, 17, 11, 14, 19, 19,  4,  0}, /* charlotte */
    { 0, 12,  4, 11,  8,  0,  0,  0,  0,  0}, /* amelia */
    { 7,  0, 17, 15,  4, 17,  0,  0,  0,  0}, /* harper */
    { 4, 21,  4, 11, 24, 13,  0,  0,  0,  0}, /* evelyn */
    {11,  8,  0, 12,  0,  0,  0,  0,  0,  0}, /* liam */
    {13, 14,  0,  7,  0,  0,  0,  0,  0,  0}, /* noah */
    {14, 11,  8, 21,  4, 17,  0,  0,  0,  0}, /* oliver */
    { 4, 11,  8,  9,  0,  7,  0,  0,  0,  0}, /* elijah */
    {11, 20,  2,  0, 18,  0,  0,  0,  0,  0}, /* lucas */
    {12,  0, 18, 14, 13,  0,  0,  0,  0,  0}  /* mason */
};

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static double lcg_uniform(int64_t s, double amp) {
    return ((double)(s & LCG_MASK) / 2147483648.0 * 2.0 - 1.0) * amp;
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
                + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1) != 0) {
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
    double p1 = 1.0 / 9.0 + t2 * (1.0 / 11.0 + t2 / 13.0);
    double poly = 1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * p1)));
    return 2.0 * t * poly + (double)e * 0.6931471805599453;
}

static Hash64 hash64_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(h.hi ^ whi) * 435ULL
                    + (xlo & 16777215ULL) * 256ULL
                    + (plo >> 32)) & U32_MASK;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & U32_MASK);
    return out;
}

static Hash64 fnv64_f64_bits(Hash64 h, double x) {
    double ax = fabs_d(x);
    int small = ax < 0.0009765625 && ax > 0.0;
    double m = small ? ax * 1024.0 : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
    uint32_t mhi = (uint32_t)((int64_t)t & 1048575LL);
    uint32_t whi = x == 0.0
        ? 0U
        : ((x < 0.0 ? 2147483648U : 0U) + (uint32_t)e * 1048576U + mhi);
    uint32_t wlo = x == 0.0
        ? 0U
        : (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0) & (int64_t)U32_MASK);
    return fnv64_mix(h, whi, wlo);
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    return fnv64_mix(h, (uint32_t)((uv >> 32) & U32_MASK), (uint32_t)(uv & U32_MASK));
}

static void init_params(double *p) {
    int64_t s = 13374209LL;
    for (int i = 0; i < P_LEN; i++) {
        p[i] = 0.0;
    }
    for (int i = 0; i < VOCAB * N_EMBD; i++) {
        s = lcg_next(s);
        p[OFF_WTE + i] = lcg_uniform(s, 0.08);
    }
    for (int i = 0; i < BLOCK_SIZE * N_EMBD; i++) {
        s = lcg_next(s);
        p[OFF_WPE + i] = lcg_uniform(s, 0.08);
    }
    for (int i = 0; i < N_EMBD; i++) {
        p[OFF_RMS0 + i] = 1.0;
    }
    for (int l = 0; l < N_LAYERS; l++) {
        int base = OFF_LAYERS + l * LAYER_STRIDE;
        for (int i = 0; i < N_EMBD; i++) {
            p[base + L_RMS1 + i] = 1.0;
            p[base + L_RMS2 + i] = 1.0;
        }
        for (int i = 0; i < N_EMBD * N_EMBD; i++) {
            s = lcg_next(s);
            p[base + L_WQ + i] = lcg_uniform(s, 0.08);
            s = lcg_next(s);
            p[base + L_WK + i] = lcg_uniform(s, 0.08);
            s = lcg_next(s);
            p[base + L_WV + i] = lcg_uniform(s, 0.08);
            s = lcg_next(s);
            p[base + L_WO + i] = lcg_uniform(s, 0.06);
        }
        for (int i = 0; i < MLP_DIM * N_EMBD; i++) {
            s = lcg_next(s);
            p[base + L_FC1 + i] = lcg_uniform(s, 0.08);
        }
        for (int i = 0; i < N_EMBD * MLP_DIM; i++) {
            s = lcg_next(s);
            p[base + L_FC2 + i] = lcg_uniform(s, 0.06);
        }
    }
    for (int i = 0; i < N_EMBD; i++) {
        p[OFF_RMSF + i] = 1.0;
    }
    for (int i = 0; i < VOCAB * N_EMBD; i++) {
        s = lcg_next(s);
        p[OFF_WLM + i] = lcg_uniform(s, 0.08);
    }
}

static int build_sequence(int step, int *inp, int *tgt) {
    int doc = step % CORPUS_SIZE;
    int len = CORPUS_LENS[doc];
    int seq_len = len + 1;
    if (seq_len > BLOCK_SIZE) {
        seq_len = BLOCK_SIZE;
    }
    for (int t = 0; t < seq_len; t++) {
        inp[t] = (t == 0) ? BOS_TOK : CORPUS_CHARS[doc][t - 1];
        tgt[t] = (t < len) ? CORPUS_CHARS[doc][t] : BOS_TOK;
    }
    return seq_len;
}

static void rmsnorm_fwd(
    const double *x, const double *g, int seq_len, double *y, double *inv_rms
) {
    double inv_d = 1.0 / (double)N_EMBD;
    for (int t = 0; t < seq_len; t++) {
        double ss = 0.0;
        for (int i = 0; i < N_EMBD; i++) {
            double v = x[t * N_EMBD + i];
            ss += v * v;
        }
        double ir = 1.0 / sqrt(ss * inv_d + RMS_EPS);
        inv_rms[t] = ir;
        for (int i = 0; i < N_EMBD; i++) {
            y[t * N_EMBD + i] = x[t * N_EMBD + i] * ir * g[i];
        }
    }
}

static void rmsnorm_bwd(
    const double *x, const double *g, const double *inv_rms,
    const double *dy, int seq_len, double *dx, double *dg
) {
    double inv_d = 1.0 / (double)N_EMBD;
    for (int t = 0; t < seq_len; t++) {
        double ir = inv_rms[t];
        double ir3 = ir * ir * ir;
        double dot = 0.0;
        for (int i = 0; i < N_EMBD; i++) {
            double xv = x[t * N_EMBD + i];
            double dyv = dy[t * N_EMBD + i];
            dg[i] += dyv * xv * ir;
            dot += dyv * g[i] * xv;
        }
        double c = dot * inv_d * ir3;
        for (int i = 0; i < N_EMBD; i++) {
            dx[t * N_EMBD + i] += dy[t * N_EMBD + i] * g[i] * ir - x[t * N_EMBD + i] * c;
        }
    }
}

static void linear_fwd(
    const double *x, const double *w, int seq_len, int in_d, int out_d, double *y
) {
    for (int t = 0; t < seq_len; t++) {
        for (int o = 0; o < out_d; o++) {
            double acc = 0.0;
            for (int i = 0; i < in_d; i++) {
                acc += w[o * in_d + i] * x[t * in_d + i];
            }
            y[t * out_d + o] = acc;
        }
    }
}

static void linear_bwd_accum(
    const double *x, const double *w, const double *dy,
    int seq_len, int in_d, int out_d, double *dx, double *dw
) {
    for (int t = 0; t < seq_len; t++) {
        for (int o = 0; o < out_d; o++) {
            double dyv = dy[t * out_d + o];
            for (int i = 0; i < in_d; i++) {
                dw[o * in_d + i] += dyv * x[t * in_d + i];
                dx[t * in_d + i] += dyv * w[o * in_d + i];
            }
        }
    }
}

static void attn_fwd(
    const double *q, const double *k, const double *v,
    int seq_len, double inv_sqrt_hd, double *probs, double *ctx
) {
    double scores[BLOCK_SIZE];
    for (int h = 0; h < N_HEAD; h++) {
        int h_off = h * HEAD_DIM;
        for (int t = 0; t < seq_len; t++) {
            double max_s = -1.0e30;
            for (int j = 0; j <= t; j++) {
                double dot = 0.0;
                for (int d = 0; d < HEAD_DIM; d++) {
                    dot += q[t * N_EMBD + h_off + d] * k[j * N_EMBD + h_off + d];
                }
                double sc = dot * inv_sqrt_hd;
                scores[j] = sc;
                if (sc > max_s) {
                    max_s = sc;
                }
            }
            double sum_e = 0.0;
            int p_base = (h * BLOCK_SIZE + t) * BLOCK_SIZE;
            for (int j = 0; j <= t; j++) {
                double ev = fast_exp(scores[j] - max_s);
                probs[p_base + j] = ev;
                sum_e += ev;
            }
            double inv_sum = 1.0 / sum_e;
            for (int j = 0; j <= t; j++) {
                probs[p_base + j] = probs[p_base + j] * inv_sum;
            }
            for (int d = 0; d < HEAD_DIM; d++) {
                double acc = 0.0;
                for (int j = 0; j <= t; j++) {
                    acc += probs[p_base + j] * v[j * N_EMBD + h_off + d];
                }
                ctx[t * N_EMBD + h_off + d] = acc;
            }
        }
    }
}

static void attn_bwd(
    const double *q, const double *k, const double *v, const double *probs,
    const double *dctx, int seq_len, double inv_sqrt_hd,
    double *dq, double *dk, double *dv, double *dp
) {
    for (int i = 0; i < seq_len * N_EMBD; i++) {
        dq[i] = 0.0;
        dk[i] = 0.0;
        dv[i] = 0.0;
    }
    for (int h = 0; h < N_HEAD; h++) {
        int h_off = h * HEAD_DIM;
        for (int t = 0; t < seq_len; t++) {
            int p_base = (h * BLOCK_SIZE + t) * BLOCK_SIZE;
            double dot_pd = 0.0;
            for (int j = 0; j <= t; j++) {
                double pv = probs[p_base + j];
                double dval = 0.0;
                for (int d = 0; d < HEAD_DIM; d++) {
                    double dc = dctx[t * N_EMBD + h_off + d];
                    dval += dc * v[j * N_EMBD + h_off + d];
                    dv[j * N_EMBD + h_off + d] += pv * dc;
                }
                dp[j] = dval;
                dot_pd += pv * dval;
            }
            for (int j = 0; j <= t; j++) {
                double ds = probs[p_base + j] * (dp[j] - dot_pd) * inv_sqrt_hd;
                for (int d = 0; d < HEAD_DIM; d++) {
                    dq[t * N_EMBD + h_off + d] += ds * k[j * N_EMBD + h_off + d];
                    dk[j * N_EMBD + h_off + d] += ds * q[t * N_EMBD + h_off + d];
                }
            }
        }
    }
}

static double forward_loss(
    const double *p, const int *inp, const int *tgt,
    int seq_len, double inv_sqrt_hd, double *act
) {
    for (int t = 0; t < seq_len; t++) {
        int tok = inp[t];
        for (int i = 0; i < N_EMBD; i++) {
            act[A_X0_RAW + t * N_EMBD + i] = p[OFF_WTE + tok * N_EMBD + i]
                                             + p[OFF_WPE + t * N_EMBD + i];
        }
    }
    rmsnorm_fwd(
        act + A_X0_RAW, p + OFF_RMS0, seq_len,
        act + A_LAYERS + AL_XIN, act + A_IR0
    );

    for (int l = 0; l < N_LAYERS; l++) {
        int pb = OFF_LAYERS + l * LAYER_STRIDE;
        int ab = A_LAYERS + l * ACT_LAYER_STRIDE;
        rmsnorm_fwd(act + ab + AL_XIN, p + pb + L_RMS1, seq_len, act + ab + AL_XN1, act + ab + AL_IR1);
        linear_fwd(act + ab + AL_XN1, p + pb + L_WQ, seq_len, N_EMBD, N_EMBD, act + ab + AL_Q);
        linear_fwd(act + ab + AL_XN1, p + pb + L_WK, seq_len, N_EMBD, N_EMBD, act + ab + AL_K);
        linear_fwd(act + ab + AL_XN1, p + pb + L_WV, seq_len, N_EMBD, N_EMBD, act + ab + AL_V);
        attn_fwd(
            act + ab + AL_Q, act + ab + AL_K, act + ab + AL_V,
            seq_len, inv_sqrt_hd, act + ab + AL_P, act + ab + AL_C
        );
        linear_fwd(act + ab + AL_C, p + pb + L_WO, seq_len, N_EMBD, N_EMBD, act + ab + AL_XMID);
        for (int i = 0; i < seq_len * N_EMBD; i++) {
            act[ab + AL_XMID + i] += act[ab + AL_XIN + i];
        }
        rmsnorm_fwd(act + ab + AL_XMID, p + pb + L_RMS2, seq_len, act + ab + AL_XN2, act + ab + AL_IR2);
        linear_fwd(act + ab + AL_XN2, p + pb + L_FC1, seq_len, N_EMBD, MLP_DIM, act + ab + AL_HPRE);
        for (int i = 0; i < seq_len * MLP_DIM; i++) {
            double h = act[ab + AL_HPRE + i];
            act[ab + AL_HACT + i] = h > 0.0 ? h : 0.0;
        }
        int next_off = (l + 1 < N_LAYERS)
            ? (A_LAYERS + (l + 1) * ACT_LAYER_STRIDE + AL_XIN)
            : A_XF_IN;
        linear_fwd(act + ab + AL_HACT, p + pb + L_FC2, seq_len, MLP_DIM, N_EMBD, act + next_off);
        for (int i = 0; i < seq_len * N_EMBD; i++) {
            act[next_off + i] += act[ab + AL_XMID + i];
        }
    }

    rmsnorm_fwd(act + A_XF_IN, p + OFF_RMSF, seq_len, act + A_XF, act + A_IRF);
    double logits[VOCAB];
    double total_loss = 0.0;
    for (int t = 0; t < seq_len; t++) {
        double max_l = -1.0e30;
        for (int v = 0; v < VOCAB; v++) {
            double acc = 0.0;
            for (int i = 0; i < N_EMBD; i++) {
                acc += p[OFF_WLM + v * N_EMBD + i] * act[A_XF + t * N_EMBD + i];
            }
            logits[v] = acc;
            if (acc > max_l) {
                max_l = acc;
            }
        }
        double sum_e = 0.0;
        for (int v = 0; v < VOCAB; v++) {
            double ev = fast_exp(logits[v] - max_l);
            act[A_PROB + t * VOCAB + v] = ev;
            sum_e += ev;
        }
        double inv_sum = 1.0 / sum_e;
        for (int v = 0; v < VOCAB; v++) {
            act[A_PROB + t * VOCAB + v] *= inv_sum;
        }
        total_loss -= fast_log(act[A_PROB + t * VOCAB + tgt[t]]);
    }
    return total_loss / (double)seq_len;
}

static void backward_pass(
    const double *p, const double *act, const int *inp, const int *tgt,
    int seq_len, double inv_sqrt_hd, double *grad, double *scr
) {
    for (int i = 0; i < P_LEN; i++) {
        grad[i] = 0.0;
    }
    for (int i = 0; i < seq_len * N_EMBD; i++) {
        scr[S_DN + i] = 0.0;
        scr[S_DX + i] = 0.0;
    }
    double inv_t = 1.0 / (double)seq_len;
    for (int t = 0; t < seq_len; t++) {
        int y_tok = tgt[t];
        for (int v = 0; v < VOCAB; v++) {
            double dl = (act[A_PROB + t * VOCAB + v] - (v == y_tok ? 1.0 : 0.0)) * inv_t;
            for (int i = 0; i < N_EMBD; i++) {
                grad[OFF_WLM + v * N_EMBD + i] += dl * act[A_XF + t * N_EMBD + i];
                scr[S_DN + t * N_EMBD + i] += dl * p[OFF_WLM + v * N_EMBD + i];
            }
        }
    }
    rmsnorm_bwd(
        act + A_XF_IN, p + OFF_RMSF, act + A_IRF,
        scr + S_DN, seq_len, scr + S_DX, grad + OFF_RMSF
    );

    for (int l = N_LAYERS - 1; l >= 0; l--) {
        int pb = OFF_LAYERS + l * LAYER_STRIDE;
        int ab = A_LAYERS + l * ACT_LAYER_STRIDE;
        for (int i = 0; i < seq_len * N_EMBD; i++) {
            scr[S_DX_NEXT + i] = scr[S_DX + i];
            scr[S_DN + i] = 0.0;
        }
        for (int i = 0; i < seq_len * MLP_DIM; i++) {
            scr[S_DH + i] = 0.0;
        }
        linear_bwd_accum(
            act + ab + AL_HACT, p + pb + L_FC2, scr + S_DX,
            seq_len, MLP_DIM, N_EMBD, scr + S_DH, grad + pb + L_FC2
        );
        for (int i = 0; i < seq_len * MLP_DIM; i++) {
            if (act[ab + AL_HPRE + i] <= 0.0) {
                scr[S_DH + i] = 0.0;
            }
        }
        linear_bwd_accum(
            act + ab + AL_XN2, p + pb + L_FC1, scr + S_DH,
            seq_len, N_EMBD, MLP_DIM, scr + S_DN, grad + pb + L_FC1
        );
        rmsnorm_bwd(
            act + ab + AL_XMID, p + pb + L_RMS2, act + ab + AL_IR2,
            scr + S_DN, seq_len, scr + S_DX_NEXT, grad + pb + L_RMS2
        );
        for (int i = 0; i < seq_len * N_EMBD; i++) {
            scr[S_DX + i] = scr[S_DX_NEXT + i];
            scr[S_DC + i] = 0.0;
            scr[S_DN + i] = 0.0;
        }
        linear_bwd_accum(
            act + ab + AL_C, p + pb + L_WO, scr + S_DX_NEXT,
            seq_len, N_EMBD, N_EMBD, scr + S_DC, grad + pb + L_WO
        );
        attn_bwd(
            act + ab + AL_Q, act + ab + AL_K, act + ab + AL_V, act + ab + AL_P,
            scr + S_DC, seq_len, inv_sqrt_hd,
            scr + S_DQ, scr + S_DK, scr + S_DV, scr + S_DP
        );
        linear_bwd_accum(
            act + ab + AL_XN1, p + pb + L_WQ, scr + S_DQ,
            seq_len, N_EMBD, N_EMBD, scr + S_DN, grad + pb + L_WQ
        );
        linear_bwd_accum(
            act + ab + AL_XN1, p + pb + L_WK, scr + S_DK,
            seq_len, N_EMBD, N_EMBD, scr + S_DN, grad + pb + L_WK
        );
        linear_bwd_accum(
            act + ab + AL_XN1, p + pb + L_WV, scr + S_DV,
            seq_len, N_EMBD, N_EMBD, scr + S_DN, grad + pb + L_WV
        );
        rmsnorm_bwd(
            act + ab + AL_XIN, p + pb + L_RMS1, act + ab + AL_IR1,
            scr + S_DN, seq_len, scr + S_DX, grad + pb + L_RMS1
        );
    }

    for (int i = 0; i < seq_len * N_EMBD; i++) {
        scr[S_DX_NEXT + i] = 0.0;
    }
    rmsnorm_bwd(
        act + A_X0_RAW, p + OFF_RMS0, act + A_IR0,
        scr + S_DX, seq_len, scr + S_DX_NEXT, grad + OFF_RMS0
    );
    for (int t = 0; t < seq_len; t++) {
        int tok = inp[t];
        for (int i = 0; i < N_EMBD; i++) {
            double g = scr[S_DX_NEXT + t * N_EMBD + i];
            grad[OFF_WTE + tok * N_EMBD + i] += g;
            grad[OFF_WPE + t * N_EMBD + i] += g;
        }
    }
}

static double adamw_step(
    double *p, const double *grad, double *m, double *v,
    int step, int total_steps
) {
    double gsq = 0.0;
    for (int i = 0; i < P_LEN; i++) {
        gsq += grad[i] * grad[i];
    }
    double gnorm = sqrt(gsq);
    double clip_scale = gnorm > GRAD_CLIP ? (GRAD_CLIP / gnorm) : 1.0;
    double progress = total_steps > 1 ? ((double)step / (double)(total_steps - 1)) : 1.0;
    double lr = LR_MAX - (LR_MAX - LR_MIN) * progress;

    double b1t = 1.0;
    double b2t = 1.0;
    for (int k = 0; k <= step; k++) {
        b1t *= BETA1;
        b2t *= BETA2;
    }
    double inv_bc1 = 1.0 / (1.0 - b1t);
    double inv_bc2 = 1.0 / (1.0 - b2t);

    for (int i = 0; i < P_LEN; i++) {
        double g = grad[i] * clip_scale;
        double mi = BETA1 * m[i] + (1.0 - BETA1) * g;
        double vi = BETA2 * v[i] + (1.0 - BETA2) * g * g;
        m[i] = mi;
        v[i] = vi;
        double mhat = mi * inv_bc1;
        double vhat = vi * inv_bc2;
        p[i] = p[i] * (1.0 - lr * WEIGHT_DECAY) - lr * mhat / (sqrt(vhat) + ADAM_EPS);
    }
    return gnorm;
}

static void rmsnorm_vec(const double *x, const double *g, double *y) {
    double ss = 0.0;
    for (int i = 0; i < N_EMBD; i++) {
        ss += x[i] * x[i];
    }
    double ir = 1.0 / sqrt(ss / (double)N_EMBD + RMS_EPS);
    for (int i = 0; i < N_EMBD; i++) {
        y[i] = x[i] * ir * g[i];
    }
}

static void matvec(const double *x, const double *w, int in_d, int out_d, double *y) {
    for (int o = 0; o < out_d; o++) {
        double acc = 0.0;
        for (int i = 0; i < in_d; i++) {
            acc += w[o * in_d + i] * x[i];
        }
        y[o] = acc;
    }
}

static int kv_decode_step(
    const double *p, int tok, int pos, double inv_sqrt_hd,
    double *kv_k, double *kv_v, double *out_logp
) {
    double x[N_EMBD];
    double xn[N_EMBD];
    double q[N_EMBD];
    double ctx[N_EMBD];
    double proj[N_EMBD];
    double hbuf[MLP_DIM];
    double scores[BLOCK_SIZE];
    double probs[BLOCK_SIZE];

    for (int i = 0; i < N_EMBD; i++) {
        xn[i] = p[OFF_WTE + tok * N_EMBD + i] + p[OFF_WPE + pos * N_EMBD + i];
    }
    rmsnorm_vec(xn, p + OFF_RMS0, x);

    for (int l = 0; l < N_LAYERS; l++) {
        int pb = OFF_LAYERS + l * LAYER_STRIDE;
        int kb = l * KV_LAYER_STRIDE;
        rmsnorm_vec(x, p + pb + L_RMS1, xn);
        matvec(xn, p + pb + L_WQ, N_EMBD, N_EMBD, q);
        matvec(xn, p + pb + L_WK, N_EMBD, N_EMBD, kv_k + kb + pos * N_EMBD);
        matvec(xn, p + pb + L_WV, N_EMBD, N_EMBD, kv_v + kb + pos * N_EMBD);

        for (int h = 0; h < N_HEAD; h++) {
            int h_off = h * HEAD_DIM;
            double max_s = -1.0e30;
            for (int j = 0; j <= pos; j++) {
                double dot = 0.0;
                for (int d = 0; d < HEAD_DIM; d++) {
                    dot += q[h_off + d] * kv_k[kb + j * N_EMBD + h_off + d];
                }
                double sc = dot * inv_sqrt_hd;
                scores[j] = sc;
                if (sc > max_s) {
                    max_s = sc;
                }
            }
            double sum_e = 0.0;
            for (int j = 0; j <= pos; j++) {
                double ev = fast_exp(scores[j] - max_s);
                probs[j] = ev;
                sum_e += ev;
            }
            double inv_sum = 1.0 / sum_e;
            for (int j = 0; j <= pos; j++) {
                probs[j] *= inv_sum;
            }
            for (int d = 0; d < HEAD_DIM; d++) {
                double acc = 0.0;
                for (int j = 0; j <= pos; j++) {
                    acc += probs[j] * kv_v[kb + j * N_EMBD + h_off + d];
                }
                ctx[h_off + d] = acc;
            }
        }
        matvec(ctx, p + pb + L_WO, N_EMBD, N_EMBD, proj);
        for (int i = 0; i < N_EMBD; i++) {
            x[i] += proj[i];
        }
        rmsnorm_vec(x, p + pb + L_RMS2, xn);
        matvec(xn, p + pb + L_FC1, N_EMBD, MLP_DIM, hbuf);
        for (int i = 0; i < MLP_DIM; i++) {
            if (hbuf[i] < 0.0) {
                hbuf[i] = 0.0;
            }
        }
        matvec(hbuf, p + pb + L_FC2, MLP_DIM, N_EMBD, proj);
        for (int i = 0; i < N_EMBD; i++) {
            x[i] += proj[i];
        }
    }

    rmsnorm_vec(x, p + OFF_RMSF, xn);
    double logits[VOCAB];
    double max_l = -1.0e30;
    int best_tok = 0;
    for (int v = 0; v < VOCAB; v++) {
        double acc = 0.0;
        for (int i = 0; i < N_EMBD; i++) {
            acc += p[OFF_WLM + v * N_EMBD + i] * xn[i];
        }
        logits[v] = acc;
        if (acc > max_l) {
            max_l = acc;
            best_tok = v;
        }
    }
    double sum_e = 0.0;
    for (int v = 0; v < VOCAB; v++) {
        sum_e += fast_exp(logits[v] - max_l);
    }
    *out_logp = (logits[best_tok] - max_l) - fast_log(sum_e);
    return best_tok;
}

static int parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int v = atoi(argv[i + 1]);
            return v >= 1 ? v : 1;
        }
        if (argv[i][0] != '-') {
            int v = atoi(argv[i]);
            return v >= 1 ? v : 1;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int total_steps = scale * STEPS_PER_SCALE;
    int n_gen = scale * GEN_PER_SCALE;
    double inv_sqrt_hd = 1.0 / sqrt((double)HEAD_DIM);

    double *p = (double *)calloc(P_LEN, sizeof(double));
    double *grad = (double *)calloc(P_LEN, sizeof(double));
    double *m = (double *)calloc(P_LEN, sizeof(double));
    double *v = (double *)calloc(P_LEN, sizeof(double));
    double *act = (double *)calloc(ACT_LEN, sizeof(double));
    double *scr = (double *)calloc(SCR_LEN, sizeof(double));
    double *kv_k = (double *)calloc(KV_LEN, sizeof(double));
    double *kv_v = (double *)calloc(KV_LEN, sizeof(double));
    if (!p || !grad || !m || !v || !act || !scr || !kv_k || !kv_v) {
        return 2;
    }

    init_params(p);
    int inp[BLOCK_SIZE];
    int tgt[BLOCK_SIZE];
    double init_loss = 0.0;
    double final_loss = 0.0;
    double last_gnorm = 0.0;

    for (int step = 0; step < total_steps; step++) {
        int seq_len = build_sequence(step, inp, tgt);
        double loss = forward_loss(p, inp, tgt, seq_len, inv_sqrt_hd, act);
        backward_pass(p, act, inp, tgt, seq_len, inv_sqrt_hd, grad, scr);
        double gnorm = adamw_step(p, grad, m, v, step, total_steps);
        if (step == 0) {
            init_loss = loss;
        }
        final_loss = loss;
        last_gnorm = gnorm;
    }

    Hash64 h = hash64_init();
    for (int i = 0; i < P_LEN; i++) {
        h = fnv64_f64_bits(h, p[i]);
    }

    int64_t gen_chars = 0;
    int64_t gen_tok_sum = 0;
    for (int g = 0; g < n_gen; g++) {
        for (int i = 0; i < KV_LEN; i++) {
            kv_k[i] = 0.0;
            kv_v[i] = 0.0;
        }
        double logp = 0.0;
        int seed_char = CORPUS_CHARS[g % CORPUS_SIZE][0];
        (void)kv_decode_step(p, BOS_TOK, 0, inv_sqrt_hd, kv_k, kv_v, &logp);
        h = fnv64_f64_bits(h, logp);
        int tok = seed_char;
        int done = 0;
        for (int pos = 1; pos < MAX_GEN_LEN && !done; pos++) {
            int next_tok = kv_decode_step(p, tok, pos, inv_sqrt_hd, kv_k, kv_v, &logp);
            h = fnv64_i64(h, (int64_t)next_tok);
            h = fnv64_f64_bits(h, logp);
            gen_chars += 1;
            gen_tok_sum += (int64_t)next_tok;
            if (next_tok == BOS_TOK) {
                done = 1;
            } else {
                tok = next_tok;
            }
        }
    }

    int64_t init_loss_e6 = round_i64(init_loss * 1.0e6);
    int64_t final_loss_e6 = round_i64(final_loss * 1.0e6);
    int64_t gnorm_e6 = round_i64(last_gnorm * 1.0e6);
    int ok = final_loss < init_loss && final_loss > 0.0 && last_gnorm > 0.0 && gen_chars > 0;

    printf(
        "ml_microgpt_train_infer scale=%d steps=%d gen=%d params=%d layers=%d d=%d"
        " init_loss_e6=%lld final_loss_e6=%lld gnorm_e6=%lld gen_chars=%lld"
        " gen_tok_sum=%lld ok=%d checksum=%08x%08x\n",
        scale, total_steps, n_gen, P_LEN, N_LAYERS, N_EMBD,
        (long long)init_loss_e6, (long long)final_loss_e6, (long long)gnorm_e6,
        (long long)gen_chars, (long long)gen_tok_sum, ok ? 1 : 0, h.hi, h.lo
    );

    free(p);
    free(grad);
    free(m);
    free(v);
    free(act);
    free(scr);
    free(kv_k);
    free(kv_v);
    return ok ? 0 : 1;
}
