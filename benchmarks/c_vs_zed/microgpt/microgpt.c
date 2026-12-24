/*
 * Faithful MicroGPT Benchmark (C99 Reference — modeled after Karpathy microgpt & enjector/microgpt-c).
 *
 * Architecture: 1-layer causal multi-head self-attention Transformer
 *   - Vocabulary: 27 character tokens ('a'..'z' = 0..25, <BOS> = 26)
 *   - Corpus: 32 embedded deterministic names
 *   - Dimensions: n_embd=16, n_head=4, head_dim=4, block_size=16, mlp_dim=64, params=4192
 *   - Blocks: W_te + W_pe -> RMSNorm -> [RMSNorm -> QKV/KV-Cache -> Causal MHA -> W_o + Res]
 *             -> [RMSNorm -> W_fc1 -> ReLU -> W_fc2 + Res] -> W_lm -> Softmax Cross-Entropy
 *   - Training: N*16 steps of full analytical backpropagation + Adam (beta1=0.85, beta2=0.99, linear LR decay)
 *   - Inference: 4 deterministic temperature-sampled autoregressive generations of length 12 via KV cache
 *   - Math parity: deterministic polynomial/Pade exp_approx & log_approx (ZERO libm exp/log/pow; sqrt only)
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    VOCAB_SIZE = 27,
    BOS_TOK = 26,
    N_DOCS = 32,
    N_EMBD = 16,
    N_HEAD = 4,
    HEAD_DIM = 4,
    BLOCK_SIZE = 16,
    MLP_DIM = 64,
    N_SAMPLES = 4,
    GEN_LEN = 12,

    P_WTE = 0,
    P_WPE = 432,
    P_WQ = 688,
    P_WK = 944,
    P_WV = 1200,
    P_WO = 1456,
    P_FC1 = 1712,
    P_FC2 = 2736,
    P_WLM = 3760,
    N_PARAMS = 4192,

    A_X0 = 0,
    A_R0 = 256,
    A_X1 = 272,
    A_R1 = 528,
    A_XN1 = 544,
    A_Q = 800,
    A_K = 1056,
    A_V = 1312,
    A_P = 1568,
    A_CTX = 2592,
    A_X2 = 2848,
    A_R2 = 3104,
    A_XN2 = 3120,
    A_H = 3376,
    A_A = 4400,
    A_X3 = 5424,
    A_LOGITS = 5680,
    A_PROBS = 6112,
    A_SCR = 6544,
    N_ACTS = 6576,

    G_DLOG = 0,
    G_DX3 = 432,
    G_DA = 688,
    G_DXN2 = 1712,
    G_DX2 = 1968,
    G_DCTX = 2224,
    G_DQ = 2480,
    G_DK = 2736,
    G_DV = 2992,
    G_DXN1 = 3248,
    G_DX1 = 3504,
    G_DX0 = 3760,
    G_SCR = 4016,
    N_DACTS = 4032
};

static const double RMS_EPS = 1.0e-5;
static const double LR_BASE = 0.02;
static const double BETA1 = 0.85;
static const double BETA2 = 0.99;
static const double ADAM_EPS = 1.0e-8;
static const double INV_TEMP = 2.0;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const char *CORPUS_STR =
    "emma olivia ava sophia isabella mia charlotte amelia "
    "harper evelyn abigail emily elizabeth mila ella avery "
    "sofia camila aria scarlett victoria madison luna grace "
    "chloe penelope layla riley zoey nora hannah lillian";

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

/* Deterministic [5/5] Pade + Cody-Waite range-reduced exp(x); zero libm calls. */
static double exp_approx(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = (x - (double)k * (2977044471.0 / 4294967296.0))
               - (double)k * 1.9082149292705877e-10;
    double r2 = r * r;
    double even = 1.0 + r2 * (1.0 / 9.0 + r2 * (1.0 / 1008.0));
    double odd = r * (0.5 + r2 * (1.0 / 72.0 + r2 * (1.0 / 30240.0)));
    double p = (even + odd) / (even - odd);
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

/* Deterministic range-reduced odd-series ln(x); zero libm calls. */
static double log_approx(double x) {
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
    double p = 1.0 / 15.0 + u2 * (1.0 / 17.0);
    p = 1.0 / 11.0 + u2 * (1.0 / 13.0 + u2 * p);
    p = 1.0 / 7.0 + u2 * (1.0 / 9.0 + u2 * p);
    p = 1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * p);
    double ln_m = 2.0 * u * (1.0 + u2 * p);
    double ek = (double)e;
    return ln_m + ek * (2977044471.0 / 4294967296.0) + ek * 1.9082149292705877e-10;
}

static uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v & 0xFFu);
    h = fnv64_byte(h, (v >> 8) & 0xFFu);
    h = fnv64_byte(h, (v >> 16) & 0xFFu);
    h = fnv64_byte(h, (v >> 24) & 0xFFu);
    return h;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xFFFFFFFFu));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
}

static void parse_corpus(int *toks, int *doc_off, int *doc_len) {
    int pos = 0;
    int d = 0;
    const char *s = CORPUS_STR;
    int i = 0;
    while (d < N_DOCS) {
        doc_off[d] = pos;
        toks[pos++] = BOS_TOK;
        int n_chars = 0;
        while (s[i] != '\0' && s[i] != ' ') {
            toks[pos++] = (int)(s[i] - 'a');
            n_chars++;
            i++;
        }
        toks[pos++] = BOS_TOK;
        int n_tr = n_chars + 1;
        doc_len[d] = (n_tr > BLOCK_SIZE) ? BLOCK_SIZE : n_tr;
        if (s[i] == ' ') {
            i++;
        }
        d++;
    }
}

static void init_params(double *params) {
    int64_t seed = 42424242LL;
    for (int i = 0; i < N_PARAMS; i++) {
        seed = lcg_next(seed);
        params[i] = (double)((seed % 2001LL) - 1000LL) * 0.00014;
    }
}

static void rmsnorm_pos_fwd(double *acts, int x_off, int r_off, int y_off, int t) {
    int row = t * N_EMBD;
    double ss = 0.0;
    for (int d = 0; d < N_EMBD; d++) {
        double v = acts[x_off + row + d];
        ss = ss + v * v;
    }
    double r = 1.0 / sqrt(ss * (1.0 / (double)N_EMBD) + RMS_EPS);
    acts[r_off + t] = r;
    for (int d = 0; d < N_EMBD; d++) {
        acts[y_off + row + d] = acts[x_off + row + d] * r;
    }
}

static void matvec_pos_fwd(
    double *acts, int dst_off, int src_off, const double *params, int w_off,
    int res_off, int t, int out_d, int in_d
) {
    int srow = src_off + t * in_d;
    int drow = dst_off + t * out_d;
    int rrow = res_off + t * out_d;
    for (int o = 0; o < out_d; o++) {
        int wrow = w_off + o * in_d;
        double acc = 0.0;
        for (int i = 0; i < in_d; i++) {
            acc = acc + acts[srow + i] * params[wrow + i];
        }
        acts[drow + o] = (res_off >= 0) ? (acts[rrow + o] + acc) : acc;
    }
}

/* Single autoregressive Transformer forward step at position t (populates KV cache). */
static void gpt_step_fwd(double *acts, const double *params, int tok, int t) {
    int row = t * N_EMBD;
    for (int d = 0; d < N_EMBD; d++) {
        acts[A_X0 + row + d] = params[P_WTE + tok * N_EMBD + d] + params[P_WPE + row + d];
    }
    rmsnorm_pos_fwd(acts, A_X0, A_R0, A_X1, t);
    rmsnorm_pos_fwd(acts, A_X1, A_R1, A_XN1, t);

    matvec_pos_fwd(acts, A_Q, A_XN1, params, P_WQ, -1, t, N_EMBD, N_EMBD);
    matvec_pos_fwd(acts, A_K, A_XN1, params, P_WK, -1, t, N_EMBD, N_EMBD);
    matvec_pos_fwd(acts, A_V, A_XN1, params, P_WV, -1, t, N_EMBD, N_EMBD);

    double inv_dh = 1.0 / sqrt((double)HEAD_DIM);
    for (int h = 0; h < N_HEAD; h++) {
        int hoff = h * HEAD_DIM;
        int poff = A_P + (h * BLOCK_SIZE + t) * BLOCK_SIZE;
        double max_s = -1.0e30;
        for (int j = 0; j <= t; j++) {
            double dot = 0.0;
            for (int d = 0; d < HEAD_DIM; d++) {
                dot = dot + acts[A_Q + row + hoff + d] * acts[A_K + j * N_EMBD + hoff + d];
            }
            double sc = dot * inv_dh;
            acts[A_SCR + j] = sc;
            if (j == 0 || sc > max_s) {
                max_s = sc;
            }
        }
        double sum_e = 0.0;
        for (int j = 0; j <= t; j++) {
            double ev = exp_approx(acts[A_SCR + j] - max_s);
            acts[A_SCR + j] = ev;
            sum_e = sum_e + ev;
        }
        double inv_s = 1.0 / sum_e;
        for (int j = 0; j <= t; j++) {
            acts[poff + j] = acts[A_SCR + j] * inv_s;
        }
        for (int d = 0; d < HEAD_DIM; d++) {
            double acc = 0.0;
            for (int j = 0; j <= t; j++) {
                acc = acc + acts[poff + j] * acts[A_V + j * N_EMBD + hoff + d];
            }
            acts[A_CTX + row + hoff + d] = acc;
        }
    }

    matvec_pos_fwd(acts, A_X2, A_CTX, params, P_WO, A_X1, t, N_EMBD, N_EMBD);
    rmsnorm_pos_fwd(acts, A_X2, A_R2, A_XN2, t);
    matvec_pos_fwd(acts, A_H, A_XN2, params, P_FC1, -1, t, MLP_DIM, N_EMBD);
    int hrow = t * MLP_DIM;
    for (int m = 0; m < MLP_DIM; m++) {
        double hv = acts[A_H + hrow + m];
        acts[A_A + hrow + m] = (hv > 0.0) ? hv : 0.0;
    }
    matvec_pos_fwd(acts, A_X3, A_A, params, P_FC2, A_X2, t, N_EMBD, MLP_DIM);
    matvec_pos_fwd(acts, A_LOGITS, A_X3, params, P_WLM, -1, t, VOCAB_SIZE, N_EMBD);
}

static double seq_fwd_loss(
    double *acts, double *dacts, const double *params, const int *toks, int off, int n_pos
) {
    double inv_n = 1.0 / (double)n_pos;
    double loss_sum = 0.0;
    for (int t = 0; t < n_pos; t++) {
        int tok = toks[off + t];
        int tgt = toks[off + t + 1];
        gpt_step_fwd(acts, params, tok, t);
        int lrow = t * VOCAB_SIZE;
        double max_l = acts[A_LOGITS + lrow];
        for (int k = 1; k < VOCAB_SIZE; k++) {
            double v = acts[A_LOGITS + lrow + k];
            if (v > max_l) {
                max_l = v;
            }
        }
        double sum_e = 0.0;
        for (int k = 0; k < VOCAB_SIZE; k++) {
            double ev = exp_approx(acts[A_LOGITS + lrow + k] - max_l);
            acts[A_SCR + k] = ev;
            sum_e = sum_e + ev;
        }
        double inv_s = 1.0 / sum_e;
        for (int k = 0; k < VOCAB_SIZE; k++) {
            double p = acts[A_SCR + k] * inv_s;
            acts[A_PROBS + lrow + k] = p;
            dacts[G_DLOG + lrow + k] = (p - ((k == tgt) ? 1.0 : 0.0)) * inv_n;
        }
        loss_sum = loss_sum + (max_l - acts[A_LOGITS + lrow + tgt]) + log_approx(sum_e);
    }
    return loss_sum * inv_n;
}

static void mm_tn_acc(
    double *grads, int g_off, const double *dy, int dy_off,
    const double *x, int x_off, int n_pos, int out_d, int in_d
) {
    for (int o = 0; o < out_d; o++) {
        int grow = g_off + o * in_d;
        for (int i = 0; i < in_d; i++) {
            double acc = 0.0;
            for (int t = 0; t < n_pos; t++) {
                acc = acc + dy[dy_off + t * out_d + o] * x[x_off + t * in_d + i];
            }
            grads[grow + i] = grads[grow + i] + acc;
        }
    }
}

static void mm_nn_bwd(
    double *dacts, int dst_off, int a_off, const double *params, int w_off,
    int n_pos, int k_dim, int n_dim, int acc_mode
) {
    for (int t = 0; t < n_pos; t++) {
        int arow = a_off + t * k_dim;
        int drow = dst_off + t * n_dim;
        for (int i = 0; i < n_dim; i++) {
            double acc = 0.0;
            for (int o = 0; o < k_dim; o++) {
                acc = acc + dacts[arow + o] * params[w_off + o * n_dim + i];
            }
            dacts[drow + i] = (acc_mode != 0) ? (dacts[drow + i] + acc) : acc;
        }
    }
}

static void rmsnorm_seq_bwd(
    double *dacts, int dst_off, int res_off, int dy_off,
    const double *acts, int x_off, int r_off, int n_pos
) {
    double inv_d = 1.0 / (double)N_EMBD;
    for (int t = 0; t < n_pos; t++) {
        int row = t * N_EMBD;
        double r = acts[r_off + t];
        double dot = 0.0;
        for (int d = 0; d < N_EMBD; d++) {
            dot = dot + dacts[dy_off + row + d] * acts[x_off + row + d];
        }
        double coeff = r * r * inv_d * dot;
        for (int d = 0; d < N_EMBD; d++) {
            double dh = r * (dacts[dy_off + row + d] - coeff * acts[x_off + row + d]);
            dacts[dst_off + row + d] = (res_off >= 0) ? (dacts[res_off + row + d] + dh) : dh;
        }
    }
}

static void seq_bwd(
    double *dacts, double *grads, const double *acts, const double *params,
    const int *toks, int off, int n_pos
) {
    memset(grads, 0, (size_t)N_PARAMS * sizeof(double));

    /* LM head backward */
    mm_tn_acc(grads, P_WLM, dacts, G_DLOG, acts, A_X3, n_pos, VOCAB_SIZE, N_EMBD);
    mm_nn_bwd(dacts, G_DX3, G_DLOG, params, P_WLM, n_pos, VOCAB_SIZE, N_EMBD, 0);

    /* MLP backward */
    mm_tn_acc(grads, P_FC2, dacts, G_DX3, acts, A_A, n_pos, N_EMBD, MLP_DIM);
    mm_nn_bwd(dacts, G_DA, G_DX3, params, P_FC2, n_pos, N_EMBD, MLP_DIM, 0);
    for (int i = 0; i < n_pos * MLP_DIM; i++) {
        if (acts[A_H + i] <= 0.0) {
            dacts[G_DA + i] = 0.0;
        }
    }
    mm_tn_acc(grads, P_FC1, dacts, G_DA, acts, A_XN2, n_pos, MLP_DIM, N_EMBD);
    mm_nn_bwd(dacts, G_DXN2, G_DA, params, P_FC1, n_pos, MLP_DIM, N_EMBD, 0);
    rmsnorm_seq_bwd(dacts, G_DX2, G_DX3, G_DXN2, acts, A_X2, A_R2, n_pos);

    /* Attention output projection backward */
    mm_tn_acc(grads, P_WO, dacts, G_DX2, acts, A_CTX, n_pos, N_EMBD, N_EMBD);
    mm_nn_bwd(dacts, G_DCTX, G_DX2, params, P_WO, n_pos, N_EMBD, N_EMBD, 0);

    /* Causal multi-head attention backward */
    memset(dacts + G_DQ, 0, (size_t)(3 * BLOCK_SIZE * N_EMBD) * sizeof(double));
    double inv_dh = 1.0 / sqrt((double)HEAD_DIM);
    for (int h = 0; h < N_HEAD; h++) {
        int hoff = h * HEAD_DIM;
        for (int t = 0; t < n_pos; t++) {
            int poff = A_P + (h * BLOCK_SIZE + t) * BLOCK_SIZE;
            double dot_p = 0.0;
            for (int j = 0; j <= t; j++) {
                double ptj = acts[poff + j];
                double dpj = 0.0;
                for (int d = 0; d < HEAD_DIM; d++) {
                    double dc = dacts[G_DCTX + t * N_EMBD + hoff + d];
                    int vidx = j * N_EMBD + hoff + d;
                    dpj = dpj + dc * acts[A_V + vidx];
                    dacts[G_DV + vidx] = dacts[G_DV + vidx] + ptj * dc;
                }
                dacts[G_SCR + j] = dpj;
                dot_p = dot_p + ptj * dpj;
            }
            for (int j = 0; j <= t; j++) {
                double ds = acts[poff + j] * (dacts[G_SCR + j] - dot_p) * inv_dh;
                for (int d = 0; d < HEAD_DIM; d++) {
                    int qi = t * N_EMBD + hoff + d;
                    int kj = j * N_EMBD + hoff + d;
                    dacts[G_DQ + qi] = dacts[G_DQ + qi] + ds * acts[A_K + kj];
                    dacts[G_DK + kj] = dacts[G_DK + kj] + ds * acts[A_Q + qi];
                }
            }
        }
    }

    /* Q, K, V projections + Pre-Attn RMSNorm backward */
    mm_tn_acc(grads, P_WQ, dacts, G_DQ, acts, A_XN1, n_pos, N_EMBD, N_EMBD);
    mm_tn_acc(grads, P_WK, dacts, G_DK, acts, A_XN1, n_pos, N_EMBD, N_EMBD);
    mm_tn_acc(grads, P_WV, dacts, G_DV, acts, A_XN1, n_pos, N_EMBD, N_EMBD);
    mm_nn_bwd(dacts, G_DXN1, G_DQ, params, P_WQ, n_pos, N_EMBD, N_EMBD, 0);
    mm_nn_bwd(dacts, G_DXN1, G_DK, params, P_WK, n_pos, N_EMBD, N_EMBD, 1);
    mm_nn_bwd(dacts, G_DXN1, G_DV, params, P_WV, n_pos, N_EMBD, N_EMBD, 1);
    rmsnorm_seq_bwd(dacts, G_DX1, G_DX2, G_DXN1, acts, A_X1, A_R1, n_pos);

    /* Initial embedding RMSNorm + W_te / W_pe backward */
    rmsnorm_seq_bwd(dacts, G_DX0, -1, G_DX1, acts, A_X0, A_R0, n_pos);
    for (int t = 0; t < n_pos; t++) {
        int tok = toks[off + t];
        int trow = t * N_EMBD;
        int erow = tok * N_EMBD;
        for (int d = 0; d < N_EMBD; d++) {
            double g0 = dacts[G_DX0 + trow + d];
            grads[P_WTE + erow + d] = grads[P_WTE + erow + d] + g0;
            grads[P_WPE + trow + d] = grads[P_WPE + trow + d] + g0;
        }
    }
}

static void adam_step(
    double *params, const double *grads, double *m_buf, double *v_buf,
    double lr_t, double inv_bc1, double inv_bc2
) {
    double one_m_b1 = 1.0 - BETA1;
    double one_m_b2 = 1.0 - BETA2;
    for (int i = 0; i < N_PARAMS; i++) {
        double g = grads[i];
        double m = BETA1 * m_buf[i] + one_m_b1 * g;
        double v = BETA2 * v_buf[i] + one_m_b2 * (g * g);
        m_buf[i] = m;
        v_buf[i] = v;
        double m_hat = m * inv_bc1;
        double v_hat = v * inv_bc2;
        params[i] = params[i] - lr_t * m_hat / (sqrt(v_hat) + ADAM_EPS);
    }
}

static void generate_samples(
    double *acts, const double *params, int *gen_toks
) {
    int64_t rng = 90019001LL;
    for (int s = 0; s < N_SAMPLES; s++) {
        int tok = BOS_TOK;
        for (int t = 0; t < GEN_LEN; t++) {
            gpt_step_fwd(acts, params, tok, t);
            int lrow = t * VOCAB_SIZE;
            double max_l = acts[A_LOGITS + lrow];
            for (int k = 1; k < VOCAB_SIZE; k++) {
                double v = acts[A_LOGITS + lrow + k];
                if (v > max_l) {
                    max_l = v;
                }
            }
            double sum_e = 0.0;
            for (int k = 0; k < VOCAB_SIZE; k++) {
                double ev = exp_approx((acts[A_LOGITS + lrow + k] - max_l) * INV_TEMP);
                acts[A_SCR + k] = ev;
                sum_e = sum_e + ev;
            }
            rng = lcg_next(rng);
            double u = (double)(rng % 1000000LL) * (1.0 / 1000000.0) * sum_e;
            double cdf = 0.0;
            int chosen = VOCAB_SIZE - 1;
            for (int k = 0; k < VOCAB_SIZE; k++) {
                cdf = cdf + acts[A_SCR + k];
                if (u < cdf) {
                    chosen = k;
                    break;
                }
            }
            gen_toks[s * GEN_LEN + t] = chosen;
            tok = chosen;
        }
    }
}

static double param_l2_norm(const double *params) {
    double s = 0.0;
    for (int i = 0; i < N_PARAMS; i++) {
        s = s + params[i] * params[i];
    }
    return sqrt(s);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * 16;

    static int toks[512];
    static int doc_off[N_DOCS];
    static int doc_len[N_DOCS];
    static double params[N_PARAMS];
    static double grads[N_PARAMS];
    static double m_buf[N_PARAMS];
    static double v_buf[N_PARAMS];
    static double acts[N_ACTS];
    static double dacts[N_DACTS];
    static int gen_toks[N_SAMPLES * GEN_LEN];

    parse_corpus(toks, doc_off, doc_len);
    init_params(params);
    memset(grads, 0, sizeof(grads));
    memset(m_buf, 0, sizeof(m_buf));
    memset(v_buf, 0, sizeof(v_buf));
    memset(acts, 0, sizeof(acts));
    memset(dacts, 0, sizeof(dacts));

    double b1_pow = 1.0;
    double b2_pow = 1.0;
    double init_loss = 0.0;
    double final_loss = 0.0;

    for (int step = 0; step < steps; step++) {
        int d = step % N_DOCS;
        int off = doc_off[d];
        int n_pos = doc_len[d];
        double loss = seq_fwd_loss(acts, dacts, params, toks, off, n_pos);
        if (step == 0) {
            init_loss = loss;
        }
        final_loss = loss;
        seq_bwd(dacts, grads, acts, params, toks, off, n_pos);
        b1_pow = b1_pow * BETA1;
        b2_pow = b2_pow * BETA2;
        double lr_t = LR_BASE * (1.0 - (double)step / (double)steps);
        adam_step(params, grads, m_buf, v_buf, lr_t, 1.0 / (1.0 - b1_pow), 1.0 / (1.0 - b2_pow));
    }

    generate_samples(acts, params, gen_toks);

    double l2 = param_l2_norm(params);
    uint64_t h_p = FNV64_OFFSET;
    for (int i = 0; i < N_PARAMS; i++) {
        h_p = fnv64_f64(h_p, params[i]);
    }
    uint64_t h_all = fnv64_u32(fnv64_u32(FNV64_OFFSET, (uint32_t)(h_p & 0xFFFFFFFFu)), (uint32_t)(h_p >> 32));
    h_all = fnv64_f64(fnv64_f64(fnv64_f64(h_all, init_loss), final_loss), l2);
    for (int i = 0; i < N_SAMPLES * GEN_LEN; i++) {
        h_all = fnv64_u32(h_all, (uint32_t)gen_toks[i]);
    }

    printf("microgpt scale=%d steps=%d vocab=%d embd=%d heads=%d block=%d mlp=%d params=%d\n",
           scale, steps, VOCAB_SIZE, N_EMBD, N_HEAD, BLOCK_SIZE, MLP_DIM, N_PARAMS);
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
    return 0;
}
