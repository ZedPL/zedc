/*
 * Micro GPT Transformer Training Benchmark (C99 Reference).
 *
 * Architecture: 1-layer Pre-LN Causal Multi-Head Self-Attention Transformer
 *   - Vocabulary: 32 tokens, sequence length: 16, d_model: 32, n_head: 4 (head_dim=8), mlp_dim: 64
 *   - Parameters: 11,072 (W_te, W_pe, LN1, W_q/W_k/W_v/W_o, LN2, MLP FC1/FC2+SiLU, LN_f, LM head)
 *   - Training: scale * 16 steps of forward pass, cross-entropy loss, full analytical backprop,
 *     and decoupled AdamW weight update (lr=0.005, beta1=0.9, beta2=0.999, eps=1e-8, wd=0.01)
 *   - Math parity: deterministic Pade exp_approx & log_approx (ZERO libm exp/log/pow; sqrt only)
 */


#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    VOCAB = 32,
    SEQ = 16,
    N_SEQS = 8,
    D_MODEL = 32,
    N_HEAD = 4,
    HEAD_DIM = 8,
    MLP_DIM = 64,

    P_WTE = 0,
    P_WPE = 1024,
    P_LN1_G = 1536,
    P_LN1_B = 1568,
    P_WQ = 1600,
    P_WK = 2624,
    P_WV = 3648,
    P_WO = 4672,
    P_LN2_G = 5696,
    P_LN2_B = 5728,
    P_FC1_W = 5760,
    P_FC1_B = 7808,
    P_FC2_W = 7872,
    P_FC2_B = 9920,
    P_LNF_G = 9952,
    P_LNF_B = 9984,
    P_WLM = 10016,
    P_BLM = 11040,
    N_PARAMS = 11072
};

static const double LN_EPS = 1.0e-5;
static const double ADAM_LR = 0.005;
static const double ADAM_B1 = 0.9;
static const double ADAM_B2 = 0.999;
static const double ADAM_EPS = 1.0e-8;
static const double ADAM_WD = 0.01;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} H64;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double exp_approx(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
        - (double)k * 1.9082149292705877e-10;
    double r2 = r * r;
    double ev = 1.0 + r2 * (1.0 / 9.0 + r2 * (1.0 / 1008.0));
    double od = r * (0.5 + r2 * (1.0 / 72.0 + r2 * (1.0 / 30240.0)));
    int64_t e = k >= 0 ? k : -k;
    double b = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1) != 0) {
            acc = acc * b;
        }
        e >>= 1;
        b = b * b;
    }
    return (ev + od) / (ev - od) * acc;
}

static double log_approx(double x) {
    if (x <= 0.0) {
        return -1.0e30;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 1.4142135623730951 || m < 0.7071067811865476) {
        if (m >= 1.4142135623730951) {
            m = m * 0.5;
            e += 1;
        } else {
            m = m * 2.0;
            e -= 1;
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

static H64 fnv_init(void) {
    H64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static H64 fnv_u32(H64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t xlo = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255U));
        uint64_t plo = xlo * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32))
            & 4294967295ULL;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(plo & 4294967295ULL);
    }
    return h;
}

static H64 fnv_f64(H64 h, double x) {
    uint32_t whi = 0;
    uint32_t wlo = 0;
    if (x != 0.0) {
        double m = x < 0.0 ? -x : x;
        int64_t e = 1023;
        while ((m >= 2.0 && e < 2046) || (m > 0.0 && m < 1.0 && e > 0)) {
            if (m >= 2.0) {
                m = m * 0.5;
                e += 1;
            } else {
                m = m * 2.0;
                e -= 1;
            }
        }
        double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
        uint32_t mhi = (uint32_t)((int64_t)t & 1048575LL);
        uint32_t sb = x < 0.0 ? 2147483648U : 0U;
        whi = sb + (uint32_t)(e * 1048576LL) + mhi;
        wlo = (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0) & 4294967295LL);
    }
    return fnv_u32(fnv_u32(h, wlo), whi);
}

static int is_decay_param(int i) {
    return (i < P_LN1_G)
        || (i >= P_WQ && i < P_LN2_G)
        || (i >= P_FC1_W && i < P_FC1_B)
        || (i >= P_FC2_W && i < P_FC2_B)
        || (i >= P_WLM && i < P_BLM);
}

static void init_params(double *p) {
    int64_t s = 133742LL;
    for (int i = 0; i < N_PARAMS; i++) {
        if (is_decay_param(i)) {
            s = lcg_next(s);
            p[i] = ((double)(s % 20001LL) * (1.0 / 10000.0) - 1.0) * 0.08;
        } else if ((i >= P_LN1_G && i < P_LN1_B)
                   || (i >= P_LN2_G && i < P_LN2_B)
                   || (i >= P_LNF_G && i < P_LNF_B)) {
            p[i] = 1.0;
        } else {
            p[i] = 0.0;
        }
    }
}

static void init_dataset(int *seqs) {
    int64_t s = 987654321LL;
    for (int b = 0; b < N_SEQS; b++) {
        int cur = (b * 3 + 1) % VOCAB;
        seqs[b * (SEQ + 1)] = cur;
        for (int t = 1; t <= SEQ; t++) {
            s = lcg_next(s);
            int step = ((cur % 4) + 1) * 2 + (b % 3);
            int jitter = (int)(s % 3LL) == 0 ? 1 : 0;
            cur = (cur + step + jitter) % VOCAB;
            seqs[b * (SEQ + 1) + t] = cur;
        }
    }
}

static void layernorm_fwd(
    const double *x,
    const double *g,
    const double *b,
    double *xhat,
    double *rstd,
    double *y
) {
    for (int t = 0; t < SEQ; t++) {
        int off = t * D_MODEL;
        double sum = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            sum += x[off + d];
        }
        double mean = sum * (1.0 / (double)D_MODEL);
        double vs = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double diff = x[off + d] - mean;
            vs += diff * diff;
        }
        double rs = 1.0 / sqrt(vs * (1.0 / (double)D_MODEL) + LN_EPS);
        rstd[t] = rs;
        for (int d = 0; d < D_MODEL; d++) {
            double xh = (x[off + d] - mean) * rs;
            xhat[off + d] = xh;
            y[off + d] = xh * g[d] + b[d];
        }
    }
}

static void layernorm_bwd(
    const double *dy,
    const double *xhat,
    const double *rstd,
    const double *g,
    double *dg,
    double *db,
    double *dx
) {
    for (int t = 0; t < SEQ; t++) {
        int off = t * D_MODEL;
        double s1 = 0.0;
        double s2 = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double g_dy = dy[off + d];
            double xh = xhat[off + d];
            dg[d] += g_dy * xh;
            db[d] += g_dy;
            double dxh = g_dy * g[d];
            s1 += dxh;
            s2 += dxh * xh;
        }
        double coef = rstd[t] * (1.0 / (double)D_MODEL);
        for (int d = 0; d < D_MODEL; d++) {
            double dxh = dy[off + d] * g[d];
            dx[off + d] += coef * ((double)D_MODEL * dxh - s1 - xhat[off + d] * s2);
        }
    }
}

static void linear_fwd(
    const double *x,
    const double *w,
    const double *b,
    int in_d,
    int out_d,
    double *y
) {
    for (int t = 0; t < SEQ; t++) {
        int xoff = t * in_d;
        int yoff = t * out_d;
        for (int o = 0; o < out_d; o++) {
            int woff = o * in_d;
            double acc = b != NULL ? b[o] : 0.0;
            for (int i = 0; i < in_d; i++) {
                acc += w[woff + i] * x[xoff + i];
            }
            y[yoff + o] = acc;
        }
    }
}

static void linear_bwd(
    const double *x,
    const double *w,
    const double *dy,
    int in_d,
    int out_d,
    double *dw,
    double *db,
    double *dx
) {
    for (int t = 0; t < SEQ; t++) {
        int xoff = t * in_d;
        int yoff = t * out_d;
        for (int o = 0; o < out_d; o++) {
            double g_dy = dy[yoff + o];
            if (db != NULL) {
                db[o] += g_dy;
            }
            int woff = o * in_d;
            for (int i = 0; i < in_d; i++) {
                dw[woff + i] += g_dy * x[xoff + i];
                dx[xoff + i] += g_dy * w[woff + i];
            }
        }
    }
}

typedef struct {
    double x0[SEQ * D_MODEL];
    double xh1[SEQ * D_MODEL];
    double rs1[SEQ];
    double xn1[SEQ * D_MODEL];
    double q[SEQ * D_MODEL];
    double k[SEQ * D_MODEL];
    double v[SEQ * D_MODEL];
    double attn_p[N_HEAD * SEQ * SEQ];
    double ctx[SEQ * D_MODEL];
    double attn_o[SEQ * D_MODEL];
    double x1[SEQ * D_MODEL];
    double xh2[SEQ * D_MODEL];
    double rs2[SEQ];
    double xn2[SEQ * D_MODEL];
    double h_pre[SEQ * MLP_DIM];
    double h_sig[SEQ * MLP_DIM];
    double h_act[SEQ * MLP_DIM];
    double mlp_o[SEQ * D_MODEL];
    double x2[SEQ * D_MODEL];
    double xhf[SEQ * D_MODEL];
    double rsf[SEQ];
    double xnf[SEQ * D_MODEL];
    double logits[SEQ * VOCAB];
    double probs[SEQ * VOCAB];

    double dlogits[SEQ * VOCAB];
    double dxnf[SEQ * D_MODEL];
    double dx2[SEQ * D_MODEL];
    double dh_act[SEQ * MLP_DIM];
    double dh_pre[SEQ * MLP_DIM];
    double dxn2[SEQ * D_MODEL];
    double dx1[SEQ * D_MODEL];
    double dctx[SEQ * D_MODEL];
    double dq[SEQ * D_MODEL];
    double dk[SEQ * D_MODEL];
    double dv[SEQ * D_MODEL];
    double dxn1[SEQ * D_MODEL];
    double dx0[SEQ * D_MODEL];
    double scr[SEQ];
} Workspace;

static double forward_and_backward(
    const double *p,
    const int *seq,
    Workspace *w,
    double *g
) {
    const double inv_sqrt_hd = 1.0 / sqrt((double)HEAD_DIM);
    memset(g, 0, sizeof(double) * N_PARAMS);

    /* 1. Token + positional embeddings */
    for (int t = 0; t < SEQ; t++) {
        int tok = seq[t];
        for (int d = 0; d < D_MODEL; d++) {
            w->x0[t * D_MODEL + d] = p[P_WTE + tok * D_MODEL + d] + p[P_WPE + t * D_MODEL + d];
        }
    }

    /* 2. Pre-LN1 + QKV projections */
    layernorm_fwd(w->x0, &p[P_LN1_G], &p[P_LN1_B], w->xh1, w->rs1, w->xn1);
    linear_fwd(w->xn1, &p[P_WQ], NULL, D_MODEL, D_MODEL, w->q);
    linear_fwd(w->xn1, &p[P_WK], NULL, D_MODEL, D_MODEL, w->k);
    linear_fwd(w->xn1, &p[P_WV], NULL, D_MODEL, D_MODEL, w->v);

    /* 3. Causal multi-head self-attention */
    memset(w->attn_p, 0, sizeof(w->attn_p));
    for (int h = 0; h < N_HEAD; h++) {
        int hbase = h * HEAD_DIM;
        for (int t = 0; t < SEQ; t++) {
            double mx = -1.0e30;
            for (int s = 0; s <= t; s++) {
                double dot = 0.0;
                for (int j = 0; j < HEAD_DIM; j++) {
                    dot += w->q[t * D_MODEL + hbase + j] * w->k[s * D_MODEL + hbase + j];
                }
                double sc = dot * inv_sqrt_hd;
                w->scr[s] = sc;
                if (sc > mx) {
                    mx = sc;
                }
            }
            double se = 0.0;
            int poff = (h * SEQ + t) * SEQ;
            for (int s = 0; s <= t; s++) {
                double ev = exp_approx(w->scr[s] - mx);
                w->attn_p[poff + s] = ev;
                se += ev;
            }
            double inv_se = 1.0 / se;
            for (int s = 0; s <= t; s++) {
                w->attn_p[poff + s] *= inv_se;
            }
            for (int j = 0; j < HEAD_DIM; j++) {
                double acc = 0.0;
                for (int s = 0; s <= t; s++) {
                    acc += w->attn_p[poff + s] * w->v[s * D_MODEL + hbase + j];
                }
                w->ctx[t * D_MODEL + hbase + j] = acc;
            }
        }
    }

    /* 4. Attention output projection + residual */
    linear_fwd(w->ctx, &p[P_WO], NULL, D_MODEL, D_MODEL, w->attn_o);
    for (int i = 0; i < SEQ * D_MODEL; i++) {
        w->x1[i] = w->x0[i] + w->attn_o[i];
    }

    /* 5. Pre-LN2 + MLP (FC1 -> SiLU -> FC2) + residual */
    layernorm_fwd(w->x1, &p[P_LN2_G], &p[P_LN2_B], w->xh2, w->rs2, w->xn2);
    linear_fwd(w->xn2, &p[P_FC1_W], &p[P_FC1_B], D_MODEL, MLP_DIM, w->h_pre);
    for (int i = 0; i < SEQ * MLP_DIM; i++) {
        double x = w->h_pre[i];
        double sig = 1.0 / (1.0 + exp_approx(-x));
        w->h_sig[i] = sig;
        w->h_act[i] = x * sig;
    }
    linear_fwd(w->h_act, &p[P_FC2_W], &p[P_FC2_B], MLP_DIM, D_MODEL, w->mlp_o);
    for (int i = 0; i < SEQ * D_MODEL; i++) {
        w->x2[i] = w->x1[i] + w->mlp_o[i];
    }

    /* 6. Final LayerNorm + LM Head + Softmax Cross-Entropy */
    layernorm_fwd(w->x2, &p[P_LNF_G], &p[P_LNF_B], w->xhf, w->rsf, w->xnf);
    linear_fwd(w->xnf, &p[P_WLM], &p[P_BLM], D_MODEL, VOCAB, w->logits);

    double total_loss = 0.0;
    double inv_seq = 1.0 / (double)SEQ;
    for (int t = 0; t < SEQ; t++) {
        int off = t * VOCAB;
        int tgt = seq[t + 1];
        double mx = w->logits[off];
        for (int v = 1; v < VOCAB; v++) {
            if (w->logits[off + v] > mx) {
                mx = w->logits[off + v];
            }
        }
        double se = 0.0;
        for (int v = 0; v < VOCAB; v++) {
            double ev = exp_approx(w->logits[off + v] - mx);
            w->probs[off + v] = ev;
            se += ev;
        }
        double inv_se = 1.0 / se;
        for (int v = 0; v < VOCAB; v++) {
            double pr = w->probs[off + v] * inv_se;
            w->probs[off + v] = pr;
            w->dlogits[off + v] = (pr - (v == tgt ? 1.0 : 0.0)) * inv_seq;
        }
        total_loss -= log_approx(w->probs[off + tgt]);
    }
    double loss = total_loss * inv_seq;

    /* 7. Backward: LM Head & Final LN */
    memset(w->dxnf, 0, sizeof(w->dxnf));
    linear_bwd(w->xnf, &p[P_WLM], w->dlogits, D_MODEL, VOCAB, &g[P_WLM], &g[P_BLM], w->dxnf);
    memset(w->dx2, 0, sizeof(w->dx2));
    layernorm_bwd(w->dxnf, w->xhf, w->rsf, &p[P_LNF_G], &g[P_LNF_G], &g[P_LNF_B], w->dx2);

    /* 8. Backward: MLP + residual + LN2 */
    memcpy(w->dx1, w->dx2, sizeof(w->dx1));
    memset(w->dh_act, 0, sizeof(w->dh_act));
    linear_bwd(w->h_act, &p[P_FC2_W], w->dx2, MLP_DIM, D_MODEL, &g[P_FC2_W], &g[P_FC2_B], w->dh_act);
    for (int i = 0; i < SEQ * MLP_DIM; i++) {
        double sig = w->h_sig[i];
        double dsilu = sig * (1.0 + w->h_pre[i] * (1.0 - sig));
        w->dh_pre[i] = w->dh_act[i] * dsilu;
    }
    memset(w->dxn2, 0, sizeof(w->dxn2));
    linear_bwd(w->xn2, &p[P_FC1_W], w->dh_pre, D_MODEL, MLP_DIM, &g[P_FC1_W], &g[P_FC1_B], w->dxn2);
    layernorm_bwd(w->dxn2, w->xh2, w->rs2, &p[P_LN2_G], &g[P_LN2_G], &g[P_LN2_B], w->dx1);

    /* 9. Backward: Attention output proj + residual + Causal MHA */
    memcpy(w->dx0, w->dx1, sizeof(w->dx0));
    memset(w->dctx, 0, sizeof(w->dctx));
    linear_bwd(w->ctx, &p[P_WO], w->dx1, D_MODEL, D_MODEL, &g[P_WO], NULL, w->dctx);

    memset(w->dq, 0, sizeof(w->dq));
    memset(w->dk, 0, sizeof(w->dk));
    memset(w->dv, 0, sizeof(w->dv));
    for (int h = 0; h < N_HEAD; h++) {
        int hbase = h * HEAD_DIM;
        for (int t = 0; t < SEQ; t++) {
            int poff = (h * SEQ + t) * SEQ;
            double dot_p_dp = 0.0;
            for (int s = 0; s <= t; s++) {
                double dp = 0.0;
                double p_ts = w->attn_p[poff + s];
                for (int j = 0; j < HEAD_DIM; j++) {
                    double dc = w->dctx[t * D_MODEL + hbase + j];
                    dp += dc * w->v[s * D_MODEL + hbase + j];
                    w->dv[s * D_MODEL + hbase + j] += p_ts * dc;
                }
                w->scr[s] = dp;
                dot_p_dp += p_ts * dp;
            }
            for (int s = 0; s <= t; s++) {
                double ds = w->attn_p[poff + s] * (w->scr[s] - dot_p_dp) * inv_sqrt_hd;
                for (int j = 0; j < HEAD_DIM; j++) {
                    w->dq[t * D_MODEL + hbase + j] += ds * w->k[s * D_MODEL + hbase + j];
                    w->dk[s * D_MODEL + hbase + j] += ds * w->q[t * D_MODEL + hbase + j];
                }
            }
        }
    }

    /* 10. Backward: QKV projections + LN1 + Embeddings */
    memset(w->dxn1, 0, sizeof(w->dxn1));
    linear_bwd(w->xn1, &p[P_WQ], w->dq, D_MODEL, D_MODEL, &g[P_WQ], NULL, w->dxn1);
    linear_bwd(w->xn1, &p[P_WK], w->dk, D_MODEL, D_MODEL, &g[P_WK], NULL, w->dxn1);
    linear_bwd(w->xn1, &p[P_WV], w->dv, D_MODEL, D_MODEL, &g[P_WV], NULL, w->dxn1);
    layernorm_bwd(w->dxn1, w->xh1, w->rs1, &p[P_LN1_G], &g[P_LN1_G], &g[P_LN1_B], w->dx0);

    for (int t = 0; t < SEQ; t++) {
        int tok = seq[t];
        for (int d = 0; d < D_MODEL; d++) {
            double gd = w->dx0[t * D_MODEL + d];
            g[P_WTE + tok * D_MODEL + d] += gd;
            g[P_WPE + t * D_MODEL + d] += gd;
        }
    }

    return loss;
}

static void adamw_step(
    double *p,
    double *m,
    double *v,
    const double *g,
    double b1_pow,
    double b2_pow
) {
    double inv_b1 = 1.0 / (1.0 - b1_pow);
    double inv_b2 = 1.0 / (1.0 - b2_pow);
    double decay = 1.0 - ADAM_LR * ADAM_WD;
    for (int i = 0; i < N_PARAMS; i++) {
        double gi = g[i];
        double mi = ADAM_B1 * m[i] + (1.0 - ADAM_B1) * gi;
        double vi = ADAM_B2 * v[i] + (1.0 - ADAM_B2) * gi * gi;
        m[i] = mi;
        v[i] = vi;
        double mhat = mi * inv_b1;
        double vhat = vi * inv_b2;
        double base = is_decay_param(i) ? (p[i] * decay) : p[i];
        p[i] = base - ADAM_LR * mhat / (sqrt(vhat) + ADAM_EPS);
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc >= 1000000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * 16;

    double *p = (double *)calloc(N_PARAMS, sizeof(double));
    double *m = (double *)calloc(N_PARAMS, sizeof(double));
    double *v = (double *)calloc(N_PARAMS, sizeof(double));
    double *g = (double *)calloc(N_PARAMS, sizeof(double));
    Workspace *w = (Workspace *)calloc(1, sizeof(Workspace));
    int seqs[N_SEQS * (SEQ + 1)];

    init_params(p);
    init_dataset(seqs);

    double b1_pow = 1.0;
    double b2_pow = 1.0;
    double init_loss = 0.0;
    double final_loss = 0.0;

    for (int step = 0; step < steps; step++) {
        int b = step % N_SEQS;
        double loss = forward_and_backward(p, &seqs[b * (SEQ + 1)], w, g);
        if (step == 0) {
            init_loss = loss;
        }
        final_loss = loss;
        b1_pow *= ADAM_B1;
        b2_pow *= ADAM_B2;
        adamw_step(p, m, v, g, b1_pow, b2_pow);
    }

    double p_l2s = 0.0;
    double g_l2s = 0.0;
    H64 hp = fnv_init();
    H64 hg = fnv_init();
    for (int i = 0; i < N_PARAMS; i++) {
        p_l2s += p[i] * p[i];
        g_l2s += g[i] * g[i];
        hp = fnv_f64(hp, p[i]);
        hg = fnv_f64(hg, g[i]);
    }
    double p_l2 = sqrt(p_l2s);
    double g_l2 = sqrt(g_l2s);

    H64 hall = fnv_init();
    hall = fnv_u32(hall, hp.lo);
    hall = fnv_u32(hall, hp.hi);
    hall = fnv_u32(hall, hg.lo);
    hall = fnv_u32(hall, hg.hi);
    hall = fnv_f64(hall, init_loss);
    hall = fnv_f64(hall, final_loss);
    hall = fnv_f64(hall, p_l2);
    hall = fnv_f64(hall, g_l2);

    printf("nn_gpt_micro_train scale=%d steps=%d vocab=%d seq=%d d_model=%d heads=%d mlp=%d params=%d\n",
           scale, steps, VOCAB, SEQ, D_MODEL, N_HEAD, MLP_DIM, N_PARAMS);
    printf("loss init_e6=%lld final_e6=%lld param_l2_e6=%lld grad_l2_e6=%lld\n",
           (long long)round_i64(init_loss * 1.0e6),
           (long long)round_i64(final_loss * 1.0e6),
           (long long)round_i64(p_l2 * 1.0e6),
           (long long)round_i64(g_l2 * 1.0e6));
    printf("checksum params_fnv64=%08x%08x grads_fnv64=%08x%08x all_fnv64=%08x%08x\n",
           hp.hi, hp.lo, hg.hi, hg.lo, hall.hi, hall.lo);

    free(p);
    free(m);
    free(v);
    free(g);
    free(w);
    return 0;
}
