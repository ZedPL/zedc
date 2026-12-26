/*
 * microGPT Transformer Forward + Reverse-Mode Backprop + AdamW Training Loop (C99 Reference).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - Decoder-only microGPT: V=32, T=16, D=32, H=4 (head_dim=8), M=64 (SwiGLU), 1 layer
 *   - Token + positional embeddings, Pre-RMSNorm, Multi-Head Causal Self-Attention,
 *     SwiGLU MLP, Final RMSNorm, LM Head, Cross-Entropy loss
 *   - Full reverse-mode backpropagation + AdamW decoupled weight decay
 *   - Total parameters: 12,896 f64 values in a flat parameter buffer
 *   - Batch size: BATCH=8 sequences per step; steps = 20 * scale (scale=1 -> 20, scale=4 -> 80)
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-ffp-contract=off) with bit-exact Zed parity
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    V_SIZE = 32,
    T_LEN = 16,
    D_MODEL = 32,
    N_HEADS = 4,
    HEAD_DIM = 8,
    M_HIDDEN = 64,
    BATCH_SIZE = 8,
    BASE_STEPS = 20,

    OFF_WTE = 0,
    OFF_WPE = 1024,
    OFF_RMS1 = 1536,
    OFF_WQ = 1568,
    OFF_WK = 2592,
    OFF_WV = 3616,
    OFF_WO = 4640,
    OFF_RMS2 = 5664,
    OFF_WGATE = 5696,
    OFF_WUP = 7744,
    OFF_WDOWN = 9792,
    OFF_RMSF = 11840,
    OFF_LMHEAD = 11872,
    N_PARAMS = 12896
};

static const double RMS_EPS = 1.0e-5;
static const double INV_SQRT_HD = 0.35355339059327373;
static const double INV_BT = 1.0 / (double)(BATCH_SIZE * T_LEN);
static const double LR = 0.005;
static const double BETA1 = 0.9;
static const double BETA2 = 0.999;
static const double ADAM_EPS = 1.0e-8;
static const double WD = 0.01;
static const int64_t INIT_SEED = 133742;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double fast_exp(double x) {
    if (x < -300.0) return 0.0;
    if (x > 300.0) return 1.0e130;
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
        + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1) != 0) acc = acc * base;
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) base = base * base;
    }
    return p * acc;
}

static double fast_log(double x) {
    if (x <= 0.0) return -100.0;
    double m = x;
    int64_t k = 0;
    while (m >= 1.4142135623730951) {
        m = m * 0.5;
        k += 1;
    }
    while (m < 0.7071067811865476) {
        m = m * 2.0;
        k -= 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double poly = 1.0
        + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * (1.0 / 9.0 + u2 * (1.0 / 11.0)))));
    return 2.0 * u * poly + (double)k * 0.6931471805599453;
}

static double fast_sqrt(double x) {
    if (x <= 0.0) return 0.0;
    double m = x;
    double sc = 1.0;
    while (m >= 2.0) {
        m = m * 0.25;
        sc = sc * 2.0;
    }
    while (m < 0.5) {
        m = m * 4.0;
        sc = sc * 0.5;
    }
    double cur = 0.5 * (m + 1.0);
    for (int i = 0; i < 6; i++) {
        cur = 0.5 * (cur + m / cur);
    }
    return cur * sc;
}

static void f64_bits_hl(double x, uint32_t *whi_out, uint32_t *wlo_out) {
    if (x == 0.0) {
        *whi_out = 0;
        *wlo_out = 0;
        return;
    }
    double ax = fabs_d(x);
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? ax * 1024.0 : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e += 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e -= 1;
    }
    double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
    int64_t mhi = ((int64_t)t) & 1048575LL;
    uint32_t whi = (uint32_t)((x < 0.0 ? 2147483648LL : 0LL) + e * 1048576LL + mhi);
    uint32_t wlo = (uint32_t)(((int64_t)((t - (double)mhi) * 4294967296.0)) & 4294967295LL);
    *whi_out = whi;
    *wlo_out = wlo;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(h.hi ^ whi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32))
        & 4294967295ULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static Hash64 fnv64_f64(Hash64 h, double x) {
    uint32_t whi = 0, wlo = 0;
    f64_bits_hl(x, &whi, &wlo);
    return fnv64_mix(h, whi, wlo);
}

static Hash64 fnv64_slice(Hash64 h, const double *a, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_f64(h, a[i]);
    }
    return h;
}

typedef struct {
    double params[N_PARAMS];
    double grads[N_PARAMS];
    double m_buf[N_PARAMS];
    double v_buf[N_PARAMS];

    int tok[T_LEN];
    int tgt[T_LEN];

    double x0[T_LEN * D_MODEL];
    double xn1[T_LEN * D_MODEL];
    double rstd1[T_LEN];
    double q[T_LEN * D_MODEL];
    double k[T_LEN * D_MODEL];
    double v[T_LEN * D_MODEL];
    double probs[N_HEADS * T_LEN * T_LEN];
    double att[T_LEN * D_MODEL];
    double x1[T_LEN * D_MODEL];
    double xn2[T_LEN * D_MODEL];
    double rstd2[T_LEN];
    double g_pre[T_LEN * M_HIDDEN];
    double u_pre[T_LEN * M_HIDDEN];
    double mlp_h[T_LEN * M_HIDDEN];
    double x2[T_LEN * D_MODEL];
    double xf[T_LEN * D_MODEL];
    double rstdf[T_LEN];
    double logits[T_LEN * V_SIZE];

    double dlogits[T_LEN * V_SIZE];
    double d_td0[T_LEN * D_MODEL];
    double d_td1[T_LEN * D_MODEL];
    double dq[T_LEN * D_MODEL];
    double dk[T_LEN * D_MODEL];
    double dv[T_LEN * D_MODEL];
    double d_tm0[T_LEN * M_HIDDEN];
    double d_tm1[T_LEN * M_HIDDEN];
    double dp[T_LEN];

    int64_t seed;
    double b1_pow;
    double b2_pow;
    double first_loss;
    double final_loss;
    Hash64 hh;
} ModelState;

static int64_t init_mat(double *params, int off, int len, int64_t seed, double scale) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        params[off + i] = u * scale;
    }
    return s;
}

static void init_ones(double *params, int off, int len) {
    for (int i = 0; i < len; i++) {
        params[off + i] = 1.0;
    }
}

static void zero_buf(double *buf, int len) {
    for (int i = 0; i < len; i++) {
        buf[i] = 0.0;
    }
}

static void gen_seq(int *tok, int *tgt, int64_t *seed_io) {
    int64_t s = lcg_next(*seed_io);
    int pat = (int)((s >> 16) & 3LL);
    int cur = (int)((s >> 8) & (V_SIZE - 1));
    for (int t = 0; t < T_LEN; t++) {
        tok[t] = cur;
        s = lcg_next(s);
        int noise = ((s & 15LL) == 0) ? 1 : 0;
        int nxt = (cur + pat + 1 + ((t + pat) % 3) + noise) % V_SIZE;
        tgt[t] = nxt;
        cur = nxt;
    }
    *seed_io = s;
}

static void rmsnorm_fwd(
    const double *x, const double *params, int g_off, double *y, double *rstd
) {
    for (int t = 0; t < T_LEN; t++) {
        int base = t * D_MODEL;
        double ss = 0.0;
        for (int c = 0; c < D_MODEL; c++) {
            double xv = x[base + c];
            ss = ss + xv * xv;
        }
        double rs = 1.0 / fast_sqrt(ss * (1.0 / (double)D_MODEL) + RMS_EPS);
        rstd[t] = rs;
        for (int c = 0; c < D_MODEL; c++) {
            y[base + c] = x[base + c] * rs * params[g_off + c];
        }
    }
}

static void rmsnorm_bwd(
    const double *dy, const double *x, const double *rstd,
    const double *params, int g_off, double *dx, double *grads
) {
    for (int t = 0; t < T_LEN; t++) {
        int base = t * D_MODEL;
        double rs = rstd[t];
        double dot = 0.0;
        for (int c = 0; c < D_MODEL; c++) {
            dot = dot + dy[base + c] * params[g_off + c] * x[base + c];
        }
        double coeff = rs * rs * rs * (1.0 / (double)D_MODEL) * dot;
        for (int c = 0; c < D_MODEL; c++) {
            double dyc = dy[base + c];
            double xc = x[base + c];
            grads[g_off + c] = grads[g_off + c] + dyc * xc * rs;
            dx[base + c] = dx[base + c] + dyc * params[g_off + c] * rs - xc * coeff;
        }
    }
}

static void linear_fwd(
    const double *x, const double *params, int w_off, double *y, int in_d, int out_d
) {
    for (int t = 0; t < T_LEN; t++) {
        int xbase = t * in_d;
        int ybase = t * out_d;
        for (int o = 0; o < out_d; o++) {
            double acc = 0.0;
            for (int i = 0; i < in_d; i++) {
                acc = acc + x[xbase + i] * params[w_off + i * out_d + o];
            }
            y[ybase + o] = acc;
        }
    }
}

static void linear_bwd(
    const double *dy, const double *x, const double *params, int w_off,
    double *dx, double *grads, int in_d, int out_d
) {
    for (int t = 0; t < T_LEN; t++) {
        int xbase = t * in_d;
        int ybase = t * out_d;
        for (int i = 0; i < in_d; i++) {
            double xi = x[xbase + i];
            double acc = dx[xbase + i];
            int wrow = w_off + i * out_d;
            for (int o = 0; o < out_d; o++) {
                double dyo = dy[ybase + o];
                acc = acc + dyo * params[wrow + o];
                grads[wrow + o] = grads[wrow + o] + xi * dyo;
            }
            dx[xbase + i] = acc;
        }
    }
}

static void attn_fwd(
    const double *q, const double *k, const double *v, double *probs, double *att
) {
    for (int h = 0; h < N_HEADS; h++) {
        int hoff = h * HEAD_DIM;
        for (int t = 0; t < T_LEN; t++) {
            int pbase = (h * T_LEN + t) * T_LEN;
            double mx = -1.0e30;
            for (int s = 0; s <= t; s++) {
                double dot = 0.0;
                for (int j = 0; j < HEAD_DIM; j++) {
                    dot = dot + q[t * D_MODEL + hoff + j] * k[s * D_MODEL + hoff + j];
                }
                double sc = dot * INV_SQRT_HD;
                probs[pbase + s] = sc;
                if (sc > mx) mx = sc;
            }
            double sum_e = 0.0;
            for (int s = 0; s <= t; s++) {
                double e = fast_exp(probs[pbase + s] - mx);
                probs[pbase + s] = e;
                sum_e = sum_e + e;
            }
            double inv_s = 1.0 / sum_e;
            for (int s = 0; s <= t; s++) {
                probs[pbase + s] = probs[pbase + s] * inv_s;
            }
            for (int s = t + 1; s < T_LEN; s++) {
                probs[pbase + s] = 0.0;
            }
            for (int j = 0; j < HEAD_DIM; j++) {
                double acc = 0.0;
                for (int s = 0; s <= t; s++) {
                    acc = acc + probs[pbase + s] * v[s * D_MODEL + hoff + j];
                }
                att[t * D_MODEL + hoff + j] = acc;
            }
        }
    }
}

static void attn_bwd(
    const double *datt, const double *q, const double *k, const double *v,
    const double *probs, double *dq, double *dk, double *dv, double *dp
) {
    zero_buf(dq, T_LEN * D_MODEL);
    zero_buf(dk, T_LEN * D_MODEL);
    zero_buf(dv, T_LEN * D_MODEL);
    for (int h = 0; h < N_HEADS; h++) {
        int hoff = h * HEAD_DIM;
        for (int t = 0; t < T_LEN; t++) {
            int pbase = (h * T_LEN + t) * T_LEN;
            double dot_p = 0.0;
            for (int s = 0; s <= t; s++) {
                double ps = probs[pbase + s];
                double d_acc = 0.0;
                for (int j = 0; j < HEAD_DIM; j++) {
                    double da = datt[t * D_MODEL + hoff + j];
                    d_acc = d_acc + da * v[s * D_MODEL + hoff + j];
                    dv[s * D_MODEL + hoff + j] = dv[s * D_MODEL + hoff + j] + ps * da;
                }
                dp[s] = d_acc;
                dot_p = dot_p + ps * d_acc;
            }
            for (int s = 0; s <= t; s++) {
                double dsc = probs[pbase + s] * (dp[s] - dot_p) * INV_SQRT_HD;
                for (int j = 0; j < HEAD_DIM; j++) {
                    dq[t * D_MODEL + hoff + j] =
                        dq[t * D_MODEL + hoff + j] + dsc * k[s * D_MODEL + hoff + j];
                    dk[s * D_MODEL + hoff + j] =
                        dk[s * D_MODEL + hoff + j] + dsc * q[t * D_MODEL + hoff + j];
                }
            }
        }
    }
}

static double fwd_bwd_seq(ModelState *st) {
    /* 1. Token + Positional Embeddings */
    for (int t = 0; t < T_LEN; t++) {
        int tk = st->tok[t];
        for (int c = 0; c < D_MODEL; c++) {
            st->x0[t * D_MODEL + c] =
                st->params[OFF_WTE + tk * D_MODEL + c] + st->params[OFF_WPE + t * D_MODEL + c];
        }
    }

    /* 2. Attention Block Forward */
    rmsnorm_fwd(st->x0, st->params, OFF_RMS1, st->xn1, st->rstd1);
    linear_fwd(st->xn1, st->params, OFF_WQ, st->q, D_MODEL, D_MODEL);
    linear_fwd(st->xn1, st->params, OFF_WK, st->k, D_MODEL, D_MODEL);
    linear_fwd(st->xn1, st->params, OFF_WV, st->v, D_MODEL, D_MODEL);
    attn_fwd(st->q, st->k, st->v, st->probs, st->att);
    linear_fwd(st->att, st->params, OFF_WO, st->x1, D_MODEL, D_MODEL);
    for (int i = 0; i < T_LEN * D_MODEL; i++) {
        st->x1[i] = st->x0[i] + st->x1[i];
    }

    /* 3. SwiGLU MLP Block Forward */
    rmsnorm_fwd(st->x1, st->params, OFF_RMS2, st->xn2, st->rstd2);
    linear_fwd(st->xn2, st->params, OFF_WGATE, st->g_pre, D_MODEL, M_HIDDEN);
    linear_fwd(st->xn2, st->params, OFF_WUP, st->u_pre, D_MODEL, M_HIDDEN);
    for (int i = 0; i < T_LEN * M_HIDDEN; i++) {
        double g = st->g_pre[i];
        double sig = 1.0 / (1.0 + fast_exp(0.0 - g));
        st->mlp_h[i] = (g * sig) * st->u_pre[i];
    }
    linear_fwd(st->mlp_h, st->params, OFF_WDOWN, st->x2, M_HIDDEN, D_MODEL);
    for (int i = 0; i < T_LEN * D_MODEL; i++) {
        st->x2[i] = st->x1[i] + st->x2[i];
    }

    /* 4. Final RMSNorm + LM Head + Cross-Entropy Loss */
    rmsnorm_fwd(st->x2, st->params, OFF_RMSF, st->xf, st->rstdf);
    linear_fwd(st->xf, st->params, OFF_LMHEAD, st->logits, D_MODEL, V_SIZE);
    double loss = 0.0;
    for (int t = 0; t < T_LEN; t++) {
        int base = t * V_SIZE;
        double mx = st->logits[base];
        for (int v = 1; v < V_SIZE; v++) {
            if (st->logits[base + v] > mx) mx = st->logits[base + v];
        }
        double sum_e = 0.0;
        for (int v = 0; v < V_SIZE; v++) {
            double e = fast_exp(st->logits[base + v] - mx);
            st->dlogits[base + v] = e;
            sum_e = sum_e + e;
        }
        double inv_s = 1.0 / sum_e;
        int tg = st->tgt[t];
        loss = loss + (mx + fast_log(sum_e) - st->logits[base + tg]) * INV_BT;
        for (int v = 0; v < V_SIZE; v++) {
            double pr = st->dlogits[base + v] * inv_s;
            st->dlogits[base + v] = (v == tg ? pr - 1.0 : pr) * INV_BT;
        }
    }

    /* 5. Reverse-Mode Backprop: LM Head + Final RMSNorm */
    zero_buf(st->d_td1, T_LEN * D_MODEL);
    linear_bwd(st->dlogits, st->xf, st->params, OFF_LMHEAD, st->d_td1, st->grads, D_MODEL, V_SIZE);
    zero_buf(st->d_td0, T_LEN * D_MODEL);
    rmsnorm_bwd(st->d_td1, st->x2, st->rstdf, st->params, OFF_RMSF, st->d_td0, st->grads);

    /* 6. Reverse-Mode Backprop: SwiGLU MLP + Residual */
    zero_buf(st->d_tm0, T_LEN * M_HIDDEN);
    linear_bwd(st->d_td0, st->mlp_h, st->params, OFF_WDOWN, st->d_tm0, st->grads, M_HIDDEN, D_MODEL);
    for (int i = 0; i < T_LEN * M_HIDDEN; i++) {
        double g = st->g_pre[i];
        double u = st->u_pre[i];
        double dh = st->d_tm0[i];
        double sig = 1.0 / (1.0 + fast_exp(0.0 - g));
        double silu = g * sig;
        double dsilu = sig * (1.0 + g * (1.0 - sig));
        st->d_tm0[i] = dh * u * dsilu;
        st->d_tm1[i] = dh * silu;
    }
    zero_buf(st->d_td1, T_LEN * D_MODEL);
    linear_bwd(st->d_tm0, st->xn2, st->params, OFF_WGATE, st->d_td1, st->grads, D_MODEL, M_HIDDEN);
    linear_bwd(st->d_tm1, st->xn2, st->params, OFF_WUP, st->d_td1, st->grads, D_MODEL, M_HIDDEN);
    rmsnorm_bwd(st->d_td1, st->x1, st->rstd2, st->params, OFF_RMS2, st->d_td0, st->grads);

    /* 7. Reverse-Mode Backprop: Causal Multi-Head Attention + Residual */
    zero_buf(st->d_td1, T_LEN * D_MODEL);
    linear_bwd(st->d_td0, st->att, st->params, OFF_WO, st->d_td1, st->grads, D_MODEL, D_MODEL);
    attn_bwd(st->d_td1, st->q, st->k, st->v, st->probs, st->dq, st->dk, st->dv, st->dp);
    zero_buf(st->d_td1, T_LEN * D_MODEL);
    linear_bwd(st->dq, st->xn1, st->params, OFF_WQ, st->d_td1, st->grads, D_MODEL, D_MODEL);
    linear_bwd(st->dk, st->xn1, st->params, OFF_WK, st->d_td1, st->grads, D_MODEL, D_MODEL);
    linear_bwd(st->dv, st->xn1, st->params, OFF_WV, st->d_td1, st->grads, D_MODEL, D_MODEL);
    rmsnorm_bwd(st->d_td1, st->x0, st->rstd1, st->params, OFF_RMS1, st->d_td0, st->grads);

    /* 8. Reverse-Mode Backprop: Embeddings */
    for (int t = 0; t < T_LEN; t++) {
        int tk = st->tok[t];
        for (int c = 0; c < D_MODEL; c++) {
            double gval = st->d_td0[t * D_MODEL + c];
            st->grads[OFF_WTE + tk * D_MODEL + c] = st->grads[OFF_WTE + tk * D_MODEL + c] + gval;
            st->grads[OFF_WPE + t * D_MODEL + c] = st->grads[OFF_WPE + t * D_MODEL + c] + gval;
        }
    }
    return loss;
}

static void run_train_step(ModelState *st, int step) {
    double step_loss = 0.0;
    for (int b = 0; b < BATCH_SIZE; b++) {
        gen_seq(st->tok, st->tgt, &st->seed);
        step_loss = step_loss + fwd_bwd_seq(st);
    }

    double nb1 = st->b1_pow * BETA1;
    double nb2 = st->b2_pow * BETA2;
    double inv_bc1 = 1.0 / (1.0 - nb1);
    double inv_bc2 = 1.0 / (1.0 - nb2);
    double decay = 1.0 - LR * WD;

    for (int i = 0; i < N_PARAMS; i++) {
        double g = st->grads[i];
        double nm = BETA1 * st->m_buf[i] + (1.0 - BETA1) * g;
        double nv = BETA2 * st->v_buf[i] + (1.0 - BETA2) * g * g;
        double mhat = nm * inv_bc1;
        double vhat = nv * inv_bc2;
        st->params[i] = st->params[i] * decay - LR * mhat / (fast_sqrt(vhat) + ADAM_EPS);
        st->m_buf[i] = nm;
        st->v_buf[i] = nv;
        st->grads[i] = 0.0;
    }

    st->b1_pow = nb1;
    st->b2_pow = nb2;
    if (step == 0) st->first_loss = step_loss;
    st->final_loss = step_loss;
    st->hh = fnv64_f64(st->hh, step_loss);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    int64_t acc = 0;
    int ok = (s[0] != '\0');
    for (int i = 0; s[i] != '\0' && ok; i++) {
        int d = (s[i] >= '0' && s[i] <= '9' && acc < 1000000);
        if (d) acc = acc * 10 + (s[i] - '0');
        ok = d;
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int steps = BASE_STEPS * scale;

    ModelState *st = (ModelState *)calloc(1, sizeof(ModelState));
    if (!st) return 1;

    int64_t s = INIT_SEED;
    s = init_mat(st->params, OFF_WTE, V_SIZE * D_MODEL, s, 0.125);
    s = init_mat(st->params, OFF_WPE, T_LEN * D_MODEL, s, 0.0625);
    init_ones(st->params, OFF_RMS1, D_MODEL);
    s = init_mat(st->params, OFF_WQ, D_MODEL * D_MODEL, s, 0.125);
    s = init_mat(st->params, OFF_WK, D_MODEL * D_MODEL, s, 0.125);
    s = init_mat(st->params, OFF_WV, D_MODEL * D_MODEL, s, 0.125);
    s = init_mat(st->params, OFF_WO, D_MODEL * D_MODEL, s, 0.125);
    init_ones(st->params, OFF_RMS2, D_MODEL);
    s = init_mat(st->params, OFF_WGATE, D_MODEL * M_HIDDEN, s, 0.125);
    s = init_mat(st->params, OFF_WUP, D_MODEL * M_HIDDEN, s, 0.125);
    s = init_mat(st->params, OFF_WDOWN, M_HIDDEN * D_MODEL, s, 0.125);
    init_ones(st->params, OFF_RMSF, D_MODEL);
    s = init_mat(st->params, OFF_LMHEAD, D_MODEL * V_SIZE, s, 0.125);

    st->seed = s;
    st->b1_pow = 1.0;
    st->b2_pow = 1.0;
    st->hh.hi = 3421674724U;
    st->hh.lo = 2216829733U;

    for (int step = 0; step < steps; step++) {
        run_train_step(st, step);
    }

    double l2s = 0.0;
    for (int i = 0; i < N_PARAMS; i++) {
        l2s = l2s + st->params[i] * st->params[i];
    }
    double l2 = fast_sqrt(l2s);

    Hash64 h1 = fnv64_slice(st->hh, st->params, N_PARAMS);
    Hash64 h2 = fnv64_slice(h1, st->m_buf, N_PARAMS);
    Hash64 h3 = fnv64_slice(h2, st->v_buf, N_PARAMS);

    uint32_t fl_hi = 0, fl_lo = 0, el_hi = 0, el_lo = 0;
    f64_bits_hl(st->first_loss, &fl_hi, &fl_lo);
    f64_bits_hl(st->final_loss, &el_hi, &el_lo);

    printf(
        "ml_microgpt_adam_train scale=%d steps=%d batch=%d params=%d "
        "first_loss_e6=%lld final_loss_e6=%lld param_l2_e6=%lld "
        "first_loss_bits=%08x%08x final_loss_bits=%08x%08x checksum=%08x%08x\n",
        scale,
        steps,
        BATCH_SIZE,
        N_PARAMS,
        (long long)round_i64(st->first_loss * 1.0e6),
        (long long)round_i64(st->final_loss * 1.0e6),
        (long long)round_i64(l2 * 1.0e6),
        fl_hi,
        fl_lo,
        el_hi,
        el_lo,
        h3.hi,
        h3.lo
    );

    free(st);
    return 0;
}
