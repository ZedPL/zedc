/*
 * MicroGPT Autoregressive Transformer Training & Inference Stress Benchmark (C99 Reference).
 *
 * Self-contained scalar/tensor autograd mini-GPT transformer (2 layers, d_model=32, n_head=4,
 * head_dim=8, ff_dim=64, vocab=32, seq_len=16, 23,200 parameters):
 *   - Token + positional embeddings (wte, wpe)
 *   - Pre-Norm RMSNorm (forward + analytic backward)
 *   - Causal multi-head self-attention (Q/K/V/O projections, scaled dot-product, causal softmax)
 *   - SwiGLU feed-forward network (W_gate, W_up, SiLU gate, W_down, exact backward)
 *   - Final RMSNorm + LM head + cross-entropy loss over deterministic byte-token sequences
 *   - Global L2 gradient clipping + decoupled AdamW optimizer with cosine LR schedule
 *   - Autoregressive greedy inference rollouts after training
 *   - Bit-exact IEEE-754 f64 FNV-1a checksums matching Pure-Zed bit-for-bit.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    VOCAB = 32,
    N_EMBD = 32,
    N_HEAD = 4,
    HEAD_DIM = 8,
    N_LAYERS = 2,
    FF_DIM = 64,
    SEQ_LEN = 16,
    STEPS_PER_SCALE = 12,
    INFER_PER_SCALE = 4,
    LCG_MASK = 2147483647,

    /* Parameter offsets (total P_LEN = 23200) */
    OFF_WTE = 0,
    OFF_WPE = 1024,
    OFF_LAYERS = 1536,
    LAYER_STRIDE = 10304,
    L_RMS1 = 0,
    L_WQ = 32,
    L_WK = 1056,
    L_WV = 2080,
    L_WO = 3104,
    L_RMS2 = 4128,
    L_WGATE = 4160,
    L_WUP = 6208,
    L_WDOWN = 8256,
    OFF_RMSF = 22144,
    OFF_WLM = 22176,
    P_LEN = 23200,

    /* Per-layer activation stride for backward pass (total ACT_LAYER_STRIDE = 8224) */
    AL_XIN = 0,      /* 16 * 32 = 512 */
    AL_XN1 = 512,    /* 512 */
    AL_IR1 = 1024,   /* 16 */
    AL_Q = 1040,     /* 512 */
    AL_K = 1552,     /* 512 */
    AL_V = 2064,     /* 512 */
    AL_P = 2576,     /* 4 * 16 * 16 = 1024 */
    AL_C = 3600,     /* 512 */
    AL_XMID = 4112,  /* 512 */
    AL_XN2 = 4624,   /* 512 */
    AL_IR2 = 5136,   /* 16 */
    AL_GATE = 5152,  /* 16 * 64 = 1024 */
    AL_UP = 6176,    /* 1024 */
    AL_H = 7200,     /* 1024 */
    ACT_LAYER_STRIDE = 8224,

    /* Global activation offsets */
    A_LAYERS = 0,
    A_XF_IN = 16448, /* 2 * 8224 */
    A_XF = 16960,    /* 512 */
    A_IRF = 17472,   /* 16 */
    A_PROB = 17488,  /* 16 * 32 = 512 */
    ACT_LEN = 18000,

    /* Backward scratch offsets */
    S_DX = 0,        /* 512 */
    S_DX_NEXT = 512, /* 512 */
    S_DN = 1024,     /* 512 */
    S_DC = 1536,     /* 512 */
    S_DQ = 2048,     /* 512 */
    S_DK = 2560,     /* 512 */
    S_DV = 3072,     /* 512 */
    S_DGATE = 3584,  /* 1024 */
    S_DUP = 4608,    /* 1024 */
    S_DH = 5632,     /* 1024 */
    S_DP = 6656,     /* 16 */
    SCR_LEN = 6672
};

static const double RMS_EPS = 1.0e-5;
static const double LR_MAX = 0.025;
static const double LR_MIN = 0.0025;
static const double BETA1 = 0.9;
static const double BETA2 = 0.999;
static const double ADAM_EPS = 1.0e-8;
static const double WEIGHT_DECAY = 0.01;
static const double GRAD_CLIP = 1.0;
static const double PI_VAL = 3.141592653589793;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static double lcg_uniform(int64_t s, double amp) {
    return ((double)(s & LCG_MASK) / 2147483648.0 * 2.0 - 1.0) * amp;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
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
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc *= base;
        }
        e >>= 1;
        if (e > 0) {
            base *= base;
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
        m *= 0.5;
        e++;
    }
    while (m < 1.0) {
        m *= 2.0;
        e--;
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
    double p = 1.0 + x2 * (-0.5 + x2 * (1.0 / 24.0 + x2 * (-1.0 / 720.0
        + x2 * (1.0 / 40320.0 - x2 / 3628800.0))));
    return flip ? (0.0 - p) : p;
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

static Hash64 fnv64_f64_bits(Hash64 h, double x) {
    double ax = x < 0.0 ? -x : x;
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? ax * 1024.0 : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m *= 0.5;
        e++;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m *= 2.0;
        e--;
    }
    double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
    uint32_t mhi = (uint32_t)((int64_t)t & 1048575LL);
    uint32_t whi = (x == 0.0) ? 0U : (((x < 0.0) ? 2147483648U : 0U) + (uint32_t)e * 1048576U + mhi);
    uint32_t wlo = (x == 0.0) ? 0U : (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0) & 4294967295LL);
    return fnv64_mix(h, whi, wlo);
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    return fnv64_mix(h, (uint32_t)(u >> 32), (uint32_t)(u & 4294967295ULL));
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(b - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

static int parse_cli_scale(int argc, char **argv) {
    int val = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            val = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            val = parse_pos_int(argv[i], 1);
            break;
        }
    }
    return val < 1 ? 1 : val;
}

static void init_params(double *p) {
    int64_t s = 133742069LL;
    for (int i = 0; i < P_LEN; i++) {
        s = lcg_next(s);
        p[i] = lcg_uniform(s, 0.08);
    }
    for (int l = 0; l < N_LAYERS; l++) {
        int base = OFF_LAYERS + l * LAYER_STRIDE;
        for (int d = 0; d < N_EMBD; d++) {
            p[base + L_RMS1 + d] = 1.0;
            p[base + L_RMS2 + d] = 1.0;
        }
    }
    for (int d = 0; d < N_EMBD; d++) {
        p[OFF_RMSF + d] = 1.0;
    }
}

/* Deterministic structured byte-token sequence (in_tok[0..SEQ_LEN-1], tgt_tok[0..SEQ_LEN-1]). */
static void make_sequence(int step, int *in_tok, int *tgt_tok) {
    int motif = step % 4;
    int64_t s = lcg_next((987654321LL + (int64_t)step * 7919LL) & LCG_MASK);
    in_tok[0] = 0; /* <BOS> */
    for (int t = 0; t < SEQ_LEN; t++) {
        int tok = 0;
        if (motif == 0) {
            tok = 1 + ((t * 3 + (step % 5)) % 15);
        } else if (motif == 1) {
            tok = 16 + ((t * 5 + (step % 7)) % 15);
        } else if (motif == 2) {
            tok = 1 + (((t % 4) * 7 + (t / 4) * 2 + (step % 3)) % 30);
        } else {
            s = lcg_next(s);
            int base = (t % 2 == 0) ? 2 : 17;
            tok = base + (int)(s % 13);
        }
        tgt_tok[t] = tok;
        if (t + 1 < SEQ_LEN) {
            in_tok[t + 1] = tok;
        }
    }
}

static void rmsnorm_fwd(const double *x, const double *g, double *y, double *inv_rms_out, int seq_len) {
    for (int t = 0; t < seq_len; t++) {
        const double *xt = x + t * N_EMBD;
        double *yt = y + t * N_EMBD;
        double ss = 0.0;
        for (int d = 0; d < N_EMBD; d++) {
            ss += xt[d] * xt[d];
        }
        double ir = 1.0 / sqrt(ss / (double)N_EMBD + RMS_EPS);
        inv_rms_out[t] = ir;
        for (int d = 0; d < N_EMBD; d++) {
            yt[d] = xt[d] * ir * g[d];
        }
    }
}

static void linear_fwd(const double *x, const double *w, double *y, int seq_len, int in_d, int out_d) {
    for (int t = 0; t < seq_len; t++) {
        const double *xt = x + t * in_d;
        double *yt = y + t * out_d;
        for (int o = 0; o < out_d; o++) {
            const double *wo = w + o * in_d;
            double acc = 0.0;
            for (int i = 0; i < in_d; i++) {
                acc += xt[i] * wo[i];
            }
            yt[o] = acc;
        }
    }
}

static void forward_layers(const double *p, double *act, const int *in_tok, int seq_len, double inv_sqrt_hd) {
    /* Token + positional embeddings */
    double *x0 = act + A_LAYERS + AL_XIN;
    for (int t = 0; t < seq_len; t++) {
        int tok = in_tok[t];
        for (int d = 0; d < N_EMBD; d++) {
            x0[t * N_EMBD + d] = p[OFF_WTE + tok * N_EMBD + d] + p[OFF_WPE + t * N_EMBD + d];
        }
    }

    for (int l = 0; l < N_LAYERS; l++) {
        int lb = OFF_LAYERS + l * LAYER_STRIDE;
        int ab = A_LAYERS + l * ACT_LAYER_STRIDE;
        const double *xin = act + ab + AL_XIN;
        double *xn1 = act + ab + AL_XN1;
        double *ir1 = act + ab + AL_IR1;
        double *q = act + ab + AL_Q;
        double *k = act + ab + AL_K;
        double *v = act + ab + AL_V;
        double *prob = act + ab + AL_P;
        double *ctx = act + ab + AL_C;
        double *xmid = act + ab + AL_XMID;
        double *xn2 = act + ab + AL_XN2;
        double *ir2 = act + ab + AL_IR2;
        double *gate = act + ab + AL_GATE;
        double *up = act + ab + AL_UP;
        double *h = act + ab + AL_H;
        double *xout = (l + 1 < N_LAYERS)
            ? (act + A_LAYERS + (l + 1) * ACT_LAYER_STRIDE + AL_XIN)
            : (act + A_XF_IN);

        rmsnorm_fwd(xin, p + lb + L_RMS1, xn1, ir1, seq_len);
        linear_fwd(xn1, p + lb + L_WQ, q, seq_len, N_EMBD, N_EMBD);
        linear_fwd(xn1, p + lb + L_WK, k, seq_len, N_EMBD, N_EMBD);
        linear_fwd(xn1, p + lb + L_WV, v, seq_len, N_EMBD, N_EMBD);

        /* Causal multi-head self-attention */
        for (int hd = 0; hd < N_HEAD; hd++) {
            int hoff = hd * HEAD_DIM;
            for (int t = 0; t < seq_len; t++) {
                double *prow = prob + (hd * SEQ_LEN + t) * SEQ_LEN;
                double mx = -1.0e30;
                for (int s = 0; s <= t; s++) {
                    double dot = 0.0;
                    for (int d = 0; d < HEAD_DIM; d++) {
                        dot += q[t * N_EMBD + hoff + d] * k[s * N_EMBD + hoff + d];
                    }
                    double sc = dot * inv_sqrt_hd;
                    prow[s] = sc;
                    if (sc > mx) {
                        mx = sc;
                    }
                }
                double esum = 0.0;
                for (int s = 0; s <= t; s++) {
                    double e = fast_exp(prow[s] - mx);
                    prow[s] = e;
                    esum += e;
                }
                double inv_esum = 1.0 / esum;
                for (int s = 0; s <= t; s++) {
                    prow[s] *= inv_esum;
                }
                for (int s = t + 1; s < seq_len; s++) {
                    prow[s] = 0.0;
                }
                for (int d = 0; d < HEAD_DIM; d++) {
                    double acc = 0.0;
                    for (int s = 0; s <= t; s++) {
                        acc += prow[s] * v[s * N_EMBD + hoff + d];
                    }
                    ctx[t * N_EMBD + hoff + d] = acc;
                }
            }
        }

        /* Output projection + residual */
        linear_fwd(ctx, p + lb + L_WO, xmid, seq_len, N_EMBD, N_EMBD);
        for (int i = 0; i < seq_len * N_EMBD; i++) {
            xmid[i] += xin[i];
        }

        /* Pre-Norm SwiGLU MLP + residual */
        rmsnorm_fwd(xmid, p + lb + L_RMS2, xn2, ir2, seq_len);
        linear_fwd(xn2, p + lb + L_WGATE, gate, seq_len, N_EMBD, FF_DIM);
        linear_fwd(xn2, p + lb + L_WUP, up, seq_len, N_EMBD, FF_DIM);
        for (int i = 0; i < seq_len * FF_DIM; i++) {
            double gval = gate[i];
            double sig = 1.0 / (1.0 + fast_exp(0.0 - gval));
            h[i] = (gval * sig) * up[i];
        }
        linear_fwd(h, p + lb + L_WDOWN, xout, seq_len, FF_DIM, N_EMBD);
        for (int i = 0; i < seq_len * N_EMBD; i++) {
            xout[i] += xmid[i];
        }
    }

    rmsnorm_fwd(act + A_XF_IN, p + OFF_RMSF, act + A_XF, act + A_IRF, seq_len);
}

static double forward_loss(const double *p, double *act, const int *in_tok, const int *tgt_tok, double inv_sqrt_hd) {
    forward_layers(p, act, in_tok, SEQ_LEN, inv_sqrt_hd);
    const double *xf = act + A_XF;
    const double *wlm = p + OFF_WLM;
    double *probs = act + A_PROB;
    double loss = 0.0;
    for (int t = 0; t < SEQ_LEN; t++) {
        double *pt = probs + t * VOCAB;
        const double *xt = xf + t * N_EMBD;
        double mx = -1.0e30;
        for (int v = 0; v < VOCAB; v++) {
            double dot = 0.0;
            for (int d = 0; d < N_EMBD; d++) {
                dot += xt[d] * wlm[v * N_EMBD + d];
            }
            pt[v] = dot;
            if (dot > mx) {
                mx = dot;
            }
        }
        double esum = 0.0;
        for (int v = 0; v < VOCAB; v++) {
            double e = fast_exp(pt[v] - mx);
            pt[v] = e;
            esum += e;
        }
        double inv_esum = 1.0 / esum;
        for (int v = 0; v < VOCAB; v++) {
            pt[v] *= inv_esum;
        }
        loss -= fast_log(pt[tgt_tok[t]]);
    }
    return loss / (double)SEQ_LEN;
}

static void rmsnorm_bwd(
    const double *x,
    const double *g,
    const double *ir,
    const double *dy,
    double *dx,
    double *dg,
    int seq_len
) {
    for (int t = 0; t < seq_len; t++) {
        const double *xt = x + t * N_EMBD;
        const double *dyt = dy + t * N_EMBD;
        double *dxt = dx + t * N_EMBD;
        double irt = ir[t];
        double dot_g = 0.0;
        for (int d = 0; d < N_EMBD; d++) {
            dg[d] += dyt[d] * xt[d] * irt;
            dot_g += dyt[d] * g[d] * xt[d];
        }
        double c = (irt * irt / (double)N_EMBD) * dot_g;
        for (int d = 0; d < N_EMBD; d++) {
            dxt[d] += irt * (dyt[d] * g[d] - xt[d] * c);
        }
    }
}

static void linear_bwd(
    const double *x,
    const double *w,
    const double *dy,
    double *dx,
    double *dw,
    int seq_len,
    int in_d,
    int out_d
) {
    for (int t = 0; t < seq_len; t++) {
        const double *xt = x + t * in_d;
        const double *dyt = dy + t * out_d;
        double *dxt = dx + t * in_d;
        for (int o = 0; o < out_d; o++) {
            double dyo = dyt[o];
            const double *wo = w + o * in_d;
            double *dwo = dw + o * in_d;
            for (int i = 0; i < in_d; i++) {
                dwo[i] += dyo * xt[i];
                dxt[i] += dyo * wo[i];
            }
        }
    }
}

static void backward_pass(
    const double *p,
    const double *act,
    double *grad,
    double *scr,
    const int *in_tok,
    const int *tgt_tok,
    double inv_sqrt_hd
) {
    memset(grad, 0, (size_t)P_LEN * sizeof(double));
    double *dx = scr + S_DX;
    double *dx_next = scr + S_DX_NEXT;
    double *dn = scr + S_DN;
    double *dc = scr + S_DC;
    double *dq = scr + S_DQ;
    double *dk = scr + S_DK;
    double *dv = scr + S_DV;
    double *dgate = scr + S_DGATE;
    double *dup = scr + S_DUP;
    double *dh = scr + S_DH;
    double *dp = scr + S_DP;

    /* Cross-entropy + LM head backward -> dx_next (dxf) */
    memset(dx_next, 0, (size_t)(SEQ_LEN * N_EMBD) * sizeof(double));
    const double *xf = act + A_XF;
    const double *probs = act + A_PROB;
    const double *wlm = p + OFF_WLM;
    double *dwlm = grad + OFF_WLM;
    double inv_seq = 1.0 / (double)SEQ_LEN;
    for (int t = 0; t < SEQ_LEN; t++) {
        const double *xt = xf + t * N_EMBD;
        const double *pt = probs + t * VOCAB;
        double *dxft = dx_next + t * N_EMBD;
        int tgt = tgt_tok[t];
        for (int v = 0; v < VOCAB; v++) {
            double dl = (pt[v] - (v == tgt ? 1.0 : 0.0)) * inv_seq;
            const double *wv = wlm + v * N_EMBD;
            double *dwv = dwlm + v * N_EMBD;
            for (int d = 0; d < N_EMBD; d++) {
                dwv[d] += dl * xt[d];
                dxft[d] += dl * wv[d];
            }
        }
    }

    /* Final RMSNorm backward -> dx */
    memset(dx, 0, (size_t)(SEQ_LEN * N_EMBD) * sizeof(double));
    rmsnorm_bwd(act + A_XF_IN, p + OFF_RMSF, act + A_IRF, dx_next, dx, grad + OFF_RMSF, SEQ_LEN);

    for (int l = N_LAYERS - 1; l >= 0; l--) {
        int lb = OFF_LAYERS + l * LAYER_STRIDE;
        int ab = A_LAYERS + l * ACT_LAYER_STRIDE;
        const double *xin = act + ab + AL_XIN;
        const double *xn1 = act + ab + AL_XN1;
        const double *ir1 = act + ab + AL_IR1;
        const double *q = act + ab + AL_Q;
        const double *k = act + ab + AL_K;
        const double *v = act + ab + AL_V;
        const double *prob = act + ab + AL_P;
        const double *ctx = act + ab + AL_C;
        const double *xmid = act + ab + AL_XMID;
        const double *xn2 = act + ab + AL_XN2;
        const double *ir2 = act + ab + AL_IR2;
        const double *gate = act + ab + AL_GATE;
        const double *up = act + ab + AL_UP;
        const double *h = act + ab + AL_H;

        /* Residual copy: dx_next = dx (d_xmid starts from d_xout) */
        memcpy(dx_next, dx, (size_t)(SEQ_LEN * N_EMBD) * sizeof(double));

        /* SwiGLU W_down backward */
        memset(dh, 0, (size_t)(SEQ_LEN * FF_DIM) * sizeof(double));
        linear_bwd(h, p + lb + L_WDOWN, dx, dh, grad + lb + L_WDOWN, SEQ_LEN, FF_DIM, N_EMBD);

        /* SwiGLU activation backward */
        for (int i = 0; i < SEQ_LEN * FF_DIM; i++) {
            double gval = gate[i];
            double sig = 1.0 / (1.0 + fast_exp(0.0 - gval));
            double silu = gval * sig;
            double dsilu = dh[i] * up[i];
            dup[i] = dh[i] * silu;
            dgate[i] = dsilu * (sig * (1.0 + gval * (1.0 - sig)));
        }

        /* W_gate and W_up backward -> dn (d_xn2) */
        memset(dn, 0, (size_t)(SEQ_LEN * N_EMBD) * sizeof(double));
        linear_bwd(xn2, p + lb + L_WGATE, dgate, dn, grad + lb + L_WGATE, SEQ_LEN, N_EMBD, FF_DIM);
        linear_bwd(xn2, p + lb + L_WUP, dup, dn, grad + lb + L_WUP, SEQ_LEN, N_EMBD, FF_DIM);

        /* RMSNorm2 backward accumulates into dx_next (d_xmid) */
        rmsnorm_bwd(xmid, p + lb + L_RMS2, ir2, dn, dx_next, grad + lb + L_RMS2, SEQ_LEN);

        /* Residual copy: dx = dx_next (d_xin starts from d_xmid) */
        memcpy(dx, dx_next, (size_t)(SEQ_LEN * N_EMBD) * sizeof(double));

        /* W_o backward -> dc */
        memset(dc, 0, (size_t)(SEQ_LEN * N_EMBD) * sizeof(double));
        linear_bwd(ctx, p + lb + L_WO, dx_next, dc, grad + lb + L_WO, SEQ_LEN, N_EMBD, N_EMBD);

        /* Causal multi-head self-attention backward -> dq, dk, dv */
        memset(dq, 0, (size_t)(SEQ_LEN * N_EMBD) * sizeof(double));
        memset(dk, 0, (size_t)(SEQ_LEN * N_EMBD) * sizeof(double));
        memset(dv, 0, (size_t)(SEQ_LEN * N_EMBD) * sizeof(double));
        for (int hd = 0; hd < N_HEAD; hd++) {
            int hoff = hd * HEAD_DIM;
            for (int t = 0; t < SEQ_LEN; t++) {
                const double *prow = prob + (hd * SEQ_LEN + t) * SEQ_LEN;
                double dot_p = 0.0;
                for (int s = 0; s <= t; s++) {
                    double pv = prow[s];
                    double dps = 0.0;
                    for (int d = 0; d < HEAD_DIM; d++) {
                        double dcd = dc[t * N_EMBD + hoff + d];
                        dps += dcd * v[s * N_EMBD + hoff + d];
                        dv[s * N_EMBD + hoff + d] += pv * dcd;
                    }
                    dp[s] = dps;
                    dot_p += pv * dps;
                }
                for (int s = 0; s <= t; s++) {
                    double dsc = prow[s] * (dp[s] - dot_p) * inv_sqrt_hd;
                    for (int d = 0; d < HEAD_DIM; d++) {
                        dq[t * N_EMBD + hoff + d] += dsc * k[s * N_EMBD + hoff + d];
                        dk[s * N_EMBD + hoff + d] += dsc * q[t * N_EMBD + hoff + d];
                    }
                }
            }
        }

        /* W_q, W_k, W_v backward -> dn (d_xn1) */
        memset(dn, 0, (size_t)(SEQ_LEN * N_EMBD) * sizeof(double));
        linear_bwd(xn1, p + lb + L_WQ, dq, dn, grad + lb + L_WQ, SEQ_LEN, N_EMBD, N_EMBD);
        linear_bwd(xn1, p + lb + L_WK, dk, dn, grad + lb + L_WK, SEQ_LEN, N_EMBD, N_EMBD);
        linear_bwd(xn1, p + lb + L_WV, dv, dn, grad + lb + L_WV, SEQ_LEN, N_EMBD, N_EMBD);

        /* RMSNorm1 backward accumulates into dx (d_xin) */
        rmsnorm_bwd(xin, p + lb + L_RMS1, ir1, dn, dx, grad + lb + L_RMS1, SEQ_LEN);
    }

    /* Embedding backward */
    for (int t = 0; t < SEQ_LEN; t++) {
        int tok = in_tok[t];
        for (int d = 0; d < N_EMBD; d++) {
            double gval = dx[t * N_EMBD + d];
            grad[OFF_WTE + tok * N_EMBD + d] += gval;
            grad[OFF_WPE + t * N_EMBD + d] += gval;
        }
    }
}

static double adamw_step(
    double *p,
    const double *grad,
    double *m,
    double *v,
    int step,
    int total_steps
) {
    double g2 = 0.0;
    for (int i = 0; i < P_LEN; i++) {
        g2 += grad[i] * grad[i];
    }
    double gnorm = sqrt(g2);
    double gscale = gnorm > GRAD_CLIP ? (GRAD_CLIP / gnorm) : 1.0;

    int warmup = total_steps > 4 ? (total_steps / 4) : 1;
    double lr = LR_MAX;
    if (step < warmup) {
        lr = LR_MAX * (double)(step + 1) / (double)warmup;
    } else {
        int denom = total_steps - warmup;
        double prog = denom > 0 ? (double)(step - warmup) / (double)denom : 1.0;
        lr = LR_MIN + 0.5 * (LR_MAX - LR_MIN) * (1.0 + fast_cos_unit(prog));
    }

    double b1p = 1.0;
    double b2p = 1.0;
    for (int k = 0; k <= step; k++) {
        b1p *= BETA1;
        b2p *= BETA2;
    }
    double inv_bc1 = 1.0 / (1.0 - b1p);
    double inv_bc2 = 1.0 / (1.0 - b2p);
    double decay = 1.0 - lr * WEIGHT_DECAY;

    for (int i = 0; i < P_LEN; i++) {
        double g = grad[i] * gscale;
        double mi = BETA1 * m[i] + (1.0 - BETA1) * g;
        double vi = BETA2 * v[i] + (1.0 - BETA2) * g * g;
        m[i] = mi;
        v[i] = vi;
        double mh = mi * inv_bc1;
        double vh = vi * inv_bc2;
        p[i] = p[i] * decay - lr * mh / (sqrt(vh) + ADAM_EPS);
    }
    return gnorm;
}

static Hash64 run_inference_rollouts(
    const double *p,
    double *act,
    int n_rollouts,
    double inv_sqrt_hd,
    int64_t *gen_tok_sum_out
) {
    Hash64 h = {3421674724U, 2216829733U};
    int64_t tok_sum = 0;
    int seq[SEQ_LEN];
    const double *wlm = p + OFF_WLM;
    for (int r = 0; r < n_rollouts; r++) {
        for (int i = 0; i < SEQ_LEN; i++) {
            seq[i] = 0;
        }
        seq[0] = 0;
        seq[1] = 1 + ((r * 7) % 30);
        for (int pos = 1; pos < SEQ_LEN - 1; pos++) {
            forward_layers(p, act, seq, pos + 1, inv_sqrt_hd);
            const double *xt = act + A_XF + pos * N_EMBD;
            int best_v = 0;
            double best_l = -1.0e30;
            for (int v = 0; v < VOCAB; v++) {
                double dot = 0.0;
                for (int d = 0; d < N_EMBD; d++) {
                    dot += xt[d] * wlm[v * N_EMBD + d];
                }
                if (dot > best_l) {
                    best_l = dot;
                    best_v = v;
                }
                if (pos == SEQ_LEN - 2) {
                    h = fnv64_f64_bits(h, dot);
                }
            }
            seq[pos + 1] = best_v;
            tok_sum += best_v;
            h = fnv64_i64(h, best_v);
        }
    }
    *gen_tok_sum_out = tok_sum;
    return h;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int total_steps = scale * STEPS_PER_SCALE;
    int n_rollouts = scale * INFER_PER_SCALE;
    double inv_sqrt_hd = 1.0 / sqrt((double)HEAD_DIM);

    double *p = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *grad = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *m = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *v = (double *)calloc((size_t)P_LEN, sizeof(double));
    double *act = (double *)calloc((size_t)ACT_LEN, sizeof(double));
    double *scr = (double *)calloc((size_t)SCR_LEN, sizeof(double));
    if (!p || !grad || !m || !v || !act || !scr) {
        free(p);
        free(grad);
        free(m);
        free(v);
        free(act);
        free(scr);
        return 1;
    }

    init_params(p);
    int in_tok[SEQ_LEN];
    int tgt_tok[SEQ_LEN];
    double init_loss = 0.0;
    double final_loss = 0.0;
    double last_gnorm = 0.0;

    for (int step = 0; step < total_steps; step++) {
        make_sequence(step, in_tok, tgt_tok);
        double loss = forward_loss(p, act, in_tok, tgt_tok, inv_sqrt_hd);
        if (step == 0) {
            init_loss = loss;
        }
        final_loss = loss;
        backward_pass(p, act, grad, scr, in_tok, tgt_tok, inv_sqrt_hd);
        last_gnorm = adamw_step(p, grad, m, v, step, total_steps);
    }

    Hash64 ph = {3421674724U, 2216829733U};
    for (int i = 0; i < P_LEN; i++) {
        ph = fnv64_f64_bits(ph, p[i]);
    }
    int64_t gen_tok_sum = 0;
    Hash64 ih = run_inference_rollouts(p, act, n_rollouts, inv_sqrt_hd, &gen_tok_sum);

    int64_t init_loss_e6 = round_i64(init_loss * 1.0e6);
    int64_t final_loss_e6 = round_i64(final_loss * 1.0e6);
    int64_t gnorm_e6 = round_i64(last_gnorm * 1.0e6);
    int ok = (final_loss < init_loss && final_loss > 0.0 && last_gnorm > 0.0) ? 1 : 0;

    printf(
        "ml_microgpt_transformer_train scale=%d steps=%d rollouts=%d params=%d layers=%d d=%d"
        " init_loss_e6=%lld final_loss_e6=%lld gnorm_e6=%lld gen_tok_sum=%lld ok=%d"
        " param_fnv64=%08x%08x infer_fnv64=%08x%08x\n",
        scale,
        total_steps,
        n_rollouts,
        P_LEN,
        N_LAYERS,
        N_EMBD,
        (long long)init_loss_e6,
        (long long)final_loss_e6,
        (long long)gnorm_e6,
        (long long)gen_tok_sum,
        ok,
        ph.hi,
        ph.lo,
        ih.hi,
        ih.lo
    );

    free(p);
    free(grad);
    free(m);
    free(v);
    free(act);
    free(scr);
    return ok ? 0 : 1;
}
