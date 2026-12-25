/* Llama RoPE + RMSNorm + SwiGLU Transformer Training Benchmark (C99 Reference).
 *
 * Full forward pass + analytical reverse-mode backpropagation + decoupled AdamW optimizer
 * across all trainable parameters of a 2-layer Llama-style micro-transformer:
 *   - Token Embedding + 2x Pre-RMSNorm Decoder Layers + Final RMSNorm + LM Head
 *   - Rotary Position Embeddings (RoPE) on Q and K (exact inverse rotation in backward pass)
 *   - Grouped-Query Causal Self-Attention (GQA: 4 Q heads, 2 KV heads, head_dim=16)
 *   - SwiGLU Feed-Forward Network (gate/up/down projections, ffn_dim=128)
 *   - Full decoupled AdamW (weight decay on 2D weights, 0 decay on 1D RMSNorm scales)
 *
 * Uses pure IEEE-754 f64 arithmetic, deterministic polynomial exp/log/sincos, and hardware
 * sqrtsd (via <math.h> sqrt) with FP_CONTRACT OFF for 0-ULP bit-exact parity with Pure-Zed
 * (`transformer_rope_swiglu.zed`).
 *
 * CLI scaling: argv[1] = scale (default 1 = 1x -> 24 steps; 8 = 8x -> 192 steps).
 *
 * Compile:
 *   gcc -O3 -Wall -Wextra -Werror benchmarks/c_vs_zed/ml/transformer_rope_swiglu.c \
 *       -o /tmp/w39_c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_LAYERS 2
#define SEQ 32
#define D_MODEL 64
#define N_Q_HEAD 4
#define N_KV_HEAD 2
#define GQA_GROUP 2
#define D_HEAD 16
#define HALF_HD 8
#define D_KV 32
#define FFN_DIM 128
#define VOCAB 64
#define N_SEQS 8
#define SEQ_STRIDE 33
#define BASE_STEPS 24

#define INV_SQRT_HD 0.25
#define INV_D 0.015625
#define INV_SEQ 0.03125
#define RMS_EPS 1.0e-5

#define LR 0.005
#define BETA1 0.9
#define BETA2 0.999
#define ADAM_EPS 1.0e-8
#define WD 0.01

/* Trainable parameter layout (N_PARAMS = 82240) */
#define P_TOK_EMB 0
#define P_LAYERS 4096
#define L_STRIDE 36992
#define LP_RMS1_G 0
#define LP_WQ 64
#define LP_WK 4160
#define LP_WV 6208
#define LP_WO 8256
#define LP_RMS2_G 12352
#define LP_WGATE 12416
#define LP_WUP 20608
#define LP_WDOWN 28800
#define P_RMSF_G 78080
#define P_WLM 78144
#define N_PARAMS 82240

/* Forward activation buffer layout (N_ACT = 78048) */
#define A_LAYERS 0
#define LA_STRIDE 34880
#define LA_XIN 0
#define LA_RMS1_INV 2048
#define LA_LN1 2080
#define LA_Q 4128
#define LA_K 6176
#define LA_V 7200
#define LA_P 8224
#define LA_CTX 12320
#define LA_RES1 14368
#define LA_RMS2_INV 16416
#define LA_LN2 16448
#define LA_GATE 18496
#define LA_UP 22592
#define LA_SIG 26688
#define LA_SWIGLU 30784
#define A_HFINAL 69760
#define A_RMSF_INV 71808
#define A_LNF 71840
#define A_LOGITS 73888
#define A_PROBS 75936
#define A_SCR 77984
#define N_ACT 78048

/* Backward gradient scratch layout (N_DACT = 28736) */
#define D_DLOGITS 0
#define D_DLNF 2048
#define D_DH 4096
#define D_DSWIGLU 6144
#define D_DGATE 10240
#define D_DUP 14336
#define D_DLN2 18432
#define D_DCTX 20480
#define D_DQ 22528
#define D_DK 24576
#define D_DV 25600
#define D_DLN1 26624
#define D_DP 28672
#define N_DACT 28736

#define ROPE_LEN (SEQ * HALF_HD)

typedef struct {
    uint32_t hi;
    uint32_t lo;
} H64;

static H64 h64_init(void) {
    H64 h;
    h.hi = 3421674724u;
    h.lo = 2216829733u;
    return h;
}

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
    return (ev + od) / (ev - od) * sc;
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

static void sincos_approx(double theta, double *out_c, double *out_s) {
    int64_t k = round_i64(theta * 0.63661977236758134308);
    double r = theta - (double)k * 1.57079632673412561417
               - (double)k * 6.07710050650619224932e-11;
    double r2 = r * r;
    double sr_hi = 1.0 / 362880.0 + r2 * (-1.0 / 39916800.0 + r2 * (1.0 / 6227020800.0));
    double sr = r * (1.0 + r2 * (-1.0 / 6.0 + r2 * (1.0 / 120.0
                     + r2 * (-1.0 / 5040.0 + r2 * sr_hi))));
    double cr_hi = 1.0 / 40320.0 + r2 * (-1.0 / 3628800.0 + r2 * (1.0 / 479001600.0));
    double cr = 1.0 + r2 * (-0.5 + r2 * (1.0 / 24.0 + r2 * (-1.0 / 720.0 + r2 * cr_hi)));
    int64_t q = k & 3LL;
    if (q == 0) {
        *out_c = cr;
        *out_s = sr;
    } else if (q == 1) {
        *out_c = 0.0 - sr;
        *out_s = cr;
    } else if (q == 2) {
        *out_c = 0.0 - cr;
        *out_s = 0.0 - sr;
    } else {
        *out_c = sr;
        *out_s = 0.0 - cr;
    }
}

static H64 fnv_u32(H64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t xlo = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t plo = xlo * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + ((xlo & 16777215ULL) << 8) + (plo >> 32))
                       & 4294967295ULL;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(plo & 4294967295ULL);
    }
    return h;
}

static H64 fnv_f64(H64 h, double x) {
    uint32_t whi = 0u;
    uint32_t wlo = 0u;
    if (x != 0.0) {
        double m = x < 0.0 ? 0.0 - x : x;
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
        int64_t sb = x < 0.0 ? 2147483648LL : 0LL;
        whi = (uint32_t)(sb + e * 1048576LL + mhi);
        wlo = (uint32_t)(((int64_t)((t - (double)mhi) * 4294967296.0)) & 4294967295LL);
    }
    return fnv_u32(fnv_u32(h, wlo), whi);
}

static int is_norm_gamma(int i) {
    if (i >= P_RMSF_G && i < P_WLM) return 1;
    if (i >= P_LAYERS && i < P_RMSF_G) {
        int r = (i - P_LAYERS) % L_STRIDE;
        if (r < LP_WQ || (r >= LP_RMS2_G && r < LP_WGATE)) return 1;
    }
    return 0;
}

static int validate_shapes(int n_params, int n_act, int n_dact, int rope_len, int n_seqs) {
    if (D_MODEL != N_Q_HEAD * D_HEAD) return 0;
    if (D_KV != N_KV_HEAD * D_HEAD) return 0;
    if (N_Q_HEAD != N_KV_HEAD * GQA_GROUP) return 0;
    if (D_HEAD != 2 * HALF_HD) return 0;
    if (n_params != N_PARAMS || n_act != N_ACT || n_dact != N_DACT) return 0;
    if (rope_len != ROPE_LEN || n_seqs != N_SEQS * SEQ_STRIDE) return 0;
    return 1;
}

static void init_params(double *p) {
    int64_t s = 20260319LL;
    for (int i = 0; i < N_PARAMS; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) / 32768.0 - 1.0;
        if (is_norm_gamma(i)) {
            p[i] = 1.0 + u * 0.04;
        } else if (i < P_LAYERS || i >= P_WLM) {
            p[i] = u * 0.1;
        } else {
            p[i] = u * 0.08;
        }
    }
}

static void init_rope(double *cos_tab, double *sin_tab) {
    for (int idx = 0; idx < ROPE_LEN; idx++) {
        int t = idx / HALF_HD;
        int j = idx % HALF_HD;
        double inv_freq = exp_approx(0.0 - 9.21034037197618273607 * (double)(2 * j) / (double)D_HEAD);
        double c = 0.0;
        double s = 0.0;
        sincos_approx((double)t * inv_freq, &c, &s);
        cos_tab[idx] = c;
        sin_tab[idx] = s;
    }
}

static void init_dataset(int *seqs) {
    for (int q = 0; q < N_SEQS; q++) {
        int base = q * SEQ_STRIDE;
        int cur = (q * 7 + 3) % VOCAB;
        for (int t = 0; t < SEQ_STRIDE; t++) {
            seqs[base + t] = cur;
            int step = ((q & 1) == 0) ? (3 + (t & 3)) : (5 + ((t * 3) & 3));
            cur = (cur + step) % VOCAB;
        }
    }
}

static void rmsnorm_fwd(double *act, const double *p, int x_off, int g_off,
                        int rinv_off, int out_off) {
    for (int t = 0; t < SEQ; t++) {
        int xr = x_off + t * D_MODEL;
        int orow = out_off + t * D_MODEL;
        double ss = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double v = act[xr + d];
            ss = ss + v * v;
        }
        double r = 1.0 / sqrt(ss * INV_D + RMS_EPS);
        act[rinv_off + t] = r;
        for (int d = 0; d < D_MODEL; d++) {
            act[orow + d] = act[xr + d] * r * p[g_off + d];
        }
    }
}

static void rmsnorm_bwd(double *dact, double *grad, const double *act, const double *p,
                        int dy_off, int x_off, int rinv_off, int g_off, int dx_off, int add_dx) {
    for (int t = 0; t < SEQ; t++) {
        int dyr = dy_off + t * D_MODEL;
        int xr = x_off + t * D_MODEL;
        int dxr = dx_off + t * D_MODEL;
        double r = act[rinv_off + t];
        double dot = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double xhat = act[xr + d] * r;
            double dy = dact[dyr + d];
            grad[g_off + d] = grad[g_off + d] + dy * xhat;
            dot = dot + dy * p[g_off + d] * xhat;
        }
        double c = dot * INV_D;
        for (int d = 0; d < D_MODEL; d++) {
            double xhat = act[xr + d] * r;
            double v = r * (dact[dyr + d] * p[g_off + d] - xhat * c);
            dact[dxr + d] = add_dx ? dact[dxr + d] + v : v;
        }
    }
}

static void linear_fwd(double *act, const double *p, int in_off, int w_off, int out_off,
                       int d_in, int d_out, int add_out) {
    for (int t = 0; t < SEQ; t++) {
        int xr = in_off + t * d_in;
        int yr = out_off + t * d_out;
        for (int o = 0; o < d_out; o++) {
            int wr = w_off + o * d_in;
            double acc = 0.0;
            for (int i = 0; i < d_in; i++) {
                acc = acc + act[xr + i] * p[wr + i];
            }
            act[yr + o] = add_out ? act[yr + o] + acc : acc;
        }
    }
}

static void linear_bwd(double *dact, double *grad, const double *act, const double *p,
                       int dy_off, int x_off, int w_off, int dx_off,
                       int d_in, int d_out, int add_dx) {
    for (int o = 0; o < d_out; o++) {
        int wr = w_off + o * d_in;
        for (int t = 0; t < SEQ; t++) {
            double dy = dact[dy_off + t * d_out + o];
            int xr = x_off + t * d_in;
            for (int i = 0; i < d_in; i++) {
                grad[wr + i] = grad[wr + i] + dy * act[xr + i];
            }
        }
    }
    for (int t = 0; t < SEQ; t++) {
        int dyr = dy_off + t * d_out;
        int dxr = dx_off + t * d_in;
        for (int i = 0; i < d_in; i++) {
            double acc = 0.0;
            for (int o = 0; o < d_out; o++) {
                acc = acc + dact[dyr + o] * p[w_off + o * d_in + i];
            }
            dact[dxr + i] = add_dx ? dact[dxr + i] + acc : acc;
        }
    }
}

static void apply_rope(double *buf, const double *cos_tab, const double *sin_tab,
                       int base_off, int n_heads, int inverse) {
    int stride = n_heads * D_HEAD;
    for (int t = 0; t < SEQ; t++) {
        int ro = t * HALF_HD;
        for (int h = 0; h < n_heads; h++) {
            int ho = base_off + t * stride + h * D_HEAD;
            for (int j = 0; j < HALF_HD; j++) {
                double x0 = buf[ho + j];
                double x1 = buf[ho + j + HALF_HD];
                double c = cos_tab[ro + j];
                double s = sin_tab[ro + j];
                if (inverse) {
                    buf[ho + j] = x0 * c + x1 * s;
                    buf[ho + j + HALF_HD] = x1 * c - x0 * s;
                } else {
                    buf[ho + j] = x0 * c - x1 * s;
                    buf[ho + j + HALF_HD] = x0 * s + x1 * c;
                }
            }
        }
    }
}

static void gqa_attn_fwd(double *act, int lo) {
    for (int h = 0; h < N_Q_HEAD; h++) {
        int kvh = h / GQA_GROUP;
        for (int t = 0; t < SEQ; t++) {
            int qr = lo + LA_Q + t * D_MODEL + h * D_HEAD;
            double mx = -1.0e30;
            for (int s = 0; s <= t; s++) {
                int kr = lo + LA_K + s * D_KV + kvh * D_HEAD;
                double dot = 0.0;
                for (int j = 0; j < D_HEAD; j++) {
                    dot = dot + act[qr + j] * act[kr + j];
                }
                double sc = dot * INV_SQRT_HD;
                act[A_SCR + s] = sc;
                if (sc > mx) mx = sc;
            }
            int pr = lo + LA_P + (h * SEQ + t) * SEQ;
            double sum = 0.0;
            for (int s = 0; s <= t; s++) {
                double e = exp_approx(act[A_SCR + s] - mx);
                act[pr + s] = e;
                sum = sum + e;
            }
            double inv_sum = 1.0 / sum;
            for (int s = 0; s <= t; s++) {
                act[pr + s] = act[pr + s] * inv_sum;
            }
            int cr = lo + LA_CTX + t * D_MODEL + h * D_HEAD;
            for (int j = 0; j < D_HEAD; j++) {
                double acc = 0.0;
                for (int s = 0; s <= t; s++) {
                    acc = acc + act[pr + s] * act[lo + LA_V + s * D_KV + kvh * D_HEAD + j];
                }
                act[cr + j] = acc;
            }
        }
    }
}

static void gqa_attn_bwd(double *dact, const double *act, int lo) {
    for (int i = 0; i < SEQ * D_MODEL; i++) dact[D_DQ + i] = 0.0;
    for (int i = 0; i < SEQ * D_KV; i++) {
        dact[D_DK + i] = 0.0;
        dact[D_DV + i] = 0.0;
    }
    for (int h = 0; h < N_Q_HEAD; h++) {
        int kvh = h / GQA_GROUP;
        for (int t = 0; t < SEQ; t++) {
            int pr = lo + LA_P + (h * SEQ + t) * SEQ;
            int dcr = D_DCTX + t * D_MODEL + h * D_HEAD;
            double dot_p = 0.0;
            for (int s = 0; s <= t; s++) {
                int vr = lo + LA_V + s * D_KV + kvh * D_HEAD;
                int dvr = D_DV + s * D_KV + kvh * D_HEAD;
                double ps = act[pr + s];
                double dp = 0.0;
                for (int j = 0; j < D_HEAD; j++) {
                    double dc = dact[dcr + j];
                    dp = dp + dc * act[vr + j];
                    dact[dvr + j] = dact[dvr + j] + ps * dc;
                }
                dact[D_DP + s] = dp;
                dot_p = dot_p + ps * dp;
            }
            int qr = lo + LA_Q + t * D_MODEL + h * D_HEAD;
            int dqr = D_DQ + t * D_MODEL + h * D_HEAD;
            for (int s = 0; s <= t; s++) {
                double ds = act[pr + s] * (dact[D_DP + s] - dot_p) * INV_SQRT_HD;
                int kr = lo + LA_K + s * D_KV + kvh * D_HEAD;
                int dkr = D_DK + s * D_KV + kvh * D_HEAD;
                for (int j = 0; j < D_HEAD; j++) {
                    dact[dqr + j] = dact[dqr + j] + ds * act[kr + j];
                    dact[dkr + j] = dact[dkr + j] + ds * act[qr + j];
                }
            }
        }
    }
}

static void swiglu_fwd(double *act, const double *p, int lo, int po, int next_x_off) {
    linear_fwd(act, p, lo + LA_LN2, po + LP_WGATE, lo + LA_GATE, D_MODEL, FFN_DIM, 0);
    linear_fwd(act, p, lo + LA_LN2, po + LP_WUP, lo + LA_UP, D_MODEL, FFN_DIM, 0);
    for (int i = 0; i < SEQ * FFN_DIM; i++) {
        double g = act[lo + LA_GATE + i];
        double sig = g < -40.0 ? 0.0 : (g > 40.0 ? 1.0 : 1.0 / (1.0 + exp_approx(0.0 - g)));
        act[lo + LA_SIG + i] = sig;
        act[lo + LA_SWIGLU + i] = g * sig * act[lo + LA_UP + i];
    }
    for (int i = 0; i < SEQ * D_MODEL; i++) {
        act[next_x_off + i] = act[lo + LA_RES1 + i];
    }
    linear_fwd(act, p, lo + LA_SWIGLU, po + LP_WDOWN, next_x_off, FFN_DIM, D_MODEL, 1);
}

static void swiglu_bwd(double *dact, double *grad, const double *act, const double *p,
                       int lo, int po) {
    linear_bwd(dact, grad, act, p, D_DH, lo + LA_SWIGLU, po + LP_WDOWN, D_DSWIGLU,
               FFN_DIM, D_MODEL, 0);
    for (int i = 0; i < SEQ * FFN_DIM; i++) {
        double dsw = dact[D_DSWIGLU + i];
        double g = act[lo + LA_GATE + i];
        double u = act[lo + LA_UP + i];
        double sig = act[lo + LA_SIG + i];
        dact[D_DUP + i] = dsw * g * sig;
        dact[D_DGATE + i] = dsw * u * sig * (1.0 + g * (1.0 - sig));
    }
    linear_bwd(dact, grad, act, p, D_DGATE, lo + LA_LN2, po + LP_WGATE, D_DLN2,
               D_MODEL, FFN_DIM, 0);
    linear_bwd(dact, grad, act, p, D_DUP, lo + LA_LN2, po + LP_WUP, D_DLN2,
               D_MODEL, FFN_DIM, 1);
}

static double forward_and_loss(double *act, double *dact, const double *p,
                               const double *cos_tab, const double *sin_tab,
                               const int *seqs, int seq_off) {
    for (int t = 0; t < SEQ; t++) {
        int tok = seqs[seq_off + t];
        for (int d = 0; d < D_MODEL; d++) {
            act[t * D_MODEL + d] = p[P_TOK_EMB + tok * D_MODEL + d];
        }
    }
    for (int l = 0; l < N_LAYERS; l++) {
        int lo = A_LAYERS + l * LA_STRIDE;
        int po = P_LAYERS + l * L_STRIDE;
        int next_x = (l + 1 < N_LAYERS) ? (A_LAYERS + (l + 1) * LA_STRIDE) : A_HFINAL;
        rmsnorm_fwd(act, p, lo + LA_XIN, po + LP_RMS1_G, lo + LA_RMS1_INV, lo + LA_LN1);
        linear_fwd(act, p, lo + LA_LN1, po + LP_WQ, lo + LA_Q, D_MODEL, D_MODEL, 0);
        linear_fwd(act, p, lo + LA_LN1, po + LP_WK, lo + LA_K, D_MODEL, D_KV, 0);
        linear_fwd(act, p, lo + LA_LN1, po + LP_WV, lo + LA_V, D_MODEL, D_KV, 0);
        apply_rope(act, cos_tab, sin_tab, lo + LA_Q, N_Q_HEAD, 0);
        apply_rope(act, cos_tab, sin_tab, lo + LA_K, N_KV_HEAD, 0);
        gqa_attn_fwd(act, lo);
        for (int i = 0; i < SEQ * D_MODEL; i++) {
            act[lo + LA_RES1 + i] = act[lo + LA_XIN + i];
        }
        linear_fwd(act, p, lo + LA_CTX, po + LP_WO, lo + LA_RES1, D_MODEL, D_MODEL, 1);
        rmsnorm_fwd(act, p, lo + LA_RES1, po + LP_RMS2_G, lo + LA_RMS2_INV, lo + LA_LN2);
        swiglu_fwd(act, p, lo, po, next_x);
    }
    rmsnorm_fwd(act, p, A_HFINAL, P_RMSF_G, A_RMSF_INV, A_LNF);
    linear_fwd(act, p, A_LNF, P_WLM, A_LOGITS, D_MODEL, VOCAB, 0);

    double loss = 0.0;
    for (int t = 0; t < SEQ; t++) {
        int lr = A_LOGITS + t * VOCAB;
        int pr = A_PROBS + t * VOCAB;
        int dlr = D_DLOGITS + t * VOCAB;
        double mx = act[lr];
        for (int v = 1; v < VOCAB; v++) {
            if (act[lr + v] > mx) mx = act[lr + v];
        }
        double sum = 0.0;
        for (int v = 0; v < VOCAB; v++) {
            double e = exp_approx(act[lr + v] - mx);
            act[pr + v] = e;
            sum = sum + e;
        }
        double inv_sum = 1.0 / sum;
        int tgt = seqs[seq_off + t + 1];
        for (int v = 0; v < VOCAB; v++) {
            double pv = act[pr + v] * inv_sum;
            act[pr + v] = pv;
            dact[dlr + v] = (pv - (v == tgt ? 1.0 : 0.0)) * INV_SEQ;
        }
        double pt = act[pr + tgt];
        loss = loss - log_approx(pt < 1.0e-30 ? 1.0e-30 : pt);
    }
    return loss * INV_SEQ;
}

static void backward_pass(double *dact, double *grad, const double *act, const double *p,
                          const double *cos_tab, const double *sin_tab,
                          const int *seqs, int seq_off) {
    for (int i = 0; i < N_PARAMS; i++) grad[i] = 0.0;
    linear_bwd(dact, grad, act, p, D_DLOGITS, A_LNF, P_WLM, D_DLNF, D_MODEL, VOCAB, 0);
    rmsnorm_bwd(dact, grad, act, p, D_DLNF, A_HFINAL, A_RMSF_INV, P_RMSF_G, D_DH, 0);

    for (int l = N_LAYERS - 1; l >= 0; l--) {
        int lo = A_LAYERS + l * LA_STRIDE;
        int po = P_LAYERS + l * L_STRIDE;
        swiglu_bwd(dact, grad, act, p, lo, po);
        rmsnorm_bwd(dact, grad, act, p, D_DLN2, lo + LA_RES1, lo + LA_RMS2_INV,
                    po + LP_RMS2_G, D_DH, 1);
        linear_bwd(dact, grad, act, p, D_DH, lo + LA_CTX, po + LP_WO, D_DCTX,
                   D_MODEL, D_MODEL, 0);
        gqa_attn_bwd(dact, act, lo);
        apply_rope(dact, cos_tab, sin_tab, D_DQ, N_Q_HEAD, 1);
        apply_rope(dact, cos_tab, sin_tab, D_DK, N_KV_HEAD, 1);
        linear_bwd(dact, grad, act, p, D_DQ, lo + LA_LN1, po + LP_WQ, D_DLN1,
                   D_MODEL, D_MODEL, 0);
        linear_bwd(dact, grad, act, p, D_DK, lo + LA_LN1, po + LP_WK, D_DLN1,
                   D_MODEL, D_KV, 1);
        linear_bwd(dact, grad, act, p, D_DV, lo + LA_LN1, po + LP_WV, D_DLN1,
                   D_MODEL, D_KV, 1);
        rmsnorm_bwd(dact, grad, act, p, D_DLN1, lo + LA_XIN, lo + LA_RMS1_INV,
                    po + LP_RMS1_G, D_DH, 1);
    }

    for (int t = 0; t < SEQ; t++) {
        int tok = seqs[seq_off + t];
        int tr = P_TOK_EMB + tok * D_MODEL;
        int dr = D_DH + t * D_MODEL;
        for (int d = 0; d < D_MODEL; d++) {
            grad[tr + d] = grad[tr + d] + dact[dr + d];
        }
    }
}

static void adamw_step(double *p, double *m, double *v, const double *grad,
                       double inv_bc1, double inv_bc2) {
    double decay = 1.0 - LR * WD;
    for (int i = 0; i < N_PARAMS; i++) {
        double g = grad[i];
        double mi = BETA1 * m[i] + (1.0 - BETA1) * g;
        double vi = BETA2 * v[i] + (1.0 - BETA2) * g * g;
        double mhat = mi * inv_bc1;
        double vhat = vi * inv_bc2;
        double base_p = is_norm_gamma(i) ? p[i] : p[i] * decay;
        p[i] = base_p - LR * mhat / (sqrt(vhat) + ADAM_EPS);
        m[i] = mi;
        v[i] = vi;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000LL) return def_val;
        acc = acc * 10LL + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000LL) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * BASE_STEPS;
    if (!validate_shapes(N_PARAMS, N_ACT, N_DACT, ROPE_LEN, N_SEQS * SEQ_STRIDE)) {
        fprintf(stderr, "invalid model shape configuration\n");
        return 1;
    }

    double *p = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *grad = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *m = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *v = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *act = (double *)calloc((size_t)N_ACT, sizeof(double));
    double *dact = (double *)calloc((size_t)N_DACT, sizeof(double));
    double *cos_tab = (double *)calloc((size_t)ROPE_LEN, sizeof(double));
    double *sin_tab = (double *)calloc((size_t)ROPE_LEN, sizeof(double));
    int *seqs = (int *)calloc((size_t)(N_SEQS * SEQ_STRIDE), sizeof(int));
    if (!p || !grad || !m || !v || !act || !dact || !cos_tab || !sin_tab || !seqs) {
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    init_params(p);
    init_rope(cos_tab, sin_tab);
    init_dataset(seqs);

    double b1_pow = 1.0;
    double b2_pow = 1.0;
    double init_loss = 0.0;
    double final_loss = 0.0;
    for (int step = 0; step < steps; step++) {
        int seq_off = (step % N_SEQS) * SEQ_STRIDE;
        double loss = forward_and_loss(act, dact, p, cos_tab, sin_tab, seqs, seq_off);
        backward_pass(dact, grad, act, p, cos_tab, sin_tab, seqs, seq_off);
        b1_pow = b1_pow * BETA1;
        b2_pow = b2_pow * BETA2;
        adamw_step(p, m, v, grad, 1.0 / (1.0 - b1_pow), 1.0 / (1.0 - b2_pow));
        if (step == 0) init_loss = loss;
        final_loss = loss;
    }

    double pl2 = 0.0;
    double gl2 = 0.0;
    H64 hp = h64_init();
    H64 hg = h64_init();
    H64 hm = h64_init();
    H64 hv = h64_init();
    for (int i = 0; i < N_PARAMS; i++) {
        double pi = p[i];
        double gi = grad[i];
        pl2 = pl2 + pi * pi;
        gl2 = gl2 + gi * gi;
        hp = fnv_f64(hp, pi);
        hg = fnv_f64(hg, gi);
        hm = fnv_f64(hm, m[i]);
        hv = fnv_f64(hv, v[i]);
    }
    double param_l2 = sqrt(pl2);
    double grad_l2 = sqrt(gl2);
    H64 h1 = fnv_u32(fnv_u32(fnv_u32(fnv_u32(h64_init(), hp.lo), hp.hi), hg.lo), hg.hi);
    H64 h2 = fnv_u32(fnv_u32(fnv_u32(fnv_u32(h1, hm.lo), hm.hi), hv.lo), hv.hi);
    H64 hall = fnv_f64(fnv_f64(fnv_f64(fnv_f64(h2, init_loss), final_loss), param_l2), grad_l2);

    printf("bench=transformer_rope_swiglu scale=%d steps=%d layers=%d seq=%d d_model=%d"
           " q_heads=%d kv_heads=%d ffn=%d vocab=%d params=%d\n",
           scale, steps, N_LAYERS, SEQ, D_MODEL, N_Q_HEAD, N_KV_HEAD, FFN_DIM, VOCAB, N_PARAMS);
    printf("metrics init_loss_e6=%lld final_loss_e6=%lld param_l2_e6=%lld grad_l2_e6=%lld\n",
           (long long)round_i64(init_loss * 1.0e6),
           (long long)round_i64(final_loss * 1.0e6),
           (long long)round_i64(param_l2 * 1.0e6),
           (long long)round_i64(grad_l2 * 1.0e6));
    printf("digest param_fnv64=%08x%08x grad_fnv64=%08x%08x m_fnv64=%08x%08x"
           " v_fnv64=%08x%08x all_fnv64=%08x%08x\n",
           hp.hi, hp.lo, hg.hi, hg.lo, hm.hi, hm.lo, hv.hi, hv.lo, hall.hi, hall.lo);

    free(p);
    free(grad);
    free(m);
    free(v);
    free(act);
    free(dact);
    free(cos_tab);
    free(sin_tab);
    free(seqs);
    return 0;
}
