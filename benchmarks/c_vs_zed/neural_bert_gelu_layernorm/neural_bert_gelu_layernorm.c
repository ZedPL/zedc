/*
 * Multi-Layer BERT Transformer Encoder (MHSA + LayerNorm + tanh-approx GELU MLP) Benchmark (C99).
 * Implements 2-layer Post-LN Transformer encoder forward + exact analytical backward pass with
 * 4-head bidirectional self-attention, LayerNorm, Hendrycks tanh-approx GELU FFN, mean-pooled
 * 4-class cross-entropy head, and mini-batch SGD updates with bit-exact IEEE-754 FNV-1a parity.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_LAYERS = 2,
    SEQ = 8,
    D = 16,
    HEADS = 4,
    DH = 4,
    DFF = 64,
    N_CLS = 4,
    BATCH = 4,
    N_SAMPLES = 16,
    LP_WQ = 0,
    LP_BQ = 256,
    LP_WK = 272,
    LP_BK = 528,
    LP_WV = 544,
    LP_BV = 800,
    LP_WO = 816,
    LP_BO = 1072,
    LP_G1 = 1088,
    LP_B1 = 1104,
    LP_W1 = 1120,
    LP_F1 = 2144,
    LP_W2 = 2208,
    LP_F2 = 3232,
    LP_G2 = 3248,
    LP_B2 = 3264,
    LP_STRIDE = 3280,
    P_WCLS = 6560,
    P_BCLS = 6624,
    N_PARAMS = 6628
};

enum {
    LA_X = 0,
    LA_Q = 128,
    LA_K = 256,
    LA_V = 384,
    LA_P = 512,
    LA_CTX = 768,
    LA_XH1 = 896,
    LA_RS1 = 1024,
    LA_H1 = 1032,
    LA_Z1 = 1160,
    LA_G = 1672,
    LA_XH2 = 2184,
    LA_RS2 = 2312,
    LA_STRIDE = 2320,
    WS_OUT = 4640,
    WS_POOL = 4768,
    WS_PROB = 4784,
    WS_DCUR = 4788,
    WS_DNXT = 4916,
    WS_DQ = 5044,
    WS_DK = 5172,
    WS_DV = 5300,
    WS_DCTX = 5428,
    WS_DZ1 = 5556,
    WS_DP = 6068,
    WS_LEN = 6076
};

static const double LN_EPS = 1.0e-5;
static const double GELU_C0 = 0.7978845608028654;
static const double GELU_C1 = 0.044715;
static const double SGD_LR = 0.06;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static int64_t qr(double x, double sc) {
    double v = x * sc;
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((s * 1664525u + 1013904223u) & 0xffffffffu);
}

static double lcg_unit(uint32_t s) {
    return ((double)(s >> 8) / 16777216.0) * 2.0 - 1.0;
}

static U64 fnv_u32(U64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t xlo = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t plo = xlo * 435u;
        uint64_t nhi = ((uint64_t)h.hi * 435u + (xlo & 16777215u) * 256u + (plo >> 32)) & 0xffffffffu;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(plo & 0xffffffffu);
    }
    return h;
}

static U64 fnv_f64(U64 h, double x) {
    uint32_t whi = 0u, wlo = 0u;
    if (x != 0.0) {
        double m = x < 0.0 ? 0.0 - x : x;
        int e = 1023;
        while ((m >= 2.0 && e < 2046) || (m > 0.0 && m < 1.0 && e > 0)) {
            int up = m >= 2.0;
            m = up ? m * 0.5 : m * 2.0;
            e = up ? e + 1 : e - 1;
        }
        double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
        uint32_t mhi = ((uint32_t)(int64_t)t) & 1048575u;
        uint32_t sb = x < 0.0 ? 2147483648u : 0u;
        uint32_t lo_i = ((uint32_t)(int64_t)((t - (double)mhi) * 4294967296.0)) & 0xffffffffu;
        whi = sb + (uint32_t)e * 1048576u + mhi;
        wlo = lo_i;
    }
    return fnv_u32(fnv_u32(h, wlo), whi);
}

static U64 fnv_arr(const double *a, int len) {
    U64 h = {3421674724u, 2216829733u};
    for (int i = 0; i < len; i++) {
        h = fnv_f64(h, a[i]);
    }
    return h;
}

static double poly_exp(double x) {
    if (x < -40.0) return 0.0;
    int64_t k = qr(x, 1.442695040888963407359924681001892137);
    double r = x - (double)k * 0.693147180559945309417232121458176568;
    double p3 = 1.0 + r * (1.0 / 6.0) * (1.0 + r * (1.0 / 7.0) * (1.0 + r * (1.0 / 8.0) * (1.0 + r * (1.0 / 9.0))));
    double p6 = 1.0 + r * (1.0 / 3.0) * (1.0 + r * (1.0 / 4.0) * (1.0 + r * (1.0 / 5.0) * p3));
    double p = 1.0 + r * (1.0 + r * 0.5 * p6);
    int64_t n = k < 0 ? 0 - k : k;
    double f = k < 0 ? 0.5 : 2.0;
    for (int64_t i = 0; i < n; i++) {
        p = p * f;
    }
    return p;
}

static double poly_tanh(double x) {
    if (x > 20.0) return 1.0;
    if (x < -20.0) return -1.0;
    if (x >= 0.0) {
        double e = poly_exp(0.0 - 2.0 * x);
        return (1.0 - e) / (1.0 + e);
    }
    double e = poly_exp(2.0 * x);
    return (e - 1.0) / (e + 1.0);
}

static double poly_log(double x) {
    double m = x;
    int k = 0;
    while (m > 1.4142135623730951 || m < 0.7071067811865476) {
        int hi = m > 1.4142135623730951;
        m = hi ? m * 0.5 : m * 2.0;
        k = hi ? k + 1 : k - 1;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double q = 1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * (1.0 / 9.0 + t2 * (1.0 / 11.0)));
    return 2.0 * t * (1.0 + t2 * (1.0 / 3.0 + t2 * q)) + (double)k * 0.693147180559945309417232121458176568;
}

static void build_dataset(double *xs, int *ys) {
    uint32_t rng = 20261224u;
    for (int idx = 0; idx < N_SAMPLES * SEQ * D; idx++) {
        int s = idx / 128;
        int t = (idx / 16) % 8;
        int d = idx % 16;
        int y = s % 4;
        int blk = d / 4;
        int pos = d % 4;
        rng = lcg_next(rng);
        double sig = 0.0;
        if (blk == y) {
            sig = ((pos + t) % 2 == 0) ? 0.55 : 0.25;
        } else if ((blk + 1) % 4 == y) {
            sig = (t >= 4) ? -0.30 : 0.15;
        }
        double pe = 0.10 * (double)(t - 3) * (d % 2 == 0 ? 1.0 : -1.0);
        xs[idx] = sig + pe + 0.50 * lcg_unit(rng);
    }
    for (int s = 0; s < N_SAMPLES; s++) {
        ys[s] = s % 4;
    }
}

static void init_params(double *p) {
    uint32_t rng = 31415926u;
    for (int i = 0; i < N_PARAMS; i++) {
        p[i] = 0.0;
    }
    for (int l = 0; l < N_LAYERS; l++) {
        int po = l * LP_STRIDE;
        for (int i = 0; i < 256; i++) {
            rng = lcg_next(rng);
            p[po + LP_WQ + i] = lcg_unit(rng) * 0.18;
            rng = lcg_next(rng);
            p[po + LP_WK + i] = lcg_unit(rng) * 0.18;
            rng = lcg_next(rng);
            p[po + LP_WV + i] = lcg_unit(rng) * 0.18;
            rng = lcg_next(rng);
            p[po + LP_WO + i] = lcg_unit(rng) * 0.18;
        }
        for (int i = 0; i < D; i++) {
            p[po + LP_G1 + i] = 1.0;
            p[po + LP_G2 + i] = 1.0;
        }
        for (int i = 0; i < D * DFF; i++) {
            rng = lcg_next(rng);
            p[po + LP_W1 + i] = lcg_unit(rng) * 0.14;
            rng = lcg_next(rng);
            p[po + LP_W2 + i] = lcg_unit(rng) * 0.14;
        }
    }
    for (int i = 0; i < N_CLS * D; i++) {
        rng = lcg_next(rng);
        p[P_WCLS + i] = lcg_unit(rng) * 0.20;
    }
}

static void lin_fwd(double *ws, int x_off, const double *p, int w_off, int b_off,
                    int out_off, int m, int k, int n) {
    for (int t = 0; t < m; t++) {
        for (int j = 0; j < n; j++) {
            double acc = p[b_off + j];
            for (int i = 0; i < k; i++) {
                acc = acc + ws[x_off + t * k + i] * p[w_off + i * n + j];
            }
            ws[out_off + t * n + j] = acc;
        }
    }
}

static void lin_bwd_w(const double *ws, int x_off, int dy_off, double *g,
                      int dw_off, int db_off, int m, int k, int n) {
    for (int j = 0; j < n; j++) {
        double sb = g[db_off + j];
        for (int t = 0; t < m; t++) {
            sb = sb + ws[dy_off + t * n + j];
        }
        g[db_off + j] = sb;
    }
    for (int i = 0; i < k; i++) {
        for (int j = 0; j < n; j++) {
            double acc = g[dw_off + i * n + j];
            for (int t = 0; t < m; t++) {
                acc = acc + ws[x_off + t * k + i] * ws[dy_off + t * n + j];
            }
            g[dw_off + i * n + j] = acc;
        }
    }
}

static void lin_bwd_x(double *ws, int dy_off, const double *p, int w_off,
                      int dx_off, int m, int k, int n, int acc_flag) {
    for (int t = 0; t < m; t++) {
        for (int i = 0; i < k; i++) {
            double acc = acc_flag != 0 ? ws[dx_off + t * k + i] : 0.0;
            for (int j = 0; j < n; j++) {
                acc = acc + ws[dy_off + t * n + j] * p[w_off + i * n + j];
            }
            ws[dx_off + t * k + i] = acc;
        }
    }
}

static void layernorm_fwd(double *ws, int res_off, int sub_off, const double *p,
                          int g_off, int b_off, int xh_off, int rs_off, int out_off) {
    for (int t = 0; t < SEQ; t++) {
        double mu = 0.0;
        for (int d = 0; d < D; d++) {
            mu = mu + (ws[res_off + t * D + d] + ws[sub_off + t * D + d]);
        }
        mu = mu * (1.0 / 16.0);
        double var = 0.0;
        for (int d = 0; d < D; d++) {
            double diff = (ws[res_off + t * D + d] + ws[sub_off + t * D + d]) - mu;
            var = var + diff * diff;
        }
        double rstd = 1.0 / sqrt(var * (1.0 / 16.0) + LN_EPS);
        ws[rs_off + t] = rstd;
        for (int d = 0; d < D; d++) {
            double xh = ((ws[res_off + t * D + d] + ws[sub_off + t * D + d]) - mu) * rstd;
            ws[xh_off + t * D + d] = xh;
            ws[out_off + t * D + d] = p[g_off + d] * xh + p[b_off + d];
        }
    }
}

static void layernorm_bwd(double *ws, int dy_off, int xh_off, int rs_off, const double *p,
                          int g_off, int dx_off, double *g, int dg_off, int db_off) {
    for (int t = 0; t < SEQ; t++) {
        double s1 = 0.0;
        double s2 = 0.0;
        for (int d = 0; d < D; d++) {
            double dy = ws[dy_off + t * D + d];
            double xh = ws[xh_off + t * D + d];
            g[dg_off + d] = g[dg_off + d] + dy * xh;
            g[db_off + d] = g[db_off + d] + dy;
            double dxh = dy * p[g_off + d];
            s1 = s1 + dxh;
            s2 = s2 + dxh * xh;
        }
        double sc = ws[rs_off + t] * (1.0 / 16.0);
        for (int d = 0; d < D; d++) {
            double dxh = ws[dy_off + t * D + d] * p[g_off + d];
            ws[dx_off + t * D + d] = sc * (16.0 * dxh - s1 - ws[xh_off + t * D + d] * s2);
        }
    }
}

static void mhsa_fwd(double *ws, int ao) {
    for (int h = 0; h < HEADS; h++) {
        int hd = h * DH;
        for (int t = 0; t < SEQ; t++) {
            int prow = ao + LA_P + h * 64 + t * 8;
            double mx = -1.0e30;
            for (int s = 0; s < SEQ; s++) {
                double dot = 0.0;
                for (int k = 0; k < DH; k++) {
                    dot = dot + ws[ao + LA_Q + t * D + hd + k] * ws[ao + LA_K + s * D + hd + k];
                }
                double sc = dot * 0.5;
                ws[prow + s] = sc;
                if (sc > mx) mx = sc;
            }
            double sum = 0.0;
            for (int s = 0; s < SEQ; s++) {
                double e = poly_exp(ws[prow + s] - mx);
                ws[prow + s] = e;
                sum = sum + e;
            }
            double inv = 1.0 / sum;
            for (int s = 0; s < SEQ; s++) {
                ws[prow + s] = ws[prow + s] * inv;
            }
            for (int k = 0; k < DH; k++) {
                double acc = 0.0;
                for (int s = 0; s < SEQ; s++) {
                    acc = acc + ws[prow + s] * ws[ao + LA_V + s * D + hd + k];
                }
                ws[ao + LA_CTX + t * D + hd + k] = acc;
            }
        }
    }
}

static void mhsa_bwd(double *ws, int ao) {
    for (int i = 0; i < SEQ * D; i++) {
        ws[WS_DQ + i] = 0.0;
        ws[WS_DK + i] = 0.0;
        ws[WS_DV + i] = 0.0;
    }
    for (int h = 0; h < HEADS; h++) {
        int hd = h * DH;
        for (int t = 0; t < SEQ; t++) {
            int prow = ao + LA_P + h * 64 + t * 8;
            double dot_p = 0.0;
            for (int s = 0; s < SEQ; s++) {
                double pv = ws[prow + s];
                double dp = 0.0;
                for (int k = 0; k < DH; k++) {
                    double dc = ws[WS_DCTX + t * D + hd + k];
                    dp = dp + dc * ws[ao + LA_V + s * D + hd + k];
                    ws[WS_DV + s * D + hd + k] = ws[WS_DV + s * D + hd + k] + pv * dc;
                }
                ws[WS_DP + s] = dp;
                dot_p = dot_p + pv * dp;
            }
            for (int s = 0; s < SEQ; s++) {
                double ds = ws[prow + s] * (ws[WS_DP + s] - dot_p) * 0.5;
                for (int k = 0; k < DH; k++) {
                    ws[WS_DQ + t * D + hd + k] =
                        ws[WS_DQ + t * D + hd + k] + ds * ws[ao + LA_K + s * D + hd + k];
                    ws[WS_DK + s * D + hd + k] =
                        ws[WS_DK + s * D + hd + k] + ds * ws[ao + LA_Q + t * D + hd + k];
                }
            }
        }
    }
}

static void gelu_fwd(double *ws, int z_off, int g_off) {
    for (int i = 0; i < SEQ * DFF; i++) {
        double z = ws[z_off + i];
        double a = GELU_C0 * (z + GELU_C1 * z * z * z);
        double th = poly_tanh(a);
        ws[g_off + i] = 0.5 * z * (1.0 + th);
    }
}

static void gelu_bwd(double *ws, int z_off, int dy_off, const double *p, int w2_off, int dz_off) {
    for (int t = 0; t < SEQ; t++) {
        for (int j = 0; j < DFF; j++) {
            double dg = 0.0;
            for (int d = 0; d < D; d++) {
                dg = dg + ws[dy_off + t * D + d] * p[w2_off + j * D + d];
            }
            double z = ws[z_off + t * DFF + j];
            double z2 = z * z;
            double a = GELU_C0 * (z + GELU_C1 * z2 * z);
            double th = poly_tanh(a);
            double sech2 = 1.0 - th * th;
            double da = GELU_C0 * (1.0 + 3.0 * GELU_C1 * z2);
            double dgelu = 0.5 * (1.0 + th) + 0.5 * z * sech2 * da;
            ws[dz_off + t * DFF + j] = dg * dgelu;
        }
    }
}

static double fwd_sample(const double *xs, int s, int y, const double *p, double *ws, int *pred_ok) {
    for (int i = 0; i < SEQ * D; i++) {
        ws[LA_X + i] = xs[s * SEQ * D + i];
    }
    for (int l = 0; l < N_LAYERS; l++) {
        int po = l * LP_STRIDE;
        int ao = l * LA_STRIDE;
        int nxt = (l + 1 < N_LAYERS) ? (l + 1) * LA_STRIDE + LA_X : WS_OUT;
        lin_fwd(ws, ao + LA_X, p, po + LP_WQ, po + LP_BQ, ao + LA_Q, SEQ, D, D);
        lin_fwd(ws, ao + LA_X, p, po + LP_WK, po + LP_BK, ao + LA_K, SEQ, D, D);
        lin_fwd(ws, ao + LA_X, p, po + LP_WV, po + LP_BV, ao + LA_V, SEQ, D, D);
        mhsa_fwd(ws, ao);
        lin_fwd(ws, ao + LA_CTX, p, po + LP_WO, po + LP_BO, WS_DCUR, SEQ, D, D);
        layernorm_fwd(ws, ao + LA_X, WS_DCUR, p, po + LP_G1, po + LP_B1,
                      ao + LA_XH1, ao + LA_RS1, ao + LA_H1);
        lin_fwd(ws, ao + LA_H1, p, po + LP_W1, po + LP_F1, ao + LA_Z1, SEQ, D, DFF);
        gelu_fwd(ws, ao + LA_Z1, ao + LA_G);
        lin_fwd(ws, ao + LA_G, p, po + LP_W2, po + LP_F2, WS_DCUR, SEQ, DFF, D);
        layernorm_fwd(ws, ao + LA_H1, WS_DCUR, p, po + LP_G2, po + LP_B2,
                      ao + LA_XH2, ao + LA_RS2, nxt);
    }
    for (int d = 0; d < D; d++) {
        double acc = 0.0;
        for (int t = 0; t < SEQ; t++) {
            acc = acc + ws[WS_OUT + t * D + d];
        }
        ws[WS_POOL + d] = acc * (1.0 / 8.0);
    }
    double logits[4];
    double mx = -1.0e30;
    int best = 0;
    for (int c = 0; c < N_CLS; c++) {
        double acc = p[P_BCLS + c];
        for (int d = 0; d < D; d++) {
            acc = acc + ws[WS_POOL + d] * p[P_WCLS + c * D + d];
        }
        logits[c] = acc;
        if (c == 0 || acc > mx) {
            mx = acc;
            best = c;
        }
    }
    double sum = 0.0;
    for (int c = 0; c < N_CLS; c++) {
        double e = poly_exp(logits[c] - mx);
        ws[WS_PROB + c] = e;
        sum = sum + e;
    }
    for (int c = 0; c < N_CLS; c++) {
        ws[WS_PROB + c] = ws[WS_PROB + c] / sum;
    }
    *pred_ok = (best == y) ? 1 : 0;
    return 0.0 - poly_log(ws[WS_PROB + y] + 1.0e-12);
}

static void bwd_sample(int y, double loss_scale, const double *p, double *ws, double *g) {
    double dpool[16];
    for (int d = 0; d < D; d++) {
        dpool[d] = 0.0;
    }
    for (int c = 0; c < N_CLS; c++) {
        double dl = (ws[WS_PROB + c] - (c == y ? 1.0 : 0.0)) * loss_scale;
        g[P_BCLS + c] = g[P_BCLS + c] + dl;
        for (int d = 0; d < D; d++) {
            g[P_WCLS + c * D + d] = g[P_WCLS + c * D + d] + dl * ws[WS_POOL + d];
            dpool[d] = dpool[d] + dl * p[P_WCLS + c * D + d];
        }
    }
    for (int t = 0; t < SEQ; t++) {
        for (int d = 0; d < D; d++) {
            ws[WS_DCUR + t * D + d] = dpool[d] * (1.0 / 8.0);
        }
    }
    for (int l = N_LAYERS - 1; l >= 0; l--) {
        int po = l * LP_STRIDE;
        int ao = l * LA_STRIDE;
        layernorm_bwd(ws, WS_DCUR, ao + LA_XH2, ao + LA_RS2, p, po + LP_G2,
                      WS_DNXT, g, po + LP_G2, po + LP_B2);
        lin_bwd_w(ws, ao + LA_G, WS_DNXT, g, po + LP_W2, po + LP_F2, SEQ, DFF, D);
        gelu_bwd(ws, ao + LA_Z1, WS_DNXT, p, po + LP_W2, WS_DZ1);
        lin_bwd_w(ws, ao + LA_H1, WS_DZ1, g, po + LP_W1, po + LP_F1, SEQ, D, DFF);
        lin_bwd_x(ws, WS_DZ1, p, po + LP_W1, WS_DNXT, SEQ, D, DFF, 1);
        layernorm_bwd(ws, WS_DNXT, ao + LA_XH1, ao + LA_RS1, p, po + LP_G1,
                      WS_DCUR, g, po + LP_G1, po + LP_B1);
        lin_bwd_w(ws, ao + LA_CTX, WS_DCUR, g, po + LP_WO, po + LP_BO, SEQ, D, D);
        lin_bwd_x(ws, WS_DCUR, p, po + LP_WO, WS_DCTX, SEQ, D, D, 0);
        mhsa_bwd(ws, ao);
        lin_bwd_w(ws, ao + LA_X, WS_DQ, g, po + LP_WQ, po + LP_BQ, SEQ, D, D);
        lin_bwd_w(ws, ao + LA_X, WS_DK, g, po + LP_WK, po + LP_BK, SEQ, D, D);
        lin_bwd_w(ws, ao + LA_X, WS_DV, g, po + LP_WV, po + LP_BV, SEQ, D, D);
        if (l > 0) {
            lin_bwd_x(ws, WS_DQ, p, po + LP_WQ, WS_DCUR, SEQ, D, D, 1);
            lin_bwd_x(ws, WS_DK, p, po + LP_WK, WS_DCUR, SEQ, D, D, 1);
            lin_bwd_x(ws, WS_DV, p, po + LP_WV, WS_DCUR, SEQ, D, D, 1);
        }
    }
}

static double eval_all(const double *xs, const int *ys, const double *p, double *ws, int *acc_out) {
    double ls = 0.0;
    int acc = 0;
    for (int s = 0; s < N_SAMPLES; s++) {
        int ok = 0;
        ls = ls + fwd_sample(xs, s, ys[s], p, ws, &ok);
        acc = acc + ok;
    }
    *acc_out = acc;
    return ls * (1.0 / 16.0);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    int64_t acc = 0;
    if (s[0] == '\0') return 1;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000) return 1;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int steps = scale * 8;
    double *xs = (double *)malloc((size_t)(N_SAMPLES * SEQ * D) * sizeof(double));
    int *ys = (int *)malloc((size_t)N_SAMPLES * sizeof(int));
    double *p = (double *)malloc((size_t)N_PARAMS * sizeof(double));
    double *g = (double *)malloc((size_t)N_PARAMS * sizeof(double));
    double *ws = (double *)malloc((size_t)WS_LEN * sizeof(double));
    build_dataset(xs, ys);
    init_params(p);
    int acc_before = 0;
    double loss_before = eval_all(xs, ys, p, ws, &acc_before);
    U64 lh = {3421674724u, 2216829733u};
    for (int step = 0; step < steps; step++) {
        for (int i = 0; i < N_PARAMS; i++) {
            g[i] = 0.0;
        }
        int b_start = (step % 4) * BATCH;
        double bls = 0.0;
        for (int b = 0; b < BATCH; b++) {
            int ok = 0;
            bls = bls + fwd_sample(xs, b_start + b, ys[b_start + b], p, ws, &ok) * 0.25;
            bwd_sample(ys[b_start + b], 0.25, p, ws, g);
        }
        lh = fnv_f64(lh, bls);
        for (int i = 0; i < N_PARAMS; i++) {
            p[i] = p[i] - SGD_LR * g[i];
        }
    }
    int acc_after = 0;
    double loss_after = eval_all(xs, ys, p, ws, &acc_after);
    U64 wh = fnv_arr(p, N_PARAMS);
    U64 gh = fnv_arr(g, N_PARAMS);
    printf("neural_bert_gelu_layernorm scale=%d steps=%d layers=%d seq=%d d=%d heads=%d dff=%d params=%d\n",
           scale, steps, N_LAYERS, SEQ, D, HEADS, DFF, N_PARAMS);
    printf("metrics loss_before_e6=%lld loss_after_e6=%lld acc_before=%d/%d acc_after=%d/%d\n",
           (long long)qr(loss_before, 1.0e6), (long long)qr(loss_after, 1.0e6),
           acc_before, N_SAMPLES, acc_after, N_SAMPLES);
    printf("checksum loss_fnv64=%08x%08x w_fnv64=%08x%08x g_fnv64=%08x%08x\n",
           lh.hi, lh.lo, wh.hi, wh.lo, gh.hi, gh.lo);
    free(xs);
    free(ys);
    free(p);
    free(g);
    free(ws);
    return 0;
}
