/*
 * Gemma-Style Transformer Forward Pass Benchmark (C99 reference).
 *
 * 4-layer Gemma-2-style causal Transformer with sqrt(d_model) embedding scaling,
 * zero-centered Gemma RMSNorm (1 + w) pre/post attention and pre/post FFN,
 * Grouped-Query Attention (8 Q heads, 2 KV heads, head_dim=8) with RoPE rotary
 * position embeddings and attention logit soft-capping (cap=50), SwiGLU FFN
 * (d_model=64, d_ff=192), and tied LM head with final logit soft-capping (cap=30).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_LAYERS = 4,
    SEQ_LEN = 32,
    D_MODEL = 64,
    N_Q_HEADS = 8,
    N_KV_HEADS = 2,
    GQA_GROUP = 4,
    HEAD_DIM = 8,
    HALF_HD = 4,
    KV_DIM = 16,
    D_FF = 192,
    VOCAB = 128,

    P_EMB = 0,
    P_LAYERS = 8192,
    L_RMS_IN = 0,
    L_WQ = 64,
    L_WK = 4160,
    L_WV = 5184,
    L_WO = 6208,
    L_RMS_PA = 10304,
    L_RMS_FF = 10368,
    L_WGATE = 10432,
    L_WUP = 22720,
    L_WDOWN = 35008,
    L_RMS_PF = 47296,
    LAYER_STRIDE = 47360,
    P_RMS_FINAL = 197632,
    P_TOTAL = 197696,

    WS_X = 0,
    WS_XN = 2048,
    WS_Q = 4096,
    WS_K = 6144,
    WS_V = 6656,
    WS_ATTN = 7168,
    WS_PROJ = 9216,
    WS_SCR = 11264,
    WS_FF = 11296,
    WS_LOGITS = 11488,
    WS_TOTAL = 11616
};

static const double RMS_EPS = 1.0e-6;
static const double ATTN_CAP = 50.0;
static const double LOGIT_CAP = 30.0;
static const double LN_10000 = 9.21034037197618273607;
static const double INV_PIO2 = 0.63661977236758134308;
static const double PIO2_HI = 1.57079632673412561417;
static const double PIO2_LO = 6.07710050650619224932e-11;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static int64_t qr(double x, double sc) {
    double v = x * sc;
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)(((uint64_t)s * 1664525ULL + 1013904223ULL) & 0xFFFFFFFFULL);
}

static double lcg_unit(uint32_t s) {
    return ((double)(s >> 8) / 16777216.0) * 2.0 - 1.0;
}

static U64 fnv_u32(U64 h, uint32_t v) {
    for (int k = 0; k < 4; ++k) {
        uint64_t xlo = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255U));
        uint64_t plo = xlo * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    }
    return h;
}

static U64 fnv_f64(U64 h, double x) {
    uint32_t whi = 0, wlo = 0;
    if (x != 0.0) {
        double m = x < 0.0 ? 0.0 - x : x;
        int e = 1023;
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
        int64_t ti = (int64_t)t;
        uint32_t mhi = (uint32_t)(ti & 1048575);
        uint32_t sb = x < 0.0 ? 2147483648U : 0U;
        int64_t lo_i = (int64_t)((t - (double)mhi) * 4294967296.0);
        whi = sb + (uint32_t)e * 1048576U + mhi;
        wlo = (uint32_t)(lo_i & 0xFFFFFFFFLL);
    }
    return fnv_u32(fnv_u32(h, wlo), whi);
}

static double poly_exp(double x) {
    if (x < -40.0) return 0.0;
    if (x > 40.0) return 2.35385266837019985e17;
    int64_t k = qr(x, 1.442695040888963407359924681001892137);
    double r = x - (double)k * 0.693147180559945309417232121458176568;
    double p3 = 1.0 + r * (1.0 / 6.0) * (1.0 + r * (1.0 / 7.0) * (1.0 + r * (1.0 / 8.0) * (1.0 + r * (1.0 / 9.0))));
    double p6 = 1.0 + r * (1.0 / 3.0) * (1.0 + r * (1.0 / 4.0) * (1.0 + r * (1.0 / 5.0) * p3));
    double p = 1.0 + r * (1.0 + r * 0.5 * p6);
    int64_t n = k < 0 ? 0 - k : k;
    double f = k < 0 ? 0.5 : 2.0;
    for (int64_t i = 0; i < n; ++i) p = p * f;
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
    int64_t k = 0;
    while (m > 1.4142135623730951 || m < 0.7071067811865476) {
        if (m > 1.4142135623730951) {
            m = m * 0.5;
            k = k + 1;
        } else {
            m = m * 2.0;
            k = k - 1;
        }
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double q = 1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * (1.0 / 9.0 + t2 * (1.0 / 11.0)));
    return 2.0 * t * (1.0 + t2 * (1.0 / 3.0 + t2 * q)) + (double)k * 0.693147180559945309417232121458176568;
}

static void fast_sincos(double theta, double *out_c, double *out_s) {
    int64_t k = qr(theta, INV_PIO2);
    double r = theta - (double)k * PIO2_HI - (double)k * PIO2_LO;
    double r2 = r * r;
    double sr_hi = 1.0 / 362880.0 + r2 * (-1.0 / 39916800.0 + r2 * (1.0 / 6227020800.0));
    double sr = r * (1.0 + r2 * (-1.0 / 6.0 + r2 * (1.0 / 120.0 + r2 * (-1.0 / 5040.0 + r2 * sr_hi))));
    double cr_hi = 1.0 / 40320.0 + r2 * (-1.0 / 3628800.0 + r2 * (1.0 / 479001600.0));
    double cr = 1.0 + r2 * (-0.5 + r2 * (1.0 / 24.0 + r2 * (-1.0 / 720.0 + r2 * cr_hi)));
    int64_t q = k & 3;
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

static double silu(double g) {
    if (g < -40.0) return 0.0;
    if (g > 40.0) return g;
    return g / (1.0 + poly_exp(0.0 - g));
}

static double dot_slice(const double *a, int a0, const double *b, int b0, int n) {
    double acc = 0.0;
    for (int k = 0; k < n; ++k) acc = acc + a[a0 + k] * b[b0 + k];
    return acc;
}

static void init_params(double *p) {
    uint32_t rng = 20261224U;
    for (int i = 0; i < P_EMB + VOCAB * D_MODEL; ++i) {
        rng = lcg_next(rng);
        p[i] = lcg_unit(rng) * 0.08;
    }
    for (int l = 0; l < N_LAYERS; ++l) {
        int lo = P_LAYERS + l * LAYER_STRIDE;
        for (int i = 0; i < LAYER_STRIDE; ++i) {
            rng = lcg_next(rng);
            double sc = 0.09;
            if (i < L_WQ || (i >= L_RMS_PA && i < L_WGATE) || i >= L_RMS_PF) {
                sc = 0.05;
            } else if (i >= L_WGATE) {
                sc = 0.07;
            }
            p[lo + i] = lcg_unit(rng) * sc;
        }
    }
    for (int i = 0; i < D_MODEL; ++i) {
        rng = lcg_next(rng);
        p[P_RMS_FINAL + i] = lcg_unit(rng) * 0.05;
    }
}

static void init_rope(double *cos_tab, double *sin_tab) {
    for (int t = 0; t < SEQ_LEN; ++t) {
        for (int j = 0; j < HALF_HD; ++j) {
            double inv_freq = poly_exp(0.0 - LN_10000 * (double)(2 * j) / (double)HEAD_DIM);
            double c = 0.0, s = 0.0;
            fast_sincos((double)t * inv_freq, &c, &s);
            cos_tab[t * HALF_HD + j] = c;
            sin_tab[t * HALF_HD + j] = s;
        }
    }
}

static void gemma_rmsnorm_seq(double *ws, const double *p, int in_off, int w_off, int out_off) {
    for (int t = 0; t < SEQ_LEN; ++t) {
        int io = in_off + t * D_MODEL;
        int oo = out_off + t * D_MODEL;
        double ss = 0.0;
        for (int d = 0; d < D_MODEL; ++d) {
            double v = ws[io + d];
            ss = ss + v * v;
        }
        double inv = 1.0 / sqrt(ss * (1.0 / (double)D_MODEL) + RMS_EPS);
        for (int d = 0; d < D_MODEL; ++d) {
            ws[oo + d] = ws[io + d] * inv * (1.0 + p[w_off + d]);
        }
    }
}

static void gemma_rmsnorm_res(double *ws, const double *p, int proj_off, int w_off, int x_off) {
    for (int t = 0; t < SEQ_LEN; ++t) {
        int po = proj_off + t * D_MODEL;
        int xo = x_off + t * D_MODEL;
        double ss = 0.0;
        for (int d = 0; d < D_MODEL; ++d) {
            double v = ws[po + d];
            ss = ss + v * v;
        }
        double inv = 1.0 / sqrt(ss * (1.0 / (double)D_MODEL) + RMS_EPS);
        for (int d = 0; d < D_MODEL; ++d) {
            ws[xo + d] = ws[xo + d] + ws[po + d] * inv * (1.0 + p[w_off + d]);
        }
    }
}

static void linear_seq(double *ws, const double *p, int in_off, int w_off, int out_off, int in_d, int out_d) {
    for (int t = 0; t < SEQ_LEN; ++t) {
        int io = in_off + t * in_d;
        int oo = out_off + t * out_d;
        for (int o = 0; o < out_d; ++o) {
            ws[oo + o] = dot_slice(ws, io, p, w_off + o * in_d, in_d);
        }
    }
}

static void apply_rope_seq(double *ws, const double *cos_tab, const double *sin_tab, int base_off, int n_heads) {
    int stride = n_heads * HEAD_DIM;
    for (int t = 0; t < SEQ_LEN; ++t) {
        int ro = t * HALF_HD;
        for (int h = 0; h < n_heads; ++h) {
            int ho = base_off + t * stride + h * HEAD_DIM;
            for (int j = 0; j < HALF_HD; ++j) {
                double c = cos_tab[ro + j];
                double s = sin_tab[ro + j];
                double u = ws[ho + j];
                double w = ws[ho + HALF_HD + j];
                ws[ho + j] = u * c - w * s;
                ws[ho + HALF_HD + j] = w * c + u * s;
            }
        }
    }
}

static void gqa_causal_attn(double *ws, double inv_sqrt_hd) {
    for (int t = 0; t < SEQ_LEN; ++t) {
        for (int hq = 0; hq < N_Q_HEADS; ++hq) {
            int hkv = hq / GQA_GROUP;
            int qo = WS_Q + t * D_MODEL + hq * HEAD_DIM;
            double max_s = -1.0e30;
            for (int u = 0; u <= t; ++u) {
                int ko = WS_K + u * KV_DIM + hkv * HEAD_DIM;
                double raw = dot_slice(ws, qo, ws, ko, HEAD_DIM) * inv_sqrt_hd;
                double sc = ATTN_CAP * poly_tanh(raw * (1.0 / ATTN_CAP));
                ws[WS_SCR + u] = sc;
                if (sc > max_s) max_s = sc;
            }
            double sum_e = 0.0;
            for (int u = 0; u <= t; ++u) {
                double e = poly_exp(ws[WS_SCR + u] - max_s);
                ws[WS_SCR + u] = e;
                sum_e = sum_e + e;
            }
            double inv_e = 1.0 / sum_e;
            int ao = WS_ATTN + t * D_MODEL + hq * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; ++d) ws[ao + d] = 0.0;
            for (int u = 0; u <= t; ++u) {
                double pr = ws[WS_SCR + u] * inv_e;
                int vo = WS_V + u * KV_DIM + hkv * HEAD_DIM;
                for (int d = 0; d < HEAD_DIM; ++d) {
                    ws[ao + d] = ws[ao + d] + pr * ws[vo + d];
                }
            }
        }
    }
}

static void swiglu_ffn_seq(double *ws, const double *p, int lo) {
    for (int t = 0; t < SEQ_LEN; ++t) {
        int xo = WS_XN + t * D_MODEL;
        for (int j = 0; j < D_FF; ++j) {
            double g = dot_slice(ws, xo, p, lo + L_WGATE + j * D_MODEL, D_MODEL);
            double u = dot_slice(ws, xo, p, lo + L_WUP + j * D_MODEL, D_MODEL);
            ws[WS_FF + j] = silu(g) * u;
        }
        int po = WS_PROJ + t * D_MODEL;
        for (int o = 0; o < D_MODEL; ++o) {
            ws[po + o] = dot_slice(ws, WS_FF, p, lo + L_WDOWN + o * D_FF, D_FF);
        }
    }
}

static void run_layer(double *ws, const double *p, const double *cos_tab, const double *sin_tab,
                      int l, double inv_sqrt_hd) {
    int lo = P_LAYERS + l * LAYER_STRIDE;
    gemma_rmsnorm_seq(ws, p, WS_X, lo + L_RMS_IN, WS_XN);
    linear_seq(ws, p, WS_XN, lo + L_WQ, WS_Q, D_MODEL, D_MODEL);
    linear_seq(ws, p, WS_XN, lo + L_WK, WS_K, D_MODEL, KV_DIM);
    linear_seq(ws, p, WS_XN, lo + L_WV, WS_V, D_MODEL, KV_DIM);
    apply_rope_seq(ws, cos_tab, sin_tab, WS_Q, N_Q_HEADS);
    apply_rope_seq(ws, cos_tab, sin_tab, WS_K, N_KV_HEADS);
    gqa_causal_attn(ws, inv_sqrt_hd);
    linear_seq(ws, p, WS_ATTN, lo + L_WO, WS_PROJ, D_MODEL, D_MODEL);
    gemma_rmsnorm_res(ws, p, WS_PROJ, lo + L_RMS_PA, WS_X);
    gemma_rmsnorm_seq(ws, p, WS_X, lo + L_RMS_FF, WS_XN);
    swiglu_ffn_seq(ws, p, lo);
    gemma_rmsnorm_res(ws, p, WS_PROJ, lo + L_RMS_PF, WS_X);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    int64_t acc = 0;
    int len = 0;
    while (s[len] != '\0') {
        int b = (unsigned char)s[len];
        if (b >= 48 && b <= 57 && acc <= 1000000) {
            acc = acc * 10 + (b - 48);
        } else {
            return 1;
        }
        len = len + 1;
    }
    return (len > 0 && acc > 0) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int n_seqs = scale * 4;
    double *p = (double *)calloc((size_t)P_TOTAL, sizeof(double));
    double *ws = (double *)calloc((size_t)WS_TOTAL, sizeof(double));
    double cos_tab[SEQ_LEN * HALF_HD];
    double sin_tab[SEQ_LEN * HALF_HD];
    int toks[SEQ_LEN];

    init_params(p);
    init_rope(cos_tab, sin_tab);

    double emb_scale = sqrt((double)D_MODEL);
    double inv_sqrt_hd = 1.0 / sqrt((double)HEAD_DIM);
    uint32_t seq_rng = 31415926U;
    double sum_nll = 0.0;
    double sum_top_logit = 0.0;
    int64_t tok_sum = 0;
    U64 h_hid = {3421674724U, 2216829733U};
    U64 h_log = {3421674724U, 2216829733U};

    for (int s = 0; s < n_seqs; ++s) {
        for (int t = 0; t < SEQ_LEN; ++t) {
            seq_rng = lcg_next(seq_rng);
            toks[t] = (int)((seq_rng >> 16) & (VOCAB - 1));
            int eo = P_EMB + toks[t] * D_MODEL;
            int xo = WS_X + t * D_MODEL;
            for (int d = 0; d < D_MODEL; ++d) {
                ws[xo + d] = p[eo + d] * emb_scale;
            }
        }
        for (int l = 0; l < N_LAYERS; ++l) {
            run_layer(ws, p, cos_tab, sin_tab, l, inv_sqrt_hd);
        }
        gemma_rmsnorm_seq(ws, p, WS_X, P_RMS_FINAL, WS_XN);
        for (int i = 0; i < SEQ_LEN * D_MODEL; ++i) {
            h_hid = fnv_f64(h_hid, ws[WS_XN + i]);
        }
        for (int t = 0; t < SEQ_LEN; ++t) {
            int xo = WS_XN + t * D_MODEL;
            double max_l = -1.0e30;
            int best_v = 0;
            for (int v = 0; v < VOCAB; ++v) {
                double raw = dot_slice(ws, xo, p, P_EMB + v * D_MODEL, D_MODEL);
                double lg = LOGIT_CAP * poly_tanh(raw * (1.0 / LOGIT_CAP));
                ws[WS_LOGITS + v] = lg;
                if (lg > max_l) {
                    max_l = lg;
                    best_v = v;
                }
            }
            double sum_e = 0.0;
            for (int v = 0; v < VOCAB; ++v) {
                sum_e = sum_e + poly_exp(ws[WS_LOGITS + v] - max_l);
            }
            int tgt = toks[(t + 1) % SEQ_LEN];
            double nll = 0.0 - (ws[WS_LOGITS + tgt] - max_l - poly_log(sum_e));
            sum_nll = sum_nll + nll;
            sum_top_logit = sum_top_logit + max_l;
            tok_sum = tok_sum + best_v;
            h_log = fnv_f64(h_log, ws[WS_LOGITS + best_v]);
            h_log = fnv_f64(h_log, nll);
        }
    }

    int total_toks = n_seqs * SEQ_LEN;
    double avg_nll = sum_nll / (double)total_toks;
    double avg_top = sum_top_logit / (double)total_toks;
    printf("neural_gemma_gqa_rope_swiglu scale=%d seqs=%d layers=%d seq=%d d=%d qh=%d kvh=%d hd=%d dff=%d vocab=%d\n",
           scale, n_seqs, N_LAYERS, SEQ_LEN, D_MODEL, N_Q_HEADS, N_KV_HEADS, HEAD_DIM, D_FF, VOCAB);
    printf("metrics tokens=%d tok_sum=%lld avg_nll_e6=%lld avg_top_logit_e6=%lld\n",
           total_toks, (long long)tok_sum, (long long)qr(avg_nll, 1.0e6), (long long)qr(avg_top, 1.0e6));
    printf("checksum hid_fnv64=%08x%08x logit_fnv64=%08x%08x\n",
           h_hid.hi, h_hid.lo, h_log.hi, h_log.lo);

    free(ws);
    free(p);
    return 0;
}
