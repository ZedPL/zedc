/*
 * Low-Rank Adaptation (LoRA) Transformer Projection Fine-Tuning Benchmark (C99).
 * Frozen RMSNorm + MHSA base projections (W_q, W_k, W_v, W_o) with trainable rank-4 LoRA
 * adapters (A, B, alpha/r = 2.0), causal multi-head self-attention, mean-pooled classification
 * head, exact analytical backward pass, and decoupled AdamW + gradient norm clipping.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    D_MODEL = 32,
    N_HEADS = 4,
    D_HEAD = 8,
    LORA_R = 4,
    SEQ_LEN = 8,
    N_CLASSES = 4,
    BATCH_SIZE = 4,
    N_SAMPLES = 16,
    N_BATCHES = 4,
    N_BASE = 4128,
    N_LORA = 1024,
    N_TRAIN = 1156,
    WS_LEN = 3276
};

enum {
    B_WQ = 0,
    B_WK = 1024,
    B_WV = 2048,
    B_WO = 3072,
    B_GAMMA = 4096
};

enum {
    P_AQ = 0,
    P_BQ = 128,
    P_AK = 256,
    P_BK = 384,
    P_AV = 512,
    P_BV = 640,
    P_AO = 768,
    P_BO = 896,
    P_WH = 1024,
    P_BH = 1152
};

enum {
    WS_N = 0,
    WS_HQ = 256,
    WS_HK = 288,
    WS_HV = 320,
    WS_HO = 352,
    WS_Q = 384,
    WS_K = 640,
    WS_V = 896,
    WS_ATTN = 1152,
    WS_CTX = 1408,
    WS_Y = 1664,
    WS_POOL = 1920,
    WS_LOGITS = 1952,
    WS_DY = 1956,
    WS_DCTX = 2212,
    WS_DQ = 2468,
    WS_DK = 2724,
    WS_DV = 2980,
    WS_DH = 3236,
    WS_DP = 3268
};

static const double LORA_SCALE = 2.0;
static const double RMS_EPS = 1.0e-6;
static const double BASE_LR = 0.005;
static const double BETA1 = 0.9;
static const double BETA2 = 0.999;
static const double ADAM_EPS = 1.0e-8;
static const double WEIGHT_DECAY = 0.01;
static const double MAX_GRAD_NORM = 1.0;
static const double LN2 = 0.693147180559945309417232121458176568;
static const double INV_LN2 = 1.442695040888963407359924681001892137;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double *xs;
    int *ys;
} LoraDataset;

static inline int64_t qr(double x, double sc) {
    double v = x * sc;
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)(s * 1664525u + 1013904223u);
}

static inline double lcg_unit(uint32_t s) {
    return ((double)(s >> 8) / 16777216.0) * 2.0 - 1.0;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h = (h ^ (uint64_t)((v >> (k * 8)) & 0xFFu)) * FNV64_PRIME;
    }
    return h;
}

static inline uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        union {
            double d;
            uint64_t u;
        } cvt;
        cvt.d = x;
        bits = cvt.u;
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xFFFFFFFFULL));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
}

static uint64_t fnv64_arr(const double *a, int len) {
    uint64_t h = FNV64_OFFSET;
    for (int i = 0; i < len; i++) {
        h = fnv64_f64(h, a[i]);
    }
    return h;
}

static double poly_exp(double x) {
    if (x < -40.0) {
        return 0.0;
    }
    int64_t k = qr(x, INV_LN2);
    double r = x - (double)k * LN2;
    double p3 = 1.0 + r * (1.0 / 6.0) * (1.0 + r * (1.0 / 7.0)
        * (1.0 + r * (1.0 / 8.0) * (1.0 + r * (1.0 / 9.0))));
    double p6 = 1.0 + r * (1.0 / 3.0) * (1.0 + r * (1.0 / 4.0) * (1.0 + r * (1.0 / 5.0) * p3));
    double p = 1.0 + r * (1.0 + r * 0.5 * p6);
    int64_t n = k < 0 ? -k : k;
    double f = k < 0 ? 0.5 : 2.0;
    for (int64_t i = 0; i < n; i++) {
        p = p * f;
    }
    return p;
}

static double poly_log(double x) {
    double m = x;
    int k = 0;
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
    return 2.0 * t * (1.0 + t2 * (1.0 / 3.0 + t2 * q)) + (double)k * LN2;
}

static LoraDataset build_dataset(void) {
    LoraDataset ds;
    ds.xs = (double *)malloc((size_t)(N_SAMPLES * SEQ_LEN * D_MODEL) * sizeof(double));
    ds.ys = (int *)malloc((size_t)N_SAMPLES * sizeof(int));
    uint32_t rng = 1337u;
    for (int s = 0; s < N_SAMPLES; s++) {
        int y = s % N_CLASSES;
        ds.ys[s] = y;
        for (int t = 0; t < SEQ_LEN; t++) {
            for (int d = 0; d < D_MODEL; d++) {
                rng = lcg_next(rng);
                double u = lcg_unit(rng);
                int blk = d / D_HEAD;
                int pos = d % D_HEAD;
                double sig = 0.0;
                if (blk == y) {
                    sig = ((pos + t) % 2 == 0) ? 0.42 : 0.18;
                } else if ((blk + 1) % N_CLASSES == y) {
                    sig = (t >= 4) ? -0.22 : 0.10;
                }
                double pe = 0.12 * (double)(t - 3) * ((d % 2 == 0) ? 1.0 : -1.0);
                ds.xs[(s * SEQ_LEN + t) * D_MODEL + d] = sig + pe + 0.65 * u;
            }
        }
    }
    return ds;
}

static double *init_base(void) {
    double *base = (double *)malloc((size_t)N_BASE * sizeof(double));
    uint32_t rng = 424242u;
    for (int i = 0; i < B_GAMMA; i++) {
        rng = lcg_next(rng);
        base[i] = lcg_unit(rng) * 0.16;
    }
    for (int i = 0; i < D_MODEL; i++) {
        rng = lcg_next(rng);
        base[B_GAMMA + i] = 1.0 + 0.05 * lcg_unit(rng);
    }
    return base;
}

static double *init_theta(void) {
    double *p = (double *)malloc((size_t)N_TRAIN * sizeof(double));
    uint32_t rng = 987654u;
    for (int m = 0; m < 4; m++) {
        int off = m * 256;
        for (int i = 0; i < 128; i++) {
            rng = lcg_next(rng);
            p[off + i] = lcg_unit(rng) * 0.15;
        }
        for (int i = 0; i < 128; i++) {
            p[off + 128 + i] = 0.0;
        }
    }
    for (int i = 0; i < 128; i++) {
        rng = lcg_next(rng);
        p[P_WH + i] = lcg_unit(rng) * 0.12;
    }
    for (int i = 0; i < N_CLASSES; i++) {
        p[P_BH + i] = 0.0;
    }
    return p;
}

static void rmsnorm_fwd(const double *xs, int x_off, const double *base, double *ws) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int row = x_off + t * D_MODEL;
        double ss = 0.0;
        for (int d = 0; d < D_MODEL; d++) {
            double v = xs[row + d];
            ss = ss + v * v;
        }
        double inv = 1.0 / sqrt(ss * (1.0 / 32.0) + RMS_EPS);
        for (int d = 0; d < D_MODEL; d++) {
            ws[WS_N + t * D_MODEL + d] = xs[row + d] * inv * base[B_GAMMA + d];
        }
    }
}

static void lora_fwd(
    double *ws,
    int u_off,
    const double *base,
    int w_off,
    const double *p,
    int a_off,
    int b_off,
    int h_off,
    int y_off
) {
    for (int t = 0; t < SEQ_LEN; t++) {
        int ur = u_off + t * D_MODEL;
        int hr = h_off + t * LORA_R;
        for (int r = 0; r < LORA_R; r++) {
            double acc = 0.0;
            for (int k = 0; k < D_MODEL; k++) {
                acc = acc + ws[ur + k] * p[a_off + k * LORA_R + r];
            }
            ws[hr + r] = acc;
        }
        int yr = y_off + t * D_MODEL;
        for (int j = 0; j < D_MODEL; j++) {
            double wb = 0.0;
            for (int k = 0; k < D_MODEL; k++) {
                wb = wb + ws[ur + k] * base[w_off + k * D_MODEL + j];
            }
            double lb = 0.0;
            for (int r = 0; r < LORA_R; r++) {
                lb = lb + ws[hr + r] * p[b_off + r * D_MODEL + j];
            }
            ws[yr + j] = wb + LORA_SCALE * lb;
        }
    }
}

static void mhsa_fwd(double *ws) {
    double inv_sd = 1.0 / sqrt((double)D_HEAD);
    for (int h = 0; h < N_HEADS; h++) {
        int ho = h * D_HEAD;
        int ao = WS_ATTN + h * SEQ_LEN * SEQ_LEN;
        for (int i = 0; i < SEQ_LEN; i++) {
            int ar = ao + i * SEQ_LEN;
            double max_s = -1.0e30;
            for (int j = 0; j <= i; j++) {
                double acc = 0.0;
                for (int k = 0; k < D_HEAD; k++) {
                    acc = acc + ws[WS_Q + i * D_MODEL + ho + k] * ws[WS_K + j * D_MODEL + ho + k];
                }
                double sc = acc * inv_sd;
                ws[ar + j] = sc;
                if (sc > max_s) {
                    max_s = sc;
                }
            }
            double esum = 0.0;
            for (int j = 0; j <= i; j++) {
                double ev = poly_exp(ws[ar + j] - max_s);
                ws[ar + j] = ev;
                esum = esum + ev;
            }
            double inv_e = 1.0 / esum;
            for (int j = 0; j <= i; j++) {
                ws[ar + j] = ws[ar + j] * inv_e;
            }
            for (int j = i + 1; j < SEQ_LEN; j++) {
                ws[ar + j] = 0.0;
            }
            for (int k = 0; k < D_HEAD; k++) {
                double cv = 0.0;
                for (int j = 0; j <= i; j++) {
                    cv = cv + ws[ar + j] * ws[WS_V + j * D_MODEL + ho + k];
                }
                ws[WS_CTX + i * D_MODEL + ho + k] = cv;
            }
        }
    }
}

static double fwd_sample(
    const LoraDataset *ds,
    int s,
    const double *base,
    const double *p,
    double *ws,
    double inv_scale,
    int *correct_out
) {
    int x_off = s * SEQ_LEN * D_MODEL;
    rmsnorm_fwd(ds->xs, x_off, base, ws);
    lora_fwd(ws, WS_N, base, B_WQ, p, P_AQ, P_BQ, WS_HQ, WS_Q);
    lora_fwd(ws, WS_N, base, B_WK, p, P_AK, P_BK, WS_HK, WS_K);
    lora_fwd(ws, WS_N, base, B_WV, p, P_AV, P_BV, WS_HV, WS_V);
    mhsa_fwd(ws);
    lora_fwd(ws, WS_CTX, base, B_WO, p, P_AO, P_BO, WS_HO, WS_Y);
    for (int i = 0; i < SEQ_LEN * D_MODEL; i++) {
        ws[WS_Y + i] = ws[WS_Y + i] + ds->xs[x_off + i];
    }
    for (int d = 0; d < D_MODEL; d++) {
        double acc = 0.0;
        for (int t = 0; t < SEQ_LEN; t++) {
            acc = acc + ws[WS_Y + t * D_MODEL + d];
        }
        ws[WS_POOL + d] = acc * 0.125;
    }
    int pred = 0;
    double best_l = -1.0e30;
    for (int c = 0; c < N_CLASSES; c++) {
        double acc = p[P_BH + c];
        for (int d = 0; d < D_MODEL; d++) {
            acc = acc + ws[WS_POOL + d] * p[P_WH + d * N_CLASSES + c];
        }
        ws[WS_LOGITS + c] = acc;
        if (acc > best_l) {
            best_l = acc;
            pred = c;
        }
    }
    int y = ds->ys[s];
    *correct_out = (pred == y) ? 1 : 0;
    double esum = 0.0;
    for (int c = 0; c < N_CLASSES; c++) {
        esum = esum + poly_exp(ws[WS_LOGITS + c] - best_l);
    }
    double loss = (best_l + poly_log(esum)) - ws[WS_LOGITS + y];
    for (int c = 0; c < N_CLASSES; c++) {
        double prob = poly_exp(ws[WS_LOGITS + c] - best_l) / esum;
        ws[WS_LOGITS + c] = (prob - (c == y ? 1.0 : 0.0)) * inv_scale;
    }
    return loss * inv_scale;
}

static void lora_bwd(
    double *ws,
    double *g,
    int u_off,
    int h_off,
    int dy_off,
    const double *base,
    int w_off,
    const double *p,
    int a_off,
    int b_off,
    int du_off
) {
    for (int r = 0; r < LORA_R; r++) {
        for (int j = 0; j < D_MODEL; j++) {
            double acc = 0.0;
            for (int t = 0; t < SEQ_LEN; t++) {
                acc = acc + ws[h_off + t * LORA_R + r] * ws[dy_off + t * D_MODEL + j];
            }
            g[b_off + r * D_MODEL + j] = g[b_off + r * D_MODEL + j] + LORA_SCALE * acc;
        }
    }
    for (int t = 0; t < SEQ_LEN; t++) {
        for (int r = 0; r < LORA_R; r++) {
            double acc = 0.0;
            for (int j = 0; j < D_MODEL; j++) {
                acc = acc + ws[dy_off + t * D_MODEL + j] * p[b_off + r * D_MODEL + j];
            }
            ws[WS_DH + t * LORA_R + r] = LORA_SCALE * acc;
        }
    }
    for (int k = 0; k < D_MODEL; k++) {
        for (int r = 0; r < LORA_R; r++) {
            double acc = 0.0;
            for (int t = 0; t < SEQ_LEN; t++) {
                acc = acc + ws[u_off + t * D_MODEL + k] * ws[WS_DH + t * LORA_R + r];
            }
            g[a_off + k * LORA_R + r] = g[a_off + k * LORA_R + r] + acc;
        }
    }
    if (du_off >= 0) {
        for (int t = 0; t < SEQ_LEN; t++) {
            for (int k = 0; k < D_MODEL; k++) {
                double wb = 0.0;
                for (int j = 0; j < D_MODEL; j++) {
                    wb = wb + ws[dy_off + t * D_MODEL + j] * base[w_off + k * D_MODEL + j];
                }
                double lb = 0.0;
                for (int r = 0; r < LORA_R; r++) {
                    lb = lb + ws[WS_DH + t * LORA_R + r] * p[a_off + k * LORA_R + r];
                }
                ws[du_off + t * D_MODEL + k] = wb + lb;
            }
        }
    }
}

static void mhsa_bwd(double *ws) {
    double inv_sd = 1.0 / sqrt((double)D_HEAD);
    for (int i = 0; i < SEQ_LEN * D_MODEL; i++) {
        ws[WS_DQ + i] = 0.0;
        ws[WS_DK + i] = 0.0;
        ws[WS_DV + i] = 0.0;
    }
    for (int h = 0; h < N_HEADS; h++) {
        int ho = h * D_HEAD;
        int ao = WS_ATTN + h * SEQ_LEN * SEQ_LEN;
        for (int i = 0; i < SEQ_LEN; i++) {
            int ar = ao + i * SEQ_LEN;
            double dot = 0.0;
            for (int j = 0; j <= i; j++) {
                double pij = ws[ar + j];
                double dp = 0.0;
                for (int k = 0; k < D_HEAD; k++) {
                    double dc = ws[WS_DCTX + i * D_MODEL + ho + k];
                    dp = dp + dc * ws[WS_V + j * D_MODEL + ho + k];
                    ws[WS_DV + j * D_MODEL + ho + k] = ws[WS_DV + j * D_MODEL + ho + k] + pij * dc;
                }
                ws[WS_DP + j] = dp;
                dot = dot + pij * dp;
            }
            for (int j = 0; j <= i; j++) {
                double ds = ws[ar + j] * (ws[WS_DP + j] - dot) * inv_sd;
                for (int k = 0; k < D_HEAD; k++) {
                    int qi = WS_Q + i * D_MODEL + ho + k;
                    int kj = WS_K + j * D_MODEL + ho + k;
                    ws[WS_DQ + i * D_MODEL + ho + k] = ws[WS_DQ + i * D_MODEL + ho + k] + ds * ws[kj];
                    ws[WS_DK + j * D_MODEL + ho + k] = ws[WS_DK + j * D_MODEL + ho + k] + ds * ws[qi];
                }
            }
        }
    }
}

static void bwd_sample(const double *base, const double *p, double *ws, double *g) {
    for (int c = 0; c < N_CLASSES; c++) {
        g[P_BH + c] = g[P_BH + c] + ws[WS_LOGITS + c];
    }
    for (int d = 0; d < D_MODEL; d++) {
        double dp = 0.0;
        for (int c = 0; c < N_CLASSES; c++) {
            double dl = ws[WS_LOGITS + c];
            g[P_WH + d * N_CLASSES + c] = g[P_WH + d * N_CLASSES + c] + ws[WS_POOL + d] * dl;
            dp = dp + dl * p[P_WH + d * N_CLASSES + c];
        }
        double dy_v = dp * 0.125;
        for (int t = 0; t < SEQ_LEN; t++) {
            ws[WS_DY + t * D_MODEL + d] = dy_v;
        }
    }
    lora_bwd(ws, g, WS_CTX, WS_HO, WS_DY, base, B_WO, p, P_AO, P_BO, WS_DCTX);
    mhsa_bwd(ws);
    lora_bwd(ws, g, WS_N, WS_HQ, WS_DQ, base, B_WQ, p, P_AQ, P_BQ, -1);
    lora_bwd(ws, g, WS_N, WS_HK, WS_DK, base, B_WK, p, P_AK, P_BK, -1);
    lora_bwd(ws, g, WS_N, WS_HV, WS_DV, base, B_WV, p, P_AV, P_BV, -1);
}

static int adamw_step(
    double *p,
    double *m,
    double *v,
    const double *g,
    double lr,
    double bc1,
    double bc2
) {
    double sq = 0.0;
    for (int i = 0; i < N_TRAIN; i++) {
        sq = sq + g[i] * g[i];
    }
    double gnorm = sqrt(sq);
    int clipped = (gnorm > MAX_GRAD_NORM) ? 1 : 0;
    double cscale = (clipped == 1) ? (MAX_GRAD_NORM / gnorm) : 1.0;
    for (int i = 0; i < N_TRAIN; i++) {
        double gi = g[i] * cscale;
        double mi = BETA1 * m[i] + (1.0 - BETA1) * gi;
        double vi = BETA2 * v[i] + (1.0 - BETA2) * gi * gi;
        m[i] = mi;
        v[i] = vi;
        double wd = (i < P_BH) ? (lr * WEIGHT_DECAY * p[i]) : 0.0;
        p[i] = p[i] - wd - lr * (mi / bc1) / (sqrt(vi / bc2) + ADAM_EPS);
    }
    return clipped;
}

static int parse_scale(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 1;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000) {
            return 1;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int steps = scale * 24;
    int mid_step = steps / 2;
    LoraDataset ds = build_dataset();
    double *base = init_base();
    double *p = init_theta();
    double *m = (double *)calloc((size_t)N_TRAIN, sizeof(double));
    double *v = (double *)calloc((size_t)N_TRAIN, sizeof(double));
    double *g = (double *)calloc((size_t)N_TRAIN, sizeof(double));
    double *ws = (double *)calloc((size_t)WS_LEN, sizeof(double));
    double b1p = 1.0;
    double b2p = 1.0;
    double init_loss = 0.0;
    double mid_loss = 0.0;
    double final_loss = 0.0;
    int clipped = 0;
    uint64_t loss_h = FNV64_OFFSET;
    for (int step = 0; step < steps; step++) {
        for (int i = 0; i < N_TRAIN; i++) {
            g[i] = 0.0;
        }
        int b_start = (step % N_BATCHES) * BATCH_SIZE;
        double ls = 0.0;
        for (int b = 0; b < BATCH_SIZE; b++) {
            int ok = 0;
            ls = ls + fwd_sample(&ds, b_start + b, base, p, ws, 0.25, &ok);
            bwd_sample(base, p, ws, g);
        }
        b1p = b1p * BETA1;
        b2p = b2p * BETA2;
        double lr = BASE_LR * (1.0 - 0.5 * (double)step / (double)steps);
        clipped = clipped + adamw_step(p, m, v, g, lr, 1.0 - b1p, 1.0 - b2p);
        if (step == 0) {
            init_loss = ls;
        }
        if (step == mid_step) {
            mid_loss = ls;
        }
        final_loss = ls;
        loss_h = fnv64_f64(loss_h, ls);
    }
    double eval_loss = 0.0;
    int eval_acc = 0;
    for (int s = 0; s < N_SAMPLES; s++) {
        int ok = 0;
        eval_loss = eval_loss + fwd_sample(&ds, s, base, p, ws, 1.0 / 16.0, &ok);
        eval_acc = eval_acc + ok;
    }
    double lora_sq = 0.0;
    for (int i = 0; i < N_LORA; i++) {
        lora_sq = lora_sq + p[i] * p[i];
    }
    double lora_l2 = sqrt(lora_sq);
    uint64_t w_h = fnv64_f64(fnv64_arr(p, N_TRAIN), eval_loss);
    uint64_t g_h = fnv64_arr(g, N_TRAIN);
    printf(
        "neural_lora_finetune scale=%d steps=%d batch=%d seq=%d d=%d heads=%d r=%d"
        " base=%d train=%d\n",
        scale,
        steps,
        BATCH_SIZE,
        SEQ_LEN,
        D_MODEL,
        N_HEADS,
        LORA_R,
        N_BASE,
        N_TRAIN
    );
    printf(
        "trajectory init_loss_e6=%lld mid_loss_e6=%lld final_loss_e6=%lld"
        " eval_loss_e6=%lld eval_acc=%d/%d lora_l2_e6=%lld clipped=%d\n",
        (long long)qr(init_loss, 1.0e6),
        (long long)qr(mid_loss, 1.0e6),
        (long long)qr(final_loss, 1.0e6),
        (long long)qr(eval_loss, 1.0e6),
        eval_acc,
        N_SAMPLES,
        (long long)qr(lora_l2, 1.0e6),
        clipped
    );
    printf(
        "checksum loss_fnv64=%016llx w_fnv64=%016llx g_fnv64=%016llx\n",
        (unsigned long long)loss_h,
        (unsigned long long)w_h,
        (unsigned long long)g_h
    );
    free(ds.xs);
    free(ds.ys);
    free(base);
    free(p);
    free(m);
    free(v);
    free(g);
    free(ws);
    return 0;
}
