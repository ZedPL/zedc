/*
 * LoRA Rank-8 Low-Rank Adapter Fine-Tuning with Decoupled AdamW Benchmark (C99).
 * Frozen 2-layer Pre-Norm Residual FFN (W1: 128x64, W2: 64x128, Wc: 8x64, RMSNorm1/2)
 * with trainable rank-8 LoRA adapters (A1, B1, A2, B2, alpha/r = 2.0) and classifier
 * head delta, SiLU activation, analytical backward pass, gradient norm clipping, and
 * decoupled AdamW weight-decay optimizer steps over deterministic minibatches.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    D_MODEL = 64,
    D_HIDDEN = 128,
    LORA_R = 8,
    N_CLASSES = 8,
    BATCH_SIZE = 8,
    N_SAMPLES = 64,
    N_BATCHES = 8,
    STEPS_PER_SCALE = 80,
    N_BASE = 17024,
    N_LORA = 3072,
    N_DECAY = 3584,
    N_TRAIN = 3592,
    WS_LEN = 1001
};

enum {
    B_W1 = 0,
    B_W2 = 8192,
    B_WC = 16384,
    B_G1 = 16896,
    B_G2 = 16960
};

enum {
    P_A1 = 0,
    P_B1 = 512,
    P_A2 = 1536,
    P_B2 = 2560,
    P_WH = 3072,
    P_BH = 3584
};

enum {
    WS_N1 = 0,
    WS_U1 = 64,
    WS_Z1 = 72,
    WS_SIG = 200,
    WS_H1 = 328,
    WS_U2 = 456,
    WS_Y2 = 464,
    WS_N2 = 528,
    WS_LOGITS = 592,
    WS_DN2 = 600,
    WS_DY2 = 664,
    WS_DU2 = 728,
    WS_DH1 = 736,
    WS_DZ1 = 864,
    WS_DU1 = 992,
    WS_R2 = 1000
};

static const double LORA_SCALE = 2.0;
static const double RMS_EPS = 1.0e-6;
static const double BASE_LR = 0.008;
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
} Dataset;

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

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFu);
        h *= FNV64_PRIME;
    }
    return h;
}

static inline uint64_t fnv_f64(uint64_t h, double x) {
    uint32_t wlo = 0u;
    uint32_t whi = 0u;
    if (x != 0.0) {
        uint64_t bits = 0ULL;
        memcpy(&bits, &x, sizeof(bits));
        wlo = (uint32_t)(bits & 0xFFFFFFFFULL);
        whi = (uint32_t)(bits >> 32);
    }
    return fnv_u32(fnv_u32(h, wlo), whi);
}

static uint64_t fnv_arr(const double *a, int len) {
    uint64_t h = FNV64_OFFSET;
    for (int i = 0; i < len; i++) {
        h = fnv_f64(h, a[i]);
    }
    return h;
}

static double poly_exp(double x) {
    if (x < -40.0) {
        return 0.0;
    }
    int64_t k = qr(x, INV_LN2);
    double r = x - (double)k * LN2;
    double p3 = 1.0 + r * (1.0 / 6.0) * (1.0 + r * (1.0 / 7.0) * (1.0 + r * (1.0 / 8.0) * (1.0 + r * (1.0 / 9.0))));
    double p6 = 1.0 + r * (1.0 / 3.0) * (1.0 + r * (1.0 / 4.0) * (1.0 + r * (1.0 / 5.0) * p3));
    double p8 = 1.0 + r * (1.0 + r * 0.5 * p6);
    int64_t n = k < 0 ? -k : k;
    double f = k < 0 ? 0.5 : 2.0;
    double p = p8;
    for (int64_t i = 0; i < n; i++) {
        p *= f;
    }
    return p;
}

static double poly_log(double x) {
    double m = x;
    int k = 0;
    while (m > 1.4142135623730951 || m < 0.7071067811865476) {
        int hi = m > 1.4142135623730951;
        m = hi ? (m * 0.5) : (m * 2.0);
        k = hi ? (k + 1) : (k - 1);
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double q = 1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * (1.0 / 9.0 + t2 * (1.0 / 11.0)));
    return 2.0 * t * (1.0 + t2 * (1.0 / 3.0 + t2 * q)) + (double)k * LN2;
}

static Dataset build_dataset(void) {
    Dataset ds;
    ds.xs = (double *)calloc((size_t)(N_SAMPLES * D_MODEL), sizeof(double));
    ds.ys = (int *)calloc((size_t)N_SAMPLES, sizeof(int));
    uint32_t rng = 202626u;
    for (int idx = 0; idx < N_SAMPLES * D_MODEL; idx++) {
        int s = idx / D_MODEL;
        int d = idx % D_MODEL;
        int y = s % N_CLASSES;
        int blk = d / 8;
        int pos = d % 8;
        rng = lcg_next(rng);
        double sig = 0.0;
        if (blk == y) {
            sig = ((pos + s) % 2 == 0) ? 0.55 : 0.25;
        } else if ((blk + 1) % N_CLASSES == y) {
            sig = (pos < 4) ? -0.24 : 0.14;
        }
        double wave = 0.08 * (double)((d % 4) - 1) * ((s % 2 == 0) ? 1.0 : -1.0);
        ds.xs[idx] = sig + wave + 0.55 * lcg_unit(rng);
    }
    for (int s = 0; s < N_SAMPLES; s++) {
        ds.ys[s] = s % N_CLASSES;
    }
    return ds;
}

static double *init_base(void) {
    double *base = (double *)calloc((size_t)N_BASE, sizeof(double));
    uint32_t rng = 900126u;
    for (int i = 0; i < N_BASE; i++) {
        rng = lcg_next(rng);
        if (i >= B_G1) {
            base[i] = 1.0 + 0.04 * lcg_unit(rng);
        } else if (i >= B_WC) {
            base[i] = 0.12 * lcg_unit(rng);
        } else {
            base[i] = 0.08 * lcg_unit(rng);
        }
    }
    return base;
}

static double *init_theta(void) {
    double *p = (double *)calloc((size_t)N_TRAIN, sizeof(double));
    uint32_t rng = 424226u;
    for (int i = 0; i < N_TRAIN; i++) {
        rng = lcg_next(rng);
        if (i < P_B1) {
            p[i] = 0.10 * lcg_unit(rng);
        } else if (i >= P_A2 && i < P_B2) {
            p[i] = 0.07 * lcg_unit(rng);
        } else {
            p[i] = 0.0;
        }
    }
    return p;
}

static void lora_fwd(
    const double *x,
    const double *w_base,
    const double *a_mat,
    const double *b_mat,
    double *u_out,
    double *y_out,
    int d_in,
    int d_out,
    const double *residual
) {
    for (int r = 0; r < LORA_R; r++) {
        double acc = 0.0;
        int row = r * d_in;
        for (int j = 0; j < d_in; j++) {
            acc += a_mat[row + j] * x[j];
        }
        u_out[r] = acc;
    }
    for (int o = 0; o < d_out; o++) {
        double acc = residual ? residual[o] : 0.0;
        int wrow = o * d_in;
        for (int j = 0; j < d_in; j++) {
            acc += w_base[wrow + j] * x[j];
        }
        double la = 0.0;
        int brow = o * LORA_R;
        for (int r = 0; r < LORA_R; r++) {
            la += b_mat[brow + r] * u_out[r];
        }
        y_out[o] = acc + LORA_SCALE * la;
    }
}

static double fwd_sample(
    const Dataset *ds,
    int s,
    const double *base,
    const double *p,
    double *ws,
    double inv_b,
    int *ok_out
) {
    const double *x = ds->xs + s * D_MODEL;
    double ss1 = 0.0;
    for (int j = 0; j < D_MODEL; j++) {
        ss1 += x[j] * x[j];
    }
    double r1 = 1.0 / sqrt(ss1 / (double)D_MODEL + RMS_EPS);
    for (int j = 0; j < D_MODEL; j++) {
        ws[WS_N1 + j] = x[j] * r1 * base[B_G1 + j];
    }

    lora_fwd(ws + WS_N1, base + B_W1, p + P_A1, p + P_B1, ws + WS_U1, ws + WS_Z1, D_MODEL, D_HIDDEN, NULL);

    for (int h = 0; h < D_HIDDEN; h++) {
        double z = ws[WS_Z1 + h];
        double sig = 1.0 / (1.0 + poly_exp(0.0 - z));
        ws[WS_SIG + h] = sig;
        ws[WS_H1 + h] = z * sig;
    }

    lora_fwd(ws + WS_H1, base + B_W2, p + P_A2, p + P_B2, ws + WS_U2, ws + WS_Y2, D_HIDDEN, D_MODEL, ws + WS_N1);

    double ss2 = 0.0;
    for (int j = 0; j < D_MODEL; j++) {
        double yv = ws[WS_Y2 + j];
        ss2 += yv * yv;
    }
    double r2 = 1.0 / sqrt(ss2 / (double)D_MODEL + RMS_EPS);
    ws[WS_R2] = r2;
    for (int j = 0; j < D_MODEL; j++) {
        ws[WS_N2 + j] = ws[WS_Y2 + j] * r2 * base[B_G2 + j];
    }

    double max_l = -1.0e30;
    int pred = 0;
    for (int c = 0; c < N_CLASSES; c++) {
        double acc = p[P_BH + c];
        int row = c * D_MODEL;
        for (int j = 0; j < D_MODEL; j++) {
            acc += (base[B_WC + row + j] + p[P_WH + row + j]) * ws[WS_N2 + j];
        }
        ws[WS_LOGITS + c] = acc;
        if (c == 0 || acc > max_l) {
            max_l = acc;
            pred = c;
        }
    }

    double zsum = 0.0;
    for (int c = 0; c < N_CLASSES; c++) {
        double e = poly_exp(ws[WS_LOGITS + c] - max_l);
        ws[WS_LOGITS + c] = e;
        zsum += e;
    }
    int y = ds->ys[s];
    double inv_z = 1.0 / zsum;
    double py = ws[WS_LOGITS + y] * inv_z;
    for (int c = 0; c < N_CLASSES; c++) {
        double pc = ws[WS_LOGITS + c] * inv_z;
        ws[WS_LOGITS + c] = (pc - (c == y ? 1.0 : 0.0)) * inv_b;
    }
    *ok_out = (pred == y) ? 1 : 0;
    return (0.0 - poly_log(py + 1.0e-12)) * inv_b;
}

static void lora_bwd(
    const double *x,
    const double *u,
    const double *dy,
    const double *w_base,
    const double *a_mat,
    const double *b_mat,
    double *ga,
    double *gb,
    double *du,
    double *dx,
    int d_in,
    int d_out
) {
    for (int o = 0; o < d_out; o++) {
        double dyo = dy[o] * LORA_SCALE;
        int brow = o * LORA_R;
        for (int r = 0; r < LORA_R; r++) {
            gb[brow + r] += dyo * u[r];
        }
    }
    for (int r = 0; r < LORA_R; r++) {
        double acc = 0.0;
        for (int o = 0; o < d_out; o++) {
            acc += b_mat[o * LORA_R + r] * dy[o];
        }
        du[r] = acc * LORA_SCALE;
    }
    for (int r = 0; r < LORA_R; r++) {
        double dur = du[r];
        int arow = r * d_in;
        for (int j = 0; j < d_in; j++) {
            ga[arow + j] += dur * x[j];
        }
    }
    if (dx != NULL) {
        for (int j = 0; j < d_in; j++) {
            double acc = 0.0;
            for (int o = 0; o < d_out; o++) {
                acc += w_base[o * d_in + j] * dy[o];
            }
            for (int r = 0; r < LORA_R; r++) {
                acc += a_mat[r * d_in + j] * du[r];
            }
            dx[j] = acc;
        }
    }
}

static void bwd_sample(const double *base, const double *p, double *ws, double *g) {
    for (int c = 0; c < N_CLASSES; c++) {
        double dlc = ws[WS_LOGITS + c];
        g[P_BH + c] += dlc;
        int row = c * D_MODEL;
        for (int j = 0; j < D_MODEL; j++) {
            g[P_WH + row + j] += dlc * ws[WS_N2 + j];
        }
    }
    for (int j = 0; j < D_MODEL; j++) {
        double acc = 0.0;
        for (int c = 0; c < N_CLASSES; c++) {
            int idx = c * D_MODEL + j;
            acc += (base[B_WC + idx] + p[P_WH + idx]) * ws[WS_LOGITS + c];
        }
        ws[WS_DN2 + j] = acc;
    }

    double r2 = ws[WS_R2];
    double dot = 0.0;
    for (int j = 0; j < D_MODEL; j++) {
        double gn = ws[WS_DN2 + j] * base[B_G2 + j];
        double u = ws[WS_Y2 + j] * r2;
        dot += gn * u;
    }
    double mdot = dot / (double)D_MODEL;
    for (int j = 0; j < D_MODEL; j++) {
        double gn = ws[WS_DN2 + j] * base[B_G2 + j];
        double u = ws[WS_Y2 + j] * r2;
        ws[WS_DY2 + j] = r2 * (gn - u * mdot);
    }

    lora_bwd(
        ws + WS_H1, ws + WS_U2, ws + WS_DY2,
        base + B_W2, p + P_A2, p + P_B2,
        g + P_A2, g + P_B2, ws + WS_DU2, ws + WS_DH1,
        D_HIDDEN, D_MODEL
    );

    for (int h = 0; h < D_HIDDEN; h++) {
        double sig = ws[WS_SIG + h];
        double z = ws[WS_Z1 + h];
        ws[WS_DZ1 + h] = ws[WS_DH1 + h] * (sig * (1.0 + z * (1.0 - sig)));
    }

    lora_bwd(
        ws + WS_N1, ws + WS_U1, ws + WS_DZ1,
        base + B_W1, p + P_A1, p + P_B1,
        g + P_A1, g + P_B1, ws + WS_DU1, NULL,
        D_MODEL, D_HIDDEN
    );
}

static int adamw_step(
    double *p,
    double *m,
    double *v,
    const double *g,
    double lr,
    double b1_corr,
    double b2_corr
) {
    double gsq = 0.0;
    for (int i = 0; i < N_TRAIN; i++) {
        gsq += g[i] * g[i];
    }
    double gn = sqrt(gsq);
    int clipped = gn > MAX_GRAD_NORM ? 1 : 0;
    double cs = clipped ? (MAX_GRAD_NORM / gn) : 1.0;
    for (int i = 0; i < N_TRAIN; i++) {
        double gi = g[i] * cs;
        double mi = BETA1 * m[i] + (1.0 - BETA1) * gi;
        double vi = BETA2 * v[i] + (1.0 - BETA2) * gi * gi;
        double wd = (i < N_DECAY) ? (lr * WEIGHT_DECAY * p[i]) : 0.0;
        m[i] = mi;
        v[i] = vi;
        p[i] = p[i] - wd - lr * (mi / b1_corr) / (sqrt(vi / b2_corr) + ADAM_EPS);
    }
    return clipped;
}

static int parse_scale(const char *s) {
    if (!s || !*s) {
        return 1;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') {
            return 1;
        }
        acc = acc * 10 + (*p - '0');
        if (acc > 1000000) {
            return 1;
        }
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int steps = scale * STEPS_PER_SCALE;
    int mid_step = steps / 2;
    int warmup = steps / 10;
    if (warmup < 1) {
        warmup = 1;
    }

    Dataset ds = build_dataset();
    double *base = init_base();
    double *p = init_theta();
    double *m = (double *)calloc((size_t)N_TRAIN, sizeof(double));
    double *v = (double *)calloc((size_t)N_TRAIN, sizeof(double));
    double *g = (double *)calloc((size_t)N_TRAIN, sizeof(double));
    double *ws = (double *)calloc((size_t)WS_LEN, sizeof(double));

    double b1p = 1.0;
    double b2p = 1.0;
    double il = 0.0;
    double ml = 0.0;
    double fl = 0.0;
    int cl = 0;
    uint64_t lh = FNV64_OFFSET;

    for (int step = 0; step < steps; step++) {
        int b_start = (step % N_BATCHES) * BATCH_SIZE;
        memset(g, 0, (size_t)N_TRAIN * sizeof(double));
        double ls = 0.0;
        for (int b = 0; b < BATCH_SIZE; b++) {
            int ok = 0;
            ls += fwd_sample(&ds, b_start + b, base, p, ws, 1.0 / (double)BATCH_SIZE, &ok);
            bwd_sample(base, p, ws, g);
        }
        b1p *= BETA1;
        b2p *= BETA2;
        double lr = (step < warmup)
            ? (BASE_LR * (double)(step + 1) / (double)warmup)
            : (BASE_LR * (1.0 - 0.8 * (double)(step - warmup) / (double)(steps - warmup)));
        cl += adamw_step(p, m, v, g, lr, 1.0 - b1p, 1.0 - b2p);
        lh = fnv_f64(lh, ls);
        if (step == 0) {
            il = ls;
        }
        if (step == mid_step) {
            ml = ls;
        }
        fl = ls;
    }

    double ev_ls = 0.0;
    int ev_acc = 0;
    for (int s = 0; s < N_SAMPLES; s++) {
        int ok = 0;
        ev_ls += fwd_sample(&ds, s, base, p, ws, 1.0 / (double)N_SAMPLES, &ok);
        ev_acc += ok;
    }

    double lsq = 0.0;
    for (int i = 0; i < N_LORA; i++) {
        lsq += p[i] * p[i];
    }
    uint64_t wh = fnv_f64(fnv_arr(p, N_TRAIN), ev_ls);
    uint64_t gh = fnv_arr(g, N_TRAIN);

    printf(
        "neural_adamw_lora_finetune scale=%d steps=%d batch=%d d=%d h=%d r=%d classes=%d base=%d train=%d\n",
        scale, steps, BATCH_SIZE, D_MODEL, D_HIDDEN, LORA_R, N_CLASSES, N_BASE, N_TRAIN
    );
    printf(
        "trajectory init_loss_e6=%lld mid_loss_e6=%lld final_loss_e6=%lld eval_loss_e6=%lld "
        "eval_acc=%d/%d lora_l2_e6=%lld clipped=%d\n",
        (long long)qr(il, 1.0e6),
        (long long)qr(ml, 1.0e6),
        (long long)qr(fl, 1.0e6),
        (long long)qr(ev_ls, 1.0e6),
        ev_acc,
        N_SAMPLES,
        (long long)qr(sqrt(lsq), 1.0e6),
        cl
    );
    printf(
        "checksum loss_fnv64=%016llx w_fnv64=%016llx g_fnv64=%016llx\n",
        (unsigned long long)lh,
        (unsigned long long)wh,
        (unsigned long long)gh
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
