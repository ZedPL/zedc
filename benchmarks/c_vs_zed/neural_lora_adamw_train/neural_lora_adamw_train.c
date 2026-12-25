/*
 * LoRA Low-Rank Adapter + AdamW + Cosine LR Training Loop Benchmark (C99).
 *
 * Frozen Pre-LN Residual FFN (W1: 128x64, W2: 64x128, Wc: 8x64, LayerNorm1/2)
 * with trainable rank-8 LoRA adapters (A1, B1, A2, B2, alpha/r = 2.0) and
 * classifier delta head (dWc, bc), GELU activation, cross-entropy loss,
 * analytical backward pass, global gradient-norm clipping, cosine LR schedule
 * with linear warmup, and bias-corrected decoupled AdamW optimizer.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    D_MODEL = 64,
    D_HIDDEN = 128,
    LORA_R = 8,
    N_CLASSES = 8,
    BATCH_SIZE = 8,
    N_SAMPLES = 64,
    N_BATCHES = 8,
    STEPS_PER_SCALE = 120,

    /* Base (frozen) parameter offsets */
    OFF_LN1_G = 0,
    OFF_LN1_B = 64,
    OFF_W1 = 128,
    OFF_B1 = 8320,
    OFF_W2 = 8448,
    OFF_B2 = 16640,
    OFF_LN2_G = 16704,
    OFF_LN2_B = 16768,
    OFF_WC = 16832,
    N_BASE = 17344,

    /* Trainable parameter offsets */
    OFF_A1 = 0,
    OFF_B1_LORA = 512,
    OFF_A2 = 1536,
    OFF_B2_LORA = 2560,
    OFF_DWC = 3072,
    OFF_BC = 3584,
    N_LORA = 3072,
    N_DECAY = 3584,
    N_TRAIN = 3592,

    /* Workspace offsets */
    WS_X = 0,
    WS_XH1 = 64,
    WS_N1 = 128,
    WS_U1 = 192,
    WS_Z1 = 200,
    WS_TH1 = 328,
    WS_A1 = 456,
    WS_U2 = 584,
    WS_XH2 = 592,
    WS_N2 = 656,
    WS_DLOG = 720,
    WS_DN2 = 728,
    WS_DRES = 792,
    WS_DU2 = 856,
    WS_DA1 = 864,
    WS_DZ1 = 992,
    WS_DU1 = 1120,
    WS_INVSTD2 = 1128,
    WS_LEN = 1129
};

static const double LORA_SCALE = 2.0;
static const double LN_EPS = 1.0e-5;
static const double LR_MAX = 0.008;
static const double LR_MIN = 0.0008;
static const double BETA1 = 0.9;
static const double BETA2 = 0.999;
static const double ADAM_EPS = 1.0e-8;
static const double WEIGHT_DECAY = 0.01;
static const double MAX_GRAD_NORM = 1.0;
static const double GELU_K = 0.7978845608028654;
static const double GELU_C = 0.044715;
static const double PI_VAL = 3.14159265358979323846;
static const double HALF_PI = 1.57079632679489661923;
static const double LN2 = 0.693147180559945309417232121458176568;
static const double INV_LN2 = 1.442695040888963407359924681001892137;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static inline U64 u64_init(void) {
    U64 h = {3421674724u, 2216829733u};
    return h;
}

static inline int64_t qr(double x, double sc) {
    double v = x * sc;
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)((s * 1664525u + 1013904223u) & 0xffffffffu);
}

static inline double lcg_unit(uint32_t s) {
    return ((double)(s >> 8) / 16777216.0) * 2.0 - 1.0;
}

static inline double dot_s(const double *a, int i0, int s0, const double *b, int i1, int s1, int n,
                           double init) {
    double acc = init;
    for (int k = 0; k < n; k++) {
        acc += a[i0 + k * s0] * b[i1 + k * s1];
    }
    return acc;
}

static inline U64 fnv_u32(U64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t xlo = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t plo = xlo * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) &
                       0xffffffffULL;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(plo & 0xffffffffULL);
    }
    return h;
}

static U64 f64_bits(double x) {
    U64 out = {0u, 0u};
    if (x == 0.0) {
        return out;
    }
    double m = x < 0.0 ? (0.0 - x) : x;
    int e = 1023;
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
    int64_t ti = (int64_t)t;
    uint32_t mhi = (uint32_t)(ti & 1048575);
    uint32_t sb = x < 0.0 ? 2147483648u : 0u;
    int64_t lo_i = (int64_t)((t - (double)mhi) * 4294967296.0);
    out.hi = sb + (uint32_t)(e * 1048576) + mhi;
    out.lo = (uint32_t)((uint64_t)lo_i & 0xffffffffULL);
    return out;
}

static inline U64 fnv_f64(U64 h, double x) {
    U64 b = f64_bits(x);
    return fnv_u32(fnv_u32(h, b.lo), b.hi);
}

static U64 fnv_arr(const double *a, int len) {
    U64 h = u64_init();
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
    double p3 =
        1.0 + r * (1.0 / 6.0) *
                  (1.0 + r * (1.0 / 7.0) * (1.0 + r * (1.0 / 8.0) * (1.0 + r * (1.0 / 9.0))));
    double p6 = 1.0 + r * (1.0 / 3.0) * (1.0 + r * (1.0 / 4.0) * (1.0 + r * (1.0 / 5.0) * p3));
    double p8 = 1.0 + r * (1.0 + r * 0.5 * p6);
    int64_t n = k < 0 ? (0 - k) : k;
    double f = k < 0 ? 0.5 : 2.0;
    double p = p8;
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
            k += 1;
        } else {
            m = m * 2.0;
            k -= 1;
        }
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double q = 1.0 / 5.0 + t2 * (1.0 / 7.0 + t2 * (1.0 / 9.0 + t2 * (1.0 / 11.0)));
    return 2.0 * t * (1.0 + t2 * (1.0 / 3.0 + t2 * q)) + (double)k * LN2;
}

static double poly_tanh(double x) {
    double ax = x < 0.0 ? (0.0 - x) : x;
    double e = poly_exp(0.0 - 2.0 * ax);
    double t = (1.0 - e) / (1.0 + e);
    return x < 0.0 ? (0.0 - t) : t;
}

static double poly_cos(double x) {
    int neg = x > HALF_PI ? 1 : 0;
    double t = neg ? (PI_VAL - x) : x;
    double u = t * 0.5;
    double u2 = u * u;
    double c = 1.0 - u2 * (1.0 / 2.0) *
                         (1.0 - u2 * (1.0 / 12.0) *
                                    (1.0 - u2 * (1.0 / 30.0) *
                                               (1.0 - u2 * (1.0 / 56.0) *
                                                          (1.0 - u2 * (1.0 / 90.0) *
                                                                     (1.0 - u2 * (1.0 / 132.0))))));
    double res = 2.0 * c * c - 1.0;
    return neg ? (0.0 - res) : res;
}

static void build_dataset(double *xs, int *ys) {
    uint32_t rng = 202631u;
    for (int s = 0; s < N_SAMPLES; s++) {
        int y = s % N_CLASSES;
        ys[s] = y;
        for (int d = 0; d < D_MODEL; d++) {
            int blk = d / 8;
            int pos = d % 8;
            rng = lcg_next(rng);
            double sig = 0.0;
            if (blk == y) {
                sig = ((pos + s) % 2 == 0) ? 0.58 : 0.28;
            } else if ((blk + 1) % N_CLASSES == y) {
                sig = -0.22;
            } else {
                sig = 0.05;
            }
            xs[s * D_MODEL + d] = sig + 0.14 * lcg_unit(rng);
        }
    }
}

static void init_base(double *base) {
    uint32_t rng = 987654321u;
    for (int j = 0; j < D_MODEL; j++) {
        base[OFF_LN1_G + j] = 1.0 + 0.02 * (double)((j % 5) - 2);
        base[OFF_LN1_B + j] = 0.01 * (double)((j % 3) - 1);
    }
    for (int i = 0; i < D_HIDDEN * D_MODEL; i++) {
        rng = lcg_next(rng);
        base[OFF_W1 + i] = lcg_unit(rng) * 0.125;
    }
    for (int h = 0; h < D_HIDDEN; h++) {
        rng = lcg_next(rng);
        base[OFF_B1 + h] = lcg_unit(rng) * 0.02;
    }
    for (int i = 0; i < D_MODEL * D_HIDDEN; i++) {
        rng = lcg_next(rng);
        base[OFF_W2 + i] = lcg_unit(rng) * 0.088;
    }
    for (int j = 0; j < D_MODEL; j++) {
        rng = lcg_next(rng);
        base[OFF_B2 + j] = lcg_unit(rng) * 0.02;
    }
    for (int j = 0; j < D_MODEL; j++) {
        base[OFF_LN2_G + j] = 1.0 + 0.02 * (double)(((j + 2) % 5) - 2);
        base[OFF_LN2_B + j] = 0.01 * (double)(((j + 1) % 3) - 1);
    }
    for (int i = 0; i < N_CLASSES * D_MODEL; i++) {
        rng = lcg_next(rng);
        base[OFF_WC + i] = lcg_unit(rng) * 0.125;
    }
}

static void init_theta(double *p) {
    uint32_t rng = 135792468u;
    for (int i = 0; i < N_TRAIN; i++) {
        p[i] = 0.0;
    }
    for (int i = 0; i < LORA_R * D_MODEL; i++) {
        rng = lcg_next(rng);
        p[OFF_A1 + i] = lcg_unit(rng) * 0.08;
    }
    for (int i = 0; i < LORA_R * D_HIDDEN; i++) {
        rng = lcg_next(rng);
        p[OFF_A2 + i] = lcg_unit(rng) * 0.06;
    }
}

static double fwd_sample(const double *xs, const int *ys, int s, const double *base,
                         const double *p, double *ws, double inv_bs) {
    int xoff = s * D_MODEL;
    double sum1 = 0.0;
    for (int j = 0; j < D_MODEL; j++) {
        double v = xs[xoff + j];
        ws[WS_X + j] = v;
        sum1 += v;
    }
    double mu1 = sum1 / (double)D_MODEL;
    double var1 = 0.0;
    for (int j = 0; j < D_MODEL; j++) {
        double d = ws[WS_X + j] - mu1;
        var1 += d * d;
    }
    double inv_std1 = 1.0 / sqrt(var1 / (double)D_MODEL + LN_EPS);
    for (int j = 0; j < D_MODEL; j++) {
        double xh = (ws[WS_X + j] - mu1) * inv_std1;
        ws[WS_XH1 + j] = xh;
        ws[WS_N1 + j] = base[OFF_LN1_G + j] * xh + base[OFF_LN1_B + j];
    }

    for (int r = 0; r < LORA_R; r++) {
        ws[WS_U1 + r] = dot_s(p, OFF_A1 + r * D_MODEL, 1, ws, WS_N1, 1, D_MODEL, 0.0);
    }
    for (int h = 0; h < D_HIDDEN; h++) {
        double z = dot_s(base, OFF_W1 + h * D_MODEL, 1, ws, WS_N1, 1, D_MODEL, base[OFF_B1 + h]);
        double dl = dot_s(p, OFF_B1_LORA + h * LORA_R, 1, ws, WS_U1, 1, LORA_R, 0.0);
        double zh = z + LORA_SCALE * dl;
        ws[WS_Z1 + h] = zh;
        double inner = GELU_K * (zh + GELU_C * zh * zh * zh);
        double th = poly_tanh(inner);
        ws[WS_TH1 + h] = th;
        ws[WS_A1 + h] = 0.5 * zh * (1.0 + th);
    }

    for (int r = 0; r < LORA_R; r++) {
        ws[WS_U2 + r] = dot_s(p, OFF_A2 + r * D_HIDDEN, 1, ws, WS_A1, 1, D_HIDDEN, 0.0);
    }
    double res_tmp[D_MODEL];
    double sum2 = 0.0;
    for (int j = 0; j < D_MODEL; j++) {
        double y = dot_s(base, OFF_W2 + j * D_HIDDEN, 1, ws, WS_A1, 1, D_HIDDEN,
                         ws[WS_X + j] + base[OFF_B2 + j]);
        double dl = dot_s(p, OFF_B2_LORA + j * LORA_R, 1, ws, WS_U2, 1, LORA_R, 0.0);
        double rj = y + LORA_SCALE * dl;
        res_tmp[j] = rj;
        sum2 += rj;
    }
    double mu2 = sum2 / (double)D_MODEL;
    double var2 = 0.0;
    for (int j = 0; j < D_MODEL; j++) {
        double d = res_tmp[j] - mu2;
        var2 += d * d;
    }
    double inv_std2 = 1.0 / sqrt(var2 / (double)D_MODEL + LN_EPS);
    ws[WS_INVSTD2] = inv_std2;
    for (int j = 0; j < D_MODEL; j++) {
        double xh = (res_tmp[j] - mu2) * inv_std2;
        ws[WS_XH2 + j] = xh;
        ws[WS_N2 + j] = base[OFF_LN2_G + j] * xh + base[OFF_LN2_B + j];
    }

    double logits[N_CLASSES];
    double max_l = -1.0e30;
    for (int c = 0; c < N_CLASSES; c++) {
        double acc = p[OFF_BC + c];
        int row_b = OFF_WC + c * D_MODEL;
        int row_p = OFF_DWC + c * D_MODEL;
        for (int j = 0; j < D_MODEL; j++) {
            acc += (base[row_b + j] + p[row_p + j]) * ws[WS_N2 + j];
        }
        logits[c] = acc;
        if (acc > max_l) {
            max_l = acc;
        }
    }
    double ex[N_CLASSES];
    double sum_ex = 0.0;
    for (int c = 0; c < N_CLASSES; c++) {
        double e = poly_exp(logits[c] - max_l);
        ex[c] = e;
        sum_ex += e;
    }
    int y_lbl = ys[s];
    for (int c = 0; c < N_CLASSES; c++) {
        double prob = ex[c] / sum_ex;
        ws[WS_DLOG + c] = (prob - (c == y_lbl ? 1.0 : 0.0)) * inv_bs;
    }
    return ((0.0 - (logits[y_lbl] - max_l)) + poly_log(sum_ex)) * inv_bs;
}

static void lora_bwd(double *ws, double *g, const double *base, const double *p, int xo, int uo,
                     int dyo, int wo, int ao, int bo, int duo, int dxo, int d_in, int d_out) {
    for (int i = 0; i < d_out; i++) {
        double dyi = ws[dyo + i] * LORA_SCALE;
        int brow = bo + i * LORA_R;
        for (int r = 0; r < LORA_R; r++) {
            g[brow + r] += dyi * ws[uo + r];
        }
    }
    for (int r = 0; r < LORA_R; r++) {
        ws[duo + r] = LORA_SCALE * dot_s(p, bo + r, LORA_R, ws, dyo, 1, d_out, 0.0);
    }
    for (int r = 0; r < LORA_R; r++) {
        double dur = ws[duo + r];
        int arow = ao + r * d_in;
        for (int j = 0; j < d_in; j++) {
            g[arow + j] += dur * ws[xo + j];
        }
    }
    if (dxo >= 0) {
        for (int j = 0; j < d_in; j++) {
            double a1 = dot_s(base, wo + j, d_in, ws, dyo, 1, d_out, 0.0);
            double a2 = dot_s(p, ao + j, d_in, ws, duo, 1, LORA_R, a1);
            ws[dxo + j] = a2;
        }
    }
}

static void bwd_sample(const double *base, const double *p, double *ws, double *g) {
    for (int c = 0; c < N_CLASSES; c++) {
        double dlc = ws[WS_DLOG + c];
        g[OFF_BC + c] += dlc;
        int row = OFF_DWC + c * D_MODEL;
        for (int j = 0; j < D_MODEL; j++) {
            g[row + j] += dlc * ws[WS_N2 + j];
        }
    }
    for (int j = 0; j < D_MODEL; j++) {
        double acc = 0.0;
        for (int c = 0; c < N_CLASSES; c++) {
            int idx = c * D_MODEL + j;
            acc += (base[OFF_WC + idx] + p[OFF_DWC + idx]) * ws[WS_DLOG + c];
        }
        ws[WS_DN2 + j] = acc;
    }
    double inv_std2 = ws[WS_INVSTD2];
    double s1 = 0.0;
    double s2 = 0.0;
    for (int j = 0; j < D_MODEL; j++) {
        double dg = ws[WS_DN2 + j] * base[OFF_LN2_G + j];
        s1 += dg;
        s2 += dg * ws[WS_XH2 + j];
    }
    double sc = inv_std2 / (double)D_MODEL;
    for (int j = 0; j < D_MODEL; j++) {
        double dg = ws[WS_DN2 + j] * base[OFF_LN2_G + j];
        ws[WS_DRES + j] = sc * ((double)D_MODEL * dg - s1 - ws[WS_XH2 + j] * s2);
    }
    lora_bwd(ws, g, base, p, WS_A1, WS_U2, WS_DRES, OFF_W2, OFF_A2, OFF_B2_LORA, WS_DU2, WS_DA1,
             D_HIDDEN, D_MODEL);
    for (int h = 0; h < D_HIDDEN; h++) {
        double z = ws[WS_Z1 + h];
        double th = ws[WS_TH1 + h];
        double sech2 = 1.0 - th * th;
        double d_in = GELU_K * (1.0 + 3.0 * GELU_C * z * z);
        double dgelu = 0.5 * (1.0 + th) + 0.5 * z * sech2 * d_in;
        ws[WS_DZ1 + h] = ws[WS_DA1 + h] * dgelu;
    }
    lora_bwd(ws, g, base, p, WS_N1, WS_U1, WS_DZ1, OFF_W1, OFF_A1, OFF_B1_LORA, WS_DU1, -1,
             D_MODEL, D_HIDDEN);
}

static int adamw_step(double *p, double *m, double *v, const double *g, double lr, double bc1,
                      double bc2) {
    double gn = sqrt(dot_s(g, 0, 1, g, 0, 1, N_TRAIN, 0.0));
    int clipped = gn > MAX_GRAD_NORM ? 1 : 0;
    double cs = clipped ? (MAX_GRAD_NORM / gn) : 1.0;
    for (int i = 0; i < N_TRAIN; i++) {
        double gi = g[i] * cs;
        double mi = BETA1 * m[i] + (1.0 - BETA1) * gi;
        double vi = BETA2 * v[i] + (1.0 - BETA2) * gi * gi;
        double wd = i < N_DECAY ? (lr * WEIGHT_DECAY * p[i]) : 0.0;
        m[i] = mi;
        v[i] = vi;
        p[i] = p[i] - wd - lr * (mi / bc1) / (sqrt(vi / bc2) + ADAM_EPS);
    }
    return clipped;
}

static int parse_scale(const char *s) {
    int acc = 0;
    int ok = (s != NULL && s[0] != '\0') ? 1 : 0;
    for (int i = 0; ok && s[i] != '\0'; i++) {
        int b = (unsigned char)s[i] - 48;
        if (b >= 0 && b <= 9 && acc <= 1000000) {
            acc = acc * 10 + b;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0 && acc <= 1000000) ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int steps = scale * STEPS_PER_SCALE;
    int w0 = steps / 10;
    int warmup = w0 < 1 ? 1 : w0;
    int decay_steps = steps - warmup;
    if (decay_steps < 1) {
        decay_steps = 1;
    }

    double *xs = (double *)calloc((size_t)(N_SAMPLES * D_MODEL), sizeof(double));
    int *ys = (int *)calloc((size_t)N_SAMPLES, sizeof(int));
    double *base = (double *)calloc((size_t)N_BASE, sizeof(double));
    double *p = (double *)calloc((size_t)N_TRAIN, sizeof(double));
    double *m = (double *)calloc((size_t)N_TRAIN, sizeof(double));
    double *v = (double *)calloc((size_t)N_TRAIN, sizeof(double));
    double *g = (double *)calloc((size_t)N_TRAIN, sizeof(double));
    double *ws = (double *)calloc((size_t)WS_LEN, sizeof(double));
    if (!xs || !ys || !base || !p || !m || !v || !g || !ws) {
        return 1;
    }

    build_dataset(xs, ys);
    init_base(base);
    init_theta(p);

    double b1p = 1.0;
    double b2p = 1.0;
    double init_loss = 0.0;
    double final_loss = 0.0;
    int clips = 0;
    U64 loss_h = u64_init();

    for (int step = 0; step < steps; step++) {
        int b_start = (step % N_BATCHES) * BATCH_SIZE;
        for (int i = 0; i < N_TRAIN; i++) {
            g[i] = 0.0;
        }
        double ls = 0.0;
        for (int b = 0; b < BATCH_SIZE; b++) {
            ls += fwd_sample(xs, ys, b_start + b, base, p, ws, 1.0 / (double)BATCH_SIZE);
            bwd_sample(base, p, ws, g);
        }
        b1p *= BETA1;
        b2p *= BETA2;
        double lr = 0.0;
        if (step < warmup) {
            lr = LR_MAX * (double)(step + 1) / (double)warmup;
        } else {
            double prog = (double)(step - warmup) / (double)decay_steps;
            lr = LR_MIN + 0.5 * (LR_MAX - LR_MIN) * (1.0 + poly_cos(PI_VAL * prog));
        }
        clips += adamw_step(p, m, v, g, lr, 1.0 - b1p, 1.0 - b2p);
        loss_h = fnv_f64(loss_h, ls);
        if (step == 0) {
            init_loss = ls;
        }
        final_loss = ls;
    }

    double lora_sq = dot_s(p, 0, 1, p, 0, 1, N_LORA, 0.0);
    U64 fl_bits = f64_bits(final_loss);
    U64 adapter_h = fnv_arr(p, N_TRAIN);

    printf("neural_lora_adamw_train scale=%d steps=%d init_loss_e6=%lld final_loss_e6=%lld "
           "final_loss_hex=%08x%08x clips=%d lora_l2_e6=%lld loss_fnv64=%08x%08x "
           "adapter_fnv64=%08x%08x\n",
           scale, steps, (long long)qr(init_loss, 1.0e6), (long long)qr(final_loss, 1.0e6),
           fl_bits.hi, fl_bits.lo, clips, (long long)qr(sqrt(lora_sq), 1.0e6), loss_h.hi, loss_h.lo,
           adapter_h.hi, adapter_h.lo);

    free(xs);
    free(ys);
    free(base);
    free(p);
    free(m);
    free(v);
    free(g);
    free(ws);
    return 0;
}
