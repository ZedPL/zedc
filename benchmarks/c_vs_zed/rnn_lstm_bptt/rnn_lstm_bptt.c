/*
 * Multi-Step LSTM Recurrent Neural Network (Forward + Analytical BPTT + Clipping + Adam)
 * Training & Evaluation Benchmark (ISO C99 Reference).
 *
 * Architecture:
 *   Input(D_IN=8) -> Single-Layer LSTM(D_H=16, gates i/f/g/o, sigmoid/tanh)
 *   unrolled over SEQ_LEN=12 time steps -> Linear Readout(16->4) -> MSE Loss.
 *
 * Exact analytical Backpropagation Through Time (BPTT), global L2 gradient norm clipping
 * (max_norm=0.025), and Adam optimizer (lr=0.015, beta1=0.9, beta2=0.999, eps=1e-8).
 * Pure IEEE-754 polynomial exp/sigmoid/tanh + hardware sqrt for bit-exact parity with Pure-Zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int D_IN = 8;
static const int D_H = 16;
static const int D_OUT = 4;
static const int G_DIM = 64;
static const int SEQ_LEN = 12;
static const int BATCH_SIZE = 8;

static const int OFF_WX = 0;
static const int OFF_WH = 512;
static const int OFF_BG = 1536;
static const int OFF_WY = 1600;
static const int OFF_BY = 1664;
static const int N_PARAMS = 1668;

static const int WS_H = 0;
static const int WS_C = 208;
static const int WS_GATES = 416;
static const int WS_DY = 1376;
static const int WS_DH_NEXT = 1424;
static const int WS_DC_NEXT = 1440;
static const int WS_DH = 1456;
static const int WS_DZ = 1472;
static const int WS_SZ = 1536;

static const double LR = 0.015;
static const double BETA1 = 0.9;
static const double BETA2 = 0.999;
static const double ADAM_EPS = 1.0e-8;
static const double MAX_GRAD_NORM = 0.025;

static const double LN2 = 0.693147180559945309417232121458176568;
static const double INV_LN2 = 1.442695040888963407359924681001892137;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double *xs;
    double *ys;
} SeqDataset;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = fnv64_byte(h, v & 0xFFu);
    h = fnv64_byte(h, (v >> 8) & 0xFFu);
    h = fnv64_byte(h, (v >> 16) & 0xFFu);
    h = fnv64_byte(h, (v >> 24) & 0xFFu);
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

static inline int64_t quant_round(double x, double sc) {
    double v = x * sc;
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static inline int lcg_next(int s) {
    return (int)(((int64_t)(s & 0x7FFFFFFF) * 1103515245LL + 12345LL) & 0x7FFFFFFFLL);
}

static double poly_exp(double x) {
    if (x < -40.0) {
        return 0.0;
    }
    double sc = x * INV_LN2;
    int k = (int)(sc >= 0.0 ? (sc + 0.5) : (sc - 0.5));
    double r = x - (double)k * LN2;
    double p3 = 1.0 + r * (1.0 / 6.0) * (1.0 + r * (1.0 / 7.0) * (1.0 + r * (1.0 / 8.0) * (1.0 + r * (1.0 / 9.0))));
    double p6 = 1.0 + r * (1.0 / 3.0) * (1.0 + r * (1.0 / 4.0) * (1.0 + r * (1.0 / 5.0) * p3));
    double p8 = 1.0 + r * (1.0 + r * 0.5 * p6);
    int n = (k < 0) ? -k : k;
    double f = (k < 0) ? 0.5 : 2.0;
    double p = p8;
    for (int i = 0; i < n; i++) {
        p = p * f;
    }
    return p;
}

static inline double sigmoid_f64(double x) {
    if (x >= 0.0) {
        double e = poly_exp(0.0 - x);
        return 1.0 / (1.0 + e);
    }
    double e = poly_exp(x);
    return e / (1.0 + e);
}

static inline double tanh_f64(double x) {
    if (x >= 0.0) {
        double e = poly_exp(0.0 - 2.0 * x);
        return (1.0 - e) / (1.0 + e);
    }
    double e = poly_exp(2.0 * x);
    return (e - 1.0) / (e + 1.0);
}

static double tri_wave(int phase, int period) {
    int m = phase % period;
    int half = period / 2;
    int v = (m < half) ? m : (period - m);
    return (double)v / (double)half * 2.0 - 1.0;
}

static void build_dataset(SeqDataset *ds) {
    int total_x = BATCH_SIZE * SEQ_LEN * D_IN;
    int total_y = BATCH_SIZE * SEQ_LEN * D_OUT;
    ds->xs = (double *)calloc((size_t)total_x, sizeof(double));
    ds->ys = (double *)calloc((size_t)total_y, sizeof(double));

    for (int s = 0; s < BATCH_SIZE; s++) {
        for (int t = 0; t < SEQ_LEN; t++) {
            int base = (s * SEQ_LEN + t) * D_IN;
            ds->xs[base + 0] = tri_wave(t + s * 2, 8);
            ds->xs[base + 1] = tri_wave(t * 2 + s, 10);
            ds->xs[base + 2] = (((t + s) % 4) == 0) ? 0.85 : -0.25;
            ds->xs[base + 3] = ((double)((t * 5 + s * 3) % 11) - 5.0) * 0.16;
            ds->xs[base + 4] = tri_wave(t + s * 3 + 1, 6);
            ds->xs[base + 5] = (t >= (s % 4) + 2) ? 0.60 : -0.40;
            ds->xs[base + 6] = ((double)((t * 7 + s * 5) % 13) - 6.0) * 0.12;
            ds->xs[base + 7] = (double)(t - 5) * 0.12 + (double)(s - 3) * 0.05;
        }
    }

    for (int s = 0; s < BATCH_SIZE; s++) {
        double mem0 = 0.0;
        double mem1 = 0.0;
        for (int t = 0; t < SEQ_LEN; t++) {
            int x0 = (s * SEQ_LEN + t) * D_IN;
            int xp = (s * SEQ_LEN + (t > 0 ? t - 1 : 0)) * D_IN;
            int y0 = (s * SEQ_LEN + t) * D_OUT;
            mem0 = 0.65 * mem0 + 0.35 * ds->xs[x0 + 0] + 0.20 * ds->xs[x0 + 2];
            mem1 = 0.55 * mem1 + 0.30 * ds->xs[x0 + 1] - 0.25 * ds->xs[x0 + 4];
            ds->ys[y0 + 0] = tanh_f64(mem0 + 0.40 * ds->xs[xp + 3]);
            ds->ys[y0 + 1] = tanh_f64(mem1 - 0.35 * ds->xs[x0 + 5]);
            ds->ys[y0 + 2] = tanh_f64(0.50 * ds->xs[x0 + 0] * ds->xs[x0 + 1] + 0.45 * mem0);
            ds->ys[y0 + 3] = tanh_f64(0.35 * ds->xs[x0 + 6] + 0.30 * ds->xs[xp + 7] - 0.40 * mem1);
        }
    }
}

static int fill_rand(double *p, int off, int count, double scale, int seed) {
    for (int i = 0; i < count; i++) {
        seed = lcg_next(seed);
        p[off + i] = ((double)(seed & 65535) / 32768.0 - 1.0) * scale;
    }
    return seed;
}

static void init_params(double *p) {
    for (int i = 0; i < N_PARAMS; i++) {
        p[i] = 0.0;
    }
    for (int u = 0; u < D_H; u++) {
        p[OFF_BG + D_H + u] = 1.0;
    }
    int s1 = fill_rand(p, OFF_WX, G_DIM * D_IN, 0.22, 135791);
    int s2 = fill_rand(p, OFF_WH, G_DIM * D_H, 0.16, s1);
    (void)fill_rand(p, OFF_WY, D_OUT * D_H, 0.24, s2);
}

static double fwd_sequence(const SeqDataset *ds, int s, const double *p, double *ws) {
    double inv_norm = 1.0 / (double)(BATCH_SIZE * SEQ_LEN * D_OUT);
    for (int u = 0; u < D_H; u++) {
        ws[WS_H + u] = 0.0;
        ws[WS_C + u] = 0.0;
    }
    double loss_sum = 0.0;
    for (int t = 0; t < SEQ_LEN; t++) {
        int x_off = (s * SEQ_LEN + t) * D_IN;
        int h_prev = WS_H + t * D_H;
        int h_cur = WS_H + (t + 1) * D_H;
        int c_prev = WS_C + t * D_H;
        int c_cur = WS_C + (t + 1) * D_H;
        int g_off = WS_GATES + t * 5 * D_H;

        for (int r = 0; r < G_DIM; r++) {
            double acc = p[OFF_BG + r];
            int wx_row = OFF_WX + r * D_IN;
            for (int j = 0; j < D_IN; j++) {
                acc = acc + p[wx_row + j] * ds->xs[x_off + j];
            }
            int wh_row = OFF_WH + r * D_H;
            for (int j = 0; j < D_H; j++) {
                acc = acc + p[wh_row + j] * ws[h_prev + j];
            }
            ws[WS_DZ + r] = acc;
        }

        for (int u = 0; u < D_H; u++) {
            double gi = sigmoid_f64(ws[WS_DZ + u]);
            double gf_v = sigmoid_f64(ws[WS_DZ + D_H + u]);
            double gg = tanh_f64(ws[WS_DZ + 2 * D_H + u]);
            double go = sigmoid_f64(ws[WS_DZ + 3 * D_H + u]);
            double c_val = gf_v * ws[c_prev + u] + gi * gg;
            double tc = tanh_f64(c_val);
            ws[g_off + u] = gi;
            ws[g_off + D_H + u] = gf_v;
            ws[g_off + 2 * D_H + u] = gg;
            ws[g_off + 3 * D_H + u] = go;
            ws[g_off + 4 * D_H + u] = tc;
            ws[c_cur + u] = c_val;
            ws[h_cur + u] = go * tc;
        }

        int y_off = (s * SEQ_LEN + t) * D_OUT;
        int dy_off = WS_DY + t * D_OUT;
        double step_loss = 0.0;
        for (int k = 0; k < D_OUT; k++) {
            double acc = p[OFF_BY + k];
            int wy_row = OFF_WY + k * D_H;
            for (int u = 0; u < D_H; u++) {
                acc = acc + p[wy_row + u] * ws[h_cur + u];
            }
            double err = acc - ds->ys[y_off + k];
            step_loss = step_loss + 0.5 * err * err;
            ws[dy_off + k] = err * inv_norm;
        }
        loss_sum = loss_sum + step_loss;
    }
    return loss_sum * inv_norm;
}

static void bptt_sequence(const SeqDataset *ds, int s, const double *p, double *ws, double *g) {
    for (int u = 0; u < D_H; u++) {
        ws[WS_DH_NEXT + u] = 0.0;
        ws[WS_DC_NEXT + u] = 0.0;
    }
    for (int t = SEQ_LEN - 1; t >= 0; t--) {
        int x_off = (s * SEQ_LEN + t) * D_IN;
        int h_prev = WS_H + t * D_H;
        int h_cur = WS_H + (t + 1) * D_H;
        int c_prev = WS_C + t * D_H;
        int g_off = WS_GATES + t * 5 * D_H;
        int dy_off = WS_DY + t * D_OUT;

        for (int u = 0; u < D_H; u++) {
            ws[WS_DH + u] = ws[WS_DH_NEXT + u];
        }
        for (int k = 0; k < D_OUT; k++) {
            double dy_k = ws[dy_off + k];
            g[OFF_BY + k] = g[OFF_BY + k] + dy_k;
            int wy_row = OFF_WY + k * D_H;
            for (int u = 0; u < D_H; u++) {
                g[wy_row + u] = g[wy_row + u] + dy_k * ws[h_cur + u];
                ws[WS_DH + u] = ws[WS_DH + u] + p[wy_row + u] * dy_k;
            }
        }

        for (int u = 0; u < D_H; u++) {
            double gi = ws[g_off + u];
            double gf_v = ws[g_off + D_H + u];
            double gg = ws[g_off + 2 * D_H + u];
            double go = ws[g_off + 3 * D_H + u];
            double tc = ws[g_off + 4 * D_H + u];
            double dh_u = ws[WS_DH + u];
            double dc = ws[WS_DC_NEXT + u] + dh_u * go * (1.0 - tc * tc);
            double do_u = dh_u * tc;
            double di_u = dc * gg;
            double df_u = dc * ws[c_prev + u];
            double dg_u = dc * gi;
            ws[WS_DC_NEXT + u] = dc * gf_v;
            ws[WS_DZ + u] = di_u * gi * (1.0 - gi);
            ws[WS_DZ + D_H + u] = df_u * gf_v * (1.0 - gf_v);
            ws[WS_DZ + 2 * D_H + u] = dg_u * (1.0 - gg * gg);
            ws[WS_DZ + 3 * D_H + u] = do_u * go * (1.0 - go);
        }

        for (int u = 0; u < D_H; u++) {
            ws[WS_DH_NEXT + u] = 0.0;
        }
        for (int r = 0; r < G_DIM; r++) {
            double dz_r = ws[WS_DZ + r];
            g[OFF_BG + r] = g[OFF_BG + r] + dz_r;
            int wx_row = OFF_WX + r * D_IN;
            for (int j = 0; j < D_IN; j++) {
                g[wx_row + j] = g[wx_row + j] + dz_r * ds->xs[x_off + j];
            }
            int wh_row = OFF_WH + r * D_H;
            for (int j = 0; j < D_H; j++) {
                g[wh_row + j] = g[wh_row + j] + dz_r * ws[h_prev + j];
                ws[WS_DH_NEXT + j] = ws[WS_DH_NEXT + j] + p[wh_row + j] * dz_r;
            }
        }
    }
}

static double run_batch(const SeqDataset *ds, const double *p, double *g, double *ws) {
    for (int i = 0; i < N_PARAMS; i++) {
        g[i] = 0.0;
    }
    double loss_sum = 0.0;
    for (int s = 0; s < BATCH_SIZE; s++) {
        loss_sum = loss_sum + fwd_sequence(ds, s, p, ws);
        bptt_sequence(ds, s, p, ws, g);
    }
    return loss_sum;
}

static int clip_and_adam_step(
    double *p,
    double *m,
    double *v,
    const double *g,
    double bc1,
    double bc2
) {
    double sq_sum = 0.0;
    for (int i = 0; i < N_PARAMS; i++) {
        sq_sum = sq_sum + g[i] * g[i];
    }
    double gnorm = sqrt(sq_sum);
    int clipped = (gnorm > MAX_GRAD_NORM) ? 1 : 0;
    double cscale = clipped ? (MAX_GRAD_NORM / gnorm) : 1.0;
    for (int i = 0; i < N_PARAMS; i++) {
        double gi = g[i] * cscale;
        double mi = BETA1 * m[i] + (1.0 - BETA1) * gi;
        double vi = BETA2 * v[i] + (1.0 - BETA2) * gi * gi;
        m[i] = mi;
        v[i] = vi;
        double m_hat = mi / bc1;
        double v_hat = vi / bc2;
        p[i] = p[i] - LR * m_hat / (sqrt(v_hat) + ADAM_EPS);
    }
    return clipped;
}

static double run_eval(const SeqDataset *ds, const double *p, double *ws) {
    double loss_sum = 0.0;
    for (int s = 0; s < BATCH_SIZE; s++) {
        loss_sum = loss_sum + fwd_sequence(ds, s, p, ws);
    }
    return loss_sum;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    long long acc = 0;
    for (const char *q = s; *q; q++) {
        if (*q < '0' || *q > '9' || acc > 1000000LL) {
            return def_val;
        }
        acc = acc * 10LL + (long long)(*q - '0');
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int steps = scale * 16;
    int mid_step = scale * 8;

    SeqDataset ds;
    build_dataset(&ds);

    double *p = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *m = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *v = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *g = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *ws = (double *)calloc((size_t)WS_SZ, sizeof(double));
    init_params(p);

    double init_loss = 0.0;
    double mid_loss = 0.0;
    double final_loss = 0.0;
    double b1_pow = 1.0;
    double b2_pow = 1.0;
    int clipped_steps = 0;
    uint64_t lhash = FNV64_OFFSET;

    for (int step = 0; step < steps; step++) {
        double bloss = run_batch(&ds, p, g, ws);
        b1_pow = b1_pow * BETA1;
        b2_pow = b2_pow * BETA2;
        clipped_steps += clip_and_adam_step(p, m, v, g, 1.0 - b1_pow, 1.0 - b2_pow);
        if (step == 0) {
            init_loss = bloss;
        }
        if (step == mid_step) {
            mid_loss = bloss;
        }
        final_loss = bloss;
        lhash = fnv64_f64(lhash, bloss);
    }

    double eval_loss = run_eval(&ds, p, ws);
    uint64_t wh = fnv64_f64(fnv64_arr(p, N_PARAMS), eval_loss);
    uint64_t gh = fnv64_arr(g, N_PARAMS);

    printf(
        "rnn_lstm_bptt scale=%d steps=%d batch=%d seq=%d in=%d hid=%d out=%d params=%d\n",
        scale, steps, BATCH_SIZE, SEQ_LEN, D_IN, D_H, D_OUT, N_PARAMS
    );
    printf(
        "trajectory init_loss_e6=%lld mid_loss_e6=%lld final_loss_e6=%lld eval_loss_e6=%lld clipped=%d\n",
        (long long)quant_round(init_loss, 1.0e6),
        (long long)quant_round(mid_loss, 1.0e6),
        (long long)quant_round(final_loss, 1.0e6),
        (long long)quant_round(eval_loss, 1.0e6),
        clipped_steps
    );
    printf(
        "checksum loss_fnv64=%016llx w_fnv64=%016llx g_fnv64=%016llx\n",
        (unsigned long long)lhash,
        (unsigned long long)wh,
        (unsigned long long)gh
    );

    free(ws);
    free(g);
    free(v);
    free(m);
    free(p);
    free(ds.ys);
    free(ds.xs);
    return 0;
}
