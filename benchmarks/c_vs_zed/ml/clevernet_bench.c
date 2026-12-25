/* CleverNet Dense Neural Network (64 -> 128 -> 128 -> 64 -> 16) Training & Inference Benchmark.
 * Reference C99 implementation using pure IEEE-754 f64 arithmetic for bit-exact parity with
 * Pure-Zed (`benchmarks/c_vs_zed/ml/clevernet_bench.zed`).
 *
 * Workload:
 *   Architecture : 64 -> 128 (ReLU) -> 128 (ReLU) -> 64 (Sigmoid) -> 16 (Linear + Softmax CE)
 *   Parameters   : 34,128 (W1:8192, b1:128, W2:16384, b2:128, W3:8192, b3:64, W4:1024, b4:16)
 *   Loss         : Numerically stable Softmax Cross-Entropy
 *   Optimizer    : SGD + Classical Momentum (lr=0.12, mu=0.9, l2_wd=0.0005 on weights)
 *   Dataset      : 160 deterministic synthetic 16-class samples (128 train / 32 test, batch=16)
 *   CLI scaling  : argv[1] = scale factor (default 1 = 32 epochs; 8 = 256 epochs)
 *
 * Compile:
 *   gcc -O3 -Wall -Wextra -Werror benchmarks/c_vs_zed/ml/clevernet_bench.c -o /tmp/w39_c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    D_IN = 64,
    H1 = 128,
    H2 = 128,
    H3 = 64,
    D_OUT = 16,
    OFF_W1 = 0,
    OFF_B1 = 8192,
    OFF_W2 = 8320,
    OFF_B2 = 24704,
    OFF_W3 = 24832,
    OFF_B3 = 33024,
    OFF_W4 = 33088,
    OFF_B4 = 34112,
    N_PARAMS = 34128,
    N_TRAIN = 128,
    N_TEST = 32,
    N_TOTAL = 160,
    BATCH = 16,
    N_BATCHES = 8,
    BASE_EPOCHS = 32,
    ACT_NONE = 0,
    ACT_RELU = 1,
    ACT_SIGMOID = 2
};

static const double LR = 0.12;
static const double MOMENTUM = 0.9;
static const double WD = 0.0005;

typedef struct {
    int w_off;
    int b_off;
    int in_d;
    int out_d;
} LayerDim;

static const LayerDim L1 = { OFF_W1, OFF_B1, D_IN, H1 };
static const LayerDim L2 = { OFF_W2, OFF_B2, H1, H2 };
static const LayerDim L3 = { OFF_W3, OFF_B3, H2, H3 };
static const LayerDim L4 = { OFF_W4, OFF_B4, H3, D_OUT };

typedef struct {
    uint32_t hi;
    uint32_t lo;
} H64;

typedef struct {
    int correct;
    double loss;
    H64 h;
} EvalOut;

static int validate_config(int scale) {
    if (scale <= 0 || scale > 1000) {
        return 0;
    }
    if ((D_IN % 4) != 0 || (H1 % 4) != 0 || (H2 % 4) != 0 || (H3 % 4) != 0 || (D_OUT % 4) != 0) {
        return 0;
    }
    if ((BATCH % 4) != 0 || BATCH * N_BATCHES != N_TRAIN || N_TRAIN + N_TEST != N_TOTAL) {
        return 0;
    }
    if (L1.w_off + L1.in_d * L1.out_d != L1.b_off || L1.b_off + L1.out_d != L2.w_off) {
        return 0;
    }
    if (L2.w_off + L2.in_d * L2.out_d != L2.b_off || L2.b_off + L2.out_d != L3.w_off) {
        return 0;
    }
    if (L3.w_off + L3.in_d * L3.out_d != L3.b_off || L3.b_off + L3.out_d != L4.w_off) {
        return 0;
    }
    if (L4.w_off + L4.in_d * L4.out_d != L4.b_off || L4.b_off + L4.out_d != N_PARAMS) {
        return 0;
    }
    return 1;
}

static int64_t lcg_next(int64_t s) {
    return (((s & 2147483647LL) * 1103515245LL) + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static int64_t r9(double x) {
    return round_i64(x * 1.0e9);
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
    int64_t e = (k >= 0) ? k : (0 - k);
    double b = (k >= 0) ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0LL) {
            sc = sc * b;
        }
        e = e >> 1;
        b = b * b;
    }
    return ((ev + od) / (ev - od)) * sc;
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

static H64 fnv_init(void) {
    H64 h;
    h.hi = 3421674724u;
    h.lo = 2216829733u;
    return h;
}

static H64 fnv_u32(H64 h, uint32_t v) {
    for (int k = 0; k < 4; ++k) {
        uint64_t xlo = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t plo = xlo * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32))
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
        double m = (x < 0.0) ? (0.0 - x) : x;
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
        double frac = (e > 0) ? (m - 1.0) : (m * 0.5);
        double t = frac * 1048576.0;
        int64_t mhi = (int64_t)t & 1048575LL;
        int64_t mlo = (int64_t)((t - (double)mhi) * 4294967296.0) & 4294967295LL;
        uint32_t sb = (x < 0.0) ? 2147483648u : 0u;
        whi = sb + (uint32_t)e * 1048576u + (uint32_t)mhi;
        wlo = (uint32_t)mlo;
    }
    h = fnv_u32(h, wlo);
    return fnv_u32(h, whi);
}

static int is_weight_idx(int i) {
    return (i < OFF_B1)
        || (i >= OFF_W2 && i < OFF_B2)
        || (i >= OFF_W3 && i < OFF_B3)
        || (i >= OFF_W4 && i < OFF_B4);
}

static void init_dataset(double *xs, int *ys) {
    int64_t seed = 4242421LL;
    for (int s = 0; s < N_TOTAL; ++s) {
        int cls = s % D_OUT;
        int sub = (s / D_OUT) % 2;
        int b1 = (cls + 5) % D_OUT;
        int b2 = (cls * 3 + 1 + sub * 2) % D_OUT;
        double sign = (sub == 0) ? 1.0 : -1.0;
        ys[s] = cls;
        for (int f = 0; f < D_IN; ++f) {
            seed = lcg_next(seed);
            double noise = (double)((seed % 1001LL) - 500LL) * 0.0008;
            int grp = f / 4;
            int lane = f % 4;
            double sig = 0.0;
            if (grp == cls) {
                sig = sign * (1.10 - 0.14 * (double)lane);
            } else if (grp == b1) {
                double alt = ((lane % 2) == 0) ? 0.70 : -0.70;
                sig = alt * ((sub == 0) ? 1.0 : -0.6);
            } else if (grp == b2) {
                sig = 0.55 - 0.09 * (double)lane;
            }
            xs[s * D_IN + f] = sig + noise;
        }
    }
}

static void init_params(double *p) {
    int64_t seed = 987654321LL;
    for (int i = 0; i < N_PARAMS; ++i) {
        if (i < OFF_B1) {
            seed = lcg_next(seed);
            p[i] = (double)((seed % 2001LL) - 1000LL) * 0.00022;
        } else if ((i >= OFF_W2 && i < OFF_B2) || (i >= OFF_W3 && i < OFF_B3)) {
            seed = lcg_next(seed);
            p[i] = (double)((seed % 2001LL) - 1000LL) * 0.00016;
        } else if (i >= OFF_W4 && i < OFF_B4) {
            seed = lcg_next(seed);
            p[i] = (double)((seed % 2001LL) - 1000LL) * 0.00020;
        } else {
            p[i] = 0.0;
        }
    }
}

static void gather_batch(
    const double *ds_x,
    const int *ds_y,
    double *xb,
    int *yb,
    int ep,
    int bi
) {
    for (int b = 0; b < BATCH; ++b) {
        int s = ((bi * BATCH + b) * 19 + ep * 13) % N_TRAIN;
        yb[b] = ds_y[s];
        int src_off = s * D_IN;
        int dst_off = b * D_IN;
        for (int f = 0; f < D_IN; ++f) {
            xb[dst_off + f] = ds_x[src_off + f];
        }
    }
}

static void linear_fwd(
    const double *p,
    LayerDim d,
    const double *x,
    double *z,
    double *a,
    int batch,
    int act
) {
    int in_d = d.in_d;
    int out_d = d.out_d;
    int w_off = d.w_off;
    int b_off = d.b_off;
    for (int b = 0; b < batch; ++b) {
        int xr = b * in_d;
        int orow = b * out_d;
        for (int o = 0; o < out_d; ++o) {
            int wr = w_off + o * in_d;
            double s = p[b_off + o];
            for (int i = 0; i < in_d; i += 4) {
                double s0 = s + x[xr + i] * p[wr + i];
                double s1 = s0 + x[xr + i + 1] * p[wr + i + 1];
                double s2 = s1 + x[xr + i + 2] * p[wr + i + 2];
                s = s2 + x[xr + i + 3] * p[wr + i + 3];
            }
            z[orow + o] = s;
            if (act == ACT_RELU) {
                a[orow + o] = (s > 0.0) ? s : 0.0;
            } else if (act == ACT_SIGMOID) {
                a[orow + o] = 1.0 / (1.0 + exp_approx(0.0 - s));
            }
        }
    }
}

static double softmax_ce_loss_grad(const double *z4, const int *yb, double *dz4, int batch) {
    double inv_b = 1.0 / (double)batch;
    double lsum = 0.0;
    for (int b = 0; b < batch; ++b) {
        int y = yb[b];
        int row = b * D_OUT;
        double mx = z4[row];
        for (int c = 1; c < D_OUT; ++c) {
            double zv = z4[row + c];
            if (zv > mx) {
                mx = zv;
            }
        }
        double esum = 0.0;
        for (int c = 0; c < D_OUT; ++c) {
            esum = esum + exp_approx(z4[row + c] - mx);
        }
        double inv_esum = 1.0 / esum;
        lsum = lsum + (mx + log_approx(esum) - z4[row + y]);
        for (int c = 0; c < D_OUT; ++c) {
            double prob = exp_approx(z4[row + c] - mx) * inv_esum;
            double tgt = (c == y) ? 1.0 : 0.0;
            dz4[row + c] = (prob - tgt) * inv_b;
        }
    }
    return lsum * inv_b;
}

static void linear_bwd_params(const double *dz, const double *a, double *g, LayerDim d) {
    int in_d = d.in_d;
    int out_d = d.out_d;
    int w_off = d.w_off;
    int b_off = d.b_off;
    for (int o = 0; o < out_d; ++o) {
        double db = 0.0;
        for (int b = 0; b < BATCH; b += 4) {
            double s0 = db + dz[b * out_d + o];
            double s1 = s0 + dz[(b + 1) * out_d + o];
            double s2 = s1 + dz[(b + 2) * out_d + o];
            db = s2 + dz[(b + 3) * out_d + o];
        }
        g[b_off + o] = db;
        int wr = w_off + o * in_d;
        for (int i = 0; i < in_d; ++i) {
            double dw = 0.0;
            for (int b = 0; b < BATCH; b += 4) {
                double s0 = dw + dz[b * out_d + o] * a[b * in_d + i];
                double s1 = s0 + dz[(b + 1) * out_d + o] * a[(b + 1) * in_d + i];
                double s2 = s1 + dz[(b + 2) * out_d + o] * a[(b + 2) * in_d + i];
                dw = s2 + dz[(b + 3) * out_d + o] * a[(b + 3) * in_d + i];
            }
            g[wr + i] = dw;
        }
    }
}

static void linear_bwd_in(
    const double *dz_next,
    const double *p,
    LayerDim d,
    const double *z_prev,
    const double *a_prev,
    double *dz_prev,
    int act_prev
) {
    int in_d = d.in_d;
    int out_d = d.out_d;
    int w_off = d.w_off;
    for (int b = 0; b < BATCH; ++b) {
        int nr = b * out_d;
        int pr = b * in_d;
        for (int i = 0; i < in_d; ++i) {
            double s = 0.0;
            for (int o = 0; o < out_d; o += 4) {
                double s0 = s + dz_next[nr + o] * p[w_off + o * in_d + i];
                double s1 = s0 + dz_next[nr + o + 1] * p[w_off + (o + 1) * in_d + i];
                double s2 = s1 + dz_next[nr + o + 2] * p[w_off + (o + 2) * in_d + i];
                s = s2 + dz_next[nr + o + 3] * p[w_off + (o + 3) * in_d + i];
            }
            if (act_prev == ACT_RELU) {
                dz_prev[pr + i] = (z_prev[pr + i] > 0.0) ? s : 0.0;
            } else {
                double av = a_prev[pr + i];
                dz_prev[pr + i] = s * av * (1.0 - av);
            }
        }
    }
}

static void sgd_momentum_step(double *p, const double *g, double *v) {
    for (int i = 0; i < N_PARAMS; ++i) {
        double pi = p[i];
        double gi = g[i] + (is_weight_idx(i) ? (WD * pi) : 0.0);
        double vi = MOMENTUM * v[i] + gi;
        v[i] = vi;
        p[i] = pi - LR * vi;
    }
}

static EvalOut eval_split(
    const double *p,
    const double *ds_x,
    const int *ds_y,
    int start,
    int count
) {
    double *xe = (double *)calloc((size_t)(count * D_IN), sizeof(double));
    double *z1 = (double *)calloc((size_t)(count * H1), sizeof(double));
    double *a1 = (double *)calloc((size_t)(count * H1), sizeof(double));
    double *z2 = (double *)calloc((size_t)(count * H2), sizeof(double));
    double *a2 = (double *)calloc((size_t)(count * H2), sizeof(double));
    double *z3 = (double *)calloc((size_t)(count * H3), sizeof(double));
    double *a3 = (double *)calloc((size_t)(count * H3), sizeof(double));
    double *z4 = (double *)calloc((size_t)(count * D_OUT), sizeof(double));
    for (int idx = 0; idx < count * D_IN; ++idx) {
        xe[idx] = ds_x[start * D_IN + idx];
    }
    linear_fwd(p, L1, xe, z1, a1, count, ACT_RELU);
    linear_fwd(p, L2, a1, z2, a2, count, ACT_RELU);
    linear_fwd(p, L3, a2, z3, a3, count, ACT_SIGMOID);
    linear_fwd(p, L4, a3, z4, NULL, count, ACT_NONE);

    int cor = 0;
    double lsum = 0.0;
    H64 h = fnv_init();
    for (int s = 0; s < count; ++s) {
        int y = ds_y[start + s];
        int row = s * D_OUT;
        double bv = z4[row];
        int bc = 0;
        for (int c = 0; c < D_OUT; ++c) {
            double zv = z4[row + c];
            h = fnv_f64(h, zv);
            if (c > 0 && zv > bv) {
                bv = zv;
                bc = c;
            }
        }
        double esum = 0.0;
        for (int c = 0; c < D_OUT; ++c) {
            esum = esum + exp_approx(z4[row + c] - bv);
        }
        lsum = lsum + (bv + log_approx(esum) - z4[row + y]);
        if (bc == y) {
            cor = cor + 1;
        }
    }
    free(xe);
    free(z1);
    free(a1);
    free(z2);
    free(a2);
    free(z3);
    free(a3);
    free(z4);
    EvalOut out;
    out.correct = cor;
    out.loss = lsum / (double)count;
    out.h = h;
    return out;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        char ch = s[i];
        if (ch < '0' || ch > '9' || acc > 1000) {
            return def_val;
        }
        acc = acc * 10 + (ch - '0');
    }
    return (acc > 0 && acc <= 1000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    if (!validate_config(scale)) {
        fprintf(stderr, "invalid clevernet configuration\n");
        return 1;
    }
    int epochs = scale * BASE_EPOCHS;
    int total_steps = epochs * N_BATCHES;

    double *ds_x = (double *)calloc((size_t)(N_TOTAL * D_IN), sizeof(double));
    int *ds_y = (int *)calloc((size_t)N_TOTAL, sizeof(int));
    double *p = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *g = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *v = (double *)calloc((size_t)N_PARAMS, sizeof(double));
    double *xb = (double *)calloc((size_t)(BATCH * D_IN), sizeof(double));
    int *yb = (int *)calloc((size_t)BATCH, sizeof(int));
    double *z1 = (double *)calloc((size_t)(BATCH * H1), sizeof(double));
    double *a1 = (double *)calloc((size_t)(BATCH * H1), sizeof(double));
    double *z2 = (double *)calloc((size_t)(BATCH * H2), sizeof(double));
    double *a2 = (double *)calloc((size_t)(BATCH * H2), sizeof(double));
    double *z3 = (double *)calloc((size_t)(BATCH * H3), sizeof(double));
    double *a3 = (double *)calloc((size_t)(BATCH * H3), sizeof(double));
    double *z4 = (double *)calloc((size_t)(BATCH * D_OUT), sizeof(double));
    double *dz4 = (double *)calloc((size_t)(BATCH * D_OUT), sizeof(double));
    double *dz3 = (double *)calloc((size_t)(BATCH * H3), sizeof(double));
    double *dz2 = (double *)calloc((size_t)(BATCH * H2), sizeof(double));
    double *dz1 = (double *)calloc((size_t)(BATCH * H1), sizeof(double));

    init_dataset(ds_x, ds_y);
    init_params(p);
    double init_loss = eval_split(p, ds_x, ds_y, 0, N_TRAIN).loss;
    double ep_loss = 0.0;
    double last_loss = init_loss;

    for (int step = 0; step < total_steps; ++step) {
        int ep = step / N_BATCHES;
        int bi = step % N_BATCHES;
        gather_batch(ds_x, ds_y, xb, yb, ep, bi);
        linear_fwd(p, L1, xb, z1, a1, BATCH, ACT_RELU);
        linear_fwd(p, L2, a1, z2, a2, BATCH, ACT_RELU);
        linear_fwd(p, L3, a2, z3, a3, BATCH, ACT_SIGMOID);
        linear_fwd(p, L4, a3, z4, NULL, BATCH, ACT_NONE);
        double bl = softmax_ce_loss_grad(z4, yb, dz4, BATCH);
        linear_bwd_params(dz4, a3, g, L4);
        linear_bwd_in(dz4, p, L4, z3, a3, dz3, ACT_SIGMOID);
        linear_bwd_params(dz3, a2, g, L3);
        linear_bwd_in(dz3, p, L3, z2, a2, dz2, ACT_RELU);
        linear_bwd_params(dz2, a1, g, L2);
        linear_bwd_in(dz2, p, L2, z1, a1, dz1, ACT_RELU);
        linear_bwd_params(dz1, xb, g, L1);
        sgd_momentum_step(p, g, v);
        ep_loss = (bi == 0) ? bl : (ep_loss + bl);
        if (bi == N_BATCHES - 1) {
            last_loss = ep_loss / (double)N_BATCHES;
        }
    }

    EvalOut ev_tr = eval_split(p, ds_x, ds_y, 0, N_TRAIN);
    EvalOut ev_te = eval_split(p, ds_x, ds_y, N_TRAIN, N_TEST);

    double l2sq = 0.0;
    double l1s = 0.0;
    H64 h_w = fnv_init();
    for (int i = 0; i < N_PARAMS; ++i) {
        double pi = p[i];
        l2sq = l2sq + pi * pi;
        l1s = l1s + ((pi < 0.0) ? (0.0 - pi) : pi);
        h_w = fnv_f64(h_w, pi);
    }
    double p_l2 = sqrt(l2sq);

    H64 h1 = fnv_u32(fnv_u32(fnv_init(), h_w.lo), h_w.hi);
    H64 h2 = fnv_u32(fnv_u32(h1, ev_te.h.lo), ev_te.h.hi);
    H64 h3 = fnv_f64(fnv_f64(fnv_f64(h2, init_loss), last_loss), ev_te.loss);
    H64 h_all = fnv_u32(
        fnv_u32(fnv_f64(fnv_f64(h3, p_l2), l1s), (uint32_t)ev_tr.correct),
        (uint32_t)ev_te.correct
    );

    printf(
        "bench=clevernet_dense scale=%d epochs=%d steps=%d arch=64-128-128-64-16 "
        "params=%d train=%d test=%d batch=%d\n"
        "metrics init_loss_e9=%lld final_train_loss_e9=%lld test_loss_e9=%lld "
        "train_acc=%d/%d test_acc=%d/%d\n"
        "digest p_l2_e9=%lld p_l1_e9=%lld weight_fnv64=%08x%08x "
        "logits_fnv64=%08x%08x all_fnv64=%08x%08x\n",
        scale,
        epochs,
        total_steps,
        N_PARAMS,
        N_TRAIN,
        N_TEST,
        BATCH,
        (long long)r9(init_loss),
        (long long)r9(last_loss),
        (long long)r9(ev_te.loss),
        ev_tr.correct,
        N_TRAIN,
        ev_te.correct,
        N_TEST,
        (long long)r9(p_l2),
        (long long)r9(l1s),
        h_w.hi,
        h_w.lo,
        ev_te.h.hi,
        ev_te.h.lo,
        h_all.hi,
        h_all.lo
    );

    free(ds_x);
    free(ds_y);
    free(p);
    free(g);
    free(v);
    free(xb);
    free(yb);
    free(z1);
    free(a1);
    free(z2);
    free(a2);
    free(z3);
    free(a3);
    free(z4);
    free(dz4);
    free(dz3);
    free(dz2);
    free(dz1);
    return 0;
}
