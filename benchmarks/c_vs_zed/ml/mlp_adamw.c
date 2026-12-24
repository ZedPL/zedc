/* 3-Layer MLP (32 -> 64 -> 64 -> 8) Mini-Batch Training (Forward + Backprop + AdamW) & Inference.
 * Reference C99 implementation using pure IEEE-754 f64 arithmetic and hardware sqrtsd (via <math.h>
 * sqrt) for bit-exact parity with Pure-Zed (`mlp_adamw.zed`).
 *
 * Workload:
 *   Architecture : 32 -> 64 (LeakyReLU 0.0625) -> 64 (LeakyReLU 0.0625) -> 8 (Linear)
 *   Parameters   : 6,792 (W1:2048, b1:64, W2:4096, b2:64, W3:512, b3:8)
 *   Loss         : Multi-class Huber loss (delta = 1.0) against one-hot targets
 *   Optimizer    : Decoupled AdamW (lr=0.004, beta1=0.9, beta2=0.999, eps=1e-8, wd=0.02 on weights)
 *   Dataset      : 64 deterministic synthetic samples (48 train / 16 test, mini-batch size 8)
 *   CLI scaling  : argv[1] = N epochs (default 4 = 1x; 32 = 8x)
 *
 * Compile:
 *   gcc -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
 *       benchmarks/c_vs_zed/ml/mlp_adamw.c -o /tmp/mlp_adamw_c -lm
 */
#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define D_IN 32
#define D_HID 64
#define D_OUT 8

#define OFF_W1 0
#define OFF_B1 2048
#define OFF_W2 2112
#define OFF_B2 6208
#define OFF_W3 6272
#define OFF_B3 6784
#define N_PARAMS 6792

#define N_TRAIN 48
#define N_TEST 16
#define N_TOTAL 64
#define BATCH 8
#define N_BATCHES 6
#define DEF_EPOCHS 4

#define LEAKY_ALPHA 0.0625
#define LR 0.004
#define WD 0.02
#define ADAM_B1 0.9
#define ADAM_1M_B1 0.1
#define ADAM_B2 0.999
#define ADAM_1M_B2 0.001
#define ADAM_EPS 1.0e-8

typedef struct {
    int w_off;
    int b_off;
    int in_d;
    int out_d;
} LayerDim;

static const LayerDim L1 = { OFF_W1, OFF_B1, D_IN, D_HID };
static const LayerDim L2 = { OFF_W2, OFF_B2, D_HID, D_HID };
static const LayerDim L3 = { OFF_W3, OFF_B3, D_HID, D_OUT };

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static int64_t r9(double x) {
    double s = x * 1.0e9;
    double adj = (s >= 0.0) ? (s + 0.5) : (s - 0.5);
    return (int64_t)adj;
}

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static U64 fnv64_init(void) {
    U64 h;
    h.hi = 0xcbf29ce4u;
    h.lo = 0x84222325u;
    return h;
}

static U64 fnv64_byte(U64 h, uint32_t b) {
    uint64_t lo = (uint64_t)(h.lo ^ (b & 0xffu));
    uint64_t hi = (uint64_t)h.hi;
    uint64_t lo_prod = lo * 435ULL;
    uint64_t carry = lo_prod >> 32;
    uint64_t hi_prod = hi * 435ULL + lo * 256ULL + carry;
    U64 out;
    out.hi = (uint32_t)(hi_prod & 0xffffffffULL);
    out.lo = (uint32_t)(lo_prod & 0xffffffffULL);
    return out;
}

static U64 fnv64_u32(U64 h, uint32_t v) {
    h = fnv64_byte(h, v & 0xffu);
    h = fnv64_byte(h, (v >> 8) & 0xffu);
    h = fnv64_byte(h, (v >> 16) & 0xffu);
    h = fnv64_byte(h, (v >> 24) & 0xffu);
    return h;
}

static U64 f64_ieee_words(double x) {
    U64 w;
    if (x == 0.0) {
        w.hi = 0u;
        w.lo = 0u;
        return w;
    }
    uint32_t sign = (x < 0.0) ? 1u : 0u;
    double ax = (x < 0.0) ? (0.0 - x) : x;
    int e = 1023;
    while (ax >= 2.0 && e < 2046) {
        ax = ax * 0.5;
        e = e + 1;
    }
    while (ax < 1.0 && e > 0) {
        ax = ax * 2.0;
        e = e - 1;
    }
    double frac = (e > 0) ? (ax - 1.0) : (ax * 0.5);
    double t = frac * 1048576.0;
    int64_t m_hi = (int64_t)t;
    int64_t m_lo = (int64_t)((t - (double)m_hi) * 4294967296.0);
    w.hi = sign * 2147483648u + (uint32_t)e * 1048576u + (uint32_t)m_hi;
    w.lo = (uint32_t)m_lo;
    return w;
}

static U64 fnv64_f64(U64 h, double x) {
    U64 w = f64_ieee_words(x);
    h = fnv64_u32(h, w.lo);
    h = fnv64_u32(h, w.hi);
    return h;
}

static U64 fnv64_arr(U64 h, const double *a, int len) {
    for (int i = 0; i < len; ++i) {
        h = fnv64_f64(h, a[i]);
    }
    return h;
}

static void init_dataset(double *xs, int *ys) {
    int64_t seed = 4242421LL;
    for (int s = 0; s < N_TOTAL; ++s) {
        int cls = s % D_OUT;
        int sub = (s / D_OUT) % 2;
        int b1 = (cls + 3) % D_OUT;
        int b2 = (cls * 3 + 1 + sub * 2) % D_OUT;
        double sign = (sub == 0) ? 1.0 : -1.0;
        ys[s] = cls;
        for (int f = 0; f < D_IN; ++f) {
            seed = lcg_next(seed);
            double noise = (double)((seed % 1001LL) - 500LL) * 0.0009;
            int grp = f / 4;
            int lane = f % 4;
            double sig = 0.0;
            if (grp == cls) {
                sig = sign * (0.95 - 0.12 * (double)lane);
            } else if (grp == b1) {
                double alt = (lane % 2 == 0) ? 0.65 : -0.65;
                sig = alt * ((sub == 0) ? 1.0 : -0.5);
            } else if (grp == b2) {
                sig = 0.50 - 0.08 * (double)lane;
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
            p[i] = (double)((seed % 2001LL) - 1000LL) * 0.00025;
        } else if (i >= OFF_W2 && i < OFF_B2) {
            seed = lcg_next(seed);
            p[i] = (double)((seed % 2001LL) - 1000LL) * 0.000175;
        } else if (i >= OFF_W3 && i < OFF_B3) {
            seed = lcg_next(seed);
            p[i] = (double)((seed % 2001LL) - 1000LL) * 0.000175;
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
        int s = ((bi * BATCH + b) * 17 + ep * 11) % N_TRAIN;
        yb[b] = ds_y[s];
        int src_off = s * D_IN;
        int dst_off = b * D_IN;
        for (int f = 0; f < D_IN; ++f) {
            xb[dst_off + f] = ds_x[src_off + f];
        }
    }
}

static void linear_fwd_lrelu(
    const double *p,
    LayerDim d,
    const double *x,
    double *z,
    double *a,
    int batch
) {
    for (int b = 0; b < batch; ++b) {
        int xr = b * d.in_d;
        int orow = b * d.out_d;
        for (int o = 0; o < d.out_d; ++o) {
            int wr = d.w_off + o * d.in_d;
            double acc = p[d.b_off + o];
            for (int i = 0; i < d.in_d; i += 4) {
                double s0 = acc + x[xr + i] * p[wr + i];
                double s1 = s0 + x[xr + i + 1] * p[wr + i + 1];
                double s2 = s1 + x[xr + i + 2] * p[wr + i + 2];
                acc = s2 + x[xr + i + 3] * p[wr + i + 3];
            }
            z[orow + o] = acc;
            a[orow + o] = (acc > 0.0) ? acc : (acc * LEAKY_ALPHA);
        }
    }
}

static void linear_fwd_out(
    const double *p,
    LayerDim d,
    const double *x,
    double *z,
    int batch
) {
    for (int b = 0; b < batch; ++b) {
        int xr = b * d.in_d;
        int orow = b * d.out_d;
        for (int o = 0; o < d.out_d; ++o) {
            int wr = d.w_off + o * d.in_d;
            double acc = p[d.b_off + o];
            for (int i = 0; i < d.in_d; i += 4) {
                double s0 = acc + x[xr + i] * p[wr + i];
                double s1 = s0 + x[xr + i + 1] * p[wr + i + 1];
                double s2 = s1 + x[xr + i + 2] * p[wr + i + 2];
                acc = s2 + x[xr + i + 3] * p[wr + i + 3];
            }
            z[orow + o] = acc;
        }
    }
}

static double huber_loss_grad(
    const double *z3,
    const int *yb,
    double *dz3,
    int batch
) {
    double inv_bc = 1.0 / (double)(batch * D_OUT);
    double loss_sum = 0.0;
    for (int b = 0; b < batch; ++b) {
        int y = yb[b];
        int row = b * D_OUT;
        for (int c = 0; c < D_OUT; ++c) {
            double r = z3[row + c] - ((c == y) ? 1.0 : 0.0);
            double ar = (r < 0.0) ? (0.0 - r) : r;
            double dr = (ar <= 1.0) ? r : ((r > 0.0) ? 1.0 : -1.0);
            loss_sum = loss_sum + ((ar <= 1.0) ? (0.5 * r * r) : (ar - 0.5));
            dz3[row + c] = dr * inv_bc;
        }
    }
    return loss_sum * inv_bc;
}

static void linear_bwd_params(
    const double *dz,
    const double *a,
    double *g,
    LayerDim d
) {
    int in_d = d.in_d;
    int out_d = d.out_d;
    int a1 = in_d;
    int a2 = 2 * in_d;
    int a3 = 3 * in_d;
    int a4 = 4 * in_d;
    int a5 = 5 * in_d;
    int a6 = 6 * in_d;
    int a7 = 7 * in_d;
    for (int o = 0; o < out_d; ++o) {
        double d0 = dz[o];
        double d1 = dz[out_d + o];
        double d2 = dz[2 * out_d + o];
        double d3 = dz[3 * out_d + o];
        double d4 = dz[4 * out_d + o];
        double d5 = dz[5 * out_d + o];
        double d6 = dz[6 * out_d + o];
        double d7 = dz[7 * out_d + o];
        g[d.b_off + o] = ((((((d0 + d1) + d2) + d3) + d4) + d5) + d6) + d7;
        int wr = d.w_off + o * in_d;
        for (int i = 0; i < in_d; ++i) {
            double s0 = d0 * a[i] + d1 * a[a1 + i];
            double s1 = s0 + d2 * a[a2 + i];
            double s2 = s1 + d3 * a[a3 + i];
            double s3 = s2 + d4 * a[a4 + i];
            double s4 = s3 + d5 * a[a5 + i];
            double s5 = s4 + d6 * a[a6 + i];
            g[wr + i] = s5 + d7 * a[a7 + i];
        }
    }
}

static void linear_bwd_in_lrelu(
    const double *dz_next,
    const double *p,
    LayerDim d,
    const double *z_prev,
    double *dz_prev
) {
    int in_d = d.in_d;
    int out_d = d.out_d;
    for (int b = 0; b < BATCH; ++b) {
        int nr = b * out_d;
        int pr = b * in_d;
        for (int i = 0; i < in_d; ++i) {
            double acc = 0.0;
            for (int o = 0; o < out_d; o += 4) {
                double s0 = acc + dz_next[nr + o] * p[d.w_off + o * in_d + i];
                double s1 = s0 + dz_next[nr + o + 1] * p[d.w_off + (o + 1) * in_d + i];
                double s2 = s1 + dz_next[nr + o + 2] * p[d.w_off + (o + 2) * in_d + i];
                acc = s2 + dz_next[nr + o + 3] * p[d.w_off + (o + 3) * in_d + i];
            }
            double zv = z_prev[pr + i];
            dz_prev[pr + i] = (zv > 0.0) ? acc : (acc * LEAKY_ALPHA);
        }
    }
}

static void adamw_step(
    double *p,
    const double *g,
    double *m,
    double *v,
    double inv_bc1,
    double inv_bc2
) {
    double wd_keep = 1.0 - LR * WD;
    for (int i = 0; i < N_PARAMS; ++i) {
        double gi = g[i];
        double mi = ADAM_B1 * m[i] + ADAM_1M_B1 * gi;
        double vi = ADAM_B2 * v[i] + ADAM_1M_B2 * (gi * gi);
        double step_v = LR * ((mi * inv_bc1) / (sqrt(vi * inv_bc2) + ADAM_EPS));
        int is_w = (i < OFF_B1) || (i >= OFF_W2 && i < OFF_B2) || (i >= OFF_W3 && i < OFF_B3);
        double decayed = is_w ? (p[i] * wd_keep) : p[i];
        m[i] = mi;
        v[i] = vi;
        p[i] = decayed - step_v;
    }
}

typedef struct {
    int correct;
    double loss;
    U64 h;
} EvalOut;

static EvalOut eval_split(
    const double *p,
    const double *ds_x,
    const int *ds_y,
    int start,
    int count
) {
    double xe[N_TOTAL * D_IN];
    double z1[N_TOTAL * D_HID];
    double a1[N_TOTAL * D_HID];
    double z2[N_TOTAL * D_HID];
    double a2[N_TOTAL * D_HID];
    double z3[N_TOTAL * D_OUT];

    for (int s = 0; s < count; ++s) {
        int src = (start + s) * D_IN;
        int dst = s * D_IN;
        for (int f = 0; f < D_IN; ++f) {
            xe[dst + f] = ds_x[src + f];
        }
    }
    linear_fwd_lrelu(p, L1, xe, z1, a1, count);
    linear_fwd_lrelu(p, L2, a1, z2, a2, count);
    linear_fwd_out(p, L3, a2, z3, count);

    int correct = 0;
    double loss_sum = 0.0;
    U64 h = fnv64_init();
    for (int s = 0; s < count; ++s) {
        int y = ds_y[start + s];
        int row = s * D_OUT;
        double best_v = z3[row];
        int best_c = 0;
        for (int c = 0; c < D_OUT; ++c) {
            double zv = z3[row + c];
            h = fnv64_f64(h, zv);
            if (c > 0 && zv > best_v) {
                best_v = zv;
                best_c = c;
            }
            double r = zv - ((c == y) ? 1.0 : 0.0);
            double ar = (r < 0.0) ? (0.0 - r) : r;
            loss_sum = loss_sum + ((ar <= 1.0) ? (0.5 * r * r) : (ar - 0.5));
        }
        if (best_c == y) {
            correct = correct + 1;
        }
    }
    EvalOut out;
    out.correct = correct;
    out.loss = loss_sum / (double)(count * D_OUT);
    out.h = h;
    return out;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int epochs = (argc > 1) ? parse_pos_int(argv[1], DEF_EPOCHS) : DEF_EPOCHS;

    double ds_x[N_TOTAL * D_IN];
    int ds_y[N_TOTAL];
    double p[N_PARAMS];
    double g[N_PARAMS];
    double m[N_PARAMS];
    double v[N_PARAMS];
    double xb[BATCH * D_IN];
    int yb[BATCH];
    double z1[BATCH * D_HID];
    double a1[BATCH * D_HID];
    double z2[BATCH * D_HID];
    double a2[BATCH * D_HID];
    double z3[BATCH * D_OUT];
    double dz3[BATCH * D_OUT];
    double dz2[BATCH * D_HID];
    double dz1[BATCH * D_HID];

    int64_t t0 = now_ns();
    init_dataset(ds_x, ds_y);
    init_params(p);
    for (int i = 0; i < N_PARAMS; ++i) {
        g[i] = 0.0;
        m[i] = 0.0;
        v[i] = 0.0;
    }

    EvalOut ev0 = eval_split(p, ds_x, ds_y, 0, N_TRAIN);
    double init_loss = ev0.loss;
    double last_loss = init_loss;
    double b1_pow = 1.0;
    double b2_pow = 1.0;
    int total_steps = epochs * N_BATCHES;
    double ep_loss = 0.0;

    for (int step = 0; step < total_steps; ++step) {
        int ep = step / N_BATCHES;
        int bi = step % N_BATCHES;
        gather_batch(ds_x, ds_y, xb, yb, ep, bi);
        linear_fwd_lrelu(p, L1, xb, z1, a1, BATCH);
        linear_fwd_lrelu(p, L2, a1, z2, a2, BATCH);
        linear_fwd_out(p, L3, a2, z3, BATCH);
        double bl = huber_loss_grad(z3, yb, dz3, BATCH);
        ep_loss = (bi == 0) ? bl : (ep_loss + bl);
        if (bi == N_BATCHES - 1) {
            last_loss = ep_loss / (double)N_BATCHES;
        }

        linear_bwd_params(dz3, a2, g, L3);
        linear_bwd_in_lrelu(dz3, p, L3, z2, dz2);
        linear_bwd_params(dz2, a1, g, L2);
        linear_bwd_in_lrelu(dz2, p, L2, z1, dz1);
        linear_bwd_params(dz1, xb, g, L1);

        b1_pow = b1_pow * ADAM_B1;
        b2_pow = b2_pow * ADAM_B2;
        double inv_bc1 = 1.0 / (1.0 - b1_pow);
        double inv_bc2 = 1.0 / (1.0 - b2_pow);
        adamw_step(p, g, m, v, inv_bc1, inv_bc2);
    }

    EvalOut ev_tr = eval_split(p, ds_x, ds_y, 0, N_TRAIN);
    EvalOut ev_te = eval_split(p, ds_x, ds_y, N_TRAIN, N_TEST);

    double l2_sq = 0.0;
    double l1_sum = 0.0;
    for (int i = 0; i < N_PARAMS; ++i) {
        double pi = p[i];
        l2_sq = l2_sq + pi * pi;
        l1_sum = l1_sum + ((pi < 0.0) ? (0.0 - pi) : pi);
    }
    double p_l2 = sqrt(l2_sq);

    U64 h_p = fnv64_arr(fnv64_init(), p, N_PARAMS);
    U64 h_all = fnv64_u32(fnv64_u32(fnv64_init(), h_p.lo), h_p.hi);
    h_all = fnv64_u32(fnv64_u32(h_all, ev_te.h.lo), ev_te.h.hi);
    h_all = fnv64_f64(h_all, init_loss);
    h_all = fnv64_f64(h_all, last_loss);
    h_all = fnv64_f64(h_all, ev_te.loss);
    h_all = fnv64_f64(h_all, p_l2);
    h_all = fnv64_f64(h_all, l1_sum);
    h_all = fnv64_u32(h_all, (uint32_t)ev_tr.correct);
    h_all = fnv64_u32(h_all, (uint32_t)ev_te.correct);
    int64_t t1 = now_ns();

    printf(
        "bench=mlp_adamw epochs=%d steps=%d arch=32-64-64-8 params=%d train=%d test=%d batch=%d\n"
        "metrics init_loss_e9=%lld final_train_loss_e9=%lld test_loss_e9=%lld "
        "train_acc=%d/%d test_acc=%d/%d\n"
        "digest p_l2_e9=%lld p_l1_e9=%lld param_fnv64=%08x%08x "
        "logits_fnv64=%08x%08x all_fnv64=%08x%08x\n",
        epochs, total_steps, N_PARAMS, N_TRAIN, N_TEST, BATCH,
        (long long)r9(init_loss), (long long)r9(last_loss), (long long)r9(ev_te.loss),
        ev_tr.correct, N_TRAIN, ev_te.correct, N_TEST,
        (long long)r9(p_l2), (long long)r9(l1_sum),
        h_p.hi, h_p.lo, ev_te.h.hi, ev_te.h.lo, h_all.hi, h_all.lo
    );
    fprintf(stderr, "mlp_adamw_c epochs=%d time_ms=%.4f\n", epochs, (double)(t1 - t0) * 1e-6);
    return 0;
}
