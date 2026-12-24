/* Full Conv1D + MLP training loop with manual backprop, Adam, and SGD+Momentum.
 * Architecture: Conv1D(2->4, k=3, s=2) -> ReLU -> Linear(20->16) -> LayerNorm(16)
 *               -> GELU -> Linear(16->4) -> Softmax + CrossEntropyLoss
 * Compile: gcc -O3 -std=c99 -Wall -Wextra -Werror mlp_backprop.c -lm -o mlp_backprop_c
 */
#define _POSIX_C_SOURCE 200809L

#include <math.h>
static long long r9(double x) { return (long long)floor(x * 1.0e9 + (x >= 0.0 ? 0.5 : -0.5)); }
static double tanh_f(double x) { if (x >= 0.0) { double e = exp(-2.0 * x); return (1.0 - e) / (1.0 + e); } else { double e = exp(2.0 * x); return (e - 1.0) / (e + 1.0); } }
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define C_IN 2
#define L_IN 11
#define IN_DIM 22
#define K_SZ 3
#define STRIDE 2
#define C_OUT 4
#define L_OUT 5
#define D_CONV 20
#define D_HID 16
#define N_CLS 4

#define OFF_WC 0
#define OFF_BC 24
#define OFF_W1 28
#define OFF_B1 348
#define OFF_GM 364
#define OFF_BT 380
#define OFF_W2 396
#define OFF_B2 460
#define N_PARAMS 464

#define N_TRAIN 48
#define N_TEST 16
#define N_TOTAL 64
#define EPOCHS 25

#define SQRT_2_OVER_PI 0.7978845608028654
#define C_GELU 0.044715
#define LN_EPS 1e-5

static int64_t clock_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static int64_t lcg_next(int64_t seed) {
    return (seed * 1103515245LL + 12345LL) % 2147483647LL;
}

static void init_dataset(double *xs, int *ys) {
    int64_t seed = 4242421LL;
    for (int s = 0; s < N_TOTAL; ++s) {
        int cls = s % N_CLS;
        ys[s] = cls;
        int c0_pos = 2 + cls * 2;
        int c1_pos = 8 - cls * 2;
        for (int t = 0; t < L_IN; ++t) {
            seed = lcg_next(seed);
            double n0 = (double)((seed % 501LL) - 250LL) * 0.001;
            seed = lcg_next(seed);
            double n1 = (double)((seed % 501LL) - 250LL) * 0.001;
            int d0 = t - c0_pos;
            if (d0 < 0) d0 = -d0;
            int d1 = t - c1_pos;
            if (d1 < 0) d1 = -d1;
            double sig0 = d0 <= 1 ? (1.2 - 0.5 * (double)d0) : 0.0;
            double sig1 = d1 <= 1 ? ((cls % 2 == 0 ? 1.0 : -1.0) * (1.0 - 0.4 * (double)d1)) : 0.0;
            xs[s * IN_DIM + t] = sig0 + n0;
            xs[s * IN_DIM + L_IN + t] = sig1 + n1;
        }
    }
}

static void init_params(double *p) {
    int64_t seed = 9876543LL;
    for (int i = 0; i < N_PARAMS; ++i) {
        seed = lcg_next(seed);
        double u = (double)((seed % 2001LL) - 1000LL) * 0.00025;
        p[i] = u;
    }
    for (int i = 0; i < C_OUT; ++i) p[OFF_BC + i] = 0.0;
    for (int i = 0; i < D_HID; ++i) {
        p[OFF_B1 + i] = 0.0;
        p[OFF_GM + i] = 1.0;
        p[OFF_BT + i] = 0.0;
    }
    for (int i = 0; i < N_CLS; ++i) p[OFF_B2 + i] = 0.0;
}

static double forward_sample(
    const double *p,
    const double *x,
    int y,
    double *z_c,
    double *a_c,
    double *x_hat,
    double *ln_out,
    double *g_out,
    double *probs,
    double *inv_std_out,
    int *pred_out
) {
    /* 1. Conv1D + ReLU */
    for (int co = 0; co < C_OUT; ++co) {
        double b = p[OFF_BC + co];
        for (int t = 0; t < L_OUT; ++t) {
            double acc = b;
            for (int ci = 0; ci < C_IN; ++ci) {
                for (int k = 0; k < K_SZ; ++k) {
                    int widx = OFF_WC + (co * C_IN + ci) * K_SZ + k;
                    int xidx = ci * L_IN + t * STRIDE + k;
                    acc += p[widx] * x[xidx];
                }
            }
            int oidx = co * L_OUT + t;
            z_c[oidx] = acc;
            a_c[oidx] = acc > 0.0 ? acc : 0.0;
        }
    }
    /* 2. Linear 1 */
    double h1[D_HID];
    double mean = 0.0;
    for (int j = 0; j < D_HID; ++j) {
        double acc = p[OFF_B1 + j];
        for (int i = 0; i < D_CONV; ++i) {
            acc += p[OFF_W1 + j * D_CONV + i] * a_c[i];
        }
        h1[j] = acc;
        mean += acc;
    }
    mean /= (double)D_HID;
    /* 3. LayerNorm */
    double var = 0.0;
    for (int j = 0; j < D_HID; ++j) {
        double d = h1[j] - mean;
        var += d * d;
    }
    var /= (double)D_HID;
    double inv_std = 1.0 / sqrt(var + LN_EPS);
    *inv_std_out = inv_std;
    for (int j = 0; j < D_HID; ++j) {
        x_hat[j] = (h1[j] - mean) * inv_std;
        ln_out[j] = p[OFF_GM + j] * x_hat[j] + p[OFF_BT + j];
    }
    /* 4. GELU */
    for (int j = 0; j < D_HID; ++j) {
        double xv = ln_out[j];
        double u = SQRT_2_OVER_PI * (xv + C_GELU * xv * xv * xv);
        g_out[j] = 0.5 * xv * (1.0 + tanh_f(u));
    }
    /* 5. Linear 2 + Softmax + CrossEntropy */
    double logits[N_CLS];
    double max_l = -1e30;
    int best_c = 0;
    for (int c = 0; c < N_CLS; ++c) {
        double acc = p[OFF_B2 + c];
        for (int j = 0; j < D_HID; ++j) {
            acc += p[OFF_W2 + c * D_HID + j] * g_out[j];
        }
        logits[c] = acc;
        if (c == 0 || acc > max_l) {
            max_l = acc;
            best_c = c;
        }
    }
    *pred_out = best_c;
    double sum_e = 0.0;
    for (int c = 0; c < N_CLS; ++c) {
        probs[c] = exp(logits[c] - max_l);
        sum_e += probs[c];
    }
    for (int c = 0; c < N_CLS; ++c) {
        probs[c] /= sum_e;
    }
    return -log(probs[y] + 1e-15);
}

static double epoch_grad(const double *p, const double *xs, const int *ys, double *g) {
    for (int i = 0; i < N_PARAMS; ++i) g[i] = 0.0;
    double total_loss = 0.0;
    double inv_n = 1.0 / (double)N_TRAIN;

    for (int s = 0; s < N_TRAIN; ++s) {
        const double *x = xs + s * IN_DIM;
        int y = ys[s];
        double z_c[D_CONV], a_c[D_CONV], x_hat[D_HID], ln_out[D_HID], g_out[D_HID], probs[N_CLS];
        double inv_std = 0.0;
        int pred = 0;
        total_loss += forward_sample(
            p, x, y, z_c, a_c, x_hat, ln_out, g_out, probs, &inv_std, &pred
        );

        /* Backward: Softmax + CE -> Linear 2 */
        double dlogits[N_CLS];
        for (int c = 0; c < N_CLS; ++c) {
            dlogits[c] = (probs[c] - (c == y ? 1.0 : 0.0)) * inv_n;
            g[OFF_B2 + c] += dlogits[c];
        }
        double dg_out[D_HID];
        for (int j = 0; j < D_HID; ++j) dg_out[j] = 0.0;
        for (int c = 0; c < N_CLS; ++c) {
            double dl = dlogits[c];
            for (int j = 0; j < D_HID; ++j) {
                g[OFF_W2 + c * D_HID + j] += dl * g_out[j];
                dg_out[j] += dl * p[OFF_W2 + c * D_HID + j];
            }
        }
        /* Backward: GELU */
        double dln[D_HID];
        for (int j = 0; j < D_HID; ++j) {
            double xv = ln_out[j];
            double u = SQRT_2_OVER_PI * (xv + C_GELU * xv * xv * xv);
            double th = tanh_f(u);
            double du = SQRT_2_OVER_PI * (1.0 + 3.0 * C_GELU * xv * xv);
            double dgelu = 0.5 * (1.0 + th) + 0.5 * xv * (1.0 - th * th) * du;
            dln[j] = dg_out[j] * dgelu;
        }
        /* Backward: LayerNorm */
        double dxhat[D_HID];
        double sum_dx = 0.0;
        double sum_dxx = 0.0;
        for (int j = 0; j < D_HID; ++j) {
            g[OFF_GM + j] += dln[j] * x_hat[j];
            g[OFF_BT + j] += dln[j];
            dxhat[j] = dln[j] * p[OFF_GM + j];
            sum_dx += dxhat[j];
            sum_dxx += dxhat[j] * x_hat[j];
        }
        double dh1[D_HID];
        double scale = inv_std / (double)D_HID;
        for (int j = 0; j < D_HID; ++j) {
            dh1[j] = scale * ((double)D_HID * dxhat[j] - sum_dx - x_hat[j] * sum_dxx);
        }
        /* Backward: Linear 1 -> ReLU */
        double da_c[D_CONV];
        for (int i = 0; i < D_CONV; ++i) da_c[i] = 0.0;
        for (int j = 0; j < D_HID; ++j) {
            double dh = dh1[j];
            g[OFF_B1 + j] += dh;
            for (int i = 0; i < D_CONV; ++i) {
                g[OFF_W1 + j * D_CONV + i] += dh * a_c[i];
                da_c[i] += dh * p[OFF_W1 + j * D_CONV + i];
            }
        }
        /* Backward: Conv1D */
        for (int co = 0; co < C_OUT; ++co) {
            for (int t = 0; t < L_OUT; ++t) {
                int oidx = co * L_OUT + t;
                double dz = z_c[oidx] > 0.0 ? da_c[oidx] : 0.0;
                g[OFF_BC + co] += dz;
                for (int ci = 0; ci < C_IN; ++ci) {
                    for (int k = 0; k < K_SZ; ++k) {
                        int widx = OFF_WC + (co * C_IN + ci) * K_SZ + k;
                        int xidx = ci * L_IN + t * STRIDE + k;
                        g[widx] += dz * x[xidx];
                    }
                }
            }
        }
    }
    return total_loss * inv_n;
}

static int eval_correct(const double *p, const double *xs, const int *ys, int start, int count) {
    int ok = 0;
    for (int s = start; s < start + count; ++s) {
        double z_c[D_CONV], a_c[D_CONV], x_hat[D_HID], ln_out[D_HID], g_out[D_HID], probs[N_CLS];
        double inv_std = 0.0;
        int pred = 0;
        (void)forward_sample(
            p, xs + s * IN_DIM, ys[s], z_c, a_c, x_hat, ln_out, g_out, probs, &inv_std, &pred
        );
        if (pred == ys[s]) ++ok;
    }
    return ok;
}

static double vec_checksum(const double *v, int n) {
    double acc = 0.0;
    for (int i = 0; i < n; ++i) {
        double w = (double)((i % 13) - 6) * 0.125 + 1.0;
        acc += v[i] * w;
    }
    return acc;
}

int main(int argc, char **argv) {
    int epochs = EPOCHS;
    if (argc > 1) { int v = atoi(argv[1]); if (v > 0) epochs = v; }
    double xs[N_TOTAL * IN_DIM];
    int ys[N_TOTAL];
    init_dataset(xs, ys);

    double p_adam[N_PARAMS], p_sgd[N_PARAMS], g[N_PARAMS];
    double m_adam[N_PARAMS], v_adam[N_PARAMS], v_sgd[N_PARAMS];
    init_params(p_adam);
    init_params(p_sgd);
    for (int i = 0; i < N_PARAMS; ++i) {
        m_adam[i] = 0.0;
        v_adam[i] = 0.0;
        v_sgd[i] = 0.0;
    }

    int64_t t0 = clock_now_ns();
    double init_loss = 0.0;
    double grad0_chk = 0.0;
    double adam_loss = 0.0;
    double b1_pow = 1.0;
    double b2_pow = 1.0;
    for (int ep = 1; ep <= epochs; ++ep) {
        adam_loss = epoch_grad(p_adam, xs, ys, g);
        if (ep == 1) {
            init_loss = adam_loss;
            grad0_chk = vec_checksum(g, N_PARAMS);
        }
        b1_pow *= 0.9;
        b2_pow *= 0.999;
        double inv_bc1 = 1.0 / (1.0 - b1_pow);
        double inv_bc2 = 1.0 / (1.0 - b2_pow);
        for (int i = 0; i < N_PARAMS; ++i) {
            m_adam[i] = 0.9 * m_adam[i] + 0.1 * g[i];
            v_adam[i] = 0.999 * v_adam[i] + 0.001 * g[i] * g[i];
            double mh = m_adam[i] * inv_bc1;
            double vh = v_adam[i] * inv_bc2;
            p_adam[i] -= 0.04 * mh / (sqrt(vh) + 1e-8);
        }
    }

    double sgd_loss = 0.0;
    for (int ep = 1; ep <= epochs; ++ep) {
        sgd_loss = epoch_grad(p_sgd, xs, ys, g);
        for (int i = 0; i < N_PARAMS; ++i) {
            v_sgd[i] = 0.9 * v_sgd[i] + g[i];
            p_sgd[i] -= 0.08 * v_sgd[i];
        }
    }
    int64_t t1 = clock_now_ns();

    int adam_tr = eval_correct(p_adam, xs, ys, 0, N_TRAIN);
    int adam_te = eval_correct(p_adam, xs, ys, N_TRAIN, N_TEST);
    int sgd_tr = eval_correct(p_sgd, xs, ys, 0, N_TRAIN);
    int sgd_te = eval_correct(p_sgd, xs, ys, N_TRAIN, N_TEST);

    double adam_pchk = vec_checksum(p_adam, N_PARAMS);
    double sgd_pchk = vec_checksum(p_sgd, N_PARAMS);
    double ms = (double)(t1 - t0) * 1e-6;

    printf(
        "MLP_CONV epochs=%d init_loss_e9=%lld grad0_chk_e9=%lld "
        "adam_loss_e9=%lld adam_pchk_e9=%lld adam_acc=%d/%d,%d/%d "
        "sgd_loss_e9=%lld sgd_pchk_e9=%lld sgd_acc=%d/%d,%d/%d\n",
        epochs, r9(init_loss), r9(grad0_chk), r9(adam_loss), r9(adam_pchk), adam_tr, N_TRAIN, adam_te, N_TEST,
        r9(sgd_loss), r9(sgd_pchk), sgd_tr, N_TRAIN, sgd_te, N_TEST
    );
    fprintf(stderr, "MLP_CONV time_ms=%.4f\n", ms);
    return 0;
}
