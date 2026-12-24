/* Multi-Head Scaled Dot-Product Causal Self-Attention (Forward + Backward).
 * Config: T=24, D=32, H=4, Dh=8, REPS=5.
 * Compile: gcc -O3 -std=c99 -Wall -Wextra -Werror attention.c -lm -o attention_c
 */
#define _POSIX_C_SOURCE 200809L

#include <math.h>
static long long r9(double x) { return (long long)floor(x * 1.0e9 + (x >= 0.0 ? 0.5 : -0.5)); }
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define SEQ_T 24
#define D_MODEL 32
#define N_HEADS 4
#define D_HEAD 8
#define REPS 5

static int64_t clock_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static void init_vec(double *v, int n, int64_t seed0, double scale) {
    int64_t seed = seed0;
    for (int i = 0; i < n; ++i) {
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        v[i] = (double)((seed % 2001LL) - 1000LL) * scale;
    }
}

/* C[m x n] = A[m x k] * B[k x n] */
static void matmul(const double *a, const double *b, double *c, int m, int k, int n) {
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) {
            double acc = 0.0;
            for (int p = 0; p < k; ++p) {
                acc += a[i * k + p] * b[p * n + j];
            }
            c[i * n + j] = acc;
        }
    }
}

/* C[k x n] = A^T[k x m] * B[m x n] */
static void matmul_at_b(const double *a, const double *b, double *c, int m, int k, int n) {
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < n; ++j) {
            double acc = 0.0;
            for (int p = 0; p < m; ++p) {
                acc += a[p * k + i] * b[p * n + j];
            }
            c[i * n + j] = acc;
        }
    }
}

/* C[m x k] = A[m x n] * B^T[n x k] (adds into C when add_into != 0) */
static void matmul_a_bt(
    const double *a, const double *b, double *c, int m, int n, int k, int add_into
) {
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < k; ++j) {
            double acc = add_into ? c[i * k + j] : 0.0;
            for (int p = 0; p < n; ++p) {
                acc += a[i * n + p] * b[j * n + p];
            }
            c[i * k + j] = acc;
        }
    }
}

static double vec_checksum(const double *v, int n) {
    double acc = 0.0;
    for (int i = 0; i < n; ++i) {
        double w = (double)((i % 17) - 8) * 0.125 + 1.0;
        acc += v[i] * w;
    }
    return acc;
}

static double attn_step(
    const double *x,
    const double *target,
    const double *wq,
    const double *wk,
    const double *wv,
    const double *wo,
    double *out,
    double *dx,
    double *dwq,
    double *dwk,
    double *dwv,
    double *dwo
) {
    double q[SEQ_T * D_MODEL], k[SEQ_T * D_MODEL], v[SEQ_T * D_MODEL];
    double ctx[SEQ_T * D_MODEL];
    double probs[N_HEADS * SEQ_T * SEQ_T];

    matmul(x, wq, q, SEQ_T, D_MODEL, D_MODEL);
    matmul(x, wk, k, SEQ_T, D_MODEL, D_MODEL);
    matmul(x, wv, v, SEQ_T, D_MODEL, D_MODEL);

    for (int i = 0; i < SEQ_T * D_MODEL; ++i) ctx[i] = 0.0;
    for (int i = 0; i < N_HEADS * SEQ_T * SEQ_T; ++i) probs[i] = 0.0;

    double inv_sqrt_dh = 1.0 / sqrt((double)D_HEAD);

    /* Forward: causal scaled dot-product attention per head */
    for (int h = 0; h < N_HEADS; ++h) {
        int hoff = h * D_HEAD;
        int poff = h * SEQ_T * SEQ_T;
        for (int i = 0; i < SEQ_T; ++i) {
            double scores[SEQ_T];
            double max_s = -1e30;
            for (int j = 0; j <= i; ++j) {
                double dot = 0.0;
                for (int d = 0; d < D_HEAD; ++d) {
                    dot += q[i * D_MODEL + hoff + d] * k[j * D_MODEL + hoff + d];
                }
                double sc = dot * inv_sqrt_dh;
                scores[j] = sc;
                if (j == 0 || sc > max_s) max_s = sc;
            }
            double sum_e = 0.0;
            for (int j = 0; j <= i; ++j) {
                double ev = exp(scores[j] - max_s);
                probs[poff + i * SEQ_T + j] = ev;
                sum_e += ev;
            }
            for (int j = 0; j <= i; ++j) {
                probs[poff + i * SEQ_T + j] /= sum_e;
            }
            for (int d = 0; d < D_HEAD; ++d) {
                double acc = 0.0;
                for (int j = 0; j <= i; ++j) {
                    acc += probs[poff + i * SEQ_T + j] * v[j * D_MODEL + hoff + d];
                }
                ctx[i * D_MODEL + hoff + d] = acc;
            }
        }
    }

    matmul(ctx, wo, out, SEQ_T, D_MODEL, D_MODEL);

    /* MSE loss & upstream gradient */
    double inv_td = 1.0 / (double)(SEQ_T * D_MODEL);
    double loss = 0.0;
    double dout[SEQ_T * D_MODEL];
    for (int i = 0; i < SEQ_T * D_MODEL; ++i) {
        double diff = out[i] - target[i];
        loss += 0.5 * diff * diff * inv_td;
        dout[i] = diff * inv_td;
    }

    /* Backward: output projection */
    double dctx[SEQ_T * D_MODEL];
    matmul_at_b(ctx, dout, dwo, SEQ_T, D_MODEL, D_MODEL);
    matmul_a_bt(dout, wo, dctx, SEQ_T, D_MODEL, D_MODEL, 0);

    /* Backward: causal attention heads */
    double dq[SEQ_T * D_MODEL], dk[SEQ_T * D_MODEL], dv[SEQ_T * D_MODEL];
    for (int i = 0; i < SEQ_T * D_MODEL; ++i) {
        dq[i] = 0.0;
        dk[i] = 0.0;
        dv[i] = 0.0;
    }

    for (int h = 0; h < N_HEADS; ++h) {
        int hoff = h * D_HEAD;
        int poff = h * SEQ_T * SEQ_T;
        for (int i = 0; i < SEQ_T; ++i) {
            double dp[SEQ_T];
            double dot_p = 0.0;
            for (int j = 0; j <= i; ++j) {
                double pij = probs[poff + i * SEQ_T + j];
                double dpj = 0.0;
                for (int d = 0; d < D_HEAD; ++d) {
                    double dc = dctx[i * D_MODEL + hoff + d];
                    dpj += dc * v[j * D_MODEL + hoff + d];
                    dv[j * D_MODEL + hoff + d] += pij * dc;
                }
                dp[j] = dpj;
                dot_p += pij * dpj;
            }
            for (int j = 0; j <= i; ++j) {
                double pij = probs[poff + i * SEQ_T + j];
                double ds = pij * (dp[j] - dot_p) * inv_sqrt_dh;
                for (int d = 0; d < D_HEAD; ++d) {
                    dq[i * D_MODEL + hoff + d] += ds * k[j * D_MODEL + hoff + d];
                    dk[j * D_MODEL + hoff + d] += ds * q[i * D_MODEL + hoff + d];
                }
            }
        }
    }

    /* Backward: Q, K, V projections & input gradient */
    matmul_at_b(x, dq, dwq, SEQ_T, D_MODEL, D_MODEL);
    matmul_at_b(x, dk, dwk, SEQ_T, D_MODEL, D_MODEL);
    matmul_at_b(x, dv, dwv, SEQ_T, D_MODEL, D_MODEL);

    matmul_a_bt(dq, wq, dx, SEQ_T, D_MODEL, D_MODEL, 0);
    matmul_a_bt(dk, wk, dx, SEQ_T, D_MODEL, D_MODEL, 1);
    matmul_a_bt(dv, wv, dx, SEQ_T, D_MODEL, D_MODEL, 1);

    return loss;
}

int main(int argc, char **argv) {
    int reps = REPS;
    if (argc > 1) { int v = atoi(argv[1]); if (v > 0) reps = v; }
    double x[SEQ_T * D_MODEL], target[SEQ_T * D_MODEL];
    double wq[D_MODEL * D_MODEL], wk[D_MODEL * D_MODEL];
    double wv[D_MODEL * D_MODEL], wo[D_MODEL * D_MODEL];
    double out[SEQ_T * D_MODEL], dx[SEQ_T * D_MODEL];
    double dwq[D_MODEL * D_MODEL], dwk[D_MODEL * D_MODEL];
    double dwv[D_MODEL * D_MODEL], dwo[D_MODEL * D_MODEL];

    init_vec(x, SEQ_T * D_MODEL, 1010101LL, 0.001);
    init_vec(target, SEQ_T * D_MODEL, 2020203LL, 0.0005);
    init_vec(wq, D_MODEL * D_MODEL, 3030307LL, 0.0004);
    init_vec(wk, D_MODEL * D_MODEL, 4040411LL, 0.0004);
    init_vec(wv, D_MODEL * D_MODEL, 5050517LL, 0.0004);
    init_vec(wo, D_MODEL * D_MODEL, 6060623LL, 0.0004);

    double loss = 0.0;
    int64_t t0 = clock_now_ns();
    for (int r = 0; r < reps; ++r) {
        loss = attn_step(x, target, wq, wk, wv, wo, out, dx, dwq, dwk, dwv, dwo);
    }
    int64_t t1 = clock_now_ns();
    double ms = (double)(t1 - t0) * 1e-6;

    printf(
        "ATTN T=%d D=%d H=%d reps=%d loss_e9=%lld out_chk_e9=%lld "
        "dx_chk_e9=%lld dwq_chk_e9=%lld dwk_chk_e9=%lld dwv_chk_e9=%lld dwo_chk_e9=%lld\n",
        SEQ_T, D_MODEL, N_HEADS, reps, r9(loss),
        r9(vec_checksum(out, SEQ_T * D_MODEL)),
        r9(vec_checksum(dx, SEQ_T * D_MODEL)),
        r9(vec_checksum(dwq, D_MODEL * D_MODEL)),
        r9(vec_checksum(dwk, D_MODEL * D_MODEL)),
        r9(vec_checksum(dwv, D_MODEL * D_MODEL)),
        r9(vec_checksum(dwo, D_MODEL * D_MODEL))
    );
    fprintf(stderr, "ATTN time_ms=%.4f\n", ms);
    return 0;
}
