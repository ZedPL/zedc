/* Winograd F(2x2, 3x3) 2D Convolution Transform + Fused BatchNorm + SiLU Activation
 * Benchmark (C99 Reference).
 *
 * Deterministic CNN Winograd workload (fixed LCG seed, zero external inputs):
 *   - Input feature map: 32x32x32 (NCHW: C_IN=32, H=32, W=32)
 *   - 32 3x3 filters (C_OUT=32, C_IN=32, KH=3, KW=3, PAD=1, STRIDE=1 -> 32x32x32 output)
 *   - Winograd F(2x2, 3x3): 16x16 = 256 output tiles (2x2 each), 4x4 transform tiles
 *     1. Filter transform:  U = G * g * G^T    -> [16, C_OUT, C_IN]
 *     2. Input transform:   V = B^T * d * B    -> [16, C_IN, P]
 *     3. Batched GEMM:      M[k] = U[k] @ V[k] -> [16, C_OUT, P]
 *     4. Output transform:  Y = A^T * M * A + b -> [C_OUT, H, W]
 *     5. Fused per-channel BatchNorm + exact Padé [7/6] SiLU activation + residual feedback
 *   - Direct 3x3 sliding-window Conv2D spot-check verifying Winograd algebraic exactness
 *   - Pure deterministic computation, bit-exact IEEE-754 parity with Pure-Zed counterpart
 *     (compiled with gcc -O3 -ffp-contract=off -lm).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define H_IN 32
#define W_IN 32
#define C_IN 32
#define C_OUT 32
#define KH 3
#define KW 3
#define PAD 1
#define TILE_H (H_IN / 2)
#define TILE_W (W_IN / 2)
#define N_TILES (TILE_H * TILE_W)
#define HW_LEN (H_IN * W_IN)
#define X_LEN (C_IN * HW_LEN)
#define Y_LEN (C_OUT * HW_LEN)
#define F_LEN (C_OUT * C_IN * KH * KW)
#define U_LEN (16 * C_OUT * C_IN)
#define V_LEN (16 * C_IN * N_TILES)
#define M_LEN (16 * C_OUT * N_TILES)
#define BASE_ITERS 4
#define INIT_SEED 2026091

static const double BN_EPS = 1.0e-5;
static const double INV_HW = 1.0 / 1024.0;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

typedef struct {
    double filt[F_LEN];
    double bias[C_OUT];
    double bn_gamma[C_OUT];
    double bn_beta[C_OUT];
    double u_buf[U_LEN];
} Weights;

typedef struct {
    double x[X_LEN];
    double v_buf[V_LEN];
    double m_buf[M_LEN];
    double pre[Y_LEN];
    double act[Y_LEN];
    int64_t pos_count;
    double act_l2;
    double max_act;
    double max_spot_err;
    int direct_ok;
    uint64_t y_hash;
    uint64_t u_hash;
} State;

static inline int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline double fabs_d(double x) {
    return x < 0.0 ? -x : x;
}

static inline int64_t ri64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline double pade_tanh(double x) {
    if (x > 20.0) return 1.0;
    if (x < -20.0) return -1.0;
    double v = x * 0.0625;
    double v2 = v * v;
    double num = v * (135135.0 + v2 * (17325.0 + v2 * (378.0 + v2)));
    double den = 135135.0 + v2 * (62370.0 + v2 * (3150.0 + 28.0 * v2));
    double t0 = num / den;
    double t1 = 2.0 * t0 / (1.0 + t0 * t0);
    double t2 = 2.0 * t1 / (1.0 + t1 * t1);
    double t3 = 2.0 * t2 / (1.0 + t2 * t2);
    return 2.0 * t3 / (1.0 + t3 * t3);
}

static inline double silu_exact(double x) {
    return 0.5 * x * (1.0 + pade_tanh(0.5 * x));
}

static inline uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h ^= bits;
    h *= FNV_PRIME;
    return h;
}

static uint64_t fnv64_slice(uint64_t h, const double *buf, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_f64(h, buf[i]);
    }
    return h;
}

static int64_t fill_centered(double *dst, int n, int64_t seed, double sc) {
    int64_t s = seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        dst[i] = u * sc;
    }
    return s;
}

static int64_t fill_positive(double *dst, int n, int64_t seed, double lo, double span) {
    int64_t s = seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 65536.0);
        dst[i] = lo + u * span;
    }
    return s;
}

/* Winograd F(2x2, 3x3) filter transform: U = G * g * G^T stored as U[k, co, ci]. */
static void winograd_transform_filters(const double *filt, double *u_buf) {
    for (int co = 0; co < C_OUT; co++) {
        for (int ci = 0; ci < C_IN; ci++) {
            int fb = (co * C_IN + ci) * 9;
            double g00 = filt[fb + 0], g01 = filt[fb + 1], g02 = filt[fb + 2];
            double g10 = filt[fb + 3], g11 = filt[fb + 4], g12 = filt[fb + 5];
            double g20 = filt[fb + 6], g21 = filt[fb + 7], g22 = filt[fb + 8];

            /* T = G * g (4x3) */
            double t00 = g00, t01 = g01, t02 = g02;
            double t10 = 0.5 * (g00 + g10 + g20);
            double t11 = 0.5 * (g01 + g11 + g21);
            double t12 = 0.5 * (g02 + g12 + g22);
            double t20 = 0.5 * (g00 - g10 + g20);
            double t21 = 0.5 * (g01 - g11 + g21);
            double t22 = 0.5 * (g02 - g12 + g22);
            double t30 = g20, t31 = g21, t32 = g22;

            /* U = T * G^T (4x4) */
            double u[16];
            u[0] = t00;
            u[1] = 0.5 * (t00 + t01 + t02);
            u[2] = 0.5 * (t00 - t01 + t02);
            u[3] = t02;

            u[4] = t10;
            u[5] = 0.5 * (t10 + t11 + t12);
            u[6] = 0.5 * (t10 - t11 + t12);
            u[7] = t12;

            u[8] = t20;
            u[9] = 0.5 * (t20 + t21 + t22);
            u[10] = 0.5 * (t20 - t21 + t22);
            u[11] = t22;

            u[12] = t30;
            u[13] = 0.5 * (t30 + t31 + t32);
            u[14] = 0.5 * (t30 - t31 + t32);
            u[15] = t32;

            int pair_off = co * C_IN + ci;
            for (int k = 0; k < 16; k++) {
                u_buf[k * (C_OUT * C_IN) + pair_off] = u[k];
            }
        }
    }
}

static inline double sample_x(const double *x, int c_base, int r, int c) {
    if (r >= 0 && r < H_IN && c >= 0 && c < W_IN) {
        return x[c_base + r * W_IN + c];
    }
    return 0.0;
}

/* Winograd F(2x2, 3x3) input transform: V = B^T * d * B stored as V[k, ci, p]. */
static void winograd_transform_input(const double *x, double *v_buf) {
    for (int ci = 0; ci < C_IN; ci++) {
        int c_base = ci * HW_LEN;
        for (int ty = 0; ty < TILE_H; ty++) {
            int r0 = ty * 2 - PAD;
            for (int tx = 0; tx < TILE_W; tx++) {
                int c0 = tx * 2 - PAD;
                int p = ty * TILE_W + tx;

                double d00 = sample_x(x, c_base, r0 + 0, c0 + 0);
                double d01 = sample_x(x, c_base, r0 + 0, c0 + 1);
                double d02 = sample_x(x, c_base, r0 + 0, c0 + 2);
                double d03 = sample_x(x, c_base, r0 + 0, c0 + 3);
                double d10 = sample_x(x, c_base, r0 + 1, c0 + 0);
                double d11 = sample_x(x, c_base, r0 + 1, c0 + 1);
                double d12 = sample_x(x, c_base, r0 + 1, c0 + 2);
                double d13 = sample_x(x, c_base, r0 + 1, c0 + 3);
                double d20 = sample_x(x, c_base, r0 + 2, c0 + 0);
                double d21 = sample_x(x, c_base, r0 + 2, c0 + 1);
                double d22 = sample_x(x, c_base, r0 + 2, c0 + 2);
                double d23 = sample_x(x, c_base, r0 + 2, c0 + 3);
                double d30 = sample_x(x, c_base, r0 + 3, c0 + 0);
                double d31 = sample_x(x, c_base, r0 + 3, c0 + 1);
                double d32 = sample_x(x, c_base, r0 + 3, c0 + 2);
                double d33 = sample_x(x, c_base, r0 + 3, c0 + 3);

                /* T = B^T * d */
                double t00 = d00 - d20, t01 = d01 - d21, t02 = d02 - d22, t03 = d03 - d23;
                double t10 = d10 + d20, t11 = d11 + d21, t12 = d12 + d22, t13 = d13 + d23;
                double t20 = d20 - d10, t21 = d21 - d11, t22 = d22 - d12, t23 = d23 - d13;
                double t30 = d10 - d30, t31 = d11 - d31, t32 = d12 - d32, t33 = d13 - d33;

                /* V = T * B */
                int cp = ci * N_TILES + p;
                int stride = C_IN * N_TILES;
                v_buf[0 * stride + cp] = t00 - t02;
                v_buf[1 * stride + cp] = t01 + t02;
                v_buf[2 * stride + cp] = t02 - t01;
                v_buf[3 * stride + cp] = t01 - t03;

                v_buf[4 * stride + cp] = t10 - t12;
                v_buf[5 * stride + cp] = t11 + t12;
                v_buf[6 * stride + cp] = t12 - t11;
                v_buf[7 * stride + cp] = t11 - t13;

                v_buf[8 * stride + cp] = t20 - t22;
                v_buf[9 * stride + cp] = t21 + t22;
                v_buf[10 * stride + cp] = t22 - t21;
                v_buf[11 * stride + cp] = t21 - t23;

                v_buf[12 * stride + cp] = t30 - t32;
                v_buf[13 * stride + cp] = t31 + t32;
                v_buf[14 * stride + cp] = t32 - t31;
                v_buf[15 * stride + cp] = t31 - t33;
            }
        }
    }
}

/* 16 batched frequency-plane GEMMs: M[k, co, p] = sum_ci U[k, co, ci] * V[k, ci, p]. */
static void winograd_batched_gemm(const double *u_buf, const double *v_buf, double *m_buf) {
    int u_plane = C_OUT * C_IN;
    int v_plane = C_IN * N_TILES;
    int m_plane = C_OUT * N_TILES;
    for (int k = 0; k < 16; k++) {
        const double *uk = u_buf + k * u_plane;
        const double *vk = v_buf + k * v_plane;
        double *mk = m_buf + k * m_plane;
        for (int co = 0; co < C_OUT; co++) {
            const double *u_row = uk + co * C_IN;
            double *m_row = mk + co * N_TILES;
            for (int p = 0; p < N_TILES; p++) {
                double acc = 0.0;
                for (int ci = 0; ci < C_IN; ci++) {
                    acc += u_row[ci] * vk[ci * N_TILES + p];
                }
                m_row[p] = acc;
            }
        }
    }
}

/* Winograd F(2x2, 3x3) output inverse transform: Y = A^T * M * A + bias. */
static void winograd_transform_output(const double *m_buf, const double *bias, double *pre) {
    int m_plane = C_OUT * N_TILES;
    for (int co = 0; co < C_OUT; co++) {
        double b = bias[co];
        int y_base = co * HW_LEN;
        for (int ty = 0; ty < TILE_H; ty++) {
            int oy = ty * 2;
            for (int tx = 0; tx < TILE_W; tx++) {
                int ox = tx * 2;
                int p = ty * TILE_W + tx;
                int cp = co * N_TILES + p;

                double m00 = m_buf[0 * m_plane + cp];
                double m01 = m_buf[1 * m_plane + cp];
                double m02 = m_buf[2 * m_plane + cp];
                double m03 = m_buf[3 * m_plane + cp];
                double m10 = m_buf[4 * m_plane + cp];
                double m11 = m_buf[5 * m_plane + cp];
                double m12 = m_buf[6 * m_plane + cp];
                double m13 = m_buf[7 * m_plane + cp];
                double m20 = m_buf[8 * m_plane + cp];
                double m21 = m_buf[9 * m_plane + cp];
                double m22 = m_buf[10 * m_plane + cp];
                double m23 = m_buf[11 * m_plane + cp];
                double m30 = m_buf[12 * m_plane + cp];
                double m31 = m_buf[13 * m_plane + cp];
                double m32 = m_buf[14 * m_plane + cp];
                double m33 = m_buf[15 * m_plane + cp];

                /* T = A^T * M (2x4) */
                double t00 = m00 + m10 + m20;
                double t01 = m01 + m11 + m21;
                double t02 = m02 + m12 + m22;
                double t03 = m03 + m13 + m23;
                double t10 = m10 - m20 - m30;
                double t11 = m11 - m21 - m31;
                double t12 = m12 - m22 - m32;
                double t13 = m13 - m23 - m33;

                /* Y = T * A + b (2x2) */
                pre[y_base + oy * W_IN + ox] = (t00 + t01 + t02) + b;
                pre[y_base + oy * W_IN + ox + 1] = (t01 - t02 - t03) + b;
                pre[y_base + (oy + 1) * W_IN + ox] = (t10 + t11 + t12) + b;
                pre[y_base + (oy + 1) * W_IN + ox + 1] = (t11 - t12 - t13) + b;
            }
        }
    }
}

/* Direct 3x3 Conv2D spot-check at deterministic boundary & interior coordinates. */
static double direct_conv_point(const double *x, const double *filt, const double *bias,
                                int co, int oy, int ox) {
    double acc = 0.0;
    for (int ci = 0; ci < C_IN; ci++) {
        int c_base = ci * HW_LEN;
        int f_base = (co * C_IN + ci) * 9;
        for (int kh = 0; kh < 3; kh++) {
            int iy = oy + kh - PAD;
            if (iy < 0 || iy >= H_IN) continue;
            for (int kw = 0; kw < 3; kw++) {
                int ix = ox + kw - PAD;
                if (ix < 0 || ix >= W_IN) continue;
                acc += x[c_base + iy * W_IN + ix] * filt[f_base + kh * 3 + kw];
            }
        }
    }
    return acc + bias[co];
}

static double verify_winograd_spot(const double *x, const double *filt, const double *bias,
                                   const double *pre) {
    static const int coords[4] = {0, 7, 18, 31};
    double max_err = 0.0;
    for (int ci = 0; ci < 4; ci++) {
        int co = ci * 9 + 1;
        if (co >= C_OUT) co = C_OUT - 1;
        for (int yi = 0; yi < 4; yi++) {
            int oy = coords[yi];
            for (int xi = 0; xi < 4; xi++) {
                int ox = coords[xi];
                double ref = direct_conv_point(x, filt, bias, co, oy, ox);
                double got = pre[co * HW_LEN + oy * W_IN + ox];
                double err = fabs_d(ref - got);
                if (err > max_err) max_err = err;
            }
        }
    }
    return max_err;
}

/* Fused per-channel BatchNorm + exact SiLU activation + residual feedback into x. */
static void fused_bn_silu_residual(const Weights *w, State *st) {
    for (int co = 0; co < C_OUT; co++) {
        int base = co * HW_LEN;
        double sum = 0.0;
        for (int i = 0; i < HW_LEN; i++) {
            sum += st->pre[base + i];
        }
        double mean = sum * INV_HW;

        double vsum = 0.0;
        for (int i = 0; i < HW_LEN; i++) {
            double d = st->pre[base + i] - mean;
            vsum += d * d;
        }
        double inv_std = 1.0 / sqrt(vsum * INV_HW + BN_EPS);
        double scale_bn = w->bn_gamma[co] * inv_std;
        double shift_bn = w->bn_beta[co] - mean * scale_bn;

        for (int i = 0; i < HW_LEN; i++) {
            int idx = base + i;
            double bn = st->pre[idx] * scale_bn + shift_bn;
            double a = silu_exact(bn);
            st->act[idx] = a;
            st->x[idx] = 0.5 * st->x[idx] + 0.5 * a;
            if (a > 0.0) st->pos_count++;
            st->act_l2 += a * a;
            if (a > st->max_act) st->max_act = a;
        }
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int iters = BASE_ITERS * scale;

    Weights *w = (Weights *)calloc(1, sizeof(Weights));
    State *st = (State *)calloc(1, sizeof(State));
    if (!w || !st) {
        free(w);
        free(st);
        return 1;
    }

    int64_t seed = INIT_SEED;
    seed = fill_centered(w->filt, F_LEN, seed, 0.25);
    seed = fill_centered(w->bias, C_OUT, seed, 0.1);
    seed = fill_positive(w->bn_gamma, C_OUT, seed, 0.75, 0.5);
    seed = fill_centered(w->bn_beta, C_OUT, seed, 0.15);
    seed = fill_centered(st->x, X_LEN, seed, 1.0);
    (void)seed;

    winograd_transform_filters(w->filt, w->u_buf);
    st->u_hash = fnv64_slice(FNV_OFFSET, w->u_buf, U_LEN);
    st->y_hash = FNV_OFFSET;
    st->max_act = -1.0e30;
    st->direct_ok = 1;

    for (int it = 0; it < iters; it++) {
        winograd_transform_input(st->x, st->v_buf);
        winograd_batched_gemm(w->u_buf, st->v_buf, st->m_buf);
        winograd_transform_output(st->m_buf, w->bias, st->pre);
        if (it == 0) {
            st->max_spot_err = verify_winograd_spot(st->x, w->filt, w->bias, st->pre);
            st->direct_ok = st->max_spot_err < 1.0e-11 ? 1 : 0;
        }
        fused_bn_silu_residual(w, st);
        st->y_hash = fnv64_slice(st->y_hash, st->act, Y_LEN);
    }

    printf("ml_conv2d_winograd_f23 scale=%d in=%dx%dx%d out=%dx%dx%d tiles=%dx%d iters=%d\n",
           scale, C_IN, H_IN, W_IN, C_OUT, H_IN, W_IN, TILE_H, TILE_W, iters);
    printf("stats direct_ok=%d spot_err_e12=%lld pos_act=%lld max_act_e4=%lld act_l2_e4=%lld\n",
           st->direct_ok, (long long)ri64(st->max_spot_err * 1.0e12),
           (long long)st->pos_count, (long long)ri64(st->max_act * 10000.0),
           (long long)ri64(st->act_l2 * 10000.0));
    printf("result u_fnv64=%016llx y_fnv64=%016llx\n",
           (unsigned long long)st->u_hash, (unsigned long long)st->y_hash);

    free(w);
    free(st);
    return 0;
}
