/*
 * Im2Col + Tiled GEMM Conv2D Forward and Backward Gradient Pass Benchmark (C99).
 *
 * Matches `conv2d_im2col_gemm.zed` bit-for-bit using exact IEEE-754 `double`
 * arithmetic (compiled with `-O3 -ffp-contract=off`), zero hot-loop allocations,
 * LeakyReLU activation, MSE loss, and SGD parameter updates over 4 iterations.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BATCH = 4,
    C_IN = 16,
    C_OUT = 24,
    H_DIM = 24,
    W_DIM = 24,
    K_DIM = 3,
    PAD = 1,
    ITERS = 4,
    TILE = 16,
    HW = H_DIM * W_DIM,
    K_COL = C_IN * K_DIM * K_DIM,
    X_SAMPLE = C_IN * HW,
    Y_SAMPLE = C_OUT * HW,
    X_TOTAL = BATCH * X_SAMPLE,
    Y_TOTAL = BATCH * Y_SAMPLE,
    W_LEN = C_OUT * K_COL,
    COL_LEN = K_COL * HW
};

static const double LEAKY_ALPHA = 0.0625;
static const double LR = 0.05;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static int64_t fill_lcg(double *dst, int len, int64_t seed, double scale) {
    for (int i = 0; i < len; i++) {
        seed = lcg_next(seed);
        double u = ((double)(seed % 20001LL) - 10000.0) * 0.0001;
        dst[i] = u * scale;
    }
    return seed;
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int s = 0; s < 32; s += 8) {
        h ^= (uint64_t)((v >> s) & 0xffU);
        h *= FNV_PRIME;
    }
    return h;
}

static uint64_t fnv64_f64(uint64_t h, double x) {
    uint64_t bits = 0;
    if (x != 0.0) {
        memcpy(&bits, &x, sizeof(bits));
    }
    h = fnv64_u32(h, (uint32_t)(bits & 0xffffffffULL));
    h = fnv64_u32(h, (uint32_t)(bits >> 32));
    return h;
}

static uint64_t fnv64_arr(uint64_t h, const double *a, int len) {
    for (int i = 0; i < len; i++) {
        h = fnv64_f64(h, a[i]);
    }
    return h;
}

static int64_t round_e9(double x) {
    double s = x * 1.0e9;
    return (int64_t)(s >= 0.0 ? s + 0.5 : s - 0.5);
}

static void im2col_sample(const double *x, int x_off, double *col) {
    for (int ic = 0; ic < C_IN; ic++) {
        int ic_base = x_off + ic * HW;
        for (int kh = 0; kh < K_DIM; kh++) {
            for (int kw = 0; kw < K_DIM; kw++) {
                int row = (ic * K_DIM + kh) * K_DIM + kw;
                int col_row = row * HW;
                for (int oh = 0; oh < H_DIM; oh++) {
                    int ih = oh + kh - PAD;
                    int oh_base = col_row + oh * W_DIM;
                    if (ih < 0 || ih >= H_DIM) {
                        for (int ow = 0; ow < W_DIM; ow++) {
                            col[oh_base + ow] = 0.0;
                        }
                    } else {
                        int ih_base = ic_base + ih * W_DIM;
                        for (int ow = 0; ow < W_DIM; ow++) {
                            int iw = ow + kw - PAD;
                            col[oh_base + ow] =
                                (iw >= 0 && iw < W_DIM) ? x[ih_base + iw] : 0.0;
                        }
                    }
                }
            }
        }
    }
}

static void col2im_sample(const double *dcol, double *dx, int dx_off) {
    for (int i = 0; i < X_SAMPLE; i++) {
        dx[dx_off + i] = 0.0;
    }
    for (int ic = 0; ic < C_IN; ic++) {
        int ic_base = dx_off + ic * HW;
        for (int kh = 0; kh < K_DIM; kh++) {
            for (int kw = 0; kw < K_DIM; kw++) {
                int row = (ic * K_DIM + kh) * K_DIM + kw;
                int col_row = row * HW;
                for (int oh = 0; oh < H_DIM; oh++) {
                    int ih = oh + kh - PAD;
                    if (ih >= 0 && ih < H_DIM) {
                        int ih_base = ic_base + ih * W_DIM;
                        int oh_base = col_row + oh * W_DIM;
                        for (int ow = 0; ow < W_DIM; ow++) {
                            int iw = ow + kw - PAD;
                            if (iw >= 0 && iw < W_DIM) {
                                dx[ih_base + iw] += dcol[oh_base + ow];
                            }
                        }
                    }
                }
            }
        }
    }
}

static void fwd_tiled_gemm(
    const double *weight,
    const double *bias,
    const double *col,
    double *z
) {
    for (int oc = 0; oc < C_OUT; oc++) {
        double b = bias[oc];
        int row = oc * HW;
        for (int j = 0; j < HW; j++) {
            z[row + j] = b;
        }
    }
    for (int m0 = 0; m0 < C_OUT; m0 += TILE) {
        int m_end = (m0 + TILE < C_OUT) ? (m0 + TILE) : C_OUT;
        for (int k0 = 0; k0 < K_COL; k0 += TILE) {
            int k_end = (k0 + TILE < K_COL) ? (k0 + TILE) : K_COL;
            for (int n0 = 0; n0 < HW; n0 += TILE) {
                int n_end = (n0 + TILE < HW) ? (n0 + TILE) : HW;
                for (int m = m0; m < m_end; m++) {
                    int w_row = m * K_COL;
                    int z_row = m * HW;
                    for (int k = k0; k < k_end; k++) {
                        double wmk = weight[w_row + k];
                        int c_row = k * HW;
                        for (int n = n0; n < n_end; n++) {
                            z[z_row + n] += wmk * col[c_row + n];
                        }
                    }
                }
            }
        }
    }
}

static double act_loss_bwd(
    const double *z,
    const double *target,
    int tgt_off,
    double *dy,
    double *db
) {
    double inv_total = 1.0 / (double)Y_TOTAL;
    double loss_sum = 0.0;
    for (int oc = 0; oc < C_OUT; oc++) {
        int row = oc * HW;
        double db_acc = db[oc];
        for (int j = 0; j < HW; j++) {
            int idx = row + j;
            double zv = z[idx];
            double yv = (zv > 0.0) ? zv : (zv * LEAKY_ALPHA);
            double diff = yv - target[tgt_off + idx];
            loss_sum += 0.5 * diff * diff;
            double dl_dy = diff * inv_total;
            double g = (zv > 0.0) ? dl_dy : (dl_dy * LEAKY_ALPHA);
            dy[idx] = g;
            db_acc += g;
        }
        db[oc] = db_acc;
    }
    return loss_sum * inv_total;
}

static void bwd_dw_tiled_gemm(const double *dy, const double *col, double *dw) {
    for (int m0 = 0; m0 < C_OUT; m0 += TILE) {
        int m_end = (m0 + TILE < C_OUT) ? (m0 + TILE) : C_OUT;
        for (int k0 = 0; k0 < K_COL; k0 += TILE) {
            int k_end = (k0 + TILE < K_COL) ? (k0 + TILE) : K_COL;
            for (int n0 = 0; n0 < HW; n0 += TILE) {
                int n_end = (n0 + TILE < HW) ? (n0 + TILE) : HW;
                for (int m = m0; m < m_end; m++) {
                    int dy_row = m * HW;
                    int dw_row = m * K_COL;
                    for (int k = k0; k < k_end; k++) {
                        int c_row = k * HW;
                        double acc = dw[dw_row + k];
                        for (int n = n0; n < n_end; n++) {
                            acc += dy[dy_row + n] * col[c_row + n];
                        }
                        dw[dw_row + k] = acc;
                    }
                }
            }
        }
    }
}

static void bwd_dcol_tiled_gemm(const double *weight, const double *dy, double *dcol) {
    for (int i = 0; i < COL_LEN; i++) {
        dcol[i] = 0.0;
    }
    for (int k0 = 0; k0 < K_COL; k0 += TILE) {
        int k_end = (k0 + TILE < K_COL) ? (k0 + TILE) : K_COL;
        for (int m0 = 0; m0 < C_OUT; m0 += TILE) {
            int m_end = (m0 + TILE < C_OUT) ? (m0 + TILE) : C_OUT;
            for (int n0 = 0; n0 < HW; n0 += TILE) {
                int n_end = (n0 + TILE < HW) ? (n0 + TILE) : HW;
                for (int m = m0; m < m_end; m++) {
                    int w_row = m * K_COL;
                    int dy_row = m * HW;
                    for (int k = k0; k < k_end; k++) {
                        double wmk = weight[w_row + k];
                        int dc_row = k * HW;
                        for (int n = n0; n < n_end; n++) {
                            dcol[dc_row + n] += wmk * dy[dy_row + n];
                        }
                    }
                }
            }
        }
    }
}

static double sum_sq(const double *a, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        acc += a[i] * a[i];
    }
    return acc;
}

int main(void) {
    double *x = (double *)calloc((size_t)X_TOTAL, sizeof(double));
    double *target = (double *)calloc((size_t)Y_TOTAL, sizeof(double));
    double *weight = (double *)calloc((size_t)W_LEN, sizeof(double));
    double *bias = (double *)calloc((size_t)C_OUT, sizeof(double));
    double *dw = (double *)calloc((size_t)W_LEN, sizeof(double));
    double *db = (double *)calloc((size_t)C_OUT, sizeof(double));
    double *dx = (double *)calloc((size_t)X_TOTAL, sizeof(double));
    double *col = (double *)calloc((size_t)COL_LEN, sizeof(double));
    double *dcol = (double *)calloc((size_t)COL_LEN, sizeof(double));
    double *z = (double *)calloc((size_t)Y_SAMPLE, sizeof(double));
    double *dy = (double *)calloc((size_t)Y_SAMPLE, sizeof(double));

    if (!x || !target || !weight || !bias || !dw || !db || !dx || !col || !dcol || !z || !dy) {
        return 1;
    }

    int64_t seed = 1337LL;
    seed = fill_lcg(x, X_TOTAL, seed, 0.5);
    seed = fill_lcg(target, Y_TOTAL, seed, 0.25);
    seed = fill_lcg(weight, W_LEN, seed, 0.125);
    seed = fill_lcg(bias, C_OUT, seed, 0.0625);

    double last_loss = 0.0;
    double last_grad_norm = 0.0;

    for (int it = 0; it < ITERS; it++) {
        for (int i = 0; i < W_LEN; i++) {
            dw[i] = 0.0;
        }
        for (int i = 0; i < C_OUT; i++) {
            db[i] = 0.0;
        }
        double iter_loss = 0.0;
        for (int b = 0; b < BATCH; b++) {
            im2col_sample(x, b * X_SAMPLE, col);
            fwd_tiled_gemm(weight, bias, col, z);
            iter_loss += act_loss_bwd(z, target, b * Y_SAMPLE, dy, db);
            bwd_dw_tiled_gemm(dy, col, dw);
            bwd_dcol_tiled_gemm(weight, dy, dcol);
            col2im_sample(dcol, dx, b * X_SAMPLE);
        }
        double gsq = sum_sq(dw, W_LEN) + sum_sq(db, C_OUT) + sum_sq(dx, X_TOTAL);
        last_loss = iter_loss;
        last_grad_norm = sqrt(gsq);
        for (int i = 0; i < W_LEN; i++) {
            weight[i] = weight[i] - LR * dw[i];
        }
        for (int i = 0; i < C_OUT; i++) {
            bias[i] = bias[i] - LR * db[i];
        }
    }

    uint64_t h = FNV_OFFSET;
    h = fnv64_arr(h, weight, W_LEN);
    h = fnv64_arr(h, bias, C_OUT);
    h = fnv64_arr(h, dw, W_LEN);
    h = fnv64_arr(h, db, C_OUT);
    h = fnv64_arr(h, dx, X_TOTAL);
    h = fnv64_f64(h, last_loss);
    h = fnv64_f64(h, last_grad_norm);

    printf(
        "conv2d_im2col_gemm batch=%d cin=%d cout=%d h=%d w=%d k=%d iters=%d"
        " loss_e9=%lld grad_norm_e9=%lld fnv64=%016llx\n",
        BATCH,
        C_IN,
        C_OUT,
        H_DIM,
        W_DIM,
        K_DIM,
        ITERS,
        (long long)round_e9(last_loss),
        (long long)round_e9(last_grad_norm),
        (unsigned long long)h
    );

    free(x);
    free(target);
    free(weight);
    free(bias);
    free(dw);
    free(db);
    free(dx);
    free(col);
    free(dcol);
    free(z);
    free(dy);
    return 0;
}
