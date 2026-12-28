/*
 * 2D Convolution via im2col Lowering + Blocked GEMM (Strict C99 Reference).
 *
 * Deterministic CNN Conv2D workload (fixed LCG seed, zero external inputs):
 *   - Input feature map: 32x32x16 (NCHW: C_IN=16, H=32, W=32)
 *   - 32 3x3 filters (C_OUT=32, KH=3, KW=3, PAD=1, STRIDE=1 -> 32x32x32 output)
 *   - im2col lowering: [16, 32, 32] -> col [144, 1024]
 *   - Blocked GEMM (BM=8, BN=32, BK=16): Y [32, 1024] = W [32, 144] @ col [144, 1024] + bias
 *   - ReLU activation + residual channel-fold RMSNorm feedback across layers
 *   - Direct sliding-window Conv2D spot-check verifying im2col+GEMM accuracy
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-ffp-contract=off)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    H_IN = 32,
    W_IN = 32,
    C_IN = 16,
    C_OUT = 32,
    KH = 3,
    KW = 3,
    PAD = 1,
    H_OUT = 32,
    W_OUT = 32,
    N_POS = H_OUT * W_OUT,
    K_DIM = C_IN * KH * KW,
    X_LEN = C_IN * H_IN * W_IN,
    COL_LEN = K_DIM * N_POS,
    W_LEN = C_OUT * K_DIM,
    Y_LEN = C_OUT * N_POS,
    BM = 8,
    BN = 32,
    BK = 16,
    BASE_ITERS = 40,
    INIT_SEED = 133742
};

static const double RMS_EPS = 1.0e-5;
static const double INV_X_LEN = 1.0 / 16384.0;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static int64_t f64_to_i64(double x) {
    return (int64_t)x;
}

static int64_t round_i64(double x) {
    return f64_to_i64(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double fabs_d(double x) {
    return x < 0.0 ? 0.0 - x : x;
}

static uint32_t lcg_next(uint32_t s) {
    return (uint32_t)(((uint64_t)(s & 2147483647U) * 1103515245ULL + 12345ULL) & 2147483647ULL);
}

static double fast_sqrt(double x) {
    if (x <= 0.0) {
        return 0.0;
    }
    double m = x;
    double sc = 1.0;
    while (m >= 2.0) {
        m = m * 0.25;
        sc = sc * 2.0;
    }
    while (m < 0.5) {
        m = m * 4.0;
        sc = sc * 0.5;
    }
    double cur = 0.5 * (m + 1.0);
    for (int i = 0; i < 6; ++i) {
        cur = 0.5 * (cur + m / cur);
    }
    return cur * sc;
}

static void f64_bits_hl(double x, uint32_t *whi, uint32_t *wlo) {
    if (x == 0.0) {
        *whi = 0U;
        *wlo = 0U;
        return;
    }
    double ax = fabs_d(x);
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? ax * 1024.0 : ax;
    int e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
    uint32_t mhi = ((uint32_t)f64_to_i64(t)) & 1048575U;
    *whi = (x < 0.0 ? 2147483648U : 0U) + (uint32_t)e * 1048576U + mhi;
    *wlo = (uint32_t)f64_to_i64((t - (double)mhi) * 4294967296.0);
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(h.hi ^ whi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) & 4294967295ULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static Hash64 fnv64_slice(Hash64 h, const double *buf, int n) {
    for (int i = 0; i < n; ++i) {
        uint32_t whi = 0U;
        uint32_t wlo = 0U;
        f64_bits_hl(buf[i], &whi, &wlo);
        h = fnv64_mix(h, whi, wlo);
    }
    return h;
}

static uint32_t init_mat(double *buf, int n, uint32_t s, double sc) {
    for (int i = 0; i < n; ++i) {
        s = lcg_next(s);
        double u = (double)(s & 65535U) * (1.0 / 32768.0) - 1.0;
        buf[i] = u * sc;
    }
    return s;
}

static int parse_scale_str(const char *raw) {
    int acc = 0;
    int digits = 0;
    int ok = 1;
    size_t n = strlen(raw);
    for (size_t i = 0; i < n && ok; ++i) {
        unsigned char c = (unsigned char)raw[i];
        int is_d = (c >= '0' && c <= '9');
        int is_x = ((c == 'x' || c == 'X') && (i + 1 == n) && digits > 0);
        if (is_d && acc < 1000000) {
            acc = acc * 10 + (int)(c - '0');
        }
        if (is_d) {
            digits += 1;
        }
        if (!is_d && !is_x) {
            ok = 0;
        }
    }
    return (ok && digits > 0 && acc > 0 && acc <= 1000000) ? acc : 1;
}

static int parse_scale(int argc, char **argv) {
    if (argc >= 3 && strcmp(argv[1], "--scale") == 0) {
        return parse_scale_str(argv[2]);
    }
    if (argc >= 2) {
        return parse_scale_str(argv[1]);
    }
    return 1;
}

static void im2col_nchw(const double *x, double *col) {
    for (int c = 0; c < C_IN; ++c) {
        int c_base = c * H_IN * W_IN;
        for (int kh = 0; kh < KH; ++kh) {
            for (int kw = 0; kw < KW; ++kw) {
                int k_row = (c * KH + kh) * KW + kw;
                int row_base = k_row * N_POS;
                for (int oh = 0; oh < H_OUT; ++oh) {
                    int ih = oh + kh - PAD;
                    int oh_base = row_base + oh * W_OUT;
                    if (ih < 0 || ih >= H_IN) {
                        for (int ow = 0; ow < W_OUT; ++ow) {
                            col[oh_base + ow] = 0.0;
                        }
                    } else {
                        int ih_base = c_base + ih * W_IN;
                        for (int ow = 0; ow < W_OUT; ++ow) {
                            int iw = ow + kw - PAD;
                            col[oh_base + ow] = (iw >= 0 && iw < W_IN) ? x[ih_base + iw] : 0.0;
                        }
                    }
                }
            }
        }
    }
}

static void blocked_gemm(const double *w, const double *col, const double *bias, double *y) {
    for (int m = 0; m < C_OUT; ++m) {
        double b = bias[m];
        int y_row = m * N_POS;
        for (int n = 0; n < N_POS; ++n) {
            y[y_row + n] = b;
        }
    }
    for (int m0 = 0; m0 < C_OUT; m0 += BM) {
        for (int n0 = 0; n0 < N_POS; n0 += BN) {
            for (int k0 = 0; k0 < K_DIM; k0 += BK) {
                for (int m = m0; m < m0 + BM; ++m) {
                    int w_row = m * K_DIM;
                    int y_row = m * N_POS;
                    for (int n = n0; n < n0 + BN; ++n) {
                        double partial = 0.0;
                        for (int k = k0; k < k0 + BK; ++k) {
                            partial = partial + w[w_row + k] * col[k * N_POS + n];
                        }
                        y[y_row + n] = y[y_row + n] + partial;
                    }
                }
            }
        }
    }
}

static double direct_conv2d_at(const double *x, const double *w, const double *bias, int oc, int oh, int ow) {
    double acc = bias[oc];
    int w_base = oc * K_DIM;
    for (int c = 0; c < C_IN; ++c) {
        int c_base = c * H_IN * W_IN;
        for (int kh = 0; kh < KH; ++kh) {
            int ih = oh + kh - PAD;
            for (int kw = 0; kw < KW; ++kw) {
                int iw = ow + kw - PAD;
                if (ih >= 0 && ih < H_IN && iw >= 0 && iw < W_IN) {
                    int k_idx = (c * KH + kh) * KW + kw;
                    acc = acc + w[w_base + k_idx] * x[c_base + ih * W_IN + iw];
                }
            }
        }
    }
    return acc;
}

static int verify_direct_spotcheck(const double *x, const double *w, const double *bias, const double *y) {
    static const int coords[4] = {0, 7, 19, 31};
    double max_err = 0.0;
    for (int oc = 0; oc < C_OUT; oc += 5) {
        for (int i = 0; i < 4; ++i) {
            int oh = coords[i];
            for (int j = 0; j < 4; ++j) {
                int ow = coords[j];
                double ref = direct_conv2d_at(x, w, bias, oc, oh, ow);
                double got = y[oc * N_POS + oh * W_OUT + ow];
                double err = fabs_d(ref - got);
                if (!(err < 1.0e-11)) {
                    max_err = 1.0e-11;
                } else if (err > max_err) {
                    max_err = err;
                }
            }
        }
    }
    return max_err < 1.0e-11 ? 1 : 0;
}

static void relu_and_fold(const double *x, double *y, double *x_next, int *active_out, double *max_out) {
    int active = 0;
    double max_v = 0.0;
    for (int i = 0; i < Y_LEN; ++i) {
        double v = y[i];
        if (v > 0.0) {
            active += 1;
            if (v > max_v) {
                max_v = v;
            }
        } else {
            y[i] = 0.0;
        }
    }
    double ss = 0.0;
    for (int c = 0; c < C_IN; ++c) {
        int x_base = c * N_POS;
        int y_hi = (c + C_IN) * N_POS;
        for (int p = 0; p < N_POS; ++p) {
            double v = 0.5 * x[x_base + p] + 0.25 * (y[x_base + p] - y[y_hi + p]);
            x_next[x_base + p] = v;
            ss = ss + v * v;
        }
    }
    double inv_rms = 1.0 / fast_sqrt(ss * INV_X_LEN + RMS_EPS);
    for (int i = 0; i < X_LEN; ++i) {
        x_next[i] = x_next[i] * inv_rms;
    }
    *active_out = active;
    *max_out = max_v;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int iters = BASE_ITERS * scale;

    double *w_conv = (double *)malloc((size_t)W_LEN * sizeof(double));
    double *bias = (double *)malloc((size_t)C_OUT * sizeof(double));
    double *x = (double *)malloc((size_t)X_LEN * sizeof(double));
    double *x_next = (double *)malloc((size_t)X_LEN * sizeof(double));
    double *col = (double *)malloc((size_t)COL_LEN * sizeof(double));
    double *y = (double *)malloc((size_t)Y_LEN * sizeof(double));
    if (!w_conv || !bias || !x || !x_next || !col || !y) {
        free(w_conv);
        free(bias);
        free(x);
        free(x_next);
        free(col);
        free(y);
        return 1;
    }

    uint32_t s1 = init_mat(w_conv, W_LEN, (uint32_t)INIT_SEED, 0.125);
    uint32_t s2 = init_mat(bias, C_OUT, s1, 0.0625);
    (void)init_mat(x, X_LEN, s2, 0.5);

    Hash64 hh = {3421674724U, 2216829733U};
    int64_t total_active = 0;
    double global_max = 0.0;
    int direct_ok = 1;

    for (int it = 0; it < iters; ++it) {
        im2col_nchw(x, col);
        blocked_gemm(w_conv, col, bias, y);
        if (it == 0) {
            direct_ok = verify_direct_spotcheck(x, w_conv, bias, y);
        }
        int active = 0;
        double max_v = 0.0;
        relu_and_fold(x, y, x_next, &active, &max_v);
        total_active += (int64_t)active;
        if (max_v > global_max) {
            global_max = max_v;
        }
        uint32_t mhi = 0U;
        uint32_t mlo = 0U;
        f64_bits_hl(max_v, &mhi, &mlo);
        hh = fnv64_mix(hh, mhi, mlo);
        hh = fnv64_mix(hh, 0U, (uint32_t)active);
        double *tmp = x;
        x = x_next;
        x_next = tmp;
    }

    double l2s = 0.0;
    for (int i = 0; i < Y_LEN; ++i) {
        double v = y[i];
        l2s = l2s + v * v;
    }
    double out_l2 = fast_sqrt(l2s);
    hh = fnv64_slice(hh, y, Y_LEN);
    hh = fnv64_slice(hh, x, X_LEN);

    int64_t l2_e6 = round_i64(out_l2 * 1.0e6);
    int64_t max_e6 = round_i64(global_max * 1.0e6);
    uint32_t l2_hi = 0U;
    uint32_t l2_lo = 0U;
    f64_bits_hl(out_l2, &l2_hi, &l2_lo);

    printf("ml_conv2d_im2col_gemm scale=%d iters=%d in=%dx%dx%d filters=%dx%dx%d "
           "col=%dx%d tile=%dx%dx%d params=%d active=%lld max_e6=%lld "
           "out_l2_e6=%lld out_l2_bits=%08x%08x ok=%d checksum=%08x%08x\n",
           scale, iters, H_IN, W_IN, C_IN, C_OUT, KH, KW, K_DIM, N_POS,
           BM, BN, BK, W_LEN + C_OUT, (long long)total_active, (long long)max_e6,
           (long long)l2_e6, l2_hi, l2_lo, direct_ok, hh.hi, hh.lo);

    free(w_conv);
    free(bias);
    free(x);
    free(x_next);
    free(col);
    free(y);
    return 0;
}
