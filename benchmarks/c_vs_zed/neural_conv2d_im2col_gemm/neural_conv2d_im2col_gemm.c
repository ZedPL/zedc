/* Im2Col + Tiled GEMM 2D Convolution + Spatial BatchNorm2D + ReLU (Forward & Backward) in f64.
 * Compile with: gcc -O3 -ffp-contract=off neural_conv2d_im2col_gemm.c -lm -o neural_conv2d_im2col_gemm_c
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BATCH = 4,
    C_IN = 8,
    H_IN = 16,
    W_IN = 16,
    K_H = 3,
    K_W = 3,
    PAD = 1,
    STRIDE = 1,
    C_OUT = 16,
    H_OUT = 16,
    W_OUT = 16,
    TILE = 8,
    M_DIM = 16,
    K_DIM = 72,
    P_DIM = 256,
    X_IMG_SZ = 2048,
    X_BATCH_SZ = 8192,
    Y_IMG_SZ = 4096,
    Y_BATCH_SZ = 16384,
    W_SZ = 1152,
    COL_SZ = 18432,
    BN_M = 1024,
    STEPS_PER_SCALE = 4,
    OFF_X = 0,
    OFF_W = 8192,
    OFF_B = 9344,
    OFF_GAMMA = 9360,
    OFF_BETA = 9376,
    OFF_DY = 9392,
    OFF_ZCONV = 25776,
    OFF_XHAT = 42160,
    OFF_Y = 58544,
    OFF_MEAN = 74928,
    OFF_INVSTD = 74944,
    OFF_DZCONV = 74960,
    OFF_DX = 91344,
    OFF_DW = 99536,
    OFF_DB = 100688,
    OFF_DGAMMA = 100704,
    OFF_DBETA = 100720,
    OFF_COL = 100736,
    OFF_DCOL = 119168,
    ARENA_LEN = 137600
};

static const double BN_EPS = 1.0e-5;
static const double INV_BN_M = 1.0 / 1024.0;
static const double INV_TOL = 1.0e-10;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int64_t tiles;
    int64_t ok;
    int64_t y_chk;
    int64_t dx_chk;
    int64_t dw_chk;
    int64_t bn_chk;
    Fnv64 fnv;
} Stats;

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static void zero_range(double *a, int off, int len) {
    for (int i = 0; i < len; i++) {
        a[off + i] = 0.0;
    }
}

static int64_t fill_range(double *a, int off, int len, int64_t seed, double sc) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        a[off + i] = (double)((s % 2001LL) - 1000LL) * sc;
    }
    return s;
}

static int64_t fill_gamma(double *a, int off, int len, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        a[off + i] = 1.0 + (double)((s % 1001LL) - 500LL) * 0.001;
    }
    return s;
}

static void init_step(double *a, int64_t seed) {
    int64_t s = fill_range(a, OFF_X, X_BATCH_SZ, seed, 0.001);
    s = fill_range(a, OFF_W, W_SZ, s, 0.00025);
    s = fill_range(a, OFF_B, C_OUT, s, 0.0001);
    s = fill_gamma(a, OFF_GAMMA, C_OUT, s);
    s = fill_range(a, OFF_BETA, C_OUT, s, 0.0002);
    (void)fill_range(a, OFF_DY, Y_BATCH_SZ, s, 0.001);
}

static void im2col_img(double *a, int n) {
    int x_base = OFF_X + n * X_IMG_SZ;
    for (int ci = 0; ci < C_IN; ci++) {
        int c_base = x_base + ci * H_IN * W_IN;
        for (int kh = 0; kh < K_H; kh++) {
            for (int kw = 0; kw < K_W; kw++) {
                int k_row = (ci * K_H + kh) * K_W + kw;
                int col_row = OFF_COL + k_row * P_DIM;
                for (int oh = 0; oh < H_OUT; oh++) {
                    int ih = oh * STRIDE - PAD + kh;
                    int p_row = oh * W_OUT;
                    for (int ow = 0; ow < W_OUT; ow++) {
                        int iw = ow * STRIDE - PAD + kw;
                        double v = 0.0;
                        if (ih >= 0 && ih < H_IN && iw >= 0 && iw < W_IN) {
                            v = a[c_base + ih * W_IN + iw];
                        }
                        a[col_row + p_row + ow] = v;
                    }
                }
            }
        }
    }
}

static void col2im_img(double *a, int n) {
    int dx_base = OFF_DX + n * X_IMG_SZ;
    for (int ci = 0; ci < C_IN; ci++) {
        int c_base = dx_base + ci * H_IN * W_IN;
        for (int kh = 0; kh < K_H; kh++) {
            for (int kw = 0; kw < K_W; kw++) {
                int k_row = (ci * K_H + kh) * K_W + kw;
                int dcol_row = OFF_DCOL + k_row * P_DIM;
                for (int oh = 0; oh < H_OUT; oh++) {
                    int ih = oh * STRIDE - PAD + kh;
                    if (ih < 0 || ih >= H_IN) {
                        continue;
                    }
                    int p_row = oh * W_OUT;
                    int x_row = c_base + ih * W_IN;
                    for (int ow = 0; ow < W_OUT; ow++) {
                        int iw = ow * STRIDE - PAD + kw;
                        if (iw >= 0 && iw < W_IN) {
                            a[x_row + iw] = a[x_row + iw] + a[dcol_row + p_row + ow];
                        }
                    }
                }
            }
        }
    }
}

static int64_t gemm_fwd_img(double *a, int n) {
    int z_base = OFF_ZCONV + n * Y_IMG_SZ;
    for (int co = 0; co < M_DIM; co++) {
        double bv = a[OFF_B + co];
        int row = z_base + co * P_DIM;
        for (int p = 0; p < P_DIM; p++) {
            a[row + p] = bv;
        }
    }
    int64_t tiles = 0;
    for (int ti = 0; ti < M_DIM; ti += TILE) {
        for (int tj = 0; tj < P_DIM; tj += TILE) {
            for (int tk = 0; tk < K_DIM; tk += TILE) {
                for (int i = ti; i < ti + TILE; i++) {
                    int w_row = OFF_W + i * K_DIM;
                    int z_row = z_base + i * P_DIM;
                    for (int j = tj; j < tj + TILE; j++) {
                        double acc = a[z_row + j];
                        for (int k = tk; k < tk + TILE; k++) {
                            acc = acc + a[w_row + k] * a[OFF_COL + k * P_DIM + j];
                        }
                        a[z_row + j] = acc;
                    }
                }
                tiles = tiles + 1;
            }
        }
    }
    return tiles;
}

static void batchnorm_relu_fwd(double *a) {
    for (int c = 0; c < C_OUT; c++) {
        double sum = 0.0;
        for (int n = 0; n < BATCH; n++) {
            int row = OFF_ZCONV + n * Y_IMG_SZ + c * P_DIM;
            for (int p = 0; p < P_DIM; p++) {
                sum = sum + a[row + p];
            }
        }
        double mean = sum * INV_BN_M;
        a[OFF_MEAN + c] = mean;

        double vsum = 0.0;
        for (int n = 0; n < BATCH; n++) {
            int row = OFF_ZCONV + n * Y_IMG_SZ + c * P_DIM;
            for (int p = 0; p < P_DIM; p++) {
                double d = a[row + p] - mean;
                vsum = vsum + d * d;
            }
        }
        double inv_std = 1.0 / sqrt(vsum * INV_BN_M + BN_EPS);
        a[OFF_INVSTD + c] = inv_std;

        double g = a[OFF_GAMMA + c];
        double b = a[OFF_BETA + c];
        for (int n = 0; n < BATCH; n++) {
            int off_nc = n * Y_IMG_SZ + c * P_DIM;
            for (int p = 0; p < P_DIM; p++) {
                double xh = (a[OFF_ZCONV + off_nc + p] - mean) * inv_std;
                a[OFF_XHAT + off_nc + p] = xh;
                double zbn = g * xh + b;
                a[OFF_Y + off_nc + p] = (zbn > 0.0) ? zbn : 0.0;
            }
        }
    }
}

static void relu_batchnorm_bwd(double *a) {
    for (int c = 0; c < C_OUT; c++) {
        double dg = 0.0;
        double db = 0.0;
        for (int n = 0; n < BATCH; n++) {
            int off_nc = n * Y_IMG_SZ + c * P_DIM;
            for (int p = 0; p < P_DIM; p++) {
                double dz = (a[OFF_Y + off_nc + p] > 0.0) ? a[OFF_DY + off_nc + p] : 0.0;
                db = db + dz;
                dg = dg + dz * a[OFF_XHAT + off_nc + p];
            }
        }
        a[OFF_DGAMMA + c] = dg;
        a[OFF_DBETA + c] = db;

        double sc = a[OFF_GAMMA + c] * a[OFF_INVSTD + c] * INV_BN_M;
        double bm = (double)BN_M;
        for (int n = 0; n < BATCH; n++) {
            int off_nc = n * Y_IMG_SZ + c * P_DIM;
            for (int p = 0; p < P_DIM; p++) {
                double dz = (a[OFF_Y + off_nc + p] > 0.0) ? a[OFF_DY + off_nc + p] : 0.0;
                double xh = a[OFF_XHAT + off_nc + p];
                a[OFF_DZCONV + off_nc + p] = sc * (bm * dz - db - xh * dg);
            }
        }
    }
}

static int64_t gemm_bwd_dw_img(double *a, int n) {
    int dz_base = OFF_DZCONV + n * Y_IMG_SZ;
    int64_t tiles = 0;
    for (int ti = 0; ti < M_DIM; ti += TILE) {
        for (int tj = 0; tj < K_DIM; tj += TILE) {
            for (int tk = 0; tk < P_DIM; tk += TILE) {
                for (int i = ti; i < ti + TILE; i++) {
                    int dz_row = dz_base + i * P_DIM;
                    int dw_row = OFF_DW + i * K_DIM;
                    for (int j = tj; j < tj + TILE; j++) {
                        int col_row = OFF_COL + j * P_DIM;
                        double acc = a[dw_row + j];
                        for (int k = tk; k < tk + TILE; k++) {
                            acc = acc + a[dz_row + k] * a[col_row + k];
                        }
                        a[dw_row + j] = acc;
                    }
                }
                tiles = tiles + 1;
            }
        }
    }
    return tiles;
}

static int64_t gemm_bwd_dcol_img(double *a, int n) {
    zero_range(a, OFF_DCOL, COL_SZ);
    int dz_base = OFF_DZCONV + n * Y_IMG_SZ;
    int64_t tiles = 0;
    for (int ti = 0; ti < K_DIM; ti += TILE) {
        for (int tj = 0; tj < P_DIM; tj += TILE) {
            for (int tk = 0; tk < M_DIM; tk += TILE) {
                for (int i = ti; i < ti + TILE; i++) {
                    int dc_row = OFF_DCOL + i * P_DIM;
                    for (int j = tj; j < tj + TILE; j++) {
                        double acc = a[dc_row + j];
                        for (int k = tk; k < tk + TILE; k++) {
                            acc = acc + a[OFF_W + k * K_DIM + i] * a[dz_base + k * P_DIM + j];
                        }
                        a[dc_row + j] = acc;
                    }
                }
                tiles = tiles + 1;
            }
        }
    }
    return tiles;
}

static int64_t conv2d_bwd(double *a) {
    zero_range(a, OFF_DW, W_SZ);
    zero_range(a, OFF_DB, C_OUT);
    zero_range(a, OFF_DX, X_BATCH_SZ);
    for (int c = 0; c < C_OUT; c++) {
        double s = 0.0;
        for (int n = 0; n < BATCH; n++) {
            int row = OFF_DZCONV + n * Y_IMG_SZ + c * P_DIM;
            for (int p = 0; p < P_DIM; p++) {
                s = s + a[row + p];
            }
        }
        a[OFF_DB + c] = s;
    }
    int64_t tiles = 0;
    for (int n = 0; n < BATCH; n++) {
        im2col_img(a, n);
        tiles = tiles + gemm_bwd_dw_img(a, n);
        tiles = tiles + gemm_bwd_dcol_img(a, n);
        col2im_img(a, n);
    }
    return tiles;
}

static double dot_range(const double *a, int off1, int off2, int len) {
    double s = 0.0;
    for (int i = 0; i < len; i++) {
        s = s + a[off1 + i] * a[off2 + i];
    }
    return s;
}

static int check_invariants(const double *a) {
    double lhs = 0.0;
    for (int n = 0; n < BATCH; n++) {
        for (int c = 0; c < C_OUT; c++) {
            double bv = a[OFF_B + c];
            int off_nc = n * Y_IMG_SZ + c * P_DIM;
            for (int p = 0; p < P_DIM; p++) {
                lhs = lhs + (a[OFF_ZCONV + off_nc + p] - bv) * a[OFF_DZCONV + off_nc + p];
            }
        }
    }
    double ex = fabs_d(lhs - dot_range(a, OFF_X, OFF_DX, X_BATCH_SZ));
    double ew = fabs_d(lhs - dot_range(a, OFF_W, OFF_DW, W_SZ));
    if (ex >= INV_TOL || ew >= INV_TOL) {
        return 0;
    }
    double bm = (double)BN_M;
    for (int c = 0; c < C_OUT; c++) {
        double s1 = 0.0;
        double s2 = 0.0;
        double sxx = 0.0;
        for (int n = 0; n < BATCH; n++) {
            int off_nc = n * Y_IMG_SZ + c * P_DIM;
            for (int p = 0; p < P_DIM; p++) {
                double dz = a[OFF_DZCONV + off_nc + p];
                double xh = a[OFF_XHAT + off_nc + p];
                s1 = s1 + dz;
                s2 = s2 + dz * xh;
                sxx = sxx + xh * xh;
            }
        }
        double sc = a[OFF_GAMMA + c] * a[OFF_INVSTD + c] * INV_BN_M;
        double exp_s2 = sc * a[OFF_DGAMMA + c] * (bm - sxx);
        if (fabs_d(s1) >= INV_TOL || fabs_d(s2 - exp_s2) >= INV_TOL) {
            return 0;
        }
    }
    return 1;
}

static int64_t fixed_checksum(const double *a, int off, int len) {
    int64_t s = 0;
    for (int i = 0; i < len; i++) {
        s = s + round_i64(a[off + i] * 1000000.0);
    }
    return s;
}

static Fnv64 fnv64_byte(Fnv64 h, uint32_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (b & 255u));
    uint64_t t_lo = xlo * 435ull;
    uint32_t n_lo = (uint32_t)(t_lo & 0xffffffffull);
    uint64_t carry = t_lo >> 32;
    uint64_t sh_hi = (xlo & 0xffffffull) * 256ull;
    uint32_t n_hi = (uint32_t)(((uint64_t)h.hi * 435ull + carry + sh_hi) & 0xffffffffull);
    Fnv64 r = {n_hi, n_lo};
    return r;
}

static Fnv64 fnv64_f64(Fnv64 h, double x) {
    uint32_t hi = 0u;
    uint32_t lo = 0u;
    if (x != 0.0) {
        uint32_t sign = (x < 0.0) ? 1u : 0u;
        double m = (x < 0.0) ? (0.0 - x) : x;
        int e = 1023;
        while (m >= 2.0 && e < 2046) {
            m = m * 0.5;
            e = e + 1;
        }
        while (m < 1.0 && e > 0) {
            m = m * 2.0;
            e = e - 1;
        }
        double frac = (e > 0) ? (m - 1.0) : (m * 0.5);
        double t = frac * 1048576.0;
        int64_t m_hi = (int64_t)t;
        int64_t m_lo = (int64_t)((t - (double)m_hi) * 4294967296.0);
        hi = sign * 2147483648u + (uint32_t)e * 1048576u + (uint32_t)m_hi;
        lo = (uint32_t)m_lo;
    }
    h = fnv64_byte(fnv64_byte(h, lo), lo >> 8);
    h = fnv64_byte(fnv64_byte(h, lo >> 16), lo >> 24);
    h = fnv64_byte(fnv64_byte(h, hi), hi >> 8);
    return fnv64_byte(fnv64_byte(h, hi >> 16), hi >> 24);
}

static Fnv64 fnv64_range(Fnv64 h, const double *a, int off, int len) {
    for (int i = 0; i < len; i++) {
        h = fnv64_f64(h, a[off + i]);
    }
    return h;
}

static void run_step(double *a, Stats *st, int step) {
    init_step(a, 1315423LL + (int64_t)step * 104729LL);
    int64_t ft = 0;
    for (int n = 0; n < BATCH; n++) {
        im2col_img(a, n);
        ft = ft + gemm_fwd_img(a, n);
    }
    batchnorm_relu_fwd(a);
    relu_batchnorm_bwd(a);
    int64_t bt = conv2d_bwd(a);
    st->tiles = st->tiles + ft + bt;
    st->ok = st->ok + check_invariants(a);
    st->y_chk = st->y_chk + fixed_checksum(a, OFF_Y, Y_BATCH_SZ);
    st->dx_chk = st->dx_chk + fixed_checksum(a, OFF_DX, X_BATCH_SZ);
    st->dw_chk = st->dw_chk + fixed_checksum(a, OFF_DW, W_SZ);
    st->bn_chk = st->bn_chk + fixed_checksum(a, OFF_DGAMMA, C_OUT)
                 + fixed_checksum(a, OFF_DBETA, C_OUT)
                 + fixed_checksum(a, OFF_DB, C_OUT);
    st->fnv = fnv64_range(st->fnv, a, OFF_DW, W_SZ);
    st->fnv = fnv64_range(st->fnv, a, OFF_DB, C_OUT);
    st->fnv = fnv64_range(st->fnv, a, OFF_DGAMMA, C_OUT);
    st->fnv = fnv64_range(st->fnv, a, OFF_DBETA, C_OUT);
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) {
        return 1;
    }
    int64_t a = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || a > 1000000) {
            return 1;
        }
        a = a * 10 + (s[i] - '0');
    }
    return (a > 0 && a <= 1000000) ? (int)a : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int steps = STEPS_PER_SCALE * scale;
    double *arena = (double *)calloc((size_t)ARENA_LEN, sizeof(double));
    if (!arena) {
        return 1;
    }
    Stats st = {0, 0, 0, 0, 0, 0, {3421674724u, 2216829733u}};
    for (int step = 0; step < steps; step++) {
        run_step(arena, &st, step);
    }
    printf("neural_conv2d_im2col_gemm scale=%d steps=%d N=%d Cin=%d Cout=%d H=%d W=%d K=%d T=%d "
           "tiles=%lld ok=%lld/%d y_chk=%lld dx_chk=%lld dw_chk=%lld bn_chk=%lld "
           "fnv=%u:%u\n",
           scale, steps, BATCH, C_IN, C_OUT, H_IN, W_IN, K_H, TILE,
           (long long)st.tiles, (long long)st.ok, steps,
           (long long)st.y_chk, (long long)st.dx_chk,
           (long long)st.dw_chk, (long long)st.bn_chk,
           st.fnv.hi, st.fnv.lo);
    free(arena);
    return 0;
}
