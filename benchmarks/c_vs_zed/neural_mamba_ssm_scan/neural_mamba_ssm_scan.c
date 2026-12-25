/* Selective State-Space Model (Mamba-style) Block Forward & Backward Benchmark (C99 Reference).
 *
 * Workload: Mamba-1 selective SSM block with input projection, causal depthwise 1D convolution,
 *           SiLU activation, input-dependent discretization (low-rank dt + softplus, B, C, ZOH A),
 *           recurrent state-space scan, gated SiLU output projection, and full analytical backward
 *           pass (BPTT through scan, conv1d, projections, and parameter gradients).
 * Config:   L=64, D=16, E=32, N=8, K=4, R=4, blocks=2*scale, deterministic LCG inputs.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    SEQ_L = 64,
    D_MODEL = 16,
    D_INNER = 32,
    D_STATE = 8,
    D_CONV = 4,
    DT_RANK = 4,
    BLOCKS_PER_SCALE = 2,
    O_U = 0,
    O_DYOUT = 1024,
    O_WINX = 2048,
    O_WINZ = 2560,
    O_WCONV = 3072,
    O_BCONV = 3200,
    O_WDT1 = 3232,
    O_WDT2 = 3360,
    O_BDT = 3488,
    O_WB = 3520,
    O_WC = 3776,
    O_ALOG = 4032,
    O_DSKIP = 4288,
    O_WOUT = 4320,
    O_X = 4832,
    O_Z = 6880,
    O_XCONV = 8928,
    O_XACT = 10976,
    O_DTR = 13024,
    O_DTPRE = 13280,
    O_DT = 15328,
    O_BSSM = 17376,
    O_CSSM = 17888,
    O_HHIST = 18400,
    O_ABAR = 34784,
    O_YSSM = 51168,
    O_GSILU = 53216,
    O_YGATED = 55264,
    O_YOUT = 57312,
    O_DU = 58336,
    O_DX = 59360,
    O_DZ = 61408,
    O_DXACT = 63456,
    O_DDTPRE = 65504,
    O_DDTR = 67552,
    O_DBSSM = 67808,
    O_DCSSM = 68320,
    O_DH = 68832,
    O_DYG = 69088,
    O_PGRAD = 71136,
    O_DWINX = 71136,
    O_DWINZ = 71648,
    O_DWCONV = 72160,
    O_DBCONV = 72288,
    O_DWDT1 = 72320,
    O_DWDT2 = 72448,
    O_DBDT = 72576,
    O_DWB = 72608,
    O_DWC = 72864,
    O_DALOG = 73120,
    O_DDSKIP = 73376,
    O_DWOUT = 73408,
    ARENA_SZ = 73920,
    PGRAD_LEN = 2784
};

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = (x - (double)k * (2977044471.0 / 4294967296.0)) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = (k >= 0) ? k : (0 - k);
    double base = (k >= 0) ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0LL) {
            sc = sc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static double fast_ln(double x) {
    if (x <= 0.0) {
        return -1.0e30;
    }
    double m = x;
    int64_t e = 0;
    while (m >= 1.4142135623730951) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 0.7071067811865476) {
        m = m * 2.0;
        e = e - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p1 = 1.0 / 15.0 + u2 * (1.0 / 17.0 + u2 * (1.0 / 19.0));
    double p2 = 1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * (1.0 / 13.0 + u2 * p1));
    double p = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * p2)));
    return 2.0 * u * p + (double)e * 0.6931471805599453;
}

static double sigmoid_d(double x) {
    if (x >= 0.0) {
        return 1.0 / (1.0 + fast_exp(0.0 - x));
    }
    double ex = fast_exp(x);
    return ex / (1.0 + ex);
}

static double softplus_d(double x) {
    if (x > 20.0) {
        return x;
    }
    if (x < -20.0) {
        return fast_exp(x);
    }
    return fast_ln(1.0 + fast_exp(x));
}

static double silu_grad_d(double x) {
    double s = sigmoid_d(x);
    return s * (1.0 + x * (1.0 - s));
}

static uint64_t fnv64_range(uint64_t h, const double *a, int off, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t bits = 0;
        double x = a[off + i];
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        h = (h ^ bits) * FNV64_PRIME;
    }
    return h;
}

static double l2_norm(const double *a, int off, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        double v = a[off + i];
        acc = acc + v * v;
    }
    return sqrt(acc);
}

static void zero_range(double *m, int off, int len) {
    for (int i = 0; i < len; i++) {
        m[off + i] = 0.0;
    }
}

static int64_t fill_range(double *m, int off, int len, int64_t seed, double scale, double bias) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        m[off + i] = (double)((s % 2001LL) - 1000LL) * scale + bias;
    }
    return s;
}

static void matmul_fwd(double *m, int xo, int wo, int yo, int rows, int kdim, int cols) {
    for (int r = 0; r < rows; r++) {
        for (int c = 0; c < cols; c++) {
            double acc = 0.0;
            for (int k = 0; k < kdim; k++) {
                acc = acc + m[xo + r * kdim + k] * m[wo + k * cols + c];
            }
            m[yo + r * cols + c] = acc;
        }
    }
}

static void matmul_bwd_x(double *m, int dyo, int wo, int dxo, int rows, int kdim, int cols, int accum) {
    for (int r = 0; r < rows; r++) {
        for (int k = 0; k < kdim; k++) {
            double acc = accum ? m[dxo + r * kdim + k] : 0.0;
            for (int c = 0; c < cols; c++) {
                acc = acc + m[dyo + r * cols + c] * m[wo + k * cols + c];
            }
            m[dxo + r * kdim + k] = acc;
        }
    }
}

static void matmul_bwd_w(double *m, int xo, int dyo, int dwo, int rows, int kdim, int cols) {
    for (int k = 0; k < kdim; k++) {
        for (int c = 0; c < cols; c++) {
            double acc = 0.0;
            for (int r = 0; r < rows; r++) {
                acc = acc + m[xo + r * kdim + k] * m[dyo + r * cols + c];
            }
            m[dwo + k * cols + c] = acc;
        }
    }
}

static void conv1d_silu_fwd(double *m) {
    for (int t = 0; t < SEQ_L; t++) {
        for (int d = 0; d < D_INNER; d++) {
            double acc = m[O_BCONV + d];
            for (int k = 0; k < D_CONV; k++) {
                int ti = t - (D_CONV - 1 - k);
                if (ti >= 0) {
                    acc = acc + m[O_WCONV + d * D_CONV + k] * m[O_X + ti * D_INNER + d];
                }
            }
            m[O_XCONV + t * D_INNER + d] = acc;
            m[O_XACT + t * D_INNER + d] = acc * sigmoid_d(acc);
        }
    }
}

static void dt_softplus_fwd(double *m) {
    for (int t = 0; t < SEQ_L; t++) {
        for (int d = 0; d < D_INNER; d++) {
            int idx = t * D_INNER + d;
            double v = m[O_DTPRE + idx] + m[O_BDT + d];
            m[O_DTPRE + idx] = v;
            m[O_DT + idx] = softplus_d(v);
        }
    }
}

static void ssm_scan_fwd(double *m) {
    for (int t = 0; t < SEQ_L; t++) {
        for (int d = 0; d < D_INNER; d++) {
            double dt_v = m[O_DT + t * D_INNER + d];
            double xa_v = m[O_XACT + t * D_INNER + d];
            double y_acc = m[O_DSKIP + d] * xa_v;
            for (int n = 0; n < D_STATE; n++) {
                int dn = d * D_STATE + n;
                int tdn = t * (D_INNER * D_STATE) + dn;
                double a_val = 0.0 - fast_exp(m[O_ALOG + dn]);
                double ab = fast_exp(dt_v * a_val);
                double hp = (t > 0) ? m[O_HHIST + (t - 1) * (D_INNER * D_STATE) + dn] : 0.0;
                double hn = ab * hp + (dt_v * m[O_BSSM + t * D_STATE + n]) * xa_v;
                m[O_ABAR + tdn] = ab;
                m[O_HHIST + tdn] = hn;
                y_acc = y_acc + m[O_CSSM + t * D_STATE + n] * hn;
            }
            m[O_YSSM + t * D_INNER + d] = y_acc;
        }
    }
}

static void gate_silu_fwd(double *m) {
    for (int i = 0; i < SEQ_L * D_INNER; i++) {
        double zv = m[O_Z + i];
        double gv = zv * sigmoid_d(zv);
        m[O_GSILU + i] = gv;
        m[O_YGATED + i] = m[O_YSSM + i] * gv;
    }
}

static void gate_silu_bwd(double *m) {
    for (int i = 0; i < SEQ_L * D_INNER; i++) {
        double dyg = m[O_DYG + i];
        m[O_DZ + i] = dyg * m[O_YSSM + i] * silu_grad_d(m[O_Z + i]);
        m[O_DYG + i] = dyg * m[O_GSILU + i];
    }
}

static void ssm_scan_bwd(double *m) {
    zero_range(m, O_DH, D_INNER * D_STATE);
    zero_range(m, O_DBSSM, SEQ_L * D_STATE);
    zero_range(m, O_DCSSM, SEQ_L * D_STATE);
    zero_range(m, O_DALOG, D_INNER * D_STATE);
    zero_range(m, O_DDSKIP, D_INNER);
    for (int t = SEQ_L - 1; t >= 0; t--) {
        for (int d = 0; d < D_INNER; d++) {
            int td = t * D_INNER + d;
            double dys = m[O_DYG + td];
            double dt_v = m[O_DT + td];
            double xa_v = m[O_XACT + td];
            m[O_DDSKIP + d] = m[O_DDSKIP + d] + dys * xa_v;
            double dxa_acc = dys * m[O_DSKIP + d];
            double ddt_acc = 0.0;
            for (int n = 0; n < D_STATE; n++) {
                int dn = d * D_STATE + n;
                int tdn = t * (D_INNER * D_STATE) + dn;
                double cv = m[O_CSSM + t * D_STATE + n];
                double bv = m[O_BSSM + t * D_STATE + n];
                double hn = m[O_HHIST + tdn];
                double hp = (t > 0) ? m[O_HHIST + (t - 1) * (D_INNER * D_STATE) + dn] : 0.0;
                double ab = m[O_ABAR + tdn];
                double a_val = 0.0 - fast_exp(m[O_ALOG + dn]);
                double dh_cur = m[O_DH + dn] + dys * cv;
                m[O_DCSSM + t * D_STATE + n] = m[O_DCSSM + t * D_STATE + n] + dys * hn;
                dxa_acc = dxa_acc + dh_cur * (dt_v * bv);
                m[O_DBSSM + t * D_STATE + n] = m[O_DBSSM + t * D_STATE + n] + dh_cur * (dt_v * xa_v);
                double dab_hp = dh_cur * ab * a_val * hp;
                ddt_acc = ddt_acc + dab_hp + dh_cur * (bv * xa_v);
                m[O_DALOG + dn] = m[O_DALOG + dn] + dab_hp * dt_v;
                m[O_DH + dn] = dh_cur * ab;
            }
            m[O_DXACT + td] = dxa_acc;
            m[O_DDTPRE + td] = ddt_acc * sigmoid_d(m[O_DTPRE + td]);
        }
    }
}

static void dt_bias_bwd(double *m) {
    zero_range(m, O_DBDT, D_INNER);
    for (int t = 0; t < SEQ_L; t++) {
        for (int d = 0; d < D_INNER; d++) {
            m[O_DBDT + d] = m[O_DBDT + d] + m[O_DDTPRE + t * D_INNER + d];
        }
    }
}

static void conv1d_silu_bwd(double *m) {
    zero_range(m, O_DX, SEQ_L * D_INNER);
    zero_range(m, O_DWCONV, D_INNER * D_CONV);
    zero_range(m, O_DBCONV, D_INNER);
    for (int t = 0; t < SEQ_L; t++) {
        for (int d = 0; d < D_INNER; d++) {
            int td = t * D_INNER + d;
            double dxc = m[O_DXACT + td] * silu_grad_d(m[O_XCONV + td]);
            m[O_DBCONV + d] = m[O_DBCONV + d] + dxc;
            for (int k = 0; k < D_CONV; k++) {
                int ti = t - (D_CONV - 1 - k);
                if (ti >= 0) {
                    int wk = O_DWCONV + d * D_CONV + k;
                    m[wk] = m[wk] + dxc * m[O_X + ti * D_INNER + d];
                    int xi = O_DX + ti * D_INNER + d;
                    m[xi] = m[xi] + dxc * m[O_WCONV + d * D_CONV + k];
                }
            }
        }
    }
}

static void init_block(double *m, int64_t seed) {
    int64_t s = seed;
    s = fill_range(m, O_U, SEQ_L * D_MODEL, s, 0.0008, 0.0);
    s = fill_range(m, O_DYOUT, SEQ_L * D_MODEL, s, 0.0005, 0.0);
    s = fill_range(m, O_WINX, D_MODEL * D_INNER, s, 0.00025, 0.0);
    s = fill_range(m, O_WINZ, D_MODEL * D_INNER, s, 0.00025, 0.0);
    s = fill_range(m, O_WCONV, D_INNER * D_CONV, s, 0.0003, 0.0);
    s = fill_range(m, O_BCONV, D_INNER, s, 0.0001, 0.0);
    s = fill_range(m, O_WDT1, D_INNER * DT_RANK, s, 0.0002, 0.0);
    s = fill_range(m, O_WDT2, DT_RANK * D_INNER, s, 0.0002, 0.0);
    s = fill_range(m, O_BDT, D_INNER, s, 0.0003, -1.2);
    s = fill_range(m, O_WB, D_INNER * D_STATE, s, 0.0002, 0.0);
    s = fill_range(m, O_WC, D_INNER * D_STATE, s, 0.0002, 0.0);
    s = fill_range(m, O_ALOG, D_INNER * D_STATE, s, 0.0004, 0.5);
    s = fill_range(m, O_DSKIP, D_INNER, s, 0.0002, 1.0);
    (void)fill_range(m, O_WOUT, D_INNER * D_MODEL, s, 0.00025, 0.0);
}

static void run_mamba_block(double *m) {
    /* Forward pass */
    matmul_fwd(m, O_U, O_WINX, O_X, SEQ_L, D_MODEL, D_INNER);
    matmul_fwd(m, O_U, O_WINZ, O_Z, SEQ_L, D_MODEL, D_INNER);
    conv1d_silu_fwd(m);
    matmul_fwd(m, O_XACT, O_WDT1, O_DTR, SEQ_L, D_INNER, DT_RANK);
    matmul_fwd(m, O_DTR, O_WDT2, O_DTPRE, SEQ_L, DT_RANK, D_INNER);
    dt_softplus_fwd(m);
    matmul_fwd(m, O_XACT, O_WB, O_BSSM, SEQ_L, D_INNER, D_STATE);
    matmul_fwd(m, O_XACT, O_WC, O_CSSM, SEQ_L, D_INNER, D_STATE);
    ssm_scan_fwd(m);
    gate_silu_fwd(m);
    matmul_fwd(m, O_YGATED, O_WOUT, O_YOUT, SEQ_L, D_INNER, D_MODEL);

    /* Backward pass */
    matmul_bwd_x(m, O_DYOUT, O_WOUT, O_DYG, SEQ_L, D_INNER, D_MODEL, 0);
    matmul_bwd_w(m, O_YGATED, O_DYOUT, O_DWOUT, SEQ_L, D_INNER, D_MODEL);
    gate_silu_bwd(m);
    ssm_scan_bwd(m);
    dt_bias_bwd(m);
    matmul_bwd_w(m, O_DTR, O_DDTPRE, O_DWDT2, SEQ_L, DT_RANK, D_INNER);
    matmul_bwd_x(m, O_DDTPRE, O_WDT2, O_DDTR, SEQ_L, DT_RANK, D_INNER, 0);
    matmul_bwd_w(m, O_XACT, O_DDTR, O_DWDT1, SEQ_L, D_INNER, DT_RANK);
    matmul_bwd_x(m, O_DDTR, O_WDT1, O_DXACT, SEQ_L, D_INNER, DT_RANK, 1);
    matmul_bwd_w(m, O_XACT, O_DBSSM, O_DWB, SEQ_L, D_INNER, D_STATE);
    matmul_bwd_x(m, O_DBSSM, O_WB, O_DXACT, SEQ_L, D_INNER, D_STATE, 1);
    matmul_bwd_w(m, O_XACT, O_DCSSM, O_DWC, SEQ_L, D_INNER, D_STATE);
    matmul_bwd_x(m, O_DCSSM, O_WC, O_DXACT, SEQ_L, D_INNER, D_STATE, 1);
    conv1d_silu_bwd(m);
    matmul_bwd_w(m, O_U, O_DX, O_DWINX, SEQ_L, D_MODEL, D_INNER);
    matmul_bwd_w(m, O_U, O_DZ, O_DWINZ, SEQ_L, D_MODEL, D_INNER);
    matmul_bwd_x(m, O_DX, O_WINX, O_DU, SEQ_L, D_MODEL, D_INNER, 0);
    matmul_bwd_x(m, O_DZ, O_WINZ, O_DU, SEQ_L, D_MODEL, D_INNER, 1);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000LL) {
            return def_val;
        }
        acc = acc * 10LL + (int64_t)(*p - '0');
    }
    return (acc > 0LL && acc <= 1000000LL) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int blocks = BLOCKS_PER_SCALE * scale;
    double *m = (double *)calloc((size_t)ARENA_SZ, sizeof(double));
    if (!m) {
        return 1;
    }

    double sum_y = 0.0;
    double sum_h = 0.0;
    double sum_du = 0.0;
    double sum_dw = 0.0;
    double sum_dconv = 0.0;
    double sum_dalog = 0.0;
    double sum_ddt = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int blk = 0; blk < blocks; blk++) {
        int64_t seed = 104729LL + (int64_t)blk * 7919LL;
        init_block(m, seed);
        run_mamba_block(m);

        int h_last_off = O_HHIST + (SEQ_L - 1) * (D_INNER * D_STATE);
        sum_y = sum_y + l2_norm(m, O_YOUT, SEQ_L * D_MODEL);
        sum_h = sum_h + l2_norm(m, h_last_off, D_INNER * D_STATE);
        sum_du = sum_du + l2_norm(m, O_DU, SEQ_L * D_MODEL);
        sum_dw = sum_dw + l2_norm(m, O_PGRAD, PGRAD_LEN);
        sum_dconv = sum_dconv + l2_norm(m, O_DWCONV, D_INNER * D_CONV + D_INNER);
        sum_dalog = sum_dalog + l2_norm(m, O_DALOG, D_INNER * D_STATE);
        sum_ddt = sum_ddt + l2_norm(m, O_DWDT1, D_INNER * DT_RANK + DT_RANK * D_INNER + D_INNER);

        h = fnv64_range(h, m, O_YOUT, SEQ_L * D_MODEL);
        h = fnv64_range(h, m, h_last_off, D_INNER * D_STATE);
        h = fnv64_range(h, m, O_DU, SEQ_L * D_MODEL);
        h = fnv64_range(h, m, O_PGRAD, PGRAD_LEN);
    }

    printf("neural_mamba_ssm_scan scale=%d blocks=%d L=%d D=%d E=%d N=%d K=%d R=%d\n",
           scale, blocks, SEQ_L, D_MODEL, D_INNER, D_STATE, D_CONV, DT_RANK);
    printf("norms y_e6=%lld h_e6=%lld du_e6=%lld dw_e6=%lld\n",
           (long long)round_i64(sum_y * 1.0e6),
           (long long)round_i64(sum_h * 1.0e6),
           (long long)round_i64(sum_du * 1.0e6),
           (long long)round_i64(sum_dw * 1.0e6));
    printf("grad_norms dconv_e6=%lld dalog_e6=%lld ddt_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(sum_dconv * 1.0e6),
           (long long)round_i64(sum_dalog * 1.0e6),
           (long long)round_i64(sum_ddt * 1.0e6),
           (unsigned long long)h);

    free(m);
    return 0;
}
