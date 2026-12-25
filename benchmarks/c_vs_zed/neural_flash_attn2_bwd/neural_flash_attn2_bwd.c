/* Tiled FlashAttention-2 Forward + Backward Pass Benchmark in f64 (C99 Reference).
 *
 * Workload: Causal tiled FlashAttention-2 (Dao 2023) forward pass with block-wise online
 *           log-sum-exp softmax (m_i, l_i -> L_i) and tiled backward recomputation of
 *           (dQ, dK, dV) without materializing the full N x N attention matrix.
 * Config:   N=192, D=64, Br=16, Bc=16, heads=4*scale, causal mask, deterministic LCG inputs.
 * Parity:   Bit-identical f64 parity with Pure-Zed (-ffp-contract=off, pure-arithmetic exp/ln).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    SEQ_N = 192,
    HEAD_D = 64,
    TILE_BR = 16,
    TILE_BC = 16,
    N_TR = SEQ_N / TILE_BR,
    N_TC = SEQ_N / TILE_BC,
    MAT_SZ = SEQ_N * HEAD_D,
    HEADS_PER_SCALE = 4,

    OFF_Q = 0,
    OFF_K = 12288,
    OFF_V = 24576,
    OFF_DO = 36864,
    OFF_O = 49152,
    OFF_DQ = 61440,
    OFF_DK = 73728,
    OFF_DV = 86016,
    OFF_L = 98304,
    OFF_DROW = 98496,
    OFF_SROW = 98688,
    OFF_PROW = 98704,
    OFF_MROW = 98720,
    OFF_LROW = 98736,
    OFF_PT = 98752,
    OFF_DST = 99008,
    ARENA_LEN = 99264
};

static const double NEG_INF = -1.0e30;
static const double INV_TOL = 1.0e-11;
static const double INV_SQRT_D = 0.125;
static const double SQRT_HALF = 0.7071067811865476;
static const double SQRT_TWO = 1.4142135623730951;
static const double LN_TWO = 0.6931471805599453;

typedef struct {
    int64_t tiles;
    int64_t ok;
    int64_t o_chk;
    int64_t dq_chk;
    int64_t dk_chk;
    int64_t dv_chk;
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

static void zero_range(double *m, int off, int len) {
    for (int i = 0; i < len; i++) {
        m[off + i] = 0.0;
    }
}

static int64_t fill_range(double *m, int off, int len, int64_t seed, double sc) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        m[off + i] = (double)((s % 2001LL) - 1000LL) * sc;
    }
    return s;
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
        return NEG_INF;
    }
    double m = x;
    int64_t e = 0;
    while (m >= SQRT_TWO) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < SQRT_HALF) {
        m = m * 2.0;
        e = e - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p1 = 1.0 / 15.0 + u2 * (1.0 / 17.0 + u2 * (1.0 / 19.0));
    double p2 = 1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * (1.0 / 13.0 + u2 * p1));
    double p = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * p2)));
    return 2.0 * u * p + (double)e * LN_TWO;
}

static double dot_row(const double *m, int a_off, int b_off) {
    double acc = 0.0;
    for (int d = 0; d < HEAD_D; d++) {
        acc = acc + m[a_off + d] * m[b_off + d];
    }
    return acc;
}

static double dot_mat(const double *m, int a_off, int b_off) {
    double acc = 0.0;
    for (int i = 0; i < MAT_SZ; i++) {
        acc = acc + m[a_off + i] * m[b_off + i];
    }
    return acc;
}

static int64_t fixed_checksum(const double *m, int off, int len) {
    int64_t acc = 0;
    for (int i = 0; i < len; i++) {
        int64_t q = round_i64(m[off + i] * 1.0e6);
        int64_t w = (int64_t)(((i * 3 + 1) % 11) - 5);
        acc = acc + q * w;
    }
    return acc;
}

static void init_head(double *m, int64_t seed) {
    int64_t s1 = fill_range(m, OFF_Q, MAT_SZ, seed, 0.0005);
    int64_t s2 = fill_range(m, OFF_K, MAT_SZ, s1, 0.0005);
    int64_t s3 = fill_range(m, OFF_V, MAT_SZ, s2, 0.0005);
    (void)fill_range(m, OFF_DO, MAT_SZ, s3, 0.0005);
}

static void flash_fwd_row(double *m, int qi, int r, int c0) {
    double m_prev = m[OFF_MROW + r];
    double rmax = m_prev;
    for (int c = 0; c < TILE_BC; c++) {
        int kj = c0 + c;
        double sv = (kj > qi)
            ? NEG_INF
            : dot_row(m, OFF_Q + qi * HEAD_D, OFF_K + kj * HEAD_D) * INV_SQRT_D;
        m[OFF_SROW + c] = sv;
        if (sv > rmax) {
            rmax = sv;
        }
    }
    double alpha = fast_exp(m_prev - rmax);
    double psum = 0.0;
    for (int c = 0; c < TILE_BC; c++) {
        int kj = c0 + c;
        double pv = (kj > qi) ? 0.0 : fast_exp(m[OFF_SROW + c] - rmax);
        m[OFF_PROW + c] = pv;
        psum = psum + pv;
    }
    int o_base = OFF_O + qi * HEAD_D;
    for (int d = 0; d < HEAD_D; d++) {
        double acc = m[o_base + d] * alpha;
        for (int c = 0; c < TILE_BC; c++) {
            acc = acc + m[OFF_PROW + c] * m[OFF_V + (c0 + c) * HEAD_D + d];
        }
        m[o_base + d] = acc;
    }
    m[OFF_MROW + r] = rmax;
    m[OFF_LROW + r] = m[OFF_LROW + r] * alpha + psum;
}

static int64_t flash_fwd(double *m) {
    int64_t tiles = 0;
    for (int ti = 0; ti < N_TR; ti++) {
        int r0 = ti * TILE_BR;
        zero_range(m, OFF_O + r0 * HEAD_D, TILE_BR * HEAD_D);
        for (int r = 0; r < TILE_BR; r++) {
            m[OFF_MROW + r] = NEG_INF;
            m[OFF_LROW + r] = 0.0;
        }
        for (int tj = 0; tj < N_TC; tj++) {
            int c0 = tj * TILE_BC;
            if (c0 >= r0 + TILE_BR) {
                continue;
            }
            for (int r = 0; r < TILE_BR; r++) {
                flash_fwd_row(m, r0 + r, r, c0);
            }
            tiles = tiles + 1;
        }
        for (int r = 0; r < TILE_BR; r++) {
            int qi = r0 + r;
            double li = m[OFF_LROW + r];
            double inv_l = 1.0 / li;
            m[OFF_L + qi] = m[OFF_MROW + r] + fast_ln(li);
            int o_base = OFF_O + qi * HEAD_D;
            for (int d = 0; d < HEAD_D; d++) {
                m[o_base + d] = m[o_base + d] * inv_l;
            }
        }
    }
    return tiles;
}

static void flash_bwd_tile(double *m, int r0, int c0) {
    for (int r = 0; r < TILE_BR; r++) {
        int qi = r0 + r;
        double l_qi = m[OFF_L + qi];
        double d_qi = m[OFF_DROW + qi];
        for (int c = 0; c < TILE_BC; c++) {
            int kj = c0 + c;
            int idx = r * TILE_BC + c;
            if (kj > qi) {
                m[OFF_PT + idx] = 0.0;
                m[OFF_DST + idx] = 0.0;
            } else {
                double s_ij = dot_row(m, OFF_Q + qi * HEAD_D, OFF_K + kj * HEAD_D) * INV_SQRT_D;
                double p_ij = fast_exp(s_ij - l_qi);
                double dp_ij = dot_row(m, OFF_DO + qi * HEAD_D, OFF_V + kj * HEAD_D);
                m[OFF_PT + idx] = p_ij;
                m[OFF_DST + idx] = p_ij * (dp_ij - d_qi) * INV_SQRT_D;
            }
        }
    }
    for (int c = 0; c < TILE_BC; c++) {
        int kj_off = (c0 + c) * HEAD_D;
        for (int d = 0; d < HEAD_D; d++) {
            double dv_acc = m[OFF_DV + kj_off + d];
            double dk_acc = m[OFF_DK + kj_off + d];
            for (int r = 0; r < TILE_BR; r++) {
                int idx = r * TILE_BC + c;
                int qi_off = (r0 + r) * HEAD_D + d;
                dv_acc = dv_acc + m[OFF_PT + idx] * m[OFF_DO + qi_off];
                dk_acc = dk_acc + m[OFF_DST + idx] * m[OFF_Q + qi_off];
            }
            m[OFF_DV + kj_off + d] = dv_acc;
            m[OFF_DK + kj_off + d] = dk_acc;
        }
    }
    for (int r = 0; r < TILE_BR; r++) {
        int qi_off = (r0 + r) * HEAD_D;
        for (int d = 0; d < HEAD_D; d++) {
            double dq_acc = m[OFF_DQ + qi_off + d];
            for (int c = 0; c < TILE_BC; c++) {
                dq_acc = dq_acc + m[OFF_DST + r * TILE_BC + c] * m[OFF_K + (c0 + c) * HEAD_D + d];
            }
            m[OFF_DQ + qi_off + d] = dq_acc;
        }
    }
}

static int64_t flash_bwd(double *m) {
    for (int i = 0; i < SEQ_N; i++) {
        m[OFF_DROW + i] = dot_row(m, OFF_DO + i * HEAD_D, OFF_O + i * HEAD_D);
    }
    zero_range(m, OFF_DQ, MAT_SZ);
    zero_range(m, OFF_DK, MAT_SZ);
    zero_range(m, OFF_DV, MAT_SZ);
    int64_t tiles = 0;
    for (int tj = 0; tj < N_TC; tj++) {
        int c0 = tj * TILE_BC;
        for (int ti = 0; ti < N_TR; ti++) {
            int r0 = ti * TILE_BR;
            if (r0 + TILE_BR <= c0) {
                continue;
            }
            flash_bwd_tile(m, r0, c0);
            tiles = tiles + 1;
        }
    }
    return tiles;
}

static void run_head(double *m, Stats *st, int hd) {
    init_head(m, 1315423LL + (int64_t)hd * 104729LL);
    int64_t ft = flash_fwd(m);
    int64_t bt = flash_bwd(m);
    double eqk = fabs_d(dot_mat(m, OFF_Q, OFF_DQ) - dot_mat(m, OFF_K, OFF_DK));
    double eov = fabs_d(dot_mat(m, OFF_O, OFF_DO) - dot_mat(m, OFF_V, OFF_DV));
    if (eqk < INV_TOL && eov < INV_TOL) {
        st->ok = st->ok + 1;
    }
    st->tiles = st->tiles + ft + bt;
    st->o_chk = st->o_chk + fixed_checksum(m, OFF_O, MAT_SZ);
    st->dq_chk = st->dq_chk + fixed_checksum(m, OFF_DQ, MAT_SZ);
    st->dk_chk = st->dk_chk + fixed_checksum(m, OFF_DK, MAT_SZ);
    st->dv_chk = st->dv_chk + fixed_checksum(m, OFF_DV, MAT_SZ);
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
    int heads = HEADS_PER_SCALE * scale;
    double *arena = (double *)calloc((size_t)ARENA_LEN, sizeof(double));
    if (!arena) {
        return 1;
    }
    Stats st = {0, 0, 0, 0, 0, 0};
    for (int hd = 0; hd < heads; hd++) {
        run_head(arena, &st, hd);
    }
    printf("neural_flash_attn2_bwd scale=%d heads=%d N=%d D=%d Br=%d Bc=%d tiles=%lld ok=%lld/%d "
           "o_chk=%lld dq_chk=%lld dk_chk=%lld dv_chk=%lld\n",
           scale, heads, SEQ_N, HEAD_D, TILE_BR, TILE_BC,
           (long long)st.tiles, (long long)st.ok, heads,
           (long long)st.o_chk, (long long)st.dq_chk,
           (long long)st.dk_chk, (long long)st.dv_chk);
    free(arena);
    return 0;
}
