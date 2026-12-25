/* Tiled FlashAttention-2 Forward + Backward Benchmark over f64 Q/K/V Tiles (C99 Reference).
 *
 * Workload: Blocked Q/K/V FlashAttention-2 (Dao 2023) forward pass with online numerically-stable
 *           log-sum-exp softmax (O, L) and tiled recompute backward pass (dQ, dK, dV) across
 *           alternating non-causal and causal heads with exact bilinear gradient invariant checks.
 * Config:   N=128, D=64, Br=16, Bc=16, heads=4*scale, deterministic LCG inputs.
 * Parity:   Bit-identical f64 parity with Pure-Zed (-ffp-contract=off, pure-arithmetic exp/ln).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    SEQ_N = 128,
    HEAD_D = 64,
    TILE_BR = 16,
    TILE_BC = 16,
    N_TR = SEQ_N / TILE_BR,
    N_TC = SEQ_N / TILE_BC,
    MAT_SZ = SEQ_N * HEAD_D,
    TILE_SZ = TILE_BR * TILE_BC,
    HEADS_PER_SCALE = 4,

    OFF_Q = 0,
    OFF_K = 8192,
    OFF_V = 16384,
    OFF_DO = 24576,
    OFF_O = 32768,
    OFF_DQ = 40960,
    OFF_DK = 49152,
    OFF_DV = 57344,
    OFF_L = 65536,
    OFF_DROW = 65664,
    OFF_SROW = 65792,
    OFF_PROW = 65808,
    OFF_MROW = 65824,
    OFF_LROW = 65840,
    OFF_PT = 65856,
    OFF_DST = 66112,
    ARENA_LEN = 66368
};

static const double NEG_INF = -1.0e30;
static const double INV_TOL = 1.0e-11;
static const double SQRT_HALF = 0.7071067811865476;
static const double SQRT_TWO = 1.4142135623730951;
static const double LN_TWO = 0.6931471805599453;

typedef struct {
    int64_t tiles;
    int64_t ok;
    double err_qk;
    double err_ov;
    double sno;
    double snl;
    double sndq;
    double sndk;
    double sndv;
    uint32_t hh;
    uint32_t hl;
} Stats;

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static double fmax_d(double a, double b) {
    return (a > b) ? a : b;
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

static void fnv64_i64(uint32_t *hi, uint32_t *lo, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint32_t h = *hi;
    uint32_t l = *lo;
    for (int k = 0; k < 8; k++) {
        uint64_t x = (uint64_t)(l ^ (uint32_t)((uv >> (k * 8)) & 255ULL));
        uint64_t p = x * 435ULL;
        uint64_t nhi = ((uint64_t)h * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & 4294967295ULL;
        h = (uint32_t)nhi;
        l = (uint32_t)(p & 4294967295ULL);
    }
    *hi = h;
    *lo = l;
}

static void fnv64_range(uint32_t *hi, uint32_t *lo, const double *m, int off, int len) {
    for (int i = 0; i < len; i++) {
        fnv64_i64(hi, lo, round_i64(m[off + i] * 1.0e6));
    }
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

static double l2_norm(const double *m, int off, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        double v = m[off + i];
        acc = acc + v * v;
    }
    return sqrt(acc);
}

static void init_head(double *m, int64_t seed) {
    int64_t s1 = fill_range(m, OFF_Q, MAT_SZ, seed, 0.0005);
    int64_t s2 = fill_range(m, OFF_K, MAT_SZ, s1, 0.0005);
    int64_t s3 = fill_range(m, OFF_V, MAT_SZ, s2, 0.0005);
    (void)fill_range(m, OFF_DO, MAT_SZ, s3, 0.0005);
}

static void flash_fwd_row(double *m, int qi, int r, int c0, double inv_sd, int causal) {
    double m_prev = m[OFF_MROW + r];
    double rmax = m_prev;
    for (int c = 0; c < TILE_BC; c++) {
        int kj = c0 + c;
        double sv = (causal && kj > qi)
            ? NEG_INF
            : dot_row(m, OFF_Q + qi * HEAD_D, OFF_K + kj * HEAD_D) * inv_sd;
        m[OFF_SROW + c] = sv;
        if (sv > rmax) {
            rmax = sv;
        }
    }
    double alpha = fast_exp(m_prev - rmax);
    double psum = 0.0;
    for (int c = 0; c < TILE_BC; c++) {
        int kj = c0 + c;
        double pv = (causal && kj > qi) ? 0.0 : fast_exp(m[OFF_SROW + c] - rmax);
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

static int64_t flash_fwd(double *m, double inv_sd, int causal) {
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
            if (causal && c0 >= r0 + TILE_BR) {
                continue;
            }
            for (int r = 0; r < TILE_BR; r++) {
                flash_fwd_row(m, r0 + r, r, c0, inv_sd, causal);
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

static void flash_bwd_tile(double *m, int r0, int c0, double inv_sd, int causal) {
    for (int r = 0; r < TILE_BR; r++) {
        int qi = r0 + r;
        double l_qi = m[OFF_L + qi];
        double d_qi = m[OFF_DROW + qi];
        for (int c = 0; c < TILE_BC; c++) {
            int kj = c0 + c;
            int idx = r * TILE_BC + c;
            if (causal && kj > qi) {
                m[OFF_PT + idx] = 0.0;
                m[OFF_DST + idx] = 0.0;
            } else {
                double s_ij = dot_row(m, OFF_Q + qi * HEAD_D, OFF_K + kj * HEAD_D) * inv_sd;
                double p_ij = fast_exp(s_ij - l_qi);
                double dp_ij = dot_row(m, OFF_DO + qi * HEAD_D, OFF_V + kj * HEAD_D);
                m[OFF_PT + idx] = p_ij;
                m[OFF_DST + idx] = p_ij * (dp_ij - d_qi) * inv_sd;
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

static int64_t flash_bwd(double *m, double inv_sd, int causal) {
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
            if (causal && r0 + TILE_BR <= c0) {
                continue;
            }
            flash_bwd_tile(m, r0, c0, inv_sd, causal);
            tiles = tiles + 1;
        }
    }
    return tiles;
}

static void run_head(double *m, Stats *st, int hd, double inv_sd) {
    int causal = (hd & 1) != 0;
    init_head(m, 104729LL + (int64_t)hd * 7919LL);
    int64_t ft = flash_fwd(m, inv_sd, causal);
    int64_t bt = flash_bwd(m, inv_sd, causal);

    double eqk = fabs_d(dot_mat(m, OFF_Q, OFF_DQ) - dot_mat(m, OFF_K, OFF_DK));
    double eov = fabs_d(dot_mat(m, OFF_O, OFF_DO) - dot_mat(m, OFF_V, OFF_DV));
    if (eqk < INV_TOL && eov < INV_TOL) {
        st->ok = st->ok + 1;
    }
    st->tiles = st->tiles + ft + bt;
    st->err_qk = fmax_d(st->err_qk, eqk);
    st->err_ov = fmax_d(st->err_ov, eov);

    fnv64_range(&st->hh, &st->hl, m, OFF_O, MAT_SZ);
    fnv64_range(&st->hh, &st->hl, m, OFF_L, SEQ_N);
    fnv64_range(&st->hh, &st->hl, m, OFF_DQ, MAT_SZ);
    fnv64_range(&st->hh, &st->hl, m, OFF_DK, MAT_SZ);
    fnv64_range(&st->hh, &st->hl, m, OFF_DV, MAT_SZ);

    st->sno = st->sno + l2_norm(m, OFF_O, MAT_SZ);
    st->snl = st->snl + l2_norm(m, OFF_L, SEQ_N);
    st->sndq = st->sndq + l2_norm(m, OFF_DQ, MAT_SZ);
    st->sndk = st->sndk + l2_norm(m, OFF_DK, MAT_SZ);
    st->sndv = st->sndv + l2_norm(m, OFF_DV, MAT_SZ);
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
    double inv_sd = 1.0 / sqrt((double)HEAD_D);
    double *arena = (double *)calloc((size_t)ARENA_LEN, sizeof(double));
    if (!arena) {
        return 1;
    }
    Stats st = {0, 0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 3421674724U, 2216829733U};
    for (int hd = 0; hd < heads; hd++) {
        run_head(arena, &st, hd, inv_sd);
    }
    printf("neural_flash_attn_tiled_f64 scale=%d heads=%d N=%d D=%d Br=%d Bc=%d tiles=%lld\n",
           scale, heads, SEQ_N, HEAD_D, TILE_BR, TILE_BC, (long long)st.tiles);
    printf("invariants heads_ok=%lld/%d max_err_qk_e15=%lld max_err_ov_e15=%lld\n",
           (long long)st.ok, heads,
           (long long)round_i64(st.err_qk * 1.0e15),
           (long long)round_i64(st.err_ov * 1.0e15));
    printf("norms o_e6=%lld l_e6=%lld dq_e6=%lld dk_e6=%lld dv_e6=%lld fnv64=%08x%08x\n",
           (long long)round_i64(st.sno * 1.0e6),
           (long long)round_i64(st.snl * 1.0e6),
           (long long)round_i64(st.sndq * 1.0e6),
           (long long)round_i64(st.sndk * 1.0e6),
           (long long)round_i64(st.sndv * 1.0e6),
           st.hh, st.hl);
    free(arena);
    return 0;
}
