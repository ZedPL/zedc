/* Tiled Online-Softmax FlashAttention Forward Pass Benchmark (C99).
 *
 * Implements outer-Q / inner-KV L1-friendly block tiling (seq=128, dim=64,
 * tile=16) with exact online safe softmax rescaling, deferred output
 * normalization, LogSumExp epilogue, multi-layer residual mixing, unfused
 * two-pass reference probe verification, and bit-exact IEEE-754 FNV-1a
 * output checksums matching Pure Zed byte-for-byte.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    DEFAULT_SCALE = 1,
    MIN_SCALE = 1,
    MAX_SCALE = 16,
    N_HEADS = 8,
    SEQ_LEN = 128,
    HEAD_DIM = 64,
    TILE = 16,
    N_TILES = 8,
    HEAD_ELEMS = 8192,
    TENSOR_ELEMS = 65536,
    LSE_ELEMS = 1024,
    LAYERS_PER_SCALE = 4,
    WS_S = 0,
    WS_O = 256,
    WS_M = 1280,
    WS_L = 1296,
    WS_LEN = 1312
};

static const double INV_SQRT_D = 0.125;
static const double NEG_INF = -1.0e30;
static const double LN2_VAL = 0.69314718055994530942;
static const double SQRT2_VAL = 1.41421356237309504880;
static const double SQRT_HALF_VAL = 0.70710678118654752440;
static const uint32_t FNV_INIT_HI = 3421674724U;
static const uint32_t FNV_INIT_LO = 2216829733U;
static const int64_t INIT_SEED = 20260951LL;

typedef struct {
    int64_t tiles_computed;
    double sum_o_sq;
    double sum_lse;
    double max_probe_err;
    uint32_t hh;
    uint32_t hl;
} Stats;

static double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0)
               - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
                + r * (1.0 / 3628800.0
                       + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0
                + r * (1.0 / 720.0
                       + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0
               + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : (0 - k);
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc = acc * base;
        }
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static double fast_ln(double x) {
    if (x <= 0.0) {
        return NEG_INF;
    }
    double m = x;
    int64_t k = 0;
    while (m >= SQRT2_VAL) {
        m = m * 0.5;
        k = k + 1;
    }
    while (m < SQRT_HALF_VAL) {
        m = m * 2.0;
        k = k - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double tail = 1.0 / 13.0 + u2 * (1.0 / 15.0 + u2 * (1.0 / 17.0));
    double t1 = 1.0 / 7.0 + u2 * (1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * tail));
    double poly = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * t1));
    return 2.0 * u * poly + (double)k * LN2_VAL;
}

static void fnv64_mix(uint32_t *hi_p, uint32_t *lo_p, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(*lo_p) ^ (uint64_t)wlo;
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((((uint64_t)(*hi_p) ^ (uint64_t)whi) * 435ULL)
                    + ((xlo & 16777215ULL) * 256ULL) + (plo >> 32)) & 4294967295ULL;
    *hi_p = (uint32_t)nhi;
    *lo_p = (uint32_t)(plo & 4294967295ULL);
}

static void fnv64_range(uint32_t *hi_p, uint32_t *lo_p, const double *a, int len) {
    for (int i = 0; i < len; ++i) {
        double x = a[i];
        uint64_t bits = 0ULL;
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(uint64_t));
        }
        fnv64_mix(hi_p, lo_p, (uint32_t)(bits >> 32), (uint32_t)(bits & 4294967295ULL));
    }
}

static double *alloc_zeros(size_t n) {
    double *p = (double *)calloc(n, sizeof(double));
    if (!p) {
        exit(1);
    }
    return p;
}

static void init_qkv(double *q, double *k, double *v) {
    int64_t s = INIT_SEED;
    for (int h = 0; h < N_HEADS; ++h) {
        double h_bias = 0.02 * (double)(h - 3);
        int h_off = h * HEAD_ELEMS;
        for (int t = 0; t < SEQ_LEN; ++t) {
            double pos_mod = 0.001 * (double)((t & 15) - 7);
            int row_off = h_off + t * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; ++d) {
                int64_t s1 = lcg_next(s);
                double qv = (double)((s1 % 2001LL) - 1000LL) * 0.0005 + h_bias + pos_mod;
                int64_t s2 = lcg_next(s1);
                double kv = (double)((s2 % 2001LL) - 1000LL) * 0.0005 - h_bias + pos_mod;
                int64_t s3 = lcg_next(s2);
                double vv = (double)((s3 % 2001LL) - 1000LL) * 0.0005;
                int idx = row_off + d;
                q[idx] = qv;
                k[idx] = kv;
                v[idx] = vv;
                s = s3;
            }
        }
    }
}

static void tile_qk_scores(
    const double *q,
    const double *k,
    double *ws,
    int h_off,
    int q_start,
    int k_start
) {
    for (int qi = 0; qi < TILE; ++qi) {
        int q_row = h_off + (q_start + qi) * HEAD_DIM;
        int s_row = WS_S + qi * TILE;
        for (int kj = 0; kj < TILE; ++kj) {
            int k_row = h_off + (k_start + kj) * HEAD_DIM;
            double acc = 0.0;
            for (int d = 0; d < HEAD_DIM; ++d) {
                acc = acc + q[q_row + d] * k[k_row + d];
            }
            ws[s_row + kj] = acc * INV_SQRT_D;
        }
    }
}

static void tile_online_softmax(double *ws) {
    for (int qi = 0; qi < TILE; ++qi) {
        int s_row = WS_S + qi * TILE;
        double m_blk = NEG_INF;
        for (int kj = 0; kj < TILE; ++kj) {
            double sv = ws[s_row + kj];
            if (sv > m_blk) {
                m_blk = sv;
            }
        }
        double m_prev = ws[WS_M + qi];
        double m_new = m_prev > m_blk ? m_prev : m_blk;
        double alpha = fast_exp(m_prev - m_new);
        double l_blk = 0.0;
        for (int kj = 0; kj < TILE; ++kj) {
            double pv = fast_exp(ws[s_row + kj] - m_new);
            ws[s_row + kj] = pv;
            l_blk = l_blk + pv;
        }
        ws[WS_M + qi] = m_new;
        ws[WS_L + qi] = ws[WS_L + qi] * alpha + l_blk;
        int o_row = WS_O + qi * HEAD_DIM;
        for (int d = 0; d < HEAD_DIM; ++d) {
            ws[o_row + d] = ws[o_row + d] * alpha;
        }
    }
}

static void tile_pv_accum(
    const double *v,
    double *ws,
    int h_off,
    int k_start
) {
    for (int qi = 0; qi < TILE; ++qi) {
        int s_row = WS_S + qi * TILE;
        int o_row = WS_O + qi * HEAD_DIM;
        for (int kj = 0; kj < TILE; ++kj) {
            double p_val = ws[s_row + kj];
            int v_row = h_off + (k_start + kj) * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; ++d) {
                ws[o_row + d] = ws[o_row + d] + p_val * v[v_row + d];
            }
        }
    }
}

static int64_t flash_attn_q_tile(
    const double *q,
    const double *k,
    const double *v,
    double *out,
    double *lse,
    double *ws,
    int h,
    int tr
) {
    int h_off = h * HEAD_ELEMS;
    int q_start = tr * TILE;
    for (int i = 0; i < TILE * HEAD_DIM; ++i) {
        ws[WS_O + i] = 0.0;
    }
    for (int qi = 0; qi < TILE; ++qi) {
        ws[WS_M + qi] = NEG_INF;
        ws[WS_L + qi] = 0.0;
    }
    int64_t comp = 0;
    for (int tc = 0; tc < N_TILES; ++tc) {
        int k_start = tc * TILE;
        tile_qk_scores(q, k, ws, h_off, q_start, k_start);
        tile_online_softmax(ws);
        tile_pv_accum(v, ws, h_off, k_start);
        comp = comp + 1;
    }
    for (int qi = 0; qi < TILE; ++qi) {
        int q_pos = q_start + qi;
        double l_val = ws[WS_L + qi];
        double inv_l = 1.0 / l_val;
        int o_src = WS_O + qi * HEAD_DIM;
        int o_dst = h_off + q_pos * HEAD_DIM;
        for (int d = 0; d < HEAD_DIM; ++d) {
            out[o_dst + d] = ws[o_src + d] * inv_l;
        }
        lse[h * SEQ_LEN + q_pos] = ws[WS_M + qi] + fast_ln(l_val);
    }
    return comp;
}

static double verify_probe_row(
    const double *q,
    const double *k,
    const double *v,
    const double *out,
    const double *lse,
    int h,
    int q_pos
) {
    double sc[SEQ_LEN];
    int h_off = h * HEAD_ELEMS;
    int q_row = h_off + q_pos * HEAD_DIM;
    double mx = NEG_INF;
    for (int j = 0; j < SEQ_LEN; ++j) {
        int k_row = h_off + j * HEAD_DIM;
        double dot = 0.0;
        for (int d = 0; d < HEAD_DIM; ++d) {
            dot = dot + q[q_row + d] * k[k_row + d];
        }
        double s = dot * INV_SQRT_D;
        sc[j] = s;
        if (s > mx) {
            mx = s;
        }
    }
    double l_ref = 0.0;
    for (int j = 0; j < SEQ_LEN; ++j) {
        double e = fast_exp(sc[j] - mx);
        sc[j] = e;
        l_ref = l_ref + e;
    }
    double inv_l = 1.0 / l_ref;
    double max_err = fabs_d(lse[h * SEQ_LEN + q_pos] - (mx + fast_ln(l_ref)));
    int o_row = h_off + q_pos * HEAD_DIM;
    for (int d = 0; d < HEAD_DIM; ++d) {
        double acc = 0.0;
        for (int j = 0; j < SEQ_LEN; ++j) {
            acc = acc + sc[j] * v[h_off + j * HEAD_DIM + d];
        }
        double err = fabs_d(out[o_row + d] - acc * inv_l);
        if (err > max_err) {
            max_err = err;
        }
    }
    return max_err;
}

static void residual_mix(double *q, double *k, double *v, const double *out) {
    for (int i = 0; i < TENSOR_ELEMS; ++i) {
        double oi = out[i];
        q[i] = 0.75 * q[i] + 0.25 * oi;
        k[i] = 0.875 * k[i] + 0.125 * oi;
        v[i] = 0.875 * v[i] - 0.125 * oi;
    }
}

static int parse_scale(int argc, char **argv) {
    if (argc < 2) {
        return DEFAULT_SCALE;
    }
    const char *s = argv[1];
    int64_t acc = 0;
    if (s[0] == '\0') {
        return DEFAULT_SCALE;
    }
    for (int i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9' || acc > MAX_SCALE) {
            return DEFAULT_SCALE;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    if (acc < MIN_SCALE || acc > MAX_SCALE) {
        return DEFAULT_SCALE;
    }
    return (int)acc;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int n_layers = LAYERS_PER_SCALE * scale;
    double *q = alloc_zeros(TENSOR_ELEMS);
    double *k = alloc_zeros(TENSOR_ELEMS);
    double *v = alloc_zeros(TENSOR_ELEMS);
    double *out = alloc_zeros(TENSOR_ELEMS);
    double *lse = alloc_zeros(LSE_ELEMS);
    double *ws = alloc_zeros(WS_LEN);
    init_qkv(q, k, v);

    Stats st = {0, 0.0, 0.0, 0.0, FNV_INIT_HI, FNV_INIT_LO};
    for (int layer = 0; layer < n_layers; ++layer) {
        for (int h = 0; h < N_HEADS; ++h) {
            for (int tr = 0; tr < N_TILES; ++tr) {
                st.tiles_computed += flash_attn_q_tile(q, k, v, out, lse, ws, h, tr);
            }
            int probe_pos = (layer * 31 + h * 17 + 7) % SEQ_LEN;
            double perr = verify_probe_row(q, k, v, out, lse, h, probe_pos);
            if (perr > st.max_probe_err) {
                st.max_probe_err = perr;
            }
        }
        double o_sq = 0.0;
        for (int i = 0; i < TENSOR_ELEMS; ++i) {
            double oi = out[i];
            o_sq = o_sq + oi * oi;
        }
        double lse_sum = 0.0;
        for (int i = 0; i < LSE_ELEMS; ++i) {
            lse_sum = lse_sum + lse[i];
        }
        st.sum_o_sq = st.sum_o_sq + o_sq;
        st.sum_lse = st.sum_lse + lse_sum;
        fnv64_range(&st.hh, &st.hl, out, TENSOR_ELEMS);
        fnv64_range(&st.hh, &st.hl, lse, LSE_ELEMS);
        if (layer + 1 < n_layers) {
            residual_mix(q, k, v, out);
        }
    }

    printf(
        "ml_flash_attention_tile scale=%d layers=%d heads=%d seq=%d dim=%d tile=%d tiles=%lld\n"
        "stats o_sq_e6=%lld lse_sum_e6=%lld probe_err_e15=%lld fnv64=%08x%08x\n",
        scale,
        n_layers,
        N_HEADS,
        SEQ_LEN,
        HEAD_DIM,
        TILE,
        (long long)st.tiles_computed,
        (long long)round_i64(st.sum_o_sq * 1.0e6),
        (long long)round_i64(st.sum_lse * 1.0e6),
        (long long)round_i64(st.max_probe_err * 1.0e15),
        st.hh,
        st.hl
    );

    free(ws);
    free(lse);
    free(out);
    free(v);
    free(k);
    free(q);
    return 0;
}
