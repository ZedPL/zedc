/* Exact Online-Softmax Tiled FlashAttention Forward Pass Benchmark (C99).
 *
 * Implements outer-Q / inner-KV L1-friendly block tiling (BR=16, BC=16, D=64)
 * with exact online max/sum softmax rescaling, deferred output normalization,
 * LogSumExp epilogue, multi-layer residual feedback, and unfused two-pass
 * reference probe verification (bit-exact IEEE-754 f64 parity with Zed).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    DEFAULT_SCALE = 1,
    MIN_SCALE = 1,
    MAX_SCALE = 8,
    N_HEADS = 4,
    SEQ_LEN = 192,
    HEAD_DIM = 64,
    BR = 16,
    BC = 16,
    N_Q_TILES = 12,
    N_KV_TILES = 12,
    HEAD_ELEMS = 12288,
    TENSOR_ELEMS = 49152,
    LSE_ELEMS = 768,
    LAYERS_PER_SCALE = 2,
    S_TILE_ELEMS = 256,
    O_TILE_ELEMS = 1024
};

static const double INV_SQRT_D = 0.125;
static const double NEG_INF = -1.0e30;
static const double LN2_VAL = 0.69314718055994530942;
static const double SQRT2_VAL = 1.41421356237309504880;
static const double SQRT_HALF_VAL = 0.70710678118654752440;

typedef struct {
    int64_t tiles_computed;
    double sum_o_sq;
    double sum_lse;
    double max_probe_err;
    double max_lse_err;
    uint32_t hi;
    uint32_t lo;
} Stats;

static double dabs(double x) {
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

static void fnv_fold_i64(uint32_t *hi_p, uint32_t *lo_p, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint32_t hi = *hi_p;
    uint32_t lo = *lo_p;
    for (int k = 0; k < 8; ++k) {
        uint64_t b = (uv >> (k * 8)) & 255ULL;
        uint64_t xlo = (uint64_t)lo ^ b;
        uint64_t plo = xlo * 435ULL;
        uint64_t nhi = ((uint64_t)hi * 435ULL + (plo >> 32)
                        + ((xlo & 16777215ULL) * 256ULL)) & 4294967295ULL;
        uint64_t nlo = plo & 4294967295ULL;
        hi = (uint32_t)nhi;
        lo = (uint32_t)nlo;
    }
    *hi_p = hi;
    *lo_p = lo;
}

static void fmt_fixed6(char *buf, size_t n, double v) {
    int64_t q = round_i64(v * 1000000.0);
    if (q == 0) {
        snprintf(buf, n, "0.000000");
        return;
    }
    int neg = q < 0 ? 1 : 0;
    int64_t aq = neg ? (0 - q) : q;
    int64_t ip = aq / 1000000LL;
    int64_t fp = aq % 1000000LL;
    if (neg) {
        snprintf(buf, n, "-%lld.%06lld", (long long)ip, (long long)fp);
    } else {
        snprintf(buf, n, "%lld.%06lld", (long long)ip, (long long)fp);
    }
}

static void fmt_fixed9(char *buf, size_t n, double v) {
    int64_t q = round_i64(v * 1000000000.0);
    if (q == 0) {
        snprintf(buf, n, "0.000000000");
        return;
    }
    int neg = q < 0 ? 1 : 0;
    int64_t aq = neg ? (0 - q) : q;
    int64_t ip = aq / 1000000000LL;
    int64_t fp = aq % 1000000000LL;
    if (neg) {
        snprintf(buf, n, "-%lld.%09lld", (long long)ip, (long long)fp);
    } else {
        snprintf(buf, n, "%lld.%09lld", (long long)ip, (long long)fp);
    }
}

static double *alloc_zeros(size_t n) {
    double *p = (double *)calloc(n, sizeof(double));
    if (!p) {
        exit(1);
    }
    return p;
}

static void init_tensor(double *dst, int64_t seed0, double amp) {
    int64_t s = seed0;
    for (int i = 0; i < TENSOR_ELEMS; ++i) {
        s = lcg_next(s);
        int64_t bucket = (s >> 15) & 65535LL;
        double u = ((double)bucket / 32768.0) - 1.0;
        dst[i] = u * amp;
    }
}

static void flash_attn_forward_layer(
    const double *q,
    const double *k,
    const double *v,
    double *out,
    double *lse,
    int64_t *tiles_computed
) {
    double s_tile[S_TILE_ELEMS];
    double o_tile[O_TILE_ELEMS];
    double m_tile[BR];
    double l_tile[BR];

    for (int h = 0; h < N_HEADS; ++h) {
        int h_base = h * HEAD_ELEMS;
        int lse_base = h * SEQ_LEN;

        for (int qi = 0; qi < N_Q_TILES; ++qi) {
            int r0 = qi * BR;
            for (int r = 0; r < BR; ++r) {
                m_tile[r] = NEG_INF;
                l_tile[r] = 0.0;
                int ro = r * HEAD_DIM;
                for (int d = 0; d < HEAD_DIM; ++d) {
                    o_tile[ro + d] = 0.0;
                }
            }

            for (int kj = 0; kj < N_KV_TILES; ++kj) {
                int c0 = kj * BC;
                *tiles_computed += 1;

                /* Step A: S_tile = Q_tile * K_tile^T * inv_sqrt_d */
                for (int r = 0; r < BR; ++r) {
                    int q_row = h_base + (r0 + r) * HEAD_DIM;
                    int s_row = r * BC;
                    for (int c = 0; c < BC; ++c) {
                        int k_row = h_base + (c0 + c) * HEAD_DIM;
                        double dot = 0.0;
                        for (int d = 0; d < HEAD_DIM; ++d) {
                            dot = dot + q[q_row + d] * k[k_row + d];
                        }
                        s_tile[s_row + c] = dot * INV_SQRT_D;
                    }
                }

                /* Step B + C: Online max/sum rescaling + P_tile * V_tile */
                for (int r = 0; r < BR; ++r) {
                    int s_row = r * BC;
                    double m_blk = s_tile[s_row];
                    for (int c = 1; c < BC; ++c) {
                        double sv = s_tile[s_row + c];
                        if (sv > m_blk) {
                            m_blk = sv;
                        }
                    }
                    double m_old = m_tile[r];
                    double m_new = m_blk > m_old ? m_blk : m_old;
                    double alpha = kj == 0 ? 0.0 : fast_exp(m_old - m_new);

                    double row_sum = 0.0;
                    for (int c = 0; c < BC; ++c) {
                        double p = fast_exp(s_tile[s_row + c] - m_new);
                        s_tile[s_row + c] = p;
                        row_sum = row_sum + p;
                    }
                    l_tile[r] = l_tile[r] * alpha + row_sum;
                    m_tile[r] = m_new;

                    int o_row = r * HEAD_DIM;
                    for (int d = 0; d < HEAD_DIM; ++d) {
                        double acc = o_tile[o_row + d] * alpha;
                        for (int c = 0; c < BC; ++c) {
                            int v_idx = h_base + (c0 + c) * HEAD_DIM + d;
                            acc = acc + s_tile[s_row + c] * v[v_idx];
                        }
                        o_tile[o_row + d] = acc;
                    }
                }
            }

            /* Step D: Deferred epilogue normalization + LogSumExp */
            for (int r = 0; r < BR; ++r) {
                double inv_l = 1.0 / l_tile[r];
                lse[lse_base + r0 + r] = m_tile[r] + fast_ln(l_tile[r]);
                int o_row = r * HEAD_DIM;
                int out_row = h_base + (r0 + r) * HEAD_DIM;
                for (int d = 0; d < HEAD_DIM; ++d) {
                    out[out_row + d] = o_tile[o_row + d] * inv_l;
                }
            }
        }
    }
}

static void verify_probe_row(
    const double *q,
    const double *k,
    const double *v,
    const double *out,
    const double *lse,
    int h,
    int row,
    double *max_o_err,
    double *max_lse_err
) {
    double scores[SEQ_LEN];
    int h_base = h * HEAD_ELEMS;
    int q_row = h_base + row * HEAD_DIM;

    double m_ref = NEG_INF;
    for (int c = 0; c < SEQ_LEN; ++c) {
        int k_row = h_base + c * HEAD_DIM;
        double dot = 0.0;
        for (int d = 0; d < HEAD_DIM; ++d) {
            dot = dot + q[q_row + d] * k[k_row + d];
        }
        double sc = dot * INV_SQRT_D;
        scores[c] = sc;
        if (sc > m_ref) {
            m_ref = sc;
        }
    }

    double l_ref = 0.0;
    for (int c = 0; c < SEQ_LEN; ++c) {
        double w = fast_exp(scores[c] - m_ref);
        scores[c] = w;
        l_ref = l_ref + w;
    }

    double lse_ref = m_ref + fast_ln(l_ref);
    double lse_err = dabs(lse[h * SEQ_LEN + row] - lse_ref);
    if (lse_err > *max_lse_err) {
        *max_lse_err = lse_err;
    }

    double inv_l = 1.0 / l_ref;
    int out_row = h_base + row * HEAD_DIM;
    for (int d = 0; d < HEAD_DIM; ++d) {
        double acc = 0.0;
        for (int c = 0; c < SEQ_LEN; ++c) {
            acc = acc + scores[c] * v[h_base + c * HEAD_DIM + d];
        }
        double err = dabs(out[out_row + d] - acc * inv_l);
        if (err > *max_o_err) {
            *max_o_err = err;
        }
    }
}

static int parse_scale_args(int argc, char **argv) {
    int scale = DEFAULT_SCALE;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v >= MIN_SCALE && v <= MAX_SCALE) {
            scale = v;
        }
    }
    return scale;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int total_layers = LAYERS_PER_SCALE * scale;

    double *q = alloc_zeros(TENSOR_ELEMS);
    double *k = alloc_zeros(TENSOR_ELEMS);
    double *v = alloc_zeros(TENSOR_ELEMS);
    double *out = alloc_zeros(TENSOR_ELEMS);
    double *lse = alloc_zeros(LSE_ELEMS);

    init_tensor(q, 135792468LL, 0.85);
    init_tensor(k, 246813579LL, 0.85);
    init_tensor(v, 987654321LL, 0.75);

    Stats st;
    st.tiles_computed = 0;
    st.sum_o_sq = 0.0;
    st.sum_lse = 0.0;
    st.max_probe_err = 0.0;
    st.max_lse_err = 0.0;
    st.hi = 3421674724u;
    st.lo = 2216829733u;

    for (int layer = 0; layer < total_layers; ++layer) {
        flash_attn_forward_layer(q, k, v, out, lse, &st.tiles_computed);
        if (layer + 1 < total_layers) {
            for (int i = 0; i < TENSOR_ELEMS; ++i) {
                q[i] = 0.75 * q[i] + 0.25 * out[i];
            }
        }
    }

    verify_probe_row(q, k, v, out, lse, 0, 0, &st.max_probe_err, &st.max_lse_err);
    verify_probe_row(q, k, v, out, lse, 0, 96, &st.max_probe_err, &st.max_lse_err);
    verify_probe_row(q, k, v, out, lse, 0, 191, &st.max_probe_err, &st.max_lse_err);
    verify_probe_row(q, k, v, out, lse, 3, 0, &st.max_probe_err, &st.max_lse_err);
    verify_probe_row(q, k, v, out, lse, 3, 96, &st.max_probe_err, &st.max_lse_err);
    verify_probe_row(q, k, v, out, lse, 3, 191, &st.max_probe_err, &st.max_lse_err);

    for (int i = 0; i < TENSOR_ELEMS; ++i) {
        double ov = out[i];
        st.sum_o_sq = st.sum_o_sq + ov * ov;
        fnv_fold_i64(&st.hi, &st.lo, round_i64(ov * 1.0e9));
    }
    for (int i = 0; i < LSE_ELEMS; ++i) {
        double lv = lse[i];
        st.sum_lse = st.sum_lse + lv;
        fnv_fold_i64(&st.hi, &st.lo, round_i64(lv * 1.0e9));
    }

    char s_osq[64], s_lse[64], s_perr[64], s_lerr[64];
    fmt_fixed6(s_osq, sizeof(s_osq), st.sum_o_sq);
    fmt_fixed6(s_lse, sizeof(s_lse), st.sum_lse);
    fmt_fixed9(s_perr, sizeof(s_perr), st.max_probe_err);
    fmt_fixed9(s_lerr, sizeof(s_lerr), st.max_lse_err);

    printf(
        "ml_flash_attention_tiled_f64 scale=%d heads=%d seq=%d dim=%d br=%d bc=%d "
        "layers=%d tiles=%lld sum_o_sq=%s sum_lse=%s max_probe_err=%s "
        "max_lse_err=%s fnv64=%08x%08x\n",
        scale, N_HEADS, SEQ_LEN, HEAD_DIM, BR, BC, total_layers,
        (long long)st.tiles_computed, s_osq, s_lse, s_perr, s_lerr, st.hi, st.lo
    );

    free(q);
    free(k);
    free(v);
    free(out);
    free(lse);
    return 0;
}
