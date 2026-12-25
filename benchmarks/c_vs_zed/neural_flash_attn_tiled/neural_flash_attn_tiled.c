/* Tiled Online-Softmax FlashAttention-2 Forward & Backward Benchmark (C99 Reference).
 *
 * Workload: Blocked Q/K/V FlashAttention-2 (Dao 2023) forward (online softmax + logsumexp L)
 *           and tiled recompute backward (dQ, dK, dV) across alternating non-causal and causal
 *           heads, verifying exact numerical parity against naive materialized attention.
 * Config:   N=64, D=32, Br=16, Bc=16, heads=4*scale, deterministic LCG inputs.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    SEQ_N = 64,
    HEAD_D = 32,
    TILE_BR = 16,
    TILE_BC = 16,
    N_TILES_R = SEQ_N / TILE_BR,
    N_TILES_C = SEQ_N / TILE_BC,
    MAT_SZ = SEQ_N * HEAD_D,
    TILE_SZ = TILE_BR * TILE_BC,
    FULL_SZ = SEQ_N * SEQ_N,
    HEADS_PER_SCALE = 4
};

static const double NEG_INF = -1.0e30;
static const double PARITY_TOL = 1.0e-11;
static const double SQRT_HALF = 0.7071067811865476;
static const double SQRT_TWO = 1.4142135623730951;
static const double LN_TWO = 0.6931471805599453;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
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

static uint64_t fnv64_range(uint64_t h, const double *a, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t bits = 0;
        double x = a[i];
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        h = (h ^ bits) * FNV64_PRIME;
    }
    return h;
}

static double dot_row(const double *a, int a_off, const double *b, int b_off) {
    double acc = 0.0;
    for (int d = 0; d < HEAD_D; d++) {
        acc = acc + a[a_off + d] * b[b_off + d];
    }
    return acc;
}

static double l2_norm(const double *a, int len) {
    double acc = 0.0;
    for (int i = 0; i < len; i++) {
        acc = acc + a[i] * a[i];
    }
    return sqrt(acc);
}

static double max_abs_diff(const double *a, const double *b, int len) {
    double mx = 0.0;
    for (int i = 0; i < len; i++) {
        double d = fabs_d(a[i] - b[i]);
        if (d > mx) {
            mx = d;
        }
    }
    return mx;
}

static void fill_mat(double *dst, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < MAT_SZ; i++) {
        s = lcg_next(s);
        dst[i] = (double)((s % 2001LL) - 1000LL) * 0.0012;
    }
}

static int flash_fwd(const double *q, const double *k, const double *v,
                     double *o, double *l_out, double inv_sqrt_d, int causal) {
    double s_row[TILE_BC];
    double p_row[TILE_BC];
    double m_row[TILE_BR];
    double l_row[TILE_BR];
    int tiles_used = 0;

    for (int ti = 0; ti < N_TILES_R; ti++) {
        int q0 = ti * TILE_BR;
        for (int r = 0; r < TILE_BR; r++) {
            m_row[r] = NEG_INF;
            l_row[r] = 0.0;
            int roff = (q0 + r) * HEAD_D;
            for (int d = 0; d < HEAD_D; d++) {
                o[roff + d] = 0.0;
            }
        }
        for (int tj = 0; tj < N_TILES_C; tj++) {
            int k0 = tj * TILE_BC;
            if (causal && k0 > q0 + TILE_BR - 1) {
                continue;
            }
            tiles_used = tiles_used + 1;
            for (int r = 0; r < TILE_BR; r++) {
                int gi = q0 + r;
                if (causal && k0 > gi) {
                    continue;
                }
                double m_tile = NEG_INF;
                for (int c = 0; c < TILE_BC; c++) {
                    int gj = k0 + c;
                    if (causal && gj > gi) {
                        s_row[c] = NEG_INF;
                    } else {
                        double sc = dot_row(q, gi * HEAD_D, k, gj * HEAD_D) * inv_sqrt_d;
                        s_row[c] = sc;
                        if (sc > m_tile) {
                            m_tile = sc;
                        }
                    }
                }
                double m_prev = m_row[r];
                double m_new = (m_prev > m_tile) ? m_prev : m_tile;
                double alpha = (m_prev > NEG_INF * 0.5) ? fast_exp(m_prev - m_new) : 0.0;
                double rsum = 0.0;
                for (int c = 0; c < TILE_BC; c++) {
                    int gj = k0 + c;
                    if (causal && gj > gi) {
                        p_row[c] = 0.0;
                    } else {
                        double pv = fast_exp(s_row[c] - m_new);
                        p_row[c] = pv;
                        rsum = rsum + pv;
                    }
                }
                double l_new = alpha * l_row[r] + rsum;
                int roff = gi * HEAD_D;
                for (int d = 0; d < HEAD_D; d++) {
                    double acc = alpha * o[roff + d];
                    for (int c = 0; c < TILE_BC; c++) {
                        double pv = p_row[c];
                        if (pv != 0.0) {
                            acc = acc + pv * v[(k0 + c) * HEAD_D + d];
                        }
                    }
                    o[roff + d] = acc;
                }
                m_row[r] = m_new;
                l_row[r] = l_new;
            }
        }
        for (int r = 0; r < TILE_BR; r++) {
            int gi = q0 + r;
            double inv_l = 1.0 / l_row[r];
            int roff = gi * HEAD_D;
            for (int d = 0; d < HEAD_D; d++) {
                o[roff + d] = o[roff + d] * inv_l;
            }
            l_out[gi] = m_row[r] + fast_ln(l_row[r]);
        }
    }
    return tiles_used;
}

static int flash_bwd(const double *q, const double *k, const double *v,
                     const double *o, const double *d_o, const double *l_out,
                     double *dq, double *dk, double *dv, double inv_sqrt_d, int causal) {
    double d_row[SEQ_N];
    double p_tile[TILE_SZ];
    double ds_tile[TILE_SZ];
    int tiles_used = 0;

    for (int i = 0; i < SEQ_N; i++) {
        d_row[i] = dot_row(d_o, i * HEAD_D, o, i * HEAD_D);
    }
    for (int i = 0; i < MAT_SZ; i++) {
        dq[i] = 0.0;
        dk[i] = 0.0;
        dv[i] = 0.0;
    }

    for (int tj = 0; tj < N_TILES_C; tj++) {
        int k0 = tj * TILE_BC;
        for (int ti = 0; ti < N_TILES_R; ti++) {
            int q0 = ti * TILE_BR;
            if (causal && k0 > q0 + TILE_BR - 1) {
                continue;
            }
            tiles_used = tiles_used + 1;
            for (int r = 0; r < TILE_BR; r++) {
                int gi = q0 + r;
                double li = l_out[gi];
                double di = d_row[gi];
                for (int c = 0; c < TILE_BC; c++) {
                    int gj = k0 + c;
                    int idx = r * TILE_BC + c;
                    if (causal && gj > gi) {
                        p_tile[idx] = 0.0;
                        ds_tile[idx] = 0.0;
                    } else {
                        double s = dot_row(q, gi * HEAD_D, k, gj * HEAD_D) * inv_sqrt_d;
                        double pv = fast_exp(s - li);
                        double dp = dot_row(d_o, gi * HEAD_D, v, gj * HEAD_D);
                        p_tile[idx] = pv;
                        ds_tile[idx] = pv * (dp - di) * inv_sqrt_d;
                    }
                }
            }
            for (int c = 0; c < TILE_BC; c++) {
                int koff = (k0 + c) * HEAD_D;
                for (int d = 0; d < HEAD_D; d++) {
                    double av = dv[koff + d];
                    double ak = dk[koff + d];
                    for (int r = 0; r < TILE_BR; r++) {
                        int idx = r * TILE_BC + c;
                        int qoff = (q0 + r) * HEAD_D + d;
                        av = av + p_tile[idx] * d_o[qoff];
                        ak = ak + ds_tile[idx] * q[qoff];
                    }
                    dv[koff + d] = av;
                    dk[koff + d] = ak;
                }
            }
            for (int r = 0; r < TILE_BR; r++) {
                int qoff = (q0 + r) * HEAD_D;
                for (int d = 0; d < HEAD_D; d++) {
                    double aq = dq[qoff + d];
                    for (int c = 0; c < TILE_BC; c++) {
                        aq = aq + ds_tile[r * TILE_BC + c] * k[(k0 + c) * HEAD_D + d];
                    }
                    dq[qoff + d] = aq;
                }
            }
        }
    }
    return tiles_used;
}

static void naive_fwd_bwd(const double *q, const double *k, const double *v, const double *d_o,
                          double *o_ref, double *dq_ref, double *dk_ref, double *dv_ref,
                          double *p_full, double inv_sqrt_d, int causal) {
    double s_row[SEQ_N];
    double d_row[SEQ_N];

    for (int i = 0; i < SEQ_N; i++) {
        int j_lim = causal ? (i + 1) : SEQ_N;
        double mx = NEG_INF;
        for (int j = 0; j < j_lim; j++) {
            double sc = dot_row(q, i * HEAD_D, k, j * HEAD_D) * inv_sqrt_d;
            s_row[j] = sc;
            if (sc > mx) {
                mx = sc;
            }
        }
        double rsum = 0.0;
        for (int j = 0; j < SEQ_N; j++) {
            if (j < j_lim) {
                double pv = fast_exp(s_row[j] - mx);
                p_full[i * SEQ_N + j] = pv;
                rsum = rsum + pv;
            } else {
                p_full[i * SEQ_N + j] = 0.0;
            }
        }
        double inv_l = 1.0 / rsum;
        for (int j = 0; j < j_lim; j++) {
            p_full[i * SEQ_N + j] = p_full[i * SEQ_N + j] * inv_l;
        }
        for (int d = 0; d < HEAD_D; d++) {
            double acc = 0.0;
            for (int j = 0; j < j_lim; j++) {
                acc = acc + p_full[i * SEQ_N + j] * v[j * HEAD_D + d];
            }
            o_ref[i * HEAD_D + d] = acc;
        }
    }

    for (int i = 0; i < SEQ_N; i++) {
        d_row[i] = dot_row(d_o, i * HEAD_D, o_ref, i * HEAD_D);
    }
    for (int i = 0; i < MAT_SZ; i++) {
        dq_ref[i] = 0.0;
        dk_ref[i] = 0.0;
        dv_ref[i] = 0.0;
    }
    for (int i = 0; i < SEQ_N; i++) {
        int j_lim = causal ? (i + 1) : SEQ_N;
        double di = d_row[i];
        for (int j = 0; j < j_lim; j++) {
            double pv = p_full[i * SEQ_N + j];
            double dp = dot_row(d_o, i * HEAD_D, v, j * HEAD_D);
            double ds = pv * (dp - di) * inv_sqrt_d;
            for (int d = 0; d < HEAD_D; d++) {
                dv_ref[j * HEAD_D + d] = dv_ref[j * HEAD_D + d] + pv * d_o[i * HEAD_D + d];
                dk_ref[j * HEAD_D + d] = dk_ref[j * HEAD_D + d] + ds * q[i * HEAD_D + d];
                dq_ref[i * HEAD_D + d] = dq_ref[i * HEAD_D + d] + ds * k[j * HEAD_D + d];
            }
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int heads = HEADS_PER_SCALE * scale;
    double inv_sqrt_d = 1.0 / sqrt((double)HEAD_D);

    static double q[MAT_SZ], k[MAT_SZ], v[MAT_SZ], d_o[MAT_SZ];
    static double o_f[MAT_SZ], dq_f[MAT_SZ], dk_f[MAT_SZ], dv_f[MAT_SZ];
    static double l_f[SEQ_N];
    static double o_r[MAT_SZ], dq_r[MAT_SZ], dk_r[MAT_SZ], dv_r[MAT_SZ];
    static double p_full[FULL_SZ];

    int total_tiles = 0;
    int heads_ok = 0;
    double max_eo = 0.0, max_edq = 0.0, max_edk = 0.0, max_edv = 0.0;
    double sum_no = 0.0, sum_nl = 0.0, sum_ndq = 0.0, sum_ndk = 0.0, sum_ndv = 0.0;
    uint64_t h = FNV64_OFFSET;

    for (int hd = 0; hd < heads; hd++) {
        int causal = hd & 1;
        int64_t base_seed = 104729LL + (int64_t)hd * 7919LL;
        fill_mat(q, base_seed);
        fill_mat(k, base_seed + 1009LL);
        fill_mat(v, base_seed + 2017LL);
        fill_mat(d_o, base_seed + 3023LL);

        total_tiles = total_tiles + flash_fwd(q, k, v, o_f, l_f, inv_sqrt_d, causal);
        total_tiles = total_tiles + flash_bwd(q, k, v, o_f, d_o, l_f, dq_f, dk_f, dv_f, inv_sqrt_d, causal);
        naive_fwd_bwd(q, k, v, d_o, o_r, dq_r, dk_r, dv_r, p_full, inv_sqrt_d, causal);

        double eo = max_abs_diff(o_f, o_r, MAT_SZ);
        double edq = max_abs_diff(dq_f, dq_r, MAT_SZ);
        double edk = max_abs_diff(dk_f, dk_r, MAT_SZ);
        double edv = max_abs_diff(dv_f, dv_r, MAT_SZ);
        if (eo > max_eo) {
            max_eo = eo;
        }
        if (edq > max_edq) {
            max_edq = edq;
        }
        if (edk > max_edk) {
            max_edk = edk;
        }
        if (edv > max_edv) {
            max_edv = edv;
        }
        if (eo < PARITY_TOL && edq < PARITY_TOL && edk < PARITY_TOL && edv < PARITY_TOL) {
            heads_ok = heads_ok + 1;
        }

        sum_no = sum_no + l2_norm(o_f, MAT_SZ);
        sum_nl = sum_nl + l2_norm(l_f, SEQ_N);
        sum_ndq = sum_ndq + l2_norm(dq_f, MAT_SZ);
        sum_ndk = sum_ndk + l2_norm(dk_f, MAT_SZ);
        sum_ndv = sum_ndv + l2_norm(dv_f, MAT_SZ);

        h = fnv64_range(h, o_f, MAT_SZ);
        h = fnv64_range(h, l_f, SEQ_N);
        h = fnv64_range(h, dq_f, MAT_SZ);
        h = fnv64_range(h, dk_f, MAT_SZ);
        h = fnv64_range(h, dv_f, MAT_SZ);
    }

    printf("neural_flash_attn_tiled scale=%d heads=%d N=%d D=%d Br=%d Bc=%d tiles=%d\n",
           scale, heads, SEQ_N, HEAD_D, TILE_BR, TILE_BC, total_tiles);
    printf("parity heads_ok=%d/%d max_err_o_e15=%lld max_err_dq_e15=%lld max_err_dk_e15=%lld max_err_dv_e15=%lld\n",
           heads_ok, heads,
           (long long)round_i64(max_eo * 1.0e15),
           (long long)round_i64(max_edq * 1.0e15),
           (long long)round_i64(max_edk * 1.0e15),
           (long long)round_i64(max_edv * 1.0e15));
    printf("norms o_e6=%lld l_e6=%lld dq_e6=%lld dk_e6=%lld dv_e6=%lld fnv64=%016llx\n",
           (long long)round_i64(sum_no * 1.0e6),
           (long long)round_i64(sum_nl * 1.0e6),
           (long long)round_i64(sum_ndq * 1.0e6),
           (long long)round_i64(sum_ndk * 1.0e6),
           (long long)round_i64(sum_ndv * 1.0e6),
           (unsigned long long)h);
    return 0;
}
