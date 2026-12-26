/*
 * Online Numerically-Stable Streaming FlashAttention Tiled Softmax + MatMul
 * Benchmark (Strict C99).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs):
 *   - SEQ_LEN = 256, HEAD_DIM = 64, BLOCK = 32 (BR = BC = 32, N_TILES = 8),
 *     N_HEADS = 2
 *   - Per-head tiled FlashAttention forward pass:
 *       1. Outer loop over Q tiles ti in 0..<8 (32x64), inner loop over KV
 *          tiles tj in 0..<8 (32x64).
 *       2. Scaled score tile S_ij = Q_i * K_j^T * (1 / sqrt(64)) (32x32).
 *       3. Numerically-stable online softmax row max/sum update:
 *            m_new = max(m_old, rowmax(S_ij))
 *            alpha = fast_exp(m_old - m_new)
 *            P_ij  = fast_exp(S_ij - m_new)
 *            l_new = l_old * alpha + rowsum(P_ij)
 *       4. Streaming output accumulator rescale + tiled P_ij * V_j MatMul:
 *            O_tile = O_tile * alpha + P_ij * V_j
 *       5. Deferred epilogue normalization O_i = O_tile * (1 / l_row).
 *   - Strict IEEE-754 non-contracting f64 arithmetic (-ffp-contract=off)
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum and bit-cast L2 norm
 *
 * Bit-exact parity with Pure Zed (`ml_flash_softmax_online_f64.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    SEQ_LEN = 256,
    HEAD_DIM = 64,
    BLOCK = 32,
    N_TILES = SEQ_LEN / BLOCK,
    N_HEADS = 2,
    TENSOR_LEN = SEQ_LEN * HEAD_DIM,
    S_TILE_LEN = BLOCK * BLOCK,
    O_TILE_LEN = BLOCK * HEAD_DIM
};

static const double INV_SQRT_D = 0.125;
static const double NEG_INF = -1.0e30;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;
static const int64_t INIT_SEED = 74093LL;

typedef struct {
    double *q;
    double *k;
    double *v;
    double *o;
    double *m_final;
    double *l_final;
    double *m_row;
    double *l_row;
    double *s_tile;
    double *o_tile;
} FlashBuffers;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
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
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            acc = acc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static uint64_t f64_to_u64_bits(double x) {
    if (x == 0.0) {
        return 0ULL;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static uint64_t fnv64_mix_u64(uint64_t h, uint64_t w) {
    return (h ^ w) * FNV64_PRIME;
}

static uint64_t fnv64_f64_slice(uint64_t h, const double *arr, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv64_mix_u64(h, f64_to_u64_bits(arr[i]));
    }
    return h;
}

static int64_t fill_tensor(double *dst, int n, int64_t seed, double scale) {
    int64_t s = seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        dst[i] = u * scale;
    }
    return s;
}

static void compute_score_tile(
    const double *q,
    const double *k,
    double *s_tile,
    int q_row0,
    int kv_row0
) {
    for (int r = 0; r < BLOCK; r++) {
        const double *q_row = q + (q_row0 + r) * HEAD_DIM;
        double *s_row = s_tile + r * BLOCK;
        for (int c = 0; c < BLOCK; c++) {
            const double *k_row = k + (kv_row0 + c) * HEAD_DIM;
            double dot = 0.0;
            for (int d = 0; d < HEAD_DIM; d++) {
                dot = dot + q_row[d] * k_row[d];
            }
            s_row[c] = dot * INV_SQRT_D;
        }
    }
}

static void online_softmax_pv_tile(
    const double *v,
    double *s_tile,
    double *m_row,
    double *l_row,
    double *o_tile,
    int kv_row0
) {
    for (int r = 0; r < BLOCK; r++) {
        double *s_row = s_tile + r * BLOCK;
        double m_ij = s_row[0];
        for (int c = 1; c < BLOCK; c++) {
            if (s_row[c] > m_ij) {
                m_ij = s_row[c];
            }
        }
        double m_old = m_row[r];
        double m_new = m_ij > m_old ? m_ij : m_old;
        double alpha = fast_exp(m_old - m_new);

        double l_ij = 0.0;
        for (int c = 0; c < BLOCK; c++) {
            double p = fast_exp(s_row[c] - m_new);
            s_row[c] = p;
            l_ij = l_ij + p;
        }

        m_row[r] = m_new;
        l_row[r] = l_row[r] * alpha + l_ij;

        double *o_row = o_tile + r * HEAD_DIM;
        for (int d = 0; d < HEAD_DIM; d++) {
            double pv = 0.0;
            for (int c = 0; c < BLOCK; c++) {
                pv = pv + s_row[c] * v[(kv_row0 + c) * HEAD_DIM + d];
            }
            o_row[d] = o_row[d] * alpha + pv;
        }
    }
}

static void run_flash_attention_head(FlashBuffers *buf) {
    for (int ti = 0; ti < N_TILES; ti++) {
        int q_row0 = ti * BLOCK;

        for (int r = 0; r < BLOCK; r++) {
            buf->m_row[r] = NEG_INF;
            buf->l_row[r] = 0.0;
        }
        for (int i = 0; i < O_TILE_LEN; i++) {
            buf->o_tile[i] = 0.0;
        }

        for (int tj = 0; tj < N_TILES; tj++) {
            int kv_row0 = tj * BLOCK;
            compute_score_tile(buf->q, buf->k, buf->s_tile, q_row0, kv_row0);
            online_softmax_pv_tile(
                buf->v, buf->s_tile, buf->m_row, buf->l_row, buf->o_tile, kv_row0
            );
        }

        for (int r = 0; r < BLOCK; r++) {
            double inv_l = 1.0 / buf->l_row[r];
            buf->m_final[q_row0 + r] = buf->m_row[r];
            buf->l_final[q_row0 + r] = buf->l_row[r];
            double *o_dst = buf->o + (q_row0 + r) * HEAD_DIM;
            const double *o_src = buf->o_tile + r * HEAD_DIM;
            for (int d = 0; d < HEAD_DIM; d++) {
                o_dst[d] = o_src[d] * inv_l;
            }
        }
    }
}

int main(void) {
    FlashBuffers buf;
    buf.q = (double *)calloc((size_t)TENSOR_LEN, sizeof(double));
    buf.k = (double *)calloc((size_t)TENSOR_LEN, sizeof(double));
    buf.v = (double *)calloc((size_t)TENSOR_LEN, sizeof(double));
    buf.o = (double *)calloc((size_t)TENSOR_LEN, sizeof(double));
    buf.m_final = (double *)calloc((size_t)SEQ_LEN, sizeof(double));
    buf.l_final = (double *)calloc((size_t)SEQ_LEN, sizeof(double));
    buf.m_row = (double *)calloc((size_t)BLOCK, sizeof(double));
    buf.l_row = (double *)calloc((size_t)BLOCK, sizeof(double));
    buf.s_tile = (double *)calloc((size_t)S_TILE_LEN, sizeof(double));
    buf.o_tile = (double *)calloc((size_t)O_TILE_LEN, sizeof(double));

    if (!buf.q || !buf.k || !buf.v || !buf.o || !buf.m_final || !buf.l_final
        || !buf.m_row || !buf.l_row || !buf.s_tile || !buf.o_tile) {
        return 1;
    }

    int64_t seed = INIT_SEED;
    uint64_t fnv = FNV64_OFFSET;
    double l2_sum = 0.0;

    for (int head = 0; head < N_HEADS; head++) {
        seed = fill_tensor(buf.q, TENSOR_LEN, seed, 0.5);
        seed = fill_tensor(buf.k, TENSOR_LEN, seed, 0.5);
        seed = fill_tensor(buf.v, TENSOR_LEN, seed, 0.5);

        run_flash_attention_head(&buf);

        double head_l2 = 0.0;
        for (int i = 0; i < TENSOR_LEN; i++) {
            head_l2 = head_l2 + buf.o[i] * buf.o[i];
        }
        l2_sum = l2_sum + head_l2;
        fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(head_l2));
        fnv = fnv64_f64_slice(fnv, buf.m_final, SEQ_LEN);
        fnv = fnv64_f64_slice(fnv, buf.l_final, SEQ_LEN);
        fnv = fnv64_f64_slice(fnv, buf.o, TENSOR_LEN);
    }

    uint64_t l2_bits = f64_to_u64_bits(l2_sum);
    printf("ml_flash_softmax_online_f64 seq=%d d=%d block=%d heads=%d "
           "l2_bits=%016llx checksum=%016llx\n",
           SEQ_LEN, HEAD_DIM, BLOCK, N_HEADS,
           (unsigned long long)l2_bits,
           (unsigned long long)fnv);

    free(buf.q);
    free(buf.k);
    free(buf.v);
    free(buf.o);
    free(buf.m_final);
    free(buf.l_final);
    free(buf.m_row);
    free(buf.l_row);
    free(buf.s_tile);
    free(buf.o_tile);
    return 0;
}
