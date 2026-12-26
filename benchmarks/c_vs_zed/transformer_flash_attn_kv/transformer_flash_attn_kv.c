/*
 * Deterministic Causal FlashAttention-2 + RoPE + SwiGLU MLP + KV-Cache Decode Benchmark (C99).
 *
 * 2-layer Llama-style decoder-only Transformer (D_MODEL=64, N_HEADS=4, D_HEAD=16, D_FF=128):
 *   - Prefill (T=96): RMSNorm -> QKV -> RoPE -> KV-cache -> Causal FlashAttention-2 tiled online
 *     softmax (16x16 tiles, upper-triangle causal tile skip) -> Wo + residual -> SwiGLU MLP
 *   - Autoregressive decode (48 steps, cache len 96..144): single-token QKV + RoPE -> KV-cache
 *     append -> tiled online softmax attention -> Wo + SwiGLU MLP -> greedy argmax feedback
 *
 * Bit-exact IEEE-754 parity with transformer_flash_attn_kv.zed (-O3 -ffp-contract=off -lm).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_LAYERS 2
#define D_MODEL 64
#define N_HEADS 4
#define D_HEAD 16
#define HALF_HEAD 8
#define D_FF 128
#define PREFILL_LEN 96
#define DECODE_STEPS 48
#define MAX_SEQ (PREFILL_LEN + DECODE_STEPS)
#define TILE_Q 16
#define TILE_KV 16
#define N_ROUNDS 2
#define PI_VAL 3.14159265358979323846
#define TWO_PI 6.28318530717958647692
#define HALF_PI 1.57079632679489661923
#define LN2_VAL 0.69314718055994530942
#define INV_LN2 1.44269504088896340736
#define RMS_EPS 1.0e-6
#define NEG_INF -1.0e30
#define NEG_INF_GUARD -1.0e29
#define INV_SQRT_D 0.25

typedef struct { uint32_t hi, lo; } Hash64;

typedef struct {
    double *wq, *wk, *wv, *wo, *wgate, *wup, *wdown, *rms_attn, *rms_mlp;
} LayerWeights;

static inline int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? v + 0.5 : v - 0.5);
}

static inline int64_t floor_i64(double v) {
    int64_t k = (int64_t)v;
    return ((double)k > v) ? (k - 1) : k;
}

static double sin_a(double x) {
    int64_t q = floor_i64((x + PI_VAL) / TWO_PI);
    double r = x - (double)q * TWO_PI;
    double u = (r > HALF_PI) ? (PI_VAL - r) : ((r < -HALF_PI) ? (-PI_VAL - r) : r);
    double u2 = u * u;
    double p = 1.0 / 6227020800.0;
    p = -1.0 / 39916800.0 + u2 * p;
    p = 1.0 / 362880.0 + u2 * p;
    p = -1.0 / 5040.0 + u2 * p;
    p = 1.0 / 120.0 + u2 * p;
    p = -1.0 / 6.0 + u2 * p;
    return u * (1.0 + u2 * p);
}

static double cos_a(double x) { return sin_a(HALF_PI - x); }

static double exp_a(double x) {
    if (x < -60.0) return 0.0;
    double xc = (x > 60.0) ? 60.0 : x;
    int64_t k = round_i64(xc * INV_LN2);
    double r = xc - (double)k * LN2_VAL;
    double p = 1.0 / 5040.0;
    p = 1.0 / 720.0 + r * p;
    p = 1.0 / 120.0 + r * p;
    p = 1.0 / 24.0 + r * p;
    p = 1.0 / 6.0 + r * p;
    p = 0.5 + r * p;
    p = 1.0 + r * p;
    double er = 1.0 + r * p, scale = 1.0;
    double base = (k >= 0) ? 2.0 : 0.5;
    int64_t e = (k >= 0) ? k : -k;
    while (e > 0) {
        if ((e & 1) != 0) scale = scale * base;
        base = base * base;
        e = e >> 1;
    }
    return er * scale;
}

static inline double silu_a(double x) { return x / (1.0 + exp_a(-x)); }

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)((uv >> (k * 8)) & 255ULL));
        uint64_t plo = xlo * 435ULL;
        h.hi = (uint32_t)(((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32))
                          & 4294967295ULL);
        h.lo = (uint32_t)(plo & 4294967295ULL);
    }
    return h;
}

static inline int64_t lcg_next(int64_t seed) {
    return (seed * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t fill_rand(double *buf, int n, double scale, int64_t seed) {
    for (int i = 0; i < n; i++) {
        seed = lcg_next(seed);
        buf[i] = ((double)(seed & 65535LL) / 32768.0 - 1.0) * scale;
    }
    return seed;
}

static void build_rope_tables(double *cos_tbl, double *sin_tbl) {
    double inv_step = 1.0 / sqrt(10.0), inv_freq[HALF_HEAD], f = 1.0;
    for (int k = 0; k < HALF_HEAD; k++) { inv_freq[k] = f; f = f * inv_step; }
    for (int pos = 0; pos < MAX_SEQ; pos++) {
        double dp = (double)pos;
        for (int k = 0; k < HALF_HEAD; k++) {
            double ang = dp * inv_freq[k];
            cos_tbl[pos * HALF_HEAD + k] = cos_a(ang);
            sin_tbl[pos * HALF_HEAD + k] = sin_a(ang);
        }
    }
}

static void rms_norm_vec(const double *x, const double *gamma, double *out) {
    double ssq = 0.0;
    for (int i = 0; i < D_MODEL; i++) ssq += x[i] * x[i];
    double inv_rms = 1.0 / sqrt(ssq / (double)D_MODEL + RMS_EPS);
    for (int i = 0; i < D_MODEL; i++) out[i] = x[i] * inv_rms * gamma[i];
}

static void matvec(const double *w, const double *x, double *out, int rows, int cols) {
    for (int r = 0; r < rows; r++) {
        const double *wr = w + r * cols;
        double acc = 0.0;
        for (int c = 0; c < cols; c++) acc += wr[c] * x[c];
        out[r] = acc;
    }
}

static void apply_rope_vec(double *vec, int pos, const double *cos_tbl, const double *sin_tbl) {
    const double *ct = cos_tbl + pos * HALF_HEAD, *st = sin_tbl + pos * HALF_HEAD;
    for (int h = 0; h < N_HEADS; h++) {
        double *vh = vec + h * D_HEAD;
        for (int k = 0; k < HALF_HEAD; k++) {
            double x0 = vh[2 * k], x1 = vh[2 * k + 1], c = ct[k], s = st[k];
            vh[2 * k] = x0 * c - x1 * s;
            vh[2 * k + 1] = x0 * s + x1 * c;
        }
    }
}

static void flash_attn2_prefill(
    const double *q_all, const double *k_cache, const double *v_cache,
    int layer, double *attn_out, int64_t *tiles_computed, int64_t *tiles_skipped
) {
    double o_tile[TILE_Q * D_HEAD], m_row[TILE_Q], l_row[TILE_Q], s_row[TILE_KV];
    int layer_off = layer * MAX_SEQ * D_MODEL;
    for (int h = 0; h < N_HEADS; h++) {
        int hoff = h * D_HEAD;
        for (int qi0 = 0; qi0 < PREFILL_LEN; qi0 += TILE_Q) {
            for (int r = 0; r < TILE_Q; r++) {
                m_row[r] = NEG_INF;
                l_row[r] = 0.0;
                for (int d = 0; d < D_HEAD; d++) o_tile[r * D_HEAD + d] = 0.0;
            }
            for (int kj0 = 0; kj0 < PREFILL_LEN; kj0 += TILE_KV) {
                if (kj0 >= qi0 + TILE_Q) { *tiles_skipped += 1; continue; }
                *tiles_computed += 1;
                for (int r = 0; r < TILE_Q; r++) {
                    int qi = qi0 + r;
                    const double *qv = q_all + qi * D_MODEL + hoff;
                    double row_max = NEG_INF;
                    for (int c = 0; c < TILE_KV; c++) {
                        int kj = kj0 + c;
                        if (kj > qi) {
                            s_row[c] = NEG_INF;
                        } else {
                            const double *kv = k_cache + layer_off + kj * D_MODEL + hoff;
                            double dot = 0.0;
                            for (int d = 0; d < D_HEAD; d++) dot += qv[d] * kv[d];
                            double sc = dot * INV_SQRT_D;
                            s_row[c] = sc;
                            if (sc > row_max) row_max = sc;
                        }
                    }
                    if (row_max <= NEG_INF_GUARD) continue;
                    double m_old = m_row[r];
                    double m_new = (row_max > m_old) ? row_max : m_old;
                    double alpha = (m_old > NEG_INF_GUARD) ? exp_a(m_old - m_new) : 0.0;
                    double l_new = alpha * l_row[r];
                    double *orow = o_tile + r * D_HEAD;
                    for (int d = 0; d < D_HEAD; d++) orow[d] = orow[d] * alpha;
                    for (int c = 0; c < TILE_KV; c++) {
                        if (s_row[c] > NEG_INF_GUARD) {
                            double p = exp_a(s_row[c] - m_new);
                            l_new += p;
                            const double *vv = v_cache + layer_off + (kj0 + c) * D_MODEL + hoff;
                            for (int d = 0; d < D_HEAD; d++) orow[d] += p * vv[d];
                        }
                    }
                    m_row[r] = m_new;
                    l_row[r] = l_new;
                }
            }
            for (int r = 0; r < TILE_Q; r++) {
                double inv_l = 1.0 / l_row[r];
                double *dst = attn_out + (qi0 + r) * D_MODEL + hoff;
                const double *orow = o_tile + r * D_HEAD;
                for (int d = 0; d < D_HEAD; d++) dst[d] = orow[d] * inv_l;
            }
        }
    }
}

static void kv_decode_attn(
    const double *q_vec, const double *k_cache, const double *v_cache,
    int layer, int kv_len, double *attn_out
) {
    double o_acc[D_HEAD], s_tile[TILE_KV];
    int layer_off = layer * MAX_SEQ * D_MODEL;
    for (int h = 0; h < N_HEADS; h++) {
        int hoff = h * D_HEAD;
        const double *qv = q_vec + hoff;
        double m_cur = NEG_INF, l_cur = 0.0;
        for (int d = 0; d < D_HEAD; d++) o_acc[d] = 0.0;
        for (int kj0 = 0; kj0 < kv_len; kj0 += TILE_KV) {
            int tlen = (kj0 + TILE_KV <= kv_len) ? TILE_KV : (kv_len - kj0);
            double tile_max = NEG_INF;
            for (int c = 0; c < tlen; c++) {
                const double *kv = k_cache + layer_off + (kj0 + c) * D_MODEL + hoff;
                double dot = 0.0;
                for (int d = 0; d < D_HEAD; d++) dot += qv[d] * kv[d];
                double sc = dot * INV_SQRT_D;
                s_tile[c] = sc;
                if (sc > tile_max) tile_max = sc;
            }
            double m_new = (tile_max > m_cur) ? tile_max : m_cur;
            double alpha = (m_cur > NEG_INF_GUARD) ? exp_a(m_cur - m_new) : 0.0;
            double l_new = alpha * l_cur;
            for (int d = 0; d < D_HEAD; d++) o_acc[d] = o_acc[d] * alpha;
            for (int c = 0; c < tlen; c++) {
                double p = exp_a(s_tile[c] - m_new);
                l_new += p;
                const double *vv = v_cache + layer_off + (kj0 + c) * D_MODEL + hoff;
                for (int d = 0; d < D_HEAD; d++) o_acc[d] += p * vv[d];
            }
            m_cur = m_new;
            l_cur = l_new;
        }
        double inv_l = 1.0 / l_cur;
        for (int d = 0; d < D_HEAD; d++) attn_out[hoff + d] = o_acc[d] * inv_l;
    }
}

static void swiglu_mlp_vec(const LayerWeights *lw, const double *x_in, double *x_out) {
    double xn[D_MODEL], gate[D_FF], up[D_FF], act[D_FF], down[D_MODEL];
    rms_norm_vec(x_in, lw->rms_mlp, xn);
    matvec(lw->wgate, xn, gate, D_FF, D_MODEL);
    matvec(lw->wup, xn, up, D_FF, D_MODEL);
    for (int i = 0; i < D_FF; i++) act[i] = silu_a(gate[i]) * up[i];
    matvec(lw->wdown, act, down, D_MODEL, D_FF);
    for (int i = 0; i < D_MODEL; i++) x_out[i] = x_in[i] + down[i];
}

static int argmax_vec(const double *x) {
    int bi = 0;
    double bv = x[0];
    for (int i = 1; i < D_MODEL; i++) {
        if (x[i] > bv) { bv = x[i]; bi = i; }
    }
    return bi;
}

int main(void) {
    double *cos_tbl = (double *)calloc((size_t)(MAX_SEQ * HALF_HEAD), sizeof(double));
    double *sin_tbl = (double *)calloc((size_t)(MAX_SEQ * HALF_HEAD), sizeof(double));
    double *k_cache = (double *)calloc((size_t)(N_LAYERS * MAX_SEQ * D_MODEL), sizeof(double));
    double *v_cache = (double *)calloc((size_t)(N_LAYERS * MAX_SEQ * D_MODEL), sizeof(double));
    double *x_seq = (double *)calloc((size_t)(PREFILL_LEN * D_MODEL), sizeof(double));
    double *q_all = (double *)calloc((size_t)(PREFILL_LEN * D_MODEL), sizeof(double));
    double *attn_all = (double *)calloc((size_t)(PREFILL_LEN * D_MODEL), sizeof(double));
    LayerWeights layers[N_LAYERS];
    if (!cos_tbl || !sin_tbl || !k_cache || !v_cache || !x_seq || !q_all || !attn_all) return 1;

    int64_t seed = 20261226LL;
    for (int l = 0; l < N_LAYERS; l++) {
        layers[l].wq = (double *)calloc((size_t)(D_MODEL * D_MODEL), sizeof(double));
        layers[l].wk = (double *)calloc((size_t)(D_MODEL * D_MODEL), sizeof(double));
        layers[l].wv = (double *)calloc((size_t)(D_MODEL * D_MODEL), sizeof(double));
        layers[l].wo = (double *)calloc((size_t)(D_MODEL * D_MODEL), sizeof(double));
        layers[l].wgate = (double *)calloc((size_t)(D_FF * D_MODEL), sizeof(double));
        layers[l].wup = (double *)calloc((size_t)(D_FF * D_MODEL), sizeof(double));
        layers[l].wdown = (double *)calloc((size_t)(D_MODEL * D_FF), sizeof(double));
        layers[l].rms_attn = (double *)calloc((size_t)D_MODEL, sizeof(double));
        layers[l].rms_mlp = (double *)calloc((size_t)D_MODEL, sizeof(double));
        seed = fill_rand(layers[l].wq, D_MODEL * D_MODEL, 0.125, seed);
        seed = fill_rand(layers[l].wk, D_MODEL * D_MODEL, 0.125, seed);
        seed = fill_rand(layers[l].wv, D_MODEL * D_MODEL, 0.125, seed);
        seed = fill_rand(layers[l].wo, D_MODEL * D_MODEL, 0.125, seed);
        seed = fill_rand(layers[l].wgate, D_FF * D_MODEL, 0.125, seed);
        seed = fill_rand(layers[l].wup, D_FF * D_MODEL, 0.125, seed);
        seed = fill_rand(layers[l].wdown, D_MODEL * D_FF, 0.125, seed);
        for (int i = 0; i < D_MODEL; i++) {
            layers[l].rms_attn[i] = 0.9 + 0.2 * ((double)((i * 7 + l * 3) % 16) / 16.0);
            layers[l].rms_mlp[i] = 0.9 + 0.2 * ((double)((i * 5 + l * 11) % 16) / 16.0);
        }
    }
    build_rope_tables(cos_tbl, sin_tbl);

    Hash64 hash = {3421674724U, 2216829733U};
    int64_t tiles_computed = 0, tiles_skipped = 0, tok_sum = 0;
    double energy_sum = 0.0, peak_abs = 0.0;

    for (int rd = 0; rd < N_ROUNDS; rd++) {
        seed = fill_rand(x_seq, PREFILL_LEN * D_MODEL, 0.5, seed);
        for (int l = 0; l < N_LAYERS; l++) {
            int layer_off = l * MAX_SEQ * D_MODEL;
            for (int t = 0; t < PREFILL_LEN; t++) {
                double xn[D_MODEL];
                rms_norm_vec(x_seq + t * D_MODEL, layers[l].rms_attn, xn);
                double *qt = q_all + t * D_MODEL;
                double *kt = k_cache + layer_off + t * D_MODEL;
                double *vt = v_cache + layer_off + t * D_MODEL;
                matvec(layers[l].wq, xn, qt, D_MODEL, D_MODEL);
                matvec(layers[l].wk, xn, kt, D_MODEL, D_MODEL);
                matvec(layers[l].wv, xn, vt, D_MODEL, D_MODEL);
                apply_rope_vec(qt, t, cos_tbl, sin_tbl);
                apply_rope_vec(kt, t, cos_tbl, sin_tbl);
            }
            flash_attn2_prefill(
                q_all, k_cache, v_cache, l, attn_all, &tiles_computed, &tiles_skipped
            );
            for (int t = 0; t < PREFILL_LEN; t++) {
                double proj[D_MODEL], x_mid[D_MODEL];
                matvec(layers[l].wo, attn_all + t * D_MODEL, proj, D_MODEL, D_MODEL);
                for (int i = 0; i < D_MODEL; i++) x_mid[i] = x_seq[t * D_MODEL + i] + proj[i];
                swiglu_mlp_vec(&layers[l], x_mid, x_seq + t * D_MODEL);
            }
        }
        double h_cur[D_MODEL];
        for (int i = 0; i < D_MODEL; i++) h_cur[i] = x_seq[(PREFILL_LEN - 1) * D_MODEL + i];
        for (int step = 0; step < DECODE_STEPS; step++) {
            int pos = PREFILL_LEN + step;
            for (int l = 0; l < N_LAYERS; l++) {
                int layer_off = l * MAX_SEQ * D_MODEL;
                double xn[D_MODEL], qv[D_MODEL], att[D_MODEL], proj[D_MODEL], x_mid[D_MODEL];
                rms_norm_vec(h_cur, layers[l].rms_attn, xn);
                double *kt = k_cache + layer_off + pos * D_MODEL;
                double *vt = v_cache + layer_off + pos * D_MODEL;
                matvec(layers[l].wq, xn, qv, D_MODEL, D_MODEL);
                matvec(layers[l].wk, xn, kt, D_MODEL, D_MODEL);
                matvec(layers[l].wv, xn, vt, D_MODEL, D_MODEL);
                apply_rope_vec(qv, pos, cos_tbl, sin_tbl);
                apply_rope_vec(kt, pos, cos_tbl, sin_tbl);
                kv_decode_attn(qv, k_cache, v_cache, l, pos + 1, att);
                matvec(layers[l].wo, att, proj, D_MODEL, D_MODEL);
                for (int i = 0; i < D_MODEL; i++) x_mid[i] = h_cur[i] + proj[i];
                swiglu_mlp_vec(&layers[l], x_mid, h_cur);
            }
            int tok = argmax_vec(h_cur);
            tok_sum += (int64_t)tok;
            hash = fnv64_i64(hash, (int64_t)tok);
            for (int i = 0; i < D_MODEL; i++) {
                double v = h_cur[i], av = (v < 0.0) ? -v : v;
                energy_sum += v * v;
                if (av > peak_abs) peak_abs = av;
                if ((i & 7) == 0) hash = fnv64_i64(hash, round_i64(v * 1000000.0));
            }
            double bias = ((double)tok - 31.5) * 0.01;
            for (int i = 0; i < D_MODEL; i++) {
                h_cur[i] = h_cur[i] * 0.5 + bias * cos_tbl[pos * HALF_HEAD + (i % HALF_HEAD)];
            }
        }
    }

    int64_t energy_e4 = round_i64(energy_sum * 10000.0);
    int64_t peak_e6 = round_i64(peak_abs * 1000000.0);
    hash = fnv64_i64(fnv64_i64(fnv64_i64(fnv64_i64(fnv64_i64(
        hash, tok_sum), energy_e4), peak_e6), tiles_computed), tiles_skipped);

    printf(
        "transformer_flash_attn_kv layers=%d d_model=%d heads=%d d_head=%d d_ff=%d "
        "prefill=%d decode=%d tile=%dx%d rounds=%d\n",
        N_LAYERS, D_MODEL, N_HEADS, D_HEAD, D_FF,
        PREFILL_LEN, DECODE_STEPS, TILE_Q, TILE_KV, N_ROUNDS
    );
    printf(
        "result tiles_computed=%lld tiles_skipped=%lld tok_sum=%lld energy_e4=%lld "
        "peak_e6=%lld fnv64=%08x%08x\n",
        (long long)tiles_computed, (long long)tiles_skipped, (long long)tok_sum,
        (long long)energy_e4, (long long)peak_e6, hash.hi, hash.lo
    );

    for (int l = 0; l < N_LAYERS; l++) {
        free(layers[l].wq); free(layers[l].wk); free(layers[l].wv); free(layers[l].wo);
        free(layers[l].wgate); free(layers[l].wup); free(layers[l].wdown);
        free(layers[l].rms_attn); free(layers[l].rms_mlp);
    }
    free(cos_tbl); free(sin_tbl); free(k_cache); free(v_cache);
    free(x_seq); free(q_all); free(attn_all);
    return 0;
}
