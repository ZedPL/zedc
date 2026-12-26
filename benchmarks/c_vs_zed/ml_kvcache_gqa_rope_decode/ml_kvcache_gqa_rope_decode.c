/*
 * Grouped-Query Attention (8 Q-heads, 2 KV-heads, d=64) with RoPE and
 * Incremental KV-Cache Autoregressive Decode Benchmark (Strict C99).
 *
 * Deterministic workload (fixed LCG seeds, zero external inputs):
 *   - D_MODEL = 512 (8 Q-heads x head_dim 64), KV_DIM = 128 (2 KV-heads x 64)
 *   - Precomputed RoPE cos/sin tables (theta = 10000) across 256 decode steps
 *   - 256 autoregressive steps: token+residual blend -> RMSNorm -> Q/K/V
 *     projections -> RoPE rotation on Q and K -> incremental KV-cache append ->
 *     grouped-query causal attention (4 Q-heads per KV-head) with numerically
 *     stable softmax -> output projection + residual -> vocab argmax decode
 *   - Strict non-contracting IEEE-754 f64 arithmetic (-ffp-contract=off)
 *   - Exact IEEE-754 bit-cast uint64 FNV-1a checksum and bit-cast sum output
 *
 * Bit-exact parity with Pure Zed (`ml_kvcache_gqa_rope_decode.zed`).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_Q_HEADS = 8,
    N_KV_HEADS = 2,
    GQA_GROUP = 4,
    HEAD_DIM = 64,
    HALF_HD = 32,
    D_MODEL = 512,
    KV_DIM = 128,
    DECODE_STEPS = 256,
    VOCAB_SIZE = 64,
    ROPE_TBL_LEN = DECODE_STEPS * HALF_HD,
    KV_CACHE_LEN = DECODE_STEPS * KV_DIM
};

static const double RMS_EPS = 1.0e-6;
static const double INV_D_MODEL = 1.0 / 512.0;
static const double INV_SQRT_D = 0.125;
static const double ROPE_LN_BASE = 9.21034037197618273607;
static const double PIO2_HI = 1.57079632673412561417;
static const double PIO2_LO = 6.07710050650619224932e-11;
static const double INV_PIO2 = 0.63661977236758134308;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;

typedef struct {
    double *rms_w;
    double *wq;
    double *wk;
    double *wv;
    double *wo;
    double *emb;
    double *lm_head;
    double *rope_cos;
    double *rope_sin;
} Model;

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

static void fast_sincos(double theta, double *out_cos, double *out_sin) {
    int64_t k = round_i64(theta * INV_PIO2);
    double r = theta - (double)k * PIO2_HI - (double)k * PIO2_LO;
    double r2 = r * r;
    double sr_hi = 1.0 / 362880.0
                   + r2 * (-1.0 / 39916800.0 + r2 * (1.0 / 6227020800.0));
    double sr = r * (1.0 + r2 * (-1.0 / 6.0
                                 + r2 * (1.0 / 120.0
                                         + r2 * (-1.0 / 5040.0 + r2 * sr_hi))));
    double cr_hi = 1.0 / 40320.0
                   + r2 * (-1.0 / 3628800.0 + r2 * (1.0 / 479001600.0));
    double cr = 1.0 + r2 * (-0.5
                            + r2 * (1.0 / 24.0
                                    + r2 * (-1.0 / 720.0 + r2 * cr_hi)));
    int64_t q = k & 3LL;
    if (q == 0) {
        *out_cos = cr;
        *out_sin = sr;
    } else if (q == 1) {
        *out_cos = 0.0 - sr;
        *out_sin = cr;
    } else if (q == 2) {
        *out_cos = 0.0 - cr;
        *out_sin = 0.0 - sr;
    } else {
        *out_cos = sr;
        *out_sin = 0.0 - cr;
    }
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

static int64_t fill_weights(double *dst, int n, int64_t seed, double scale) {
    int64_t s = seed;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        double u = (double)(s & 65535LL) * (1.0 / 32768.0) - 1.0;
        dst[i] = u * scale;
    }
    return s;
}

static void init_model(Model *m) {
    int64_t s = 42197LL;
    for (int i = 0; i < D_MODEL; i++) {
        s = lcg_next(s);
        double u = (double)(s & 4095LL) * (1.0 / 4096.0);
        m->rms_w[i] = 0.85 + u * 0.30;
    }
    s = fill_weights(m->wq, D_MODEL * D_MODEL, s, 0.03125);
    s = fill_weights(m->wk, KV_DIM * D_MODEL, s, 0.03125);
    s = fill_weights(m->wv, KV_DIM * D_MODEL, s, 0.03125);
    s = fill_weights(m->wo, D_MODEL * D_MODEL, s, 0.03125);
    s = fill_weights(m->emb, VOCAB_SIZE * D_MODEL, s, 0.125);
    (void)fill_weights(m->lm_head, VOCAB_SIZE * D_MODEL, s, 0.0625);

    double inv_freq[HALF_HD];
    for (int j = 0; j < HALF_HD; j++) {
        double exponent = 0.0 - ROPE_LN_BASE * (double)(2 * j) / (double)HEAD_DIM;
        inv_freq[j] = fast_exp(exponent);
    }
    for (int pos = 0; pos < DECODE_STEPS; pos++) {
        for (int j = 0; j < HALF_HD; j++) {
            double c = 0.0;
            double sn = 0.0;
            fast_sincos((double)pos * inv_freq[j], &c, &sn);
            m->rope_cos[pos * HALF_HD + j] = c;
            m->rope_sin[pos * HALF_HD + j] = sn;
        }
    }
}

static void matvec(const double *w, const double *x, double *y, int rows, int cols) {
    for (int r = 0; r < rows; r++) {
        const double *wr = w + r * cols;
        double acc = 0.0;
        for (int c = 0; c < cols; c++) {
            acc = acc + wr[c] * x[c];
        }
        y[r] = acc;
    }
}

static void apply_rope(
    double *vec,
    const double *rc,
    const double *rs,
    int n_heads,
    int pos
) {
    int toff = pos * HALF_HD;
    for (int h = 0; h < n_heads; h++) {
        int base = h * HEAD_DIM;
        for (int j = 0; j < HALF_HD; j++) {
            double c = rc[toff + j];
            double s = rs[toff + j];
            double a = vec[base + 2 * j];
            double b = vec[base + 2 * j + 1];
            vec[base + 2 * j] = a * c - b * s;
            vec[base + 2 * j + 1] = a * s + b * c;
        }
    }
}

static void gqa_attention_step(
    const double *q,
    const double *k_cache,
    const double *v_cache,
    double *attn_out,
    double *scores,
    double *probs,
    int pos
) {
    int seq_len = pos + 1;
    for (int qh = 0; qh < N_Q_HEADS; qh++) {
        int kvh = qh / GQA_GROUP;
        int q_base = qh * HEAD_DIM;
        double max_s = -1.0e30;
        for (int t = 0; t < seq_len; t++) {
            int k_base = t * KV_DIM + kvh * HEAD_DIM;
            double dot = 0.0;
            for (int d = 0; d < HEAD_DIM; d++) {
                dot = dot + q[q_base + d] * k_cache[k_base + d];
            }
            double sc = dot * INV_SQRT_D;
            scores[t] = sc;
            if (sc > max_s) {
                max_s = sc;
            }
        }
        double sum_p = 0.0;
        for (int t = 0; t < seq_len; t++) {
            double p = fast_exp(scores[t] - max_s);
            probs[t] = p;
            sum_p = sum_p + p;
        }
        double inv_p = 1.0 / sum_p;
        for (int d = 0; d < HEAD_DIM; d++) {
            double acc = 0.0;
            for (int t = 0; t < seq_len; t++) {
                double w = probs[t] * inv_p;
                acc = acc + w * v_cache[t * KV_DIM + kvh * HEAD_DIM + d];
            }
            attn_out[q_base + d] = acc;
        }
    }
}

int main(void) {
    Model m;
    m.rms_w = (double *)calloc((size_t)D_MODEL, sizeof(double));
    m.wq = (double *)calloc((size_t)(D_MODEL * D_MODEL), sizeof(double));
    m.wk = (double *)calloc((size_t)(KV_DIM * D_MODEL), sizeof(double));
    m.wv = (double *)calloc((size_t)(KV_DIM * D_MODEL), sizeof(double));
    m.wo = (double *)calloc((size_t)(D_MODEL * D_MODEL), sizeof(double));
    m.emb = (double *)calloc((size_t)(VOCAB_SIZE * D_MODEL), sizeof(double));
    m.lm_head = (double *)calloc((size_t)(VOCAB_SIZE * D_MODEL), sizeof(double));
    m.rope_cos = (double *)calloc((size_t)ROPE_TBL_LEN, sizeof(double));
    m.rope_sin = (double *)calloc((size_t)ROPE_TBL_LEN, sizeof(double));

    double *k_cache = (double *)calloc((size_t)KV_CACHE_LEN, sizeof(double));
    double *v_cache = (double *)calloc((size_t)KV_CACHE_LEN, sizeof(double));
    double *x = (double *)calloc((size_t)D_MODEL, sizeof(double));
    double *xn = (double *)calloc((size_t)D_MODEL, sizeof(double));
    double *q = (double *)calloc((size_t)D_MODEL, sizeof(double));
    double *k = (double *)calloc((size_t)KV_DIM, sizeof(double));
    double *v = (double *)calloc((size_t)KV_DIM, sizeof(double));
    double *attn_out = (double *)calloc((size_t)D_MODEL, sizeof(double));
    double *proj_o = (double *)calloc((size_t)D_MODEL, sizeof(double));
    double *logits = (double *)calloc((size_t)VOCAB_SIZE, sizeof(double));
    double *scores = (double *)calloc((size_t)DECODE_STEPS, sizeof(double));
    double *probs = (double *)calloc((size_t)DECODE_STEPS, sizeof(double));

    if (!m.rms_w || !m.wq || !m.wk || !m.wv || !m.wo || !m.emb || !m.lm_head
        || !m.rope_cos || !m.rope_sin || !k_cache || !v_cache || !x || !xn
        || !q || !k || !v || !attn_out || !proj_o || !logits || !scores || !probs) {
        return 1;
    }

    init_model(&m);

    int cur_tok = 7;
    int64_t tok_sum = 0;
    double top_logit_sum = 0.0;
    uint64_t fnv = FNV64_OFFSET;

    for (int pos = 0; pos < DECODE_STEPS; pos++) {
        int ebase = cur_tok * D_MODEL;
        if (pos == 0) {
            for (int i = 0; i < D_MODEL; i++) {
                x[i] = m.emb[ebase + i];
            }
        } else {
            for (int i = 0; i < D_MODEL; i++) {
                x[i] = 0.5 * x[i] + 0.5 * m.emb[ebase + i];
            }
        }

        double ss = 0.0;
        for (int i = 0; i < D_MODEL; i++) {
            ss = ss + x[i] * x[i];
        }
        double inv_rms = 1.0 / sqrt(ss * INV_D_MODEL + RMS_EPS);
        for (int i = 0; i < D_MODEL; i++) {
            xn[i] = x[i] * inv_rms * m.rms_w[i];
        }

        matvec(m.wq, xn, q, D_MODEL, D_MODEL);
        matvec(m.wk, xn, k, KV_DIM, D_MODEL);
        matvec(m.wv, xn, v, KV_DIM, D_MODEL);

        apply_rope(q, m.rope_cos, m.rope_sin, N_Q_HEADS, pos);
        apply_rope(k, m.rope_cos, m.rope_sin, N_KV_HEADS, pos);

        int kv_off = pos * KV_DIM;
        for (int i = 0; i < KV_DIM; i++) {
            k_cache[kv_off + i] = k[i];
            v_cache[kv_off + i] = v[i];
        }

        gqa_attention_step(q, k_cache, v_cache, attn_out, scores, probs, pos);
        matvec(m.wo, attn_out, proj_o, D_MODEL, D_MODEL);
        for (int i = 0; i < D_MODEL; i++) {
            x[i] = x[i] + proj_o[i];
        }

        matvec(m.lm_head, x, logits, VOCAB_SIZE, D_MODEL);
        int best_tok = 0;
        double best_val = logits[0];
        for (int t = 1; t < VOCAB_SIZE; t++) {
            if (logits[t] > best_val) {
                best_val = logits[t];
                best_tok = t;
            }
        }

        tok_sum += (int64_t)best_tok;
        top_logit_sum = top_logit_sum + best_val;
        fnv = fnv64_mix_u64(fnv, (uint64_t)best_tok);
        fnv = fnv64_mix_u64(fnv, f64_to_u64_bits(best_val));
        cur_tok = best_tok;
    }

    fnv = fnv64_f64_slice(fnv, x, D_MODEL);
    fnv = fnv64_f64_slice(fnv, k_cache, KV_CACHE_LEN);
    fnv = fnv64_f64_slice(fnv, v_cache, KV_CACHE_LEN);

    uint64_t logit_bits = f64_to_u64_bits(top_logit_sum);
    printf("ml_kvcache_gqa_rope_decode qh=%d kvh=%d d=%d steps=%d tok_sum=%lld "
           "last_tok=%d top_logit_bits=%016llx checksum=%016llx\n",
           N_Q_HEADS, N_KV_HEADS, HEAD_DIM, DECODE_STEPS,
           (long long)tok_sum, cur_tok,
           (unsigned long long)logit_bits,
           (unsigned long long)fnv);

    free(m.rms_w);
    free(m.wq);
    free(m.wk);
    free(m.wv);
    free(m.wo);
    free(m.emb);
    free(m.lm_head);
    free(m.rope_cos);
    free(m.rope_sin);
    free(k_cache);
    free(v_cache);
    free(x);
    free(xn);
    free(q);
    free(k);
    free(v);
    free(attn_out);
    free(proj_o);
    free(logits);
    free(scores);
    free(probs);
    return 0;
}
