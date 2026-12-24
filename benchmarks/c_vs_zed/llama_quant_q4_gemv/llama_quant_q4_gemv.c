/* Q4_0 Block-Quantized LLaMA Multi-Layer Transformer Inference Benchmark (C99 Reference).
 *
 * Architecture: Q4_0 (32 weights/block + f64 scale, 4 packed u32 words/block) GEMV
 *               + RMSNorm + RoPE(Q,K) + Multi-Head Causal Self-Attention (KV Cache)
 *               + SwiGLU FFN + Autoregressive Decoding + IEEE-754 Bit-Exact FNV-1a Logits Hash.
 * Config:       N_LAYERS=4, D=128, H=4 (d_h=32), D_ff=256, VOCAB=128, SEQ_LEN=16, scale rounds.
 * Parity:       Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    Q4_BLK = 32,
    Q4_WORDS = 4,
    D_MODEL = 128,
    N_HEADS = 4,
    D_HEAD = 32,
    HALF_DH = 16,
    D_FF = 256,
    N_LAYERS = 4,
    VOCAB = 128,
    SEQ_LEN = 16,
    D_BLKS = D_MODEL / Q4_BLK,
    FF_BLKS = D_FF / Q4_BLK,
    BLK_WQ = 0,
    BLK_WK = D_MODEL * D_BLKS,
    BLK_WV = 2 * D_MODEL * D_BLKS,
    BLK_WO = 3 * D_MODEL * D_BLKS,
    BLK_WG = 4 * D_MODEL * D_BLKS,
    BLK_WU = 4 * D_MODEL * D_BLKS + D_FF * D_BLKS,
    BLK_WD = 4 * D_MODEL * D_BLKS + 2 * D_FF * D_BLKS,
    LAYER_BLKS = 4 * D_MODEL * D_BLKS + 2 * D_FF * D_BLKS + D_MODEL * FF_BLKS,
    CLS_BLK_BASE = N_LAYERS * LAYER_BLKS,
    TOTAL_BLOCKS = CLS_BLK_BASE + VOCAB * D_BLKS,
    TOTAL_WORDS = TOTAL_BLOCKS * Q4_WORDS,
    RMS_TOTAL = (N_LAYERS * 2 + 1) * D_MODEL,
    KV_SIZE = N_LAYERS * SEQ_LEN * D_MODEL
};

static const double RMS_EPS = 1.0e-5;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    double s;
    double c;
} SinCos;

typedef struct {
    double tok_emb[VOCAB * D_MODEL];
    double rms[RMS_TOTAL];
    double rcos[SEQ_LEN * HALF_DH];
    double rsin[SEQ_LEN * HALF_DH];
    double q_scales[TOTAL_BLOCKS];
    uint32_t q_words[TOTAL_WORDS];
} Model;

typedef struct {
    double x[D_MODEL];
    double xb[D_MODEL];
    double xb2[D_MODEL];
    double q[D_MODEL];
    double hb[D_FF];
    double hb2[D_FF];
    double att[SEQ_LEN];
    double logits[VOCAB];
    double k_cache[KV_SIZE];
    double v_cache[KV_SIZE];
} InferState;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static int clamp_i(int v, int lo, int hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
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
    double p1 = 1.0 / 362880.0
        + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = (k >= 0) ? k : -k;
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

static SinCos fast_sincos(double x) {
    int64_t q = round_i64(x * 0.6366197723675814);
    double r = (x - (double)q * (3373259426.0 / 2147483648.0)) - (double)q * 6.07710050650619225e-11;
    double m = 0.0 - r * r;
    double s1 = 1.0 / 362880.0
        + m * (1.0 / 39916800.0 + m * (1.0 / 6227020800.0 + m * (1.0 / 1307674368000.0)));
    double sr = r * (1.0 + m * (1.0 / 6.0 + m * (1.0 / 120.0 + m * (1.0 / 5040.0 + m * s1))));
    double c1 = 1.0 / 3628800.0
        + m * (1.0 / 479001600.0 + m * (1.0 / 87178291200.0 + m * (1.0 / 20922789888000.0)));
    double cr = 1.0 + m * (0.5 + m * (1.0 / 24.0 + m * (1.0 / 720.0 + m * (1.0 / 40320.0 + m * c1))));
    int quad = (int)(q & 3LL);
    SinCos res;
    if (quad == 0) {
        res.s = sr;
        res.c = cr;
    } else if (quad == 1) {
        res.s = cr;
        res.c = 0.0 - sr;
    } else if (quad == 2) {
        res.s = 0.0 - sr;
        res.c = 0.0 - cr;
    } else {
        res.s = 0.0 - cr;
        res.c = sr;
    }
    return res;
}

static uint64_t fnv64_f64_range(uint64_t h, const double *a, int off, int len) {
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

static uint64_t fnv64_u32_range(uint64_t h, const uint32_t *a, int off, int len) {
    for (int i = 0; i < len; i++) {
        h = (h ^ (uint64_t)a[off + i]) * FNV64_PRIME;
    }
    return h;
}

static void init_model(Model *m) {
    int64_t s = 104729;
    for (int i = 0; i < VOCAB * D_MODEL; i++) {
        s = lcg_next(s);
        m->tok_emb[i] = (double)((s % 2001) - 1000) * 0.0005;
    }
    for (int i = 0; i < RMS_TOTAL; i++) {
        s = lcg_next(s);
        m->rms[i] = 0.9 + (double)(s % 201) * 0.001;
    }
    for (int pos = 0; pos < SEQ_LEN; pos++) {
        for (int k = 0; k < HALF_DH; k++) {
            double ang = (double)pos * fast_exp((0.0 - 9.210340371976184) * (double)(2 * k) / (double)D_HEAD);
            SinCos sc = fast_sincos(ang);
            m->rcos[pos * HALF_DH + k] = sc.c;
            m->rsin[pos * HALF_DH + k] = sc.s;
        }
    }
    double buf[Q4_BLK];
    for (int b = 0; b < TOTAL_BLOCKS; b++) {
        double amax = 0.0;
        for (int j = 0; j < Q4_BLK; j++) {
            s = lcg_next(s);
            double w = (double)((s % 2001) - 1000) * 0.00025;
            buf[j] = w;
            double aw = (w < 0.0) ? (0.0 - w) : w;
            if (aw > amax) {
                amax = aw;
            }
        }
        double scale = amax / 7.0;
        double inv = (scale > 0.0) ? (1.0 / scale) : 0.0;
        m->q_scales[b] = scale;
        for (int k = 0; k < Q4_WORDS; k++) {
            uint32_t word = 0;
            for (int lane = 0; lane < 8; lane++) {
                int q = clamp_i((int)round_i64(buf[k * 8 + lane] * inv) + 8, 0, 15);
                word |= ((uint32_t)q << (lane * 4));
            }
            m->q_words[b * Q4_WORDS + k] = word;
        }
    }
}

static void rmsnorm(double *out, const double *x, const double *w, int w_off, int n) {
    double ss = 0.0;
    for (int i = 0; i < n; i++) {
        ss = ss + x[i] * x[i];
    }
    double inv = 1.0 / sqrt(ss / (double)n + RMS_EPS);
    for (int i = 0; i < n; i++) {
        out[i] = x[i] * inv * w[w_off + i];
    }
}

static double dot8(uint32_t word, const double *x, int xb) {
    double s = (double)((int)(word & 15U) - 8) * x[xb];
    s = s + (double)((int)((word >> 4) & 15U) - 8) * x[xb + 1];
    s = s + (double)((int)((word >> 8) & 15U) - 8) * x[xb + 2];
    s = s + (double)((int)((word >> 12) & 15U) - 8) * x[xb + 3];
    s = s + (double)((int)((word >> 16) & 15U) - 8) * x[xb + 4];
    s = s + (double)((int)((word >> 20) & 15U) - 8) * x[xb + 5];
    s = s + (double)((int)((word >> 24) & 15U) - 8) * x[xb + 6];
    s = s + (double)((int)((word >> 28) & 15U) - 8) * x[xb + 7];
    return s;
}

static void q4_gemv(double *out, int out_off, const double *x, const Model *m,
                    int blk_base, int rows, int cols) {
    int n_blks = cols / Q4_BLK;
    for (int r = 0; r < rows; r++) {
        int row_blk = blk_base + r * n_blks;
        double acc = 0.0;
        for (int b = 0; b < n_blks; b++) {
            int blk = row_blk + b;
            double d = m->q_scales[blk];
            int wbase = blk * Q4_WORDS;
            int xbase = b * Q4_BLK;
            double bdot = 0.0;
            for (int k = 0; k < Q4_WORDS; k++) {
                bdot = bdot + dot8(m->q_words[wbase + k], x, xbase + k * 8);
            }
            acc = acc + d * bdot;
        }
        out[out_off + r] = acc;
    }
}

static void apply_rope(double *vec, int off, const double *rcos, const double *rsin, int pos) {
    int rbase = pos * HALF_DH;
    for (int h = 0; h < N_HEADS; h++) {
        int hbase = off + h * D_HEAD;
        for (int k = 0; k < HALF_DH; k++) {
            double c = rcos[rbase + k];
            double s = rsin[rbase + k];
            int i0 = hbase + k * 2;
            int i1 = i0 + 1;
            double v0 = vec[i0];
            double v1 = vec[i1];
            vec[i0] = v0 * c - v1 * s;
            vec[i1] = v0 * s + v1 * c;
        }
    }
}

static void multi_head_attn(InferState *st, int layer, int pos) {
    double inv_sqrt_dh = 1.0 / sqrt((double)D_HEAD);
    int lbase = layer * SEQ_LEN * D_MODEL;
    for (int h = 0; h < N_HEADS; h++) {
        int hoff = h * D_HEAD;
        double max_s = -1.0e30;
        for (int t = 0; t <= pos; t++) {
            int koff = lbase + t * D_MODEL + hoff;
            double dot = 0.0;
            for (int d = 0; d < D_HEAD; d++) {
                dot = dot + st->q[hoff + d] * st->k_cache[koff + d];
            }
            double sc = dot * inv_sqrt_dh;
            st->att[t] = sc;
            if (sc > max_s) {
                max_s = sc;
            }
        }
        double sum_e = 0.0;
        for (int t = 0; t <= pos; t++) {
            double e = fast_exp(st->att[t] - max_s);
            st->att[t] = e;
            sum_e = sum_e + e;
        }
        double inv_sum = 1.0 / sum_e;
        for (int t = 0; t <= pos; t++) {
            st->att[t] = st->att[t] * inv_sum;
        }
        for (int d = 0; d < D_HEAD; d++) {
            double acc = 0.0;
            for (int t = 0; t <= pos; t++) {
                acc = acc + st->att[t] * st->v_cache[lbase + t * D_MODEL + hoff + d];
            }
            st->xb[hoff + d] = acc;
        }
    }
}

static void forward_token(InferState *st, const Model *m, int tok, int pos) {
    int eoff = tok * D_MODEL;
    for (int i = 0; i < D_MODEL; i++) {
        st->x[i] = m->tok_emb[eoff + i];
    }
    for (int l = 0; l < N_LAYERS; l++) {
        int lb = l * LAYER_BLKS;
        int kv_off = (l * SEQ_LEN + pos) * D_MODEL;
        rmsnorm(st->xb, st->x, m->rms, l * 2 * D_MODEL, D_MODEL);
        q4_gemv(st->q, 0, st->xb, m, lb + BLK_WQ, D_MODEL, D_MODEL);
        q4_gemv(st->k_cache, kv_off, st->xb, m, lb + BLK_WK, D_MODEL, D_MODEL);
        q4_gemv(st->v_cache, kv_off, st->xb, m, lb + BLK_WV, D_MODEL, D_MODEL);
        apply_rope(st->q, 0, m->rcos, m->rsin, pos);
        apply_rope(st->k_cache, kv_off, m->rcos, m->rsin, pos);
        multi_head_attn(st, l, pos);
        q4_gemv(st->xb2, 0, st->xb, m, lb + BLK_WO, D_MODEL, D_MODEL);
        for (int i = 0; i < D_MODEL; i++) {
            st->x[i] = st->x[i] + st->xb2[i];
        }
        rmsnorm(st->xb, st->x, m->rms, (l * 2 + 1) * D_MODEL, D_MODEL);
        q4_gemv(st->hb, 0, st->xb, m, lb + BLK_WG, D_FF, D_MODEL);
        q4_gemv(st->hb2, 0, st->xb, m, lb + BLK_WU, D_FF, D_MODEL);
        for (int i = 0; i < D_FF; i++) {
            double g = st->hb[i];
            double silu = g / (1.0 + fast_exp(0.0 - g));
            st->hb[i] = silu * st->hb2[i];
        }
        q4_gemv(st->xb2, 0, st->hb, m, lb + BLK_WD, D_MODEL, D_FF);
        for (int i = 0; i < D_MODEL; i++) {
            st->x[i] = st->x[i] + st->xb2[i];
        }
    }
    rmsnorm(st->xb, st->x, m->rms, N_LAYERS * 2 * D_MODEL, D_MODEL);
    q4_gemv(st->logits, 0, st->xb, m, CLS_BLK_BASE, VOCAB, D_MODEL);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    static Model model;
    static InferState st;
    init_model(&model);
    uint64_t q4_h = fnv64_f64_range(FNV64_OFFSET, model.q_scales, 0, TOTAL_BLOCKS);
    q4_h = fnv64_u32_range(q4_h, model.q_words, 0, TOTAL_WORDS);
    uint64_t logits_h = FNV64_OFFSET;
    int64_t tok_sum = 0;
    int last_tok = 0;
    double last_max = 0.0;
    double last_norm = 0.0;
    for (int r = 0; r < scale; r++) {
        memset(st.k_cache, 0, sizeof(st.k_cache));
        memset(st.v_cache, 0, sizeof(st.v_cache));
        int tok = (r * 17 + 3) % VOCAB;
        for (int pos = 0; pos < SEQ_LEN; pos++) {
            forward_token(&st, &model, tok, pos);
            logits_h = fnv64_f64_range(logits_h, st.logits, 0, VOCAB);
            int best = 0;
            double best_v = st.logits[0];
            for (int v = 1; v < VOCAB; v++) {
                if (st.logits[v] > best_v) {
                    best_v = st.logits[v];
                    best = v;
                }
            }
            tok_sum += best;
            last_tok = best;
            last_max = best_v;
            tok = best;
        }
    }
    double ss = 0.0;
    for (int v = 0; v < VOCAB; v++) {
        ss = ss + st.logits[v] * st.logits[v];
    }
    last_norm = sqrt(ss);
    printf("llama_quant_q4_gemv scale=%d rounds=%d tokens=%d layers=%d D=%d H=%d D_ff=%d vocab=%d q4_blocks=%d\n",
           scale, scale, scale * SEQ_LEN, N_LAYERS, D_MODEL, N_HEADS, D_FF, VOCAB, TOTAL_BLOCKS);
    printf("tokens tok_sum=%lld last_tok=%d last_max_e6=%lld last_norm_e6=%lld\n",
           (long long)tok_sum, last_tok,
           (long long)round_i64(last_max * 1.0e6), (long long)round_i64(last_norm * 1.0e6));
    printf("checksums q4_fnv64=%016llx logits_fnv64=%016llx\n",
           (unsigned long long)q4_h, (unsigned long long)logits_h);
    return 0;
}
