/*
 * Deterministic Byte-Pair Encoding (BPE) Vocabulary Merge Trainer +
 * Greedy / Beam-Search Log-Prob Sequence Decoder with Length Penalty &
 * No-Repeat 3-Gram Blocking Benchmark (C99 Reference).
 *
 * Pure deterministic computation, fixed PRNG seed, zero UB, bit-exact parity
 * with Pure-Zed (`ml_beam_search_bpe_tok.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BASE_VOCAB 256
#define NUM_MERGES 192
#define BOS_TOK 448
#define EOS_TOK 449
#define VOCAB_SIZE 450

#define DOC_BYTES 512
#define PROMPT_BYTES 80
#define TRAIN_DOCS_PER_SCALE 24
#define PROMPTS_PER_SCALE 120

#define WT_HT_CAP 4096
#define WT_HT_MASK 4095
#define PM_CAP 16384
#define PM_MASK 16383
#define RK_CAP 1024
#define RK_MASK 1023

#define D_EMB 24
#define POS_PERIOD 16
#define BEAM_WIDTH 4
#define MAX_DECODE_STEPS 24
#define MAX_HIST 128
#define NGRAM_N 3

#define LP_ALPHA 0.7
#define NEG_INF (-1.0e30)

typedef struct {
    int *ts;
    int ts_len;
    int ts_cap;
    int *of;
    int *ln;
    int *fq;
    int n_words;
    int w_cap;
    int ht[WT_HT_CAP];
} WordTable;

typedef struct {
    int st[PM_CAP];
    int64_t ky[PM_CAP];
    int ct[PM_CAP];
    int ac[PM_CAP];
    int na;
} PairMap;

typedef struct {
    int ml[NUM_MERGES];
    int mr[NUM_MERGES];
    int mf[NUM_MERGES];
    int n;
    int64_t rk[RK_CAP];
    int rv[RK_CAP];
} Vocab;

typedef struct {
    double emb[VOCAB_SIZE * D_EMB];
    double bias[VOCAB_SIZE];
    double pos[POS_PERIOD * D_EMB];
    double lp_tab[MAX_DECODE_STEPS + 1];
} Model;

typedef struct {
    int64_t hi;
    int64_t lo;
} Fnv64;

static int64_t xs32(int64_t s) {
    int64_t a = (s ^ ((s << 13) & 0xffffffffLL)) & 0xffffffffLL;
    int64_t b = a ^ (a >> 17);
    return (b ^ ((b << 5) & 0xffffffffLL)) & 0xffffffffLL;
}

static Fnv64 fnv_u32(Fnv64 f, int64_t v) {
    int64_t hi = f.hi;
    int64_t lo = f.lo;
    for (int i = 0; i < 4; i++) {
        int64_t xlo = lo ^ ((v >> (i * 8)) & 255LL);
        int64_t plo = xlo * 435LL;
        hi = (hi * 435LL + (plo >> 32) + ((xlo & 16777215LL) << 8)) & 0xffffffffLL;
        lo = plo & 0xffffffffLL;
    }
    Fnv64 out = {hi, lo};
    return out;
}

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0) -
               (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 +
                r * (1.0 / 3628800.0 +
                     r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 +
                r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) {
            sc *= base;
        }
        base *= base;
        e >>= 1;
    }
    return p * sc;
}

static double fast_ln(double x) {
    if (x <= 0.0) {
        return NEG_INF;
    }
    double m = x;
    int64_t k = 0;
    while (m > 1.4142135623730951) {
        m *= 0.5;
        k += 1;
    }
    while (m < 0.7071067811865476) {
        m *= 2.0;
        k -= 1;
    }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double poly = 1.0 +
                  t2 * (1.0 / 3.0 +
                        t2 * (1.0 / 5.0 +
                              t2 * (1.0 / 7.0 +
                                    t2 * (1.0 / 9.0 +
                                          t2 * (1.0 / 11.0 + t2 * (1.0 / 13.0))))));
    return 2.0 * t * poly + (double)k * 0.69314718055994530942;
}

static double fast_tanh(double x) {
    if (x > 18.0) {
        return 1.0;
    }
    if (x < -18.0) {
        return -1.0;
    }
    double e = fast_exp(2.0 * x);
    return (e - 1.0) / (e + 1.0);
}

static const char *phrase_at(int p) {
    switch (p) {
        case 0: return " beam search expands top hypotheses with length penalty";
        case 1: return " byte pair encoding merges frequent adjacent token pairs";
        case 2: return " no repeat trigram blocking prevents degenerate loops\n";
        case 3: return " log softmax normalizes logits into exact log probs ";
        case 4: return " sequence decoder tracks hidden state and eos tokens ";
        case 5: return " vocabulary merge table maps left right pairs to rank\n";
        case 6: return " deterministic prng seed guarantees bit exact checksums";
        case 7: return " subword embeddings blend child token representations ";
        case 8: return " prefix context initializes recurrent decoder hidden ";
        case 9: return " alpha=0.70 beam_width=4 max_steps=24 ngram_block=3\n";
        case 10: return " roundtrip decode expands merged ids back into bytes ";
        case 11: return " candidate ranking orders by length normalized score ";
        case 12: return " transformer language model emits next token logits\n";
        case 13: return " compression ratio improves as common subwords merge ";
        case 14: return " greedy decoding selects highest probability token ";
        default: return " token_id=256 merge_rank=192 vocab_size=450 eos=449\n";
    }
}

static void gen_doc(int doc_id, int is_prompt, int n_bytes, uint8_t *out) {
    int64_t seed = (int64_t)(is_prompt ? 0x51a7c3d1u : 0x9e3779b9u) ^
                   (((int64_t)(doc_id + 1) * 2654435761LL) & 0xffffffffLL);
    if (seed == 0) {
        seed = 1;
    }
    int pos = 0;
    while (pos < n_bytes) {
        seed = xs32(seed);
        const char *ph = phrase_at((int)(seed & 15LL));
        for (int i = 0; ph[i] != '\0' && pos < n_bytes; i++) {
            out[pos++] = (uint8_t)ph[i];
        }
        if (pos < n_bytes) {
            seed = xs32(seed);
            int num = (int)(seed % 1000LL);
            int d2 = num / 100;
            int d1 = (num / 10) % 10;
            int d0 = num % 10;
            if (pos < n_bytes) out[pos++] = (uint8_t)('0' + d2);
            if (pos < n_bytes) out[pos++] = (uint8_t)('0' + d1);
            if (pos < n_bytes) out[pos++] = (uint8_t)('0' + d0);
        }
    }
}

static int is_alnum_byte(int b) {
    return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') ||
           (b >= '0' && b <= '9') || b == '_';
}

static int pretokenize(const uint8_t *doc, int n_bytes, int *offs, int *lens) {
    int n = 0;
    int i = 0;
    while (i < n_bytes) {
        int start = i;
        int b = doc[i];
        if (b == ' ') {
            i++;
            if (i < n_bytes && is_alnum_byte(doc[i])) {
                while (i < n_bytes && is_alnum_byte(doc[i])) {
                    i++;
                }
            } else {
                while (i < n_bytes && doc[i] == ' ') {
                    i++;
                }
            }
        } else if (is_alnum_byte(b)) {
            while (i < n_bytes && is_alnum_byte(doc[i])) {
                i++;
            }
        } else {
            i++;
            while (i < n_bytes && !is_alnum_byte(doc[i]) && doc[i] != ' ' &&
                   (i - start) < 4) {
                i++;
            }
        }
        offs[n] = start;
        lens[n] = i - start;
        n++;
    }
    return n;
}

static int64_t hash_bytes(const uint8_t *doc, int off, int len) {
    int64_t h = 2166136261LL;
    for (int i = 0; i < len; i++) {
        h = ((h ^ (int64_t)doc[off + i]) * 16777619LL) & 0xffffffffLL;
    }
    return h;
}

static void wt_init(WordTable *wt) {
    wt->ts_cap = 16384;
    wt->ts = (int *)malloc((size_t)wt->ts_cap * sizeof(int));
    wt->ts_len = 0;
    wt->w_cap = 2048;
    wt->of = (int *)malloc((size_t)wt->w_cap * sizeof(int));
    wt->ln = (int *)malloc((size_t)wt->w_cap * sizeof(int));
    wt->fq = (int *)malloc((size_t)wt->w_cap * sizeof(int));
    wt->n_words = 0;
    for (int i = 0; i < WT_HT_CAP; i++) {
        wt->ht[i] = -1;
    }
}

static void wt_free(WordTable *wt) {
    free(wt->ts);
    free(wt->of);
    free(wt->ln);
    free(wt->fq);
}

static void wt_add_chunk(WordTable *wt, const uint8_t *doc, int off, int len) {
    int slot = (int)(hash_bytes(doc, off, len) & WT_HT_MASK);
    while (1) {
        int wid = wt->ht[slot];
        if (wid < 0) {
            if (wt->n_words == wt->w_cap) {
                wt->w_cap *= 2;
                wt->of = (int *)realloc(wt->of, (size_t)wt->w_cap * sizeof(int));
                wt->ln = (int *)realloc(wt->ln, (size_t)wt->w_cap * sizeof(int));
                wt->fq = (int *)realloc(wt->fq, (size_t)wt->w_cap * sizeof(int));
            }
            while (wt->ts_len + len > wt->ts_cap) {
                wt->ts_cap *= 2;
                wt->ts = (int *)realloc(wt->ts, (size_t)wt->ts_cap * sizeof(int));
            }
            int nw = wt->n_words;
            wt->of[nw] = wt->ts_len;
            wt->ln[nw] = len;
            wt->fq[nw] = 1;
            for (int i = 0; i < len; i++) {
                wt->ts[wt->ts_len + i] = (int)doc[off + i];
            }
            wt->ts_len += len;
            wt->n_words = nw + 1;
            wt->ht[slot] = nw;
            return;
        }
        if (wt->ln[wid] == len) {
            int eq = 1;
            int woff = wt->of[wid];
            for (int i = 0; i < len; i++) {
                if (wt->ts[woff + i] != (int)doc[off + i]) {
                    eq = 0;
                    break;
                }
            }
            if (eq) {
                wt->fq[wid] += 1;
                return;
            }
        }
        slot = (slot + 1) & WT_HT_MASK;
    }
}

static int64_t pair_key(int a, int b) {
    return ((int64_t)a << 16) | (int64_t)b;
}

static int pair_slot(int64_t k, int mask) {
    int64_t h = ((k ^ (k >> 13)) * 2654435761LL) & 0xffffffffLL;
    return (int)(h & mask);
}

static void pm_add(PairMap *pm, int stamp, int64_t key, int delta) {
    int slot = pair_slot(key, PM_MASK);
    while (1) {
        if (pm->st[slot] != stamp) {
            pm->st[slot] = stamp;
            pm->ky[slot] = key;
            pm->ct[slot] = delta;
            pm->ac[pm->na++] = slot;
            return;
        }
        if (pm->ky[slot] == key) {
            pm->ct[slot] += delta;
            return;
        }
        slot = (slot + 1) & PM_MASK;
    }
}

static void vocab_rk_insert(Vocab *v, int a, int b, int rank) {
    int64_t key = pair_key(a, b);
    int slot = pair_slot(key, RK_MASK);
    while (v->rk[slot] >= 0) {
        slot = (slot + 1) & RK_MASK;
    }
    v->rk[slot] = key;
    v->rv[slot] = rank;
}

static int vocab_rk_lookup(const Vocab *v, int a, int b) {
    int64_t key = pair_key(a, b);
    int slot = pair_slot(key, RK_MASK);
    while (1) {
        int64_t k = v->rk[slot];
        if (k < 0) {
            return -1;
        }
        if (k == key) {
            return v->rv[slot];
        }
        slot = (slot + 1) & RK_MASK;
    }
}

static int train_bpe(WordTable *wt, Vocab *v) {
    v->n = 0;
    for (int i = 0; i < RK_CAP; i++) {
        v->rk[i] = -1;
        v->rv[i] = -1;
    }
    PairMap *pm = (PairMap *)calloc(1, sizeof(PairMap));
    int total_merges = 0;
    for (int m = 0; m < NUM_MERGES; m++) {
        int stamp = m + 1;
        pm->na = 0;
        for (int w = 0; w < wt->n_words; w++) {
            int wlen = wt->ln[w];
            if (wlen < 2) {
                continue;
            }
            int woff = wt->of[w];
            int wfq = wt->fq[w];
            for (int i = 0; i + 1 < wlen; i++) {
                pm_add(pm, stamp, pair_key(wt->ts[woff + i], wt->ts[woff + i + 1]), wfq);
            }
        }
        int best_ct = 1;
        int best_a = 1000000;
        int best_b = 1000000;
        for (int i = 0; i < pm->na; i++) {
            int slot = pm->ac[i];
            int ct = pm->ct[slot];
            int64_t k = pm->ky[slot];
            int a = (int)(k >> 16);
            int b = (int)(k & 65535LL);
            if (ct > best_ct ||
                (ct == best_ct && (a < best_a || (a == best_a && b < best_b)))) {
                best_ct = ct;
                best_a = a;
                best_b = b;
            }
        }
        if (best_ct < 2) {
            break;
        }
        int new_id = BASE_VOCAB + m;
        v->ml[m] = best_a;
        v->mr[m] = best_b;
        v->mf[m] = best_ct;
        v->n = m + 1;
        vocab_rk_insert(v, best_a, best_b, m);
        for (int w = 0; w < wt->n_words; w++) {
            int wlen = wt->ln[w];
            if (wlen < 2) {
                continue;
            }
            int woff = wt->of[w];
            int r = 0;
            int out_i = 0;
            int merged_here = 0;
            while (r < wlen) {
                if (r + 1 < wlen && wt->ts[woff + r] == best_a &&
                    wt->ts[woff + r + 1] == best_b) {
                    wt->ts[woff + out_i] = new_id;
                    out_i++;
                    r += 2;
                    merged_here++;
                } else {
                    wt->ts[woff + out_i] = wt->ts[woff + r];
                    out_i++;
                    r++;
                }
            }
            if (merged_here > 0) {
                wt->ln[w] = out_i;
                total_merges += merged_here * wt->fq[w];
            }
        }
    }
    free(pm);
    return total_merges;
}

static int bpe_encode_chunk(const Vocab *v, const uint8_t *doc, int off, int len, int *work) {
    for (int i = 0; i < len; i++) {
        work[i] = (int)doc[off + i];
    }
    int cur_len = len;
    while (cur_len >= 2) {
        int best_rank = 1000000;
        int best_a = -1;
        int best_b = -1;
        for (int i = 0; i + 1 < cur_len; i++) {
            int rk = vocab_rk_lookup(v, work[i], work[i + 1]);
            if (rk >= 0 && rk < best_rank) {
                best_rank = rk;
                best_a = work[i];
                best_b = work[i + 1];
            }
        }
        if (best_rank == 1000000) {
            break;
        }
        int new_id = BASE_VOCAB + best_rank;
        int r = 0;
        int w = 0;
        while (r < cur_len) {
            if (r + 1 < cur_len && work[r] == best_a && work[r + 1] == best_b) {
                work[w++] = new_id;
                r += 2;
            } else {
                work[w++] = work[r++];
            }
        }
        cur_len = w;
    }
    return cur_len;
}

static int bpe_decode_tokens(const Vocab *v, const int *toks, int n_toks,
                             uint8_t *out_bytes, int max_out) {
    int stk[1024];
    int out_n = 0;
    for (int i = 0; i < n_toks; i++) {
        int t = toks[i];
        if (t < 0 || t >= BASE_VOCAB + v->n) {
            continue;
        }
        int sp = 0;
        stk[sp++] = t;
        while (sp > 0) {
            int cur = stk[--sp];
            if (cur < BASE_VOCAB) {
                if (out_n < max_out) {
                    out_bytes[out_n++] = (uint8_t)cur;
                }
            } else {
                int r = cur - BASE_VOCAB;
                if (sp + 2 <= 1024) {
                    stk[sp++] = v->mr[r];
                    stk[sp++] = v->ml[r];
                }
            }
        }
    }
    return out_n;
}

static void init_model(const Vocab *v, Model *m) {
    int64_t seed = 0x243f6a88LL;
    for (int t = 0; t < BASE_VOCAB; t++) {
        for (int d = 0; d < D_EMB; d++) {
            seed = xs32(seed);
            double u = (double)(seed & 65535LL) / 32768.0 - 1.0;
            m->emb[t * D_EMB + d] = u * 0.42;
        }
    }
    for (int r = 0; r < NUM_MERGES; r++) {
        int tid = BASE_VOCAB + r;
        int la = (r < v->n) ? v->ml[r] : (r & 255);
        int rb = (r < v->n) ? v->mr[r] : ((r * 7 + 13) & 255);
        for (int d = 0; d < D_EMB; d++) {
            seed = xs32(seed);
            double u = (double)(seed & 65535LL) / 32768.0 - 1.0;
            m->emb[tid * D_EMB + d] = 0.55 * m->emb[la * D_EMB + d] +
                                      0.45 * m->emb[rb * D_EMB + d] + 0.14 * u;
        }
    }
    for (int t = BASE_VOCAB + NUM_MERGES; t < VOCAB_SIZE; t++) {
        for (int d = 0; d < D_EMB; d++) {
            seed = xs32(seed);
            double u = (double)(seed & 65535LL) / 32768.0 - 1.0;
            m->emb[t * D_EMB + d] = u * 0.35;
        }
    }
    for (int t = 0; t < VOCAB_SIZE; t++) {
        seed = xs32(seed);
        double u = (double)(seed & 65535LL) / 32768.0 - 1.0;
        double bonus = (t >= BASE_VOCAB && t < BASE_VOCAB + v->n) ? 0.18 : -0.06;
        m->bias[t] = u * 0.25 + bonus;
    }
    m->bias[BOS_TOK] = -4.0;
    m->bias[EOS_TOK] = 0.25;
    for (int p = 0; p < POS_PERIOD; p++) {
        for (int d = 0; d < D_EMB; d++) {
            seed = xs32(seed);
            double u = (double)(seed & 65535LL) / 32768.0 - 1.0;
            m->pos[p * D_EMB + d] = u * 0.30;
        }
    }
    m->lp_tab[0] = 1.0;
    for (int l = 1; l <= MAX_DECODE_STEPS; l++) {
        double ratio = (5.0 + (double)l) / 6.0;
        m->lp_tab[l] = fast_exp(LP_ALPHA * fast_ln(ratio));
    }
}

static void step_hidden(const Model *m, const double *h_in, int tok, int step, double *h_out) {
    const double *e = &m->emb[tok * D_EMB];
    const double *p = &m->pos[(step & 15) * D_EMB];
    for (int d = 0; d < D_EMB; d++) {
        h_out[d] = fast_tanh(0.62 * h_in[d] + 0.38 * e[d] + 0.10 * p[d]);
    }
}

static void compute_log_probs(const Model *m, const double *h, int prev_tok, int step,
                              double *lprobs) {
    double max_l = NEG_INF;
    double eos_adj = 0.14 * (double)step - 1.20;
    for (int v = 0; v < VOCAB_SIZE; v++) {
        const double *ev = &m->emb[v * D_EMB];
        double acc = 0.0;
        for (int d = 0; d < D_EMB; d++) {
            acc += h[d] * ev[d];
        }
        double l = acc + m->bias[v];
        if (v == EOS_TOK) {
            l += eos_adj;
        }
        if (v == prev_tok) {
            l -= 0.35;
        }
        lprobs[v] = l;
        if (l > max_l) {
            max_l = l;
        }
    }
    double sum_exp = 0.0;
    for (int v = 0; v < VOCAB_SIZE; v++) {
        sum_exp += fast_exp(lprobs[v] - max_l);
    }
    double log_z = max_l + fast_ln(sum_exp);
    for (int v = 0; v < VOCAB_SIZE; v++) {
        lprobs[v] -= log_z;
    }
}

static int apply_ngram_block(const int *hist, int hist_len, int *blk_stamp, int stamp,
                             double *lprobs) {
    int blocked_cnt = 0;
    if (hist_len < NGRAM_N - 1) {
        return 0;
    }
    int p2 = hist[hist_len - 2];
    int p1 = hist[hist_len - 1];
    for (int j = 0; j + 2 < hist_len; j++) {
        if (hist[j] == p2 && hist[j + 1] == p1) {
            int tok = hist[j + 2];
            if (tok >= 0 && tok < VOCAB_SIZE && blk_stamp[tok] != stamp) {
                blk_stamp[tok] = stamp;
                lprobs[tok] = NEG_INF;
                blocked_cnt++;
            }
        }
    }
    return blocked_cnt;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    int acc = 0;
    int ok = (s[0] != '\0');
    for (int i = 0; s[i] != '\0' && ok; i++) {
        int d = (int)s[i] - '0';
        if (d >= 0 && d <= 9 && acc * 10 + d <= 1000000) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0) ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int train_docs = TRAIN_DOCS_PER_SCALE * scale;
    int n_prompts = PROMPTS_PER_SCALE * scale;

    WordTable wt;
    wt_init(&wt);
    uint8_t doc_buf[DOC_BYTES];
    int offs[DOC_BYTES];
    int lens[DOC_BYTES];
    for (int d = 0; d < train_docs; d++) {
        gen_doc(d, 0, DOC_BYTES, doc_buf);
        int nc = pretokenize(doc_buf, DOC_BYTES, offs, lens);
        for (int c = 0; c < nc; c++) {
            wt_add_chunk(&wt, doc_buf, offs[c], lens[c]);
        }
    }

    Vocab vocab;
    int train_merges = train_bpe(&wt, &vocab);

    Fnv64 fnv = {3421674724LL, 2216829733LL};
    for (int r = 0; r < vocab.n; r++) {
        fnv = fnv_u32(fnv, vocab.ml[r]);
        fnv = fnv_u32(fnv, vocab.mr[r]);
        fnv = fnv_u32(fnv, vocab.mf[r]);
    }

    Model *model = (Model *)calloc(1, sizeof(Model));
    init_model(&vocab, model);

    int blk_stamp[VOCAB_SIZE];
    memset(blk_stamp, 0, sizeof(blk_stamp));
    int cur_stamp = 0;

    int64_t prompt_tok_total = 0;
    int64_t rt_ok = 0;
    int64_t rt_fail = 0;
    int64_t greedy_tok_total = 0;
    int64_t beam_tok_total = 0;
    int64_t ngram_blocks_total = 0;
    int64_t beam_ge_greedy = 0;
    int64_t decoded_bytes_total = 0;
    double sum_greedy_score = 0.0;
    double sum_beam_score = 0.0;

    uint8_t prompt_buf[PROMPT_BYTES];
    uint8_t rt_buf[PROMPT_BYTES + 64];
    uint8_t dec_buf[512];
    int work[PROMPT_BYTES];
    int prompt_toks[MAX_HIST];
    double lprobs[VOCAB_SIZE];

    double h_prefill[D_EMB];
    double h_g[D_EMB];
    double h_tmp[D_EMB];
    int g_hist[MAX_HIST];

    double beam_h[BEAM_WIDTH * D_EMB];
    double next_h[BEAM_WIDTH * D_EMB];
    int beam_seq[BEAM_WIDTH * MAX_HIST];
    int next_seq[BEAM_WIDTH * MAX_HIST];
    int beam_len[BEAM_WIDTH];
    int next_len[BEAM_WIDTH];
    int beam_gen[BEAM_WIDTH];
    int next_gen[BEAM_WIDTH];
    double beam_lp[BEAM_WIDTH];
    double next_lp[BEAM_WIDTH];
    int beam_fin[BEAM_WIDTH];
    int next_fin[BEAM_WIDTH];

    int cand_parent[BEAM_WIDTH * BEAM_WIDTH];
    int cand_tok[BEAM_WIDTH * BEAM_WIDTH];
    double cand_raw[BEAM_WIDTH * BEAM_WIDTH];
    double cand_norm[BEAM_WIDTH * BEAM_WIDTH];
    int cand_fin[BEAM_WIDTH * BEAM_WIDTH];

    for (int pi = 0; pi < n_prompts; pi++) {
        gen_doc(pi, 1, PROMPT_BYTES, prompt_buf);
        int nc = pretokenize(prompt_buf, PROMPT_BYTES, offs, lens);
        int p_len = 0;
        for (int c = 0; c < nc; c++) {
            int cl = bpe_encode_chunk(&vocab, prompt_buf, offs[c], lens[c], work);
            for (int k = 0; k < cl && p_len < MAX_HIST - MAX_DECODE_STEPS; k++) {
                prompt_toks[p_len++] = work[k];
            }
        }
        prompt_tok_total += p_len;

        int rt_n = bpe_decode_tokens(&vocab, prompt_toks, p_len, rt_buf, PROMPT_BYTES + 64);
        int match = (rt_n == PROMPT_BYTES);
        for (int i = 0; match && i < PROMPT_BYTES; i++) {
            if (rt_buf[i] != prompt_buf[i]) {
                match = 0;
            }
        }
        if (match) {
            rt_ok++;
        } else {
            rt_fail++;
        }

        /* Prefill recurrent hidden state from BOS + prompt tokens */
        for (int d = 0; d < D_EMB; d++) {
            h_prefill[d] = 0.0;
        }
        step_hidden(model, h_prefill, BOS_TOK, 0, h_tmp);
        memcpy(h_prefill, h_tmp, sizeof(h_prefill));
        for (int i = 0; i < p_len; i++) {
            step_hidden(model, h_prefill, prompt_toks[i], i + 1, h_tmp);
            memcpy(h_prefill, h_tmp, sizeof(h_prefill));
        }

        /* 1. Greedy decoding with 3-gram blocking */
        memcpy(h_g, h_prefill, sizeof(h_g));
        memcpy(g_hist, prompt_toks, (size_t)p_len * sizeof(int));
        int g_len = p_len;
        int g_gen = 0;
        double g_raw_lp = 0.0;
        for (int step = 0; step < MAX_DECODE_STEPS; step++) {
            int prev_tok = (g_len > 0) ? g_hist[g_len - 1] : BOS_TOK;
            compute_log_probs(model, h_g, prev_tok, step, lprobs);
            cur_stamp++;
            ngram_blocks_total += apply_ngram_block(g_hist, g_len, blk_stamp, cur_stamp, lprobs);
            int best_v = 0;
            double best_lp = lprobs[0];
            for (int v = 1; v < VOCAB_SIZE; v++) {
                if (lprobs[v] > best_lp) {
                    best_lp = lprobs[v];
                    best_v = v;
                }
            }
            g_raw_lp += best_lp;
            g_hist[g_len++] = best_v;
            g_gen++;
            fnv = fnv_u32(fnv, best_v);
            if (best_v == EOS_TOK) {
                break;
            }
            step_hidden(model, h_g, best_v, p_len + step + 1, h_tmp);
            memcpy(h_g, h_tmp, sizeof(h_g));
        }
        double g_norm = g_raw_lp / model->lp_tab[g_gen];
        greedy_tok_total += g_gen;
        sum_greedy_score += g_norm;

        /* 2. Beam-search decoding (BEAM_WIDTH=4) with length penalty & 3-gram blocking */
        for (int b = 0; b < BEAM_WIDTH; b++) {
            memcpy(&beam_h[b * D_EMB], h_prefill, (size_t)D_EMB * sizeof(double));
            memcpy(&beam_seq[b * MAX_HIST], prompt_toks, (size_t)p_len * sizeof(int));
            beam_len[b] = p_len;
            beam_gen[b] = 0;
            beam_lp[b] = 0.0;
            beam_fin[b] = 0;
        }
        for (int step = 0; step < MAX_DECODE_STEPS; step++) {
            int n_active = (step == 0) ? 1 : BEAM_WIDTH;
            int all_fin = 1;
            for (int b = 0; b < n_active; b++) {
                if (!beam_fin[b]) {
                    all_fin = 0;
                }
            }
            if (all_fin) {
                break;
            }
            int n_cand = 0;
            for (int b = 0; b < n_active; b++) {
                if (beam_fin[b]) {
                    cand_parent[n_cand] = b;
                    cand_tok[n_cand] = EOS_TOK;
                    cand_raw[n_cand] = beam_lp[b];
                    cand_norm[n_cand] = beam_lp[b] / model->lp_tab[beam_gen[b]];
                    cand_fin[n_cand] = 1;
                    n_cand++;
                } else {
                    int blen = beam_len[b];
                    const int *bseq = &beam_seq[b * MAX_HIST];
                    int prev_tok = (blen > 0) ? bseq[blen - 1] : BOS_TOK;
                    compute_log_probs(model, &beam_h[b * D_EMB], prev_tok, step, lprobs);
                    cur_stamp++;
                    ngram_blocks_total +=
                        apply_ngram_block(bseq, blen, blk_stamp, cur_stamp, lprobs);
                    int top_v[BEAM_WIDTH];
                    double top_lp[BEAM_WIDTH];
                    for (int k = 0; k < BEAM_WIDTH; k++) {
                        top_v[k] = 0;
                        top_lp[k] = NEG_INF;
                    }
                    for (int v = 0; v < VOCAB_SIZE; v++) {
                        double lv = lprobs[v];
                        if (lv > top_lp[BEAM_WIDTH - 1]) {
                            int ins = BEAM_WIDTH - 1;
                            while (ins > 0 && lv > top_lp[ins - 1]) {
                                top_lp[ins] = top_lp[ins - 1];
                                top_v[ins] = top_v[ins - 1];
                                ins--;
                            }
                            top_lp[ins] = lv;
                            top_v[ins] = v;
                        }
                    }
                    int new_gen = beam_gen[b] + 1;
                    double inv_lp = 1.0 / model->lp_tab[new_gen];
                    for (int k = 0; k < BEAM_WIDTH; k++) {
                        double raw = beam_lp[b] + top_lp[k];
                        cand_parent[n_cand] = b;
                        cand_tok[n_cand] = top_v[k];
                        cand_raw[n_cand] = raw;
                        cand_norm[n_cand] = raw * inv_lp;
                        cand_fin[n_cand] = (top_v[k] == EOS_TOK) ? 1 : 0;
                        n_cand++;
                    }
                }
            }
            /* Deterministic selection of top BEAM_WIDTH candidates */
            int used[BEAM_WIDTH * BEAM_WIDTH];
            memset(used, 0, (size_t)n_cand * sizeof(int));
            for (int nb = 0; nb < BEAM_WIDTH; nb++) {
                int best_c = -1;
                for (int c = 0; c < n_cand; c++) {
                    if (used[c]) {
                        continue;
                    }
                    if (best_c < 0 ||
                        cand_norm[c] > cand_norm[best_c] ||
                        (cand_norm[c] == cand_norm[best_c] &&
                         (cand_raw[c] > cand_raw[best_c] ||
                          (cand_raw[c] == cand_raw[best_c] &&
                           (cand_parent[c] < cand_parent[best_c] ||
                            (cand_parent[c] == cand_parent[best_c] &&
                             cand_tok[c] < cand_tok[best_c])))))) {
                        best_c = c;
                    }
                }
                used[best_c] = 1;
                int par = cand_parent[best_c];
                int tok = cand_tok[best_c];
                int par_fin = beam_fin[par];
                int plen = beam_len[par];
                memcpy(&next_seq[nb * MAX_HIST], &beam_seq[par * MAX_HIST],
                       (size_t)plen * sizeof(int));
                if (par_fin) {
                    memcpy(&next_h[nb * D_EMB], &beam_h[par * D_EMB],
                           (size_t)D_EMB * sizeof(double));
                    next_len[nb] = plen;
                    next_gen[nb] = beam_gen[par];
                    next_lp[nb] = beam_lp[par];
                    next_fin[nb] = 1;
                } else {
                    next_seq[nb * MAX_HIST + plen] = tok;
                    next_len[nb] = plen + 1;
                    next_gen[nb] = beam_gen[par] + 1;
                    next_lp[nb] = cand_raw[best_c];
                    next_fin[nb] = cand_fin[best_c];
                    if (cand_fin[best_c]) {
                        memcpy(&next_h[nb * D_EMB], &beam_h[par * D_EMB],
                               (size_t)D_EMB * sizeof(double));
                    } else {
                        step_hidden(model, &beam_h[par * D_EMB], tok, p_len + step + 1,
                                    &next_h[nb * D_EMB]);
                    }
                }
            }
            memcpy(beam_h, next_h, sizeof(beam_h));
            memcpy(beam_seq, next_seq, sizeof(beam_seq));
            memcpy(beam_len, next_len, sizeof(beam_len));
            memcpy(beam_gen, next_gen, sizeof(beam_gen));
            memcpy(beam_lp, next_lp, sizeof(beam_lp));
            memcpy(beam_fin, next_fin, sizeof(beam_fin));
        }

        double b_norm = beam_lp[0] / model->lp_tab[beam_gen[0]];
        beam_tok_total += beam_gen[0];
        sum_beam_score += b_norm;
        if (b_norm >= g_norm - 1.0e-12) {
            beam_ge_greedy++;
        }
        const int *win_gen = &beam_seq[p_len];
        for (int k = 0; k < beam_gen[0]; k++) {
            fnv = fnv_u32(fnv, win_gen[k]);
        }
        int dec_n = bpe_decode_tokens(&vocab, win_gen, beam_gen[0], dec_buf, 512);
        decoded_bytes_total += dec_n;
        for (int i = 0; i < dec_n; i++) {
            fnv = fnv_u32(fnv, (int64_t)dec_buf[i]);
        }
        fnv = fnv_u32(fnv, round_i64(b_norm * 1.0e6) & 0xffffffffLL);
    }

    printf("ml_beam_search_bpe_tok scale=%d train_docs=%d prompts=%d merges=%d vocab=%d beam=%d\n",
           scale, train_docs, n_prompts, vocab.n, VOCAB_SIZE, BEAM_WIDTH);
    printf("result unique_words=%d train_merges=%d prompt_toks=%lld rt_ok=%lld rt_fail=%lld "
           "greedy_toks=%lld beam_toks=%lld ngram_blocks=%lld beam_ge_greedy=%lld "
           "dec_bytes=%lld greedy_e6=%lld beam_e6=%lld fnv64=%08llx%08llx\n",
           wt.n_words, train_merges, (long long)prompt_tok_total, (long long)rt_ok,
           (long long)rt_fail, (long long)greedy_tok_total, (long long)beam_tok_total,
           (long long)ngram_blocks_total, (long long)beam_ge_greedy,
           (long long)decoded_bytes_total, (long long)round_i64(sum_greedy_score * 1.0e6),
           (long long)round_i64(sum_beam_score * 1.0e6),
           (unsigned long long)fnv.hi, (unsigned long long)fnv.lo);

    free(model);
    wt_free(&wt);
    return 0;
}
