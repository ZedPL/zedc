/*
 * Order-2 Prediction-by-Partial-Matching (PPM Method C) Adaptive Arithmetic Coder
 *
 * Self-contained, deterministic C99 benchmark:
 *   - Multi-block synthetic structured text + source + telemetry corpus
 *   - Order-2 -> Order-1 -> Order-0 -> Order-(-1) PPM Method C model with full
 *     symbol exclusion (epoch-stamped O(1) reset) and periodic count rescaling
 *   - 30-bit exact integer adaptive arithmetic encoder & lossless decoder
 *   - Full byte-for-byte round-trip verification and FNV-1a 32-bit checksums
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DEFAULT_SCALE 20
#define BLOCK_LEN 32768
#define ALPHABET 256
#define CTX2_SIZE 65536
#define MAX_NODES 65536
#define RESCALE_LIMIT 1024

#define CODE_BITS 30
#define ARITH_TOP (1LL << 30)
#define ARITH_HALF (1LL << 29)
#define ARITH_QTR (1LL << 28)
#define ARITH_THREE_QTR (3LL << 28)

#define FNV_OFFSET 2166136261u
#define FNV_PRIME 16777619u

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

static void iv_init(IntVec *v, int cap) {
    v->len = 0;
    v->cap = cap > 0 ? cap : 64;
    v->data = (int *)malloc((size_t)v->cap * sizeof(int));
    if (!v->data) exit(2);
}

static void iv_push(IntVec *v, int val) {
    if (v->len >= v->cap) {
        v->cap *= 2;
        v->data = (int *)realloc(v->data, (size_t)v->cap * sizeof(int));
        if (!v->data) exit(2);
    }
    v->data[v->len++] = val;
}

static void iv_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static uint32_t fnv1a_update(uint32_t h, const int *buf, int len) {
    for (int i = 0; i < len; i++) {
        h ^= (uint32_t)(buf[i] & 255);
        h *= FNV_PRIME;
    }
    return h;
}

static const char *phrase_at(int p) {
    switch (p) {
        case 0: return "{\"svc\":\"ppm_o2\",\"lvl\":\"INFO\",\"ctx\":";
        case 1: return "    arith_coder { bits=30, rescale=1024, seq=";
        case 2: return "    ppm_order2: excl=epoch, method=C, id=";
        case 3: return "    if (high < ARITH_HALF) { emit_bit(0); }\n";
        case 4: return "    struct PpmNode { sym: int, cnt: int, next: int }\n";
        case 5: return "    loop i { while i < len; h' = fnv_step(h, x); }\n";
        case 6: return "    status=OK region=us-west-2 shard=00";
        default: return "    checksum=fnv1a32 roundtrip=ok pad=0000\n";
    }
}

static void generate_block(int *out, int n, int block_id) {
    int len = 0;
    int64_t seed = 2463534242LL + (int64_t)block_id * 104729LL;
    while (len < n) {
        int64_t s1 = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        const char *ph = phrase_at((int)(s1 % 8));
        int plen = (int)strlen(ph);
        for (int j = 0; j < plen && len < n; j++) {
            out[len++] = (unsigned char)ph[j];
        }
        int64_t s2 = (s1 * 1103515245LL + 12345LL) % 2147483647LL;
        int mode = (int)(s2 % 10);
        int64_t sd = s2;
        if (mode < 5) {
            int reps = 3 + (int)(s2 % 6);
            for (int k = 0; k < reps && len < n; k++) {
                sd = (sd * 1103515245LL + 12345LL) % 2147483647LL;
                out[len++] = 48 + (int)(sd % 10);
            }
        } else if (mode < 8) {
            int reps = 2 + (int)(s2 % 7);
            for (int k = 0; k < reps && len < n; k++) {
                out[len++] = 32;
            }
        } else {
            sd = (sd * 1103515245LL + 12345LL) % 2147483647LL;
            if (len < n) out[len++] = 128 + (int)(sd % 64);
        }
        if (len < n) out[len++] = 10;
        seed = sd;
    }
}

typedef struct {
    int64_t low;
    int64_t high;
    int pending;
    IntVec out;
    int bit_buf;
    int bit_cnt;
} ArithEnc;

static void enc_init(ArithEnc *e) {
    e->low = 0;
    e->high = ARITH_TOP - 1;
    e->pending = 0;
    iv_init(&e->out, BLOCK_LEN / 2);
    e->bit_buf = 0;
    e->bit_cnt = 0;
}

static void enc_emit_bit(ArithEnc *e, int b) {
    e->bit_buf = (e->bit_buf << 1) | (b & 1);
    e->bit_cnt++;
    if (e->bit_cnt == 8) {
        iv_push(&e->out, e->bit_buf);
        e->bit_buf = 0;
        e->bit_cnt = 0;
    }
}

static void enc_emit_pending(ArithEnc *e, int b) {
    enc_emit_bit(e, b);
    int inv = 1 - (b & 1);
    while (e->pending > 0) {
        enc_emit_bit(e, inv);
        e->pending--;
    }
}

static void enc_symbol(ArithEnc *e, int64_t cum_lo, int64_t cum_hi, int64_t total) {
    int64_t rng = e->high - e->low + 1;
    e->high = e->low + (rng * cum_hi) / total - 1;
    e->low = e->low + (rng * cum_lo) / total;
    for (;;) {
        if (e->high < ARITH_HALF) {
            enc_emit_pending(e, 0);
        } else if (e->low >= ARITH_HALF) {
            enc_emit_pending(e, 1);
            e->low -= ARITH_HALF;
            e->high -= ARITH_HALF;
        } else if (e->low >= ARITH_QTR && e->high < ARITH_THREE_QTR) {
            e->pending++;
            e->low -= ARITH_QTR;
            e->high -= ARITH_QTR;
        } else {
            break;
        }
        e->low = e->low * 2;
        e->high = e->high * 2 + 1;
    }
}

static void enc_finish(ArithEnc *e) {
    e->pending++;
    if (e->low < ARITH_QTR) {
        enc_emit_pending(e, 0);
    } else {
        enc_emit_pending(e, 1);
    }
    if (e->bit_cnt > 0) {
        iv_push(&e->out, e->bit_buf << (8 - e->bit_cnt));
        e->bit_buf = 0;
        e->bit_cnt = 0;
    }
}

typedef struct {
    int64_t low;
    int64_t high;
    int64_t value;
    int bit_pos;
} ArithDec;

static int dec_read_bit(const int *src, int src_len, int *bit_pos) {
    int p = *bit_pos;
    *bit_pos = p + 1;
    int bi = p >> 3;
    if (bi >= src_len) return 0;
    return (src[bi] >> (7 - (p & 7))) & 1;
}

static void dec_init(ArithDec *d, const int *src, int src_len) {
    d->low = 0;
    d->high = ARITH_TOP - 1;
    d->value = 0;
    d->bit_pos = 0;
    for (int i = 0; i < CODE_BITS; i++) {
        d->value = d->value * 2 + dec_read_bit(src, src_len, &d->bit_pos);
    }
}

static int64_t dec_target(const ArithDec *d, int64_t total) {
    int64_t rng = d->high - d->low + 1;
    return ((d->value - d->low + 1) * total - 1) / rng;
}

static void dec_consume(ArithDec *d, const int *src, int src_len,
                        int64_t cum_lo, int64_t cum_hi, int64_t total) {
    int64_t rng = d->high - d->low + 1;
    d->high = d->low + (rng * cum_hi) / total - 1;
    d->low = d->low + (rng * cum_lo) / total;
    for (;;) {
        if (d->high < ARITH_HALF) {
            /* nothing */
        } else if (d->low >= ARITH_HALF) {
            d->value -= ARITH_HALF;
            d->low -= ARITH_HALF;
            d->high -= ARITH_HALF;
        } else if (d->low >= ARITH_QTR && d->high < ARITH_THREE_QTR) {
            d->value -= ARITH_QTR;
            d->low -= ARITH_QTR;
            d->high -= ARITH_QTR;
        } else {
            break;
        }
        d->low = d->low * 2;
        d->high = d->high * 2 + 1;
        d->value = d->value * 2 + dec_read_bit(src, src_len, &d->bit_pos);
    }
}

typedef struct {
    int ctx2_head[CTX2_SIZE];
    int ctx2_tot[CTX2_SIZE];
    int ctx1_head[ALPHABET];
    int ctx1_tot[ALPHABET];
    int ctx0_cnt[ALPHABET];
    int ctx0_tot;
    int node_sym[MAX_NODES];
    int node_cnt[MAX_NODES];
    int node_next[MAX_NODES];
    int pool_used;
    int excl[ALPHABET];
    int epoch;
    int prev2;
    int prev1;
    int rescales;
} PpmModel;

static void ppm_init(PpmModel *m) {
    for (int i = 0; i < CTX2_SIZE; i++) {
        m->ctx2_head[i] = -1;
        m->ctx2_tot[i] = 0;
    }
    for (int i = 0; i < ALPHABET; i++) {
        m->ctx1_head[i] = -1;
        m->ctx1_tot[i] = 0;
        m->ctx0_cnt[i] = 0;
        m->excl[i] = 0;
    }
    m->ctx0_tot = 0;
    m->pool_used = 0;
    m->epoch = 0;
    m->prev2 = 0;
    m->prev1 = 0;
    m->rescales = 0;
}

static void ppm_update_list(PpmModel *m, int *head_ptr, int *tot_ptr, int sym) {
    int idx = *head_ptr;
    int found = 0;
    while (idx >= 0) {
        if (m->node_sym[idx] == sym) {
            m->node_cnt[idx]++;
            (*tot_ptr)++;
            found = 1;
            break;
        }
        idx = m->node_next[idx];
    }
    if (!found && m->pool_used < MAX_NODES) {
        int nid = m->pool_used++;
        m->node_sym[nid] = sym;
        m->node_cnt[nid] = 1;
        m->node_next[nid] = *head_ptr;
        *head_ptr = nid;
        (*tot_ptr)++;
    }
    if (*tot_ptr >= RESCALE_LIMIT) {
        int nt = 0;
        idx = *head_ptr;
        while (idx >= 0) {
            int nc = (m->node_cnt[idx] + 1) >> 1;
            m->node_cnt[idx] = nc;
            nt += nc;
            idx = m->node_next[idx];
        }
        *tot_ptr = nt;
        m->rescales++;
    }
}

static void ppm_update(PpmModel *m, int sym) {
    int c2 = (m->prev2 << 8) | m->prev1;
    ppm_update_list(m, &m->ctx2_head[c2], &m->ctx2_tot[c2], sym);
    ppm_update_list(m, &m->ctx1_head[m->prev1], &m->ctx1_tot[m->prev1], sym);
    m->ctx0_cnt[sym]++;
    m->ctx0_tot++;
    if (m->ctx0_tot >= RESCALE_LIMIT) {
        int nt = 0;
        for (int s = 0; s < ALPHABET; s++) {
            if (m->ctx0_cnt[s] > 0) {
                int nc = (m->ctx0_cnt[s] + 1) >> 1;
                m->ctx0_cnt[s] = nc;
                nt += nc;
            }
        }
        m->ctx0_tot = nt;
        m->rescales++;
    }
    m->prev2 = m->prev1;
    m->prev1 = sym;
}

static int ppm_encode_list(PpmModel *m, ArithEnc *e, int head, int sym) {
    int ep = m->epoch;
    int sum = 0;
    int uniq = 0;
    int found = 0;
    int sym_lo = 0;
    int sym_cnt = 0;
    int idx = head;
    while (idx >= 0) {
        int s = m->node_sym[idx];
        int c = m->node_cnt[idx];
        if (m->excl[s] != ep) {
            if (s == sym) {
                found = 1;
                sym_lo = sum;
                sym_cnt = c;
            }
            sum += c;
            uniq++;
        }
        idx = m->node_next[idx];
    }
    if (uniq == 0) return 0;
    int total = sum + uniq;
    if (found) {
        enc_symbol(e, sym_lo, sym_lo + sym_cnt, total);
        return 1;
    }
    enc_symbol(e, sum, total, total);
    idx = head;
    while (idx >= 0) {
        m->excl[m->node_sym[idx]] = ep;
        idx = m->node_next[idx];
    }
    return 0;
}

static int ppm_encode_order0(PpmModel *m, ArithEnc *e, int sym) {
    int ep = m->epoch;
    int sum = 0;
    int uniq = 0;
    int found = 0;
    int sym_lo = 0;
    int sym_cnt = 0;
    for (int s = 0; s < ALPHABET; s++) {
        int c = m->ctx0_cnt[s];
        if (c > 0 && m->excl[s] != ep) {
            if (s == sym) {
                found = 1;
                sym_lo = sum;
                sym_cnt = c;
            }
            sum += c;
            uniq++;
        }
    }
    if (uniq == 0) return 0;
    int total = sum + uniq;
    if (found) {
        enc_symbol(e, sym_lo, sym_lo + sym_cnt, total);
        return 1;
    }
    enc_symbol(e, sum, total, total);
    for (int s = 0; s < ALPHABET; s++) {
        if (m->ctx0_cnt[s] > 0) m->excl[s] = ep;
    }
    return 0;
}

static void ppm_encode_orderm1(PpmModel *m, ArithEnc *e, int sym) {
    int ep = m->epoch;
    int rank = 0;
    int rem = 0;
    for (int s = 0; s < ALPHABET; s++) {
        if (m->excl[s] != ep) {
            if (s < sym) rank++;
            rem++;
        }
    }
    enc_symbol(e, rank, rank + 1, rem);
}

static int ppm_decode_list(PpmModel *m, ArithDec *d, const int *src, int src_len, int head) {
    int ep = m->epoch;
    int sum = 0;
    int uniq = 0;
    int idx = head;
    while (idx >= 0) {
        int s = m->node_sym[idx];
        if (m->excl[s] != ep) {
            sum += m->node_cnt[idx];
            uniq++;
        }
        idx = m->node_next[idx];
    }
    if (uniq == 0) return -1;
    int total = sum + uniq;
    int64_t tgt = dec_target(d, total);
    if (tgt >= sum) {
        dec_consume(d, src, src_len, sum, total, total);
        idx = head;
        while (idx >= 0) {
            m->excl[m->node_sym[idx]] = ep;
            idx = m->node_next[idx];
        }
        return -1;
    }
    int acc = 0;
    idx = head;
    while (idx >= 0) {
        int s = m->node_sym[idx];
        if (m->excl[s] != ep) {
            int c = m->node_cnt[idx];
            if (acc + c > tgt) {
                dec_consume(d, src, src_len, acc, acc + c, total);
                return s;
            }
            acc += c;
        }
        idx = m->node_next[idx];
    }
    return -1;
}

static int ppm_decode_order0(PpmModel *m, ArithDec *d, const int *src, int src_len) {
    int ep = m->epoch;
    int sum = 0;
    int uniq = 0;
    for (int s = 0; s < ALPHABET; s++) {
        int c = m->ctx0_cnt[s];
        if (c > 0 && m->excl[s] != ep) {
            sum += c;
            uniq++;
        }
    }
    if (uniq == 0) return -1;
    int total = sum + uniq;
    int64_t tgt = dec_target(d, total);
    if (tgt >= sum) {
        dec_consume(d, src, src_len, sum, total, total);
        for (int s = 0; s < ALPHABET; s++) {
            if (m->ctx0_cnt[s] > 0) m->excl[s] = ep;
        }
        return -1;
    }
    int acc = 0;
    for (int s = 0; s < ALPHABET; s++) {
        int c = m->ctx0_cnt[s];
        if (c > 0 && m->excl[s] != ep) {
            if (acc + c > tgt) {
                dec_consume(d, src, src_len, acc, acc + c, total);
                return s;
            }
            acc += c;
        }
    }
    return -1;
}

static int ppm_decode_orderm1(PpmModel *m, ArithDec *d, const int *src, int src_len) {
    int ep = m->epoch;
    int rem = 0;
    for (int s = 0; s < ALPHABET; s++) {
        if (m->excl[s] != ep) rem++;
    }
    int64_t tgt = dec_target(d, rem);
    int k = 0;
    int sym = 0;
    for (int s = 0; s < ALPHABET; s++) {
        if (m->excl[s] != ep) {
            if (k == tgt) {
                sym = s;
                break;
            }
            k++;
        }
    }
    dec_consume(d, src, src_len, tgt, tgt + 1, rem);
    return sym;
}

typedef struct {
    int64_t orig_bytes;
    int64_t comp_bytes;
    int64_t ord2_hits;
    int64_t ord1_hits;
    int64_t ord0_hits;
    int64_t ordm1_hits;
    int64_t rescales;
    int64_t mismatches;
    uint32_t h_orig;
    uint32_t h_comp;
    uint32_t h_dec;
} BenchTotals;

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    if (acc > 0 && acc <= 1000000) return (int)acc;
    return def_val;
}

static void run_block(int block_id, PpmModel *m, int *orig, int *dec, BenchTotals *tot) {
    generate_block(orig, BLOCK_LEN, block_id);
    ppm_init(m);
    ArithEnc enc;
    enc_init(&enc);
    for (int i = 0; i < BLOCK_LEN; i++) {
        int sym = orig[i];
        m->epoch++;
        int c2 = (m->prev2 << 8) | m->prev1;
        if (ppm_encode_list(m, &enc, m->ctx2_head[c2], sym)) {
            tot->ord2_hits++;
        } else if (ppm_encode_list(m, &enc, m->ctx1_head[m->prev1], sym)) {
            tot->ord1_hits++;
        } else if (ppm_encode_order0(m, &enc, sym)) {
            tot->ord0_hits++;
        } else {
            ppm_encode_orderm1(m, &enc, sym);
            tot->ordm1_hits++;
        }
        ppm_update(m, sym);
    }
    enc_finish(&enc);
    tot->rescales += m->rescales;

    ppm_init(m);
    ArithDec dec_st;
    dec_init(&dec_st, enc.out.data, enc.out.len);
    for (int i = 0; i < BLOCK_LEN; i++) {
        m->epoch++;
        int c2 = (m->prev2 << 8) | m->prev1;
        int sym = ppm_decode_list(m, &dec_st, enc.out.data, enc.out.len, m->ctx2_head[c2]);
        if (sym < 0) sym = ppm_decode_list(m, &dec_st, enc.out.data, enc.out.len, m->ctx1_head[m->prev1]);
        if (sym < 0) sym = ppm_decode_order0(m, &dec_st, enc.out.data, enc.out.len);
        if (sym < 0) sym = ppm_decode_orderm1(m, &dec_st, enc.out.data, enc.out.len);
        dec[i] = sym;
        ppm_update(m, sym);
    }

    int mm = 0;
    for (int i = 0; i < BLOCK_LEN; i++) {
        if (orig[i] != dec[i]) mm++;
    }
    tot->orig_bytes += BLOCK_LEN;
    tot->comp_bytes += enc.out.len;
    tot->mismatches += mm;
    tot->h_orig = fnv1a_update(tot->h_orig, orig, BLOCK_LEN);
    tot->h_comp = fnv1a_update(tot->h_comp, enc.out.data, enc.out.len);
    tot->h_dec = fnv1a_update(tot->h_dec, dec, BLOCK_LEN);
    iv_free(&enc.out);
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], DEFAULT_SCALE) : DEFAULT_SCALE;
    PpmModel *m = (PpmModel *)malloc(sizeof(PpmModel));
    int *orig = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    int *dec = (int *)malloc((size_t)BLOCK_LEN * sizeof(int));
    if (!m || !orig || !dec) return 2;

    BenchTotals tot;
    memset(&tot, 0, sizeof(tot));
    tot.h_orig = FNV_OFFSET;
    tot.h_comp = FNV_OFFSET;
    tot.h_dec = FNV_OFFSET;

    for (int b = 0; b < scale; b++) {
        run_block(b, m, orig, dec, &tot);
    }

    printf("comp_arith_ppm_order2_coder scale=%d blocks=%d orig_bytes=%lld comp_bytes=%lld\n",
           scale, scale, (long long)tot.orig_bytes, (long long)tot.comp_bytes);
    printf("ppm hits ord2=%lld ord1=%lld ord0=%lld ordm1=%lld rescales=%lld\n",
           (long long)tot.ord2_hits, (long long)tot.ord1_hits,
           (long long)tot.ord0_hits, (long long)tot.ordm1_hits,
           (long long)tot.rescales);
    printf("verify mismatches=%lld h_orig=%08x h_comp=%08x h_dec=%08x\n",
           (long long)tot.mismatches, tot.h_orig, tot.h_comp, tot.h_dec);

    free(dec);
    free(orig);
    free(m);
    return (tot.mismatches == 0 && tot.h_orig == tot.h_dec) ? 0 : 1;
}
