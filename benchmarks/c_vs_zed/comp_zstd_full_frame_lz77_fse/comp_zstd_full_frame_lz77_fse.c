/*
 * Deterministic Full Zstandard-Style Frame Compressor & Bit-Exact Roundtrip Decompressor
 * (Hash-Chain LZ77 with Repeat Offsets + Canonical 11-bit Literal Huffman + 3-Stream Interleaved
 * FSE/tANS Sequence Coding) Benchmark (strict C99).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NUM_BLOCKS 96
#define BLOCK_SIZE 32768
#define HASH_BITS 14
#define HASH_SIZE (1 << HASH_BITS)
#define HASH_MASK (HASH_SIZE - 1)
#define MIN_MATCH 3
#define MAX_MATCH 131
#define MAX_CHAIN 16
#define MAX_DIST 32767

#define HUFF_SYMS 256
#define HUFF_MAX_BITS 11
#define HUFF_LUT_SIZE 2048

#define FSE_LL_SYMS 36
#define FSE_LL_LOG 6
#define FSE_LL_SIZE 64
#define FSE_LL_STEP 43

#define FSE_OF_SYMS 16
#define FSE_OF_LOG 5
#define FSE_OF_SIZE 32
#define FSE_OF_STEP 23

#define FSE_ML_SYMS 44
#define FSE_ML_LOG 6
#define FSE_ML_SIZE 64
#define FSE_ML_STEP 43

#define M32 4294967295ULL

static const int LL_BASE[FSE_LL_SYMS] = {
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 18, 20, 22, 24, 28, 32, 40, 48, 64, 128, 256, 512, 1024,
    2048, 4096, 8192, 16384, 32768, 65536
};

static const int LL_BITS[FSE_LL_SYMS] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 1, 1, 2, 2, 3, 3, 4, 6, 7, 8, 9, 10,
    11, 12, 13, 14, 15, 16
};

static const int ML_BASE[FSE_ML_SYMS] = {
    3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
    35, 37, 39, 41, 43, 47, 51, 59, 67, 83, 99, 131
};

static const int ML_BITS[FSE_ML_SYMS] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 7
};

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

typedef struct {
    int len[HUFF_SYMS];
    int code[HUFF_SYMS];
    int lut_sym[HUFF_LUT_SIZE];
    int lut_len[HUFF_LUT_SIZE];
} HuffTable;

typedef struct {
    int nsyms;
    int tlog;
    int tsize;
    int step;
    int norm[64];
    int cumul[65];
    int max_nb[64];
    int thresh[64];
    int state_tbl[64];
    int dec_sym[64];
    int dec_nb[64];
    int dec_base[64];
} FseTable;

typedef struct {
    uint8_t *data;
    int len;
    int cap;
} ByteBuf;

static int64_t lcg(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv_init(void) {
    Hash64 h = {3421674724ULL, 2216829733ULL};
    return h;
}

static Hash64 fnv_byte(Hash64 h, int b) {
    uint64_t x = h.lo ^ (uint64_t)(b & 255);
    uint64_t p = x * 435ULL;
    uint64_t nhi = (h.hi * 435ULL + (p >> 32) + (x & 16777215ULL) * 256ULL) & M32;
    h.hi = nhi;
    h.lo = p & M32;
    return h;
}

static void bb_init(ByteBuf *b, int cap) {
    b->data = (uint8_t *)malloc((size_t)cap);
    b->len = 0;
    b->cap = cap;
}

static void bb_push(ByteBuf *b, int v) {
    if (b->len >= b->cap) {
        b->cap *= 2;
        b->data = (uint8_t *)realloc(b->data, (size_t)b->cap);
    }
    b->data[b->len++] = (uint8_t)(v & 255);
}

static void bb_put_u16(ByteBuf *b, int v) {
    bb_push(b, v & 255);
    bb_push(b, (v >> 8) & 255);
}

static void bb_put_u24(ByteBuf *b, int v) {
    bb_push(b, v & 255);
    bb_push(b, (v >> 8) & 255);
    bb_push(b, (v >> 16) & 255);
}

static void bb_put_u32(ByteBuf *b, uint64_t v) {
    bb_push(b, (int)(v & 255ULL));
    bb_push(b, (int)((v >> 8) & 255ULL));
    bb_push(b, (int)((v >> 16) & 255ULL));
    bb_push(b, (int)((v >> 24) & 255ULL));
}

static int rd_u16(const uint8_t *p, int off) {
    return (int)p[off] | ((int)p[off + 1] << 8);
}

static int rd_u24(const uint8_t *p, int off) {
    return (int)p[off] | ((int)p[off + 1] << 8) | ((int)p[off + 2] << 16);
}

static uint64_t rd_u32(const uint8_t *p, int off) {
    return (uint64_t)p[off] | ((uint64_t)p[off + 1] << 8) |
           ((uint64_t)p[off + 2] << 16) | ((uint64_t)p[off + 3] << 24);
}

static void gen_block(int blk, uint8_t *raw) {
    static const char *const TOKENS[8] = {
        "{\"id\":", ",\"ts\":", ",\"val\":", ",\"ok\":true}\n",
        ",\"tag\":\"alpha\"", ",\"tag\":\"beta\"", ",\"err\":0", ",\"src\":42"
    };
    static const int TOKLEN[8] = {6, 6, 7, 12, 14, 13, 8, 9};
    int64_t rng = lcg(2026057LL + (int64_t)blk * 7919LL);
    int reg = blk & 3;
    int pos = 0;
    int prev = 64;
    if (reg == 0) {
        while (pos < BLOCK_SIZE) {
            rng = lcg(rng);
            int tid = (int)((rng >> 12) & 7);
            for (int k = 0; k < TOKLEN[tid] && pos < BLOCK_SIZE; k++) {
                raw[pos++] = (uint8_t)TOKENS[tid][k];
            }
            rng = lcg(rng);
            int digits = 2 + (int)((rng >> 16) & 3);
            for (int k = 0; k < digits && pos < BLOCK_SIZE; k++) {
                rng = lcg(rng);
                raw[pos++] = (uint8_t)(48 + (int)((rng >> 12) % 10));
            }
        }
    } else if (reg == 1) {
        for (int i = 0; i < BLOCK_SIZE; i++) {
            rng = lcg(rng);
            int r = (int)((rng >> 12) & 1023);
            int b;
            if (i >= 64 && r < 420) {
                b = raw[i - 64];
            } else if (r < 760) {
                b = (prev + ((r & 7) - 3)) & 255;
            } else if (r < 960) {
                b = prev;
            } else {
                b = (int)((rng >> 4) & 255);
            }
            raw[i] = (uint8_t)b;
            prev = b;
        }
    } else if (reg == 2) {
        for (int i = 0; i < BLOCK_SIZE; i++) {
            rng = lcg(rng);
            int r = (int)((rng >> 12) & 1023);
            if (i >= 128 && r < 300) {
                int dist = 16 + ((int)((rng >> 4) & 7)) * 16;
                int mlen = 4 + ((int)((rng >> 8) & 15));
                for (int k = 0; k < mlen && i < BLOCK_SIZE; k++) {
                    raw[i] = raw[i - dist];
                    i++;
                }
                i--;
            } else if (r < 850) {
                raw[i] = (uint8_t)(97 + (r % 26));
            } else {
                raw[i] = (uint8_t)(32 + (r % 95));
            }
        }
    } else {
        for (int i = 0; i < BLOCK_SIZE; i++) {
            rng = lcg(rng);
            if ((i & 63) < 48 && i >= 64) {
                int shift = ((i >> 6) & 3) * 64 + 64;
                if (i >= shift && ((rng >> 12) & 7) != 0) {
                    raw[i] = raw[i - shift];
                } else {
                    raw[i] = (uint8_t)((rng >> 8) & 255);
                }
            } else {
                raw[i] = (uint8_t)(32 + (int)((rng >> 10) % 95));
            }
        }
    }
}

static int hash4(const uint8_t *raw, int pos) {
    uint64_t v = (uint64_t)raw[pos] | ((uint64_t)raw[pos + 1] << 8) |
                 ((uint64_t)raw[pos + 2] << 16) | ((uint64_t)raw[pos + 3] << 24);
    uint64_t h = (v * 2654435761ULL) & M32;
    return (int)((h >> (32 - HASH_BITS)) & HASH_MASK);
}

static int ll_to_code(int ll) {
    if (ll < 16) return ll;
    for (int c = FSE_LL_SYMS - 1; c >= 16; c--) {
        if (ll >= LL_BASE[c]) return c;
    }
    return 16;
}

static int ml_to_code(int ml) {
    if (ml < 35) return ml - 3;
    for (int c = FSE_ML_SYMS - 1; c >= 32; c--) {
        if (ml >= ML_BASE[c]) return c;
    }
    return 32;
}

static int of_to_code(int off_val) {
    int c = 0;
    int v = off_val;
    while (v >= 2) {
        v >>= 1;
        c++;
    }
    return c;
}

static void lz77_compress_block(const uint8_t *raw, uint8_t *lits, int *out_nlit,
                                int *seq_ll, int *seq_ml, int *seq_of, int *out_nseq,
                                int *out_rep_hits) {
    int head[HASH_SIZE];
    int prev[BLOCK_SIZE];
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int i = 0; i < BLOCK_SIZE; i++) prev[i] = -1;

    int rep0 = 1, rep1 = 4, rep2 = 8;
    int pos = 0, anchor = 0, nlit = 0, nseq = 0, rep_hits = 0;

    while (pos + 4 <= BLOCK_SIZE) {
        int h = hash4(raw, pos);
        int cand = head[h];
        int best_len = 0;
        int best_dist = 0;
        int steps = 0;
        int max_m = BLOCK_SIZE - pos;
        if (max_m > MAX_MATCH) max_m = MAX_MATCH;

        while (cand >= 0 && steps < MAX_CHAIN) {
            int dist = pos - cand;
            if (dist > MAX_DIST) break;
            if (raw[cand] == raw[pos] && raw[cand + 1] == raw[pos + 1] &&
                raw[cand + 2] == raw[pos + 2]) {
                int m = 3;
                while (m < max_m && raw[cand + m] == raw[pos + m]) m++;
                if (m > best_len) {
                    best_len = m;
                    best_dist = dist;
                    if (m == max_m) break;
                }
            }
            cand = prev[cand];
            steps++;
        }

        prev[pos] = head[h];
        head[h] = pos;

        if (best_len >= 4 || (best_len == 3 && best_dist <= 1024)) {
            int ll = pos - anchor;
            for (int k = anchor; k < pos; k++) lits[nlit++] = raw[k];

            int off_val;
            if (ll == 0) {
                if (best_dist == rep1) {
                    off_val = 1;
                    int t = rep0;
                    rep0 = rep1;
                    rep1 = t;
                    rep_hits++;
                } else if (best_dist == rep2) {
                    off_val = 2;
                    int t = rep2;
                    rep2 = rep1;
                    rep1 = rep0;
                    rep0 = t;
                    rep_hits++;
                } else if (rep0 > 1 && best_dist == rep0 - 1) {
                    off_val = 3;
                    rep2 = rep1;
                    rep1 = rep0;
                    rep0 = best_dist;
                    rep_hits++;
                } else {
                    off_val = best_dist + 3;
                    rep2 = rep1;
                    rep1 = rep0;
                    rep0 = best_dist;
                }
            } else {
                if (best_dist == rep0) {
                    off_val = 1;
                    rep_hits++;
                } else if (best_dist == rep1) {
                    off_val = 2;
                    int t = rep0;
                    rep0 = rep1;
                    rep1 = t;
                    rep_hits++;
                } else if (best_dist == rep2) {
                    off_val = 3;
                    int t = rep2;
                    rep2 = rep1;
                    rep1 = rep0;
                    rep0 = t;
                    rep_hits++;
                } else {
                    off_val = best_dist + 3;
                    rep2 = rep1;
                    rep1 = rep0;
                    rep0 = best_dist;
                }
            }

            seq_ll[nseq] = ll;
            seq_ml[nseq] = best_len;
            seq_of[nseq] = off_val;
            nseq++;

            int ins_end = pos + best_len;
            if (ins_end > pos + 4) ins_end = pos + 4;
            if (ins_end > BLOCK_SIZE - 4) ins_end = BLOCK_SIZE - 4;
            for (int ip = pos + 1; ip < ins_end; ip++) {
                int ih = hash4(raw, ip);
                prev[ip] = head[ih];
                head[ih] = ip;
            }
            pos += best_len;
            anchor = pos;
        } else {
            pos++;
        }
    }

    for (int k = anchor; k < BLOCK_SIZE; k++) lits[nlit++] = raw[k];
    *out_nlit = nlit;
    *out_nseq = nseq;
    *out_rep_hits = rep_hits;
}

static int hless(const int *wt, int a, int b) {
    return wt[a] < wt[b] || (wt[a] == wt[b] && a < b);
}

static void hpush(int *heap, int *hsz, const int *wt, int node) {
    int i = (*hsz)++;
    heap[i] = node;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (hless(wt, heap[i], heap[p])) {
            int t = heap[i];
            heap[i] = heap[p];
            heap[p] = t;
            i = p;
        } else {
            break;
        }
    }
}

static int hpop(int *heap, int *hsz, const int *wt) {
    int top = heap[0];
    int n = --(*hsz);
    heap[0] = heap[n];
    int i = 0;
    for (;;) {
        int l = (i << 1) + 1;
        int best = i;
        if (l < n && hless(wt, heap[l], heap[best])) best = l;
        if (l + 1 < n && hless(wt, heap[l + 1], heap[best])) best = l + 1;
        if (best == i) break;
        int t = heap[i];
        heap[i] = heap[best];
        heap[best] = t;
        i = best;
    }
    return top;
}

static void huff_build_from_lens(HuffTable *ht) {
    int bl_cnt[HUFF_MAX_BITS + 1];
    int next_code[HUFF_MAX_BITS + 1];
    memset(bl_cnt, 0, sizeof(bl_cnt));
    memset(ht->code, 0, sizeof(ht->code));
    memset(ht->lut_sym, 0, sizeof(ht->lut_sym));
    memset(ht->lut_len, 0, sizeof(ht->lut_len));

    for (int s = 0; s < HUFF_SYMS; s++) {
        if (ht->len[s] > 0) bl_cnt[ht->len[s]]++;
    }
    int code = 0;
    next_code[0] = 0;
    for (int b = 1; b <= HUFF_MAX_BITS; b++) {
        code = (code + bl_cnt[b - 1]) << 1;
        next_code[b] = code;
    }
    for (int s = 0; s < HUFF_SYMS; s++) {
        int l = ht->len[s];
        if (l > 0) {
            int c = next_code[l]++;
            ht->code[s] = c;
            int pad = HUFF_MAX_BITS - l;
            int base = c << pad;
            int span = 1 << pad;
            for (int k = 0; k < span; k++) {
                ht->lut_sym[base + k] = s;
                ht->lut_len[base + k] = l;
            }
        }
    }
}

static void huff_build(const uint8_t *lits, int nlit, HuffTable *ht) {
    int freq[HUFF_SYMS];
    int wt[512], lf[512], rt[512], heap[512], depth[512];
    memset(freq, 0, sizeof(freq));
    memset(ht->len, 0, sizeof(ht->len));
    memset(wt, 0, sizeof(wt));
    memset(lf, 0, sizeof(lf));
    memset(rt, 0, sizeof(rt));
    memset(depth, 0, sizeof(depth));

    for (int i = 0; i < nlit; i++) freq[lits[i]]++;

    int hsz = 0, active = 0, last = 0;
    for (int s = 0; s < HUFF_SYMS; s++) {
        if (freq[s] > 0) {
            wt[s] = freq[s];
            hpush(heap, &hsz, wt, s);
            active++;
            last = s;
        }
    }

    if (active <= 1) {
        ht->len[last] = 1;
    } else {
        int nid = HUFF_SYMS;
        while (hsz > 1) {
            int a = hpop(heap, &hsz, wt);
            int b = hpop(heap, &hsz, wt);
            wt[nid] = wt[a] + wt[b];
            lf[nid] = a;
            rt[nid] = b;
            hpush(heap, &hsz, wt, nid);
            nid++;
        }
        int root = heap[0];
        for (int u = root; u >= HUFF_SYMS; u--) {
            int nd = depth[u] + 1;
            depth[lf[u]] = nd;
            depth[rt[u]] = nd;
        }
        for (int s = 0; s < HUFF_SYMS; s++) {
            if (freq[s] > 0) ht->len[s] = depth[s];
        }
    }

    int kraft = 0;
    for (int s = 0; s < HUFF_SYMS; s++) {
        if (ht->len[s] > HUFF_MAX_BITS) ht->len[s] = HUFF_MAX_BITS;
        if (ht->len[s] > 0) kraft += 1 << (HUFF_MAX_BITS - ht->len[s]);
    }
    while (kraft > HUFF_LUT_SIZE) {
        int best = -1;
        for (int s = 0; s < HUFF_SYMS; s++) {
            int l = ht->len[s];
            if (l > 0 && l < HUFF_MAX_BITS) {
                if (best < 0 || l > ht->len[best] ||
                    (l == ht->len[best] && freq[s] < freq[best]) ||
                    (l == ht->len[best] && freq[s] == freq[best] && s > best)) {
                    best = s;
                }
            }
        }
        if (best < 0) break;
        ht->len[best]++;
        kraft -= 1 << (HUFF_MAX_BITS - ht->len[best]);
    }
    while (kraft < HUFF_LUT_SIZE && active > 1) {
        int best = -1;
        for (int s = 0; s < HUFF_SYMS; s++) {
            int l = ht->len[s];
            if (l > 1) {
                int delta = 1 << (HUFF_MAX_BITS - l);
                if (kraft + delta <= HUFF_LUT_SIZE) {
                    if (best < 0 || l < ht->len[best] ||
                        (l == ht->len[best] && freq[s] > freq[best])) {
                        best = s;
                    }
                }
            }
        }
        if (best < 0) break;
        int delta = 1 << (HUFF_MAX_BITS - ht->len[best]);
        ht->len[best]--;
        kraft += delta;
    }
    huff_build_from_lens(ht);
}

static int huff_encode_bytes(const uint8_t *lits, int nlit, const HuffTable *ht, uint8_t *out) {
    int bitbuf = 0, nbits = 0, nbytes = 0;
    for (int i = 0; i < nlit; i++) {
        int s = lits[i];
        int l = ht->len[s];
        bitbuf = (bitbuf << l) | ht->code[s];
        nbits += l;
        while (nbits >= 8) {
            nbits -= 8;
            out[nbytes++] = (uint8_t)((bitbuf >> nbits) & 255);
            bitbuf &= (1 << nbits) - 1;
        }
    }
    if (nbits > 0) {
        out[nbytes++] = (uint8_t)((bitbuf << (8 - nbits)) & 255);
    }
    out[nbytes++] = 0;
    out[nbytes++] = 0;
    return nbytes;
}

static void huff_decode_bytes(const uint8_t *in, int nbytes, int nlit, const HuffTable *ht,
                              uint8_t *out) {
    int bitbuf = 0, nbits = 0, pos = 0;
    for (int i = 0; i < nlit; i++) {
        while (nbits < HUFF_MAX_BITS) {
            int b = (pos < nbytes) ? in[pos++] : 0;
            bitbuf = (bitbuf << 8) | b;
            nbits += 8;
        }
        int idx = (bitbuf >> (nbits - HUFF_MAX_BITS)) & (HUFF_LUT_SIZE - 1);
        int sym = ht->lut_sym[idx];
        int l = ht->lut_len[idx];
        nbits -= l;
        bitbuf &= (1 << nbits) - 1;
        out[i] = (uint8_t)sym;
    }
}

static void fse_build_from_norm(FseTable *ft) {
    int table_sym[64];
    int next_occ[64];
    int sym_pos[64];
    memset(ft->max_nb, 0, sizeof(ft->max_nb));
    memset(ft->thresh, 0, sizeof(ft->thresh));
    memset(ft->state_tbl, 0, sizeof(ft->state_tbl));

    int pos = 0;
    int mask = ft->tsize - 1;
    for (int s = 0; s < ft->nsyms; s++) {
        int n = ft->norm[s];
        for (int c = 0; c < n; c++) {
            table_sym[pos] = s;
            pos = (pos + ft->step) & mask;
        }
    }

    ft->cumul[0] = 0;
    for (int s = 0; s < ft->nsyms; s++) {
        int n = ft->norm[s];
        ft->cumul[s + 1] = ft->cumul[s] + n;
        next_occ[s] = n;
        sym_pos[s] = ft->cumul[s];
        if (n > 0) {
            int k = 0;
            while ((1 << (k + 1)) <= n) k++;
            int mb = ft->tlog - k;
            ft->max_nb[s] = mb;
            ft->thresh[s] = n << mb;
        }
    }

    for (int u = 0; u < ft->tsize; u++) {
        int s = table_sym[u];
        int x = next_occ[s]++;
        int nb = 0;
        int st = x;
        while (st < ft->tsize) {
            st <<= 1;
            nb++;
        }
        ft->dec_sym[u] = s;
        ft->dec_nb[u] = nb;
        ft->dec_base[u] = st - ft->tsize;
        ft->state_tbl[sym_pos[s]++] = u;
    }
}

static void fse_build(const int *syms, int nseq, int nsyms, int tlog, int step, FseTable *ft) {
    int cnt[64];
    memset(cnt, 0, sizeof(cnt));
    memset(ft->norm, 0, sizeof(ft->norm));
    ft->nsyms = nsyms;
    ft->tlog = tlog;
    ft->tsize = 1 << tlog;
    ft->step = step;

    for (int i = 0; i < nseq; i++) cnt[syms[i]]++;

    int total = 0;
    int max_s = 0;
    for (int s = 0; s < nsyms; s++) {
        if (cnt[s] > 0) {
            int n = (cnt[s] * ft->tsize) / nseq;
            if (n < 1) n = 1;
            ft->norm[s] = n;
            total += n;
            if (cnt[s] > cnt[max_s]) max_s = s;
        }
    }
    if (total < ft->tsize) {
        ft->norm[max_s] += (ft->tsize - total);
        total = ft->tsize;
    }
    while (total > ft->tsize) {
        int best = -1;
        for (int s = 0; s < nsyms; s++) {
            if (ft->norm[s] > 1) {
                if (best < 0 || ft->norm[s] > ft->norm[best]) best = s;
            }
        }
        ft->norm[best]--;
        total--;
    }
    fse_build_from_norm(ft);
}

typedef struct {
    uint8_t *buf;
    int len;
    uint64_t bitbuf;
    int nbits;
} RevBitWriter;

static void rbw_put(RevBitWriter *w, int val, int nb) {
    if (nb <= 0) return;
    uint64_t mask = (1ULL << nb) - 1ULL;
    w->bitbuf |= ((uint64_t)val & mask) << w->nbits;
    w->nbits += nb;
    while (w->nbits >= 8) {
        w->buf[w->len++] = (uint8_t)(w->bitbuf & 255ULL);
        w->bitbuf >>= 8;
        w->nbits -= 8;
    }
}

static int rbw_finish(RevBitWriter *w) {
    rbw_put(w, 1, 1);
    if (w->nbits > 0) {
        w->buf[w->len++] = (uint8_t)(w->bitbuf & 255ULL);
        w->bitbuf = 0;
        w->nbits = 0;
    }
    return w->len;
}

typedef struct {
    const uint8_t *buf;
    int byte_pos;
    uint64_t bitbuf;
    int nbits;
} RevBitReader;

static void rbr_init(RevBitReader *r, const uint8_t *buf, int len) {
    r->buf = buf;
    r->byte_pos = len - 1;
    int last = buf[r->byte_pos];
    int top = 7;
    while (top > 0 && ((last >> top) & 1) == 0) top--;
    r->bitbuf = (uint64_t)(last & ((1 << top) - 1));
    r->nbits = top;
}

static int rbr_read(RevBitReader *r, int nb) {
    if (nb <= 0) return 0;
    while (r->nbits < nb && r->byte_pos > 0) {
        r->byte_pos--;
        r->bitbuf = (r->bitbuf << 8) | (uint64_t)r->buf[r->byte_pos];
        r->nbits += 8;
    }
    r->nbits -= nb;
    int val = (int)((r->bitbuf >> r->nbits) & ((1ULL << nb) - 1ULL));
    r->bitbuf &= (1ULL << r->nbits) - 1ULL;
    return val;
}

static int fse_step_encode(int state, int sym, const FseTable *ft, RevBitWriter *w) {
    int y = state + ft->tsize;
    int nb = ft->max_nb[sym];
    if (y < ft->thresh[sym]) nb--;
    if (nb > 0) {
        rbw_put(w, y & ((1 << nb) - 1), nb);
    }
    int x = y >> nb;
    return ft->state_tbl[ft->cumul[sym] + x - ft->norm[sym]];
}

static int fse_encode_sequences(const int *ll_c, const int *ll_e, const int *ml_c, const int *ml_e,
                                const int *of_c, const int *of_e, int nseq,
                                const FseTable *ft_ll, const FseTable *ft_of, const FseTable *ft_ml,
                                uint8_t *out) {
    RevBitWriter w;
    w.buf = out;
    w.len = 0;
    w.bitbuf = 0;
    w.nbits = 0;
    int st_ll = 0, st_of = 0, st_ml = 0;

    for (int i = nseq - 1; i >= 0; i--) {
        st_ml = fse_step_encode(st_ml, ml_c[i], ft_ml, &w);
        st_of = fse_step_encode(st_of, of_c[i], ft_of, &w);
        st_ll = fse_step_encode(st_ll, ll_c[i], ft_ll, &w);
        rbw_put(&w, of_e[i], of_c[i]);
        rbw_put(&w, ml_e[i], ML_BITS[ml_c[i]]);
        rbw_put(&w, ll_e[i], LL_BITS[ll_c[i]]);
    }
    rbw_put(&w, st_ml, FSE_ML_LOG);
    rbw_put(&w, st_of, FSE_OF_LOG);
    rbw_put(&w, st_ll, FSE_LL_LOG);
    return rbw_finish(&w);
}

static int decompress_block(const uint8_t *p, int plen, uint8_t *dec_out) {
    int off = 0;
    int nlit = (int)rd_u32(p, off);
    off += 4;
    int hlen = (int)rd_u32(p, off);
    off += 4;

    uint8_t dec_lits[BLOCK_SIZE];
    if (nlit > 0) {
        HuffTable ht;
        for (int k = 0; k < 128; k++) {
            int b = p[off++];
            ht.len[k * 2] = b & 15;
            ht.len[k * 2 + 1] = (b >> 4) & 15;
        }
        huff_build_from_lens(&ht);
        huff_decode_bytes(p + off, hlen, nlit, &ht, dec_lits);
        off += hlen;
    }

    int nseq = (int)rd_u32(p, off);
    off += 4;
    int out_pos = 0;
    int lit_pos = 0;

    if (nseq > 0) {
        FseTable ft_ll, ft_of, ft_ml;
        ft_ll.nsyms = FSE_LL_SYMS;
        ft_ll.tlog = FSE_LL_LOG;
        ft_ll.tsize = FSE_LL_SIZE;
        ft_ll.step = FSE_LL_STEP;
        for (int s = 0; s < FSE_LL_SYMS; s++) ft_ll.norm[s] = p[off++];
        fse_build_from_norm(&ft_ll);

        ft_of.nsyms = FSE_OF_SYMS;
        ft_of.tlog = FSE_OF_LOG;
        ft_of.tsize = FSE_OF_SIZE;
        ft_of.step = FSE_OF_STEP;
        for (int s = 0; s < FSE_OF_SYMS; s++) ft_of.norm[s] = p[off++];
        fse_build_from_norm(&ft_of);

        ft_ml.nsyms = FSE_ML_SYMS;
        ft_ml.tlog = FSE_ML_LOG;
        ft_ml.tsize = FSE_ML_SIZE;
        ft_ml.step = FSE_ML_STEP;
        for (int s = 0; s < FSE_ML_SYMS; s++) ft_ml.norm[s] = p[off++];
        fse_build_from_norm(&ft_ml);

        int slen = (int)rd_u32(p, off);
        off += 4;
        RevBitReader r;
        rbr_init(&r, p + off, slen);
        off += slen;

        int st_ll = rbr_read(&r, FSE_LL_LOG);
        int st_of = rbr_read(&r, FSE_OF_LOG);
        int st_ml = rbr_read(&r, FSE_ML_LOG);
        int rep0 = 1, rep1 = 4, rep2 = 8;

        for (int i = 0; i < nseq; i++) {
            int lc = ft_ll.dec_sym[st_ll];
            int oc = ft_of.dec_sym[st_of];
            int mc = ft_ml.dec_sym[st_ml];
            int ll = LL_BASE[lc] + rbr_read(&r, LL_BITS[lc]);
            int ml = ML_BASE[mc] + rbr_read(&r, ML_BITS[mc]);
            int off_val = (1 << oc) + rbr_read(&r, oc);

            st_ll = ft_ll.dec_base[st_ll] + rbr_read(&r, ft_ll.dec_nb[st_ll]);
            st_of = ft_of.dec_base[st_of] + rbr_read(&r, ft_of.dec_nb[st_of]);
            st_ml = ft_ml.dec_base[st_ml] + rbr_read(&r, ft_ml.dec_nb[st_ml]);

            for (int k = 0; k < ll; k++) dec_out[out_pos++] = dec_lits[lit_pos++];

            int dist;
            if (off_val > 3) {
                dist = off_val - 3;
                rep2 = rep1;
                rep1 = rep0;
                rep0 = dist;
            } else if (ll == 0) {
                if (off_val == 1) {
                    dist = rep1;
                    rep1 = rep0;
                    rep0 = dist;
                } else if (off_val == 2) {
                    dist = rep2;
                    rep2 = rep1;
                    rep1 = rep0;
                    rep0 = dist;
                } else {
                    dist = rep0 - 1;
                    rep2 = rep1;
                    rep1 = rep0;
                    rep0 = dist;
                }
            } else {
                if (off_val == 1) {
                    dist = rep0;
                } else if (off_val == 2) {
                    dist = rep1;
                    rep1 = rep0;
                    rep0 = dist;
                } else {
                    dist = rep2;
                    rep2 = rep1;
                    rep1 = rep0;
                    rep0 = dist;
                }
            }

            for (int k = 0; k < ml; k++) {
                dec_out[out_pos] = dec_out[out_pos - dist];
                out_pos++;
            }
        }
    }

    while (lit_pos < nlit) dec_out[out_pos++] = dec_lits[lit_pos++];
    return (off == plen && out_pos == BLOCK_SIZE) ? 1 : 0;
}

int main(void) {
    uint8_t *orig_all = (uint8_t *)malloc((size_t)(NUM_BLOCKS * BLOCK_SIZE));
    uint8_t lits[BLOCK_SIZE];
    int seq_ll[BLOCK_SIZE], seq_ml[BLOCK_SIZE], seq_of[BLOCK_SIZE];
    int ll_c[BLOCK_SIZE], ll_e[BLOCK_SIZE];
    int ml_c[BLOCK_SIZE], ml_e[BLOCK_SIZE];
    int of_c[BLOCK_SIZE], of_e[BLOCK_SIZE];
    uint8_t huff_buf[BLOCK_SIZE * 2 + 16];
    uint8_t seq_buf[BLOCK_SIZE * 4 + 32];

    ByteBuf frame;
    bb_init(&frame, NUM_BLOCKS * BLOCK_SIZE);

    /* Zstd-style frame header (12 bytes) */
    bb_push(&frame, 0x28);
    bb_push(&frame, 0xB5);
    bb_push(&frame, 0x2F);
    bb_push(&frame, 0xFD);
    bb_push(&frame, 0x24);
    bb_push(&frame, NUM_BLOCKS);
    bb_put_u32(&frame, (uint64_t)(NUM_BLOCKS * BLOCK_SIZE));
    bb_put_u16(&frame, BLOCK_SIZE);

    Hash64 raw_fnv = fnv_init();
    int64_t total_seq = 0;
    int64_t total_lit = 0;
    int64_t total_rep = 0;

    for (int blk = 0; blk < NUM_BLOCKS; blk++) {
        uint8_t *raw = orig_all + blk * BLOCK_SIZE;
        gen_block(blk, raw);
        for (int i = 0; i < BLOCK_SIZE; i++) raw_fnv = fnv_byte(raw_fnv, raw[i]);

        int nlit = 0, nseq = 0, rep_hits = 0;
        lz77_compress_block(raw, lits, &nlit, seq_ll, seq_ml, seq_of, &nseq, &rep_hits);
        total_lit += nlit;
        total_seq += nseq;
        total_rep += rep_hits;

        HuffTable ht;
        int hlen = 0;
        if (nlit > 0) {
            huff_build(lits, nlit, &ht);
            hlen = huff_encode_bytes(lits, nlit, &ht, huff_buf);
        }

        FseTable ft_ll, ft_of, ft_ml;
        int slen = 0;
        if (nseq > 0) {
            for (int i = 0; i < nseq; i++) {
                int lc = ll_to_code(seq_ll[i]);
                int mc = ml_to_code(seq_ml[i]);
                int oc = of_to_code(seq_of[i]);
                ll_c[i] = lc;
                ll_e[i] = seq_ll[i] - LL_BASE[lc];
                ml_c[i] = mc;
                ml_e[i] = seq_ml[i] - ML_BASE[mc];
                of_c[i] = oc;
                of_e[i] = seq_of[i] - (1 << oc);
            }
            fse_build(ll_c, nseq, FSE_LL_SYMS, FSE_LL_LOG, FSE_LL_STEP, &ft_ll);
            fse_build(of_c, nseq, FSE_OF_SYMS, FSE_OF_LOG, FSE_OF_STEP, &ft_of);
            fse_build(ml_c, nseq, FSE_ML_SYMS, FSE_ML_LOG, FSE_ML_STEP, &ft_ml);
            slen = fse_encode_sequences(ll_c, ll_e, ml_c, ml_e, of_c, of_e, nseq,
                                        &ft_ll, &ft_of, &ft_ml, seq_buf);
        }

        int payload_len = 8 + (nlit > 0 ? 128 + hlen : 0) + 4 +
                          (nseq > 0 ? FSE_LL_SYMS + FSE_OF_SYMS + FSE_ML_SYMS + 4 + slen : 0);
        int hdr_flag = ((blk == NUM_BLOCKS - 1) ? 1 : 0) | (2 << 1);
        bb_push(&frame, hdr_flag);
        bb_put_u24(&frame, payload_len);

        bb_put_u32(&frame, (uint64_t)nlit);
        bb_put_u32(&frame, (uint64_t)hlen);
        if (nlit > 0) {
            for (int k = 0; k < 128; k++) {
                bb_push(&frame, (ht.len[k * 2] & 15) | ((ht.len[k * 2 + 1] & 15) << 4));
            }
            for (int i = 0; i < hlen; i++) bb_push(&frame, huff_buf[i]);
        }

        bb_put_u32(&frame, (uint64_t)nseq);
        if (nseq > 0) {
            for (int s = 0; s < FSE_LL_SYMS; s++) bb_push(&frame, ft_ll.norm[s]);
            for (int s = 0; s < FSE_OF_SYMS; s++) bb_push(&frame, ft_of.norm[s]);
            for (int s = 0; s < FSE_ML_SYMS; s++) bb_push(&frame, ft_ml.norm[s]);
            bb_put_u32(&frame, (uint64_t)slen);
            for (int i = 0; i < slen; i++) bb_push(&frame, seq_buf[i]);
        }
    }

    /* Frame footer checksum (4 bytes LE) */
    bb_put_u32(&frame, raw_fnv.lo);

    /* Hash entire compressed frame */
    Hash64 frame_fnv = fnv_init();
    for (int i = 0; i < frame.len; i++) frame_fnv = fnv_byte(frame_fnv, frame.data[i]);

    /* Full roundtrip decompress from serialized frame bytes */
    int pos = 0;
    int hdr_ok = (frame.data[0] == 0x28 && frame.data[1] == 0xB5 &&
                  frame.data[2] == 0x2F && frame.data[3] == 0xFD &&
                  frame.data[4] == 0x24 && frame.data[5] == NUM_BLOCKS &&
                  rd_u32(frame.data, 6) == (uint64_t)(NUM_BLOCKS * BLOCK_SIZE) &&
                  rd_u16(frame.data, 10) == BLOCK_SIZE) ? 1 : 0;
    pos = 12;

    uint8_t dec_blk[BLOCK_SIZE];
    Hash64 dec_fnv = fnv_init();
    int64_t mismatches = 0;
    int blocks_ok = 1;

    for (int blk = 0; blk < NUM_BLOCKS; blk++) {
        int hflag = frame.data[pos++];
        int plen = rd_u24(frame.data, pos);
        pos += 3;
        int expect_last = (blk == NUM_BLOCKS - 1) ? 1 : 0;
        if ((hflag & 1) != expect_last || ((hflag >> 1) & 3) != 2) blocks_ok = 0;
        if (!decompress_block(frame.data + pos, plen, dec_blk)) blocks_ok = 0;
        pos += plen;

        const uint8_t *orig = orig_all + blk * BLOCK_SIZE;
        for (int i = 0; i < BLOCK_SIZE; i++) {
            dec_fnv = fnv_byte(dec_fnv, dec_blk[i]);
            if (dec_blk[i] != orig[i]) mismatches++;
        }
    }

    uint64_t footer_chk = rd_u32(frame.data, pos);
    pos += 4;
    int rt_ok = (hdr_ok == 1 && blocks_ok == 1 && pos == frame.len &&
                 mismatches == 0 && footer_chk == dec_fnv.lo) ? 1 : 0;

    printf("comp_zstd_full_frame_lz77_fse blocks=%d raw_bytes=%d comp_bytes=%d "
           "sequences=%lld literals=%lld rep_hits=%lld roundtrip_ok=%d mismatches=%lld "
           "frame_fnv64=%08llx%08llx dec_fnv64=%08llx%08llx\n",
           NUM_BLOCKS, NUM_BLOCKS * BLOCK_SIZE, frame.len,
           (long long)total_seq, (long long)total_lit, (long long)total_rep,
           rt_ok, (long long)mismatches,
           (unsigned long long)frame_fnv.hi, (unsigned long long)frame_fnv.lo,
           (unsigned long long)dec_fnv.hi, (unsigned long long)dec_fnv.lo);

    free(frame.data);
    free(orig_all);
    return rt_ok ? 0 : 1;
}
