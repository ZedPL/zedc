/*
 * Deterministic RFC 1951 DEFLATE-style LZ77 3-Byte Hash-Chain Matcher +
 * Canonical Huffman Tree Builder, Bit-Packed Encoder, and Lossless Decoder
 * Verification Benchmark (C99 Reference).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BLOCK_LEN 16384
#define HASH_BITS 12
#define HASH_SIZE (1 << HASH_BITS)
#define HASH_MASK (HASH_SIZE - 1)
#define MIN_MATCH 3
#define MAX_MATCH 258
#define MAX_DIST 32768
#define MAX_CHAIN 32
#define LITLEN_SYMS 286
#define DIST_SYMS 30
#define MAX_BITS 15
#define FAST_BITS 9
#define FAST_SIZE (1 << FAST_BITS)
#define FAST_MASK (FAST_SIZE - 1)
#define MAX_WORDS (BLOCK_LEN * 2 + 512)
#define M32 0xFFFFFFFFu

static const int LEN_BASE[29] = {
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
    35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258
};

static const int LEN_EXTRA[29] = {
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
    3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0
};

static const int DIST_BASE[30] = {
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
    257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145,
    8193, 12289, 16385, 24577
};

static const int DIST_EXTRA[30] = {
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
    7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13
};

static const char DICT_PHRASE[64] =
    "{\"id\":1024,\"status\":\"ok\",\"type\":\"deflate\",\"len\":258,\"crc\":0}\n";

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static U64 u64_make(uint32_t hi, uint32_t lo) {
    U64 v;
    v.hi = hi;
    v.lo = lo;
    return v;
}

static U64 xorshift64(U64 s) {
    /* s ^= s << 13 */
    uint32_t a_hi = ((s.hi << 13) | (s.lo >> 19)) & M32;
    uint32_t a_lo = (s.lo << 13) & M32;
    s.hi ^= a_hi;
    s.lo ^= a_lo;
    /* s ^= s >> 7 */
    uint32_t b_lo = ((s.lo >> 7) | (s.hi << 25)) & M32;
    uint32_t b_hi = (s.hi >> 7) & M32;
    s.hi ^= b_hi;
    s.lo ^= b_lo;
    /* s ^= s << 17 */
    uint32_t c_hi = ((s.hi << 17) | (s.lo >> 15)) & M32;
    uint32_t c_lo = (s.lo << 17) & M32;
    s.hi ^= c_hi;
    s.lo ^= c_lo;
    return s;
}

static U64 fnv_init(void) {
    return u64_make(3421674724u, 2216829733u);
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t x = lo ^ ((uv >> (k * 8)) & 255u);
        uint64_t p = x * 435u;
        hi = (hi * 435u + (p >> 32) + (x & 16777215u) * 256u) & (uint64_t)M32;
        lo = p & (uint64_t)M32;
    }
    return u64_make((uint32_t)hi, (uint32_t)lo);
}

static void fnv_hex(U64 h, char out[17]) {
    static const char HEX[17] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        uint32_t w = (i < 8) ? h.hi : h.lo;
        int d = (int)((w >> ((7 - (i & 7)) * 4)) & 15u);
        out[i] = HEX[d];
    }
    out[16] = '\0';
}

static void gen_block(int blk, const int dict[64], int src[BLOCK_LEN]) {
    int reg = blk & 3;
    U64 rng = u64_make((uint32_t)(0x9e3779b9u ^ (uint32_t)(blk * 2654435761u)),
                       (uint32_t)(0x85ebca6bu + (uint32_t)(blk * 7919)));
    if (rng.hi == 0 && rng.lo == 0) {
        rng.lo = 1u;
    }
    int prev = 65;
    int i = 0;
    while (i < BLOCK_LEN) {
        rng = xorshift64(rng);
        int r = (int)((rng.lo >> 8) & 1023u);
        if (reg == 0) {
            if (r < 420 && i + 12 <= BLOCK_LEN) {
                int off = (int)(rng.hi & 47u);
                int run = 4 + (int)((rng.lo >> 18) & 7u);
                if (i + run > BLOCK_LEN) {
                    run = BLOCK_LEN - i;
                }
                for (int k = 0; k < run; k++) {
                    src[i + k] = dict[(off + k) & 63];
                }
                i += run;
            } else if (r < 820) {
                src[i++] = dict[r & 63];
            } else {
                src[i++] = 32 + (int)(rng.lo % 95u);
            }
        } else if (reg == 1) {
            if (r < 360 && i > 64) {
                int dist = 8 + (int)(rng.hi & 255u);
                if (dist > i) {
                    dist = i;
                }
                int run = 3 + (int)((rng.lo >> 18) & 15u);
                if (i + run > BLOCK_LEN) {
                    run = BLOCK_LEN - i;
                }
                for (int k = 0; k < run; k++) {
                    src[i + k] = src[i + k - dist];
                }
                i += run;
            } else if (r < 760) {
                src[i++] = 97 + (int)(rng.lo % 26u);
            } else {
                src[i++] = dict[r & 63];
            }
        } else if (reg == 2) {
            if (r < 300) {
                int run = 3 + (int)((rng.lo >> 18) & 15u);
                if (i + run > BLOCK_LEN) {
                    run = BLOCK_LEN - i;
                }
                for (int k = 0; k < run; k++) {
                    src[i + k] = prev;
                }
                i += run;
            } else if (r < 850) {
                int delta = (int)(rng.lo & 15u) - 7;
                prev = (prev + delta + 256) & 255;
                src[i++] = prev;
            } else {
                prev = (int)(rng.lo & 255u);
                src[i++] = prev;
            }
        } else {
            if ((i & 127) < 48) {
                src[i] = dict[(i + (int)(rng.hi & 3u)) & 63];
                i++;
            } else if (r < 450 && i > 32) {
                int dist = 1 + (int)(rng.hi & 31u);
                if (dist > i) {
                    dist = i;
                }
                int run = 3 + (int)((rng.lo >> 18) & 7u);
                if (i + run > BLOCK_LEN) {
                    run = BLOCK_LEN - i;
                }
                for (int k = 0; k < run; k++) {
                    src[i + k] = src[i + k - dist];
                }
                i += run;
            } else {
                src[i++] = (int)(rng.lo & 255u);
            }
        }
    }
}

static int len_to_code(int len) {
    int lo = 0;
    int hi = 28;
    while (lo < hi) {
        int mid = (lo + hi + 1) >> 1;
        if (LEN_BASE[mid] <= len) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    return 257 + lo;
}

static int dist_to_code(int dist) {
    int lo = 0;
    int hi = 29;
    while (lo < hi) {
        int mid = (lo + hi + 1) >> 1;
        if (DIST_BASE[mid] <= dist) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    return lo;
}

static int hash3(const int *src, int pos) {
    return ((src[pos] << 10) ^ (src[pos + 1] << 5) ^ src[pos + 2]) & HASH_MASK;
}

static int lz77_encode(
    const int src[BLOCK_LEN],
    int tok_val[BLOCK_LEN],
    int tok_dist[BLOCK_LEN],
    int litlen_freq[LITLEN_SYMS],
    int dist_freq[DIST_SYMS],
    int *out_matches,
    int *out_lits
) {
    int head[HASH_SIZE];
    int prev[BLOCK_LEN];
    for (int i = 0; i < HASH_SIZE; i++) {
        head[i] = -1;
    }
    for (int i = 0; i < BLOCK_LEN; i++) {
        prev[i] = -1;
    }
    for (int i = 0; i < LITLEN_SYMS; i++) {
        litlen_freq[i] = 0;
    }
    for (int i = 0; i < DIST_SYMS; i++) {
        dist_freq[i] = 0;
    }

    int ntok = 0;
    int matches = 0;
    int lits = 0;
    int pos = 0;

    while (pos < BLOCK_LEN) {
        int best_len = 0;
        int best_dist = 0;
        if (pos + MIN_MATCH <= BLOCK_LEN) {
            int h = hash3(src, pos);
            int max_m = BLOCK_LEN - pos;
            if (max_m > MAX_MATCH) {
                max_m = MAX_MATCH;
            }
            int cand = head[h];
            int steps = 0;
            while (cand >= 0 && steps < MAX_CHAIN) {
                int dist = pos - cand;
                if (dist > MAX_DIST) {
                    break;
                }
                if (best_len < MIN_MATCH || src[cand + best_len] == src[pos + best_len]) {
                    int ml = 0;
                    while (ml < max_m && src[cand + ml] == src[pos + ml]) {
                        ml++;
                    }
                    if (ml >= MIN_MATCH && ml > best_len) {
                        best_len = ml;
                        best_dist = dist;
                        if (ml == max_m) {
                            break;
                        }
                    }
                }
                cand = prev[cand];
                steps++;
            }
            prev[pos] = head[h];
            head[h] = pos;
        }

        if (best_len >= MIN_MATCH) {
            tok_val[ntok] = best_len;
            tok_dist[ntok] = best_dist;
            ntok++;
            matches++;
            litlen_freq[len_to_code(best_len)]++;
            dist_freq[dist_to_code(best_dist)]++;
            int end_p = pos + best_len;
            for (int p = pos + 1; p < end_p; p++) {
                if (p + MIN_MATCH <= BLOCK_LEN) {
                    int h2 = hash3(src, p);
                    prev[p] = head[h2];
                    head[h2] = p;
                }
            }
            pos = end_p;
        } else {
            int lit = src[pos];
            tok_val[ntok] = lit;
            tok_dist[ntok] = 0;
            ntok++;
            lits++;
            litlen_freq[lit]++;
            pos++;
        }
    }
    litlen_freq[256]++;
    *out_matches = matches;
    *out_lits = lits;
    return ntok;
}

typedef struct {
    int code[LITLEN_SYMS];
    int len[LITLEN_SYMS];
} HuffEnc;

typedef struct {
    int fast_sym[FAST_SIZE];
    int fast_len[FAST_SIZE];
    int first_code[MAX_BITS + 1];
    int first_sym[MAX_BITS + 1];
    int count[MAX_BITS + 1];
    int sorted[LITLEN_SYMS];
} HuffDec;

static int bit_reverse(int v, int nbits) {
    int r = 0;
    for (int i = 0; i < nbits; i++) {
        r = (r << 1) | ((v >> i) & 1);
    }
    return r;
}

static int heap_less(int a, int b, const int *w) {
    if (w[a] != w[b]) {
        return w[a] < w[b];
    }
    return a < b;
}

static void heap_push(int *heap, int *hsz, int node, const int *w) {
    int i = (*hsz)++;
    heap[i] = node;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (heap_less(heap[i], heap[p], w)) {
            int tmp = heap[i];
            heap[i] = heap[p];
            heap[p] = tmp;
            i = p;
        } else {
            break;
        }
    }
}

static int heap_pop(int *heap, int *hsz, const int *w) {
    int top = heap[0];
    int n = --(*hsz);
    heap[0] = heap[n];
    int i = 0;
    while (1) {
        int l = (i << 1) + 1;
        int r = l + 1;
        int best = i;
        if (l < n && heap_less(heap[l], heap[best], w)) {
            best = l;
        }
        if (r < n && heap_less(heap[r], heap[best], w)) {
            best = r;
        }
        if (best != i) {
            int tmp = heap[i];
            heap[i] = heap[best];
            heap[best] = tmp;
            i = best;
        } else {
            break;
        }
    }
    return top;
}

static void build_huff_lengths(const int *freq, int nsym, int *lens) {
    for (int s = 0; s < nsym; s++) {
        lens[s] = 0;
    }
    int sym_of[LITLEN_SYMS];
    int w[LITLEN_SYMS * 2];
    int parent[LITLEN_SYMS * 2];
    int depth[LITLEN_SYMS * 2];
    int heap[LITLEN_SYMS * 2];
    int hsz = 0;
    int active = 0;

    for (int s = 0; s < nsym; s++) {
        if (freq[s] > 0) {
            sym_of[active] = s;
            w[active] = freq[s];
            parent[active] = -1;
            heap_push(heap, &hsz, active, w);
            active++;
        }
    }
    if (active == 0) {
        lens[0] = 1;
        return;
    }
    if (active == 1) {
        lens[sym_of[0]] = 1;
        return;
    }

    int next_node = active;
    while (hsz > 1) {
        int a = heap_pop(heap, &hsz, w);
        int b = heap_pop(heap, &hsz, w);
        w[next_node] = w[a] + w[b];
        parent[next_node] = -1;
        parent[a] = next_node;
        parent[b] = next_node;
        heap_push(heap, &hsz, next_node, w);
        next_node++;
    }

    int root = next_node - 1;
    depth[root] = 0;
    for (int i = root - 1; i >= 0; i--) {
        depth[i] = depth[parent[i]] + 1;
    }

    int kraft = 0;
    for (int i = 0; i < active; i++) {
        int d = depth[i];
        if (d > MAX_BITS) {
            d = MAX_BITS;
        }
        lens[sym_of[i]] = d;
        kraft += (1 << (MAX_BITS - d));
    }

    int target = 1 << MAX_BITS;
    while (kraft > target) {
        int best_s = -1;
        int best_l = 0;
        for (int s = 0; s < nsym; s++) {
            int l = lens[s];
            if (l > 0 && l < MAX_BITS && l >= best_l) {
                best_l = l;
                best_s = s;
            }
        }
        lens[best_s] = best_l + 1;
        kraft -= (1 << (MAX_BITS - 1 - best_l));
    }
    while (kraft < target) {
        int rem = target - kraft;
        int best_s = -1;
        int best_l = MAX_BITS + 1;
        for (int s = 0; s < nsym; s++) {
            int l = lens[s];
            if (l > 1 && (1 << (MAX_BITS - l)) <= rem && l < best_l) {
                best_l = l;
                best_s = s;
            }
        }
        lens[best_s] = best_l - 1;
        kraft += (1 << (MAX_BITS - best_l));
    }
}

static void build_canonical_enc(const int *lens, int nsym, HuffEnc *enc) {
    int bl_count[MAX_BITS + 1];
    int next_code[MAX_BITS + 1];
    for (int b = 0; b <= MAX_BITS; b++) {
        bl_count[b] = 0;
        next_code[b] = 0;
    }
    for (int s = 0; s < nsym; s++) {
        enc->len[s] = lens[s];
        enc->code[s] = 0;
        if (lens[s] > 0) {
            bl_count[lens[s]]++;
        }
    }
    int code = 0;
    for (int b = 1; b <= MAX_BITS; b++) {
        code = (code + bl_count[b - 1]) << 1;
        next_code[b] = code;
    }
    for (int s = 0; s < nsym; s++) {
        int l = lens[s];
        if (l > 0) {
            enc->code[s] = bit_reverse(next_code[l], l);
            next_code[l]++;
        }
    }
}

static void build_canonical_dec(const int *lens, int nsym, HuffDec *dec) {
    for (int i = 0; i < FAST_SIZE; i++) {
        dec->fast_sym[i] = 0;
        dec->fast_len[i] = 0;
    }
    for (int b = 0; b <= MAX_BITS; b++) {
        dec->count[b] = 0;
        dec->first_code[b] = 0;
        dec->first_sym[b] = 0;
    }
    for (int s = 0; s < nsym; s++) {
        if (lens[s] > 0) {
            dec->count[lens[s]]++;
        }
    }
    int next_code[MAX_BITS + 1];
    int offs[MAX_BITS + 1];
    int code = 0;
    int sym_off = 0;
    for (int b = 1; b <= MAX_BITS; b++) {
        code = (code + dec->count[b - 1]) << 1;
        dec->first_code[b] = code;
        next_code[b] = code;
        dec->first_sym[b] = sym_off;
        offs[b] = sym_off;
        sym_off += dec->count[b];
    }
    for (int s = 0; s < nsym; s++) {
        int l = lens[s];
        if (l > 0) {
            dec->sorted[offs[l]++] = s;
            int raw = next_code[l]++;
            if (l <= FAST_BITS) {
                int rev = bit_reverse(raw, l);
                int step = 1 << l;
                for (int idx = rev; idx < FAST_SIZE; idx += step) {
                    dec->fast_sym[idx] = s;
                    dec->fast_len[idx] = l;
                }
            }
        }
    }
}

typedef struct {
    int words[MAX_WORDS];
    int nw;
    int bitbuf;
    int bitcnt;
    int total_bits;
} BitWriter;

static void bw_init(BitWriter *bw) {
    bw->nw = 0;
    bw->bitbuf = 0;
    bw->bitcnt = 0;
    bw->total_bits = 0;
}

static void bw_put(BitWriter *bw, int val, int nbits) {
    bw->bitbuf |= (val << bw->bitcnt);
    bw->bitcnt += nbits;
    bw->total_bits += nbits;
    while (bw->bitcnt >= 16) {
        bw->words[bw->nw++] = bw->bitbuf & 65535;
        bw->bitbuf >>= 16;
        bw->bitcnt -= 16;
    }
}

static void bw_flush(BitWriter *bw) {
    if (bw->bitcnt > 0) {
        bw->words[bw->nw++] = bw->bitbuf & 65535;
        bw->bitbuf = 0;
        bw->bitcnt = 0;
    }
}

typedef struct {
    const int *words;
    int nw;
    int wi;
    int bitbuf;
    int bitcnt;
} BitReader;

static void br_init(BitReader *br, const int *words, int nw) {
    br->words = words;
    br->nw = nw;
    br->wi = 0;
    br->bitbuf = 0;
    br->bitcnt = 0;
}

static void br_refill(BitReader *br) {
    if (br->bitcnt < 16 && br->wi < br->nw) {
        br->bitbuf |= (br->words[br->wi++] << br->bitcnt);
        br->bitcnt += 16;
    }
}

static int br_read(BitReader *br, int nbits) {
    if (nbits == 0) {
        return 0;
    }
    br_refill(br);
    int v = br->bitbuf & ((1 << nbits) - 1);
    br->bitbuf >>= nbits;
    br->bitcnt -= nbits;
    return v;
}

static int br_decode_huff(BitReader *br, const HuffDec *dec) {
    br_refill(br);
    int idx = br->bitbuf & FAST_MASK;
    int fl = dec->fast_len[idx];
    if (fl > 0) {
        br->bitbuf >>= fl;
        br->bitcnt -= fl;
        return dec->fast_sym[idx];
    }
    int code = 0;
    for (int b = 1; b <= MAX_BITS; b++) {
        br_refill(br);
        code = (code << 1) | (br->bitbuf & 1);
        br->bitbuf >>= 1;
        br->bitcnt -= 1;
        int cnt = dec->count[b];
        if (cnt > 0 && code >= dec->first_code[b] && code < dec->first_code[b] + cnt) {
            return dec->sorted[dec->first_sym[b] + (code - dec->first_code[b])];
        }
    }
    return -1;
}

static void deflate_encode_block(
    const int tok_val[BLOCK_LEN],
    const int tok_dist[BLOCK_LEN],
    int ntok,
    const HuffEnc *ll_enc,
    const HuffEnc *d_enc,
    int hlit,
    int hdist,
    BitWriter *bw
) {
    bw_init(bw);
    /* Block header: BFINAL=1 (1b), BTYPE=2 (2b), HLIT-257 (5b), HDIST-1 (5b) */
    bw_put(bw, 1, 1);
    bw_put(bw, 2, 2);
    bw_put(bw, hlit - 257, 5);
    bw_put(bw, hdist - 1, 5);
    for (int s = 0; s < hlit; s++) {
        bw_put(bw, ll_enc->len[s], 4);
    }
    for (int s = 0; s < hdist; s++) {
        bw_put(bw, d_enc->len[s], 4);
    }
    for (int i = 0; i < ntok; i++) {
        int d = tok_dist[i];
        int v = tok_val[i];
        if (d == 0) {
            bw_put(bw, ll_enc->code[v], ll_enc->len[v]);
        } else {
            int lc = len_to_code(v);
            int lidx = lc - 257;
            bw_put(bw, ll_enc->code[lc], ll_enc->len[lc]);
            if (LEN_EXTRA[lidx] > 0) {
                bw_put(bw, v - LEN_BASE[lidx], LEN_EXTRA[lidx]);
            }
            int dc = dist_to_code(d);
            bw_put(bw, d_enc->code[dc], d_enc->len[dc]);
            if (DIST_EXTRA[dc] > 0) {
                bw_put(bw, d - DIST_BASE[dc], DIST_EXTRA[dc]);
            }
        }
    }
    bw_put(bw, ll_enc->code[256], ll_enc->len[256]);
    bw_flush(bw);
}

static int deflate_decode_verify(
    const int *words,
    int nw,
    const int src[BLOCK_LEN],
    int64_t *out_acc
) {
    BitReader br;
    br_init(&br, words, nw);
    int bfinal = br_read(&br, 1);
    int btype = br_read(&br, 2);
    int hlit = br_read(&br, 5) + 257;
    int hdist = br_read(&br, 5) + 1;

    int err = (bfinal != 1 || btype != 2 || hlit > LITLEN_SYMS || hdist > DIST_SYMS) ? 1 : 0;
    int ll_lens[LITLEN_SYMS];
    int d_lens[DIST_SYMS];
    for (int s = 0; s < LITLEN_SYMS; s++) {
        ll_lens[s] = (s < hlit) ? br_read(&br, 4) : 0;
    }
    for (int s = 0; s < DIST_SYMS; s++) {
        d_lens[s] = (s < hdist) ? br_read(&br, 4) : 0;
    }

    HuffDec ll_dec;
    HuffDec d_dec;
    build_canonical_dec(ll_lens, LITLEN_SYMS, &ll_dec);
    build_canonical_dec(d_lens, DIST_SYMS, &d_dec);

    int dec_buf[BLOCK_LEN];
    int out_pos = 0;
    while (1) {
        int sym = br_decode_huff(&br, &ll_dec);
        if (sym < 0) {
            err++;
            break;
        }
        if (sym == 256) {
            break;
        }
        if (sym < 256) {
            if (out_pos < BLOCK_LEN) {
                dec_buf[out_pos++] = sym;
            } else {
                err++;
                break;
            }
        } else {
            int lidx = sym - 257;
            int len = LEN_BASE[lidx] + br_read(&br, LEN_EXTRA[lidx]);
            int dsym = br_decode_huff(&br, &d_dec);
            if (dsym < 0 || dsym >= DIST_SYMS) {
                err++;
                break;
            }
            int dist = DIST_BASE[dsym] + br_read(&br, DIST_EXTRA[dsym]);
            if (dist <= 0 || dist > out_pos || out_pos + len > BLOCK_LEN) {
                err++;
                break;
            }
            for (int k = 0; k < len; k++) {
                dec_buf[out_pos] = dec_buf[out_pos - dist];
                out_pos++;
            }
        }
    }

    if (out_pos != BLOCK_LEN) {
        err++;
    }
    int64_t acc = 0;
    for (int i = 0; i < out_pos; i++) {
        if (dec_buf[i] != src[i]) {
            err++;
        }
        acc = (acc * 31 + dec_buf[i] + 1) & 2147483647;
    }
    *out_acc = acc;
    return err;
}

static int64_t hash_words(const int *w, int nw) {
    int64_t cw = 0;
    for (int i = 0; i < nw; i++) {
        cw = (cw * 131 + w[i]) & 2147483647;
    }
    return cw;
}

static int parse_scale(const char *s) {
    if (!s || s[0] == '\0') {
        return 1;
    }
    int a = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int b = (int)(unsigned char)s[i] - 48;
        if (b < 0 || b > 9 || a > 1000000) {
            return 1;
        }
        a = a * 10 + b;
    }
    return (a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int n_blocks = 12 * scale;

    int dict[64];
    for (int i = 0; i < 64; i++) {
        dict[i] = (int)(unsigned char)DICT_PHRASE[i];
    }

    int src[BLOCK_LEN];
    int tok_val[BLOCK_LEN];
    int tok_dist[BLOCK_LEN];
    int litlen_freq[LITLEN_SYMS];
    int dist_freq[DIST_SYMS];
    int ll_lens[LITLEN_SYMS];
    int d_lens[DIST_SYMS];
    HuffEnc ll_enc;
    HuffEnc d_enc;
    BitWriter bw;

    int64_t raw_bits = 0;
    int64_t comp_bits = 0;
    int64_t total_matches = 0;
    int64_t total_lits = 0;
    int64_t total_err = 0;
    U64 h = fnv_init();

    for (int blk = 0; blk < n_blocks; blk++) {
        gen_block(blk, dict, src);
        int matches = 0;
        int lits = 0;
        int ntok = lz77_encode(src, tok_val, tok_dist, litlen_freq, dist_freq, &matches, &lits);
        build_huff_lengths(litlen_freq, LITLEN_SYMS, ll_lens);
        build_huff_lengths(dist_freq, DIST_SYMS, d_lens);
        build_canonical_enc(ll_lens, LITLEN_SYMS, &ll_enc);
        build_canonical_enc(d_lens, DIST_SYMS, &d_enc);

        int hlit = 257;
        for (int s = LITLEN_SYMS - 1; s >= 257; s--) {
            if (ll_lens[s] > 0) {
                hlit = s + 1;
                break;
            }
        }
        int hdist = 1;
        for (int s = DIST_SYMS - 1; s >= 1; s--) {
            if (d_lens[s] > 0) {
                hdist = s + 1;
                break;
            }
        }

        deflate_encode_block(tok_val, tok_dist, ntok, &ll_enc, &d_enc, hlit, hdist, &bw);
        int64_t dacc = 0;
        int derr = deflate_decode_verify(bw.words, bw.nw, src, &dacc);
        int64_t wh = hash_words(bw.words, bw.nw);

        h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(h, dacc), bw.total_bits), matches), wh);
        raw_bits += (int64_t)BLOCK_LEN * 8;
        comp_bits += (int64_t)bw.total_bits;
        total_matches += matches;
        total_lits += lits;
        total_err += derr;
    }

    U64 hf = fnv_i64(fnv_i64(fnv_i64(h, comp_bits), total_matches), total_lits);
    char hex[17];
    fnv_hex(hf, hex);

    printf(
        "comp_deflate_lz77_huff scale=%d blocks=%d block_len=%d hash_bits=%d\n"
        "deflate raw_bits=%lld comp_bits=%lld matches=%lld lits=%lld err=%lld fnv64=%s\n",
        scale,
        n_blocks,
        BLOCK_LEN,
        HASH_BITS,
        (long long)raw_bits,
        (long long)comp_bits,
        (long long)total_matches,
        (long long)total_lits,
        (long long)total_err,
        hex
    );
    return (total_err == 0) ? 0 : 1;
}
