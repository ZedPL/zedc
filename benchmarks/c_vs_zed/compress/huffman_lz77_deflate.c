/*
 * Deterministic Deflate-Style LZ77 Hash-Chain Matcher + Canonical Huffman
 * Encoder/Decoder Round-Trip Benchmark over 131,072 bytes of structured
 * synthetic text (pure C99, zero external dependencies beyond libc + -lm).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TEXT_LEN 131072
#define ROUNDS 24

#define WINDOW_SIZE 32768
#define WINDOW_MASK 32767
#define HASH_BITS 13
#define HASH_SIZE 8192
#define HASH_MASK 8191
#define MIN_MATCH 3
#define MAX_MATCH 258
#define MAX_CHAIN 48
#define NICE_LEN 64
#define LAZY_THRESH 32

#define LITLEN_SYMS 286
#define DIST_SYMS 30
#define MAX_BITS 15
#define FAST_BITS 9
#define FAST_SIZE 512
#define FAST_MASK 511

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

static uint32_t xorshift32(uint32_t x) {
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return x;
}

static int append_str(uint8_t *buf, int pos, int cap, const char *s) {
    while (*s != '\0' && pos < cap) {
        buf[pos++] = (uint8_t)(*s++);
    }
    return pos;
}

static int append_dec(uint8_t *buf, int pos, int cap, uint32_t v, int width) {
    uint8_t tmp[12];
    int n = 0;
    if (v == 0) {
        tmp[n++] = (uint8_t)'0';
    } else {
        while (v > 0 && n < 12) {
            tmp[n++] = (uint8_t)('0' + (v % 10U));
            v /= 10U;
        }
    }
    while (n < width && n < 12) {
        tmp[n++] = (uint8_t)'0';
    }
    for (int i = n - 1; i >= 0 && pos < cap; i--) {
        buf[pos++] = tmp[i];
    }
    return pos;
}

static int append_hex4(uint8_t *buf, int pos, int cap, uint32_t v) {
    static const char HEX[16] = "0123456789abcdef";
    for (int i = 3; i >= 0 && pos < cap; i--) {
        buf[pos++] = (uint8_t)HEX[(v >> (i * 4)) & 15U];
    }
    return pos;
}

static void gen_structured_text(uint8_t *buf, int n, int round_idx) {
    static const char *LVLS[4] = {"INFO", "WARN", "DEBUG", "ERROR"};
    static const char *SVCS[8] = {
        "gateway", "auth-svc", "billing", "indexer",
        "storage", "metrics", "worker-q", "cache-l2"
    };
    static const char *MSGS[8] = {
        "request completed cleanly in nominal latency band",
        "cache lookup miss fell back to primary shard read",
        "batch flush committed checkpoint segment to wal",
        "retry policy backed off after transient timeout",
        "connection pool recycled idle keepalive socket",
        "schema validation passed for incoming event payload",
        "compaction merged sorted sstables without conflict",
        "rate limiter admitted burst token from bucket"
    };

    uint32_t rng = (0x9E3779B9U ^ ((uint32_t)round_idx * 0x85EBCA6BU)) | 1U;
    uint32_t ts = 1700000000U + (uint32_t)round_idx * 10000U;
    int pos = 0;
    int rec = 0;

    while (pos < n) {
        rng = xorshift32(rng);
        uint32_t r1 = rng;
        rng = xorshift32(rng);
        uint32_t r2 = rng;

        ts += 1U + (r1 & 7U);
        int lvl = (int)((r1 >> 3) & 3U);
        int svc = (int)((r1 >> 5) & 7U);
        int msg = (int)((r1 >> 8) & 7U);
        uint32_t req_id = (r2 & 0xFFFFU);
        uint32_t lat_ms = 1U + ((r2 >> 16) & 511U);
        uint32_t status = ((r2 >> 25) & 7U) == 0U ? 503U : 200U;

        pos = append_str(buf, pos, n, "{\"ts\":");
        pos = append_dec(buf, pos, n, ts, 10);
        pos = append_str(buf, pos, n, ",\"seq\":");
        pos = append_dec(buf, pos, n, (uint32_t)rec, 5);
        pos = append_str(buf, pos, n, ",\"lvl\":\"");
        pos = append_str(buf, pos, n, LVLS[lvl]);
        pos = append_str(buf, pos, n, "\",\"svc\":\"");
        pos = append_str(buf, pos, n, SVCS[svc]);
        pos = append_str(buf, pos, n, "\",\"req\":\"r");
        pos = append_hex4(buf, pos, n, req_id);
        pos = append_str(buf, pos, n, "\",\"code\":");
        pos = append_dec(buf, pos, n, status, 3);
        pos = append_str(buf, pos, n, ",\"ms\":");
        pos = append_dec(buf, pos, n, lat_ms, 1);
        pos = append_str(buf, pos, n, ",\"msg\":\"");
        pos = append_str(buf, pos, n, MSGS[msg]);
        if ((rec & 3) == 0) {
            pos = append_str(buf, pos, n, " [shard=");
            pos = append_dec(buf, pos, n, (r1 >> 11) & 15U, 2);
            pos = append_str(buf, pos, n, "]");
        }
        pos = append_str(buf, pos, n, "\"}\n");
        rec++;
    }
}

static inline int hash3(const uint8_t *src, int pos) {
    int h = ((int)src[pos] << 10) ^ ((int)src[pos + 1] << 5) ^ (int)src[pos + 2];
    return h & HASH_MASK;
}

static int len_to_idx(int len) {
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
    return lo;
}

static int dist_to_sym(int dist) {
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

static void find_best_match(
    const uint8_t *src,
    int n,
    int pos,
    int cur,
    const int *prev,
    int *out_len,
    int *out_dist
) {
    int best_len = MIN_MATCH - 1;
    int best_dist = 0;
    int max_len = n - pos;
    if (max_len > MAX_MATCH) {
        max_len = MAX_MATCH;
    }
    int steps = 0;
    uint8_t b0 = src[pos];
    uint8_t b1 = src[pos + 1];
    uint8_t b2 = src[pos + 2];

    while (cur >= 0 && steps < MAX_CHAIN) {
        int dist = pos - cur;
        if (dist <= 0 || dist > WINDOW_SIZE) {
            break;
        }
        if (src[cur + best_len] == src[pos + best_len] &&
            src[cur] == b0 && src[cur + 1] == b1 && src[cur + 2] == b2) {
            int l = 3;
            while (l < max_len && src[cur + l] == src[pos + l]) {
                l++;
            }
            if (l > best_len) {
                best_len = l;
                best_dist = dist;
                if (best_len >= NICE_LEN || best_len == max_len) {
                    break;
                }
            }
        }
        int next = prev[cur & WINDOW_MASK];
        if (next >= cur) {
            break;
        }
        cur = next;
        steps++;
    }
    *out_len = (best_len >= MIN_MATCH) ? best_len : 0;
    *out_dist = best_dist;
}

typedef struct {
    int *tok_val;
    int *tok_dist;
    int ntok;
    int ll_freq[LITLEN_SYMS];
    int d_freq[DIST_SYMS];
    int lits;
    int matches;
    int lazy_wins;
} LzResult;

static void lz77_compress(const uint8_t *src, int n, int *head, int *prev, LzResult *res) {
    for (int i = 0; i < HASH_SIZE; i++) {
        head[i] = -1;
    }
    for (int i = 0; i < WINDOW_SIZE; i++) {
        prev[i] = -1;
    }
    memset(res->ll_freq, 0, sizeof(res->ll_freq));
    memset(res->d_freq, 0, sizeof(res->d_freq));
    res->ntok = 0;
    res->lits = 0;
    res->matches = 0;
    res->lazy_wins = 0;

    int pos = 0;
    while (pos < n) {
        if (pos + MIN_MATCH <= n) {
            int h = hash3(src, pos);
            int cur = head[h];
            prev[pos & WINDOW_MASK] = cur;
            head[h] = pos;

            int mlen = 0;
            int mdist = 0;
            find_best_match(src, n, pos, cur, prev, &mlen, &mdist);

            if (mlen >= MIN_MATCH) {
                if (mlen < LAZY_THRESH && pos + 1 + MIN_MATCH <= n) {
                    int h2 = hash3(src, pos + 1);
                    int cur2 = head[h2];
                    int mlen2 = 0;
                    int mdist2 = 0;
                    find_best_match(src, n, pos + 1, cur2, prev, &mlen2, &mdist2);
                    if (mlen2 > mlen + 1) {
                        int lit = (int)src[pos];
                        res->tok_val[res->ntok] = lit;
                        res->tok_dist[res->ntok] = 0;
                        res->ntok++;
                        res->ll_freq[lit]++;
                        res->lits++;
                        res->lazy_wins++;
                        pos++;
                        continue;
                    }
                }
                res->tok_val[res->ntok] = 256 + mlen;
                res->tok_dist[res->ntok] = mdist;
                res->ntok++;
                res->ll_freq[257 + len_to_idx(mlen)]++;
                res->d_freq[dist_to_sym(mdist)]++;
                res->matches++;

                for (int k = 1; k < mlen; k++) {
                    int p = pos + k;
                    if (p + MIN_MATCH <= n) {
                        int hk = hash3(src, p);
                        prev[p & WINDOW_MASK] = head[hk];
                        head[hk] = p;
                    }
                }
                pos += mlen;
                continue;
            }
        }
        int lit = (int)src[pos];
        res->tok_val[res->ntok] = lit;
        res->tok_dist[res->ntok] = 0;
        res->ntok++;
        res->ll_freq[lit]++;
        res->lits++;
        pos++;
    }
    res->ll_freq[256] = 1;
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
            int t = heap[i];
            heap[i] = heap[p];
            heap[p] = t;
            i = p;
        } else {
            break;
        }
    }
}

static int heap_pop(int *heap, int *hsz, const int *w) {
    int top = heap[0];
    int last = heap[--(*hsz)];
    if (*hsz > 0) {
        heap[0] = last;
        int i = 0;
        for (;;) {
            int l = (i << 1) + 1;
            int r = l + 1;
            int s = i;
            if (l < *hsz && heap_less(heap[l], heap[s], w)) {
                s = l;
            }
            if (r < *hsz && heap_less(heap[r], heap[s], w)) {
                s = r;
            }
            if (s != i) {
                int t = heap[i];
                heap[i] = heap[s];
                heap[s] = t;
                i = s;
            } else {
                break;
            }
        }
    }
    return top;
}

static void build_huff_lengths(const int *freq, int nsym, int *lens) {
    int weight[LITLEN_SYMS * 2];
    int parent[LITLEN_SYMS * 2];
    int heap[LITLEN_SYMS * 2];
    int hsz = 0;
    int active = 0;
    int single_sym = -1;

    for (int i = 0; i < nsym; i++) {
        lens[i] = 0;
        weight[i] = freq[i];
        parent[i] = -1;
        if (freq[i] > 0) {
            heap_push(heap, &hsz, i, weight);
            active++;
            single_sym = i;
        }
    }

    if (active == 0) {
        lens[0] = 1;
        return;
    }
    if (active == 1) {
        lens[single_sym] = 1;
        return;
    }

    int next_node = nsym;
    while (hsz > 1) {
        int a = heap_pop(heap, &hsz, weight);
        int b = heap_pop(heap, &hsz, weight);
        weight[next_node] = weight[a] + weight[b];
        parent[next_node] = -1;
        parent[a] = next_node;
        parent[b] = next_node;
        heap_push(heap, &hsz, next_node, weight);
        next_node++;
    }

    int overflow = 0;
    for (int i = 0; i < nsym; i++) {
        if (freq[i] > 0) {
            int d = 0;
            int cur = i;
            while (parent[cur] >= 0) {
                d++;
                cur = parent[cur];
            }
            if (d > MAX_BITS) {
                d = MAX_BITS;
                overflow = 1;
            }
            lens[i] = d;
        }
    }

    if (overflow) {
        int kraft = 0;
        int limit = 1 << MAX_BITS;
        for (int i = 0; i < nsym; i++) {
            if (lens[i] > 0) {
                kraft += 1 << (MAX_BITS - lens[i]);
            }
        }
        while (kraft > limit) {
            int best = -1;
            for (int i = 0; i < nsym; i++) {
                if (lens[i] > 0 && lens[i] < MAX_BITS) {
                    if (best < 0 || lens[i] > lens[best]) {
                        best = i;
                    }
                }
            }
            if (best < 0) {
                break;
            }
            kraft -= 1 << (MAX_BITS - lens[best] - 1);
            lens[best]++;
        }
        while (kraft < limit) {
            int best = -1;
            for (int i = 0; i < nsym; i++) {
                if (lens[i] > 1) {
                    int gain = 1 << (MAX_BITS - lens[i]);
                    if (kraft + gain <= limit) {
                        if (best < 0 || lens[i] < lens[best]) {
                            best = i;
                        }
                    }
                }
            }
            if (best < 0) {
                break;
            }
            kraft += 1 << (MAX_BITS - lens[best]);
            lens[best]--;
        }
    }
}

static int rev_bits(int v, int n) {
    int r = 0;
    for (int i = 0; i < n; i++) {
        r = (r << 1) | ((v >> i) & 1);
    }
    return r;
}

static void build_canonical_codes(const int *lens, int nsym, int *codes) {
    int bl_count[MAX_BITS + 1];
    int next_code[MAX_BITS + 1];
    memset(bl_count, 0, sizeof(bl_count));
    memset(next_code, 0, sizeof(next_code));

    for (int i = 0; i < nsym; i++) {
        if (lens[i] > 0) {
            bl_count[lens[i]]++;
        }
    }
    int code = 0;
    for (int b = 1; b <= MAX_BITS; b++) {
        code = (code + bl_count[b - 1]) << 1;
        next_code[b] = code;
    }
    for (int i = 0; i < nsym; i++) {
        int l = lens[i];
        if (l > 0) {
            codes[i] = rev_bits(next_code[l], l);
            next_code[l]++;
        } else {
            codes[i] = 0;
        }
    }
}

typedef struct {
    uint32_t *words;
    int nw;
    uint64_t bb;
    int bc;
    int total_bits;
} BitWriter;

static inline void bw_put(BitWriter *bw, uint32_t val, int nbits) {
    bw->bb |= ((uint64_t)val) << bw->bc;
    bw->bc += nbits;
    bw->total_bits += nbits;
    if (bw->bc >= 32) {
        bw->words[bw->nw++] = (uint32_t)(bw->bb & 0xFFFFFFFFU);
        bw->bb >>= 32;
        bw->bc -= 32;
    }
}

static void bw_flush(BitWriter *bw) {
    if (bw->bc > 0) {
        bw->words[bw->nw++] = (uint32_t)(bw->bb & 0xFFFFFFFFU);
        bw->bb = 0;
        bw->bc = 0;
    }
}

static int last_nonzero(const int *arr, int n, int min_len) {
    int r = n;
    while (r > min_len && arr[r - 1] == 0) {
        r--;
    }
    return r;
}

static void encode_block(
    const LzResult *lz,
    const int *ll_codes,
    const int *ll_lens,
    const int *d_codes,
    const int *d_lens,
    BitWriter *bw
) {
    int hlit = last_nonzero(ll_lens, LITLEN_SYMS, 257);
    int hdist = last_nonzero(d_lens, DIST_SYMS, 1);
    bw_put(bw, (uint32_t)(hlit - 257), 5);
    bw_put(bw, (uint32_t)(hdist - 1), 5);
    for (int i = 0; i < hlit; i++) {
        bw_put(bw, (uint32_t)ll_lens[i], 4);
    }
    for (int i = 0; i < hdist; i++) {
        bw_put(bw, (uint32_t)d_lens[i], 4);
    }

    for (int i = 0; i < lz->ntok; i++) {
        int v = lz->tok_val[i];
        if (v < 256) {
            bw_put(bw, (uint32_t)ll_codes[v], ll_lens[v]);
        } else {
            int mlen = v - 256;
            int li = len_to_idx(mlen);
            int lsym = 257 + li;
            bw_put(bw, (uint32_t)ll_codes[lsym], ll_lens[lsym]);
            if (LEN_EXTRA[li] > 0) {
                bw_put(bw, (uint32_t)(mlen - LEN_BASE[li]), LEN_EXTRA[li]);
            }
            int mdist = lz->tok_dist[i];
            int ds = dist_to_sym(mdist);
            bw_put(bw, (uint32_t)d_codes[ds], d_lens[ds]);
            if (DIST_EXTRA[ds] > 0) {
                bw_put(bw, (uint32_t)(mdist - DIST_BASE[ds]), DIST_EXTRA[ds]);
            }
        }
    }
    bw_put(bw, (uint32_t)ll_codes[256], ll_lens[256]);
    bw_flush(bw);
}

typedef struct {
    int fast_sym[FAST_SIZE];
    int fast_len[FAST_SIZE];
    int first_code[MAX_BITS + 1];
    int first_sym[MAX_BITS + 1];
    int count[MAX_BITS + 1];
    int sorted[LITLEN_SYMS];
} HuffDec;

static void build_huff_dec(const int *lens, int nsym, HuffDec *dec) {
    memset(dec->fast_sym, 0, sizeof(dec->fast_sym));
    memset(dec->fast_len, 0, sizeof(dec->fast_len));
    memset(dec->count, 0, sizeof(dec->count));
    memset(dec->first_code, 0, sizeof(dec->first_code));
    memset(dec->first_sym, 0, sizeof(dec->first_sym));

    for (int i = 0; i < nsym; i++) {
        if (lens[i] > 0) {
            dec->count[lens[i]]++;
        }
    }
    int code = 0;
    int sym_off = 0;
    int offs[MAX_BITS + 1];
    memset(offs, 0, sizeof(offs));
    for (int b = 1; b <= MAX_BITS; b++) {
        code = (code + dec->count[b - 1]) << 1;
        dec->first_code[b] = code;
        dec->first_sym[b] = sym_off;
        offs[b] = sym_off;
        sym_off += dec->count[b];
    }
    for (int i = 0; i < nsym; i++) {
        int l = lens[i];
        if (l > 0) {
            int idx = offs[l]++;
            dec->sorted[idx] = i;
            if (l <= FAST_BITS) {
                int c = dec->first_code[l] + (idx - dec->first_sym[l]);
                int rc = rev_bits(c, l);
                int step = 1 << l;
                for (int f = rc; f < FAST_SIZE; f += step) {
                    dec->fast_sym[f] = i;
                    dec->fast_len[f] = l;
                }
            }
        }
    }
}

typedef struct {
    const uint32_t *words;
    int nw;
    int wi;
    uint64_t bb;
    int bc;
} BitReader;

static inline void br_refill(BitReader *br, int need) {
    if (br->bc < need && br->wi < br->nw) {
        br->bb |= ((uint64_t)br->words[br->wi++]) << br->bc;
        br->bc += 32;
    }
}

static inline uint32_t br_get(BitReader *br, int nbits) {
    br_refill(br, nbits);
    uint32_t v = (uint32_t)(br->bb & ((1ULL << nbits) - 1ULL));
    br->bb >>= nbits;
    br->bc -= nbits;
    return v;
}

static inline int decode_sym(BitReader *br, const HuffDec *dec) {
    br_refill(br, MAX_BITS);
    int peek = (int)(br->bb & FAST_MASK);
    int fl = dec->fast_len[peek];
    if (fl > 0) {
        br->bb >>= fl;
        br->bc -= fl;
        return dec->fast_sym[peek];
    }
    int code = 0;
    for (int b = 1; b <= MAX_BITS; b++) {
        code = (code << 1) | (int)(br->bb & 1ULL);
        br->bb >>= 1;
        br->bc--;
        int diff = code - dec->first_code[b];
        if (diff >= 0 && diff < dec->count[b]) {
            return dec->sorted[dec->first_sym[b] + diff];
        }
    }
    return -1;
}

static uint32_t crc32_buf(const uint8_t *buf, int n, uint32_t init) {
    uint32_t crc = init ^ 0xFFFFFFFFU;
    for (int i = 0; i < n; i++) {
        crc ^= (uint32_t)buf[i];
        for (int b = 0; b < 8; b++) {
            uint32_t mask = (crc & 1U) ? 0xEDB88320U : 0U;
            crc = (crc >> 1) ^ mask;
        }
    }
    return crc ^ 0xFFFFFFFFU;
}

static uint64_t fnv64_words(uint64_t h, const uint32_t *words, int nw) {
    for (int i = 0; i < nw; i++) {
        uint32_t w = words[i];
        for (int k = 0; k < 4; k++) {
            h ^= (uint64_t)((w >> (k * 8)) & 0xFFU);
            h *= 1099511628211ULL;
        }
    }
    return h;
}

static int decode_and_verify(
    const uint32_t *words,
    int nw,
    const uint8_t *expected,
    uint8_t *out,
    int n
) {
    BitReader br;
    br.words = words;
    br.nw = nw;
    br.wi = 0;
    br.bb = 0;
    br.bc = 0;

    int hlit = (int)br_get(&br, 5) + 257;
    int hdist = (int)br_get(&br, 5) + 1;
    int ll_lens[LITLEN_SYMS];
    int d_lens[DIST_SYMS];
    memset(ll_lens, 0, sizeof(ll_lens));
    memset(d_lens, 0, sizeof(d_lens));

    for (int i = 0; i < hlit; i++) {
        ll_lens[i] = (int)br_get(&br, 4);
    }
    for (int i = 0; i < hdist; i++) {
        d_lens[i] = (int)br_get(&br, 4);
    }

    HuffDec ll_dec;
    HuffDec d_dec;
    build_huff_dec(ll_lens, LITLEN_SYMS, &ll_dec);
    build_huff_dec(d_lens, DIST_SYMS, &d_dec);

    int pos = 0;
    for (;;) {
        int sym = decode_sym(&br, &ll_dec);
        if (sym < 0 || sym == 256) {
            break;
        }
        if (sym < 256) {
            if (pos >= n) {
                return 0;
            }
            out[pos++] = (uint8_t)sym;
        } else {
            int li = sym - 257;
            if (li < 0 || li >= 29) {
                return 0;
            }
            int mlen = LEN_BASE[li];
            if (LEN_EXTRA[li] > 0) {
                mlen += (int)br_get(&br, LEN_EXTRA[li]);
            }
            int ds = decode_sym(&br, &d_dec);
            if (ds < 0 || ds >= DIST_SYMS) {
                return 0;
            }
            int mdist = DIST_BASE[ds];
            if (DIST_EXTRA[ds] > 0) {
                mdist += (int)br_get(&br, DIST_EXTRA[ds]);
            }
            if (mdist <= 0 || mdist > pos || pos + mlen > n) {
                return 0;
            }
            for (int k = 0; k < mlen; k++) {
                out[pos] = out[pos - mdist];
                pos++;
            }
        }
    }

    if (pos != n) {
        return 0;
    }
    for (int i = 0; i < n; i++) {
        if (out[i] != expected[i]) {
            return 0;
        }
    }
    return 1;
}

int main(void) {
    uint8_t *raw = (uint8_t *)malloc((size_t)TEXT_LEN);
    uint8_t *dec = (uint8_t *)malloc((size_t)TEXT_LEN);
    int *head = (int *)malloc((size_t)HASH_SIZE * sizeof(int));
    int *prev = (int *)malloc((size_t)WINDOW_SIZE * sizeof(int));
    int *tok_val = (int *)malloc((size_t)TEXT_LEN * sizeof(int));
    int *tok_dist = (int *)malloc((size_t)TEXT_LEN * sizeof(int));
    uint32_t *words = (uint32_t *)malloc((size_t)TEXT_LEN * sizeof(uint32_t));
    if (!raw || !dec || !head || !prev || !tok_val || !tok_dist || !words) {
        free(raw);
        free(dec);
        free(head);
        free(prev);
        free(tok_val);
        free(tok_dist);
        free(words);
        return 1;
    }

    int64_t total_raw_bits = 0;
    int64_t total_comp_bits = 0;
    int64_t total_lits = 0;
    int64_t total_matches = 0;
    int64_t total_lazy = 0;
    int verified = 0;
    uint32_t crc_acc = 0U;
    uint64_t fnv_acc = 14695981039346656037ULL;

    for (int r = 0; r < ROUNDS; r++) {
        gen_structured_text(raw, TEXT_LEN, r);

        LzResult lz;
        lz.tok_val = tok_val;
        lz.tok_dist = tok_dist;
        lz77_compress(raw, TEXT_LEN, head, prev, &lz);

        int ll_lens[LITLEN_SYMS];
        int d_lens[DIST_SYMS];
        int ll_codes[LITLEN_SYMS];
        int d_codes[DIST_SYMS];
        build_huff_lengths(lz.ll_freq, LITLEN_SYMS, ll_lens);
        build_huff_lengths(lz.d_freq, DIST_SYMS, d_lens);
        build_canonical_codes(ll_lens, LITLEN_SYMS, ll_codes);
        build_canonical_codes(d_lens, DIST_SYMS, d_codes);

        BitWriter bw;
        bw.words = words;
        bw.nw = 0;
        bw.bb = 0;
        bw.bc = 0;
        bw.total_bits = 0;
        encode_block(&lz, ll_codes, ll_lens, d_codes, d_lens, &bw);

        int ok = decode_and_verify(bw.words, bw.nw, raw, dec, TEXT_LEN);
        verified += ok;
        crc_acc = crc32_buf(dec, TEXT_LEN, crc_acc);
        fnv_acc = fnv64_words(fnv_acc, bw.words, bw.nw);

        total_raw_bits += (int64_t)TEXT_LEN * 8;
        total_comp_bits += (int64_t)bw.total_bits;
        total_lits += (int64_t)lz.lits;
        total_matches += (int64_t)lz.matches;
        total_lazy += (int64_t)lz.lazy_wins;
    }

    printf(
        "huffman_lz77_deflate rounds=%d bytes=%d raw_bits=%lld comp_bits=%lld "
        "lits=%lld matches=%lld lazy=%lld verified=%d/%d crc32=%08x fnv64=%016llx\n",
        ROUNDS,
        TEXT_LEN,
        (long long)total_raw_bits,
        (long long)total_comp_bits,
        (long long)total_lits,
        (long long)total_matches,
        (long long)total_lazy,
        verified,
        ROUNDS,
        crc_acc,
        (unsigned long long)fnv_acc
    );

    free(raw);
    free(dec);
    free(head);
    free(prev);
    free(tok_val);
    free(tok_dist);
    free(words);
    return (verified == ROUNDS) ? 0 : 1;
}
