/*
 * Brotli-style LZ77 Hash-Chain + Canonical Huffman Codec with Exact CRC32.
 * Pure C99 reference benchmark matching comp_brotli_lz77_huffman.zed bit-for-bit.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BLOCK_SIZE = 16384,
    BLOCKS_PER_SCALE = 24,
    WIN_SIZE = 8192,
    WIN_MASK = 8191,
    HASH_BITS = 13,
    HASH_SIZE = 8192,
    HASH_MASK = 8191,
    MAX_CHAIN = 24,
    MIN_MATCH = 4,
    MAX_MATCH = 131,
    LAZY_THRESH = 24,
    LL_ALPHA = 271,
    EOB_SYM = 270,
    DIST_ALPHA = 30,
    MAX_HUFF_BITS = 12,
    LUT_SIZE = 4096,
    LUT_MASK = 4095
};

static const uint32_t HASH_MULT = 2654435761u;
static const uint32_t CRC32_POLY = 0xEDB88320u;

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

typedef struct {
    IntVec bytes;
    uint64_t acc;
    int cnt;
    int total_bits;
} BitWriter;

typedef struct {
    IntVec ll;
    IntVec mi;
    int matches;
    int literals;
    int ring_hits;
} LzTokens;

typedef struct {
    int bl[LL_ALPHA];
    int code[LL_ALPHA];
    int lut[LUT_SIZE];
} HuffTable;

static void vec_init(IntVec *v, int cap) {
    v->cap = cap > 0 ? cap : 16;
    v->len = 0;
    v->data = (int *)malloc((size_t)v->cap * sizeof(int));
}

static void vec_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void vec_push(IntVec *v, int x) {
    if (v->len >= v->cap) {
        v->cap *= 2;
        v->data = (int *)realloc(v->data, (size_t)v->cap * sizeof(int));
    }
    v->data[v->len++] = x;
}

static uint32_t next_rng(uint32_t s) {
    return s * 1664525u + 1013904223u;
}

static void init_crc32_table(uint32_t tab[256]) {
    for (uint32_t i = 0; i < 256; i++) {
        uint32_t c = i;
        for (int k = 0; k < 8; k++) {
            c = (c & 1u) ? ((c >> 1) ^ CRC32_POLY) : (c >> 1);
        }
        tab[i] = c;
    }
}

static uint32_t crc32_update(uint32_t crc, const int *buf, int len, const uint32_t tab[256]) {
    for (int i = 0; i < len; i++) {
        crc = tab[(crc ^ (uint32_t)(buf[i] & 255)) & 255u] ^ (crc >> 8);
    }
    return crc;
}

static int ilog2_pos(int v) {
    int b = 0;
    while (v > 1) {
        v >>= 1;
        b++;
    }
    return b;
}

static int bitrev(int v, int n) {
    int r = 0;
    for (int i = 0; i < n; i++) {
        r = (r << 1) | ((v >> i) & 1);
    }
    return r;
}

static void push_ascii(int *dst, int *pos, const char *s) {
    while (*s != '\0' && *pos < BLOCK_SIZE) {
        dst[(*pos)++] = (unsigned char)(*s++);
    }
}

static void push_d2(int *dst, int *pos, int v) {
    int x = v % 100;
    if (*pos < BLOCK_SIZE) {
        dst[(*pos)++] = 48 + x / 10;
    }
    if (*pos < BLOCK_SIZE) {
        dst[(*pos)++] = 48 + (x % 10);
    }
}

static void push_le4(int *dst, int *pos, uint32_t w) {
    for (int k = 0; k < 4 && *pos < BLOCK_SIZE; k++) {
        dst[(*pos)++] = (int)((w >> (k * 8)) & 255u);
    }
}

static void gen_json_block(int *dst, int blk, uint32_t rng) {
    static const char *svcs[4] = {
        "\"svc\":\"auth-gw\",\"reg\":\"us-w",
        "\"svc\":\"edge-lb\",\"reg\":\"eu-c",
        "\"svc\":\"kv-node\",\"reg\":\"ap-s",
        "\"svc\":\"tx-core\",\"reg\":\"us-e"
    };
    int pos = 0;
    int rec = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        push_ascii(dst, &pos, "{\"id\":");
        push_d2(dst, &pos, blk * 5 + rec);
        push_ascii(dst, &pos, ",");
        push_ascii(dst, &pos, svcs[(rng >> 17) & 3u]);
        push_d2(dst, &pos, (int)((rng >> 19) & 7u) + 1);
        push_ascii(dst, &pos, "\",\"cpu\":");
        push_d2(dst, &pos, (int)((rng >> 22) & 63u) + 12);
        push_ascii(dst, &pos, ",\"lat\":");
        push_d2(dst, &pos, (int)((rng >> 14) & 31u) + 10);
        push_ascii(dst, &pos, (rng & 7u) ? ",\"ok\":true}\n" : ",\"ok\":false}\n");
        rec++;
    }
}

static void gen_log_block(int *dst, int blk, uint32_t rng) {
    static const char *paths[4] = {
        "GET /api/v2/items/it-",
        "POST /api/v2/cart/ct-",
        "GET /api/v2/users/us-",
        "PUT /api/v2/cache/ch-"
    };
    int pos = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        int warn = ((rng >> 15) & 7u) == 0u;
        push_ascii(dst, &pos, warn ? "WARN  " : "INFO  ");
        push_ascii(dst, &pos, paths[(rng >> 18) & 3u]);
        push_d2(dst, &pos, (int)((rng >> 20) & 31u) + (blk & 7) * 3);
        push_ascii(dst, &pos, warn ? " code=503 ms=" : " code=200 ms=");
        push_d2(dst, &pos, (int)((rng >> 25) & 63u) + 11);
        push_ascii(dst, &pos, ((rng >> 14) & 3u) ? " cache=HIT\n" : " cache=MISS\n");
    }
}

static void gen_binary_block(int *dst, int blk, uint32_t rng, int mix_b64) {
    static const char *b64 =
        "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    int pos = 0;
    for (int r = 0; r < 1024 && pos < BLOCK_SIZE; r++) {
        rng = next_rng(rng);
        if (mix_b64 && (r & 3) == 3) {
            for (int k = 0; k < 16 && pos < BLOCK_SIZE; k++) {
                rng = next_rng(rng);
                dst[pos++] = (unsigned char)b64[(rng >> 22) & 63u];
            }
        } else {
            uint32_t sid = (uint32_t)((r & 15) + (blk & 3) * 16);
            uint32_t val = (uint32_t)(1000 + (r & 15) * 9 + (int)((rng >> 20) & 15u));
            uint32_t w0 = (uint32_t)(blk * 2048 + r * 4);
            uint32_t w1 = (sid & 65535u) | ((val & 65535u) << 16);
            uint32_t w2 = ((r & 7) == 0) ? 66051u : 65537u;
            uint32_t w3 = sid * 19u + (val & 31u);
            push_le4(dst, &pos, w0);
            push_le4(dst, &pos, w1);
            push_le4(dst, &pos, w2);
            push_le4(dst, &pos, w3);
        }
    }
}

static int hash4(const int *src, int p) {
    uint32_t v = (uint32_t)src[p]
        | ((uint32_t)src[p + 1] << 8)
        | ((uint32_t)src[p + 2] << 16)
        | ((uint32_t)src[p + 3] << 24);
    return (int)((v * HASH_MULT) >> (32 - HASH_BITS)) & HASH_MASK;
}

static int match_len_at(const int *src, int a, int b, int limit) {
    int m = 0;
    while (m < limit && src[a + m] == src[b + m]) {
        m++;
    }
    return m;
}

static void find_best_match(
    const int *src, int pos, const int *head, const int *prev, int *out_len, int *out_dist
) {
    int best_len = 0;
    int best_dist = 0;
    if (pos + MIN_MATCH <= BLOCK_SIZE) {
        int h = hash4(src, pos);
        int cur = head[h];
        int rem = BLOCK_SIZE - pos;
        int limit = rem < MAX_MATCH ? rem : MAX_MATCH;
        for (int steps = 0; steps < MAX_CHAIN && cur >= 0; steps++) {
            int dist = pos - cur;
            if (dist <= 0 || dist > WIN_SIZE) {
                break;
            }
            if (best_len == 0 || src[cur + best_len] == src[pos + best_len]) {
                int ml = match_len_at(src, cur, pos, limit);
                if (ml >= MIN_MATCH && ml > best_len) {
                    best_len = ml;
                    best_dist = dist;
                    if (best_len == limit) {
                        break;
                    }
                }
            }
            cur = prev[cur & WIN_MASK];
        }
    }
    *out_len = best_len;
    *out_dist = best_dist;
}

static void encode_len_sym(int ml, int *sym, int *nb, int *extra) {
    int d = ml - MIN_MATCH;
    if (d < 4) {
        *sym = 256 + d;
        *nb = 0;
        *extra = 0;
    } else {
        int msb = ilog2_pos(d);
        int b = msb - 1;
        int top = (d >> b) & 1;
        *sym = 256 + 2 * msb + top;
        *nb = b;
        *extra = d & ((1 << b) - 1);
    }
}

static void encode_dist_sym(int dist, const int ring[4], int *code, int *nb, int *extra) {
    for (int i = 0; i < 4; i++) {
        if (ring[i] == dist) {
            *code = i;
            *nb = 0;
            *extra = 0;
            return;
        }
    }
    if (dist <= 4) {
        *code = 3 + dist;
        *nb = 0;
        *extra = 0;
    } else {
        int d = dist - 1;
        int msb = ilog2_pos(d);
        int b = msb - 1;
        int top = (d >> b) & 1;
        *code = 8 + (msb - 2) * 2 + top;
        *nb = b;
        *extra = d & ((1 << b) - 1);
    }
}

static void update_ring(int ring[4], int dist, int code) {
    if (code == 0) {
        return;
    } else if (code == 1) {
        int t = ring[1];
        ring[1] = ring[0];
        ring[0] = t;
    } else if (code == 2) {
        int t = ring[2];
        ring[2] = ring[1];
        ring[1] = ring[0];
        ring[0] = t;
    } else {
        ring[3] = ring[2];
        ring[2] = ring[1];
        ring[1] = ring[0];
        ring[0] = dist;
    }
}

static void insert_pos(const int *src, int p, int *head, int *prev) {
    if (p + MIN_MATCH <= BLOCK_SIZE) {
        int h = hash4(src, p);
        prev[p & WIN_MASK] = head[h];
        head[h] = p;
    }
}

static void lz_encode(const int *src, LzTokens *tok) {
    int head[HASH_SIZE];
    int prev[WIN_SIZE];
    for (int i = 0; i < HASH_SIZE; i++) {
        head[i] = -1;
    }
    for (int i = 0; i < WIN_SIZE; i++) {
        prev[i] = -1;
    }
    int ring[4] = { 4, 11, 15, 16 };
    vec_init(&tok->ll, BLOCK_SIZE);
    vec_init(&tok->mi, BLOCK_SIZE / 2);
    tok->matches = 0;
    tok->literals = 0;
    tok->ring_hits = 0;

    int pos = 0;
    while (pos < BLOCK_SIZE) {
        int blen = 0, bdist = 0;
        find_best_match(src, pos, head, prev, &blen, &bdist);
        insert_pos(src, pos, head, prev);

        if (blen >= MIN_MATCH && blen < LAZY_THRESH && pos + 1 + MIN_MATCH <= BLOCK_SIZE) {
            int nlen = 0, ndist = 0;
            find_best_match(src, pos + 1, head, prev, &nlen, &ndist);
            if (nlen >= blen + 2) {
                vec_push(&tok->ll, src[pos]);
                tok->literals++;
                pos++;
                continue;
            }
        }

        if (blen >= MIN_MATCH) {
            int lsym = 0, lnb = 0, lex = 0;
            int dcode = 0, dnb = 0, dex = 0;
            encode_len_sym(blen, &lsym, &lnb, &lex);
            encode_dist_sym(bdist, ring, &dcode, &dnb, &dex);
            vec_push(&tok->ll, lsym);
            int packed = (dcode << 23) | (lnb << 20) | (lex << 15) | (dnb << 11) | dex;
            vec_push(&tok->mi, packed);
            tok->matches++;
            if (dcode < 4) {
                tok->ring_hits++;
            }
            update_ring(ring, bdist, dcode);
            for (int k = 1; k < blen; k++) {
                insert_pos(src, pos + k, head, prev);
            }
            pos += blen;
        } else {
            vec_push(&tok->ll, src[pos]);
            tok->literals++;
            pos++;
        }
    }
    vec_push(&tok->ll, EOB_SYM);
}

static void heap_push(int *hf, int *hi, int *hsz, int f, int id) {
    int c = (*hsz)++;
    hf[c] = f;
    hi[c] = id;
    while (c > 0) {
        int p = (c - 1) >> 1;
        if (hf[c] < hf[p] || (hf[c] == hf[p] && hi[c] < hi[p])) {
            int tf = hf[p], ti = hi[p];
            hf[p] = hf[c];
            hi[p] = hi[c];
            hf[c] = tf;
            hi[c] = ti;
            c = p;
        } else {
            break;
        }
    }
}

static void heap_pop(int *hf, int *hi, int *hsz, int *out_f, int *out_id) {
    *out_f = hf[0];
    *out_id = hi[0];
    int n = --(*hsz);
    hf[0] = hf[n];
    hi[0] = hi[n];
    int c = 0;
    for (;;) {
        int l = c * 2 + 1;
        int r = l + 1;
        int best = c;
        if (l < n && (hf[l] < hf[best] || (hf[l] == hf[best] && hi[l] < hi[best]))) {
            best = l;
        }
        if (r < n && (hf[r] < hf[best] || (hf[r] == hf[best] && hi[r] < hi[best]))) {
            best = r;
        }
        if (best == c) {
            break;
        }
        int tf = hf[c], ti = hi[c];
        hf[c] = hf[best];
        hi[c] = hi[best];
        hf[best] = tf;
        hi[best] = ti;
        c = best;
    }
}

static void limit_lengths(int *bl, const int *freq, int n) {
    int kraft = 0;
    for (int s = 0; s < n; s++) {
        if (bl[s] > MAX_HUFF_BITS) {
            bl[s] = MAX_HUFF_BITS;
        }
        if (bl[s] > 0) {
            kraft += 1 << (MAX_HUFF_BITS - bl[s]);
        }
    }
    while (kraft > LUT_SIZE) {
        int pick = -1;
        for (int s = 0; s < n; s++) {
            if (bl[s] > 0 && bl[s] < MAX_HUFF_BITS) {
                if (pick < 0 || bl[s] > bl[pick]
                    || (bl[s] == bl[pick] && freq[s] < freq[pick])
                    || (bl[s] == bl[pick] && freq[s] == freq[pick] && s > pick)) {
                    pick = s;
                }
            }
        }
        bl[pick]++;
        kraft -= 1 << (MAX_HUFF_BITS - bl[pick]);
    }
    while (kraft < LUT_SIZE) {
        int gap = LUT_SIZE - kraft;
        int pick = -1;
        for (int s = 0; s < n; s++) {
            if (bl[s] > 1) {
                int delta = 1 << (MAX_HUFF_BITS - bl[s]);
                if (delta <= gap) {
                    if (pick < 0 || freq[s] > freq[pick]
                        || (freq[s] == freq[pick] && s < pick)) {
                        pick = s;
                    }
                }
            }
        }
        if (pick < 0) {
            break;
        }
        kraft += 1 << (MAX_HUFF_BITS - bl[pick]);
        bl[pick]--;
    }
}

static void build_huff(const int *freq, int n, HuffTable *ht) {
    memset(ht->bl, 0, sizeof(ht->bl));
    memset(ht->code, 0, sizeof(ht->code));
    memset(ht->lut, 0, sizeof(ht->lut));

    int hf[LL_ALPHA * 2];
    int hi[LL_ALPHA * 2];
    int parent[LL_ALPHA * 2];
    for (int i = 0; i < n * 2; i++) {
        parent[i] = -1;
    }
    int hsz = 0;
    int active = 0;
    int last_s = 0;
    for (int s = 0; s < n; s++) {
        if (freq[s] > 0) {
            heap_push(hf, hi, &hsz, freq[s], s);
            active++;
            last_s = s;
        }
    }
    if (active == 1) {
        ht->bl[last_s] = 1;
    } else if (active >= 2) {
        int nxt = n;
        while (hsz > 1) {
            int f1, i1, f2, i2;
            heap_pop(hf, hi, &hsz, &f1, &i1);
            heap_pop(hf, hi, &hsz, &f2, &i2);
            parent[i1] = nxt;
            parent[i2] = nxt;
            heap_push(hf, hi, &hsz, f1 + f2, nxt);
            nxt++;
        }
        for (int s = 0; s < n; s++) {
            if (freq[s] > 0) {
                int d = 0;
                int cur = s;
                while (parent[cur] >= 0) {
                    cur = parent[cur];
                    d++;
                }
                ht->bl[s] = d;
            }
        }
        limit_lengths(ht->bl, freq, n);
    }

    int bl_cnt[MAX_HUFF_BITS + 1] = { 0 };
    for (int s = 0; s < n; s++) {
        if (ht->bl[s] > 0) {
            bl_cnt[ht->bl[s]]++;
        }
    }
    int next_code[MAX_HUFF_BITS + 1] = { 0 };
    int c = 0;
    for (int b = 1; b <= MAX_HUFF_BITS; b++) {
        c = (c + bl_cnt[b - 1]) << 1;
        next_code[b] = c;
    }
    for (int s = 0; s < n; s++) {
        int l = ht->bl[s];
        if (l > 0) {
            int rc = bitrev(next_code[l]++, l);
            ht->code[s] = rc;
            int step = 1 << l;
            int entry = (s << 4) | l;
            for (int k = rc; k < LUT_SIZE; k += step) {
                ht->lut[k] = entry;
            }
        }
    }
}

static void bw_put(BitWriter *bw, int val, int nb) {
    if (nb <= 0) {
        return;
    }
    bw->acc |= ((uint64_t)val << bw->cnt);
    bw->cnt += nb;
    bw->total_bits += nb;
    while (bw->cnt >= 8) {
        vec_push(&bw->bytes, (int)(bw->acc & 255u));
        bw->acc >>= 8;
        bw->cnt -= 8;
    }
}

static void huff_encode_block(
    const LzTokens *tok, const HuffTable *ht_ll, const HuffTable *ht_d, BitWriter *bw
) {
    vec_init(&bw->bytes, BLOCK_SIZE);
    bw->acc = 0;
    bw->cnt = 0;
    bw->total_bits = 0;
    int midx = 0;
    for (int i = 0; i < tok->ll.len; i++) {
        int sym = tok->ll.data[i];
        bw_put(bw, ht_ll->code[sym], ht_ll->bl[sym]);
        if (sym >= 256 && sym < EOB_SYM) {
            int p = tok->mi.data[midx++];
            int dcode = (p >> 23) & 31;
            int lnb = (p >> 20) & 7;
            int lex = (p >> 15) & 31;
            int dnb = (p >> 11) & 15;
            int dex = p & 2047;
            bw_put(bw, lex, lnb);
            bw_put(bw, ht_d->code[dcode], ht_d->bl[dcode]);
            bw_put(bw, dex, dnb);
        }
    }
    if (bw->cnt > 0) {
        vec_push(&bw->bytes, (int)(bw->acc & 255u));
        bw->acc = 0;
        bw->cnt = 0;
    }
}

static int read_bits(const int *bs, int len, int bp, int nb) {
    if (nb <= 0) {
        return 0;
    }
    int bi = bp >> 3;
    int bo = bp & 7;
    uint32_t b0 = (bi < len) ? (uint32_t)bs[bi] : 0u;
    uint32_t b1 = (bi + 1 < len) ? (uint32_t)bs[bi + 1] : 0u;
    uint32_t b2 = (bi + 2 < len) ? (uint32_t)bs[bi + 2] : 0u;
    uint32_t w = b0 | (b1 << 8) | (b2 << 16);
    return (int)((w >> bo) & ((1u << nb) - 1u));
}

static int huff_decode_block(
    const BitWriter *bw, const HuffTable *ht_ll, const HuffTable *ht_d, int *out, int *out_len
) {
    const int *bs = bw->bytes.data;
    int blen = bw->bytes.len;
    int bp = 0;
    int pos = 0;
    int ring[4] = { 4, 11, 15, 16 };
    for (;;) {
        int e = ht_ll->lut[read_bits(bs, blen, bp, MAX_HUFF_BITS)];
        int sym = e >> 4;
        bp += e & 15;
        if (sym == EOB_SYM) {
            break;
        }
        if (sym < 256) {
            if (pos < BLOCK_SIZE) {
                out[pos++] = sym;
            }
        } else {
            int ml;
            if (sym < 260) {
                ml = MIN_MATCH + (sym - 256);
            } else {
                int k = sym - 260;
                int nb = (k >> 1) + 1;
                ml = MIN_MATCH + ((2 + (k & 1)) << nb) + read_bits(bs, blen, bp, nb);
                bp += nb;
            }
            int de = ht_d->lut[read_bits(bs, blen, bp, MAX_HUFF_BITS)];
            int dc = de >> 4;
            bp += de & 15;
            int dist;
            if (dc < 4) {
                dist = ring[dc];
            } else if (dc < 8) {
                dist = dc - 3;
            } else {
                int dk = dc - 8;
                int dnb = (dk >> 1) + 1;
                dist = ((2 + (dk & 1)) << dnb) + read_bits(bs, blen, bp, dnb) + 1;
                bp += dnb;
            }
            update_ring(ring, dist, dc);
            for (int k = 0; k < ml && pos < BLOCK_SIZE; k++) {
                out[pos] = out[pos - dist];
                pos++;
            }
        }
    }
    *out_len = pos;
    return bp;
}

static int parse_scale(const char *s) {
    if (s == NULL || *s == '\0') {
        return 1;
    }
    long long acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = s[i] - '0';
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int nb = scale * BLOCKS_PER_SCALE;
    uint32_t crc_tab[256];
    init_crc32_table(crc_tab);

    int *src = (int *)malloc((size_t)BLOCK_SIZE * sizeof(int));
    int *dec = (int *)malloc((size_t)BLOCK_SIZE * sizeof(int));
    HuffTable ht_ll, ht_d;

    int blocks_ok = 0;
    long long comp_bits = 0;
    long long comp_bytes = 0;
    long long matches = 0;
    long long literals = 0;
    long long ring_hits = 0;
    uint32_t crc_raw = 0xFFFFFFFFu;
    uint32_t crc_dec = 0xFFFFFFFFu;
    uint32_t crc_comp = 0xFFFFFFFFu;

    for (int blk = 0; blk < nb; blk++) {
        uint32_t rng = (uint32_t)(blk + 1) * HASH_MULT + 1234567u;
        int prof = blk & 3;
        if (prof == 0) {
            gen_json_block(src, blk, rng);
        } else if (prof == 1) {
            gen_log_block(src, blk, rng);
        } else {
            gen_binary_block(src, blk, rng, prof == 3);
        }

        LzTokens tok;
        lz_encode(src, &tok);

        int freq_ll[LL_ALPHA] = { 0 };
        int freq_d[DIST_ALPHA] = { 0 };
        for (int i = 0; i < tok.ll.len; i++) {
            freq_ll[tok.ll.data[i]]++;
        }
        for (int i = 0; i < tok.mi.len; i++) {
            freq_d[(tok.mi.data[i] >> 23) & 31]++;
        }
        build_huff(freq_ll, LL_ALPHA, &ht_ll);
        build_huff(freq_d, DIST_ALPHA, &ht_d);

        BitWriter bw;
        huff_encode_block(&tok, &ht_ll, &ht_d, &bw);
        int dec_len = 0;
        int bits_used = huff_decode_block(&bw, &ht_ll, &ht_d, dec, &dec_len);

        uint32_t b_raw = crc32_update(0xFFFFFFFFu, src, BLOCK_SIZE, crc_tab) ^ 0xFFFFFFFFu;
        uint32_t b_dec = crc32_update(0xFFFFFFFFu, dec, dec_len, crc_tab) ^ 0xFFFFFFFFu;
        int ok = (dec_len == BLOCK_SIZE && bits_used == bw.total_bits && b_raw == b_dec);
        for (int i = 0; ok && i < BLOCK_SIZE; i++) {
            if (dec[i] != src[i]) {
                ok = 0;
            }
        }

        blocks_ok += ok;
        comp_bits += bw.total_bits;
        comp_bytes += bw.bytes.len;
        matches += tok.matches;
        literals += tok.literals;
        ring_hits += tok.ring_hits;
        crc_raw = crc32_update(crc_raw, src, BLOCK_SIZE, crc_tab);
        crc_dec = crc32_update(crc_dec, dec, dec_len, crc_tab);
        crc_comp = crc32_update(crc_comp, bw.bytes.data, bw.bytes.len, crc_tab);

        vec_free(&tok.ll);
        vec_free(&tok.mi);
        vec_free(&bw.bytes);
    }

    crc_raw ^= 0xFFFFFFFFu;
    crc_dec ^= 0xFFFFFFFFu;
    crc_comp ^= 0xFFFFFFFFu;

    printf("comp_brotli_lz77_huffman scale=%d blocks=%d block_size=%d win_size=%d huff_bits=%d\n",
           scale, nb, BLOCK_SIZE, WIN_SIZE, MAX_HUFF_BITS);
    printf("result blocks_ok=%d raw_bytes=%lld comp_bits=%lld comp_bytes=%lld matches=%lld "
           "literals=%lld ring_hits=%lld crc32_raw=%08x crc32_dec=%08x crc32_comp=%08x\n",
           blocks_ok, (long long)nb * BLOCK_SIZE, comp_bits, comp_bytes,
           matches, literals, ring_hits, crc_raw, crc_dec, crc_comp);

    free(src);
    free(dec);
    return 0;
}
