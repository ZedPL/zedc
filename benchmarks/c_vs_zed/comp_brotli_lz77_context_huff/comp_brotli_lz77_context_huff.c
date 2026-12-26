/*
 * Deterministic Brotli-Style Hash-Chain LZ77 Matcher + 64-Context Clustered
 * Canonical Huffman Block Codec + Lossless Decode Verification Benchmark (C99).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    NUM_BLOCKS = 128,
    BLOCK_SIZE = 16384,
    WIN_SIZE = 8192,
    WIN_MASK = 8191,
    HASH_SIZE = 4096,
    HASH_MASK = 4095,
    MAX_CHAIN = 24,
    MIN_MATCH = 3,
    MAX_MATCH = 258,
    NUM_LIT_CTX = 64,
    NUM_LIT_TREES = 4,
    NUM_DIST_TREES = 2,
    INS_ALPHA = 30,
    COPY_ALPHA = 17,
    COPY_EOB = 16,
    DIST_ALPHA = 36,
    MAX_BL = 12,
    LUT_SIZE = 4096,
    LUT_MASK = 4095
};

static const uint32_t HASH_MULT = 506832829u;

typedef struct {
    int r0, r1, r2, r3;
} Ring;

typedef struct {
    uint32_t hi, lo;
} Fnv64;

typedef struct {
    int bl[256];
    int code[256];
    int lut[LUT_SIZE];
    int n;
} HuffTable;

typedef struct {
    uint8_t *bytes;
    int len;
    int cap;
    uint64_t acc;
    int cnt;
    int total_bits;
} BitWriter;

typedef struct {
    const uint8_t *bytes;
    int len;
    int pos;
    uint64_t acc;
    int cnt;
    int bits_read;
} BitReader;

typedef struct {
    int *ins_len;
    int *copy_len;
    int *dist_code;
    int *dist_nb;
    int *dist_ex;
    int n_cmd;
    uint8_t *lits;
    int n_lit;
    int matches;
    int ring_hits;
    int delta_hits;
    int lazy_wins;
} LzBlock;

static uint32_t next_rng(uint32_t s) {
    return s * 1664525u + 1013904223u;
}

static Fnv64 fnv_byte(Fnv64 h, int b) {
    uint64_t x = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t prod = x * 435u;
    uint32_t hi = (uint32_t)(((uint64_t)h.hi * 435u + (prod >> 32) + ((x & 0xFFFFFFu) << 8)) & 0xFFFFFFFFu);
    uint32_t lo = (uint32_t)(prod & 0xFFFFFFFFu);
    Fnv64 out = {hi, lo};
    return out;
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

static int lit_class(int b) {
    if (b <= 32) return 0;
    if (b >= 48 && b <= 57) return 1;
    if (b >= 65 && b <= 90) return 2;
    if (b >= 97 && b <= 122) return 3;
    if (b == 34 || b == 39 || b == 60 || b == 62 || b == 123 || b == 125 || b == 91 || b == 93 || b == 58 ||
        b == 44 || b == 61)
        return 4;
    if (b == 47 || b == 45 || b == 95 || b == 46 || b == 63 || b == 38) return 5;
    if (b <= 126) return 6;
    return 7;
}

static int push_str(uint8_t *dst, int pos, const char *s) {
    while (*s && pos < BLOCK_SIZE) {
        dst[pos++] = (uint8_t)(*s++);
    }
    return pos;
}

static int push_d2(uint8_t *dst, int pos, int v) {
    int x = v % 100;
    if (x < 0) x += 100;
    if (pos < BLOCK_SIZE) dst[pos++] = (uint8_t)(48 + x / 10);
    if (pos < BLOCK_SIZE) dst[pos++] = (uint8_t)(48 + x % 10);
    return pos;
}

static int push_le4(uint8_t *dst, int pos, uint32_t w) {
    for (int k = 0; k < 4 && pos < BLOCK_SIZE; k++) {
        dst[pos++] = (uint8_t)((w >> (k * 8)) & 255u);
    }
    return pos;
}

static void gen_block(int blk, uint8_t *dst) {
    uint32_t rng = next_rng((uint32_t)(blk * 2654435 + 135792468));
    int prof = blk & 3;
    int pos = 0;
    static const char *svcs[4] = {"edge-gw", "auth-v2", "kv-node", "cdn-pop"};
    static const char *routes[4] = {"GET /v2/items/it-", "POST /v2/cart/ct-", "GET /v2/users/us-",
                                    "PUT /v2/cache/ch-"};
    int rec = 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        if (prof == 0) {
            pos = push_str(dst, pos, "{\"id\":\"n");
            pos = push_d2(dst, pos, blk * 7 + rec);
            pos = push_str(dst, pos, "\",\"svc\":\"");
            pos = push_str(dst, pos, svcs[(rng >> 16) & 3]);
            pos = push_str(dst, pos, "\",\"cpu\":");
            pos = push_d2(dst, pos, (int)((rng >> 20) & 63) + 10);
            pos = push_str(dst, pos, ",\"mem\":");
            pos = push_d2(dst, pos, (int)((rng >> 26) & 63) + 32);
            pos = push_str(dst, pos, ((rng & 7) != 0) ? ",\"ok\":true}\n" : ",\"ok\":false}\n");
        } else if (prof == 1) {
            pos = push_str(dst, pos, ((rng >> 14) & 7) == 0 ? "WARN " : "INFO ");
            pos = push_str(dst, pos, routes[(rng >> 17) & 3]);
            pos = push_d2(dst, pos, (int)((rng >> 21) & 31) + 10);
            pos = push_str(dst, pos, " status=");
            pos = push_str(dst, pos, ((rng >> 11) & 15) == 0 ? "503" : "200");
            pos = push_str(dst, pos, " ms=");
            pos = push_d2(dst, pos, (int)((rng >> 24) & 63) + 1);
            pos = push_str(dst, pos, " host=");
            pos = push_str(dst, pos, svcs[(rng >> 8) & 3]);
            pos = push_str(dst, pos, "\n");
        } else if (prof == 2) {
            uint32_t base = ((uint32_t)(rec & 15) << 24) | ((uint32_t)((rng >> 20) & 7) << 16) |
                            ((uint32_t)((rec * 3) & 31) << 8) | (uint32_t)((rng >> 16) & 15);
            pos = push_le4(dst, pos, base);
            pos = push_le4(dst, pos, base + 4u);
            pos = push_le4(dst, pos, base ^ 0x00010003u);
            if ((rng & 3) == 0) {
                pos = push_le4(dst, pos, rng);
            }
        } else {
            pos = push_str(dst, pos, "K=");
            pos = push_d2(dst, pos, (int)((rng >> 18) & 15));
            pos = push_str(dst, pos, ";V=");
            int n = 4 + (int)((rng >> 22) & 7);
            for (int k = 0; k < n && pos < BLOCK_SIZE; k++) {
                rng = next_rng(rng);
                dst[pos++] = (uint8_t)(((rng >> 16) & 127) + 64);
            }
            pos = push_str(dst, pos, "\n");
        }
        rec++;
    }
}

static int hash4(const uint8_t *src, int p) {
    uint32_t v = (uint32_t)src[p] | ((uint32_t)src[p + 1] << 8) | ((uint32_t)src[p + 2] << 16) |
                 ((uint32_t)src[p + 3] << 24);
    return (int)(((v * HASH_MULT) >> 20) & (uint32_t)HASH_MASK);
}

static void encode_varlen(int v, int *sym, int *nb, int *ex) {
    if (v < 4) {
        *sym = v;
        *nb = 0;
        *ex = 0;
    } else {
        int msb = ilog2_pos(v);
        int nbits = msb - 1;
        int sub = (v >> nbits) & 1;
        *sym = 2 * msb + sub;
        *nb = nbits;
        *ex = v & ((1 << nbits) - 1);
    }
}

static int decode_varlen(int sym, int ex) {
    if (sym < 4) return sym;
    int msb = sym >> 1;
    int sub = sym & 1;
    int nbits = msb - 1;
    return ((2 + sub) << nbits) | ex;
}

static int varlen_nbits(int sym) {
    return (sym < 4) ? 0 : ((sym >> 1) - 1);
}

static int dist_short_code(int dist, Ring rg) {
    if (dist == rg.r0) return 0;
    if (dist == rg.r1) return 1;
    if (dist == rg.r2) return 2;
    if (dist == rg.r3) return 3;
    if (dist == rg.r0 - 1) return 4;
    if (dist == rg.r0 + 1) return 5;
    if (dist == rg.r0 - 2) return 6;
    if (dist == rg.r0 + 2) return 7;
    if (dist == rg.r0 - 3) return 8;
    if (dist == rg.r0 + 3) return 9;
    return -1;
}

static void encode_dist(int dist, Ring rg, int *code, int *nb, int *ex) {
    int sc = dist_short_code(dist, rg);
    if (sc >= 0) {
        *code = sc;
        *nb = 0;
        *ex = 0;
    } else {
        int d = dist - 1;
        int vsym = 0;
        encode_varlen(d, &vsym, nb, ex);
        *code = 10 + vsym;
    }
}

static int dist_nbits(int code) {
    return (code < 10) ? 0 : varlen_nbits(code - 10);
}

static int decode_dist(int code, int ex, Ring rg) {
    if (code == 0) return rg.r0;
    if (code == 1) return rg.r1;
    if (code == 2) return rg.r2;
    if (code == 3) return rg.r3;
    if (code == 4) return rg.r0 - 1;
    if (code == 5) return rg.r0 + 1;
    if (code == 6) return rg.r0 - 2;
    if (code == 7) return rg.r0 + 2;
    if (code == 8) return rg.r0 - 3;
    if (code == 9) return rg.r0 + 3;
    return decode_varlen(code - 10, ex) + 1;
}

static Ring update_ring(Ring rg, int dist, int code) {
    if (code == 0) return rg;
    if (code == 1) {
        Ring n = {rg.r1, rg.r0, rg.r2, rg.r3};
        return n;
    }
    if (code == 2) {
        Ring n = {rg.r2, rg.r0, rg.r1, rg.r3};
        return n;
    }
    if (code == 3) {
        Ring n = {rg.r3, rg.r0, rg.r1, rg.r2};
        return n;
    }
    Ring n = {dist, rg.r0, rg.r1, rg.r2};
    return n;
}

static int match_score(int ml, int dist, Ring rg) {
    int sc = dist_short_code(dist, rg);
    int pen = 22;
    if (sc >= 0 && sc < 4) pen = 0;
    else if (sc >= 4) pen = 4;
    else if (dist <= 64) pen = 10;
    else if (dist <= 512) pen = 16;
    return ml * 16 - pen;
}

static void find_best_match(const uint8_t *src, int pos, const int *head, const int *prev, Ring rg,
                            int *out_len, int *out_dist, int *out_score) {
    *out_len = 0;
    *out_dist = 0;
    *out_score = -1000000;
    if (pos + 4 > BLOCK_SIZE) return;
    int max_ml = BLOCK_SIZE - pos;
    if (max_ml > MAX_MATCH) max_ml = MAX_MATCH;
    int cur = head[hash4(src, pos)];
    int steps = 0;
    while (cur >= 0 && steps < MAX_CHAIN) {
        int dist = pos - cur;
        if (dist <= 0 || dist > WIN_SIZE) break;
        if (src[cur] == src[pos] && src[cur + 1] == src[pos + 1] && src[cur + 2] == src[pos + 2]) {
            int ml = 3;
            while (ml < max_ml && src[cur + ml] == src[pos + ml]) ml++;
            int sc = dist_short_code(dist, rg);
            if (ml >= 4 || dist <= 1024 || sc >= 0) {
                int s = match_score(ml, dist, rg);
                if (s > *out_score) {
                    *out_score = s;
                    *out_len = ml;
                    *out_dist = dist;
                    if (ml == max_ml) break;
                }
            }
        }
        cur = prev[cur & WIN_MASK];
        steps++;
    }
}

static void insert_pos(const uint8_t *src, int p, int *head, int *prev) {
    if (p + 4 <= BLOCK_SIZE) {
        int h = hash4(src, p);
        prev[p & WIN_MASK] = head[h];
        head[h] = p;
    }
}

static void lz_encode(const uint8_t *src, LzBlock *lz) {
    int head[HASH_SIZE];
    int prev[WIN_SIZE];
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int i = 0; i < WIN_SIZE; i++) prev[i] = -1;
    Ring rg = {4, 11, 15, 16};
    lz->n_cmd = 0;
    lz->n_lit = 0;
    lz->matches = 0;
    lz->ring_hits = 0;
    lz->delta_hits = 0;
    lz->lazy_wins = 0;
    int pos = 0;
    int pending_lits = 0;
    while (pos < BLOCK_SIZE) {
        int blen = 0, bdist = 0, bscore = 0;
        find_best_match(src, pos, head, prev, rg, &blen, &bdist, &bscore);
        insert_pos(src, pos, head, prev);
        int lazy = 0;
        if (blen >= MIN_MATCH && blen < 20 && pos + 5 <= BLOCK_SIZE) {
            int nlen = 0, ndist = 0, nscore = 0;
            find_best_match(src, pos + 1, head, prev, rg, &nlen, &ndist, &nscore);
            if (nlen >= MIN_MATCH && nscore >= bscore + 16) lazy = 1;
        }
        if (blen >= MIN_MATCH && !lazy) {
            int dcode = 0, dnb = 0, dex = 0;
            encode_dist(bdist, rg, &dcode, &dnb, &dex);
            int ci = lz->n_cmd++;
            lz->ins_len[ci] = pending_lits;
            lz->copy_len[ci] = blen;
            lz->dist_code[ci] = dcode;
            lz->dist_nb[ci] = dnb;
            lz->dist_ex[ci] = dex;
            pending_lits = 0;
            lz->matches++;
            if (dcode < 4) lz->ring_hits++;
            else if (dcode < 10) lz->delta_hits++;
            rg = update_ring(rg, bdist, dcode);
            for (int k = 1; k < blen; k++) insert_pos(src, pos + k, head, prev);
            pos += blen;
        } else {
            if (lazy) lz->lazy_wins++;
            lz->lits[lz->n_lit++] = src[pos];
            pending_lits++;
            pos++;
        }
    }
    int ci = lz->n_cmd++;
    lz->ins_len[ci] = pending_lits;
    lz->copy_len[ci] = 0;
    lz->dist_code[ci] = 0;
    lz->dist_nb[ci] = 0;
    lz->dist_ex[ci] = 0;
}

static void limit_lengths(int *bl, const int *freq, int n) {
    int kraft = 0;
    for (int s = 0; s < n; s++) {
        if (bl[s] > MAX_BL) bl[s] = MAX_BL;
        if (bl[s] > 0) kraft += 1 << (MAX_BL - bl[s]);
    }
    while (kraft > LUT_SIZE) {
        int pk = -1;
        for (int s = 0; s < n; s++) {
            int bs = bl[s], fs = freq[s];
            if (bs > 0 && bs < MAX_BL) {
                if (pk < 0 || bs > bl[pk] || (bs == bl[pk] && (fs < freq[pk] || (fs == freq[pk] && s > pk))))
                    pk = s;
            }
        }
        bl[pk]++;
        kraft -= 1 << (MAX_BL - bl[pk]);
    }
    while (kraft < LUT_SIZE) {
        int gap = LUT_SIZE - kraft;
        int pk = -1;
        for (int s = 0; s < n; s++) {
            int bs = bl[s], fs = freq[s];
            if (bs > 1 && (1 << (MAX_BL - bs)) <= gap) {
                if (pk < 0 || fs > freq[pk] || (fs == freq[pk] && s < pk)) pk = s;
            }
        }
        if (pk < 0) break;
        int obs = bl[pk];
        bl[pk] = obs - 1;
        kraft += 1 << (MAX_BL - obs);
    }
}

static void build_huff_from_bl(HuffTable *ht, int n) {
    ht->n = n;
    int cnt[MAX_BL + 1];
    int next_code[MAX_BL + 1];
    for (int i = 0; i <= MAX_BL; i++) {
        cnt[i] = 0;
        next_code[i] = 0;
    }
    for (int s = 0; s < n; s++) {
        ht->code[s] = 0;
        if (ht->bl[s] > 0) cnt[ht->bl[s]]++;
    }
    int c = 0;
    for (int b = 1; b <= MAX_BL; b++) {
        c = (c + cnt[b - 1]) << 1;
        next_code[b] = c;
    }
    for (int i = 0; i < LUT_SIZE; i++) ht->lut[i] = 0;
    for (int s = 0; s < n; s++) {
        int l = ht->bl[s];
        if (l > 0) {
            int rc = bitrev(next_code[l]++, l);
            ht->code[s] = rc;
            int step = 1 << l;
            int val = (s << 4) | l;
            for (int idx = rc; idx < LUT_SIZE; idx += step) ht->lut[idx] = val;
        }
    }
}

static void build_huff(const int *freq, int n, HuffTable *ht) {
    int act = 0, last = 0;
    for (int s = 0; s < n; s++) {
        ht->bl[s] = 0;
        if (freq[s] > 0) {
            act++;
            last = s;
        }
    }
    if (act == 1) {
        ht->bl[last] = 1;
    } else if (act > 1) {
        int w[512];
        int par[512];
        for (int i = 0; i < n * 2; i++) {
            w[i] = (i < n) ? freq[i] : 0;
            par[i] = -1;
        }
        for (int t = 0; t < act - 1; t++) {
            int nxt = n + t;
            int i1 = -1, f1 = 0, i2 = -1, f2 = 0;
            for (int j = 0; j < nxt; j++) {
                int fj = w[j];
                if (fj > 0 && (i1 < 0 || fj < f1)) {
                    i2 = i1;
                    f2 = f1;
                    i1 = j;
                    f1 = fj;
                } else if (fj > 0 && (i2 < 0 || fj < f2)) {
                    i2 = j;
                    f2 = fj;
                }
            }
            w[i1] = 0;
            w[i2] = 0;
            w[nxt] = f1 + f2;
            par[i1] = nxt;
            par[i2] = nxt;
        }
        for (int s = 0; s < n; s++) {
            if (freq[s] > 0) {
                int cur = s, dep = 0;
                while (par[cur] >= 0) {
                    cur = par[cur];
                    dep++;
                }
                ht->bl[s] = dep;
            }
        }
        limit_lengths(ht->bl, freq, n);
    }
    build_huff_from_bl(ht, n);
}

static void bw_write(BitWriter *bw, int val, int nbits) {
    if (nbits == 0) return;
    bw->acc |= ((uint64_t)(val & ((1 << nbits) - 1))) << bw->cnt;
    bw->cnt += nbits;
    bw->total_bits += nbits;
    while (bw->cnt >= 8) {
        if (bw->len == bw->cap) {
            bw->cap = bw->cap * 2;
            bw->bytes = (uint8_t *)realloc(bw->bytes, (size_t)bw->cap);
        }
        bw->bytes[bw->len++] = (uint8_t)(bw->acc & 255u);
        bw->acc >>= 8;
        bw->cnt -= 8;
    }
}

static void bw_flush(BitWriter *bw) {
    if (bw->cnt > 0) {
        if (bw->len == bw->cap) {
            bw->cap = bw->cap * 2;
            bw->bytes = (uint8_t *)realloc(bw->bytes, (size_t)bw->cap);
        }
        bw->bytes[bw->len++] = (uint8_t)(bw->acc & 255u);
        bw->acc = 0;
        bw->cnt = 0;
    }
}

static void br_fill(BitReader *br) {
    while (br->cnt < 24 && br->pos < br->len) {
        br->acc |= ((uint64_t)br->bytes[br->pos++]) << br->cnt;
        br->cnt += 8;
    }
}

static int br_read(BitReader *br, int nbits) {
    if (nbits == 0) return 0;
    br_fill(br);
    int v = (int)(br->acc & (uint64_t)((1 << nbits) - 1));
    br->acc >>= nbits;
    br->cnt -= nbits;
    br->bits_read += nbits;
    return v;
}

static int br_huff(BitReader *br, const HuffTable *ht) {
    br_fill(br);
    int e = ht->lut[(int)(br->acc & (uint64_t)LUT_MASK)];
    int nb = e & 15;
    br->acc >>= nb;
    br->cnt -= nb;
    br->bits_read += nb;
    return e >> 4;
}

static void build_ctx_map(const int *ctx_tot, const int *ctx_prof, int *ctx_map) {
    int seeds[NUM_LIT_TREES];
    int used[NUM_LIT_CTX];
    for (int i = 0; i < NUM_LIT_CTX; i++) used[i] = 0;
    for (int k = 0; k < NUM_LIT_TREES; k++) {
        int best = -1, best_tot = 0;
        for (int c = 0; c < NUM_LIT_CTX; c++) {
            if (!used[c] && ctx_tot[c] > best_tot) {
                best_tot = ctx_tot[c];
                best = c;
            }
        }
        if (best < 0) best = k;
        seeds[k] = best;
        used[best] = 1;
    }
    int norm[NUM_LIT_CTX * 8];
    for (int c = 0; c < NUM_LIT_CTX; c++) {
        int tot = ctx_tot[c] > 0 ? ctx_tot[c] : 1;
        for (int b = 0; b < 8; b++) {
            norm[c * 8 + b] = (ctx_prof[c * 8 + b] * 256) / tot;
        }
    }
    for (int c = 0; c < NUM_LIT_CTX; c++) {
        int bk = 0, bd = 1000000;
        for (int k = 0; k < NUM_LIT_TREES; k++) {
            int sc = seeds[k];
            int d = 0;
            for (int b = 0; b < 8; b++) {
                int diff = norm[c * 8 + b] - norm[sc * 8 + b];
                d += (diff < 0) ? -diff : diff;
            }
            if (d < bd) {
                bd = d;
                bk = k;
            }
        }
        ctx_map[c] = bk;
    }
}

static int encode_huff_block(const uint8_t *src, const LzBlock *lz, BitWriter *bw) {
    int ctx_tot[NUM_LIT_CTX];
    int ctx_prof[NUM_LIT_CTX * 8];
    int ctx_map[NUM_LIT_CTX];
    int lit_freq[NUM_LIT_TREES][256];
    int ins_freq[INS_ALPHA];
    int copy_freq[COPY_ALPHA];
    int dist_freq[NUM_DIST_TREES][DIST_ALPHA];
    memset(ctx_tot, 0, sizeof(ctx_tot));
    memset(ctx_prof, 0, sizeof(ctx_prof));
    memset(lit_freq, 0, sizeof(lit_freq));
    memset(ins_freq, 0, sizeof(ins_freq));
    memset(copy_freq, 0, sizeof(copy_freq));
    memset(dist_freq, 0, sizeof(dist_freq));

    int pos = 0, li = 0, p1 = 0, p2 = 0;
    for (int ci = 0; ci < lz->n_cmd; ci++) {
        int il = lz->ins_len[ci];
        int cl = lz->copy_len[ci];
        int isym = 0, inb = 0, iex = 0;
        encode_varlen(il, &isym, &inb, &iex);
        ins_freq[isym]++;
        for (int k = 0; k < il; k++) {
            int b = lz->lits[li++];
            int ctx = (lit_class(p1) << 3) | lit_class(p2);
            ctx_tot[ctx]++;
            ctx_prof[ctx * 8 + lit_class(b)]++;
            p2 = p1;
            p1 = b;
            pos++;
        }
        if (cl == 0) {
            copy_freq[COPY_EOB]++;
        } else {
            int csym = 0, cnb = 0, cex = 0;
            encode_varlen(cl - MIN_MATCH, &csym, &cnb, &cex);
            copy_freq[csym]++;
            int dctx = (cl == 3) ? 0 : 1;
            dist_freq[dctx][lz->dist_code[ci]]++;
            pos += cl;
            p1 = src[pos - 1];
            p2 = (pos >= 2) ? src[pos - 2] : 0;
        }
    }
    build_ctx_map(ctx_tot, ctx_prof, ctx_map);

    pos = 0;
    li = 0;
    p1 = 0;
    p2 = 0;
    for (int ci = 0; ci < lz->n_cmd; ci++) {
        int il = lz->ins_len[ci];
        int cl = lz->copy_len[ci];
        for (int k = 0; k < il; k++) {
            int b = lz->lits[li++];
            int tid = ctx_map[(lit_class(p1) << 3) | lit_class(p2)];
            lit_freq[tid][b]++;
            p2 = p1;
            p1 = b;
            pos++;
        }
        if (cl > 0) {
            pos += cl;
            p1 = src[pos - 1];
            p2 = (pos >= 2) ? src[pos - 2] : 0;
        }
    }

    HuffTable lit_ht[NUM_LIT_TREES], ins_ht, copy_ht, dist_ht[NUM_DIST_TREES];
    for (int t = 0; t < NUM_LIT_TREES; t++) build_huff(lit_freq[t], 256, &lit_ht[t]);
    build_huff(ins_freq, INS_ALPHA, &ins_ht);
    build_huff(copy_freq, COPY_ALPHA, &copy_ht);
    for (int t = 0; t < NUM_DIST_TREES; t++) build_huff(dist_freq[t], DIST_ALPHA, &dist_ht[t]);

    for (int c = 0; c < NUM_LIT_CTX; c++) bw_write(bw, ctx_map[c], 2);
    for (int t = 0; t < NUM_LIT_TREES; t++)
        for (int s = 0; s < 256; s++) bw_write(bw, lit_ht[t].bl[s], 4);
    for (int s = 0; s < INS_ALPHA; s++) bw_write(bw, ins_ht.bl[s], 4);
    for (int s = 0; s < COPY_ALPHA; s++) bw_write(bw, copy_ht.bl[s], 4);
    for (int t = 0; t < NUM_DIST_TREES; t++)
        for (int s = 0; s < DIST_ALPHA; s++) bw_write(bw, dist_ht[t].bl[s], 4);

    pos = 0;
    li = 0;
    p1 = 0;
    p2 = 0;
    int prev_tid = -1, ctx_switches = 0;
    for (int ci = 0; ci < lz->n_cmd; ci++) {
        int il = lz->ins_len[ci];
        int cl = lz->copy_len[ci];
        int isym = 0, inb = 0, iex = 0;
        encode_varlen(il, &isym, &inb, &iex);
        bw_write(bw, ins_ht.code[isym], ins_ht.bl[isym]);
        bw_write(bw, iex, inb);
        for (int k = 0; k < il; k++) {
            int b = lz->lits[li++];
            int tid = ctx_map[(lit_class(p1) << 3) | lit_class(p2)];
            if (prev_tid >= 0 && tid != prev_tid) ctx_switches++;
            prev_tid = tid;
            bw_write(bw, lit_ht[tid].code[b], lit_ht[tid].bl[b]);
            p2 = p1;
            p1 = b;
            pos++;
        }
        if (cl == 0) {
            bw_write(bw, copy_ht.code[COPY_EOB], copy_ht.bl[COPY_EOB]);
        } else {
            int csym = 0, cnb = 0, cex = 0;
            encode_varlen(cl - MIN_MATCH, &csym, &cnb, &cex);
            bw_write(bw, copy_ht.code[csym], copy_ht.bl[csym]);
            bw_write(bw, cex, cnb);
            int dctx = (cl == 3) ? 0 : 1;
            int dc = lz->dist_code[ci];
            bw_write(bw, dist_ht[dctx].code[dc], dist_ht[dctx].bl[dc]);
            bw_write(bw, lz->dist_ex[ci], lz->dist_nb[ci]);
            pos += cl;
            p1 = src[pos - 1];
            p2 = (pos >= 2) ? src[pos - 2] : 0;
        }
    }
    bw_flush(bw);
    return ctx_switches;
}

static int decode_huff_block(const uint8_t *comp, int comp_len, uint8_t *dec, int *out_bits) {
    BitReader br = {comp, comp_len, 0, 0, 0, 0};
    int ctx_map[NUM_LIT_CTX];
    HuffTable lit_ht[NUM_LIT_TREES], ins_ht, copy_ht, dist_ht[NUM_DIST_TREES];
    for (int c = 0; c < NUM_LIT_CTX; c++) ctx_map[c] = br_read(&br, 2);
    for (int t = 0; t < NUM_LIT_TREES; t++) {
        for (int s = 0; s < 256; s++) lit_ht[t].bl[s] = br_read(&br, 4);
        build_huff_from_bl(&lit_ht[t], 256);
    }
    for (int s = 0; s < INS_ALPHA; s++) ins_ht.bl[s] = br_read(&br, 4);
    build_huff_from_bl(&ins_ht, INS_ALPHA);
    for (int s = 0; s < COPY_ALPHA; s++) copy_ht.bl[s] = br_read(&br, 4);
    build_huff_from_bl(&copy_ht, COPY_ALPHA);
    for (int t = 0; t < NUM_DIST_TREES; t++) {
        for (int s = 0; s < DIST_ALPHA; s++) dist_ht[t].bl[s] = br_read(&br, 4);
        build_huff_from_bl(&dist_ht[t], DIST_ALPHA);
    }

    Ring rg = {4, 11, 15, 16};
    int pos = 0, p1 = 0, p2 = 0;
    for (;;) {
        int isym = br_huff(&br, &ins_ht);
        int il = decode_varlen(isym, br_read(&br, varlen_nbits(isym)));
        for (int k = 0; k < il; k++) {
            int tid = ctx_map[(lit_class(p1) << 3) | lit_class(p2)];
            int b = br_huff(&br, &lit_ht[tid]);
            if (pos < BLOCK_SIZE) dec[pos] = (uint8_t)b;
            pos++;
            p2 = p1;
            p1 = b;
        }
        int csym = br_huff(&br, &copy_ht);
        if (csym == COPY_EOB) break;
        int cl = decode_varlen(csym, br_read(&br, varlen_nbits(csym))) + MIN_MATCH;
        int dctx = (cl == 3) ? 0 : 1;
        int dc = br_huff(&br, &dist_ht[dctx]);
        int dex = br_read(&br, dist_nbits(dc));
        int dist = decode_dist(dc, dex, rg);
        rg = update_ring(rg, dist, dc);
        for (int k = 0; k < cl; k++) {
            uint8_t b = dec[pos - dist];
            if (pos < BLOCK_SIZE) dec[pos] = b;
            pos++;
        }
        p1 = dec[pos - 1];
        p2 = (pos >= 2) ? dec[pos - 2] : 0;
    }
    *out_bits = br.bits_read;
    return pos;
}

int main(void) {
    uint8_t *raw = (uint8_t *)malloc((size_t)BLOCK_SIZE);
    uint8_t *dec = (uint8_t *)malloc((size_t)BLOCK_SIZE);
    LzBlock lz;
    lz.ins_len = (int *)malloc((size_t)(BLOCK_SIZE + 2) * sizeof(int));
    lz.copy_len = (int *)malloc((size_t)(BLOCK_SIZE + 2) * sizeof(int));
    lz.dist_code = (int *)malloc((size_t)(BLOCK_SIZE + 2) * sizeof(int));
    lz.dist_nb = (int *)malloc((size_t)(BLOCK_SIZE + 2) * sizeof(int));
    lz.dist_ex = (int *)malloc((size_t)(BLOCK_SIZE + 2) * sizeof(int));
    lz.lits = (uint8_t *)malloc((size_t)(BLOCK_SIZE + 2));

    Fnv64 raw_fnv = {0xcbf29ce4u, 0x84222325u};
    Fnv64 comp_fnv = {0xcbf29ce4u, 0x84222325u};
    Fnv64 dec_fnv = {0xcbf29ce4u, 0x84222325u};
    int64_t comp_bytes = 0, comp_bits = 0, literals = 0, matches = 0;
    int64_t ring_hits = 0, delta_hits = 0, lazy_wins = 0, ctx_switches = 0;
    int blocks_ok = 0, mismatches = 0;

    for (int blk = 0; blk < NUM_BLOCKS; blk++) {
        gen_block(blk, raw);
        for (int i = 0; i < BLOCK_SIZE; i++) raw_fnv = fnv_byte(raw_fnv, raw[i]);
        lz_encode(raw, &lz);
        BitWriter bw = {(uint8_t *)malloc(32768), 0, 32768, 0, 0, 0};
        ctx_switches += encode_huff_block(raw, &lz, &bw);
        for (int i = 0; i < bw.len; i++) comp_fnv = fnv_byte(comp_fnv, bw.bytes[i]);
        int bits_read = 0;
        int dec_len = decode_huff_block(bw.bytes, bw.len, dec, &bits_read);
        int ok = (dec_len == BLOCK_SIZE && bits_read == bw.total_bits);
        for (int i = 0; i < BLOCK_SIZE; i++) {
            dec_fnv = fnv_byte(dec_fnv, dec[i]);
            if (dec[i] != raw[i]) {
                mismatches++;
                ok = 0;
            }
        }
        if (ok) blocks_ok++;
        comp_bytes += bw.len;
        comp_bits += bw.total_bits;
        literals += lz.n_lit;
        matches += lz.matches;
        ring_hits += lz.ring_hits;
        delta_hits += lz.delta_hits;
        lazy_wins += lz.lazy_wins;
        free(bw.bytes);
    }

    int rt_ok = (blocks_ok == NUM_BLOCKS && mismatches == 0 && raw_fnv.hi == dec_fnv.hi &&
                 raw_fnv.lo == dec_fnv.lo);
    printf("comp_brotli_lz77_context_huff blocks=%d raw_bytes=%d comp_bytes=%lld comp_bits=%lld "
           "literals=%lld matches=%lld ring_hits=%lld delta_hits=%lld lazy_wins=%lld "
           "ctx_switches=%lld blocks_ok=%d roundtrip_ok=%d mismatches=%d "
           "raw_fnv64=%08x%08x comp_fnv64=%08x%08x dec_fnv64=%08x%08x\n",
           NUM_BLOCKS, NUM_BLOCKS * BLOCK_SIZE, (long long)comp_bytes, (long long)comp_bits,
           (long long)literals, (long long)matches, (long long)ring_hits, (long long)delta_hits,
           (long long)lazy_wins, (long long)ctx_switches, blocks_ok, rt_ok, mismatches, raw_fnv.hi,
           raw_fnv.lo, comp_fnv.hi, comp_fnv.lo, dec_fnv.hi, dec_fnv.lo);

    free(raw);
    free(dec);
    free(lz.ins_len);
    free(lz.copy_len);
    free(lz.dist_code);
    free(lz.dist_nb);
    free(lz.dist_ex);
    free(lz.lits);
    return rt_ok ? 0 : 1;
}
