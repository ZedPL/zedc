/*
 * Zstd-style LZ77 Hash-Chain + tANS/FSE Entropy Codec Round-Trip Benchmark.
 * Pure C99 reference implementation matching comp_zstd_lz_ans.zed bit-for-bit.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BLOCK_SIZE = 8192,
    BLOCKS_PER_SCALE = 4,
    WIN_SIZE = 4096,
    WIN_MASK = 4095,
    MAX_CHAIN = 16,
    MIN_MATCH = 4,
    MAX_MATCH = 131,
    LAZY_THRESH = 32,
    FSE_LOG = 9,
    FSE_SIZE = 512,
    FSE_MASK = 511,
    FSE_STEP = 323,
    LIT_ALPHA = 256,
    LL_ALPHA = 26,
    ML_ALPHA = 19,
    OF_ALPHA = 13,
    HEADER_OVERHEAD = 16
};

static const uint32_t HASH_MULT = 2654435761u;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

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

static uint64_t fnv_byte(uint64_t h, int b) {
    return (h ^ (uint64_t)(b & 255)) * FNV_PRIME;
}

static uint64_t fnv_u32(uint64_t h, uint32_t w) {
    h = fnv_byte(h, (int)((w >> 24) & 255u));
    h = fnv_byte(h, (int)((w >> 16) & 255u));
    h = fnv_byte(h, (int)((w >> 8) & 255u));
    return fnv_byte(h, (int)(w & 255u));
}

static int ilog2_pos(int v) {
    int b = 0;
    while (v > 1) {
        v >>= 1;
        b++;
    }
    return b;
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
        dst[(*pos)++] = 48 + x % 10;
    }
}

static void gen_text_block(int *dst, int blk, uint32_t rng) {
    static const char *const ROUTES[4] = {
        "GET /api/v2/items/",
        "POST /api/v2/orders/",
        "GET /api/v2/users/",
        "PUT /api/v2/cache/"
    };
    int pos = 0;
    int rec = 0;
    int is_log = ((blk >> 1) & 1) != 0;
    while (pos < BLOCK_SIZE) {
        rng = next_rng(rng);
        if (!is_log) {
            push_ascii(dst, &pos, "{\"ts\":170");
            push_d2(dst, &pos, (blk * 7 + rec) % 100);
            push_ascii(dst, &pos, ",\"srv\":\"node-");
            push_d2(dst, &pos, (int)((rng >> 16) & 15u));
            push_ascii(dst, &pos, "\",\"cpu\":");
            push_d2(dst, &pos, (int)((rng >> 20) & 63u) + 10);
            push_ascii(dst, &pos, ",\"mem\":");
            push_d2(dst, &pos, (int)((rng >> 24) & 63u) + 32);
            push_ascii(dst, &pos, (rng & 7u) != 0u ? ",\"ok\":true}\n" : ",\"ok\":false}\n");
        } else {
            int warn = ((rng >> 14) & 7u) == 0u;
            push_ascii(dst, &pos, warn ? "WARN " : "INFO ");
            push_ascii(dst, &pos, ROUTES[(rng >> 17) & 3u]);
            push_d2(dst, &pos, (int)((rng >> 19) & 31u) + (blk & 7) * 4);
            push_ascii(dst, &pos, warn ? " status=404 ms=" : " status=200 ms=");
            push_d2(dst, &pos, (int)((rng >> 24) & 63u) + 10);
            push_ascii(dst, &pos, ((rng >> 15) & 3u) != 0u ? " cache=HIT\n" : " cache=MISS\n");
        }
        rec++;
    }
}

static void gen_struct_block(int *dst, int blk, uint32_t rng) {
    static const char B64[65] =
        "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    int n_recs = BLOCK_SIZE / 16;
    int mix_noise = ((blk >> 1) & 1) != 0;
    for (int r = 0; r < n_recs; r++) {
        rng = next_rng(rng);
        int base = r * 16;
        if (mix_noise && (r & 3) == 3) {
            for (int k = 0; k < 16; k++) {
                rng = next_rng(rng);
                dst[base + k] = (unsigned char)B64[(rng >> 22) & 63u];
            }
        } else {
            uint32_t ts = (uint32_t)(blk * 1024 + r * 4);
            int sid = (r & 15) + (blk & 3) * 16;
            int val = 2000 + (r & 15) * 7 + (int)((rng >> 20) & 15u);
            uint32_t flg = ((r & 7) == 0) ? 0x00010203u : 0x00010001u;
            uint32_t tag = (uint32_t)(sid * 17 + (val & 31));
            dst[base + 0] = (int)(ts & 255u);
            dst[base + 1] = (int)((ts >> 8) & 255u);
            dst[base + 2] = (int)((ts >> 16) & 255u);
            dst[base + 3] = (int)((ts >> 24) & 255u);
            dst[base + 4] = sid & 255;
            dst[base + 5] = (sid >> 8) & 255;
            dst[base + 6] = val & 255;
            dst[base + 7] = (val >> 8) & 255;
            dst[base + 8] = (int)(flg & 255u);
            dst[base + 9] = (int)((flg >> 8) & 255u);
            dst[base + 10] = (int)((flg >> 16) & 255u);
            dst[base + 11] = (int)((flg >> 24) & 255u);
            dst[base + 12] = (int)(tag & 255u);
            dst[base + 13] = (int)((tag >> 8) & 255u);
            dst[base + 14] = (int)((tag >> 16) & 255u);
            dst[base + 15] = (int)((tag >> 24) & 255u);
        }
    }
}

static void gen_block(int *dst, int blk) {
    uint32_t rng = (uint32_t)(blk + 1) * HASH_MULT + 1234567u;
    if ((blk & 1) == 0) {
        gen_text_block(dst, blk, rng);
    } else {
        gen_struct_block(dst, blk, rng);
    }
}

static int hash4(const int *src, int p) {
    uint32_t v = (uint32_t)(src[p] & 255) | ((uint32_t)(src[p + 1] & 255) << 8)
        | ((uint32_t)(src[p + 2] & 255) << 16) | ((uint32_t)(src[p + 3] & 255) << 24);
    return (int)(((v * HASH_MULT) >> 20) & (uint32_t)WIN_MASK);
}

static void insert_hash(const int *src, int pos, int *head, int *prev) {
    if (pos + MIN_MATCH <= BLOCK_SIZE) {
        int h = hash4(src, pos);
        prev[pos & WIN_MASK] = head[h];
        head[h] = pos;
    }
}

static int match_len_at(const int *src, int p1, int p2) {
    int ml = 0;
    while (ml < MAX_MATCH && p2 + ml < BLOCK_SIZE && src[p1 + ml] == src[p2 + ml]) {
        ml++;
    }
    return ml;
}

typedef struct {
    int len;
    int off;
    int rep;
} Match;

static Match find_best_match(
    const int *src, int pos, const int *head, const int *prev, int r1, int r2, int r3
) {
    Match best = {MIN_MATCH - 1, 0, 0};
    int reps[3] = {r1, r2, r3};
    for (int k = 0; k < 3; k++) {
        int r = reps[k];
        if (r > 0 && r <= WIN_SIZE && pos - r >= 0) {
            int ml = match_len_at(src, pos - r, pos);
            if (ml > best.len) {
                best.len = ml;
                best.off = r;
                best.rep = k + 1;
            }
        }
    }
    int cur = head[hash4(src, pos)];
    for (int st = 0; st < MAX_CHAIN && cur >= 0 && pos - cur <= WIN_SIZE; st++) {
        int ml = match_len_at(src, cur, pos);
        if (ml > best.len) {
            best.len = ml;
            best.off = pos - cur;
            best.rep = 0;
            if (best.len == MAX_MATCH) {
                break;
            }
        }
        int nxt = prev[cur & WIN_MASK];
        if (nxt >= cur) {
            break;
        }
        cur = nxt;
    }
    return best;
}

typedef struct {
    IntVec bytes;
    uint64_t acc;
    int cnt;
    int total_bits;
} BitWriter;

static void bw_init(BitWriter *bw) {
    vec_init(&bw->bytes, 256);
    bw->acc = 0;
    bw->cnt = 0;
    bw->total_bits = 0;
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

static void bw_flush(BitWriter *bw) {
    if (bw->cnt > 0) {
        vec_push(&bw->bytes, (int)(bw->acc & 255u));
        bw->acc = 0;
        bw->cnt = 0;
    }
}

static int read_bits24(const int *bytes, int n_bytes, int bit_pos, int nb) {
    if (nb <= 0) {
        return 0;
    }
    int bi = bit_pos >> 3;
    int sh = bit_pos & 7;
    int b0 = bi < n_bytes ? bytes[bi] : 0;
    int b1 = (bi + 1) < n_bytes ? bytes[bi + 1] : 0;
    int b2 = (bi + 2) < n_bytes ? bytes[bi + 2] : 0;
    return ((b0 | (b1 << 8) | (b2 << 16)) >> sh) & ((1 << nb) - 1);
}

static void encode_len_code(int v, int *code, int *nb, int *extra) {
    if (v < 16) {
        *code = v;
        *nb = 0;
        *extra = 0;
    } else {
        int b = ilog2_pos(v);
        *code = 12 + b;
        *nb = b;
        *extra = v - (1 << b);
    }
}

typedef struct {
    IntVec lits;
    IntVec ll_codes;
    IntVec ml_codes;
    IntVec of_codes;
    IntVec eb_bytes;
    int rep_hits;
} LzBlock;

static void lz_encode(const int *src, LzBlock *out) {
    int head[WIN_SIZE];
    int prev[WIN_SIZE];
    for (int i = 0; i < WIN_SIZE; i++) {
        head[i] = -1;
        prev[i] = -1;
    }
    vec_init(&out->lits, 2048);
    vec_init(&out->ll_codes, 512);
    vec_init(&out->ml_codes, 512);
    vec_init(&out->of_codes, 512);
    BitWriter bw;
    bw_init(&bw);
    out->rep_hits = 0;

    int pos = 0, anchor = 0;
    int rep1 = 1, rep2 = 4, rep3 = 8;

    while (pos + MIN_MATCH <= BLOCK_SIZE) {
        Match m = find_best_match(src, pos, head, prev, rep1, rep2, rep3);
        insert_hash(src, pos, head, prev);
        if (m.len < MIN_MATCH) {
            pos++;
            continue;
        }
        if (m.len < LAZY_THRESH && pos + 1 + MIN_MATCH <= BLOCK_SIZE) {
            Match m2 = find_best_match(src, pos + 1, head, prev, rep1, rep2, rep3);
            if (m2.len >= m.len + 2) {
                pos++;
                insert_hash(src, pos, head, prev);
                m = m2;
            }
        }
        int ll = pos - anchor;
        for (int k = anchor; k < pos; k++) {
            vec_push(&out->lits, src[k]);
        }
        int ll_c, ll_nb, ll_ex, ml_c, ml_nb, ml_ex;
        encode_len_code(ll, &ll_c, &ll_nb, &ll_ex);
        encode_len_code(m.len - MIN_MATCH, &ml_c, &ml_nb, &ml_ex);

        int off_val;
        if (m.rep == 1) {
            off_val = 1;
            out->rep_hits++;
        } else if (m.rep == 2) {
            off_val = 2;
            int t = rep2;
            rep2 = rep1;
            rep1 = t;
            out->rep_hits++;
        } else if (m.rep == 3) {
            off_val = 3;
            int t = rep3;
            rep3 = rep2;
            rep2 = rep1;
            rep1 = t;
            out->rep_hits++;
        } else {
            off_val = m.off + 3;
            rep3 = rep2;
            rep2 = rep1;
            rep1 = m.off;
        }
        int of_c = ilog2_pos(off_val);
        vec_push(&out->ll_codes, ll_c);
        vec_push(&out->ml_codes, ml_c);
        vec_push(&out->of_codes, of_c);
        bw_put(&bw, ll_ex, ll_nb);
        bw_put(&bw, ml_ex, ml_nb);
        bw_put(&bw, off_val - (1 << of_c), of_c);

        for (int k = pos + 1; k < pos + m.len; k++) {
            insert_hash(src, k, head, prev);
        }
        pos += m.len;
        anchor = pos;
    }
    for (int k = anchor; k < BLOCK_SIZE; k++) {
        vec_push(&out->lits, src[k]);
    }
    bw_flush(&bw);
    out->eb_bytes = bw.bytes;
}

typedef struct {
    int mode;
    int n;
    int init_state;
    int total_bits;
    int norm[LIT_ALPHA];
    IntVec bytes;
} FseStream;

static void fse_normalize(const int *freq, int n, int alpha, int *norm) {
    int sum = 0;
    for (int s = 0; s < alpha; s++) {
        if (freq[s] > 0) {
            int v = (int)(((int64_t)freq[s] * FSE_SIZE) / n);
            norm[s] = v < 1 ? 1 : v;
            sum += norm[s];
        } else {
            norm[s] = 0;
        }
    }
    while (sum != FSE_SIZE) {
        int grow = sum < FSE_SIZE;
        int best_s = -1;
        int64_t best_err = 0;
        for (int s = 0; s < alpha; s++) {
            int nv = norm[s];
            int64_t err = (int64_t)freq[s] * FSE_SIZE - (int64_t)(grow ? nv : nv - 1) * n;
            int take = grow ? (freq[s] > 0 && (best_s < 0 || err > best_err))
                            : (nv > 1 && (best_s < 0 || err <= best_err));
            if (take) {
                best_s = s;
                best_err = err;
            }
        }
        norm[best_s] += grow ? 1 : -1;
        sum += grow ? 1 : -1;
    }
}

static void fse_spread(const int *norm, int alpha, int *spread) {
    int pos = 0;
    for (int s = 0; s < alpha; s++) {
        for (int k = 0; k < norm[s]; k++) {
            spread[pos] = s;
            pos = (pos + FSE_STEP) & FSE_MASK;
        }
    }
}

static void fse_encode(const IntVec *syms, int alpha, FseStream *out) {
    out->n = syms->len;
    out->init_state = 0;
    out->total_bits = 0;
    vec_init(&out->bytes, 64);
    for (int s = 0; s < alpha; s++) {
        out->norm[s] = 0;
    }
    if (syms->len == 0) {
        out->mode = 0;
        return;
    }
    int freq[LIT_ALPHA];
    for (int s = 0; s < alpha; s++) {
        freq[s] = 0;
    }
    for (int i = 0; i < syms->len; i++) {
        freq[syms->data[i]]++;
    }
    int distinct = 0, last_s = 0;
    for (int s = 0; s < alpha; s++) {
        if (freq[s] > 0) {
            distinct++;
            last_s = s;
        }
    }
    if (distinct == 1) {
        out->mode = 1;
        out->init_state = last_s;
        return;
    }
    out->mode = 2;
    fse_normalize(freq, syms->len, alpha, out->norm);

    int spread[FSE_SIZE];
    fse_spread(out->norm, alpha, spread);
    int cumul[LIT_ALPHA], sym_next[LIT_ALPHA], enc_min_nb[LIT_ALPHA], enc_split[LIT_ALPHA];
    int c = 0;
    for (int s = 0; s < alpha; s++) {
        cumul[s] = c;
        sym_next[s] = out->norm[s];
        int nv = out->norm[s];
        int mnb = nv > 0 ? (FSE_LOG - ilog2_pos(2 * nv - 1)) : 0;
        enc_min_nb[s] = mnb;
        enc_split[s] = nv > 0 ? ((2 * nv) << mnb) : 0;
        c += nv;
    }
    int enc_slot[FSE_SIZE];
    for (int i = 0; i < FSE_SIZE; i++) {
        int s = spread[i];
        int x = sym_next[s]++;
        enc_slot[cumul[s] + (x - out->norm[s])] = i;
    }

    BitWriter bw;
    bw_init(&bw);
    int st = 0;
    for (int i = syms->len - 1; i >= 0; i--) {
        int s = syms->data[i];
        int y = st + FSE_SIZE;
        int nb = (y < enc_split[s]) ? enc_min_nb[s] : (enc_min_nb[s] + 1);
        bw_put(&bw, y & ((1 << nb) - 1), nb);
        st = enc_slot[cumul[s] + ((y >> nb) - out->norm[s])];
    }
    bw_flush(&bw);
    vec_free(&out->bytes);
    out->bytes = bw.bytes;
    out->total_bits = bw.total_bits;
    out->init_state = st;
}

static int fse_decode(const FseStream *in, int alpha, IntVec *out) {
    vec_init(out, in->n > 0 ? in->n : 16);
    if (in->mode == 0) {
        return 1;
    }
    if (in->mode == 1) {
        for (int i = 0; i < in->n; i++) {
            vec_push(out, in->init_state);
        }
        return 1;
    }
    int spread[FSE_SIZE];
    fse_spread(in->norm, alpha, spread);
    int sym_next[LIT_ALPHA];
    for (int s = 0; s < alpha; s++) {
        sym_next[s] = in->norm[s];
    }
    int dec_sym[FSE_SIZE], dec_nb[FSE_SIZE], dec_base[FSE_SIZE];
    for (int i = 0; i < FSE_SIZE; i++) {
        int s = spread[i];
        int x = sym_next[s]++;
        int nb = FSE_LOG - ilog2_pos(x);
        dec_sym[i] = s;
        dec_nb[i] = nb;
        dec_base[i] = (x << nb) - FSE_SIZE;
    }
    int st = in->init_state;
    int bit_pos = in->total_bits;
    for (int i = 0; i < in->n; i++) {
        int s = dec_sym[st];
        int nb = dec_nb[st];
        bit_pos -= nb;
        vec_push(out, s);
        st = dec_base[st] + read_bits24(in->bytes.data, in->bytes.len, bit_pos, nb);
    }
    return (st == 0 && bit_pos == 0) ? 1 : 0;
}

static void lz_decode(
    const IntVec *lits, const IntVec *ll_c, const IntVec *ml_c,
    const IntVec *of_c, const IntVec *eb_bytes, int *dst, int *dst_len
) {
    int out_pos = 0, lit_idx = 0, eb_pos = 0;
    int rep1 = 1, rep2 = 4, rep3 = 8;
    for (int i = 0; i < ll_c->len; i++) {
        int lc = ll_c->data[i];
        int mc = ml_c->data[i];
        int oc = of_c->data[i];
        int lnb = lc < 16 ? 0 : (lc - 12);
        int mnb = mc < 16 ? 0 : (mc - 12);
        int ll = lc < 16 ? lc : ((1 << lnb) + read_bits24(eb_bytes->data, eb_bytes->len, eb_pos, lnb));
        int ml = (mc < 16 ? mc : ((1 << mnb) + read_bits24(eb_bytes->data, eb_bytes->len, eb_pos + lnb, mnb)))
            + MIN_MATCH;
        int ov = (1 << oc) + read_bits24(eb_bytes->data, eb_bytes->len, eb_pos + lnb + mnb, oc);
        eb_pos += lnb + mnb + oc;

        int off;
        if (ov == 1) {
            off = rep1;
        } else if (ov == 2) {
            off = rep2;
            rep2 = rep1;
            rep1 = off;
        } else if (ov == 3) {
            off = rep3;
            rep3 = rep2;
            rep2 = rep1;
            rep1 = off;
        } else {
            off = ov - 3;
            rep3 = rep2;
            rep2 = rep1;
            rep1 = off;
        }
        for (int k = 0; k < ll && out_pos < BLOCK_SIZE; k++) {
            dst[out_pos++] = lits->data[lit_idx++];
        }
        for (int k = 0; k < ml && out_pos < BLOCK_SIZE; k++) {
            dst[out_pos] = dst[out_pos - off];
            out_pos++;
        }
    }
    while (lit_idx < lits->len && out_pos < BLOCK_SIZE) {
        dst[out_pos++] = lits->data[lit_idx++];
    }
    *dst_len = out_pos;
}

static int parse_pos_int(const char *s, int def_val) {
    int acc = 0, len = 0;
    while (s[len] != '\0') {
        int d = (unsigned char)s[len] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) {
            return def_val;
        }
        acc = acc * 10 + d;
        len++;
    }
    return (len > 0 && acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_blocks = scale * BLOCKS_PER_SCALE;
    int blocks_ok = 0, fse_ok = 0;
    int64_t raw_bytes = 0, comp_bytes = 0, seqs = 0, lits = 0, rep_hits = 0, fse_bits = 0;
    uint64_t fnv = FNV_OFFSET;
    int src[BLOCK_SIZE], dec[BLOCK_SIZE];

    for (int blk = 0; blk < total_blocks; blk++) {
        gen_block(src, blk);
        LzBlock lz;
        lz_encode(src, &lz);

        FseStream fs_lit, fs_ll, fs_ml, fs_of;
        fse_encode(&lz.lits, LIT_ALPHA, &fs_lit);
        fse_encode(&lz.ll_codes, LL_ALPHA, &fs_ll);
        fse_encode(&lz.ml_codes, ML_ALPHA, &fs_ml);
        fse_encode(&lz.of_codes, OF_ALPHA, &fs_of);

        int b_comp = fs_lit.bytes.len + fs_ll.bytes.len + fs_ml.bytes.len
            + fs_of.bytes.len + lz.eb_bytes.len + HEADER_OVERHEAD;
        int b_bits = fs_lit.total_bits + fs_ll.total_bits + fs_ml.total_bits + fs_of.total_bits;

        IntVec d_lit, d_ll, d_ml, d_of;
        int ok_f = fse_decode(&fs_lit, LIT_ALPHA, &d_lit)
            + fse_decode(&fs_ll, LL_ALPHA, &d_ll)
            + fse_decode(&fs_ml, ML_ALPHA, &d_ml)
            + fse_decode(&fs_of, OF_ALPHA, &d_of);

        int dec_len = 0;
        lz_decode(&d_lit, &d_ll, &d_ml, &d_of, &lz.eb_bytes, dec, &dec_len);

        int match_all = (dec_len == BLOCK_SIZE) ? 1 : 0;
        for (int i = 0; i < BLOCK_SIZE && match_all; i++) {
            if (dec[i] != src[i]) {
                match_all = 0;
            }
        }
        blocks_ok += match_all;
        fse_ok += (ok_f == 4) ? 1 : 0;
        raw_bytes += BLOCK_SIZE;
        comp_bytes += b_comp;
        seqs += lz.ll_codes.len;
        lits += lz.lits.len;
        rep_hits += lz.rep_hits;
        fse_bits += b_bits;

        fnv = fnv_u32(fnv, (uint32_t)b_comp);
        fnv = fnv_u32(fnv, (uint32_t)lz.ll_codes.len);
        for (int i = 0; i < dec_len; i++) {
            fnv = fnv_byte(fnv, dec[i]);
        }

        vec_free(&lz.lits);
        vec_free(&lz.ll_codes);
        vec_free(&lz.ml_codes);
        vec_free(&lz.of_codes);
        vec_free(&lz.eb_bytes);
        vec_free(&fs_lit.bytes);
        vec_free(&fs_ll.bytes);
        vec_free(&fs_ml.bytes);
        vec_free(&fs_of.bytes);
        vec_free(&d_lit);
        vec_free(&d_ll);
        vec_free(&d_ml);
        vec_free(&d_of);
    }

    printf(
        "comp_zstd_lz_ans scale=%d blocks=%d block_size=%d win_size=%d fse_log=%d\n",
        scale, total_blocks, BLOCK_SIZE, WIN_SIZE, FSE_LOG
    );
    printf(
        "result blocks_ok=%d fse_ok=%d raw_bytes=%lld comp_bytes=%lld seqs=%lld "
        "lits=%lld rep_hits=%lld fse_bits=%lld fnv64=%016llx\n",
        blocks_ok, fse_ok, (long long)raw_bytes, (long long)comp_bytes, (long long)seqs,
        (long long)lits, (long long)rep_hits, (long long)fse_bits, (unsigned long long)fnv
    );
    return 0;
}
