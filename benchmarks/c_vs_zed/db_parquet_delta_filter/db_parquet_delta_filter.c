/*
 * Deterministic Columnar Parquet DELTA_BINARY_PACKED + RLE_DICTIONARY Predicate
 * Pushdown & Late-Materialized Hash-Table Aggregation Benchmark (C99 reference).
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    RG_ROWS = 4096,
    BLOCK_SIZE = 128,
    MB_COUNT = 4,
    MB_SIZE = 32,
    BLOCKS_PER_RG = 32,
    RGS_PER_SCALE = 16,
    DICT_LEN = 12,
    GLOBAL_CATS = 32,
    HT_CAP = 1024,
    HT_MASK = 1023,
    MAX_GROUPS = 512,
    TS_BUF_CAP = 20480,
    PRICE_BUF_CAP = 20480,
    CAT_BUF_CAP = 8192,
    REG_BUF_CAP = 2048,
    QTY_BUF_CAP = 2568
};

static const int64_t M31 = 2147483647LL;
static const int64_t M32 = 4294967295LL;
static const int64_t INF_PRICE = 9000000000000LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t ts_lo;
    int64_t ts_hi;
    int64_t cat_mask;
    int64_t reg_mask;
    int64_t min_price;
    int64_t having_cnt;
    int64_t having_rev;
} QuerySpec;

typedef struct {
    int64_t ts_min;
    int64_t ts_max;
    int64_t price_min;
    int64_t price_max;
    int64_t cat_mask;
    int64_t reg_mask;
    int64_t dict[DICT_LEN];
    int64_t ts_buf[TS_BUF_CAP];
    int64_t ts_off[BLOCKS_PER_RG];
    int64_t ts_len;
    int64_t price_buf[PRICE_BUF_CAP];
    int64_t price_off[BLOCKS_PER_RG];
    int64_t price_len;
    int64_t cat_buf[CAT_BUF_CAP];
    int64_t cat_len;
    int64_t reg_buf[REG_BUF_CAP];
    int64_t qty_buf[QTY_BUF_CAP];
} EncodedRg;

typedef struct {
    int64_t ht_key[HT_CAP];
    int64_t ht_gid[HT_CAP];
    int64_t grp[MAX_GROUPS * 6];
    int64_t ng;
    int64_t probes;
    int64_t coll;
    int64_t zm_pruned;
    int64_t dict_pruned;
    int64_t rle_skip;
    int64_t rle_hit;
    int64_t sel1_tot;
    int64_t sel2_tot;
    int64_t sel3_tot;
    int64_t ts_blk_skip;
    int64_t late_blk_skip;
    int64_t late_saved;
} QueryState;

typedef struct {
    int64_t zm_pruned;
    int64_t dict_pruned;
    int64_t rle_skip;
    int64_t rle_hit;
    int64_t sel1;
    int64_t sel2;
    int64_t sel3;
    int64_t ts_blk_skip;
    int64_t late_blk_skip;
    int64_t late_saved;
    int64_t groups;
    int64_t qual;
    int64_t probes;
    int64_t coll;
    int64_t total_rev;
    int64_t total_qty;
    int64_t top_key;
    int64_t top_rev;
    Hash64 digest;
} QueryOut;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & M31;
}

static inline int64_t mix31(int64_t x) {
    int64_t a = ((x ^ (x >> 7)) * 668265263LL) & M31;
    int64_t b = ((a ^ (a >> 13)) * 374761393LL) & M31;
    return b ^ (b >> 16);
}

static inline Hash64 fnv64_init(void) {
    Hash64 h = {3421674724LL, 2216829733LL};
    return h;
}

static inline Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        int64_t byte = (int64_t)((uv >> (k * 8)) & 255ULL);
        int64_t x = lo ^ byte;
        int64_t p = x * 435LL;
        int64_t nhi = (hi * 435LL + (p >> 32) + (x & 16777215LL) * 256LL) & M32;
        hi = nhi;
        lo = p & M32;
    }
    Hash64 out = {hi, lo};
    return out;
}

static void fnv64_hex(Hash64 h, char out[17]) {
    static const char hex[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        int64_t part = (i < 8) ? h.hi : h.lo;
        int64_t d = (part >> ((7 - (i & 7)) * 4)) & 15LL;
        out[i] = hex[d];
    }
    out[16] = '\0';
}

static inline int64_t zz_enc(int64_t d) {
    return (d >= 0) ? (d * 2LL) : ((-d) * 2LL - 1LL);
}

static inline int64_t zz_dec(int64_t u) {
    return ((u & 1LL) == 0) ? (u >> 1) : -((u + 1LL) >> 1);
}

static inline int64_t bit_width(int64_t v) {
    int64_t w = 0;
    int64_t x = v;
    while (x > 0) {
        x >>= 1;
        w++;
    }
    return w;
}

static int64_t write_uvarint(int64_t *buf, int64_t pos, int64_t v) {
    int64_t x = v;
    while (x >= 128) {
        buf[pos++] = (x & 127LL) | 128LL;
        x >>= 7;
    }
    buf[pos++] = x & 127LL;
    return pos;
}

static int64_t read_uvarint(const int64_t *buf, int64_t pos, int64_t *val_out) {
    int64_t acc = 0;
    int64_t shift = 0;
    int64_t p = pos;
    for (;;) {
        int64_t b = buf[p++];
        acc |= (b & 127LL) << shift;
        if ((b & 128LL) == 0) {
            break;
        }
        shift += 7;
    }
    *val_out = acc;
    return p;
}

static int64_t encode_delta_block(
    int64_t *buf,
    int64_t pos,
    const int64_t *vals,
    int64_t base
) {
    int64_t deltas[BLOCK_SIZE];
    int64_t first = vals[base];
    int64_t min_d = vals[base + 1] - first;
    for (int i = 0; i < BLOCK_SIZE - 1; i++) {
        int64_t d = vals[base + i + 1] - vals[base + i];
        deltas[i] = d;
        if (d < min_d) {
            min_d = d;
        }
    }
    deltas[BLOCK_SIZE - 1] = min_d;

    pos = write_uvarint(buf, pos, zz_enc(first));
    pos = write_uvarint(buf, pos, zz_enc(min_d));

    int64_t bws[MB_COUNT];
    for (int m = 0; m < MB_COUNT; m++) {
        int64_t max_adj = 0;
        for (int j = 0; j < MB_SIZE; j++) {
            int64_t adj = deltas[m * MB_SIZE + j] - min_d;
            if (adj > max_adj) {
                max_adj = adj;
            }
        }
        bws[m] = bit_width(max_adj);
        buf[pos++] = bws[m];
    }

    for (int m = 0; m < MB_COUNT; m++) {
        int64_t bw = bws[m];
        if (bw == 0) {
            continue;
        }
        int64_t acc = 0;
        int64_t bits = 0;
        for (int j = 0; j < MB_SIZE; j++) {
            int64_t adj = deltas[m * MB_SIZE + j] - min_d;
            acc |= adj << bits;
            bits += bw;
            while (bits >= 8) {
                buf[pos++] = acc & 255LL;
                acc >>= 8;
                bits -= 8;
            }
        }
    }
    return pos;
}

static void decode_delta_block(const int64_t *buf, int64_t pos, int64_t *out) {
    int64_t ufirst = 0;
    int64_t umin = 0;
    pos = read_uvarint(buf, pos, &ufirst);
    pos = read_uvarint(buf, pos, &umin);
    int64_t cur = zz_dec(ufirst);
    int64_t min_d = zz_dec(umin);
    out[0] = cur;

    int64_t bws[MB_COUNT];
    for (int m = 0; m < MB_COUNT; m++) {
        bws[m] = buf[pos++];
    }

    int64_t idx = 1;
    for (int m = 0; m < MB_COUNT; m++) {
        int64_t bw = bws[m];
        if (bw == 0) {
            for (int j = 0; j < MB_SIZE; j++) {
                if (idx < BLOCK_SIZE) {
                    cur += min_d;
                    out[idx++] = cur;
                }
            }
        } else {
            int64_t mask = (1LL << bw) - 1LL;
            int64_t acc = 0;
            int64_t bits = 0;
            for (int j = 0; j < MB_SIZE; j++) {
                while (bits < bw) {
                    acc |= buf[pos++] << bits;
                    bits += 8;
                }
                int64_t adj = acc & mask;
                acc >>= bw;
                bits -= bw;
                if (idx < BLOCK_SIZE) {
                    cur += min_d + adj;
                    out[idx++] = cur;
                }
            }
        }
    }
}

static int64_t encode_rle_dict(const int64_t *codes, int64_t *out_buf) {
    int64_t pos = 0;
    int64_t i = 0;
    while (i < RG_ROWS) {
        int64_t c = codes[i];
        int64_t rlen = 1;
        while (i + rlen < RG_ROWS && rlen < 127 && codes[i + rlen] == c) {
            rlen++;
        }
        if (rlen >= 8 || RG_ROWS - i < 8) {
            out_buf[pos++] = rlen << 1;
            out_buf[pos++] = c;
            i += rlen;
        } else {
            out_buf[pos++] = 3;
            for (int k = 0; k < 4; k++) {
                int64_t lo = codes[i + k * 2] & 15LL;
                int64_t hi = codes[i + k * 2 + 1] & 15LL;
                out_buf[pos++] = lo | (hi << 4);
            }
            i += 8;
        }
    }
    return pos;
}

static void encode_rg(int64_t rg, EncodedRg *enc) {
    int64_t ts_raw[RG_ROWS];
    int64_t price_raw[RG_ROWS];
    int64_t cat_codes[RG_ROWS];

    /* Build deterministic local dictionary of DICT_LEN distinct global categories */
    int64_t used = 0;
    int64_t s = mix31(rg * 911LL + 37LL);
    int64_t c_mask = 0;
    for (int d = 0; d < DICT_LEN; d++) {
        s = lcg_next(s);
        int64_t cand = (s >> 16) & (GLOBAL_CATS - 1);
        while ((used & (1LL << cand)) != 0) {
            cand = (cand + 1) & (GLOBAL_CATS - 1);
        }
        used |= 1LL << cand;
        enc->dict[d] = cand;
        c_mask |= 1LL << cand;
    }
    enc->cat_mask = c_mask;

    /* Generate columns */
    int64_t ts = 100000LL + (rg & 15LL) * 5000LL + (rg >> 4) * 250LL;
    int64_t price = 800LL + (rg & 7LL) * 300LL;
    int64_t ts_min = ts;
    int64_t ts_max = ts;
    int64_t p_min = price;
    int64_t p_max = price;
    int64_t r_mask = 0;

    int64_t rng = mix31(rg * 1315423LL + 97531LL);
    int64_t run_rem = 0;
    int64_t run_code = 0;

    memset(enc->reg_buf, 0, sizeof(enc->reg_buf));
    memset(enc->qty_buf, 0, sizeof(enc->qty_buf));

    for (int64_t i = 0; i < RG_ROWS; i++) {
        rng = lcg_next(rng);
        int64_t r2 = lcg_next(rng);
        rng = r2;

        if (i > 0) {
            int64_t dt = ((rng >> 10) % 16) - 3;
            ts += dt;
            int64_t dp = ((r2 >> 14) % 86) - 40;
            price += dp;
            if (price < 200) {
                price = 200;
            } else if (price > 10000) {
                price = 10000;
            }
        }
        ts_raw[i] = ts;
        price_raw[i] = price;
        if (ts < ts_min) ts_min = ts;
        if (ts > ts_max) ts_max = ts;
        if (price < p_min) p_min = price;
        if (price > p_max) p_max = price;

        if (run_rem > 0) {
            cat_codes[i] = run_code;
            run_rem--;
        } else {
            int64_t code = (rng >> 18) % DICT_LEN;
            cat_codes[i] = code;
            if (((rng >> 4) & 7LL) < 3) {
                run_code = code;
                run_rem = 8 + ((r2 >> 20) & 15LL);
            }
        }

        int64_t reg = (r2 >> 6) & 15LL;
        r_mask |= 1LL << reg;
        if ((i & 1LL) == 0) {
            enc->reg_buf[i >> 1] = reg;
        } else {
            enc->reg_buf[i >> 1] |= reg << 4;
        }

        int64_t qty_raw = (r2 >> 24) & 31LL;
        int64_t bp = i * 5LL;
        int64_t bi = bp >> 3;
        int64_t sh = bp & 7LL;
        enc->qty_buf[bi] |= (qty_raw << sh) & 255LL;
        if (sh > 3) {
            enc->qty_buf[bi + 1] |= qty_raw >> (8 - sh);
        }
    }

    enc->ts_min = ts_min;
    enc->ts_max = ts_max;
    enc->price_min = p_min;
    enc->price_max = p_max;
    enc->reg_mask = r_mask;

    int64_t ts_pos = 0;
    int64_t pr_pos = 0;
    for (int b = 0; b < BLOCKS_PER_RG; b++) {
        enc->ts_off[b] = ts_pos;
        ts_pos = encode_delta_block(enc->ts_buf, ts_pos, ts_raw, b * BLOCK_SIZE);
        enc->price_off[b] = pr_pos;
        pr_pos = encode_delta_block(enc->price_buf, pr_pos, price_raw, b * BLOCK_SIZE);
    }
    enc->ts_len = ts_pos;
    enc->price_len = pr_pos;
    enc->cat_len = encode_rle_dict(cat_codes, enc->cat_buf);
}

static void init_state(QueryState *st) {
    memset(st, 0, sizeof(*st));
    for (int i = 0; i < HT_CAP; i++) {
        st->ht_key[i] = -1;
        st->ht_gid[i] = -1;
    }
}

static void probe_and_agg(QueryState *st, int64_t key, int64_t price, int64_t qty) {
    int64_t hv = mix31(key + 1337LL);
    int64_t slot = hv & HT_MASK;
    int64_t gid = -1;
    for (;;) {
        st->probes++;
        int64_t k = st->ht_key[slot];
        if (k == -1) {
            gid = st->ng++;
            st->ht_key[slot] = key;
            st->ht_gid[slot] = gid;
            int64_t gp = gid * 6;
            st->grp[gp] = key;
            st->grp[gp + 1] = 0;
            st->grp[gp + 2] = 0;
            st->grp[gp + 3] = 0;
            st->grp[gp + 4] = INF_PRICE;
            st->grp[gp + 5] = 0;
            break;
        }
        if (k == key) {
            gid = st->ht_gid[slot];
            break;
        }
        st->coll++;
        slot = (slot + 1) & HT_MASK;
    }
    int64_t gp = gid * 6;
    int64_t rev = price * qty;
    st->grp[gp + 1] += 1;
    st->grp[gp + 2] += qty;
    st->grp[gp + 3] += rev;
    if (price < st->grp[gp + 4]) st->grp[gp + 4] = price;
    if (price > st->grp[gp + 5]) st->grp[gp + 5] = price;
}

static void eval_rg(const EncodedRg *enc, QuerySpec q, QueryState *st) {
    if (enc->ts_max < q.ts_lo || enc->ts_min > q.ts_hi ||
        enc->price_max < q.min_price || (enc->reg_mask & q.reg_mask) == 0) {
        st->zm_pruned++;
        return;
    }

    int64_t dict_match = 0;
    for (int d = 0; d < DICT_LEN; d++) {
        if ((q.cat_mask & (1LL << enc->dict[d])) != 0) {
            dict_match |= 1LL << d;
        }
    }
    if (dict_match == 0) {
        st->dict_pruned++;
        return;
    }

    int64_t sel1_row[RG_ROWS];
    int64_t sel1_cat[RG_ROWS];
    int64_t blk1_cnt[BLOCKS_PER_RG];
    memset(blk1_cnt, 0, sizeof(blk1_cnt));
    int64_t n1 = 0;

    int64_t pos = 0;
    int64_t row = 0;
    while (pos < enc->cat_len) {
        int64_t hdr = enc->cat_buf[pos++];
        if ((hdr & 1LL) == 0) {
            int64_t rlen = hdr >> 1;
            int64_t code = enc->cat_buf[pos++];
            if ((dict_match & (1LL << code)) == 0) {
                st->rle_skip += rlen;
                row += rlen;
            } else {
                st->rle_hit += rlen;
                int64_t gcat = enc->dict[code];
                for (int64_t k = 0; k < rlen; k++) {
                    sel1_row[n1] = row;
                    sel1_cat[n1] = gcat;
                    blk1_cnt[row >> 7]++;
                    n1++;
                    row++;
                }
            }
        } else {
            for (int k = 0; k < 4; k++) {
                int64_t b = enc->cat_buf[pos++];
                int64_t c0 = b & 15LL;
                int64_t c1 = (b >> 4) & 15LL;
                if ((dict_match & (1LL << c0)) != 0) {
                    sel1_row[n1] = row;
                    sel1_cat[n1] = enc->dict[c0];
                    blk1_cnt[row >> 7]++;
                    n1++;
                }
                row++;
                if ((dict_match & (1LL << c1)) != 0) {
                    sel1_row[n1] = row;
                    sel1_cat[n1] = enc->dict[c1];
                    blk1_cnt[row >> 7]++;
                    n1++;
                }
                row++;
            }
        }
    }
    st->sel1_tot += n1;

    int64_t sel2_row[RG_ROWS];
    int64_t sel2_cat[RG_ROWS];
    int64_t n2 = 0;
    int64_t ts_blk[BLOCK_SIZE];
    int64_t s1_idx = 0;
    for (int b = 0; b < BLOCKS_PER_RG; b++) {
        int64_t cnt = blk1_cnt[b];
        if (cnt == 0) {
            st->ts_blk_skip++;
            continue;
        }
        decode_delta_block(enc->ts_buf, enc->ts_off[b], ts_blk);
        for (int64_t k = 0; k < cnt; k++) {
            int64_t r = sel1_row[s1_idx];
            int64_t gc = sel1_cat[s1_idx];
            s1_idx++;
            int64_t t = ts_blk[r & 127LL];
            if (t >= q.ts_lo && t <= q.ts_hi) {
                sel2_row[n2] = r;
                sel2_cat[n2] = gc;
                n2++;
            }
        }
    }
    st->sel2_tot += n2;

    int64_t sel3_row[RG_ROWS];
    int64_t sel3_key[RG_ROWS];
    int64_t blk3_cnt[BLOCKS_PER_RG];
    memset(blk3_cnt, 0, sizeof(blk3_cnt));
    int64_t n3 = 0;
    for (int64_t i = 0; i < n2; i++) {
        int64_t r = sel2_row[i];
        int64_t packed = enc->reg_buf[r >> 1];
        int64_t reg = ((r & 1LL) == 0) ? (packed & 15LL) : ((packed >> 4) & 15LL);
        if ((q.reg_mask & (1LL << reg)) != 0) {
            sel3_row[n3] = r;
            sel3_key[n3] = sel2_cat[i] * 16LL + reg;
            blk3_cnt[r >> 7]++;
            n3++;
        }
    }
    st->sel3_tot += n3;

    int64_t pr_blk[BLOCK_SIZE];
    int64_t s3_idx = 0;
    for (int b = 0; b < BLOCKS_PER_RG; b++) {
        int64_t cnt = blk3_cnt[b];
        if (cnt == 0) {
            st->late_blk_skip++;
            st->late_saved += BLOCK_SIZE;
            continue;
        }
        decode_delta_block(enc->price_buf, enc->price_off[b], pr_blk);
        st->late_saved += BLOCK_SIZE - cnt;
        for (int64_t k = 0; k < cnt; k++) {
            int64_t r = sel3_row[s3_idx];
            int64_t key = sel3_key[s3_idx];
            s3_idx++;
            int64_t pr = pr_blk[r & 127LL];
            if (pr < q.min_price) {
                continue;
            }
            int64_t bp = r * 5LL;
            int64_t bi = bp >> 3;
            int64_t sh = bp & 7LL;
            int64_t raw = enc->qty_buf[bi] | (enc->qty_buf[bi + 1] << 8);
            int64_t qty = ((raw >> sh) & 31LL) + 1LL;
            probe_and_agg(st, key, pr, qty);
        }
    }
}

static QueryOut finalize_query(const QueryState *st, QuerySpec q) {
    QueryOut o;
    memset(&o, 0, sizeof(o));
    o.zm_pruned = st->zm_pruned;
    o.dict_pruned = st->dict_pruned;
    o.rle_skip = st->rle_skip;
    o.rle_hit = st->rle_hit;
    o.sel1 = st->sel1_tot;
    o.sel2 = st->sel2_tot;
    o.sel3 = st->sel3_tot;
    o.ts_blk_skip = st->ts_blk_skip;
    o.late_blk_skip = st->late_blk_skip;
    o.late_saved = st->late_saved;
    o.groups = st->ng;
    o.probes = st->probes;
    o.coll = st->coll;
    o.top_key = -1;
    o.top_rev = -1;
    Hash64 h = fnv64_init();

    for (int64_t g = 0; g < st->ng; g++) {
        int64_t gp = g * 6;
        int64_t key = st->grp[gp];
        int64_t cnt = st->grp[gp + 1];
        int64_t qty = st->grp[gp + 2];
        int64_t rev = st->grp[gp + 3];
        int64_t mn = st->grp[gp + 4];
        int64_t mx = st->grp[gp + 5];
        if (cnt >= q.having_cnt && rev >= q.having_rev) {
            o.qual++;
            o.total_rev += rev;
            o.total_qty += qty;
            if (rev > o.top_rev || (rev == o.top_rev && (o.top_key < 0 || key < o.top_key))) {
                o.top_key = key;
                o.top_rev = rev;
            }
            h = fnv64_i64(h, key);
            h = fnv64_i64(h, cnt);
            h = fnv64_i64(h, qty);
            h = fnv64_i64(h, rev);
            h = fnv64_i64(h, mn);
            h = fnv64_i64(h, mx);
        }
    }
    o.digest = h;
    return o;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    if (!s[0]) return 1;
    int64_t a = 0;
    for (int i = 0; s[i]; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) return 1;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_rgs = RGS_PER_SCALE * scale;
    int64_t total_rows = total_rgs * RG_ROWS;

    QuerySpec qs[3] = {
        {118000, 152000, 0x01041045LL, 0x2A55LL, 0, 40 * scale, 5000000 * scale},
        {140000, 182000, 0x00400812LL, 0x55AALL, 1200, 50 * scale, 7000000 * scale},
        {108000, 172000, 0x1084210BLL, 0x1E3CLL, 0, 60 * scale, 6000000 * scale},
    };

    QueryState sts[3];
    for (int qi = 0; qi < 3; qi++) {
        init_state(&sts[qi]);
    }

    EncodedRg *enc = (EncodedRg *)malloc(sizeof(EncodedRg));
    if (!enc) return 1;
    for (int64_t rg = 0; rg < total_rgs; rg++) {
        encode_rg(rg, enc);
        for (int qi = 0; qi < 3; qi++) {
            eval_rg(enc, qs[qi], &sts[qi]);
        }
    }
    free(enc);

    printf(
        "db_parquet_delta_filter scale=%" PRId64 " rgs=%" PRId64 " rows=%" PRId64
        " blk=%d mb=%d ht_cap=%d\n",
        scale, total_rgs, total_rows, BLOCK_SIZE, MB_SIZE, HT_CAP
    );

    int64_t szm = 0, sdp = 0, srsk = 0, srht = 0;
    int64_t ss1 = 0, ss2 = 0, ss3 = 0, stbs = 0, slbs = 0, slsv = 0;
    int64_t sgrp = 0, squal = 0, spr = 0, sco = 0, srev = 0, sqty = 0;
    Hash64 ah = fnv64_init();
    char hex[17];

    for (int qi = 0; qi < 3; qi++) {
        QueryOut o = finalize_query(&sts[qi], qs[qi]);
        fnv64_hex(o.digest, hex);
        printf(
            "q%d zm_pruned=%" PRId64 " dict_pruned=%" PRId64 " rle_skip=%" PRId64
            " rle_hit=%" PRId64 " sel1=%" PRId64 " sel2=%" PRId64 " sel3=%" PRId64
            " ts_blk_skip=%" PRId64 " late_blk_skip=%" PRId64 " late_saved=%" PRId64
            " groups=%" PRId64 " qual=%" PRId64 " probes=%" PRId64 " coll=%" PRId64
            " top_key=%" PRId64 " top_rev=%" PRId64 " fnv64=%s\n",
            qi, o.zm_pruned, o.dict_pruned, o.rle_skip, o.rle_hit, o.sel1, o.sel2, o.sel3,
            o.ts_blk_skip, o.late_blk_skip, o.late_saved, o.groups, o.qual, o.probes, o.coll,
            o.top_key, o.top_rev, hex
        );
        szm += o.zm_pruned;
        sdp += o.dict_pruned;
        srsk += o.rle_skip;
        srht += o.rle_hit;
        ss1 += o.sel1;
        ss2 += o.sel2;
        ss3 += o.sel3;
        stbs += o.ts_blk_skip;
        slbs += o.late_blk_skip;
        slsv += o.late_saved;
        sgrp += o.groups;
        squal += o.qual;
        spr += o.probes;
        sco += o.coll;
        srev += o.total_rev;
        sqty += o.total_qty;
        ah = fnv64_i64(ah, o.digest.hi);
        ah = fnv64_i64(ah, o.digest.lo);
        ah = fnv64_i64(ah, o.total_rev);
        ah = fnv64_i64(ah, o.total_qty);
    }

    fnv64_hex(ah, hex);
    printf(
        "total zm_pruned=%" PRId64 " dict_pruned=%" PRId64 " rle_skip=%" PRId64
        " rle_hit=%" PRId64 " sel1=%" PRId64 " sel2=%" PRId64 " sel3=%" PRId64
        " ts_blk_skip=%" PRId64 " late_blk_skip=%" PRId64 " late_saved=%" PRId64
        " groups=%" PRId64 " qual=%" PRId64 " probes=%" PRId64 " coll=%" PRId64
        " rev=%" PRId64 " qty=%" PRId64 " fnv64=%s\n",
        szm, sdp, srsk, srht, ss1, ss2, ss3, stbs, slbs, slsv,
        sgrp, squal, spr, sco, srev, sqty, hex
    );
    return 0;
}
