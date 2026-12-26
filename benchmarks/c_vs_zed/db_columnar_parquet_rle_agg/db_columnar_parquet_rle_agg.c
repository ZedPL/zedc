/*
 * Deterministic Columnar Dictionary + Hybrid RLE/Bit-Packed Parquet Table Scanner
 * with Vectorized Selection-Vector Predicate Filter and Hash Group-By Aggregation.
 *
 * Bit-exact C99 reference for benchmarks/c_vs_zed/db_columnar_parquet_rle_agg.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    RG_ROWS = 4096,
    VEC_LEN = 1024,
    N_VECS = 4,
    REG_DICT_N = 16,
    CAT_DICT_N = 64,
    PRICE_DICT_N = 256,
    HT_CAP = 2048,
    HT_MASK = 2047,
    BASE_RGS = 1280
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static Hash64 hash64_init(void) {
    Hash64 h = {3421674724U, 2216829733U}; /* 0xcbf29ce484222325 */
    return h;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t acc = ((uint64_t)h.hi << 32) | (uint64_t)h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (uv >> (k * 8)) & 255ULL;
        acc ^= b;
        acc *= 1099511628211ULL;
    }
    Hash64 out = {(uint32_t)(acc >> 32), (uint32_t)(acc & 0xffffffffULL)};
    return out;
}

static void fnv64_hex(Hash64 h, char out[17]) {
    static const char hex[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        uint32_t part = (i < 8) ? h.hi : h.lo;
        int d = (int)((part >> ((7 - (i & 7)) * 4)) & 15U);
        out[i] = hex[d];
    }
    out[16] = '\0';
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t mix31(int64_t x) {
    int64_t a = ((x ^ (x >> 7)) * 668265263LL) & 2147483647LL;
    int64_t b = ((a ^ (a >> 13)) * 374761393LL) & 2147483647LL;
    return b ^ (b >> 16);
}

static int write_uvarint(int64_t *buf, int pos, int64_t v) {
    while (v >= 128) {
        buf[pos++] = (v & 127) | 128;
        v >>= 7;
    }
    buf[pos++] = v & 127;
    return pos;
}

static int64_t read_uvarint(const int64_t *buf, int *pos_io) {
    int p = *pos_io;
    int64_t acc = 0;
    int sh = 0;
    for (;;) {
        int64_t b = buf[p++];
        acc |= (b & 127) << sh;
        if ((b & 128) == 0) {
            break;
        }
        sh += 7;
    }
    *pos_io = p;
    return acc;
}

/*
 * Pack 8 values of bit_width bw (2, 4, 5, 6, or 8) into `bw` bytes in
 * little-endian bit order (exact Parquet BIT_PACKED group layout).
 */
static int pack8_bw(int64_t *dst, int pos, const int64_t *vals, int base, int bw) {
    uint64_t mask = (1ULL << bw) - 1ULL;
    uint64_t acc = 0;
    int bits = 0;
    for (int i = 0; i < 8; i++) {
        uint64_t v = (uint64_t)vals[base + i] & mask;
        acc |= (v << bits);
        bits += bw;
        while (bits >= 8) {
            dst[pos++] = (int64_t)(acc & 255ULL);
            acc >>= 8;
            bits -= 8;
        }
    }
    return pos;
}

static int unpack8_bw(const int64_t *src, int pos, int64_t *dst, int base, int bw) {
    uint64_t mask = (1ULL << bw) - 1ULL;
    uint64_t acc = 0;
    int bits = 0;
    for (int i = 0; i < 8; i++) {
        while (bits < bw) {
            acc |= ((uint64_t)src[pos++] << bits);
            bits += 8;
        }
        dst[base + i] = (int64_t)(acc & mask);
        acc >>= bw;
        bits -= bw;
    }
    return pos;
}

/*
 * Encode `n` values (n is a multiple of 8) using Parquet hybrid RLE/Bit-Packed
 * encoding with bit-width `bw` (<= 8). Runs of >= 8 identical values starting
 * on an 8-row boundary are emitted as RLE runs; other 8-row blocks are grouped
 * into bit-packed runs of up to 31 groups (248 values).
 */
static int encode_rle_bp(const int64_t *vals, int n, int bw, int64_t *out) {
    int pos = 0;
    int i = 0;
    while (i < n) {
        int64_t v0 = vals[i];
        int run = 1;
        while (i + run < n && vals[i + run] == v0) {
            run++;
        }
        if (run >= 8) {
            int rlen = (run / 8) * 8;
            pos = write_uvarint(out, pos, (int64_t)(rlen << 1));
            out[pos++] = v0;
            i += rlen;
        } else {
            int start = i;
            int groups = 0;
            while (i < n && groups < 31) {
                int64_t w0 = vals[i];
                int eq = 1;
                while (eq < 8 && i + eq < n && vals[i + eq] == w0) {
                    eq++;
                }
                if (eq == 8 && groups > 0) {
                    break;
                }
                i += 8;
                groups++;
            }
            pos = write_uvarint(out, pos, (int64_t)((groups << 1) | 1));
            for (int g = 0; g < groups; g++) {
                pos = pack8_bw(out, pos, vals, start + g * 8, bw);
            }
        }
    }
    return pos;
}

typedef struct {
    int pos;
    int mode; /* 0 = idle, 1 = rle, 2 = bitpacked */
    int rem;  /* remaining values in current run */
    int64_t rle_val;
    int64_t rle_runs;
    int64_t bp_groups;
} RleDec;

static void rle_dec_init(RleDec *d) {
    d->pos = 0;
    d->mode = 0;
    d->rem = 0;
    d->rle_val = 0;
    d->rle_runs = 0;
    d->bp_groups = 0;
}

static void decode_rle_bp_vec(const int64_t *src, int bw, RleDec *d, int64_t *dst, int n) {
    int out_i = 0;
    while (out_i < n) {
        if (d->rem == 0) {
            int64_t hdr = read_uvarint(src, &d->pos);
            if ((hdr & 1) == 0) {
                d->mode = 1;
                d->rem = (int)(hdr >> 1);
                d->rle_val = src[d->pos++];
                d->rle_runs++;
            } else {
                int groups = (int)(hdr >> 1);
                d->mode = 2;
                d->rem = groups * 8;
                d->bp_groups += groups;
            }
        }
        int take = n - out_i;
        if (take > d->rem) {
            take = d->rem;
        }
        if (d->mode == 1) {
            int64_t rv = d->rle_val;
            for (int k = 0; k < take; k++) {
                dst[out_i + k] = rv;
            }
            out_i += take;
            d->rem -= take;
        } else {
            int groups = take / 8;
            for (int g = 0; g < groups; g++) {
                d->pos = unpack8_bw(src, d->pos, dst, out_i + g * 8, bw);
            }
            out_i += groups * 8;
            d->rem -= groups * 8;
        }
    }
}

typedef struct {
    int64_t reg_dict[REG_DICT_N];
    int64_t cat_dict[CAT_DICT_N];
    int64_t price_dict[PRICE_DICT_N];
    int64_t min_price;
    int64_t max_price;
    int64_t reg_buf[RG_ROWS + 64];
    int64_t cat_buf[RG_ROWS + 64];
    int64_t status_buf[RG_ROWS + 64];
    int64_t price_buf[RG_ROWS + 64];
    int64_t qty_bp[RG_ROWS / 2];        /* 4-bit packed: 2048 bytes */
    int64_t disc_bp[(RG_ROWS / 8) * 5]; /* 5-bit packed: 2560 bytes */
} EncodedRg;

static void encode_rg(int rg_idx, EncodedRg *rg) {
    int64_t seed = mix31((int64_t)rg_idx * 2654435761LL + 135792468LL);

    int64_t reg_rot = seed & 15;
    for (int i = 0; i < REG_DICT_N; i++) {
        rg->reg_dict[i] = 100 + ((i + reg_rot) & 15);
    }
    int64_t cat_rot = (seed >> 4) & 63;
    int narrow_cat = (rg_idx % 11 == 0);
    for (int i = 0; i < CAT_DICT_N; i++) {
        if (narrow_cat) {
            rg->cat_dict[i] = 1000 + (i & 7);
        } else {
            rg->cat_dict[i] = 1000 + ((i + cat_rot) & 63);
        }
    }

    int64_t band = rg_idx % 9;
    int64_t base_price = 1000 + band * 2400;
    int64_t step_price = 20 + (rg_idx % 5) * 4;
    for (int i = 0; i < PRICE_DICT_N; i++) {
        rg->price_dict[i] = base_price + i * step_price;
    }

    int64_t reg_raw[RG_ROWS];
    int64_t cat_raw[RG_ROWS];
    int64_t st_raw[RG_ROWS];
    int64_t pr_raw[RG_ROWS];
    int64_t qty_raw[RG_ROWS];
    int64_t disc_raw[RG_ROWS];

    int64_t s = lcg_next(seed + 17);
    int64_t min_p = 1000000000LL;
    int64_t max_p = -1;

    int row = 0;
    while (row < RG_ROWS) {
        s = lcg_next(s);
        int is_rle = ((s >> 16) & 3) != 0;
        int blk = is_rle ? (8 * (1 + (int)((s >> 18) & 7))) : 16;
        if (row + blk > RG_ROWS) {
            blk = RG_ROWS - row;
        }
        int64_t r_code = (s >> 8) & 15;
        int64_t c_code = (s >> 12) & 63;
        int64_t st_val = (s >> 21) & 3;
        int64_t p_base = (s >> 6) & 255;

        for (int k = 0; k < blk; k++) {
            s = lcg_next(s);
            if (is_rle) {
                reg_raw[row] = r_code;
                cat_raw[row] = c_code;
                st_raw[row] = st_val;
                pr_raw[row] = ((k & 15) == 0) ? p_base : ((p_base + ((s >> 10) & 3)) & 255);
            } else {
                reg_raw[row] = (s >> 8) & 15;
                cat_raw[row] = (s >> 12) & 63;
                st_raw[row] = (s >> 18) & 3;
                pr_raw[row] = (s >> 20) & 255;
            }
            int64_t pv = rg->price_dict[pr_raw[row]];
            if (pv < min_p) min_p = pv;
            if (pv > max_p) max_p = pv;
            qty_raw[row] = (s >> 4) & 15;
            disc_raw[row] = (s >> 24) & 31;
            row++;
        }
    }

    rg->min_price = min_p;
    rg->max_price = max_p;

    encode_rle_bp(reg_raw, RG_ROWS, 4, rg->reg_buf);
    encode_rle_bp(cat_raw, RG_ROWS, 6, rg->cat_buf);
    encode_rle_bp(st_raw, RG_ROWS, 2, rg->status_buf);
    encode_rle_bp(pr_raw, RG_ROWS, 8, rg->price_buf);

    int qpos = 0;
    int dpos = 0;
    for (int g = 0; g < RG_ROWS; g += 8) {
        qpos = pack8_bw(rg->qty_bp, qpos, qty_raw, g, 4);
        dpos = pack8_bw(rg->disc_bp, dpos, disc_raw, g, 5);
    }
}

typedef struct {
    int64_t reg_mask;
    int64_t cat_lo;
    int64_t cat_hi;
    int64_t status_eq;
    int64_t min_price;
    int64_t max_price;
} QuerySpec;

typedef struct {
    int64_t keys[HT_CAP];
    int64_t cnt[HT_CAP];
    int64_t sum_qty[HT_CAP];
    int64_t sum_net[HT_CAP];
    int64_t min_p[HT_CAP];
    int64_t max_p[HT_CAP];
    int64_t groups;
    int64_t probes;
    int64_t coll;
    int64_t zm_pruned;
    int64_t dict_pruned;
    int64_t vec_skip;
    int64_t rle_runs;
    int64_t bp_groups;
    int64_t qual;
} AggState;

static void agg_init(AggState *st) {
    for (int i = 0; i < HT_CAP; i++) {
        st->keys[i] = -1;
        st->cnt[i] = 0;
        st->sum_qty[i] = 0;
        st->sum_net[i] = 0;
        st->min_p[i] = 1000000000LL;
        st->max_p[i] = 0;
    }
    st->groups = 0;
    st->probes = 0;
    st->coll = 0;
    st->zm_pruned = 0;
    st->dict_pruned = 0;
    st->vec_skip = 0;
    st->rle_runs = 0;
    st->bp_groups = 0;
    st->qual = 0;
}

static void ht_accumulate(AggState *st, int64_t key, int64_t qty, int64_t net, int64_t price) {
    int slot = (int)(mix31(key) & HT_MASK);
    for (;;) {
        st->probes++;
        int64_t cur = st->keys[slot];
        if (cur == key) {
            st->cnt[slot]++;
            st->sum_qty[slot] += qty;
            st->sum_net[slot] += net;
            if (price < st->min_p[slot]) st->min_p[slot] = price;
            if (price > st->max_p[slot]) st->max_p[slot] = price;
            return;
        }
        if (cur == -1) {
            st->keys[slot] = key;
            st->cnt[slot] = 1;
            st->sum_qty[slot] = qty;
            st->sum_net[slot] = net;
            st->min_p[slot] = price;
            st->max_p[slot] = price;
            st->groups++;
            return;
        }
        st->coll++;
        slot = (slot + 1) & HT_MASK;
    }
}

static void eval_rg(const EncodedRg *rg, const QuerySpec *q, AggState *st) {
    if (rg->max_price < q->min_price || rg->min_price > q->max_price) {
        st->zm_pruned++;
        return;
    }

    int64_t reg_ok[REG_DICT_N];
    int64_t cat_ok[CAT_DICT_N];
    int64_t pr_ok[PRICE_DICT_N];
    int reg_hits = 0;
    int cat_hits = 0;
    int pr_hits = 0;

    for (int i = 0; i < REG_DICT_N; i++) {
        int64_t bit = 1LL << (rg->reg_dict[i] - 100);
        int ok = (q->reg_mask & bit) != 0;
        reg_ok[i] = ok;
        reg_hits += ok;
    }
    for (int i = 0; i < CAT_DICT_N; i++) {
        int64_t cv = rg->cat_dict[i];
        int ok = (cv >= q->cat_lo && cv <= q->cat_hi);
        cat_ok[i] = ok;
        cat_hits += ok;
    }
    for (int i = 0; i < PRICE_DICT_N; i++) {
        int64_t pv = rg->price_dict[i];
        int ok = (pv >= q->min_price && pv <= q->max_price);
        pr_ok[i] = ok;
        pr_hits += ok;
    }
    if (reg_hits == 0 || cat_hits == 0 || pr_hits == 0) {
        st->dict_pruned++;
        return;
    }

    RleDec d_reg, d_cat, d_st, d_pr;
    rle_dec_init(&d_reg);
    rle_dec_init(&d_cat);
    rle_dec_init(&d_st);
    rle_dec_init(&d_pr);

    int64_t v_reg[VEC_LEN];
    int64_t v_cat[VEC_LEN];
    int64_t v_st[VEC_LEN];
    int64_t v_pr[VEC_LEN];
    int64_t v_qty[VEC_LEN];
    int64_t v_disc[VEC_LEN];
    int64_t sel[VEC_LEN];

    for (int v = 0; v < N_VECS; v++) {
        decode_rle_bp_vec(rg->reg_buf, 4, &d_reg, v_reg, VEC_LEN);
        decode_rle_bp_vec(rg->cat_buf, 6, &d_cat, v_cat, VEC_LEN);
        decode_rle_bp_vec(rg->status_buf, 2, &d_st, v_st, VEC_LEN);
        decode_rle_bp_vec(rg->price_buf, 8, &d_pr, v_pr, VEC_LEN);

        int sel_len = 0;
        for (int j = 0; j < VEC_LEN; j++) {
            if (v_st[j] == q->status_eq &&
                reg_ok[v_reg[j]] != 0 &&
                cat_ok[v_cat[j]] != 0 &&
                pr_ok[v_pr[j]] != 0) {
                sel[sel_len++] = j;
            }
        }

        if (sel_len == 0) {
            st->vec_skip++;
            continue;
        }

        int qpos = v * (VEC_LEN / 2);
        int dpos = v * ((VEC_LEN / 8) * 5);
        for (int g = 0; g < VEC_LEN; g += 8) {
            qpos = unpack8_bw(rg->qty_bp, qpos, v_qty, g, 4);
            dpos = unpack8_bw(rg->disc_bp, dpos, v_disc, g, 5);
        }

        st->qual += sel_len;
        for (int s_i = 0; s_i < sel_len; s_i++) {
            int j = (int)sel[s_i];
            int64_t rv = rg->reg_dict[v_reg[j]];
            int64_t cv = rg->cat_dict[v_cat[j]];
            int64_t pv = rg->price_dict[v_pr[j]];
            int64_t qty = v_qty[j] + 1;
            int64_t disc = v_disc[j];
            int64_t net = (pv * qty * (100 - disc)) / 100;
            int64_t key = (rv - 100) * 64 + (cv - 1000);
            ht_accumulate(st, key, qty, net, pv);
        }
    }

    st->rle_runs += d_reg.rle_runs + d_cat.rle_runs + d_st.rle_runs + d_pr.rle_runs;
    st->bp_groups += d_reg.bp_groups + d_cat.bp_groups + d_st.bp_groups + d_pr.bp_groups;
}

static Hash64 finalize_query(int qid, const AggState *st, Hash64 grand_h,
                             int64_t *tot_qual, int64_t *tot_qty, int64_t *tot_net) {
    Hash64 h = hash64_init();
    int64_t t_qty = 0;
    int64_t t_net = 0;
    int64_t g_min = 1000000000LL;
    int64_t g_max = 0;

    for (int i = 0; i < HT_CAP; i++) {
        if (st->keys[i] >= 0) {
            h = fnv64_i64(h, st->keys[i]);
            h = fnv64_i64(h, st->cnt[i]);
            h = fnv64_i64(h, st->sum_qty[i]);
            h = fnv64_i64(h, st->sum_net[i]);
            h = fnv64_i64(h, st->min_p[i]);
            h = fnv64_i64(h, st->max_p[i]);
            t_qty += st->sum_qty[i];
            t_net += st->sum_net[i];
            if (st->min_p[i] < g_min) g_min = st->min_p[i];
            if (st->max_p[i] > g_max) g_max = st->max_p[i];
        }
    }
    if (st->groups == 0) {
        g_min = 0;
    }

    char hex[17];
    fnv64_hex(h, hex);
    printf("q%d zm_pruned=%lld dict_pruned=%lld vec_skip=%lld rle_runs=%lld bp_groups=%lld"
           " qual=%lld groups=%lld probes=%lld coll=%lld qty=%lld net=%lld"
           " min_p=%lld max_p=%lld fnv64=%s\n",
           qid, (long long)st->zm_pruned, (long long)st->dict_pruned,
           (long long)st->vec_skip, (long long)st->rle_runs, (long long)st->bp_groups,
           (long long)st->qual, (long long)st->groups, (long long)st->probes,
           (long long)st->coll, (long long)t_qty, (long long)t_net,
           (long long)g_min, (long long)g_max, hex);

    *tot_qual += st->qual;
    *tot_qty += t_qty;
    *tot_net += t_net;
    grand_h = fnv64_i64(grand_h, (int64_t)h.hi);
    grand_h = fnv64_i64(grand_h, (int64_t)h.lo);
    grand_h = fnv64_i64(grand_h, t_net);
    grand_h = fnv64_i64(grand_h, t_qty);
    return grand_h;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    if (s[0] == '\0') return 1;
    int64_t a = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) return 1;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? (int)a : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_rgs = BASE_RGS * scale;

    QuerySpec q0 = {0x5a5aLL, 1008, 1047, 1, 9500, 18500};
    QuerySpec q1 = {0x3c96LL, 1016, 1055, 2, 14000, 25000};

    AggState *s0 = (AggState *)malloc(sizeof(AggState));
    AggState *s1 = (AggState *)malloc(sizeof(AggState));
    EncodedRg *rg = (EncodedRg *)malloc(sizeof(EncodedRg));
    if (!s0 || !s1 || !rg) {
        free(s0);
        free(s1);
        free(rg);
        return 1;
    }

    agg_init(s0);
    agg_init(s1);

    for (int i = 0; i < total_rgs; i++) {
        encode_rg(i, rg);
        eval_rg(rg, &q0, s0);
        eval_rg(rg, &q1, s1);
    }

    printf("db_columnar_parquet_rle_agg scale=%d rgs=%d rows=%lld vec=%d ht_cap=%d\n",
           scale, total_rgs, (long long)total_rgs * RG_ROWS, VEC_LEN, HT_CAP);

    Hash64 grand_h = hash64_init();
    int64_t tot_qual = 0;
    int64_t tot_qty = 0;
    int64_t tot_net = 0;

    grand_h = finalize_query(0, s0, grand_h, &tot_qual, &tot_qty, &tot_net);
    grand_h = finalize_query(1, s1, grand_h, &tot_qual, &tot_qty, &tot_net);

    char ghex[17];
    fnv64_hex(grand_h, ghex);
    printf("total zm_pruned=%lld dict_pruned=%lld vec_skip=%lld rle_runs=%lld bp_groups=%lld"
           " qual=%lld groups=%lld probes=%lld coll=%lld qty=%lld net=%lld fnv64=%s\n",
           (long long)(s0->zm_pruned + s1->zm_pruned),
           (long long)(s0->dict_pruned + s1->dict_pruned),
           (long long)(s0->vec_skip + s1->vec_skip),
           (long long)(s0->rle_runs + s1->rle_runs),
           (long long)(s0->bp_groups + s1->bp_groups),
           (long long)tot_qual,
           (long long)(s0->groups + s1->groups),
           (long long)(s0->probes + s1->probes),
           (long long)(s0->coll + s1->coll),
           (long long)tot_qty,
           (long long)tot_net,
           ghex);

    free(s0);
    free(s1);
    free(rg);
    return 0;
}
