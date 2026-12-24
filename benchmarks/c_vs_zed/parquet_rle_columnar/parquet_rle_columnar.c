/*
 * Columnar Parquet-style Dictionary + RLE/Bit-Packing + Delta-Binary-Packed
 * Encoder/Decoder + Vectorized Predicate Filter/Aggregation Scan Benchmark (C99).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define ROWS_PER_RG 65536
#define DICT_HT 128
#define DICT_MASK 127
#define DELTA_BLOCK 128
#define DELTA_MINIS 4
#define MINI_SIZE 32
#define VEC_BATCH 64
#define FNV_INIT 2166136261ULL
#define FNV_PRIME 16777619ULL
#define M32 4294967295ULL
#define LCG_MOD 2147483647LL

typedef struct {
    int64_t *data;
    int64_t len;
    int64_t cap;
} IntVec;

static void vec_init(IntVec *v, int64_t cap) {
    v->len = 0;
    v->cap = cap > 0 ? cap : 16;
    v->data = (int64_t *)malloc((size_t)v->cap * sizeof(int64_t));
    if (!v->data) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
}

static void vec_push(IntVec *v, int64_t x) {
    if (v->len == v->cap) {
        v->cap *= 2;
        v->data = (int64_t *)realloc(v->data, (size_t)v->cap * sizeof(int64_t));
        if (!v->data) {
            fprintf(stderr, "oom\n");
            exit(1);
        }
    }
    v->data[v->len++] = x;
}

static void vec_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static int64_t next_lcg(int64_t s) {
    return (s * 1103515245LL + 12345LL) % LCG_MOD;
}

static int64_t bit_width(int64_t x) {
    int64_t b = 0;
    while (x > 0) {
        x >>= 1;
        b++;
    }
    return b;
}

static int64_t zigzag_enc(int64_t d) {
    return d >= 0 ? d * 2 : (-d) * 2 - 1;
}

static int64_t zigzag_dec(int64_t u) {
    return (u & 1) == 0 ? (u >> 1) : -((u >> 1) + 1);
}

static void uleb_push(IntVec *out, int64_t v) {
    if (v == 0) {
        vec_push(out, 0);
        return;
    }
    while (v > 0) {
        int64_t b = v & 127;
        v >>= 7;
        vec_push(out, v > 0 ? (b + 128) : b);
    }
}

static int64_t uleb_read(const IntVec *buf, int64_t *pos) {
    int64_t val = 0;
    int64_t shift = 0;
    while (*pos < buf->len) {
        int64_t b = buf->data[(*pos)++];
        val += (b & 127) << shift;
        if (b < 128) {
            break;
        }
        shift += 7;
    }
    return val;
}

static uint64_t fnv1a_step(uint64_t h, int64_t v) {
    uint64_t x = (uint64_t)(v & 255);
    return ((h ^ x) * FNV_PRIME) & M32;
}

static uint64_t fnv1a_vec(uint64_t h, const IntVec *v) {
    for (int64_t i = 0; i < v->len; i++) {
        h = fnv1a_step(h, v->data[i]);
    }
    return h;
}

static uint64_t fnv1a_i64_vec(uint64_t h, const IntVec *v) {
    for (int64_t i = 0; i < v->len; i++) {
        int64_t x = v->data[i];
        int64_t u = x >= 0 ? x : -x;
        h = fnv1a_step(h, u & 255);
        h = fnv1a_step(h, (u >> 8) & 255);
        h = fnv1a_step(h, (u >> 16) & 255);
        h = fnv1a_step(h, (u >> 24) & 255);
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static void gen_row_group(int64_t n, int64_t rg, IntVec *region, IntVec *def_lvl,
                          IntVec *ts, IntVec *metric) {
    int64_t sd = (135792468LL + rg * 104729LL) % LCG_MOD;
    int64_t cur_cat = 0;
    int64_t cat_rem = 0;
    int64_t cat_mode = 0;
    int64_t def_val = 1;
    int64_t def_rem = 0;
    int64_t cur_ts = 1700000000LL + rg * 1000000LL;

    for (int64_t i = 0; i < n; i++) {
        if (cat_rem == 0) {
            sd = next_lcg(sd);
            int64_t pick = sd % 10;
            sd = next_lcg(sd);
            if (pick < 7) {
                cat_mode = 0;
                cur_cat = sd % 32;
                sd = next_lcg(sd);
                cat_rem = 10 + (sd % 16);
            } else {
                cat_mode = 1;
                cat_rem = 4 + (sd % 8);
            }
        }
        int64_t c = cur_cat;
        if (cat_mode == 1) {
            sd = next_lcg(sd);
            c = sd % 32;
        }
        cat_rem--;
        vec_push(region, 1000 + c * 37);

        if (def_rem == 0) {
            sd = next_lcg(sd);
            if (def_val == 1) {
                def_val = 0;
                def_rem = 1 + (sd % 4);
            } else {
                def_val = 1;
                def_rem = 16 + (sd % 32);
            }
        }
        vec_push(def_lvl, def_val);
        def_rem--;

        sd = next_lcg(sd);
        int64_t dt = (i % 16 == 15) ? -(1 + (sd % 8)) : (1 + (sd % 64));
        cur_ts += dt;
        vec_push(ts, cur_ts);

        sd = next_lcg(sd);
        int64_t mv = 500 + c * 131 + (sd % 257) - 128;
        vec_push(metric, mv);
    }
}

static void dict_encode(const IntVec *vals, IntVec *dict_vals, IntVec *codes) {
    int64_t ht[DICT_HT];
    memset(ht, 0, sizeof(ht));
    for (int64_t i = 0; i < vals->len; i++) {
        int64_t v = vals->data[i];
        int64_t slot = (v * 31 + (v >> 4)) & DICT_MASK;
        int64_t found = -1;
        for (int64_t p = 0; p < DICT_HT; p++) {
            int64_t idx = (slot + p) & DICT_MASK;
            int64_t e = ht[idx];
            if (e == 0) {
                int64_t nid = dict_vals->len;
                vec_push(dict_vals, v);
                ht[idx] = nid + 1;
                found = nid;
                break;
            }
            if (dict_vals->data[e - 1] == v) {
                found = e - 1;
                break;
            }
        }
        vec_push(codes, found);
    }
}

static void pack_lsb(IntVec *out, const IntVec *vals, int64_t start, int64_t count, int64_t bw) {
    if (bw == 0) {
        return;
    }
    int64_t acc = 0;
    int64_t nbits = 0;
    for (int64_t k = 0; k < count; k++) {
        int64_t v = (start + k < vals->len) ? vals->data[start + k] : 0;
        acc += v << nbits;
        nbits += bw;
        while (nbits >= 8) {
            vec_push(out, acc & 255);
            acc >>= 8;
            nbits -= 8;
        }
    }
    if (nbits > 0) {
        vec_push(out, acc & 255);
    }
}

static void unpack_lsb(const IntVec *buf, int64_t *pos, int64_t count, int64_t bw,
                       int64_t limit, IntVec *out) {
    if (bw == 0) {
        for (int64_t k = 0; k < count && out->len < limit; k++) {
            vec_push(out, 0);
        }
        return;
    }
    int64_t mask = (1LL << bw) - 1;
    int64_t acc = 0;
    int64_t nbits = 0;
    for (int64_t k = 0; k < count; k++) {
        while (nbits < bw && *pos < buf->len) {
            acc += buf->data[(*pos)++] << nbits;
            nbits += 8;
        }
        int64_t v = acc & mask;
        acc >>= bw;
        nbits -= bw;
        if (out->len < limit) {
            vec_push(out, v);
        }
    }
}

static int64_t run_len_at(const IntVec *vals, int64_t i) {
    int64_t v = vals->data[i];
    int64_t r = 1;
    while (i + r < vals->len && r < 32768 && vals->data[i + r] == v) {
        r++;
    }
    return r;
}

static void rle_bp_encode(const IntVec *vals, int64_t bw, IntVec *out) {
    int64_t byte_w = (bw + 7) / 8;
    int64_t i = 0;
    while (i < vals->len) {
        int64_t run = run_len_at(vals, i);
        if (run >= 8) {
            uleb_push(out, run * 2);
            int64_t v = vals->data[i];
            for (int64_t b = 0; b < byte_w; b++) {
                vec_push(out, (v >> (b * 8)) & 255);
            }
            i += run;
        } else {
            int64_t lit = 0;
            while (i + lit < vals->len && lit < 504) {
                if (lit > 0 && (lit & 7) == 0 && run_len_at(vals, i + lit) >= 8) {
                    break;
                }
                lit++;
            }
            int64_t groups = (lit + 7) / 8;
            uleb_push(out, groups * 2 + 1);
            pack_lsb(out, vals, i, groups * 8, bw);
            i += lit;
        }
    }
}

static void rle_bp_decode(const IntVec *buf, int64_t bw, int64_t n, IntVec *out) {
    int64_t byte_w = (bw + 7) / 8;
    int64_t pos = 0;
    while (out->len < n && pos < buf->len) {
        int64_t hdr = uleb_read(buf, &pos);
        if ((hdr & 1) == 0) {
            int64_t cnt = hdr >> 1;
            int64_t v = 0;
            for (int64_t b = 0; b < byte_w && pos < buf->len; b++) {
                v += buf->data[pos++] << (b * 8);
            }
            for (int64_t k = 0; k < cnt && out->len < n; k++) {
                vec_push(out, v);
            }
        } else {
            int64_t groups = hdr >> 1;
            unpack_lsb(buf, &pos, groups * 8, bw, n, out);
        }
    }
}

static void delta_bp_encode(const IntVec *vals, IntVec *out) {
    uleb_push(out, DELTA_BLOCK);
    uleb_push(out, DELTA_MINIS);
    uleb_push(out, vals->len);
    if (vals->len == 0) {
        return;
    }
    uleb_push(out, zigzag_enc(vals->data[0]));
    IntVec adj;
    vec_init(&adj, DELTA_BLOCK);
    int64_t idx = 1;
    int64_t prev = vals->data[0];
    while (idx < vals->len) {
        int64_t cnt = vals->len - idx;
        if (cnt > DELTA_BLOCK) {
            cnt = DELTA_BLOCK;
        }
        int64_t min_d = vals->data[idx] - prev;
        int64_t p0 = prev;
        for (int64_t k = 0; k < cnt; k++) {
            int64_t d = vals->data[idx + k] - p0;
            if (d < min_d) {
                min_d = d;
            }
            p0 = vals->data[idx + k];
        }
        adj.len = 0;
        p0 = prev;
        for (int64_t k = 0; k < DELTA_BLOCK; k++) {
            if (k < cnt) {
                int64_t cur = vals->data[idx + k];
                vec_push(&adj, (cur - p0) - min_d);
                p0 = cur;
            } else {
                vec_push(&adj, 0);
            }
        }
        prev = p0;
        idx += cnt;

        int64_t bws[DELTA_MINIS];
        for (int64_t m = 0; m < DELTA_MINIS; m++) {
            int64_t mx = 0;
            for (int64_t j = 0; j < MINI_SIZE; j++) {
                int64_t a = adj.data[m * MINI_SIZE + j];
                if (a > mx) {
                    mx = a;
                }
            }
            bws[m] = bit_width(mx);
        }
        uleb_push(out, zigzag_enc(min_d));
        for (int64_t m = 0; m < DELTA_MINIS; m++) {
            vec_push(out, bws[m]);
        }
        for (int64_t m = 0; m < DELTA_MINIS; m++) {
            pack_lsb(out, &adj, m * MINI_SIZE, MINI_SIZE, bws[m]);
        }
    }
    vec_free(&adj);
}

static void delta_bp_decode(const IntVec *buf, IntVec *out) {
    int64_t pos = 0;
    int64_t block_sz = uleb_read(buf, &pos);
    int64_t num_mini = uleb_read(buf, &pos);
    int64_t total_n = uleb_read(buf, &pos);
    if (total_n == 0 || num_mini <= 0) {
        return;
    }
    int64_t mini_sz = block_sz / num_mini;
    int64_t prev = zigzag_dec(uleb_read(buf, &pos));
    vec_push(out, prev);
    IntVec tmp;
    vec_init(&tmp, mini_sz);
    while (out->len < total_n && pos < buf->len) {
        int64_t min_d = zigzag_dec(uleb_read(buf, &pos));
        int64_t bws[DELTA_MINIS];
        for (int64_t m = 0; m < num_mini; m++) {
            bws[m] = pos < buf->len ? buf->data[pos++] : 0;
        }
        for (int64_t m = 0; m < num_mini; m++) {
            tmp.len = 0;
            unpack_lsb(buf, &pos, mini_sz, bws[m], mini_sz, &tmp);
            for (int64_t j = 0; j < tmp.len && out->len < total_n; j++) {
                prev += min_d + tmp.data[j];
                vec_push(out, prev);
            }
        }
    }
    vec_free(&tmp);
}

static int64_t count_mm(const IntVec *a, const IntVec *b) {
    if (a->len != b->len) {
        return 1;
    }
    int64_t mm = 0;
    for (int64_t i = 0; i < a->len; i++) {
        if (a->data[i] != b->data[i]) {
            mm++;
        }
    }
    return mm;
}

typedef struct {
    int64_t matched;
    int64_t sum_metric;
    uint64_t agg_hash;
} ScanRes;

static ScanRes vec_filter_agg(const IntVec *dict_vals, const IntVec *codes, const IntVec *def_lvl,
                              const IntVec *ts, const IntVec *metric, int64_t rg) {
    int64_t dlen = dict_vals->len;
    int64_t dict_pred[DICT_HT];
    int64_t agg_cnt[DICT_HT];
    int64_t agg_sum[DICT_HT];
    int64_t agg_min[DICT_HT];
    int64_t agg_max[DICT_HT];
    for (int64_t d = 0; d < dlen; d++) {
        dict_pred[d] = (dict_vals->data[d] % 3 != 0) ? 1 : 0;
        agg_cnt[d] = 0;
        agg_sum[d] = 0;
        agg_min[d] = 1000000000LL;
        agg_max[d] = -1000000000LL;
    }

    int64_t ts_base = 1700000000LL + rg * 1000000LL;
    int64_t ts_lo = ts_base + 200000LL;
    int64_t ts_hi = ts_base + 1800000LL;
    int64_t val_thr = 1500;
    int64_t sel[VEC_BATCH];
    int64_t matched = 0;
    int64_t total_sum = 0;
    uint64_t sel_h = FNV_INIT;

    for (int64_t base = 0; base < codes->len; base += VEC_BATCH) {
        int64_t blen = codes->len - base;
        if (blen > VEC_BATCH) {
            blen = VEC_BATCH;
        }
        int64_t sn = 0;
        for (int64_t k = 0; k < blen; k++) {
            int64_t r = base + k;
            int64_t c = codes->data[r];
            if (def_lvl->data[r] == 1 && c >= 0 && c < dlen && dict_pred[c] == 1) {
                sel[sn++] = r;
            }
        }
        int64_t sn2 = 0;
        for (int64_t k = 0; k < sn; k++) {
            int64_t r = sel[k];
            int64_t t = ts->data[r];
            int64_t v = metric->data[r];
            if (t >= ts_lo && t <= ts_hi && v >= val_thr) {
                sel[sn2++] = r;
            }
        }
        for (int64_t k = 0; k < sn2; k++) {
            int64_t r = sel[k];
            int64_t c = codes->data[r];
            int64_t v = metric->data[r];
            agg_cnt[c]++;
            agg_sum[c] += v;
            if (v < agg_min[c]) {
                agg_min[c] = v;
            }
            if (v > agg_max[c]) {
                agg_max[c] = v;
            }
            matched++;
            total_sum += v;
            sel_h = fnv1a_step(sel_h, (r ^ v) & 255);
        }
    }

    uint64_t ah = sel_h;
    for (int64_t d = 0; d < dlen; d++) {
        ah = fnv1a_step(ah, agg_cnt[d] & 255);
        ah = fnv1a_step(ah, (agg_cnt[d] >> 8) & 255);
        ah = fnv1a_step(ah, agg_sum[d] & 255);
        ah = fnv1a_step(ah, (agg_sum[d] >> 8) & 255);
        if (agg_cnt[d] > 0) {
            ah = fnv1a_step(ah, agg_min[d] & 255);
            ah = fnv1a_step(ah, agg_max[d] & 255);
        }
    }
    ScanRes res = {matched, total_sum, ah};
    return res;
}

int main(int argc, char **argv) {
    int64_t scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int64_t tot_rows = 0;
    int64_t tot_rle_bytes = 0;
    int64_t tot_def_bytes = 0;
    int64_t tot_ts_bytes = 0;
    int64_t tot_mv_bytes = 0;
    int64_t tot_mm = 0;
    int64_t tot_matched = 0;
    int64_t tot_sum = 0;
    uint64_t h_orig = FNV_INIT;
    uint64_t h_comp = FNV_INIT;
    uint64_t h_dec = FNV_INIT;
    uint64_t h_agg = FNV_INIT;

    for (int64_t rg = 0; rg < scale; rg++) {
        IntVec region, def_lvl, ts, metric;
        vec_init(&region, ROWS_PER_RG);
        vec_init(&def_lvl, ROWS_PER_RG);
        vec_init(&ts, ROWS_PER_RG);
        vec_init(&metric, ROWS_PER_RG);
        gen_row_group(ROWS_PER_RG, rg, &region, &def_lvl, &ts, &metric);

        IntVec dict_vals, codes;
        vec_init(&dict_vals, 64);
        vec_init(&codes, ROWS_PER_RG);
        dict_encode(&region, &dict_vals, &codes);
        int64_t dict_bw = bit_width(dict_vals.len > 1 ? dict_vals.len - 1 : 1);

        IntVec c_rle, c_def, c_ts, c_mv;
        vec_init(&c_rle, ROWS_PER_RG / 2);
        vec_init(&c_def, ROWS_PER_RG / 8);
        vec_init(&c_ts, ROWS_PER_RG);
        vec_init(&c_mv, ROWS_PER_RG);
        rle_bp_encode(&codes, dict_bw, &c_rle);
        rle_bp_encode(&def_lvl, 1, &c_def);
        delta_bp_encode(&ts, &c_ts);
        delta_bp_encode(&metric, &c_mv);

        IntVec d_codes, d_def, d_ts, d_mv, d_region;
        vec_init(&d_codes, ROWS_PER_RG);
        vec_init(&d_def, ROWS_PER_RG);
        vec_init(&d_ts, ROWS_PER_RG);
        vec_init(&d_mv, ROWS_PER_RG);
        vec_init(&d_region, ROWS_PER_RG);
        rle_bp_decode(&c_rle, dict_bw, ROWS_PER_RG, &d_codes);
        rle_bp_decode(&c_def, 1, ROWS_PER_RG, &d_def);
        delta_bp_decode(&c_ts, &d_ts);
        delta_bp_decode(&c_mv, &d_mv);
        for (int64_t i = 0; i < d_codes.len; i++) {
            int64_t c = d_codes.data[i];
            vec_push(&d_region, (c >= 0 && c < dict_vals.len) ? dict_vals.data[c] : 0);
        }

        int64_t mm = count_mm(&region, &d_region) + count_mm(&def_lvl, &d_def) +
                     count_mm(&ts, &d_ts) + count_mm(&metric, &d_mv);
        ScanRes sr = vec_filter_agg(&dict_vals, &d_codes, &d_def, &d_ts, &d_mv, rg);

        tot_rows += ROWS_PER_RG;
        tot_rle_bytes += c_rle.len;
        tot_def_bytes += c_def.len;
        tot_ts_bytes += c_ts.len;
        tot_mv_bytes += c_mv.len;
        tot_mm += mm;
        tot_matched += sr.matched;
        tot_sum += sr.sum_metric;

        h_orig = fnv1a_i64_vec(fnv1a_i64_vec(fnv1a_vec(fnv1a_i64_vec(h_orig, &region), &def_lvl),
                                             &ts),
                               &metric);
        h_comp = fnv1a_vec(fnv1a_vec(fnv1a_vec(fnv1a_vec(h_comp, &c_rle), &c_def), &c_ts), &c_mv);
        h_dec = fnv1a_i64_vec(fnv1a_i64_vec(fnv1a_vec(fnv1a_i64_vec(h_dec, &d_region), &d_def),
                                            &d_ts),
                              &d_mv);
        h_agg = fnv1a_step(fnv1a_step(fnv1a_step(fnv1a_step(h_agg, (int64_t)(sr.agg_hash & 255)),
                                                 (int64_t)((sr.agg_hash >> 8) & 255)),
                                      (int64_t)((sr.agg_hash >> 16) & 255)),
                           (int64_t)((sr.agg_hash >> 24) & 255));

        vec_free(&region);
        vec_free(&def_lvl);
        vec_free(&ts);
        vec_free(&metric);
        vec_free(&dict_vals);
        vec_free(&codes);
        vec_free(&c_rle);
        vec_free(&c_def);
        vec_free(&c_ts);
        vec_free(&c_mv);
        vec_free(&d_codes);
        vec_free(&d_def);
        vec_free(&d_ts);
        vec_free(&d_mv);
        vec_free(&d_region);
    }

    int64_t raw_bytes = tot_rows * 25;
    int64_t comp_bytes = tot_rle_bytes + tot_def_bytes + tot_ts_bytes + tot_mv_bytes;
    printf("parquet_rle_columnar scale=%lld rgs=%lld rows=%lld raw_bytes=%lld comp_bytes=%lld\n",
           (long long)scale, (long long)scale, (long long)tot_rows, (long long)raw_bytes,
           (long long)comp_bytes);
    printf("pages rle_dict=%lld def_rle=%lld ts_delta=%lld val_delta=%lld\n",
           (long long)tot_rle_bytes, (long long)tot_def_bytes, (long long)tot_ts_bytes,
           (long long)tot_mv_bytes);
    printf("scan matched=%lld sum_metric=%lld h_agg=%08llx\n", (long long)tot_matched,
           (long long)tot_sum, (unsigned long long)h_agg);
    printf("verify mismatches=%lld h_orig=%08llx h_comp=%08llx h_dec=%08llx\n", (long long)tot_mm,
           (unsigned long long)h_orig, (unsigned long long)h_comp, (unsigned long long)h_dec);
    return (tot_mm == 0 && h_orig == h_dec) ? 0 : 1;
}
