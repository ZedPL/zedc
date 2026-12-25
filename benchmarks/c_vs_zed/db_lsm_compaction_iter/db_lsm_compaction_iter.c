#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BLOCK_KEYS = 16,
    SST_MAX_KEYS = 256,
    FLUSH_KEYS = 256,
    BF_WORDS = 32,
    MAX_STREAMS = 128
};

static const int64_t M32 = 4294967295LL;
static const int64_t M24 = 16777215LL;
static const int64_t FNV_HI0 = 3421674724LL;
static const int64_t FNV_LO0 = 2216829733LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int64_t *data;
    int64_t len;
    int64_t cap;
} Vec;

typedef struct {
    Vec meta;   /* stride 6: blk_off, blk_cnt, key_cnt, min_k, max_k, bf_off */
    Vec bidx;   /* stride 3: first_k, data_off, cnt */
    Vec bdata;  /* encoded blocks: [cnt, first_k, crc, (dk<<1)|del, (seq<<24)|val, ...] */
    Vec bf;     /* 32 words per SSTable */
    int64_t nsst;
} Level;

typedef struct {
    int64_t st[MAX_STREAMS * 7];
    int64_t dec[MAX_STREAMS * BLOCK_KEYS * 4];
    int64_t heap[MAX_STREAMS];
    int64_t k;
    int64_t hlen;
    int64_t blk_dec;
    int64_t bytes_rd;
    int64_t crc_err;
} MergeIter;

typedef struct {
    Level lvls[3];
    int64_t *ora_val;
    int64_t *ora_st;
    int64_t key_space;
    int64_t seq;
    int64_t rng;
    int64_t c01;
    int64_t c12;
    int64_t bytes_comp;
    int64_t blk_dec;
    int64_t vers_drop;
    int64_t tombs_drop;
    int64_t crc_err;
} LsmDb;

static void vec_init(Vec *v, int64_t cap) {
    v->len = 0;
    v->cap = cap > 16 ? cap : 16;
    v->data = (int64_t *)calloc((size_t)v->cap, sizeof(int64_t));
    if (!v->data) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
}

static void vec_free(Vec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void vec_push(Vec *v, int64_t x) {
    if (v->len >= v->cap) {
        v->cap *= 2;
        v->data = (int64_t *)realloc(v->data, (size_t)v->cap * sizeof(int64_t));
        if (!v->data) {
            fprintf(stderr, "oom\n");
            exit(1);
        }
    }
    v->data[v->len++] = x;
}

static void lvl_init(Level *l) {
    vec_init(&l->meta, 64);
    vec_init(&l->bidx, 256);
    vec_init(&l->bdata, 2048);
    vec_init(&l->bf, 256);
    l->nsst = 0;
}

static void lvl_free(Level *l) {
    vec_free(&l->meta);
    vec_free(&l->bidx);
    vec_free(&l->bdata);
    vec_free(&l->bf);
    l->nsst = 0;
}

static int64_t lcg(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static U64 fnv_u32(U64 h, int64_t v) {
    for (int k = 0; k < 4; k++) {
        int64_t b = (v >> (k * 8)) & 255LL;
        int64_t x = h.lo ^ b;
        int64_t p = x * 435LL;
        h.hi = (h.hi * 435LL + (p >> 32) + ((x & 16777215LL) * 256LL)) & M32;
        h.lo = p & M32;
    }
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    return fnv_u32(fnv_u32(h, v & M32), (v >> 32) & M32);
}

static int64_t hash32(int64_t x) {
    int64_t h0 = x & M32;
    int64_t h1 = ((h0 ^ (h0 >> 16)) * 1597334677LL) & M32;
    int64_t h2 = ((h1 ^ (h1 >> 13)) * 1103515245LL) & M32;
    return h2 ^ (h2 >> 16);
}

static void bf_hashes(int64_t key, int64_t *h1, int64_t *h2) {
    int64_t a = hash32(key ^ 135792468LL);
    int64_t b = hash32((key * 2654435761LL) & M32) | 1LL;
    *h1 = a;
    *h2 = b;
}

static int bf_check(const Level *l, int64_t bf_off, int64_t key) {
    int64_t h1, h2;
    bf_hashes(key, &h1, &h2);
    for (int p = 0; p < 4; p++) {
        int64_t bit = (h1 + p * h2 + p * p * 17) & 1023LL;
        int64_t w = bf_off + (bit >> 5);
        if ((l->bf.data[w] & (1LL << (bit & 31LL))) == 0) return 0;
    }
    return 1;
}

static int64_t append_sst(Level *dst, const int64_t *ent, int64_t n) {
    if (n <= 0) return 0;
    int64_t blk_off = dst->bidx.len / 3;
    int64_t bf_off = dst->bf.len;
    int64_t words_wr = 0;
    int64_t bwords[BF_WORDS];
    memset(bwords, 0, sizeof(bwords));
    for (int64_t i = 0; i < n; i++) {
        int64_t h1, h2;
        bf_hashes(ent[i * 4], &h1, &h2);
        for (int p = 0; p < 4; p++) {
            int64_t bit = (h1 + p * h2 + p * p * 17) & 1023LL;
            bwords[bit >> 5] |= (1LL << (bit & 31LL));
        }
    }
    for (int p = 0; p < BF_WORDS; p++) vec_push(&dst->bf, bwords[p]);

    int64_t pos = 0;
    int64_t blk_cnt = 0;
    while (pos < n) {
        int64_t cnt = n - pos;
        if (cnt > BLOCK_KEYS) cnt = BLOCK_KEYS;
        int64_t fk = ent[pos * 4];
        int64_t doff = dst->bdata.len;
        int64_t crc = 2166136261LL;
        int64_t prev_k = fk;
        for (int64_t j = 0; j < cnt; j++) {
            int64_t b = (pos + j) * 4;
            int64_t k = ent[b], v = ent[b + 1], sq = ent[b + 2], dl = ent[b + 3];
            int64_t kd = ((k - prev_k) << 1) | dl;
            int64_t vs = (sq << 24) | (v & M24);
            crc = ((crc ^ kd) * 16777619LL) & M32;
            crc = ((crc ^ (vs & M32)) * 16777619LL) & M32;
            prev_k = k;
        }
        vec_push(&dst->bdata, cnt);
        vec_push(&dst->bdata, fk);
        vec_push(&dst->bdata, crc);
        prev_k = fk;
        for (int64_t j = 0; j < cnt; j++) {
            int64_t b = (pos + j) * 4;
            int64_t k = ent[b], v = ent[b + 1], sq = ent[b + 2], dl = ent[b + 3];
            vec_push(&dst->bdata, ((k - prev_k) << 1) | dl);
            vec_push(&dst->bdata, (sq << 24) | (v & M24));
            prev_k = k;
        }
        vec_push(&dst->bidx, fk);
        vec_push(&dst->bidx, doff);
        vec_push(&dst->bidx, cnt);
        words_wr += 3 + 2 * cnt;
        blk_cnt++;
        pos += cnt;
    }
    vec_push(&dst->meta, blk_off);
    vec_push(&dst->meta, blk_cnt);
    vec_push(&dst->meta, n);
    vec_push(&dst->meta, ent[0]);
    vec_push(&dst->meta, ent[(n - 1) * 4]);
    vec_push(&dst->meta, bf_off);
    dst->nsst++;
    return words_wr * 8;
}

static void copy_sst(Level *dst, const Level *src, int64_t si) {
    int64_t mb = si * 6;
    int64_t s_boff = src->meta.data[mb];
    int64_t s_bcnt = src->meta.data[mb + 1];
    int64_t s_kcnt = src->meta.data[mb + 2];
    int64_t s_mink = src->meta.data[mb + 3];
    int64_t s_maxk = src->meta.data[mb + 4];
    int64_t s_bfo = src->meta.data[mb + 5];
    int64_t d_boff = dst->bidx.len / 3;
    int64_t d_bfo = dst->bf.len;
    for (int64_t p = 0; p < BF_WORDS; p++) vec_push(&dst->bf, src->bf.data[s_bfo + p]);
    for (int64_t b = 0; b < s_bcnt; b++) {
        int64_t ib = (s_boff + b) * 3;
        int64_t fk = src->bidx.data[ib];
        int64_t s_doff = src->bidx.data[ib + 1];
        int64_t cnt = src->bidx.data[ib + 2];
        int64_t d_doff = dst->bdata.len;
        int64_t wcnt = 3 + 2 * cnt;
        for (int64_t w = 0; w < wcnt; w++) vec_push(&dst->bdata, src->bdata.data[s_doff + w]);
        vec_push(&dst->bidx, fk);
        vec_push(&dst->bidx, d_doff);
        vec_push(&dst->bidx, cnt);
    }
    vec_push(&dst->meta, d_boff);
    vec_push(&dst->meta, s_bcnt);
    vec_push(&dst->meta, s_kcnt);
    vec_push(&dst->meta, s_mink);
    vec_push(&dst->meta, s_maxk);
    vec_push(&dst->meta, d_bfo);
    dst->nsst++;
}

static int64_t decode_block(const Level *l, int64_t doff, int64_t *out, int64_t *crc_err,
                            int64_t *bytes_rd) {
    int64_t cnt = l->bdata.data[doff];
    int64_t fk = l->bdata.data[doff + 1];
    int64_t exp_crc = l->bdata.data[doff + 2];
    int64_t crc = 2166136261LL;
    int64_t prev_k = fk;
    for (int64_t j = 0; j < cnt; j++) {
        int64_t kd = l->bdata.data[doff + 3 + 2 * j];
        int64_t vs = l->bdata.data[doff + 4 + 2 * j];
        crc = ((crc ^ kd) * 16777619LL) & M32;
        crc = ((crc ^ (vs & M32)) * 16777619LL) & M32;
        int64_t k = prev_k + (kd >> 1);
        int64_t dl = kd & 1LL;
        int64_t v = vs & M24;
        int64_t sq = vs >> 24;
        out[j * 4] = k;
        out[j * 4 + 1] = v;
        out[j * 4 + 2] = sq;
        out[j * 4 + 3] = dl;
        prev_k = k;
    }
    if (crc != exp_crc) (*crc_err)++;
    *bytes_rd += (3 + 2 * cnt) * 8;
    return cnt;
}

static int64_t find_block(const Level *l, int64_t blk_off, int64_t blk_cnt, int64_t key) {
    int64_t lo = 0, hi = blk_cnt - 1, ans = 0;
    while (lo <= hi) {
        int64_t mid = (lo + hi) >> 1;
        if (l->bidx.data[(blk_off + mid) * 3] <= key) {
            ans = mid;
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    return ans;
}

static int iter_less(const MergeIter *it, int64_t sa, int64_t sb) {
    int64_t pa = it->st[sa * 7 + 4];
    int64_t pb = it->st[sb * 7 + 4];
    int64_t ba = (sa * BLOCK_KEYS + pa) * 4;
    int64_t bb = (sb * BLOCK_KEYS + pb) * 4;
    int64_t ka = it->dec[ba], kb = it->dec[bb];
    if (ka != kb) return ka < kb;
    return it->dec[ba + 2] > it->dec[bb + 2];
}

static void heap_sift_up(MergeIter *it, int64_t idx) {
    while (idx > 0) {
        int64_t par = (idx - 1) >> 1;
        if (iter_less(it, it->heap[idx], it->heap[par])) {
            int64_t tmp = it->heap[idx];
            it->heap[idx] = it->heap[par];
            it->heap[par] = tmp;
            idx = par;
        } else {
            break;
        }
    }
}

static void heap_sift_down(MergeIter *it, int64_t idx) {
    while (1) {
        int64_t l = idx * 2 + 1;
        int64_t r = l + 1;
        int64_t best = idx;
        if (l < it->hlen && iter_less(it, it->heap[l], it->heap[best])) best = l;
        if (r < it->hlen && iter_less(it, it->heap[r], it->heap[best])) best = r;
        if (best == idx) break;
        int64_t tmp = it->heap[idx];
        it->heap[idx] = it->heap[best];
        it->heap[best] = tmp;
        idx = best;
    }
}

static void iter_add_stream(MergeIter *it, const Level lvls[3], int64_t lid, int64_t si,
                            int64_t start_key, int seek) {
    const Level *l = &lvls[lid];
    int64_t mb = si * 6;
    int64_t boff = l->meta.data[mb];
    int64_t bcnt = l->meta.data[mb + 1];
    if (bcnt <= 0 || it->k >= MAX_STREAMS) return;
    int64_t s = it->k;
    int64_t b_rel = seek ? find_block(l, boff, bcnt, start_key) : 0;
    int64_t cur_blk = boff + b_rel;
    int64_t doff = l->bidx.data[cur_blk * 3 + 1];
    int64_t cnt = decode_block(l, doff, &it->dec[s * BLOCK_KEYS * 4], &it->crc_err, &it->bytes_rd);
    it->blk_dec++;
    int64_t pos = 0;
    if (seek) {
        while (pos < cnt && it->dec[(s * BLOCK_KEYS + pos) * 4] < start_key) pos++;
        if (pos >= cnt && cur_blk + 1 < boff + bcnt) {
            cur_blk++;
            doff = l->bidx.data[cur_blk * 3 + 1];
            cnt = decode_block(l, doff, &it->dec[s * BLOCK_KEYS * 4], &it->crc_err, &it->bytes_rd);
            it->blk_dec++;
            pos = 0;
        }
    }
    if (pos >= cnt) return;
    it->st[s * 7] = lid;
    it->st[s * 7 + 1] = si;
    it->st[s * 7 + 2] = cur_blk;
    it->st[s * 7 + 3] = boff + bcnt;
    it->st[s * 7 + 4] = pos;
    it->st[s * 7 + 5] = cnt;
    it->st[s * 7 + 6] = 1;
    it->heap[it->hlen] = s;
    it->hlen++;
    heap_sift_up(it, it->hlen - 1);
    it->k++;
}

static void iter_advance_top(MergeIter *it, const Level lvls[3]) {
    int64_t s = it->heap[0];
    int64_t sb = s * 7;
    int64_t pos = it->st[sb + 4] + 1;
    int64_t cnt = it->st[sb + 5];
    if (pos < cnt) {
        it->st[sb + 4] = pos;
        heap_sift_down(it, 0);
        return;
    }
    int64_t cur_blk = it->st[sb + 2] + 1;
    int64_t blk_end = it->st[sb + 3];
    if (cur_blk < blk_end) {
        const Level *l = &lvls[it->st[sb]];
        int64_t doff = l->bidx.data[cur_blk * 3 + 1];
        int64_t ncnt = decode_block(l, doff, &it->dec[s * BLOCK_KEYS * 4], &it->crc_err,
                                    &it->bytes_rd);
        it->blk_dec++;
        it->st[sb + 2] = cur_blk;
        it->st[sb + 4] = 0;
        it->st[sb + 5] = ncnt;
        heap_sift_down(it, 0);
    } else {
        it->hlen--;
        if (it->hlen > 0) {
            it->heap[0] = it->heap[it->hlen];
            heap_sift_down(it, 0);
        }
    }
}

static void compact_levels(LsmDb *db, int64_t src_id, int64_t dst_id, int64_t max_src) {
    const Level *src = &db->lvls[src_id];
    const Level *dst = &db->lvls[dst_id];
    int64_t take = src->nsst < max_src ? src->nsst : max_src;
    if (take <= 0) return;

    int64_t sel_min = src->meta.data[3];
    int64_t sel_max = src->meta.data[4];
    for (int64_t i = 1; i < take; i++) {
        int64_t mn = src->meta.data[i * 6 + 3];
        int64_t mx = src->meta.data[i * 6 + 4];
        if (mn < sel_min) sel_min = mn;
        if (mx > sel_max) sel_max = mx;
    }

    MergeIter it;
    it.k = 0;
    it.hlen = 0;
    it.blk_dec = 0;
    it.bytes_rd = 0;
    it.crc_err = 0;
    for (int64_t i = 0; i < take; i++) iter_add_stream(&it, db->lvls, src_id, i, 0, 0);

    Level new_dst;
    lvl_init(&new_dst);
    int64_t dst_after_start = dst->nsst;
    for (int64_t i = 0; i < dst->nsst; i++) {
        int64_t mn = dst->meta.data[i * 6 + 3];
        int64_t mx = dst->meta.data[i * 6 + 4];
        if (mx < sel_min) {
            copy_sst(&new_dst, dst, i);
        } else if (mn <= sel_max) {
            iter_add_stream(&it, db->lvls, dst_id, i, 0, 0);
        } else {
            if (dst_after_start == dst->nsst) dst_after_start = i;
        }
    }

    int is_bottom = (dst_id == 2);
    int64_t out_buf[SST_MAX_KEYS * 4];
    int64_t out_cnt = 0;
    int64_t last_k = -1;
    int64_t bytes_wr = 0;
    while (it.hlen > 0) {
        int64_t s = it.heap[0];
        int64_t pos = it.st[s * 7 + 4];
        int64_t b = (s * BLOCK_KEYS + pos) * 4;
        int64_t k = it.dec[b], v = it.dec[b + 1], sq = it.dec[b + 2], dl = it.dec[b + 3];
        if (k == last_k) {
            db->vers_drop++;
        } else {
            last_k = k;
            if (dl == 1 && is_bottom) {
                db->tombs_drop++;
            } else {
                out_buf[out_cnt * 4] = k;
                out_buf[out_cnt * 4 + 1] = v;
                out_buf[out_cnt * 4 + 2] = sq;
                out_buf[out_cnt * 4 + 3] = dl;
                out_cnt++;
                if (out_cnt == SST_MAX_KEYS) {
                    bytes_wr += append_sst(&new_dst, out_buf, out_cnt);
                    out_cnt = 0;
                }
            }
        }
        iter_advance_top(&it, db->lvls);
    }
    if (out_cnt > 0) bytes_wr += append_sst(&new_dst, out_buf, out_cnt);
    for (int64_t i = dst_after_start; i < dst->nsst; i++) {
        int64_t mn = dst->meta.data[i * 6 + 3];
        if (mn > sel_max) copy_sst(&new_dst, dst, i);
    }

    Level new_src;
    lvl_init(&new_src);
    for (int64_t i = take; i < src->nsst; i++) copy_sst(&new_src, src, i);

    lvl_free(&db->lvls[src_id]);
    lvl_free(&db->lvls[dst_id]);
    db->lvls[src_id] = new_src;
    db->lvls[dst_id] = new_dst;
    db->blk_dec += it.blk_dec;
    db->bytes_comp += it.bytes_rd + bytes_wr;
    db->crc_err += it.crc_err;
    if (src_id == 0) db->c01++;
    else db->c12++;
}

static int point_query(LsmDb *db, int64_t qk, int64_t *out_val, int64_t *b_rej, int64_t *b_fp) {
    int64_t dec[BLOCK_KEYS * 4];
    int64_t dummy_rd = 0;
    for (int lid = 0; lid < 3; lid++) {
        const Level *l = &db->lvls[lid];
        int64_t i0 = (lid == 0) ? (l->nsst - 1) : 0;
        int64_t di = (lid == 0) ? -1 : 1;
        for (int64_t step = 0; step < l->nsst; step++) {
            int64_t si = i0 + step * di;
            int64_t mb = si * 6;
            if (qk < l->meta.data[mb + 3] || qk > l->meta.data[mb + 4]) continue;
            if (!bf_check(l, l->meta.data[mb + 5], qk)) {
                (*b_rej)++;
                continue;
            }
            int64_t boff = l->meta.data[mb];
            int64_t bcnt = l->meta.data[mb + 1];
            int64_t bi = boff + find_block(l, boff, bcnt, qk);
            int64_t doff = l->bidx.data[bi * 3 + 1];
            int64_t cnt = decode_block(l, doff, dec, &db->crc_err, &dummy_rd);
            db->blk_dec++;
            for (int64_t j = 0; j < cnt; j++) {
                if (dec[j * 4] == qk) {
                    if (dec[j * 4 + 3] == 1) return 0;
                    *out_val = dec[j * 4 + 1];
                    return 1;
                }
            }
            (*b_fp)++;
        }
    }
    return 0;
}

static void range_query(LsmDb *db, int64_t lo, int64_t hi, int64_t *r_keys, int64_t *r_sum,
                        int64_t *v_err, U64 *h) {
    MergeIter it;
    it.k = 0;
    it.hlen = 0;
    it.blk_dec = 0;
    it.bytes_rd = 0;
    it.crc_err = 0;
    for (int lid = 0; lid < 3; lid++) {
        const Level *l = &db->lvls[lid];
        for (int64_t si = 0; si < l->nsst; si++) {
            int64_t mb = si * 6;
            if (l->meta.data[mb + 4] < lo || l->meta.data[mb + 3] > hi) continue;
            iter_add_stream(&it, db->lvls, lid, si, lo, 1);
        }
    }
    int64_t last_k = -1;
    int64_t got_cnt = 0;
    int64_t got_sum = 0;
    while (it.hlen > 0) {
        int64_t s = it.heap[0];
        int64_t pos = it.st[s * 7 + 4];
        int64_t b = (s * BLOCK_KEYS + pos) * 4;
        int64_t k = it.dec[b], v = it.dec[b + 1], dl = it.dec[b + 3];
        if (k > hi) break;
        if (k != last_k) {
            last_k = k;
            if (dl == 0) {
                got_cnt++;
                got_sum += v;
                *h = fnv_i64(fnv_i64(*h, k), v);
                if (db->ora_st[k] != 1 || db->ora_val[k] != v) (*v_err)++;
            }
        }
        iter_advance_top(&it, db->lvls);
    }
    int64_t exp_cnt = 0;
    for (int64_t k = lo; k <= hi; k++) {
        if (db->ora_st[k] == 1) exp_cnt++;
    }
    if (got_cnt != exp_cnt) (*v_err)++;
    db->blk_dec += it.blk_dec;
    db->crc_err += it.crc_err;
    *r_keys += got_cnt;
    *r_sum += got_sum;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 1000000) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    LsmDb db;
    memset(&db, 0, sizeof(db));
    for (int i = 0; i < 3; i++) lvl_init(&db.lvls[i]);
    db.key_space = 4096 * scale;
    db.rng = 135792468LL;
    db.ora_val = (int64_t *)calloc((size_t)db.key_space, sizeof(int64_t));
    db.ora_st = (int64_t *)calloc((size_t)db.key_space, sizeof(int64_t));

    int64_t num_flushes = 12 * scale + 2;
    int64_t stride = db.key_space / 384;
    if (stride < 2) stride = 2;
    int64_t ent[FLUSH_KEYS * 4];

    for (int64_t f = 0; f < num_flushes; f++) {
        db.rng = lcg(db.rng);
        int64_t k = db.rng % (db.key_space / 4);
        int64_t cnt = 0;
        for (int64_t j = 0; j < FLUSH_KEYS; j++) {
            db.rng = lcg(db.rng);
            if (j > 0) k += 1 + (db.rng % stride);
            if (k >= db.key_space) break;
            db.seq++;
            db.rng = lcg(db.rng);
            int64_t dl = (db.rng % 7 == 0) ? 1 : 0;
            db.rng = lcg(db.rng);
            int64_t v = dl ? 0 : (db.rng & M24);
            ent[cnt * 4] = k;
            ent[cnt * 4 + 1] = v;
            ent[cnt * 4 + 2] = db.seq;
            ent[cnt * 4 + 3] = dl;
            cnt++;
            db.ora_st[k] = dl ? 2 : 1;
            db.ora_val[k] = v;
        }
        append_sst(&db.lvls[0], ent, cnt);
        if (db.lvls[0].nsst >= 4) compact_levels(&db, 0, 1, 4);
        if (db.lvls[1].nsst >= 4) compact_levels(&db, 1, 2, 2);
    }

    int64_t surv = 0;
    for (int lid = 0; lid < 3; lid++) {
        for (int64_t si = 0; si < db.lvls[lid].nsst; si++) surv += db.lvls[lid].meta.data[si * 6 + 2];
    }

    U64 h = {FNV_HI0, FNV_LO0};
    int64_t p_hits = 0, p_miss = 0, b_rej = 0, b_fp = 0, v_err = 0;
    int64_t num_pq = 512 * scale;
    for (int64_t q = 0; q < num_pq; q++) {
        db.rng = lcg(db.rng);
        int64_t qk = db.rng % db.key_space;
        int64_t val = 0;
        int found = point_query(&db, qk, &val, &b_rej, &b_fp);
        if (found) p_hits++;
        else p_miss++;
        int exp_f = (db.ora_st[qk] == 1) ? 1 : 0;
        int64_t exp_v = exp_f ? db.ora_val[qk] : 0;
        if (found != exp_f || (found && val != exp_v)) v_err++;
        h = fnv_i64(fnv_i64(fnv_i64(h, qk), found), val);
    }

    int64_t r_keys = 0, r_sum = 0;
    int64_t num_rq = 32 * scale;
    for (int64_t q = 0; q < num_rq; q++) {
        db.rng = lcg(db.rng);
        int64_t lo = db.rng % (db.key_space - 128);
        range_query(&db, lo, lo + 127, &r_keys, &r_sum, &v_err, &h);
    }

    h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(h, surv), db.bytes_comp), db.blk_dec), db.vers_drop);
    h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(h, db.tombs_drop), p_hits), r_keys), r_sum);

    printf("db_lsm_compaction_iter scale=%lld flushes=%lld key_space=%lld block_keys=%d sst_max_keys=%d\n",
           (long long)scale, (long long)num_flushes, (long long)db.key_space, BLOCK_KEYS, SST_MAX_KEYS);
    printf("compaction l0_l1=%lld l1_l2=%lld surviving_keys=%lld bytes_compacted=%lld "
           "blocks_decoded=%lld vers_dropped=%lld tombs_dropped=%lld crc_err=%lld\n",
           (long long)db.c01, (long long)db.c12, (long long)surv, (long long)db.bytes_comp,
           (long long)db.blk_dec, (long long)db.vers_drop, (long long)db.tombs_drop,
           (long long)db.crc_err);
    printf("verify point_hits=%lld point_misses=%lld bloom_reject=%lld bloom_fp=%lld "
           "range_keys=%lld range_sum=%lld verify_err=%lld fnv64=%08llx%08llx\n",
           (long long)p_hits, (long long)p_miss, (long long)b_rej, (long long)b_fp,
           (long long)r_keys, (long long)r_sum, (long long)v_err,
           (unsigned long long)h.hi, (unsigned long long)h.lo);

    for (int i = 0; i < 3; i++) lvl_free(&db.lvls[i]);
    free(db.ora_val);
    free(db.ora_st);
    return 0;
}
