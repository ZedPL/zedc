/* Deterministic Multi-Level LSM-Tree Storage Engine Benchmark (C99).
 *
 * Skiplist memtable + partitioned 4x256-bit Bloom filters + 3-level (L0/L1/L2)
 * k-way leveled SSTable merge compaction + point/range lookup oracle verification.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    ENTRY_W = 4,
    SL_MAX_LVL = 6,
    MEM_CAP = 64,
    L0_CAP = 4,
    L1_RUN_CAP = 96,
    L1_TRIGGER = 4,
    L1_CAP = 6,
    L2_RUN_CAP = 192,
    L2_CAP = 10,
    BF_PARTS = 4,
    BF_PART_WORDS = 8,
    BF_WORDS = 32,
    KEY_SPACE = 1536,
    QUERY_SPACE = 2048,
    OPS_PER_ROUND = 4800
};

static const uint64_t FNV_INIT = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 255U);
        h *= FNV_PRIME;
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & 0xffffffffULL));
    return fnv_u32(h, (uint32_t)((u >> 32) & 0xffffffffULL));
}

static int64_t lcg_next(int64_t s) {
    return ((s * 1103515245LL) + 12345LL) & 2147483647LL;
}

static void bf_hashes(int64_t key, uint32_t *h1, uint32_t *h2) {
    uint64_t h = fnv_i64(FNV_INIT, key);
    h = fnv_u32(h, (uint32_t)((uint64_t)key ^ 1597334677ULL));
    *h1 = (uint32_t)(h & 0xffffffffULL);
    *h2 = (uint32_t)((h >> 32) & 0xffffffffULL) | 1U;
}

static void bf_insert(uint32_t *bf, int64_t key) {
    uint32_t h1 = 0, h2 = 0;
    bf_hashes(key, &h1, &h2);
    for (uint32_t p = 0; p < BF_PARTS; p++) {
        uint32_t bit = (h1 + p * h2 + p * p * 17U) & 255U;
        bf[p * BF_PART_WORDS + (bit >> 5)] |= (1U << (bit & 31U));
    }
}

static int bf_may_contain(const uint32_t *bf, int64_t key) {
    uint32_t h1 = 0, h2 = 0;
    bf_hashes(key, &h1, &h2);
    for (uint32_t p = 0; p < BF_PARTS; p++) {
        uint32_t bit = (h1 + p * h2 + p * p * 17U) & 255U;
        if ((bf[p * BF_PART_WORDS + (bit >> 5)] & (1U << (bit & 31U))) == 0U) {
            return 0;
        }
    }
    return 1;
}

typedef struct {
    int64_t key[MEM_CAP + 1];
    int64_t val[MEM_CAP + 1];
    int64_t seq[MEM_CAP + 1];
    int64_t del[MEM_CAP + 1];
    int nxt[(MEM_CAP + 1) * SL_MAX_LVL];
    int cnt;
    int lvl;
    int64_t rng;
} SkipList;

typedef struct {
    int64_t *data;
    int off[16];
    int len[16];
    int64_t kmin[16];
    int64_t kmax[16];
    uint32_t bf[16 * BF_WORDS];
    int cnt;
    int total_entries;
} SstLevel;

typedef struct {
    int64_t puts, dels, gets, hits, scans, scan_rows;
    int64_t flushes, comp_l0_l1, comp_l1_l2, tomb_gc;
    int64_t bf_skips, bf_fp, bf_tp, mismatches;
} Stats;

typedef struct {
    SkipList sl;
    SstLevel l0, l1, l2;
    int64_t seq;
    Stats st;
    int64_t l0_buf[L0_CAP * MEM_CAP * ENTRY_W];
    int64_t l1_buf[L1_CAP * L1_RUN_CAP * ENTRY_W];
    int64_t l2_buf[L2_CAP * L2_RUN_CAP * ENTRY_W];
    int64_t merge_buf[2048 * ENTRY_W];
    int64_t scan_buf[2048 * ENTRY_W];
} LsmDb;

static void sl_reset(SkipList *sl, int64_t rng0) {
    memset(sl->key, 0, sizeof(sl->key));
    memset(sl->val, 0, sizeof(sl->val));
    memset(sl->seq, 0, sizeof(sl->seq));
    memset(sl->del, 0, sizeof(sl->del));
    for (int i = 0; i < (MEM_CAP + 1) * SL_MAX_LVL; i++) sl->nxt[i] = -1;
    sl->cnt = 0;
    sl->lvl = 1;
    sl->rng = rng0;
}

static void db_init(LsmDb *db, int64_t rng0) {
    memset(db, 0, sizeof(*db));
    sl_reset(&db->sl, rng0);
    db->l0.data = db->l0_buf;
    db->l1.data = db->l1_buf;
    db->l2.data = db->l2_buf;
}

static int sl_get(const SkipList *sl, int64_t k, int64_t *out_val) {
    int cur = 0;
    for (int l = sl->lvl - 1; l >= 0; l--) {
        int nx = sl->nxt[cur * SL_MAX_LVL + l];
        while (nx >= 0 && sl->key[nx] < k) {
            cur = nx;
            nx = sl->nxt[cur * SL_MAX_LVL + l];
        }
    }
    int cand = sl->nxt[cur * SL_MAX_LVL];
    if (cand >= 0 && sl->key[cand] == k) {
        if (sl->del[cand] == 1) {
            *out_val = 0;
            return 2;
        }
        *out_val = sl->val[cand];
        return 1;
    }
    *out_val = 0;
    return 0;
}

static void sl_put(SkipList *sl, int64_t k, int64_t v, int64_t seq_id, int64_t is_del) {
    int upd[SL_MAX_LVL];
    int cur = 0;
    for (int l = SL_MAX_LVL - 1; l >= 0; l--) {
        int nx = sl->nxt[cur * SL_MAX_LVL + l];
        while (nx >= 0 && sl->key[nx] < k) {
            cur = nx;
            nx = sl->nxt[cur * SL_MAX_LVL + l];
        }
        upd[l] = cur;
    }
    int cand = sl->nxt[upd[0] * SL_MAX_LVL];
    if (cand >= 0 && sl->key[cand] == k) {
        sl->val[cand] = v;
        sl->seq[cand] = seq_id;
        sl->del[cand] = is_del;
        return;
    }
    int nid = sl->cnt + 1;
    int h = 1;
    int64_t r = lcg_next(sl->rng);
    while (h < SL_MAX_LVL && ((r >> 16) & 1) == 1) {
        h++;
        r = lcg_next(r);
    }
    sl->key[nid] = k;
    sl->val[nid] = v;
    sl->seq[nid] = seq_id;
    sl->del[nid] = is_del;
    for (int l = 0; l < h; l++) {
        int p = upd[l];
        sl->nxt[nid * SL_MAX_LVL + l] = sl->nxt[p * SL_MAX_LVL + l];
        sl->nxt[p * SL_MAX_LVL + l] = nid;
    }
    sl->cnt = nid;
    if (h > sl->lvl) sl->lvl = h;
    sl->rng = r;
}

static int sl_extract(const SkipList *sl, int64_t lo, int64_t hi, int64_t *out) {
    int n = 0;
    int cur = sl->nxt[0];
    while (cur >= 0) {
        int64_t k = sl->key[cur];
        if (k > hi) break;
        if (k >= lo) {
            out[n * ENTRY_W + 0] = k;
            out[n * ENTRY_W + 1] = sl->val[cur];
            out[n * ENTRY_W + 2] = sl->seq[cur];
            out[n * ENTRY_W + 3] = sl->del[cur];
            n++;
        }
        cur = sl->nxt[cur * SL_MAX_LVL];
    }
    return n;
}

static int sst_binsearch(const int64_t *data, int off_e, int n, int64_t k) {
    int lo = 0, hi = n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        int64_t mk = data[(off_e + mid) * ENTRY_W];
        if (mk == k) return off_e + mid;
        if (mk < k) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

static int level_get(const SstLevel *lv, int64_t k, int rev, int64_t *out_val, Stats *st) {
    for (int i = 0; i < lv->cnt; i++) {
        int r = rev ? (lv->cnt - 1 - i) : i;
        if (k < lv->kmin[r]) {
            if (!rev) break;
            continue;
        }
        if (k > lv->kmax[r]) continue;
        if (!bf_may_contain(&lv->bf[r * BF_WORDS], k)) {
            st->bf_skips++;
            continue;
        }
        int idx = sst_binsearch(lv->data, lv->off[r], lv->len[r], k);
        if (idx >= 0) {
            st->bf_tp++;
            if (lv->data[idx * ENTRY_W + 3] == 1) {
                *out_val = 0;
                return 2;
            }
            *out_val = lv->data[idx * ENTRY_W + 1];
            return 1;
        }
        st->bf_fp++;
    }
    *out_val = 0;
    return 0;
}

static void level_load_runs(SstLevel *lv, const int64_t *src, int n_entries, int run_cap) {
    lv->cnt = 0;
    lv->total_entries = n_entries;
    if (n_entries > 0) {
        memcpy(lv->data, src, (size_t)n_entries * ENTRY_W * sizeof(int64_t));
    }
    int pos = 0;
    while (pos < n_entries) {
        int r = lv->cnt;
        int take = n_entries - pos;
        if (take > run_cap) take = run_cap;
        lv->off[r] = pos;
        lv->len[r] = take;
        lv->kmin[r] = src[pos * ENTRY_W];
        lv->kmax[r] = src[(pos + take - 1) * ENTRY_W];
        memset(&lv->bf[r * BF_WORDS], 0, BF_WORDS * sizeof(uint32_t));
        for (int j = 0; j < take; j++) {
            bf_insert(&lv->bf[r * BF_WORDS], src[(pos + j) * ENTRY_W]);
        }
        lv->cnt++;
        pos += take;
    }
}

static int kway_merge_sources(
    const int64_t *const *srcs, const int *offs, const int *lens, int n_src,
    int64_t lo, int64_t hi, int drop_del, int64_t *out, int64_t *gc_cnt) {
    int pos[32];
    for (int i = 0; i < n_src; i++) {
        int p = 0;
        while (p < lens[i] && srcs[i][(offs[i] + p) * ENTRY_W] < lo) p++;
        pos[i] = p;
    }
    int out_n = 0;
    for (;;) {
        int64_t best_k = 0;
        int found = 0;
        for (int i = 0; i < n_src; i++) {
            if (pos[i] < lens[i]) {
                int64_t k = srcs[i][(offs[i] + pos[i]) * ENTRY_W];
                if (k <= hi && (!found || k < best_k)) {
                    best_k = k;
                    found = 1;
                }
            }
        }
        if (!found) break;
        int64_t best_v = 0, best_seq = -1, best_del = 0;
        for (int i = 0; i < n_src; i++) {
            if (pos[i] < lens[i]) {
                int idx = (offs[i] + pos[i]) * ENTRY_W;
                if (srcs[i][idx] == best_k) {
                    if (srcs[i][idx + 2] > best_seq) {
                        best_v = srcs[i][idx + 1];
                        best_seq = srcs[i][idx + 2];
                        best_del = srcs[i][idx + 3];
                    }
                    pos[i]++;
                }
            }
        }
        if (drop_del && best_del == 1) {
            if (gc_cnt) (*gc_cnt)++;
        } else {
            out[out_n * ENTRY_W + 0] = best_k;
            out[out_n * ENTRY_W + 1] = best_v;
            out[out_n * ENTRY_W + 2] = best_seq;
            out[out_n * ENTRY_W + 3] = best_del;
            out_n++;
        }
    }
    return out_n;
}

static void compact_l1_to_l2(LsmDb *db) {
    const int64_t *srcs[32];
    int offs[32], lens[32], ns = 0;
    for (int i = 0; i < db->l1.cnt; i++) {
        srcs[ns] = db->l1.data; offs[ns] = db->l1.off[i]; lens[ns] = db->l1.len[i]; ns++;
    }
    for (int i = 0; i < db->l2.cnt; i++) {
        srcs[ns] = db->l2.data; offs[ns] = db->l2.off[i]; lens[ns] = db->l2.len[i]; ns++;
    }
    int64_t gc = 0;
    int merged = kway_merge_sources(srcs, offs, lens, ns, 0, QUERY_SPACE, 1, db->merge_buf, &gc);
    level_load_runs(&db->l2, db->merge_buf, merged, L2_RUN_CAP);
    db->l1.cnt = 0;
    db->l1.total_entries = 0;
    db->st.comp_l1_l2++;
    db->st.tomb_gc += gc;
}

static void compact_l0_to_l1(LsmDb *db) {
    const int64_t *srcs[32];
    int offs[32], lens[32], ns = 0;
    for (int i = 0; i < db->l0.cnt; i++) {
        srcs[ns] = db->l0.data; offs[ns] = db->l0.off[i]; lens[ns] = db->l0.len[i]; ns++;
    }
    for (int i = 0; i < db->l1.cnt; i++) {
        srcs[ns] = db->l1.data; offs[ns] = db->l1.off[i]; lens[ns] = db->l1.len[i]; ns++;
    }
    int merged = kway_merge_sources(srcs, offs, lens, ns, 0, QUERY_SPACE, 0, db->merge_buf, NULL);
    level_load_runs(&db->l1, db->merge_buf, merged, L1_RUN_CAP);
    db->l0.cnt = 0;
    db->l0.total_entries = 0;
    db->st.comp_l0_l1++;
    if (db->l1.cnt >= L1_TRIGGER) compact_l1_to_l2(db);
}

static void flush_memtable(LsmDb *db) {
    int r = db->l0.cnt;
    int off = db->l0.total_entries;
    int n = sl_extract(&db->sl, 0, QUERY_SPACE, &db->l0.data[off * ENTRY_W]);
    if (n == 0) return;
    db->l0.off[r] = off;
    db->l0.len[r] = n;
    db->l0.kmin[r] = db->l0.data[off * ENTRY_W];
    db->l0.kmax[r] = db->l0.data[(off + n - 1) * ENTRY_W];
    memset(&db->l0.bf[r * BF_WORDS], 0, BF_WORDS * sizeof(uint32_t));
    for (int j = 0; j < n; j++) {
        bf_insert(&db->l0.bf[r * BF_WORDS], db->l0.data[(off + j) * ENTRY_W]);
    }
    db->l0.cnt++;
    db->l0.total_entries += n;
    db->st.flushes++;
    sl_reset(&db->sl, db->sl.rng);
    if (db->l0.cnt >= L0_CAP) compact_l0_to_l1(db);
}

static void db_write(LsmDb *db, int64_t k, int64_t v, int64_t is_del) {
    db->seq++;
    sl_put(&db->sl, k, v, db->seq, is_del);
    if (is_del) db->st.dels++; else db->st.puts++;
    if (db->sl.cnt >= MEM_CAP) flush_memtable(db);
}

static int db_get(LsmDb *db, int64_t k, int64_t *out_val) {
    db->st.gets++;
    int r = sl_get(&db->sl, k, out_val);
    if (r == 0) r = level_get(&db->l0, k, 1, out_val, &db->st);
    if (r == 0) r = level_get(&db->l1, k, 0, out_val, &db->st);
    if (r == 0) r = level_get(&db->l2, k, 0, out_val, &db->st);
    if (r == 1) {
        db->st.hits++;
        return 1;
    }
    *out_val = 0;
    return 0;
}

static int db_range_scan(LsmDb *db, int64_t lo, int64_t hi, int64_t *out) {
    int64_t mem_tmp[MEM_CAP * ENTRY_W];
    const int64_t *srcs[32];
    int offs[32], lens[32], ns = 0;
    int mn = sl_extract(&db->sl, lo, hi, mem_tmp);
    if (mn > 0) { srcs[ns] = mem_tmp; offs[ns] = 0; lens[ns] = mn; ns++; }
    for (int i = 0; i < db->l0.cnt; i++) {
        if (db->l0.kmax[i] >= lo && db->l0.kmin[i] <= hi) {
            srcs[ns] = db->l0.data; offs[ns] = db->l0.off[i]; lens[ns] = db->l0.len[i]; ns++;
        }
    }
    for (int i = 0; i < db->l1.cnt; i++) {
        if (db->l1.kmax[i] >= lo && db->l1.kmin[i] <= hi) {
            srcs[ns] = db->l1.data; offs[ns] = db->l1.off[i]; lens[ns] = db->l1.len[i]; ns++;
        }
    }
    for (int i = 0; i < db->l2.cnt; i++) {
        if (db->l2.kmax[i] >= lo && db->l2.kmin[i] <= hi) {
            srcs[ns] = db->l2.data; offs[ns] = db->l2.off[i]; lens[ns] = db->l2.len[i]; ns++;
        }
    }
    int n = kway_merge_sources(srcs, offs, lens, ns, lo, hi, 1, out, NULL);
    db->st.scans++;
    db->st.scan_rows += n;
    return n;
}

static uint64_t verify_get(LsmDb *db, const int64_t *ref_v, const int *ref_live,
                           int64_t k, uint64_t h) {
    int64_t v = 0;
    int live = db_get(db, k, &v);
    int exp_live = (k >= 1 && k <= KEY_SPACE) ? ref_live[k] : 0;
    int64_t exp_v = exp_live ? ref_v[k] : 0;
    if (live != exp_live || v != exp_v) db->st.mismatches++;
    h = fnv_i64(h, k);
    h = fnv_i64(h, live ? v : -1);
    return h;
}

static uint64_t verify_scan(LsmDb *db, const int64_t *ref_v, const int *ref_live,
                            int64_t lo, int64_t hi, uint64_t h) {
    int n = db_range_scan(db, lo, hi, db->scan_buf);
    int idx = 0;
    for (int64_t k = lo; k <= hi; k++) {
        if (k >= 1 && k <= KEY_SPACE && ref_live[k]) {
            if (idx >= n || db->scan_buf[idx * ENTRY_W] != k ||
                db->scan_buf[idx * ENTRY_W + 1] != ref_v[k]) {
                db->st.mismatches++;
            } else {
                h = fnv_i64(h, k);
                h = fnv_i64(h, db->scan_buf[idx * ENTRY_W + 1]);
            }
            idx++;
        }
    }
    if (idx != n) db->st.mismatches++;
    return fnv_i64(h, n);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 1000000) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    LsmDb *db = (LsmDb *)malloc(sizeof(LsmDb));
    int64_t ref_v[KEY_SPACE + 1];
    int ref_live[KEY_SPACE + 1];
    Stats tot;
    memset(&tot, 0, sizeof(tot));
    uint64_t h = FNV_INIT;

    for (int r = 0; r < scale; r++) {
        int64_t seed = (135792468LL + (int64_t)r * 2654435761LL) & 2147483647LL;
        db_init(db, (seed ^ 0x5a5a5a5aLL) & 2147483647LL);
        memset(ref_v, 0, sizeof(ref_v));
        memset(ref_live, 0, sizeof(ref_live));

        for (int op = 0; op < OPS_PER_ROUND; op++) {
            int64_t s1 = lcg_next(seed);
            int64_t s2 = lcg_next(s1);
            seed = s2;
            int64_t r1 = (s1 >> 4);
            int64_t r2 = (s2 >> 4);
            int act = (int)(r1 & 19);
            if ((op % 20) < 11) {
                int64_t k = ((r2 & 3) == 0) ? ((r1 % 192) + 1) : ((r1 % KEY_SPACE) + 1);
                int64_t v = ((r2 * 31 + op * 17 + r * 997) & 2147483647LL);
                db_write(db, k, v, 0);
                ref_v[k] = v;
                ref_live[k] = 1;
            } else if ((op % 20) < 14) {
                int64_t k = (r1 % KEY_SPACE) + 1;
                db_write(db, k, 0, 1);
                ref_v[k] = 0;
                ref_live[k] = 0;
            } else if ((op % 20) < 19) {
                int64_t k = (r1 % QUERY_SPACE) + 1;
                h = verify_get(db, ref_v, ref_live, k, h);
            } else {
                int64_t w = 24 + (act * 2);
                int64_t lo = (r1 % (KEY_SPACE - w)) + 1;
                h = verify_scan(db, ref_v, ref_live, lo, lo + w, h);
            }
        }
        for (int q = 0; q < 64; q++) {
            seed = lcg_next(seed);
            int64_t k = ((seed >> 4) % QUERY_SPACE) + 1;
            h = verify_get(db, ref_v, ref_live, k, h);
        }
        for (int s = 0; s < 4; s++) {
            int64_t lo = 1 + (int64_t)s * 350;
            h = verify_scan(db, ref_v, ref_live, lo, lo + 127, h);
        }
        tot.puts += db->st.puts; tot.dels += db->st.dels;
        tot.gets += db->st.gets; tot.hits += db->st.hits;
        tot.scans += db->st.scans; tot.scan_rows += db->st.scan_rows;
        tot.flushes += db->st.flushes; tot.comp_l0_l1 += db->st.comp_l0_l1;
        tot.comp_l1_l2 += db->st.comp_l1_l2; tot.tomb_gc += db->st.tomb_gc;
        tot.bf_skips += db->st.bf_skips; tot.bf_fp += db->st.bf_fp;
        tot.bf_tp += db->st.bf_tp; tot.mismatches += db->st.mismatches;
        h = fnv_i64(h, db->st.flushes);
        h = fnv_i64(h, db->st.comp_l0_l1);
        h = fnv_i64(h, db->st.comp_l1_l2);
        h = fnv_i64(h, db->st.tomb_gc);
        h = fnv_i64(h, db->st.bf_skips);
        h = fnv_i64(h, db->st.bf_fp);
        h = fnv_i64(h, db->st.bf_tp);
    }
    free(db);

    printf("db_lsm_bloom_compaction scale=%d rounds=%d ops=%d mem_cap=%d bf_parts=%d bf_bits=%d\n",
           scale, scale, scale * OPS_PER_ROUND, MEM_CAP, BF_PARTS, BF_WORDS * 32);
    printf("ops puts=%lld dels=%lld gets=%lld hits=%lld scans=%lld scan_rows=%lld\n",
           (long long)tot.puts, (long long)tot.dels, (long long)tot.gets,
           (long long)tot.hits, (long long)tot.scans, (long long)tot.scan_rows);
    printf("lsm flushes=%lld comp_l0_l1=%lld comp_l1_l2=%lld tomb_gc=%lld "
           "bf_skips=%lld bf_fp=%lld bf_tp=%lld\n",
           (long long)tot.flushes, (long long)tot.comp_l0_l1, (long long)tot.comp_l1_l2,
           (long long)tot.tomb_gc, (long long)tot.bf_skips, (long long)tot.bf_fp,
           (long long)tot.bf_tp);
    printf("verify mismatches=%lld fnv64=%016llx\n",
           (long long)tot.mismatches, (unsigned long long)h);
    return 0;
}
