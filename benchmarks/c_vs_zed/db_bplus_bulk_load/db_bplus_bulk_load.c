/*
 * B+ Tree Bulk Load + Dynamic Split Insert + Point Probe + Leaf-Linked Range Scan
 * Index Engine Benchmark (Strict C99 Reference).
 *
 * Deterministic workload (fixed LCG seed, zero external inputs, CLI scale default 1):
 *   - Fanout-32 B+ tree (LEAF_CAP = 32, INT_MAX_KEYS = 31, INT_MAX_CH = 32)
 *   - Phase 1: Bottom-up bulk load of 49,152 * scale sorted even keys (100% packed leaves)
 *   - Phase 2: Dynamic insertion of 16,384 * scale shuffled odd keys triggering leaf & internal splits
 *              (total 65,536 * scale unique keys)
 *   - Phase 3: Full leaf-chain sortedness and key-count verification
 *   - Phase 4: 100,000 * scale point probes (~75% hits, ~25% in-range misses)
 *   - Phase 5: 1,000 * scale leaf-linked range scans [lo, lo + span]
 *   - Phase 6: Split-u32 FNV-1a 64-bit checksum over all engine counters and aggregates
 *
 * Bit-exact parity with pure Zed (`db_bplus_bulk_load.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    NODE_SHIFT = 5,
    NODE_STRIDE = 32,
    LEAF_CAP = 32,
    INT_MAX_KEYS = 31,
    BULK_FILL = 32,
    INT_BULK_FILL = 24,
    BASE_BULK = 49152,
    BASE_INS = 16384,
    BASE_PROBES = 100000,
    BASE_SCANS = 1000,
    MAX_HEIGHT = 12
};

static const int64_t INIT_SEED = 840917LL;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;
static const int64_t HASH_MULT = 2654435761LL;
static const int64_t VAL_MASK = 1073741823LL;
static const int64_t VAL_XOR = 135792468LL;
static const int64_t U32_MASK = 4294967295LL;
static const int64_t FNV_INIT_HI = 3421674724LL;
static const int64_t FNV_INIT_LO = 2216829733LL;

typedef struct { int64_t hi; int64_t lo; } Hash64;

typedef struct {
    int64_t *lk;
    int64_t *lv;
    int64_t *lc;
    int64_t *ln;
    int64_t *ik;
    int64_t *ic;
    int64_t *in_cnt;
    int64_t root;
    int64_t height;
    int64_t n_leaves;
    int64_t n_int;
    int64_t lsplits;
    int64_t isplits;
} BPlusTree;

static inline int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static inline int64_t val_of_key(int64_t k) {
    return (((k & VAL_MASK) * HASH_MULT) ^ VAL_XOR) & VAL_MASK;
}

static inline Hash64 fnv64_mix_u32(Hash64 h, int64_t w) {
    int64_t xlo = (h.lo ^ (w & U32_MASK)) & U32_MASK;
    int64_t plo = xlo * 435LL;
    int64_t nhi = (h.hi * 435LL + (xlo & 16777215LL) * 256LL + (plo >> 32)) & U32_MASK;
    Hash64 out = {nhi, plo & U32_MASK};
    return out;
}

static inline Hash64 fnv64_mix_i64(Hash64 h, int64_t v) {
    return fnv64_mix_u32(fnv64_mix_u32(h, v & U32_MASK), (v >> 32) & U32_MASK);
}

static int64_t parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return (acc > 0 && acc <= 1000000) ? acc : 1;
}

static inline int64_t int_upper_bound(const int64_t *ik, int64_t base, int64_t cnt, int64_t key) {
    int64_t lo = 0, hi = cnt;
    while (lo < hi) {
        int64_t mid = lo + ((hi - lo) >> 1);
        if (ik[base + mid] <= key) lo = mid + 1; else hi = mid;
    }
    return lo;
}

static inline int64_t leaf_lower_bound(const int64_t *lk, int64_t base, int64_t cnt, int64_t key) {
    int64_t lo = 0, hi = cnt;
    while (lo < hi) {
        int64_t mid = lo + ((hi - lo) >> 1);
        if (lk[base + mid] < key) lo = mid + 1; else hi = mid;
    }
    return lo;
}

static void bulk_load_tree(BPlusTree *t, const int64_t *bulk_keys, int64_t n_bulk) {
    int64_t n_leaves = n_bulk / BULK_FILL;
    int64_t *cur_id = (int64_t *)malloc((size_t)n_leaves * sizeof(int64_t));
    int64_t *cur_min = (int64_t *)malloc((size_t)n_leaves * sizeof(int64_t));
    int64_t *nxt_id = (int64_t *)malloc((size_t)n_leaves * sizeof(int64_t));
    int64_t *nxt_min = (int64_t *)malloc((size_t)n_leaves * sizeof(int64_t));

    for (int64_t lf = 0; lf < n_leaves; lf++) {
        int64_t lbase = lf << NODE_SHIFT;
        int64_t kbase = lf * BULK_FILL;
        for (int64_t j = 0; j < BULK_FILL; j++) {
            int64_t k = bulk_keys[kbase + j];
            t->lk[lbase + j] = k;
            t->lv[lbase + j] = val_of_key(k);
        }
        t->lc[lf] = BULK_FILL;
        t->ln[lf] = (lf + 1 < n_leaves) ? (lf + 1) : -1;
        cur_id[lf] = lf;
        cur_min[lf] = bulk_keys[kbase];
    }

    int64_t cur_n = n_leaves, n_int = 0, height = 0;
    while (cur_n > 1) {
        int64_t out_n = 0, off = 0;
        while (off < cur_n) {
            int64_t rem = cur_n - off;
            int64_t take = (rem > INT_BULK_FILL) ? INT_BULK_FILL : rem;
            if (rem == INT_BULK_FILL + 1) take = 13;
            int64_t u = n_int++;
            int64_t ubase = u << NODE_SHIFT;
            for (int64_t j = 0; j < take; j++) {
                t->ic[ubase + j] = cur_id[off + j];
                if (j > 0) t->ik[ubase + j - 1] = cur_min[off + j];
            }
            t->in_cnt[u] = take - 1;
            nxt_id[out_n] = u;
            nxt_min[out_n] = cur_min[off];
            out_n++;
            off += take;
        }
        for (int64_t i = 0; i < out_n; i++) {
            cur_id[i] = nxt_id[i];
            cur_min[i] = nxt_min[i];
        }
        cur_n = out_n;
        height++;
    }

    t->root = cur_id[0];
    t->height = height;
    t->n_leaves = n_leaves;
    t->n_int = n_int;
    t->lsplits = 0;
    t->isplits = 0;
    free(cur_id);
    free(cur_min);
    free(nxt_id);
    free(nxt_min);
}

static void insert_key(BPlusTree *t, int64_t key, int64_t val) {
    int64_t path_node[MAX_HEIGHT], path_pos[MAX_HEIGHT];
    int64_t node = t->root;
    for (int64_t d = 0; d < t->height; d++) {
        int64_t base = node << NODE_SHIFT;
        int64_t pos = int_upper_bound(t->ik, base, t->in_cnt[node], key);
        path_node[d] = node;
        path_pos[d] = pos;
        node = t->ic[base + pos];
    }

    int64_t lf = node, lbase = lf << NODE_SHIFT, cnt = t->lc[lf];
    int64_t pos = leaf_lower_bound(t->lk, lbase, cnt, key);
    if (cnt < LEAF_CAP) {
        for (int64_t j = cnt; j > pos; j--) {
            t->lk[lbase + j] = t->lk[lbase + j - 1];
            t->lv[lbase + j] = t->lv[lbase + j - 1];
        }
        t->lk[lbase + pos] = key;
        t->lv[lbase + pos] = val;
        t->lc[lf] = cnt + 1;
        return;
    }

    int64_t r_lf = t->n_leaves++;
    t->lsplits++;
    int64_t rbase = r_lf << NODE_SHIFT;
    for (int64_t j = 0; j < 17; j++) {
        int64_t idx = 16 + j;
        if (idx < pos) {
            t->lk[rbase + j] = t->lk[lbase + idx];
            t->lv[rbase + j] = t->lv[lbase + idx];
        } else if (idx == pos) {
            t->lk[rbase + j] = key;
            t->lv[rbase + j] = val;
        } else {
            t->lk[rbase + j] = t->lk[lbase + idx - 1];
            t->lv[rbase + j] = t->lv[lbase + idx - 1];
        }
    }
    if (pos < 16) {
        for (int64_t j = 15; j > pos; j--) {
            t->lk[lbase + j] = t->lk[lbase + j - 1];
            t->lv[lbase + j] = t->lv[lbase + j - 1];
        }
        t->lk[lbase + pos] = key;
        t->lv[lbase + pos] = val;
    }
    t->lc[lf] = 16;
    t->lc[r_lf] = 17;
    t->ln[r_lf] = t->ln[lf];
    t->ln[lf] = r_lf;

    int64_t promo_key = t->lk[rbase], promo_child = r_lf;
    for (int64_t d = t->height - 1; d >= 0; d--) {
        int64_t u = path_node[d], ipos = path_pos[d];
        int64_t ubase = u << NODE_SHIFT, ucnt = t->in_cnt[u];
        if (ucnt < INT_MAX_KEYS) {
            for (int64_t j = ucnt; j > ipos; j--) t->ik[ubase + j] = t->ik[ubase + j - 1];
            for (int64_t j = ucnt + 1; j > ipos + 1; j--) t->ic[ubase + j] = t->ic[ubase + j - 1];
            t->ik[ubase + ipos] = promo_key;
            t->ic[ubase + ipos + 1] = promo_child;
            t->in_cnt[u] = ucnt + 1;
            return;
        }
        int64_t r_u = t->n_int++;
        t->isplits++;
        int64_t rubase = r_u << NODE_SHIFT;
        int64_t mid_key = (15 < ipos) ? t->ik[ubase + 15]
                                      : ((15 == ipos) ? promo_key : t->ik[ubase + 14]);
        for (int64_t j = 0; j < 16; j++) {
            int64_t idx = 16 + j;
            t->ik[rubase + j] = (idx < ipos) ? t->ik[ubase + idx]
                                             : ((idx == ipos) ? promo_key : t->ik[ubase + idx - 1]);
        }
        for (int64_t j = 0; j < 17; j++) {
            int64_t idx = 16 + j;
            t->ic[rubase + j] = (idx <= ipos) ? t->ic[ubase + idx]
                                              : ((idx == ipos + 1) ? promo_child : t->ic[ubase + idx - 1]);
        }
        if (ipos < 15) {
            for (int64_t j = 14; j > ipos; j--) t->ik[ubase + j] = t->ik[ubase + j - 1];
            for (int64_t j = 15; j > ipos + 1; j--) t->ic[ubase + j] = t->ic[ubase + j - 1];
            t->ik[ubase + ipos] = promo_key;
            t->ic[ubase + ipos + 1] = promo_child;
        }
        t->in_cnt[u] = 15;
        t->in_cnt[r_u] = 16;
        promo_key = mid_key;
        promo_child = r_u;
    }

    int64_t new_root = t->n_int++, nrbase = new_root << NODE_SHIFT;
    t->ik[nrbase] = promo_key;
    t->ic[nrbase] = t->root;
    t->ic[nrbase + 1] = promo_child;
    t->in_cnt[new_root] = 1;
    t->root = new_root;
    t->height++;
}

static inline int64_t descend_to_leaf(const BPlusTree *t, int64_t key) {
    int64_t node = t->root;
    for (int64_t d = 0; d < t->height; d++) {
        int64_t base = node << NODE_SHIFT;
        node = t->ic[base + int_upper_bound(t->ik, base, t->in_cnt[node], key)];
    }
    return node;
}

static int run_bench(int64_t scale) {
    int64_t n_bulk = BASE_BULK * scale, n_ins = BASE_INS * scale;
    int64_t n_keys = n_bulk + n_ins;
    int64_t n_probes = BASE_PROBES * scale, n_scans = BASE_SCANS * scale;
    int64_t max_leaves = (n_bulk / BULK_FILL) * 3 + 128;
    int64_t max_int = (max_leaves / 4) + 128;

    int64_t *bulk_keys = (int64_t *)malloc((size_t)n_bulk * sizeof(int64_t));
    int64_t *ins_keys = (int64_t *)malloc((size_t)n_ins * sizeof(int64_t));
    int64_t s = INIT_SEED, prev_k = 0;
    for (int64_t i = 0; i < n_bulk; i++) {
        s = lcg_next(s);
        prev_k += (4 + ((s >> 16) & 15)) * 2;
        bulk_keys[i] = prev_k;
    }
    for (int64_t i = 0; i < n_ins; i++) ins_keys[i] = bulk_keys[i * 3] + 1;
    for (int64_t i = n_ins - 1; i > 0; i--) {
        s = lcg_next(s);
        int64_t j = s % (i + 1), tmp = ins_keys[i];
        ins_keys[i] = ins_keys[j];
        ins_keys[j] = tmp;
    }

    BPlusTree t;
    t.lk = (int64_t *)calloc((size_t)(max_leaves * NODE_STRIDE), sizeof(int64_t));
    t.lv = (int64_t *)calloc((size_t)(max_leaves * NODE_STRIDE), sizeof(int64_t));
    t.lc = (int64_t *)calloc((size_t)max_leaves, sizeof(int64_t));
    t.ln = (int64_t *)calloc((size_t)max_leaves, sizeof(int64_t));
    t.ik = (int64_t *)calloc((size_t)(max_int * NODE_STRIDE), sizeof(int64_t));
    t.ic = (int64_t *)calloc((size_t)(max_int * NODE_STRIDE), sizeof(int64_t));
    t.in_cnt = (int64_t *)calloc((size_t)max_int, sizeof(int64_t));

    bulk_load_tree(&t, bulk_keys, n_bulk);
    for (int64_t i = 0; i < n_ins; i++) insert_key(&t, ins_keys[i], val_of_key(ins_keys[i]));

    int64_t chain_keys = 0, chain_sorted = 1, last_k = -1, cur_lf = 0;
    while (cur_lf != -1) {
        int64_t lbase = cur_lf << NODE_SHIFT, cnt = t.lc[cur_lf];
        for (int64_t j = 0; j < cnt; j++) {
            int64_t k = t.lk[lbase + j];
            if (k <= last_k) chain_sorted = 0;
            last_k = k;
            chain_keys++;
        }
        cur_lf = t.ln[cur_lf];
    }

    int64_t hits = 0, misses = 0, probe_sum = 0;
    for (int64_t p = 0; p < n_probes; p++) {
        s = lcg_next(s);
        int64_t kind = (s >> 16) & 3;
        int64_t qk = (kind == 0 || kind == 1) ? bulk_keys[s % n_bulk]
                     : ((kind == 2) ? ins_keys[s % n_ins] : bulk_keys[s % n_bulk] + 3);
        int64_t lf = descend_to_leaf(&t, qk);
        int64_t lbase = lf << NODE_SHIFT, cnt = t.lc[lf];
        int64_t idx = leaf_lower_bound(t.lk, lbase, cnt, qk);
        if (idx < cnt && t.lk[lbase + idx] == qk) {
            hits++;
            probe_sum += t.lv[lbase + idx];
        } else {
            misses++;
        }
    }

    int64_t scan_rows = 0, scan_leaves = 0, scan_sum = 0;
    for (int64_t q = 0; q < n_scans; q++) {
        s = lcg_next(s);
        int64_t lo = bulk_keys[s % n_bulk];
        s = lcg_next(s);
        int64_t hi = lo + 512 + ((s >> 10) & 4095);
        int64_t lf = descend_to_leaf(&t, lo);
        int64_t idx = leaf_lower_bound(t.lk, lf << NODE_SHIFT, t.lc[lf], lo);
        int64_t done = 0;
        while (lf != -1 && !done) {
            scan_leaves++;
            int64_t lbase = lf << NODE_SHIFT, cnt = t.lc[lf];
            for (int64_t j = idx; j < cnt; j++) {
                if (t.lk[lbase + j] > hi) { done = 1; break; }
                scan_rows++;
                scan_sum += t.lv[lbase + j];
            }
            lf = t.ln[lf];
            idx = 0;
        }
    }

    int64_t total_sum = probe_sum + scan_sum;
    Hash64 h = {FNV_INIT_HI, FNV_INIT_LO};
    h = fnv64_mix_i64(h, scale);
    h = fnv64_mix_i64(h, n_keys);
    h = fnv64_mix_i64(h, t.n_leaves);
    h = fnv64_mix_i64(h, t.n_int);
    h = fnv64_mix_i64(h, t.height);
    h = fnv64_mix_i64(h, t.lsplits);
    h = fnv64_mix_i64(h, t.isplits);
    h = fnv64_mix_i64(h, hits);
    h = fnv64_mix_i64(h, misses);
    h = fnv64_mix_i64(h, probe_sum);
    h = fnv64_mix_i64(h, scan_rows);
    h = fnv64_mix_i64(h, scan_leaves);
    h = fnv64_mix_i64(h, scan_sum);

    int ok = (chain_sorted == 1) && (chain_keys == n_keys) && (t.lsplits > 0) && (t.isplits > 0)
             && (hits > 0) && (misses > 0) && (hits + misses == n_probes)
             && (scan_rows > 0) && (scan_leaves >= n_scans);
    printf("db_bplus_bulk_load scale=%" PRId64 " keys=%" PRId64 " bulk=%" PRId64 " ins=%" PRId64
           " leaves=%" PRId64 " internals=%" PRId64 " height=%" PRId64 " lsplits=%" PRId64
           " isplits=%" PRId64 " probes=%" PRId64 " hits=%" PRId64 " misses=%" PRId64
           " scans=%" PRId64 " scan_rows=%" PRId64 " scan_leaves=%" PRId64 " sum=%" PRId64
           " ok=%d checksum=%08" PRIx64 "%08" PRIx64 "\n",
           scale, n_keys, n_bulk, n_ins, t.n_leaves, t.n_int, t.height, t.lsplits, t.isplits,
           n_probes, hits, misses, n_scans, scan_rows, scan_leaves, total_sum, ok ? 1 : 0,
           (uint64_t)h.hi, (uint64_t)h.lo);

    free(t.lk); free(t.lv); free(t.lc); free(t.ln);
    free(t.ik); free(t.ic); free(t.in_cnt);
    free(bulk_keys); free(ins_keys);
    return ok ? 0 : 1;
}

int main(int argc, char **argv) {
    return run_bench((argc > 1) ? parse_scale(argv[1]) : 1);
}
