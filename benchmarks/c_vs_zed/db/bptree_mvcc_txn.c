/*
 * Deterministic Order-16 B+Tree OLTP Index with MVCC Snapshot Visibility Benchmark (C99).
 *
 * Runs multi-epoch OLTP workloads over an arena-allocated Order-16 B+Tree with linked leaves
 * and per-key MVCC version chains (supporting committed and aborted transactions):
 *   - 8,192 inserts/updates per epoch (mix of new keys, hot-key updates, and ~12.5% aborts)
 *   - 4,096 MVCC point lookups per epoch across historical and latest snapshot timestamps
 *   - 512 MVCC range scans per epoch via leaf-chain traversal with snapshot visibility filtering
 *   - Full structural leaf-order & key-count invariant verification and 64-bit FNV-1a checksum
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define ORDER 16
#define MAX_KEYS 15
#define NODE_STRIDE 16
#define SPLIT_LEFT 8
#define SPLIT_RIGHT 8
#define INT_SPLIT_LEFT 8
#define INT_SPLIT_RIGHT 7
#define MAX_HEIGHT 8

#define NUM_INSERTS 8192
#define NUM_LOOKUPS 4096
#define NUM_SCANS 512
#define EPOCHS 64

#define MAX_NODES 2048
#define MAX_VERS 8256
#define MAX_TXNS 8256

#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL

#define FNV_OFFSET 0xcbf29ce484222325ULL
#define FNV_PRIME 1099511628211ULL

typedef struct {
    int64_t root;
    int64_t num_nodes;
    int64_t num_vers;
    int64_t num_splits;
    int64_t num_updates;
    int64_t num_aborts;
    int64_t distinct_keys;
    int64_t *is_leaf;
    int64_t *ncount;
    int64_t *next_leaf;
    int64_t *nkeys;
    int64_t *nvals;
    int64_t *v_val;
    int64_t *v_begin;
    int64_t *v_end;
    int64_t *v_prev;
    int64_t *commit_ts;
} BPTree;

typedef struct {
    int64_t hits;
    int64_t sum;
    int64_t ver_hops;
    uint64_t fnv;
} QueryStats;

static inline int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xffu);
        h *= FNV_PRIME;
    }
    return h;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & 0xffffffffULL));
    return fnv_u32(h, (uint32_t)((u >> 32) & 0xffffffffULL));
}

static void bptree_alloc(BPTree *t) {
    t->is_leaf = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t->ncount = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t->next_leaf = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    t->nkeys = (int64_t *)calloc((size_t)(MAX_NODES * NODE_STRIDE), sizeof(int64_t));
    t->nvals = (int64_t *)calloc((size_t)(MAX_NODES * NODE_STRIDE), sizeof(int64_t));
    t->v_val = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    t->v_begin = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    t->v_end = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    t->v_prev = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    t->commit_ts = (int64_t *)calloc((size_t)MAX_TXNS, sizeof(int64_t));
}

static void bptree_reset(BPTree *t) {
    t->root = 0;
    t->num_nodes = 1;
    t->num_vers = 0;
    t->num_splits = 0;
    t->num_updates = 0;
    t->num_aborts = 0;
    t->distinct_keys = 0;
    t->is_leaf[0] = 1;
    t->ncount[0] = 0;
    t->next_leaf[0] = -1;
    t->commit_ts[0] = 0;
}

static void bptree_free(BPTree *t) {
    free(t->is_leaf);
    free(t->ncount);
    free(t->next_leaf);
    free(t->nkeys);
    free(t->nvals);
    free(t->v_val);
    free(t->v_begin);
    free(t->v_end);
    free(t->v_prev);
    free(t->commit_ts);
}

static int64_t lower_bound_keys(const int64_t *nkeys, int64_t base, int64_t cnt, int64_t key) {
    int64_t lo = 0;
    int64_t hi = cnt;
    while (lo < hi) {
        int64_t mid = (lo + hi) >> 1;
        if (nkeys[base + mid] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static int64_t upper_bound_keys(const int64_t *nkeys, int64_t base, int64_t cnt, int64_t key) {
    int64_t lo = 0;
    int64_t hi = cnt;
    while (lo < hi) {
        int64_t mid = (lo + hi) >> 1;
        if (nkeys[base + mid] <= key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static int64_t find_leaf(const BPTree *t, int64_t key) {
    int64_t cur = t->root;
    while (t->is_leaf[cur] == 0) {
        int64_t base = cur * NODE_STRIDE;
        int64_t pos = upper_bound_keys(t->nkeys, base, t->ncount[cur], key);
        cur = t->nvals[base + pos];
    }
    return cur;
}

static void insert_into_leaf_nonfull(BPTree *t, int64_t leaf, int64_t pos, int64_t key, int64_t ver) {
    int64_t base = leaf * NODE_STRIDE;
    int64_t cnt = t->ncount[leaf];
    for (int64_t i = cnt; i > pos; i--) {
        t->nkeys[base + i] = t->nkeys[base + i - 1];
        t->nvals[base + i] = t->nvals[base + i - 1];
    }
    t->nkeys[base + pos] = key;
    t->nvals[base + pos] = ver;
    t->ncount[leaf] = cnt + 1;
}

static int64_t split_leaf(
    BPTree *t, int64_t leaf, int64_t pos, int64_t key, int64_t ver, int64_t *promo_key_out
) {
    int64_t tk[ORDER];
    int64_t tv[ORDER];
    int64_t base = leaf * NODE_STRIDE;
    for (int64_t i = 0; i < pos; i++) {
        tk[i] = t->nkeys[base + i];
        tv[i] = t->nvals[base + i];
    }
    tk[pos] = key;
    tv[pos] = ver;
    for (int64_t i = pos; i < MAX_KEYS; i++) {
        tk[i + 1] = t->nkeys[base + i];
        tv[i + 1] = t->nvals[base + i];
    }
    int64_t right = t->num_nodes++;
    int64_t rbase = right * NODE_STRIDE;
    t->is_leaf[right] = 1;
    t->ncount[leaf] = SPLIT_LEFT;
    t->ncount[right] = SPLIT_RIGHT;
    t->next_leaf[right] = t->next_leaf[leaf];
    t->next_leaf[leaf] = right;
    for (int64_t i = 0; i < SPLIT_LEFT; i++) {
        t->nkeys[base + i] = tk[i];
        t->nvals[base + i] = tv[i];
    }
    for (int64_t i = 0; i < SPLIT_RIGHT; i++) {
        t->nkeys[rbase + i] = tk[SPLIT_LEFT + i];
        t->nvals[rbase + i] = tv[SPLIT_LEFT + i];
    }
    t->num_splits++;
    *promo_key_out = tk[SPLIT_LEFT];
    return right;
}

static void insert_into_internal_nonfull(
    BPTree *t, int64_t node, int64_t pos, int64_t key, int64_t right_child
) {
    int64_t base = node * NODE_STRIDE;
    int64_t cnt = t->ncount[node];
    for (int64_t i = cnt; i > pos; i--) {
        t->nkeys[base + i] = t->nkeys[base + i - 1];
        t->nvals[base + i + 1] = t->nvals[base + i];
    }
    t->nkeys[base + pos] = key;
    t->nvals[base + pos + 1] = right_child;
    t->ncount[node] = cnt + 1;
}

static int64_t split_internal(
    BPTree *t, int64_t node, int64_t pos, int64_t key, int64_t right_child, int64_t *promo_key_out
) {
    int64_t tk[ORDER];
    int64_t tc[ORDER + 1];
    int64_t base = node * NODE_STRIDE;
    for (int64_t i = 0; i < pos; i++) {
        tk[i] = t->nkeys[base + i];
        tc[i] = t->nvals[base + i];
    }
    tk[pos] = key;
    tc[pos] = t->nvals[base + pos];
    tc[pos + 1] = right_child;
    for (int64_t i = pos; i < MAX_KEYS; i++) {
        tk[i + 1] = t->nkeys[base + i];
        tc[i + 2] = t->nvals[base + i + 1];
    }
    int64_t right = t->num_nodes++;
    int64_t rbase = right * NODE_STRIDE;
    t->is_leaf[right] = 0;
    t->ncount[node] = INT_SPLIT_LEFT;
    t->ncount[right] = INT_SPLIT_RIGHT;
    t->next_leaf[right] = -1;
    for (int64_t i = 0; i < INT_SPLIT_LEFT; i++) {
        t->nkeys[base + i] = tk[i];
    }
    for (int64_t i = 0; i <= INT_SPLIT_LEFT; i++) {
        t->nvals[base + i] = tc[i];
    }
    for (int64_t i = 0; i < INT_SPLIT_RIGHT; i++) {
        t->nkeys[rbase + i] = tk[INT_SPLIT_LEFT + 1 + i];
    }
    for (int64_t i = 0; i <= INT_SPLIT_RIGHT; i++) {
        t->nvals[rbase + i] = tc[INT_SPLIT_LEFT + 1 + i];
    }
    t->num_splits++;
    *promo_key_out = tk[INT_SPLIT_LEFT];
    return right;
}

static void mark_prev_live_ended(BPTree *t, int64_t head, int64_t txn_id) {
    int64_t cur = head;
    while (cur != -1) {
        int64_t b = t->commit_ts[t->v_begin[cur]];
        int64_t e = t->v_end[cur] == 0 ? 0 : t->commit_ts[t->v_end[cur]];
        if (b > 0 && e == 0) {
            t->v_end[cur] = txn_id;
            return;
        }
        cur = t->v_prev[cur];
    }
}

static void bptree_upsert(BPTree *t, int64_t key, int64_t val, int64_t txn_id, int64_t aborted) {
    int64_t path_n[MAX_HEIGHT];
    int64_t path_s[MAX_HEIGHT];
    int64_t depth = 0;
    int64_t cur = t->root;
    while (t->is_leaf[cur] == 0) {
        int64_t base = cur * NODE_STRIDE;
        int64_t pos = upper_bound_keys(t->nkeys, base, t->ncount[cur], key);
        path_n[depth] = cur;
        path_s[depth] = pos;
        depth++;
        cur = t->nvals[base + pos];
    }
    int64_t base = cur * NODE_STRIDE;
    int64_t cnt = t->ncount[cur];
    int64_t pos = lower_bound_keys(t->nkeys, base, cnt, key);
    if (aborted != 0) {
        t->num_aborts++;
    }
    if (pos < cnt && t->nkeys[base + pos] == key) {
        int64_t old_head = t->nvals[base + pos];
        int64_t v = t->num_vers++;
        t->v_val[v] = val;
        t->v_begin[v] = txn_id;
        t->v_end[v] = 0;
        t->v_prev[v] = old_head;
        if (aborted == 0) {
            mark_prev_live_ended(t, old_head, txn_id);
        }
        t->nvals[base + pos] = v;
        t->num_updates++;
        return;
    }
    int64_t v = t->num_vers++;
    t->v_val[v] = val;
    t->v_begin[v] = txn_id;
    t->v_end[v] = 0;
    t->v_prev[v] = -1;
    t->distinct_keys++;
    if (cnt < MAX_KEYS) {
        insert_into_leaf_nonfull(t, cur, pos, key, v);
        return;
    }
    int64_t promo_key = 0;
    int64_t promo_right = split_leaf(t, cur, pos, key, v, &promo_key);
    int64_t left_child = cur;
    while (depth > 0) {
        depth--;
        int64_t p = path_n[depth];
        int64_t ps = path_s[depth];
        if (t->ncount[p] < MAX_KEYS) {
            insert_into_internal_nonfull(t, p, ps, promo_key, promo_right);
            return;
        }
        int64_t next_promo = 0;
        promo_right = split_internal(t, p, ps, promo_key, promo_right, &next_promo);
        promo_key = next_promo;
        left_child = p;
    }
    int64_t new_root = t->num_nodes++;
    int64_t rbase = new_root * NODE_STRIDE;
    t->is_leaf[new_root] = 0;
    t->ncount[new_root] = 1;
    t->next_leaf[new_root] = -1;
    t->nkeys[rbase] = promo_key;
    t->nvals[rbase] = left_child;
    t->nvals[rbase + 1] = promo_right;
    t->root = new_root;
}

static int64_t mvcc_read_visible(
    const BPTree *t, int64_t head, int64_t snap_ts, int64_t *val_out, int64_t *hops_out
) {
    int64_t cur = head;
    int64_t hops = 0;
    while (cur != -1) {
        hops++;
        int64_t bt = t->commit_ts[t->v_begin[cur]];
        int64_t et = t->v_end[cur] == 0 ? 0 : t->commit_ts[t->v_end[cur]];
        if (bt > 0 && bt <= snap_ts && (et == 0 || et > snap_ts)) {
            *val_out = t->v_val[cur];
            *hops_out = hops;
            return 1;
        }
        cur = t->v_prev[cur];
    }
    *val_out = 0;
    *hops_out = hops;
    return 0;
}

static QueryStats run_point_lookups(const BPTree *t, int64_t seed_in, uint64_t fnv_in) {
    QueryStats st = {0, 0, 0, fnv_in};
    int64_t s = seed_in;
    for (int64_t q = 0; q < NUM_LOOKUPS; q++) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        s = s2;
        int64_t key = ((q & 1) == 0) ? (((s1 >> 4) % 1024) + 1) : (((s1 >> 4) % 16384) + 1);
        int64_t snap_ts = ((q & 3) == 0) ? NUM_INSERTS : (((s2 >> 4) % NUM_INSERTS) + 1);
        int64_t leaf = find_leaf(t, key);
        int64_t base = leaf * NODE_STRIDE;
        int64_t cnt = t->ncount[leaf];
        int64_t pos = lower_bound_keys(t->nkeys, base, cnt, key);
        if (pos < cnt && t->nkeys[base + pos] == key) {
            int64_t val = 0;
            int64_t hops = 0;
            if (mvcc_read_visible(t, t->nvals[base + pos], snap_ts, &val, &hops) != 0) {
                st.hits++;
                st.sum += val;
                st.fnv = fnv_i64(fnv_i64(st.fnv, key), val);
            }
            st.ver_hops += hops;
        }
    }
    return st;
}

static QueryStats run_range_scans(const BPTree *t, int64_t seed_in, uint64_t fnv_in) {
    QueryStats st = {0, 0, 0, fnv_in};
    int64_t s = seed_in;
    for (int64_t r = 0; r < NUM_SCANS; r++) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        s = s3;
        int64_t lo = ((s1 >> 4) % 16000) + 1;
        int64_t hi = lo + 64 + ((s2 >> 4) % 256);
        int64_t snap_ts = ((r & 3) == 0) ? NUM_INSERTS : (((s3 >> 4) % NUM_INSERTS) + 1);
        int64_t leaf = find_leaf(t, lo);
        int64_t done = 0;
        while (leaf != -1 && done == 0) {
            int64_t base = leaf * NODE_STRIDE;
            int64_t cnt = t->ncount[leaf];
            for (int64_t i = 0; i < cnt; i++) {
                int64_t k = t->nkeys[base + i];
                if (k > hi) {
                    done = 1;
                    break;
                }
                if (k >= lo) {
                    int64_t val = 0;
                    int64_t hops = 0;
                    if (mvcc_read_visible(t, t->nvals[base + i], snap_ts, &val, &hops) != 0) {
                        st.hits++;
                        st.sum += val;
                        st.fnv = fnv_i64(fnv_i64(st.fnv, k), val);
                    }
                    st.ver_hops += hops;
                }
            }
            leaf = t->next_leaf[leaf];
        }
    }
    return st;
}

static int64_t verify_tree(const BPTree *t) {
    int64_t cur = t->root;
    while (t->is_leaf[cur] == 0) {
        cur = t->nvals[cur * NODE_STRIDE];
    }
    int64_t prev_key = -1;
    int64_t seen = 0;
    while (cur != -1) {
        int64_t base = cur * NODE_STRIDE;
        int64_t cnt = t->ncount[cur];
        for (int64_t i = 0; i < cnt; i++) {
            int64_t k = t->nkeys[base + i];
            if (k <= prev_key) {
                return 0;
            }
            prev_key = k;
            seen++;
        }
        cur = t->next_leaf[cur];
    }
    return seen == t->distinct_keys ? 1 : 0;
}

int main(void) {
    BPTree t;
    bptree_alloc(&t);

    int64_t tot_splits = 0;
    int64_t tot_updates = 0;
    int64_t tot_aborts = 0;
    int64_t tot_distinct = 0;
    int64_t tot_pt_hits = 0;
    int64_t tot_pt_sum = 0;
    int64_t tot_scan_rows = 0;
    int64_t tot_scan_sum = 0;
    int64_t tot_ver_hops = 0;
    int64_t verify_ok = 1;
    uint64_t fnv = FNV_OFFSET;

    for (int64_t e = 0; e < EPOCHS; e++) {
        bptree_reset(&t);
        int64_t s = 246353424LL + e * 104729LL;
        for (int64_t i = 0; i < NUM_INSERTS; i++) {
            int64_t s1 = lcg_next(s);
            int64_t s2 = lcg_next(s1);
            int64_t s3 = lcg_next(s2);
            s = s3;
            int64_t hot = (s1 & 7) >= 5;
            int64_t key = hot ? (((s1 >> 4) % 1024) + 1) : (((s1 >> 4) % 16384) + 1);
            int64_t val = ((s2 >> 4) % 100000) + 1;
            int64_t aborted = ((s3 >> 8) & 7) == 0 ? 1 : 0;
            int64_t txn_id = i + 1;
            t.commit_ts[txn_id] = aborted != 0 ? 0 : txn_id;
            bptree_upsert(&t, key, val, txn_id, aborted);
        }
        QueryStats pt = run_point_lookups(&t, s, fnv);
        QueryStats sc = run_range_scans(&t, lcg_next(s), pt.fnv);
        if (verify_tree(&t) == 0) {
            verify_ok = 0;
        }
        tot_splits += t.num_splits;
        tot_updates += t.num_updates;
        tot_aborts += t.num_aborts;
        tot_distinct += t.distinct_keys;
        tot_pt_hits += pt.hits;
        tot_pt_sum += pt.sum;
        tot_scan_rows += sc.hits;
        tot_scan_sum += sc.sum;
        tot_ver_hops += pt.ver_hops + sc.ver_hops;
        fnv = fnv_i64(fnv_i64(sc.fnv, t.num_splits), t.distinct_keys);
    }

    fnv = fnv_i64(fnv_i64(fnv_i64(fnv, tot_pt_sum), tot_scan_sum), tot_ver_hops);
    printf(
        "bptree_mvcc_txn epochs=%" PRId64 " inserts=%d lookups=%d scans=%d "
        "distinct=%" PRId64 " updates=%" PRId64 " aborts=%" PRId64 " splits=%" PRId64
        " pt_hits=%" PRId64 " pt_sum=%" PRId64 " scan_rows=%" PRId64 " scan_sum=%" PRId64
        " ver_hops=%" PRId64 " verify=%" PRId64 "/1 fnv64=%016" PRIx64 "\n",
        (int64_t)EPOCHS, NUM_INSERTS, NUM_LOOKUPS, NUM_SCANS, tot_distinct, tot_updates,
        tot_aborts, tot_splits, tot_pt_hits, tot_pt_sum, tot_scan_rows, tot_scan_sum,
        tot_ver_hops, verify_ok, fnv
    );

    bptree_free(&t);
    return 0;
}
