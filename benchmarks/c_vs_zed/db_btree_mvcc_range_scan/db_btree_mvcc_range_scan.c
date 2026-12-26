/*
 * In-Memory B+ Tree with Split/Rebalance + MVCC Snapshot-Isolated Range Scans
 * & Point Updates over a Deterministic OLTP Workload (C99).
 *
 * Bit-exact C99 counterpart to `db_btree_mvcc_range_scan.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_ROUNDS = 6,
    INIT_INSERTS = 1536,
    OPS_PER_ROUND = 4000,
    KEY_SPACE = 4096,
    MAX_KEYS = 14,
    MIN_KEYS = 7,
    STRIDE = 16,
    MAX_NODES = 2048,
    MAX_VERS = 8192,
    NUM_SNAPS = 8,
    VACUUM_BATCH = 96,
    INF_TS = 1000000000,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 26544357
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t root;
    int64_t node_count;
    int64_t ver_count;
    int64_t cur_ts;
    int64_t vac_cursor;
    int64_t *is_leaf;
    int64_t *nkeys;
    int64_t *next_leaf;
    int64_t *prev_leaf;
    int64_t *keys;
    int64_t *vals;
    int64_t *v_begin;
    int64_t *v_end;
    int64_t *v_val;
    int64_t *v_del;
    int64_t *v_prev;
    int64_t snap_ts[NUM_SNAPS];
    int64_t snap_lo[NUM_SNAPS];
    int64_t snap_hi[NUM_SNAPS];
    uint64_t snap_chk_hi[NUM_SNAPS];
    uint64_t snap_chk_lo[NUM_SNAPS];
    int64_t splits_leaf;
    int64_t splits_internal;
    int64_t rebal_borrows;
    int64_t rebal_merges;
    int64_t phys_deletes;
    int64_t pruned_vers;
    int64_t scans;
    int64_t scan_rows;
    int64_t scan_hops;
    int64_t updates;
    int64_t log_deletes;
    int64_t snap_checks;
    int64_t verify_err;
} DbState;

typedef struct {
    int64_t updates;
    int64_t log_deletes;
    int64_t phys_deletes;
    int64_t splits_leaf;
    int64_t splits_internal;
    int64_t rebal_borrows;
    int64_t rebal_merges;
    int64_t pruned_vers;
    int64_t scans;
    int64_t scan_rows;
    int64_t scan_hops;
    int64_t snap_checks;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)M31;
}

static inline U64 fnv_init(void) {
    U64 h = {FNV_INIT_HI, FNV_INIT_LO};
    return h;
}

static inline U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t x = h.lo ^ ((uv >> (k * 8)) & 255ULL);
        uint64_t nh = (h.hi * 435ULL + ((x * 435ULL) >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = (x * 435ULL) & M32;
    }
    return h;
}

static inline int64_t leaf_lower_bound(const int64_t *keys, int64_t base, int64_t n, int64_t key) {
    int64_t lo = 0;
    int64_t hi = n;
    while (lo < hi) {
        int64_t mid = (lo + hi) >> 1;
        if (keys[base + mid] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static inline int64_t internal_child_idx(const int64_t *keys, int64_t base, int64_t n, int64_t key) {
    int64_t lo = 0;
    int64_t hi = n;
    while (lo < hi) {
        int64_t mid = (lo + hi) >> 1;
        if (keys[base + mid] <= key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static int64_t alloc_version(DbState *db, int64_t bts, int64_t ets, int64_t val, int64_t del, int64_t prev) {
    int64_t idx = db->ver_count;
    db->ver_count = idx + 1;
    db->v_begin[idx] = bts;
    db->v_end[idx] = ets;
    db->v_val[idx] = val;
    db->v_del[idx] = del;
    db->v_prev[idx] = prev;
    return idx;
}

static int64_t descend_path(const DbState *db, int64_t key, int64_t *pnode, int64_t *pidx) {
    int64_t cur = db->root;
    int64_t depth = 0;
    while (db->is_leaf[cur] == 0) {
        int64_t b = cur << 4;
        int64_t ci = internal_child_idx(db->keys, b, db->nkeys[cur], key);
        pnode[depth] = cur;
        pidx[depth] = ci;
        cur = db->vals[b + ci];
        depth += 1;
    }
    pnode[depth] = cur;
    return depth;
}

static void btree_insert_new(DbState *db, int64_t key, int64_t head_ver, const int64_t *pnode, const int64_t *pidx, int64_t depth) {
    int64_t leaf = pnode[depth];
    int64_t lb = leaf << 4;
    int64_t n = db->nkeys[leaf];
    int64_t pos = leaf_lower_bound(db->keys, lb, n, key);
    for (int64_t i = n; i > pos; --i) {
        db->keys[lb + i] = db->keys[lb + i - 1];
        db->vals[lb + i] = db->vals[lb + i - 1];
    }
    db->keys[lb + pos] = key;
    db->vals[lb + pos] = head_ver;
    int64_t n1 = n + 1;
    db->nkeys[leaf] = n1;
    if (n1 <= MAX_KEYS) {
        return;
    }

    /* Split leaf: 15 -> 7 left + 8 right */
    int64_t right = db->node_count;
    db->node_count = right + 1;
    int64_t rb = right << 4;
    db->is_leaf[right] = 1;
    db->nkeys[leaf] = 7;
    db->nkeys[right] = 8;
    for (int64_t i = 0; i < 8; ++i) {
        db->keys[rb + i] = db->keys[lb + 7 + i];
        db->vals[rb + i] = db->vals[lb + 7 + i];
    }
    int64_t old_next = db->next_leaf[leaf];
    db->next_leaf[right] = old_next;
    db->prev_leaf[right] = leaf;
    db->next_leaf[leaf] = right;
    if (old_next != -1) {
        db->prev_leaf[old_next] = right;
    }
    db->splits_leaf += 1;

    int64_t prom_key = db->keys[rb + 0];
    int64_t prom_right = right;
    int64_t d = depth - 1;
    while (d >= 0) {
        int64_t par = pnode[d];
        int64_t ci = pidx[d];
        int64_t pb = par << 4;
        int64_t pn = db->nkeys[par];
        for (int64_t i = pn; i > ci; --i) {
            db->keys[pb + i] = db->keys[pb + i - 1];
            db->vals[pb + i + 1] = db->vals[pb + i];
        }
        db->keys[pb + ci] = prom_key;
        db->vals[pb + ci + 1] = prom_right;
        int64_t pn1 = pn + 1;
        db->nkeys[par] = pn1;
        if (pn1 <= MAX_KEYS) {
            return;
        }
        /* Split internal: 15 keys, 16 children -> 7 left + mid + 7 right */
        int64_t rnode = db->node_count;
        db->node_count = rnode + 1;
        int64_t rnb = rnode << 4;
        int64_t mid_key = db->keys[pb + 7];
        db->is_leaf[rnode] = 0;
        db->next_leaf[rnode] = -1;
        db->prev_leaf[rnode] = -1;
        db->nkeys[par] = 7;
        db->nkeys[rnode] = 7;
        for (int64_t i = 0; i < 7; ++i) {
            db->keys[rnb + i] = db->keys[pb + 8 + i];
        }
        for (int64_t i = 0; i < 8; ++i) {
            db->vals[rnb + i] = db->vals[pb + 8 + i];
        }
        db->splits_internal += 1;
        prom_key = mid_key;
        prom_right = rnode;
        d -= 1;
    }

    int64_t nr = db->node_count;
    db->node_count = nr + 1;
    int64_t nrb = nr << 4;
    db->is_leaf[nr] = 0;
    db->nkeys[nr] = 1;
    db->next_leaf[nr] = -1;
    db->prev_leaf[nr] = -1;
    db->keys[nrb + 0] = prom_key;
    db->vals[nrb + 0] = db->root;
    db->vals[nrb + 1] = prom_right;
    db->root = nr;
}

static void mvcc_upsert(DbState *db, int64_t key, int64_t val, int64_t ts) {
    int64_t pnode[16];
    int64_t pidx[16];
    int64_t depth = descend_path(db, key, pnode, pidx);
    int64_t leaf = pnode[depth];
    int64_t lb = leaf << 4;
    int64_t n = db->nkeys[leaf];
    int64_t pos = leaf_lower_bound(db->keys, lb, n, key);
    if (pos < n && db->keys[lb + pos] == key) {
        int64_t old_head = db->vals[lb + pos];
        db->v_end[old_head] = ts;
        int64_t nv = alloc_version(db, ts, INF_TS, val, 0, old_head);
        db->vals[lb + pos] = nv;
    } else {
        int64_t nv = alloc_version(db, ts, INF_TS, val, 0, -1);
        btree_insert_new(db, key, nv, pnode, pidx, depth);
    }
    db->updates += 1;
}

static void mvcc_logical_delete(DbState *db, int64_t key, int64_t ts) {
    int64_t pnode[16];
    int64_t pidx[16];
    int64_t depth = descend_path(db, key, pnode, pidx);
    int64_t leaf = pnode[depth];
    int64_t lb = leaf << 4;
    int64_t n = db->nkeys[leaf];
    int64_t pos = leaf_lower_bound(db->keys, lb, n, key);
    if (pos < n && db->keys[lb + pos] == key) {
        int64_t old_head = db->vals[lb + pos];
        if (db->v_del[old_head] == 0) {
            db->v_end[old_head] = ts;
            int64_t nv = alloc_version(db, ts, INF_TS, 0, 1, old_head);
            db->vals[lb + pos] = nv;
            db->log_deletes += 1;
        }
    }
}

static void remove_parent_entry(DbState *db, int64_t par, int64_t sep_idx) {
    int64_t pb = par << 4;
    int64_t pn = db->nkeys[par];
    for (int64_t i = sep_idx; i < pn - 1; ++i) {
        db->keys[pb + i] = db->keys[pb + i + 1];
        db->vals[pb + i + 1] = db->vals[pb + i + 2];
    }
    db->nkeys[par] = pn - 1;
}

static void btree_physical_delete(DbState *db, int64_t key) {
    int64_t pnode[16];
    int64_t pidx[16];
    int64_t depth = descend_path(db, key, pnode, pidx);
    int64_t leaf = pnode[depth];
    int64_t lb = leaf << 4;
    int64_t n = db->nkeys[leaf];
    int64_t pos = leaf_lower_bound(db->keys, lb, n, key);
    if (pos >= n || db->keys[lb + pos] != key) {
        return;
    }
    for (int64_t i = pos; i < n - 1; ++i) {
        db->keys[lb + i] = db->keys[lb + i + 1];
        db->vals[lb + i] = db->vals[lb + i + 1];
    }
    db->nkeys[leaf] = n - 1;
    db->phys_deletes += 1;

    int64_t d = depth;
    while (d > 0) {
        int64_t node = pnode[d];
        int64_t nn = db->nkeys[node];
        if (nn >= MIN_KEYS) {
            break;
        }
        int64_t par = pnode[d - 1];
        int64_t ci = pidx[d - 1];
        int64_t pb = par << 4;
        int64_t pn = db->nkeys[par];
        int64_t nb = node << 4;
        int64_t lsib = (ci > 0) ? db->vals[pb + ci - 1] : -1;
        int64_t rsib = (ci < pn) ? db->vals[pb + ci + 1] : -1;

        if (db->is_leaf[node] == 1) {
            if (lsib != -1 && db->nkeys[lsib] > MIN_KEYS) {
                int64_t lsb = lsib << 4;
                int64_t ln = db->nkeys[lsib];
                for (int64_t i = nn; i > 0; --i) {
                    db->keys[nb + i] = db->keys[nb + i - 1];
                    db->vals[nb + i] = db->vals[nb + i - 1];
                }
                db->keys[nb + 0] = db->keys[lsb + ln - 1];
                db->vals[nb + 0] = db->vals[lsb + ln - 1];
                db->nkeys[lsib] = ln - 1;
                db->nkeys[node] = nn + 1;
                db->keys[pb + ci - 1] = db->keys[nb + 0];
                db->rebal_borrows += 1;
                break;
            } else if (rsib != -1 && db->nkeys[rsib] > MIN_KEYS) {
                int64_t rsb = rsib << 4;
                int64_t rn = db->nkeys[rsib];
                db->keys[nb + nn] = db->keys[rsb + 0];
                db->vals[nb + nn] = db->vals[rsb + 0];
                for (int64_t i = 0; i < rn - 1; ++i) {
                    db->keys[rsb + i] = db->keys[rsb + i + 1];
                    db->vals[rsb + i] = db->vals[rsb + i + 1];
                }
                db->nkeys[node] = nn + 1;
                db->nkeys[rsib] = rn - 1;
                db->keys[pb + ci] = db->keys[rsb + 0];
                db->rebal_borrows += 1;
                break;
            } else {
                int64_t dst = (lsib != -1) ? lsib : node;
                int64_t src = (lsib != -1) ? node : rsib;
                int64_t sep_idx = (lsib != -1) ? (ci - 1) : ci;
                int64_t db_base = dst << 4;
                int64_t sb_base = src << 4;
                int64_t dn = db->nkeys[dst];
                int64_t sn = db->nkeys[src];
                for (int64_t i = 0; i < sn; ++i) {
                    db->keys[db_base + dn + i] = db->keys[sb_base + i];
                    db->vals[db_base + dn + i] = db->vals[sb_base + i];
                }
                db->nkeys[dst] = dn + sn;
                db->nkeys[src] = 0;
                int64_t nxt = db->next_leaf[src];
                db->next_leaf[dst] = nxt;
                if (nxt != -1) {
                    db->prev_leaf[nxt] = dst;
                }
                remove_parent_entry(db, par, sep_idx);
                db->rebal_merges += 1;
            }
        } else {
            if (lsib != -1 && db->nkeys[lsib] > MIN_KEYS) {
                int64_t lsb = lsib << 4;
                int64_t ln = db->nkeys[lsib];
                for (int64_t i = nn; i > 0; --i) {
                    db->keys[nb + i] = db->keys[nb + i - 1];
                }
                for (int64_t i = nn + 1; i > 0; --i) {
                    db->vals[nb + i] = db->vals[nb + i - 1];
                }
                db->keys[nb + 0] = db->keys[pb + ci - 1];
                db->vals[nb + 0] = db->vals[lsb + ln];
                db->keys[pb + ci - 1] = db->keys[lsb + ln - 1];
                db->nkeys[lsib] = ln - 1;
                db->nkeys[node] = nn + 1;
                db->rebal_borrows += 1;
                break;
            } else if (rsib != -1 && db->nkeys[rsib] > MIN_KEYS) {
                int64_t rsb = rsib << 4;
                int64_t rn = db->nkeys[rsib];
                db->keys[nb + nn] = db->keys[pb + ci];
                db->vals[nb + nn + 1] = db->vals[rsb + 0];
                db->keys[pb + ci] = db->keys[rsb + 0];
                for (int64_t i = 0; i < rn - 1; ++i) {
                    db->keys[rsb + i] = db->keys[rsb + i + 1];
                }
                for (int64_t i = 0; i < rn; ++i) {
                    db->vals[rsb + i] = db->vals[rsb + i + 1];
                }
                db->nkeys[node] = nn + 1;
                db->nkeys[rsib] = rn - 1;
                db->rebal_borrows += 1;
                break;
            } else {
                int64_t dst = (lsib != -1) ? lsib : node;
                int64_t src = (lsib != -1) ? node : rsib;
                int64_t sep_idx = (lsib != -1) ? (ci - 1) : ci;
                int64_t db_base = dst << 4;
                int64_t sb_base = src << 4;
                int64_t dn = db->nkeys[dst];
                int64_t sn = db->nkeys[src];
                db->keys[db_base + dn] = db->keys[pb + sep_idx];
                for (int64_t i = 0; i < sn; ++i) {
                    db->keys[db_base + dn + 1 + i] = db->keys[sb_base + i];
                }
                for (int64_t i = 0; i <= sn; ++i) {
                    db->vals[db_base + dn + 1 + i] = db->vals[sb_base + i];
                }
                db->nkeys[dst] = dn + 1 + sn;
                db->nkeys[src] = 0;
                remove_parent_entry(db, par, sep_idx);
                db->rebal_merges += 1;
            }
        }
        d -= 1;
    }

    if (db->is_leaf[db->root] == 0 && db->nkeys[db->root] == 0) {
        db->root = db->vals[db->root << 4];
    }
}

typedef struct {
    int64_t rows;
    int64_t hops;
    U64 h;
} ScanRes;

static ScanRes mvcc_range_scan(const DbState *db, int64_t lo_key, int64_t hi_key, int64_t snap_ts) {
    int64_t cur = db->root;
    while (db->is_leaf[cur] == 0) {
        int64_t b = cur << 4;
        int64_t ci = internal_child_idx(db->keys, b, db->nkeys[cur], lo_key);
        cur = db->vals[b + ci];
    }
    int64_t b = cur << 4;
    int64_t idx = leaf_lower_bound(db->keys, b, db->nkeys[cur], lo_key);

    ScanRes res;
    res.rows = 0;
    res.hops = 0;
    res.h = fnv_init();

    int64_t leaf = cur;
    int64_t done = 0;
    while (leaf != -1 && done == 0) {
        int64_t lb = leaf << 4;
        int64_t n = db->nkeys[leaf];
        while (idx < n && done == 0) {
            int64_t k = db->keys[lb + idx];
            if (k > hi_key) {
                done = 1;
            } else {
                int64_t v = db->vals[lb + idx];
                int64_t found_v = -1;
                while (v != -1 && found_v == -1) {
                    res.hops += 1;
                    if (db->v_begin[v] <= snap_ts && snap_ts < db->v_end[v]) {
                        found_v = v;
                    } else {
                        v = db->v_prev[v];
                    }
                }
                if (found_v != -1 && db->v_del[found_v] == 0) {
                    res.rows += 1;
                    res.h = fnv_i64(res.h, k);
                    res.h = fnv_i64(res.h, db->v_val[found_v]);
                }
                idx += 1;
            }
        }
        if (done == 0) {
            leaf = db->next_leaf[leaf];
            idx = 0;
        }
    }
    res.h = fnv_i64(res.h, res.rows);
    return res;
}

static void mvcc_vacuum_batch(DbState *db) {
    int64_t min_snap = db->cur_ts;
    for (int64_t i = 0; i < NUM_SNAPS; ++i) {
        if (db->snap_ts[i] < min_snap) {
            min_snap = db->snap_ts[i];
        }
    }

    int64_t start_key = db->vac_cursor;
    int64_t end_key = start_key + VACUUM_BATCH - 1;
    db->vac_cursor = (start_key + VACUUM_BATCH) % KEY_SPACE;

    int64_t del_keys[VACUUM_BATCH + 4];
    int64_t del_cnt = 0;

    int64_t cur = db->root;
    while (db->is_leaf[cur] == 0) {
        int64_t b = cur << 4;
        int64_t ci = internal_child_idx(db->keys, b, db->nkeys[cur], start_key);
        cur = db->vals[b + ci];
    }
    int64_t idx = leaf_lower_bound(db->keys, cur << 4, db->nkeys[cur], start_key);

    int64_t leaf = cur;
    int64_t done = 0;
    while (leaf != -1 && done == 0) {
        int64_t lb = leaf << 4;
        int64_t n = db->nkeys[leaf];
        while (idx < n && done == 0) {
            int64_t k = db->keys[lb + idx];
            if (k > end_key) {
                done = 1;
            } else {
                int64_t head = db->vals[lb + idx];
                int64_t prev_keep = head;
                int64_t v = db->v_prev[head];
                while (v != -1) {
                    if (db->v_end[v] <= min_snap) {
                        int64_t cnt = 0;
                        int64_t t = v;
                        while (t != -1) {
                            cnt += 1;
                            t = db->v_prev[t];
                        }
                        db->v_prev[prev_keep] = -1;
                        db->pruned_vers += cnt;
                        break;
                    }
                    prev_keep = v;
                    v = db->v_prev[v];
                }
                if (db->v_del[head] == 1 && db->v_begin[head] <= min_snap && db->v_prev[head] == -1) {
                    if (del_cnt < VACUUM_BATCH) {
                        del_keys[del_cnt] = k;
                        del_cnt += 1;
                    }
                }
                idx += 1;
            }
        }
        if (done == 0) {
            leaf = db->next_leaf[leaf];
            idx = 0;
        }
    }

    for (int64_t i = 0; i < del_cnt; ++i) {
        btree_physical_delete(db, del_keys[i]);
    }
}

static int64_t verify_btree_invariants(const DbState *db) {
    int64_t err = 0;
    int64_t stk_node[64];
    int64_t stk_lo[64];
    int64_t stk_hi[64];
    int64_t stk_dep[64];
    int64_t sp = 1;
    stk_node[0] = db->root;
    stk_lo[0] = -1;
    stk_hi[0] = KEY_SPACE + 1;
    stk_dep[0] = 0;

    int64_t leaf_depth = -1;
    int64_t dfs_leaves = 0;
    int64_t dfs_keys = 0;

    while (sp > 0) {
        sp -= 1;
        int64_t u = stk_node[sp];
        int64_t lo = stk_lo[sp];
        int64_t hi = stk_hi[sp];
        int64_t dep = stk_dep[sp];
        int64_t n = db->nkeys[u];
        int64_t ub = u << 4;

        if (n > MAX_KEYS) {
            err += 1;
        }
        if (u != db->root && n < MIN_KEYS) {
            err += 1;
        }
        for (int64_t i = 0; i < n; ++i) {
            int64_t k = db->keys[ub + i];
            if (k < lo || k >= hi) {
                err += 1;
            }
            if (i > 0 && db->keys[ub + i - 1] >= k) {
                err += 1;
            }
        }
        if (db->is_leaf[u] == 1) {
            if (leaf_depth == -1) {
                leaf_depth = dep;
            } else if (leaf_depth != dep) {
                err += 1;
            }
            dfs_leaves += 1;
            dfs_keys += n;
        } else {
            for (int64_t i = n; i >= 0; --i) {
                int64_t clo = (i == 0) ? lo : db->keys[ub + i - 1];
                int64_t chi = (i == n) ? hi : db->keys[ub + i];
                stk_node[sp] = db->vals[ub + i];
                stk_lo[sp] = clo;
                stk_hi[sp] = chi;
                stk_dep[sp] = dep + 1;
                sp += 1;
            }
        }
    }

    int64_t cur = db->root;
    while (db->is_leaf[cur] == 0) {
        cur = db->vals[cur << 4];
    }
    if (db->prev_leaf[cur] != -1) {
        err += 1;
    }
    int64_t chain_leaves = 0;
    int64_t chain_keys = 0;
    int64_t prev_k = -1;
    int64_t prev_l = -1;
    while (cur != -1) {
        if (db->prev_leaf[cur] != prev_l) {
            err += 1;
        }
        int64_t cb = cur << 4;
        int64_t cn = db->nkeys[cur];
        for (int64_t i = 0; i < cn; ++i) {
            int64_t k = db->keys[cb + i];
            if (k <= prev_k) {
                err += 1;
            }
            prev_k = k;
        }
        chain_leaves += 1;
        chain_keys += cn;
        prev_l = cur;
        cur = db->next_leaf[cur];
    }
    if (chain_leaves != dfs_leaves || chain_keys != dfs_keys) {
        err += 1;
    }
    return err;
}

static void run_round(int64_t round_idx, BenchSummary *sum) {
    DbState db;
    memset(&db, 0, sizeof(db));
    db.root = 0;
    db.node_count = 1;
    db.ver_count = 0;
    db.cur_ts = 1;
    db.vac_cursor = 0;

    db.is_leaf = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    db.nkeys = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    db.next_leaf = (int64_t *)malloc((size_t)MAX_NODES * sizeof(int64_t));
    db.prev_leaf = (int64_t *)malloc((size_t)MAX_NODES * sizeof(int64_t));
    db.keys = (int64_t *)calloc((size_t)(MAX_NODES * STRIDE), sizeof(int64_t));
    db.vals = (int64_t *)calloc((size_t)(MAX_NODES * STRIDE), sizeof(int64_t));
    db.v_begin = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    db.v_end = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    db.v_val = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    db.v_del = (int64_t *)calloc((size_t)MAX_VERS, sizeof(int64_t));
    db.v_prev = (int64_t *)malloc((size_t)MAX_VERS * sizeof(int64_t));

    for (int64_t i = 0; i < MAX_NODES; ++i) {
        db.next_leaf[i] = -1;
        db.prev_leaf[i] = -1;
    }
    for (int64_t i = 0; i < MAX_VERS; ++i) {
        db.v_prev[i] = -1;
    }
    db.is_leaf[0] = 1;

    int64_t s = lcg_next((SEED_BASE + round_idx * SEED_STRIDE) & (int64_t)M31);

    for (int64_t i = 0; i < INIT_INSERTS; ++i) {
        s = lcg_next(s);
        int64_t k = (s >> 7) % KEY_SPACE;
        s = lcg_next(s);
        int64_t v = (s >> 4) & 1048575;
        db.cur_ts += 1;
        mvcc_upsert(&db, k, v, db.cur_ts);
    }

    for (int64_t i = 0; i < NUM_SNAPS; ++i) {
        s = lcg_next(s);
        int64_t lo = (s >> 7) % (KEY_SPACE - 256);
        int64_t hi = lo + 128 + ((s >> 19) & 127);
        db.snap_ts[i] = db.cur_ts;
        db.snap_lo[i] = lo;
        db.snap_hi[i] = hi;
        ScanRes sr = mvcc_range_scan(&db, lo, hi, db.cur_ts);
        db.snap_chk_hi[i] = sr.h.hi;
        db.snap_chk_lo[i] = sr.h.lo;
    }

    U64 rh = sum->h;

    for (int64_t op = 0; op < OPS_PER_ROUND; ++op) {
        s = lcg_next(s);
        int64_t kind = (s >> 8) % 100;
        if (kind < 32) {
            s = lcg_next(s);
            int64_t k = (s >> 7) % KEY_SPACE;
            s = lcg_next(s);
            int64_t v = (s >> 4) & 1048575;
            db.cur_ts += 1;
            mvcc_upsert(&db, k, v, db.cur_ts);
        } else if (kind < 52) {
            s = lcg_next(s);
            int64_t k = (s >> 7) % KEY_SPACE;
            db.cur_ts += 1;
            mvcc_logical_delete(&db, k, db.cur_ts);
        } else if (kind < 88) {
            s = lcg_next(s);
            int64_t slot = (s >> 5) % (NUM_SNAPS + 1);
            int64_t sts = (slot < NUM_SNAPS) ? db.snap_ts[slot] : db.cur_ts;
            s = lcg_next(s);
            int64_t lo = (s >> 7) % (KEY_SPACE - 192);
            int64_t hi = lo + 64 + ((s >> 19) & 127);
            ScanRes sr = mvcc_range_scan(&db, lo, hi, sts);
            db.scans += 1;
            db.scan_rows += sr.rows;
            db.scan_hops += sr.hops;
            rh = fnv_i64(rh, (int64_t)sr.h.hi);
            rh = fnv_i64(rh, (int64_t)sr.h.lo);
        } else if (kind < 94) {
            s = lcg_next(s);
            int64_t slot = (s >> 7) % NUM_SNAPS;
            ScanRes chk = mvcc_range_scan(&db, db.snap_lo[slot], db.snap_hi[slot], db.snap_ts[slot]);
            db.snap_checks += 1;
            if (chk.h.hi != db.snap_chk_hi[slot] || chk.h.lo != db.snap_chk_lo[slot]) {
                db.verify_err += 1;
            }
            s = lcg_next(s);
            int64_t nlo = (s >> 7) % (KEY_SPACE - 256);
            int64_t nhi = nlo + 128 + ((s >> 19) & 127);
            db.snap_ts[slot] = db.cur_ts;
            db.snap_lo[slot] = nlo;
            db.snap_hi[slot] = nhi;
            ScanRes nr = mvcc_range_scan(&db, nlo, nhi, db.cur_ts);
            db.snap_chk_hi[slot] = nr.h.hi;
            db.snap_chk_lo[slot] = nr.h.lo;
        } else {
            mvcc_vacuum_batch(&db);
        }
    }

    for (int64_t i = 0; i < NUM_SNAPS; ++i) {
        ScanRes chk = mvcc_range_scan(&db, db.snap_lo[i], db.snap_hi[i], db.snap_ts[i]);
        db.snap_checks += 1;
        if (chk.h.hi != db.snap_chk_hi[i] || chk.h.lo != db.snap_chk_lo[i]) {
            db.verify_err += 1;
        }
    }
    db.verify_err += verify_btree_invariants(&db);

    sum->updates += db.updates;
    sum->log_deletes += db.log_deletes;
    sum->phys_deletes += db.phys_deletes;
    sum->splits_leaf += db.splits_leaf;
    sum->splits_internal += db.splits_internal;
    sum->rebal_borrows += db.rebal_borrows;
    sum->rebal_merges += db.rebal_merges;
    sum->pruned_vers += db.pruned_vers;
    sum->scans += db.scans;
    sum->scan_rows += db.scan_rows;
    sum->scan_hops += db.scan_hops;
    sum->snap_checks += db.snap_checks;
    sum->verify_err += db.verify_err;
    sum->h = rh;

    free(db.is_leaf);
    free(db.nkeys);
    free(db.next_leaf);
    free(db.prev_leaf);
    free(db.keys);
    free(db.vals);
    free(db.v_begin);
    free(db.v_end);
    free(db.v_val);
    free(db.v_del);
    free(db.v_prev);
}

static int64_t parse_pos_int(const char *s) {
    if (!s || s[0] == '\0') {
        return 0;
    }
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int64_t b = (int64_t)(unsigned char)s[i] - 48;
        if (b < 0 || b > 9 || a > 1000000) {
            return 0;
        }
        a = a * 10 + b;
    }
    return (a > 0 && a <= 1000000) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 0; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_rounds = (int64_t)BASE_ROUNDS * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t r = 0; r < total_rounds; ++r) {
        run_round(r, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_rounds);
    hf = fnv_i64(hf, sum.updates);
    hf = fnv_i64(hf, sum.log_deletes);
    hf = fnv_i64(hf, sum.phys_deletes);
    hf = fnv_i64(hf, sum.splits_leaf);
    hf = fnv_i64(hf, sum.splits_internal);
    hf = fnv_i64(hf, sum.rebal_borrows);
    hf = fnv_i64(hf, sum.rebal_merges);
    hf = fnv_i64(hf, sum.pruned_vers);
    hf = fnv_i64(hf, sum.scans);
    hf = fnv_i64(hf, sum.scan_rows);
    hf = fnv_i64(hf, sum.scan_hops);

    int64_t ok = (sum.verify_err == 0 && sum.splits_leaf > 0 && sum.splits_internal > 0 &&
                  sum.phys_deletes > 0 && (sum.rebal_borrows + sum.rebal_merges) > 0 &&
                  sum.pruned_vers > 0 && sum.snap_checks > 0)
                     ? 1
                     : 0;

    printf(
        "db_btree_mvcc_range_scan scale=%" PRId64 " rounds=%" PRId64
        " updates=%" PRId64 " log_del=%" PRId64 " phys_del=%" PRId64
        " splits_l=%" PRId64 " splits_i=%" PRId64
        " borrows=%" PRId64 " merges=%" PRId64 " pruned=%" PRId64
        " scans=%" PRId64 " rows=%" PRId64 " hops=%" PRId64
        " snap_chk=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_rounds,
        sum.updates,
        sum.log_deletes,
        sum.phys_deletes,
        sum.splits_leaf,
        sum.splits_internal,
        sum.rebal_borrows,
        sum.rebal_merges,
        sum.pruned_vers,
        sum.scans,
        sum.scan_rows,
        sum.scan_hops,
        sum.snap_checks,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
