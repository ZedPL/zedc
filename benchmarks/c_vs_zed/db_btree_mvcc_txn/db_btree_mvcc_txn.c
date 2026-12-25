/*
 * Deterministic Order-16 B+Tree with MVCC Version Chains & Snapshot-Isolated
 * Transactions Benchmark (C99 Reference).
 *
 * Exercises:
 *   1. Order-16 B+Tree (max 15 keys, 16 children, linked leaf pages) with
 *      preemptive top-down leaf and internal node splits.
 *   2. MVCC version chains (value, commit_ts, txn_id, tombstone flag, prev)
 *      stored in a fixed-capacity arena with free-list recycling.
 *   3. Snapshot-isolated read-only point/range transactions, overlapping
 *      long-running snapshot readers with live invariant verification, and
 *      read-write transactions with first-committer-wins conflict detection.
 *   4. Watermark-based garbage collection of obsolete versions older than the
 *      oldest active snapshot.
 *   5. 64-bit FNV-1a checksum over all leaf version chains and counters,
 *      100% bit-identical to Pure-Zed db_btree_mvcc_txn.zed at 1x & 8x scales.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    MAX_KEYS = 15,
    MAX_NODES = 2048,
    MAX_VERS = 65536,
    MAX_SNAPS = 8,
    KEY_MASK = 8191,
    HOT_MASK = 255,
    TXNS_PER_SCALE = 16000
};

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t *meta;
    int64_t *keys;
    int64_t *vals;
    int64_t *ver;
    int64_t *snaps;
    int64_t st[20];
} Db;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        int64_t x = lo ^ ((v >> (k * 8)) & 255LL);
        int64_t p = x * 435LL;
        int64_t nhi = (hi * 435LL + (x & 16777215LL) * 256LL + (p >> 32)) & 4294967295LL;
        hi = nhi;
        lo = p & 4294967295LL;
    }
    Hash64 out = {hi, lo};
    return out;
}

static int64_t parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) return 1;
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 100000) ? acc : 1;
}

static void db_init(Db *db, int64_t seed0) {
    db->meta = (int64_t *)calloc((size_t)MAX_NODES * 3, sizeof(int64_t));
    db->keys = (int64_t *)calloc((size_t)MAX_NODES * 16, sizeof(int64_t));
    db->vals = (int64_t *)malloc((size_t)MAX_NODES * 16 * sizeof(int64_t));
    db->ver = (int64_t *)calloc((size_t)MAX_VERS * 5, sizeof(int64_t));
    db->snaps = (int64_t *)calloc((size_t)MAX_SNAPS * 5, sizeof(int64_t));
    for (int64_t i = 0; i < MAX_NODES * 16; i++) db->vals[i] = -1;
    for (int i = 0; i < 20; i++) db->st[i] = 0;

    db->meta[0] = 1;
    db->meta[1] = 0;
    db->meta[2] = -1;

    db->st[0] = 0;
    db->st[1] = 1;
    db->st[2] = 0;
    db->st[3] = 0;
    db->st[4] = 0;
    db->st[5] = -1;
    db->st[14] = 1;
    db->st[15] = seed0;
}

static void db_free(Db *db) {
    free(db->meta);
    free(db->keys);
    free(db->vals);
    free(db->ver);
    free(db->snaps);
}

static int64_t alloc_ver(Db *db, int64_t val, int64_t cts, int64_t tx, int64_t is_del, int64_t prev) {
    int64_t nv = -1;
    if (db->st[5] >= 0) {
        nv = db->st[5];
        db->st[5] = db->ver[nv * 5 + 4];
    } else {
        int64_t vc = db->st[4];
        if (vc >= MAX_VERS) return -1;
        db->st[4] = vc + 1;
        nv = vc;
    }
    int64_t b = nv * 5;
    db->ver[b + 0] = val;
    db->ver[b + 1] = cts;
    db->ver[b + 2] = tx;
    db->ver[b + 3] = is_del;
    db->ver[b + 4] = prev;
    return nv;
}

static void split_child(Db *db, int64_t parent, int64_t ci) {
    int64_t ch = db->vals[parent * 16 + ci];
    int64_t right = db->st[1];
    if (right >= MAX_NODES) return;
    db->st[1] = right + 1;
    int64_t sep = 0;

    if (db->meta[ch * 3] == 1) {
        db->meta[right * 3 + 0] = 1;
        db->meta[right * 3 + 1] = 7;
        db->meta[right * 3 + 2] = db->meta[ch * 3 + 2];
        db->meta[ch * 3 + 1] = 8;
        db->meta[ch * 3 + 2] = right;
        for (int64_t i = 0; i < 7; i++) {
            db->keys[right * 16 + i] = db->keys[ch * 16 + 8 + i];
            db->vals[right * 16 + i] = db->vals[ch * 16 + 8 + i];
        }
        sep = db->keys[right * 16];
        db->st[6] += 1;
    } else {
        sep = db->keys[ch * 16 + 7];
        db->meta[right * 3 + 0] = 0;
        db->meta[right * 3 + 1] = 7;
        db->meta[right * 3 + 2] = -1;
        db->meta[ch * 3 + 1] = 7;
        for (int64_t i = 0; i < 7; i++) {
            db->keys[right * 16 + i] = db->keys[ch * 16 + 8 + i];
        }
        for (int64_t i = 0; i < 8; i++) {
            db->vals[right * 16 + i] = db->vals[ch * 16 + 8 + i];
        }
        db->st[7] += 1;
    }

    int64_t pn = db->meta[parent * 3 + 1];
    for (int64_t j = pn - 1; j >= ci; j--) {
        db->keys[parent * 16 + j + 1] = db->keys[parent * 16 + j];
    }
    for (int64_t j = pn; j >= ci + 1; j--) {
        db->vals[parent * 16 + j + 1] = db->vals[parent * 16 + j];
    }
    db->keys[parent * 16 + ci] = sep;
    db->vals[parent * 16 + ci + 1] = right;
    db->meta[parent * 3 + 1] = pn + 1;
}

static int64_t btree_find_leaf(const Db *db, int64_t key) {
    int64_t cur = db->st[0];
    while (db->meta[cur * 3] == 0) {
        int64_t n = db->meta[cur * 3 + 1];
        int64_t i = 0;
        while (i < n && key >= db->keys[cur * 16 + i]) i++;
        cur = db->vals[cur * 16 + i];
    }
    return cur;
}

static int64_t btree_get_head(const Db *db, int64_t key) {
    int64_t leaf = btree_find_leaf(db, key);
    int64_t n = db->meta[leaf * 3 + 1];
    int64_t lo = 0;
    int64_t hi = n;
    while (lo < hi) {
        int64_t mid = (lo + hi) >> 1;
        int64_t mk = db->keys[leaf * 16 + mid];
        if (mk < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if (lo < n && db->keys[leaf * 16 + lo] == key) {
        return db->vals[leaf * 16 + lo];
    }
    return -1;
}

static void btree_put_head(Db *db, int64_t key, int64_t ver_id) {
    int64_t root = db->st[0];
    if (db->meta[root * 3 + 1] == MAX_KEYS && db->st[1] < MAX_NODES) {
        int64_t nr = db->st[1];
        db->st[1] = nr + 1;
        db->meta[nr * 3 + 0] = 0;
        db->meta[nr * 3 + 1] = 0;
        db->meta[nr * 3 + 2] = -1;
        db->vals[nr * 16] = root;
        db->st[0] = nr;
        split_child(db, nr, 0);
    }

    int64_t cur = db->st[0];
    while (db->meta[cur * 3] == 0) {
        int64_t n = db->meta[cur * 3 + 1];
        int64_t ci = 0;
        while (ci < n && key >= db->keys[cur * 16 + ci]) ci++;
        int64_t ch = db->vals[cur * 16 + ci];
        if (db->meta[ch * 3 + 1] == MAX_KEYS && db->st[1] < MAX_NODES) {
            split_child(db, cur, ci);
            if (key >= db->keys[cur * 16 + ci]) ci++;
            ch = db->vals[cur * 16 + ci];
        }
        cur = ch;
    }

    int64_t n = db->meta[cur * 3 + 1];
    int64_t pos = 0;
    while (pos < n && db->keys[cur * 16 + pos] < key) pos++;
    if (pos < n && db->keys[cur * 16 + pos] == key) {
        db->vals[cur * 16 + pos] = ver_id;
        return;
    }
    if (n >= MAX_KEYS) return;
    for (int64_t j = n - 1; j >= pos; j--) {
        db->keys[cur * 16 + j + 1] = db->keys[cur * 16 + j];
        db->vals[cur * 16 + j + 1] = db->vals[cur * 16 + j];
    }
    db->keys[cur * 16 + pos] = key;
    db->vals[cur * 16 + pos] = ver_id;
    db->meta[cur * 3 + 1] = n + 1;
}

static int64_t mvcc_read_key(const Db *db, int64_t key, int64_t snap_ts, int64_t *found_out) {
    int64_t v = btree_get_head(db, key);
    while (v >= 0) {
        if (db->ver[v * 5 + 1] <= snap_ts) {
            if (db->ver[v * 5 + 3] == 0) {
                *found_out = 1;
                return db->ver[v * 5 + 0];
            }
            *found_out = 0;
            return 0;
        }
        v = db->ver[v * 5 + 4];
    }
    *found_out = 0;
    return 0;
}

static void mvcc_range_scan(const Db *db, int64_t lo_key, int64_t hi_key, int64_t snap_ts,
                            int64_t *rows_out, int64_t *sum_out, int64_t *dig_out) {
    int64_t leaf = btree_find_leaf(db, lo_key);
    int64_t rows = 0;
    int64_t sum = 0;
    int64_t dig = 0;
    int done = 0;
    while (leaf >= 0 && !done) {
        int64_t n = db->meta[leaf * 3 + 1];
        for (int64_t i = 0; i < n; i++) {
            int64_t k = db->keys[leaf * 16 + i];
            if (k < lo_key) continue;
            if (k > hi_key) {
                done = 1;
                break;
            }
            int64_t v = db->vals[leaf * 16 + i];
            while (v >= 0 && db->ver[v * 5 + 1] > snap_ts) {
                v = db->ver[v * 5 + 4];
            }
            if (v >= 0 && db->ver[v * 5 + 3] == 0) {
                int64_t val = db->ver[v * 5 + 0];
                rows += 1;
                sum += val;
                dig = (dig * 131LL + k * 17LL + val + 1LL) & 2147483647LL;
            }
        }
        if (!done) leaf = db->meta[leaf * 3 + 2];
    }
    *rows_out = rows;
    *sum_out = sum;
    *dig_out = dig;
}

static int64_t snap_probe_digest(const Db *db, int64_t snap_ts, int64_t lo_key,
                                 int64_t hi_key, int64_t pt_key) {
    int64_t found = 0;
    int64_t pval = mvcc_read_key(db, pt_key, snap_ts, &found);
    int64_t rows = 0;
    int64_t sum = 0;
    int64_t dig = 0;
    mvcc_range_scan(db, lo_key, hi_key, snap_ts, &rows, &sum, &dig);
    return (dig * 31LL + found * 997LL + pval + rows * 13LL) & 2147483647LL;
}

static int64_t compute_watermark(const Db *db) {
    int64_t wm = db->st[3];
    for (int64_t s = 0; s < MAX_SNAPS; s++) {
        int64_t ts = db->snaps[s * 5];
        if (ts > 0 && ts < wm) wm = ts;
    }
    return wm;
}

static void mvcc_gc(Db *db, int64_t watermark) {
    int64_t leaf = db->st[2];
    int64_t reclaimed = 0;
    while (leaf >= 0) {
        int64_t n = db->meta[leaf * 3 + 1];
        for (int64_t i = 0; i < n; i++) {
            int64_t v = db->vals[leaf * 16 + i];
            while (v >= 0 && db->ver[v * 5 + 1] > watermark) {
                v = db->ver[v * 5 + 4];
            }
            if (v >= 0) {
                int64_t obs = db->ver[v * 5 + 4];
                if (obs >= 0) {
                    db->ver[v * 5 + 4] = -1;
                    while (obs >= 0) {
                        int64_t nxt = db->ver[obs * 5 + 4];
                        db->ver[obs * 5 + 4] = db->st[5];
                        db->st[5] = obs;
                        reclaimed += 1;
                        obs = nxt;
                    }
                }
            }
        }
        leaf = db->meta[leaf * 3 + 2];
    }
    db->st[10] += reclaimed;
    db->st[19] += 1;
}

static void verify_and_close_snap(Db *db, int64_t slot) {
    int64_t b = slot * 5;
    int64_t ts = db->snaps[b + 0];
    if (ts <= 0) return;
    int64_t dig = snap_probe_digest(db, ts, db->snaps[b + 1], db->snaps[b + 2], db->snaps[b + 3]);
    if (dig == db->snaps[b + 4]) {
        db->st[16] += 1;
    } else {
        db->st[17] += 1;
    }
    db->snaps[b + 0] = 0;
}

static void rotate_snap(Db *db, int64_t slot) {
    verify_and_close_snap(db, slot);
    int64_t r1 = lcg_next(db->st[15]);
    int64_t r2 = lcg_next(r1);
    db->st[15] = r2;
    int64_t lo = (r1 >> 8) & (KEY_MASK - 127);
    int64_t hi = lo + 96;
    int64_t pk = (r2 >> 8) & HOT_MASK;
    int64_t ts = db->st[3];
    int64_t dig = snap_probe_digest(db, ts, lo, hi, pk);
    int64_t b = slot * 5;
    db->snaps[b + 0] = ts;
    db->snaps[b + 1] = lo;
    db->snaps[b + 2] = hi;
    db->snaps[b + 3] = pk;
    db->snaps[b + 4] = dig;
}

static void run_rw_txn(Db *db, int64_t op) {
    int64_t r0 = lcg_next(db->st[15]);
    int64_t r1 = lcg_next(r0);
    int64_t r2 = lcg_next(r1);
    int64_t r3 = lcg_next(r2);
    db->st[15] = r3;

    int64_t snap_ts = db->st[3];
    if (op == 3 || op == 7) {
        int64_t lag = 1 + ((r0 >> 8) & 3);
        snap_ts = (db->st[3] > lag) ? (db->st[3] - lag) : 1;
    }

    int64_t k0 = (r1 >> 8) & HOT_MASK;
    int64_t k1 = (r2 >> 8) & KEY_MASK;
    int64_t k2 = (r3 >> 8) & KEY_MASK;
    if (k1 == k0) k1 = (k1 + 1) & KEY_MASK;
    if (k2 == k0 || k2 == k1) k2 = (k2 + 2) & KEY_MASK;

    int64_t f0 = 0, f1 = 0, f2 = 0;
    int64_t v0 = mvcc_read_key(db, k0, snap_ts, &f0);
    int64_t v1 = mvcc_read_key(db, k1, snap_ts, &f1);
    int64_t v2 = mvcc_read_key(db, k2, snap_ts, &f2);
    db->st[11] += 3;

    int64_t h0 = btree_get_head(db, k0);
    int64_t h1 = btree_get_head(db, k1);
    int64_t h2 = btree_get_head(db, k2);
    int conflict = (h0 >= 0 && db->ver[h0 * 5 + 1] > snap_ts) ||
                   (h1 >= 0 && db->ver[h1 * 5 + 1] > snap_ts) ||
                   (h2 >= 0 && db->ver[h2 * 5 + 1] > snap_ts);
    if (conflict) {
        db->st[9] += 1;
        return;
    }

    int64_t cts = db->st[3] + 1;
    int64_t tx = db->st[14];
    db->st[3] = cts;
    db->st[14] = tx + 1;

    int64_t nv0 = alloc_ver(db, (v0 + 17 + ((r0 >> 12) & 63)) % 100000, cts, tx, 0, h0);
    if (nv0 >= 0) btree_put_head(db, k0, nv0);

    int64_t nv1 = alloc_ver(db, (v1 + 29 + ((r1 >> 12) & 63)) % 100000, cts, tx, 0, h1);
    if (nv1 >= 0) btree_put_head(db, k1, nv1);

    int64_t do_del = (op == 7 && f2 == 1) ? 1 : 0;
    int64_t val2 = do_del ? 0 : ((v2 + 43 + ((r2 >> 12) & 63)) % 100000);
    int64_t nv2 = alloc_ver(db, val2, cts, tx, do_del, h2);
    if (nv2 >= 0) btree_put_head(db, k2, nv2);
    if (do_del && nv2 >= 0) db->st[18] += 1;

    db->st[8] += 1;
}

static void run_txn_step(Db *db, int64_t step) {
    if ((step & 31) == 0) {
        rotate_snap(db, (step >> 5) & (MAX_SNAPS - 1));
    }

    int64_t op = step & 7;
    if (op == 0 || op == 4) {
        int64_t r = lcg_next(db->st[15]);
        db->st[15] = r;
        int64_t lo = (r >> 8) & (KEY_MASK - 127);
        int64_t rows = 0, sum = 0, dig = 0;
        mvcc_range_scan(db, lo, lo + 64, db->st[3], &rows, &sum, &dig);
        db->st[12] += rows;
        db->st[13] += sum;
        db->st[8] += 1;
    } else if (op == 1 || op == 5) {
        int64_t r = db->st[15];
        int64_t acc = 0;
        for (int i = 0; i < 4; i++) {
            r = lcg_next(r);
            int64_t key = (r >> 8) & KEY_MASK;
            int64_t found = 0;
            int64_t val = mvcc_read_key(db, key, db->st[3], &found);
            acc += val;
        }
        db->st[15] = r;
        db->st[11] += 4;
        db->st[13] += acc;
        db->st[8] += 1;
    } else {
        run_rw_txn(db, op);
    }

    if ((step & 63) == 63) {
        mvcc_gc(db, compute_watermark(db));
    }
}

static void seed_initial_data(Db *db) {
    for (int64_t tx_i = 0; tx_i < 32; tx_i++) {
        int64_t tx = db->st[14];
        int64_t cts = db->st[3] + 1;
        db->st[14] = tx + 1;
        db->st[3] = cts;
        for (int64_t j = 0; j < 64; j++) {
            int64_t r1 = lcg_next(db->st[15]);
            int64_t r2 = lcg_next(r1);
            db->st[15] = r2;
            int64_t key = (r1 >> 8) & KEY_MASK;
            int64_t val = 100 + ((r2 >> 8) % 9000);
            int64_t hd = btree_get_head(db, key);
            int64_t nv = alloc_ver(db, val, cts, tx, 0, hd);
            if (nv >= 0) btree_put_head(db, key, nv);
        }
        db->st[8] += 1;
    }
}

static Hash64 hash_db_state(const Db *db) {
    Hash64 h = {3421674724LL, 2216829733LL};
    int64_t leaf = db->st[2];
    while (leaf >= 0) {
        int64_t n = db->meta[leaf * 3 + 1];
        for (int64_t i = 0; i < n; i++) {
            int64_t k = db->keys[leaf * 16 + i];
            int64_t v = db->vals[leaf * 16 + i];
            int64_t clen = 0;
            int64_t cacc = 0;
            while (v >= 0) {
                cacc = (cacc * 31LL + db->ver[v * 5 + 0] + db->ver[v * 5 + 1] +
                        db->ver[v * 5 + 3] * 7LL) & 2147483647LL;
                clen += 1;
                v = db->ver[v * 5 + 4];
            }
            h = fnv64_i64(fnv64_i64(fnv64_i64(h, k), clen), cacc);
        }
        leaf = db->meta[leaf * 3 + 2];
    }
    for (int i = 6; i <= 19; i++) {
        if (i != 14 && i != 15) h = fnv64_i64(h, db->st[i]);
    }
    return h;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int64_t total_txns = scale * TXNS_PER_SCALE;

    Db db;
    db_init(&db, 135792468LL);
    seed_initial_data(&db);

    for (int64_t step = 0; step < total_txns; step++) {
        run_txn_step(&db, step);
    }
    for (int64_t s = 0; s < MAX_SNAPS; s++) {
        verify_and_close_snap(&db, s);
    }
    mvcc_gc(&db, db.st[3]);

    Hash64 h = hash_db_state(&db);
    int64_t splits = db.st[6] + db.st[7];
    int64_t si_ok = (db.st[17] == 0 && db.st[16] > 0) ? 1 : 0;

    printf("db_btree_mvcc_txn scale=%lld txns=%lld committed=%lld aborted=%lld deletes=%lld "
           "splits=%lld gc_reclaimed=%lld point_reads=%lld scan_rows=%lld scan_sum=%lld "
           "si_checks=%lld si_ok=%lld checksum=%08llx%08llx\n",
           (long long)scale, (long long)total_txns, (long long)db.st[8], (long long)db.st[9],
           (long long)db.st[18], (long long)splits, (long long)db.st[10], (long long)db.st[11],
           (long long)db.st[12], (long long)db.st[13], (long long)db.st[16], (long long)si_ok,
           (unsigned long long)h.hi, (unsigned long long)h.lo);

    db_free(&db);
    return si_ok ? 0 : 1;
}
