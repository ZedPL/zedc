/*
 * In-Memory Order-16 B+Tree with MVCC Version Chains OLTP Benchmark (ISO C99).
 *
 * Exercises an order-16 B+Tree (max 15 keys, 16 children, linked leaves) with
 * MVCC version chains, overlapping snapshot-isolation transactions (begin,
 * point read, range scan, first-committer-wins write conflict detection,
 * commit/abort timestamps), preemptive top-down leaf/internal node splits,
 * periodic garbage collection of obsolete/aborted versions with free-list
 * recycling, and full version-chain FNV-1a 64-bit checksums.
 *
 * Scale N controls the transaction batch count (exact O(N) linear scaling).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define ORDER_M 16
#define MAX_KEYS 15
#define STRIDE 16
#define KEY_MASK 8191
#define HOT_MASK 255
#define MAX_NODES 2048
#define MAX_VERS 32768
#define INIT_TXNS 32
#define INIT_KEYS_PER_TXN 128
#define OLTP_WAVES 12288
#define GC_EVERY_WAVES 64
#define SCAN_SPAN 96
#define U32_MASK 4294967295LL

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    /* Per-node metadata: [is_leaf, nkeys, next_leaf] */
    int64_t meta[MAX_NODES * 3];
    /* Keys: MAX_NODES * 16 */
    int64_t keys[MAX_NODES * STRIDE];
    /* Leaf: head version index; Internal: child node index */
    int64_t vals[MAX_NODES * STRIDE];
    /* Version pool: [val, cts, tx, next] * MAX_VERS */
    int64_t ver[MAX_VERS * 4];
    /* State slots:
     * 0: root, 1: num_nodes, 2: height, 3: global_ts, 4: ver_count,
     * 5: free_head, 6: leaf_splits, 7: internal_splits, 8: committed,
     * 9: aborted, 10: gc_reclaimed, 11: pt_hits, 12: scan_rows,
     * 13: scan_sum, 14: next_tx, 15: rng
     */
    int64_t st[16];
} MvccTree;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        int64_t x = lo ^ ((v >> (k * 8)) & 255LL);
        int64_t p = x * 435LL;
        int64_t nhi = (hi * 435LL + (x & 16777215LL) * 256LL + (p >> 32)) & U32_MASK;
        hi = nhi;
        lo = p & U32_MASK;
    }
    Hash64 out = {hi, lo};
    return out;
}

static int64_t parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) return 1;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 100000) ? acc : 1;
}

static void tree_init(MvccTree *t, int64_t seed0) {
    for (int i = 0; i < MAX_NODES * 3; i++) t->meta[i] = 0;
    for (int i = 0; i < MAX_NODES * STRIDE; i++) {
        t->keys[i] = 0;
        t->vals[i] = -1;
    }
    for (int i = 0; i < MAX_VERS * 4; i++) t->ver[i] = 0;
    for (int i = 0; i < 16; i++) t->st[i] = 0;
    /* Node 0 is initial empty leaf root (and permanently leftmost leaf) */
    t->meta[0] = 1;  /* is_leaf */
    t->meta[1] = 0;  /* nkeys */
    t->meta[2] = -1; /* next_leaf */
    t->st[0] = 0;    /* root */
    t->st[1] = 1;    /* num_nodes */
    t->st[2] = 1;    /* height */
    t->st[3] = 0;    /* global_ts */
    t->st[4] = 0;    /* ver_count */
    t->st[5] = -1;   /* free_head */
    t->st[14] = 1;   /* next_tx */
    t->st[15] = seed0;
}

static int64_t alloc_ver(MvccTree *t, int64_t val, int64_t cts, int64_t tx, int64_t nxt) {
    int64_t v = t->st[5];
    if (v >= 0) {
        t->st[5] = t->ver[v * 4 + 3];
    } else {
        v = t->st[4];
        if (v >= MAX_VERS) return -1;
        t->st[4] = v + 1;
    }
    int64_t b = v * 4;
    t->ver[b + 0] = val;
    t->ver[b + 1] = cts;
    t->ver[b + 2] = tx;
    t->ver[b + 3] = nxt;
    return v;
}

static void split_child(MvccTree *t, int64_t parent, int64_t ci) {
    int64_t ch = t->vals[parent * STRIDE + ci];
    int64_t right = t->st[1];
    if (right >= MAX_NODES) return;
    t->st[1] = right + 1;
    int64_t is_leaf = t->meta[ch * 3 + 0];
    int64_t sep = 0;

    if (is_leaf == 1) {
        /* Leaf split: 15 -> 8 left (0..7), 7 right (8..14); copy up keys[right][0] */
        t->meta[right * 3 + 0] = 1;
        t->meta[right * 3 + 1] = 7;
        t->meta[right * 3 + 2] = t->meta[ch * 3 + 2];
        t->meta[ch * 3 + 1] = 8;
        t->meta[ch * 3 + 2] = right;
        for (int i = 0; i < 7; i++) {
            t->keys[right * STRIDE + i] = t->keys[ch * STRIDE + 8 + i];
            t->vals[right * STRIDE + i] = t->vals[ch * STRIDE + 8 + i];
        }
        sep = t->keys[right * STRIDE + 0];
        t->st[6] += 1;
    } else {
        /* Internal split: 15 -> 7 left (0..6, ch 0..7), promote keys[7], 7 right (8..14, ch 8..15) */
        sep = t->keys[ch * STRIDE + 7];
        t->meta[right * 3 + 0] = 0;
        t->meta[right * 3 + 1] = 7;
        t->meta[right * 3 + 2] = -1;
        t->meta[ch * 3 + 1] = 7;
        for (int i = 0; i < 7; i++) {
            t->keys[right * STRIDE + i] = t->keys[ch * STRIDE + 8 + i];
        }
        for (int i = 0; i < 8; i++) {
            t->vals[right * STRIDE + i] = t->vals[ch * STRIDE + 8 + i];
        }
        t->st[7] += 1;
    }

    int64_t pn = t->meta[parent * 3 + 1];
    for (int64_t i = pn; i > ci; i--) {
        t->keys[parent * STRIDE + i] = t->keys[parent * STRIDE + i - 1];
    }
    for (int64_t i = pn + 1; i > ci + 1; i--) {
        t->vals[parent * STRIDE + i] = t->vals[parent * STRIDE + i - 1];
    }
    t->keys[parent * STRIDE + ci] = sep;
    t->vals[parent * STRIDE + ci + 1] = right;
    t->meta[parent * 3 + 1] = pn + 1;
}

static int64_t find_leaf(const MvccTree *t, int64_t key) {
    int64_t cur = t->st[0];
    while (t->meta[cur * 3 + 0] == 0) {
        int64_t n = t->meta[cur * 3 + 1];
        int64_t ci = 0;
        while (ci < n && key >= t->keys[cur * STRIDE + ci]) ci++;
        cur = t->vals[cur * STRIDE + ci];
    }
    return cur;
}

/* Returns head version index or -1 if key not present */
static int64_t btree_get_head(const MvccTree *t, int64_t key) {
    int64_t leaf = find_leaf(t, key);
    int64_t n = t->meta[leaf * 3 + 1];
    for (int64_t i = 0; i < n; i++) {
        int64_t k = t->keys[leaf * STRIDE + i];
        if (k == key) return t->vals[leaf * STRIDE + i];
        if (k > key) return -1;
    }
    return -1;
}

/* Insert or update (key -> new_head) in B+Tree with top-down preemptive splitting */
static void btree_put_head(MvccTree *t, int64_t key, int64_t new_head) {
    int64_t rt = t->st[0];
    if (t->meta[rt * 3 + 1] == MAX_KEYS && t->st[1] + 2 <= MAX_NODES) {
        int64_t nr = t->st[1];
        t->st[1] = nr + 1;
        t->meta[nr * 3 + 0] = 0;
        t->meta[nr * 3 + 1] = 0;
        t->meta[nr * 3 + 2] = -1;
        t->vals[nr * STRIDE + 0] = rt;
        t->st[0] = nr;
        t->st[2] += 1;
        split_child(t, nr, 0);
        rt = nr;
    }
    int64_t cur = rt;
    while (t->meta[cur * 3 + 0] == 0) {
        int64_t n = t->meta[cur * 3 + 1];
        int64_t ci = 0;
        while (ci < n && key >= t->keys[cur * STRIDE + ci]) ci++;
        int64_t ch = t->vals[cur * STRIDE + ci];
        if (t->meta[ch * 3 + 1] == MAX_KEYS && t->st[1] < MAX_NODES) {
            split_child(t, cur, ci);
            if (key >= t->keys[cur * STRIDE + ci]) {
                ci++;
            }
            ch = t->vals[cur * STRIDE + ci];
        }
        cur = ch;
    }
    int64_t n = t->meta[cur * 3 + 1];
    int64_t pos = 0;
    while (pos < n && t->keys[cur * STRIDE + pos] < key) pos++;
    if (pos < n && t->keys[cur * STRIDE + pos] == key) {
        t->vals[cur * STRIDE + pos] = new_head;
        return;
    }
    if (n >= MAX_KEYS) return;
    for (int64_t i = n; i > pos; i--) {
        t->keys[cur * STRIDE + i] = t->keys[cur * STRIDE + i - 1];
        t->vals[cur * STRIDE + i] = t->vals[cur * STRIDE + i - 1];
    }
    t->keys[cur * STRIDE + pos] = key;
    t->vals[cur * STRIDE + pos] = new_head;
    t->meta[cur * 3 + 1] = n + 1;
}

/* Snapshot-isolated visibility lookup along version chain */
static int64_t ver_read_visible(const MvccTree *t, int64_t head, int64_t tx_id, int64_t read_ts,
                                int64_t *found) {
    int64_t v = head;
    while (v >= 0) {
        int64_t b = v * 4;
        int64_t cts = t->ver[b + 1];
        int64_t wtx = t->ver[b + 2];
        if (wtx == tx_id || (cts > 0 && cts <= read_ts)) {
            *found = 1;
            return t->ver[b + 0];
        }
        v = t->ver[b + 3];
    }
    *found = 0;
    return 0;
}

/* MVCC write with Snapshot Isolation first-committer-wins conflict check.
 * Returns allocated version index >= 0 on success, or -1 on SI conflict/abort. */
static int64_t mvcc_write(MvccTree *t, int64_t key, int64_t val, int64_t tx_id, int64_t read_ts) {
    int64_t head = btree_get_head(t, key);
    if (head >= 0) {
        int64_t h_cts = t->ver[head * 4 + 1];
        int64_t h_tx = t->ver[head * 4 + 2];
        if ((h_cts == 0 && h_tx != tx_id) || h_cts > read_ts) {
            return -1;
        }
    }
    int64_t nv = alloc_ver(t, val, 0, tx_id, head);
    if (nv < 0) return -1;
    btree_put_head(t, key, nv);
    return nv;
}

static void mvcc_stamp(MvccTree *t, int64_t v0, int64_t v1, int64_t cts) {
    if (v0 >= 0) t->ver[v0 * 4 + 1] = cts;
    if (v1 >= 0) t->ver[v1 * 4 + 1] = cts;
}

/* Snapshot-isolated leaf-sibling range scan [lo, hi] */
static void mvcc_range_scan(MvccTree *t, int64_t lo, int64_t hi, int64_t tx_id, int64_t read_ts) {
    int64_t leaf = find_leaf(t, lo);
    int64_t done = 0;
    while (leaf >= 0 && done == 0) {
        int64_t n = t->meta[leaf * 3 + 1];
        for (int64_t i = 0; i < n; i++) {
            int64_t k = t->keys[leaf * STRIDE + i];
            if (k < lo) continue;
            if (k > hi) {
                done = 1;
                break;
            }
            int64_t found = 0;
            int64_t val = ver_read_visible(t, t->vals[leaf * STRIDE + i], tx_id, read_ts, &found);
            if (found == 1) {
                t->st[12] += 1;
                t->st[13] += val;
            }
        }
        leaf = t->meta[leaf * 3 + 2];
    }
}

/* Garbage collect aborted versions and versions strictly older than newest <= watermark */
static void mvcc_gc(MvccTree *t, int64_t watermark) {
    int64_t leaf = 0; /* Node 0 is always leftmost leaf */
    while (leaf >= 0) {
        int64_t n = t->meta[leaf * 3 + 1];
        for (int64_t i = 0; i < n; i++) {
            int64_t head = t->vals[leaf * STRIDE + i];
            /* Strip leading aborted versions */
            while (head >= 0 && t->ver[head * 4 + 1] == -1) {
                int64_t nxt = t->ver[head * 4 + 3];
                t->ver[head * 4 + 3] = t->st[5];
                t->st[5] = head;
                t->st[10] += 1;
                head = nxt;
            }
            t->vals[leaf * STRIDE + i] = head;
            int64_t prev = -1;
            int64_t cur = head;
            int64_t seen_wm = 0;
            while (cur >= 0) {
                int64_t nxt = t->ver[cur * 4 + 3];
                int64_t cts = t->ver[cur * 4 + 1];
                if (cts == -1 || seen_wm == 1) {
                    if (prev >= 0) {
                        t->ver[prev * 4 + 3] = nxt;
                    }
                    t->ver[cur * 4 + 3] = t->st[5];
                    t->st[5] = cur;
                    t->st[10] += 1;
                    cur = nxt;
                } else {
                    if (cts > 0 && cts <= watermark) {
                        seen_wm = 1;
                    }
                    prev = cur;
                    cur = nxt;
                }
            }
        }
        leaf = t->meta[leaf * 3 + 2];
    }
}

static Hash64 run_batch(int64_t batch_idx, Hash64 h, int64_t totals[6]) {
    static MvccTree tree;
    int64_t seed0 = (135792468LL + batch_idx * 2654435761LL) & 2147483647LL;
    tree_init(&tree, seed0);

    /* Phase 1: Bulk load 4096 keys across 32 setup transactions */
    for (int64_t tx_i = 0; tx_i < INIT_TXNS; tx_i++) {
        int64_t tx_id = tree.st[14];
        tree.st[14] = tx_id + 1;
        int64_t cts = tree.st[3] + 1;
        tree.st[3] = cts;
        for (int64_t j = 0; j < INIT_KEYS_PER_TXN; j++) {
            int64_t r1 = lcg_next(tree.st[15]);
            int64_t r2 = lcg_next(r1);
            tree.st[15] = r2;
            int64_t key = (r1 >> 8) & KEY_MASK;
            int64_t val = 100 + ((r2 >> 8) % 9000);
            int64_t head = btree_get_head(&tree, key);
            int64_t nv = alloc_ver(&tree, val, cts, tx_id, head);
            if (nv >= 0) btree_put_head(&tree, key, nv);
        }
        tree.st[8] += 1;
    }

    /* Phase 2: OLTP waves of 4 concurrent Snapshot Isolation transactions */
    for (int64_t w = 0; w < OLTP_WAVES; w++) {
        int64_t snap_ts = tree.st[3];
        int64_t tx_ids[4];
        int64_t ws0[4] = {-1, -1, -1, -1};
        int64_t ws1[4] = {-1, -1, -1, -1};
        int64_t aborted[4] = {0, 0, 0, 0};
        int64_t done[4] = {0, 0, 0, 0};

        for (int s = 0; s < 4; s++) {
            tx_ids[s] = tree.st[14];
            tree.st[14] += 1;
        }

        for (int s = 0; s < 4; s++) {
            int64_t r1 = lcg_next(tree.st[15]);
            int64_t r2 = lcg_next(r1);
            int64_t r3 = lcg_next(r2);
            int64_t r4 = lcg_next(r3);
            tree.st[15] = r4;

            int64_t hk = (r1 >> 8) & HOT_MASK;
            int64_t gk = (r2 >> 8) & KEY_MASK;
            int64_t f0 = 0, f1 = 0;
            int64_t v0 = ver_read_visible(&tree, btree_get_head(&tree, hk), tx_ids[s], snap_ts, &f0);
            int64_t v1 = ver_read_visible(&tree, btree_get_head(&tree, gk), tx_ids[s], snap_ts, &f1);
            tree.st[11] += f0 + f1;

            int64_t nval0 = ((v0 + ((r3 >> 8) & 1023)) % 10000) + 1;
            int64_t nval1 = ((v1 + ((r4 >> 8) & 1023)) % 10000) + 1;
            int64_t w0 = mvcc_write(&tree, hk, nval0, tx_ids[s], snap_ts);
            if (w0 < 0) {
                aborted[s] = 1;
            } else {
                ws0[s] = w0;
                int64_t w1 = mvcc_write(&tree, gk, nval1, tx_ids[s], snap_ts);
                if (w1 < 0) {
                    aborted[s] = 1;
                } else {
                    ws1[s] = w1;
                }
            }

            /* Eagerly commit even slots to create real snapshot overlap & SI conflicts */
            if ((s & 1) == 0) {
                if (aborted[s] == 0) {
                    int64_t cts = tree.st[3] + 1;
                    tree.st[3] = cts;
                    mvcc_stamp(&tree, ws0[s], ws1[s], cts);
                    tree.st[8] += 1;
                } else {
                    mvcc_stamp(&tree, ws0[s], ws1[s], -1);
                    tree.st[9] += 1;
                }
                done[s] = 1;
            }
        }

        /* Every 4th wave, slot 3 performs a range scan at its earlier snap_ts */
        if ((w & 3) == 0) {
            int64_t r = lcg_next(tree.st[15]);
            tree.st[15] = r;
            int64_t lo = (r >> 8) & (KEY_MASK - SCAN_SPAN);
            mvcc_range_scan(&tree, lo, lo + SCAN_SPAN - 1, tx_ids[3], snap_ts);
        }

        for (int s = 0; s < 4; s++) {
            if (done[s] == 0) {
                if (aborted[s] == 0) {
                    int64_t cts = tree.st[3] + 1;
                    tree.st[3] = cts;
                    mvcc_stamp(&tree, ws0[s], ws1[s], cts);
                    tree.st[8] += 1;
                } else {
                    mvcc_stamp(&tree, ws0[s], ws1[s], -1);
                    tree.st[9] += 1;
                }
            }
        }

        if (((w + 1) & (GC_EVERY_WAVES - 1)) == 0) {
            int64_t wm = tree.st[3] - 2;
            if (wm > 0) mvcc_gc(&tree, wm);
        }
    }

    /* Final GC leaving a 4-ts window so live multi-version chains remain to checksum */
    int64_t final_wm = tree.st[3] - 4;
    if (final_wm > 0) mvcc_gc(&tree, final_wm);

    /* Final full-tree version-chain checksum across all leaves via next_leaf */
    int64_t leaf = 0;
    while (leaf >= 0) {
        int64_t n = tree.meta[leaf * 3 + 1];
        for (int64_t i = 0; i < n; i++) {
            int64_t k = tree.keys[leaf * STRIDE + i];
            int64_t v = tree.vals[leaf * STRIDE + i];
            int64_t clen = 0;
            int64_t cacc = 0;
            while (v >= 0) {
                clen += 1;
                cacc = (cacc * 31LL + tree.ver[v * 4 + 0] + tree.ver[v * 4 + 1]) & 2147483647LL;
                v = tree.ver[v * 4 + 3];
            }
            h = fnv64_i64(h, k);
            h = fnv64_i64(h, clen);
            h = fnv64_i64(h, cacc);
        }
        leaf = tree.meta[leaf * 3 + 2];
    }
    h = fnv64_i64(h, tree.st[8]);
    h = fnv64_i64(h, tree.st[9]);
    h = fnv64_i64(h, tree.st[10]);
    h = fnv64_i64(h, tree.st[11]);
    h = fnv64_i64(h, tree.st[12]);
    h = fnv64_i64(h, tree.st[13]);

    totals[0] += tree.st[8];
    totals[1] += tree.st[9];
    totals[2] += tree.st[6] + tree.st[7];
    totals[3] += tree.st[10];
    totals[4] += tree.st[12];
    totals[5] += tree.st[13];
    return h;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    Hash64 h = {3421674724LL, 2216829733LL};
    int64_t totals[6] = {0, 0, 0, 0, 0, 0};
    for (int64_t b = 0; b < scale; b++) {
        h = run_batch(b, h, totals);
    }
    printf("db_btree_mvcc_oltp scale=%lld committed=%lld aborted=%lld splits=%lld gc_reclaimed=%lld "
           "scan_rows=%lld scan_sum=%lld ver_checksum=%08llx%08llx\n",
           (long long)scale, (long long)totals[0], (long long)totals[1], (long long)totals[2],
           (long long)totals[3], (long long)totals[4], (long long)totals[5],
           (unsigned long long)h.hi, (unsigned long long)h.lo);
    return 0;
}
