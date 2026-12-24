/* C99 (-O3) Order-16 B-Tree & Incremental DBSP Z-Set Delta Join Benchmark:
 * 1. Order-16 B-Tree (max 15 keys, 16 children per node): insert, point lookup, range scan.
 * 2. Streaming DBSP incremental bilinear Z-set equi-join: d(A |><| B) = dA |><| B + A' |><| dB.
 */

#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define BT_MAX_KEYS 15
#define BT_MAX_CH 16
#define BT_MID 7

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

/* --- 1. Order-16 B-Tree --- */

typedef struct {
    int64_t root;
    int64_t n_nodes;
    int64_t cap_nodes;
    int64_t *nkeys;
    int64_t *is_leaf;
    int64_t *keys;
    int64_t *vals;
    int64_t *child;
} BTree;

static BTree bt_new(int64_t cap_nodes) {
    BTree t;
    t.root = 0;
    t.n_nodes = 1;
    t.cap_nodes = cap_nodes;
    t.nkeys = (int64_t *)calloc((size_t)cap_nodes, sizeof(int64_t));
    t.is_leaf = (int64_t *)calloc((size_t)cap_nodes, sizeof(int64_t));
    t.keys = (int64_t *)calloc((size_t)(cap_nodes * BT_MAX_KEYS), sizeof(int64_t));
    t.vals = (int64_t *)calloc((size_t)(cap_nodes * BT_MAX_KEYS), sizeof(int64_t));
    t.child = (int64_t *)calloc((size_t)(cap_nodes * BT_MAX_CH), sizeof(int64_t));
    t.is_leaf[0] = 1;
    return t;
}

static void bt_free(BTree *t) {
    free(t->nkeys);
    free(t->is_leaf);
    free(t->keys);
    free(t->vals);
    free(t->child);
}

static void bt_split_child(BTree *t, int64_t parent, int64_t ci) {
    int64_t full = t->child[parent * BT_MAX_CH + ci];
    int64_t right = t->n_nodes++;
    t->is_leaf[right] = t->is_leaf[full];
    t->nkeys[right] = BT_MID;

    for (int64_t j = 0; j < BT_MID; j++) {
        t->keys[right * BT_MAX_KEYS + j] = t->keys[full * BT_MAX_KEYS + j + BT_MID + 1];
        t->vals[right * BT_MAX_KEYS + j] = t->vals[full * BT_MAX_KEYS + j + BT_MID + 1];
    }
    if (!t->is_leaf[full]) {
        for (int64_t j = 0; j <= BT_MID; j++) {
            t->child[right * BT_MAX_CH + j] = t->child[full * BT_MAX_CH + j + BT_MID + 1];
        }
    }
    t->nkeys[full] = BT_MID;

    int64_t pnk = t->nkeys[parent];
    for (int64_t j = pnk; j >= ci + 1; j--) {
        t->child[parent * BT_MAX_CH + j + 1] = t->child[parent * BT_MAX_CH + j];
    }
    t->child[parent * BT_MAX_CH + ci + 1] = right;
    for (int64_t j = pnk - 1; j >= ci; j--) {
        t->keys[parent * BT_MAX_KEYS + j + 1] = t->keys[parent * BT_MAX_KEYS + j];
        t->vals[parent * BT_MAX_KEYS + j + 1] = t->vals[parent * BT_MAX_KEYS + j];
    }
    t->keys[parent * BT_MAX_KEYS + ci] = t->keys[full * BT_MAX_KEYS + BT_MID];
    t->vals[parent * BT_MAX_KEYS + ci] = t->vals[full * BT_MAX_KEYS + BT_MID];
    t->nkeys[parent] = pnk + 1;
}

static void bt_insert_nonfull(BTree *t, int64_t node, int64_t key, int64_t val) {
    int64_t cur = node;
    for (;;) {
        int64_t nk = t->nkeys[cur];
        int64_t i = 0;
        while (i < nk && t->keys[cur * BT_MAX_KEYS + i] < key) i++;
        if (i < nk && t->keys[cur * BT_MAX_KEYS + i] == key) {
            t->vals[cur * BT_MAX_KEYS + i] = val;
            return;
        }
        if (t->is_leaf[cur]) {
            for (int64_t j = nk - 1; j >= i; j--) {
                t->keys[cur * BT_MAX_KEYS + j + 1] = t->keys[cur * BT_MAX_KEYS + j];
                t->vals[cur * BT_MAX_KEYS + j + 1] = t->vals[cur * BT_MAX_KEYS + j];
            }
            t->keys[cur * BT_MAX_KEYS + i] = key;
            t->vals[cur * BT_MAX_KEYS + i] = val;
            t->nkeys[cur] = nk + 1;
            return;
        }
        int64_t ch = t->child[cur * BT_MAX_CH + i];
        if (t->nkeys[ch] == BT_MAX_KEYS) {
            bt_split_child(t, cur, i);
            int64_t mk = t->keys[cur * BT_MAX_KEYS + i];
            if (key == mk) {
                t->vals[cur * BT_MAX_KEYS + i] = val;
                return;
            }
            if (key > mk) i++;
        }
        cur = t->child[cur * BT_MAX_CH + i];
    }
}

static void bt_insert(BTree *t, int64_t key, int64_t val) {
    int64_t r = t->root;
    if (t->nkeys[r] == BT_MAX_KEYS) {
        int64_t nr = t->n_nodes++;
        t->is_leaf[nr] = 0;
        t->nkeys[nr] = 0;
        t->child[nr * BT_MAX_CH] = r;
        t->root = nr;
        bt_split_child(t, nr, 0);
        bt_insert_nonfull(t, nr, key, val);
    } else {
        bt_insert_nonfull(t, r, key, val);
    }
}

static int64_t bt_lookup(const BTree *t, int64_t key) {
    int64_t cur = t->root;
    for (;;) {
        int64_t nk = t->nkeys[cur];
        int64_t lo = 0, hi = nk;
        while (lo < hi) {
            int64_t mid = lo + (hi - lo) / 2;
            if (t->keys[cur * BT_MAX_KEYS + mid] < key) lo = mid + 1;
            else hi = mid;
        }
        if (lo < nk && t->keys[cur * BT_MAX_KEYS + lo] == key) {
            return t->vals[cur * BT_MAX_KEYS + lo];
        }
        if (t->is_leaf[cur]) return -1;
        cur = t->child[cur * BT_MAX_CH + lo];
    }
}

static void bt_range_rec(const BTree *t, int64_t node, int64_t lo, int64_t hi,
                         int64_t *cnt, int64_t *sum) {
    int64_t nk = t->nkeys[node];
    int64_t leaf = t->is_leaf[node];
    for (int64_t i = 0; i < nk; i++) {
        int64_t k = t->keys[node * BT_MAX_KEYS + i];
        if (!leaf && k > lo) {
            bt_range_rec(t, t->child[node * BT_MAX_CH + i], lo, hi, cnt, sum);
        }
        if (k >= lo && k <= hi) {
            (*cnt)++;
            (*sum) += t->vals[node * BT_MAX_KEYS + i];
        }
        if (k >= hi) return;
    }
    if (!leaf) {
        bt_range_rec(t, t->child[node * BT_MAX_CH + nk], lo, hi, cnt, sum);
    }
}

/* --- 2. Incremental DBSP Z-Set Delta Join --- */

static void run_dbsp_join(int64_t n_keys, int64_t slots, int64_t n_waves, int64_t wave_sz,
                          int64_t *out_w, int64_t *out_chk, int64_t *out_exact) {
    int64_t total = n_keys * slots;
    int64_t *a_w = (int64_t *)calloc((size_t)total, sizeof(int64_t));
    int64_t *b_w = (int64_t *)calloc((size_t)total, sizeof(int64_t));

    int64_t jw = 0;
    int64_t jchk = 0;
    int64_t s = 314159;

    for (int64_t w = 0; w < n_waves; w++) {
        /* Apply dA wave incrementally against B_old: dA |><| B_old */
        for (int64_t i = 0; i < wave_sz; i++) {
            s = lcg_next(s);
            int64_t k = s % n_keys;
            s = lcg_next(s);
            int64_t sa = s % slots;
            s = lcg_next(s);
            int64_t delta = ((s % 5) == 0) ? -1 : 1;
            a_w[k * slots + sa] += delta;
            for (int64_t sb = 0; sb < slots; sb++) {
                int64_t bw = b_w[k * slots + sb];
                if (bw != 0) {
                    int64_t dw = delta * bw;
                    jw += dw;
                    jchk += dw * (k * 64 + sa * 8 + sb + 1);
                }
            }
        }
        /* Apply dB wave incrementally against A_new (= A_old + dA): A_new |><| dB */
        for (int64_t i = 0; i < wave_sz; i++) {
            s = lcg_next(s);
            int64_t k = s % n_keys;
            s = lcg_next(s);
            int64_t sb = s % slots;
            s = lcg_next(s);
            int64_t delta = ((s % 5) == 0) ? -1 : 1;
            b_w[k * slots + sb] += delta;
            for (int64_t sa = 0; sa < slots; sa++) {
                int64_t aw = a_w[k * slots + sa];
                if (aw != 0) {
                    int64_t dw = aw * delta;
                    jw += dw;
                    jchk += dw * (k * 64 + sa * 8 + sb + 1);
                }
            }
        }
    }

    /* Full recomputation check: verify incremental DBSP == batch A_final |><| B_final */
    int64_t ref_w = 0;
    int64_t ref_chk = 0;
    for (int64_t k = 0; k < n_keys; k++) {
        for (int64_t sa = 0; sa < slots; sa++) {
            int64_t aw = a_w[k * slots + sa];
            if (aw == 0) continue;
            for (int64_t sb = 0; sb < slots; sb++) {
                int64_t bw = b_w[k * slots + sb];
                if (bw != 0) {
                    int64_t dw = aw * bw;
                    ref_w += dw;
                    ref_chk += dw * (k * 64 + sa * 8 + sb + 1);
                }
            }
        }
    }

    *out_w = jw;
    *out_chk = jchk;
    *out_exact = (jw == ref_w && jchk == ref_chk) ? 1 : 0;
    free(a_w);
    free(b_w);
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) { int v = atoi(argv[1]); if (v > 0) scale = v; }
    int64_t n_ops = 1024 * scale;
    int64_t n_waves = 32 * scale;
    int64_t t0 = now_ns();

    BTree bt = bt_new(2048);
    int64_t s = 1234567;
    for (int64_t i = 0; i < n_ops; i++) {
        s = lcg_next(s);
        int64_t key = s % 32768;
        int64_t val = 1 + (i * 17 + key) % 1000;
        bt_insert(&bt, key, val);
    }

    int64_t hits = 0;
    int64_t lsum = 0;
    int64_t qs = 1234567;
    for (int64_t i = 0; i < n_ops; i++) {
        qs = lcg_next(qs);
        int64_t key = (i % 2 == 0) ? (qs % 32768) : ((qs + 7919) % 32768);
        int64_t v = bt_lookup(&bt, key);
        if (v >= 0) {
            hits++;
            lsum += v;
        }
    }

    int64_t rcnt = 0;
    int64_t rsum = 0;
    for (int64_t w = 0; w < 64; w++) {
        int64_t lo = w * 500;
        int64_t hi = lo + 512;
        bt_range_rec(&bt, bt.root, lo, hi, &rcnt, &rsum);
    }
    int64_t nodes = bt.n_nodes;
    bt_free(&bt);

    int64_t jw = 0, jchk = 0, exact = 0;
    run_dbsp_join(256, 8, n_waves, 32, &jw, &jchk, &exact);

    int64_t t1 = now_ns();
    printf("btree_nodes=%lld lookup_hits=%lld lookup_sum=%lld\n",
           (long long)nodes, (long long)hits, (long long)lsum);
    printf("btree_range_cnt=%lld range_sum=%lld\n", (long long)rcnt, (long long)rsum);
    printf("dbsp_join_weight=%lld join_chk=%lld exact=%lld\n",
           (long long)jw, (long long)jchk, (long long)exact);
    fprintf(stderr, "elapsed_us=%lld\n", (long long)((t1 - t0) / 1000));
    return 0;
}
