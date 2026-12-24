/*
 * In-Memory Arena B+Tree Index + Range-Scan + Hash-Aggregation Mini-Database Benchmark (C99 Reference).
 *
 * Runs N independent rounds (1x: N=1, 8x: N=8, exact O(N) scaling). Each round builds an arena-allocated
 * order-16 B+Tree (MAX_KEYS = 15) over 4,096 pseudo-random (key, payload) rows using flat parallel node
 * arrays (nkeys/next_leaf/keys/vals/child; next_leaf == -2 marks internal nodes, >= -1 marks leaves) with
 * full leaf and internal node splitting, executes 512 point lookups and 128 sorted leaf-linked range scans
 * [lo, hi], and performs a linear-probing open-addressing hash-join and 32-bucket group-by sum/min/max
 * aggregation against a 512-row dimension table.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    MAX_KEYS = 15,
    STRIDE = 16,
    MAX_NODES = 1024,
    N_INSERT = 4096,
    N_POINT = 512,
    N_RANGE = 128,
    DIM_ROWS = 512,
    DIM_HT_CAP = 1024,
    DIM_HT_MASK = 1023,
    N_BUCKETS = 32
};

static const int64_t INF_VAL = 1000000000000LL;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline int dim_hash(int64_t k) {
    return (int)(((k + 1LL) * 2654435761LL >> 15) & (int64_t)DIM_HT_MASK);
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static inline uint64_t fnv64_u64(uint64_t h, uint64_t u) {
    h = fnv64_u32(h, (uint32_t)(u & 0xFFFFFFFFu));
    h = fnv64_u32(h, (uint32_t)(u >> 32));
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

typedef struct {
    int64_t *nkeys;
    int64_t *next_leaf;
    int64_t *keys;
    int64_t *vals;
    int64_t *child;
    int64_t *ins_keys;
    int root;
    int num_nodes;
    int height;
    int leaf_count;
} BTree;

typedef struct {
    int64_t ht_key[DIM_HT_CAP];
    int64_t ht_bkt[DIM_HT_CAP];
    int64_t ht_wt[DIM_HT_CAP];
} DimHT;

typedef struct {
    int height;
    int leaves;
    int nodes;
    int64_t point_hits;
    int64_t point_sum;
    int64_t range_rows;
    int64_t range_sum;
    int64_t join_matches;
    int64_t agg_sum;
    int64_t agg_min;
    int64_t agg_max;
    uint64_t fnv64;
} BenchStats;

static int lower_bound(const int64_t *keys, int base, int n, int64_t key) {
    int lo = 0;
    int hi = n;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (keys[base + mid] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static void shift_right(int64_t *arr, int base, int from, int count) {
    for (int j = count - 1; j >= from; j--) {
        arr[base + j + 1] = arr[base + j];
    }
}

static void copy_slice(int64_t *arr, int src_base, int dst_base, int count) {
    for (int k = 0; k < count; k++) {
        arr[dst_base + k] = arr[src_base + k];
    }
}

static void split_child(BTree *bt, int parent, int cidx) {
    int pbase = parent << 4;
    int y = (int)bt->child[pbase + cidx];
    int ybase = y << 4;
    int z = bt->num_nodes;
    int zbase = z << 4;
    int64_t old_next = bt->next_leaf[y];
    int y_leaf = (old_next >= -1) ? 1 : 0;
    int pn = (int)bt->nkeys[parent];
    int64_t sep = bt->keys[ybase + (y_leaf ? 8 : 7)];

    copy_slice(bt->keys, ybase + 8, zbase, 7);
    if (y_leaf) {
        copy_slice(bt->vals, ybase + 8, zbase, 7);
        bt->next_leaf[z] = old_next;
        bt->next_leaf[y] = z;
    } else {
        copy_slice(bt->child, ybase + 8, zbase, 8);
        bt->next_leaf[z] = -2;
    }
    bt->nkeys[y] = y_leaf ? 8 : 7;
    bt->nkeys[z] = 7;

    shift_right(bt->keys, pbase, cidx, pn);
    bt->keys[pbase + cidx] = sep;
    shift_right(bt->child, pbase, cidx + 1, pn + 1);
    bt->child[pbase + cidx + 1] = z;
    bt->nkeys[parent] = pn + 1;

    bt->num_nodes++;
    bt->leaf_count += y_leaf;
}

static void btree_insert(BTree *bt, int64_t key, int64_t payload) {
    if (bt->nkeys[bt->root] == MAX_KEYS) {
        int nr = bt->num_nodes++;
        bt->nkeys[nr] = 0;
        bt->next_leaf[nr] = -2;
        bt->child[nr << 4] = bt->root;
        bt->root = nr;
        bt->height++;
        split_child(bt, nr, 0);
    }
    int u = bt->root;
    while (bt->next_leaf[u] == -2) {
        int ubase = u << 4;
        int un = (int)bt->nkeys[u];
        int cidx = lower_bound(bt->keys, ubase, un, key + 1);
        int c = (int)bt->child[ubase + cidx];
        if (bt->nkeys[c] == MAX_KEYS) {
            split_child(bt, u, cidx);
            if (key >= bt->keys[ubase + cidx]) {
                cidx++;
            }
        }
        u = (int)bt->child[ubase + cidx];
    }
    int lbase = u << 4;
    int ln = (int)bt->nkeys[u];
    int pos = lower_bound(bt->keys, lbase, ln, key);
    if (pos < ln && bt->keys[lbase + pos] == key) {
        bt->vals[lbase + pos] = payload;
    } else {
        shift_right(bt->keys, lbase, pos, ln);
        shift_right(bt->vals, lbase, pos, ln);
        bt->keys[lbase + pos] = key;
        bt->vals[lbase + pos] = payload;
        bt->nkeys[u] = ln + 1;
    }
}

static int find_leaf(const BTree *bt, int64_t key) {
    int u = bt->root;
    while (bt->next_leaf[u] == -2) {
        int ubase = u << 4;
        int cidx = lower_bound(bt->keys, ubase, (int)bt->nkeys[u], key + 1);
        u = (int)bt->child[ubase + cidx];
    }
    return u;
}

static int64_t btree_lookup(const BTree *bt, int64_t key) {
    int leaf = find_leaf(bt, key);
    int lbase = leaf << 4;
    int ln = (int)bt->nkeys[leaf];
    int pos = lower_bound(bt->keys, lbase, ln, key);
    if (pos < ln && bt->keys[lbase + pos] == key) {
        return bt->vals[lbase + pos];
    }
    return -1;
}

static void btree_range_scan(
    const BTree *bt,
    int64_t lo,
    int64_t hi,
    int64_t *out_rows,
    int64_t *out_sum,
    uint64_t *h
) {
    int leaf = find_leaf(bt, lo);
    int pos = lower_bound(bt->keys, leaf << 4, (int)bt->nkeys[leaf], lo);
    int64_t rows = 0;
    int64_t sum = 0;
    uint64_t hash = *h;
    while (leaf >= 0) {
        int lbase = leaf << 4;
        int ln = (int)bt->nkeys[leaf];
        if (pos >= ln) {
            leaf = (int)bt->next_leaf[leaf];
            pos = 0;
        } else {
            int64_t k = bt->keys[lbase + pos];
            if (k > hi) {
                leaf = -1;
            } else {
                int64_t v = bt->vals[lbase + pos];
                rows++;
                sum += v;
                hash = fnv64_u32(hash, (uint32_t)((k << 16) | v));
                pos++;
            }
        }
    }
    *out_rows += rows;
    *out_sum += sum;
    *h = hash;
}

static int64_t build_dim_ht(DimHT *dim, int64_t seed) {
    for (int i = 0; i < DIM_HT_CAP; i++) {
        dim->ht_key[i] = -1;
        dim->ht_bkt[i] = 0;
        dim->ht_wt[i] = 0;
    }
    int64_t s = seed;
    for (int d = 0; d < DIM_ROWS; d++) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        int64_t dk = (int64_t)(d * 2) + ((s1 >> 4) & 1LL);
        int64_t bkt = (s2 >> 4) & 31LL;
        int64_t wt = ((s3 >> 4) % 17LL) + 1LL;
        int sl = dim_hash(dk);
        while (dim->ht_key[sl] != -1) {
            sl = (sl + 1) & DIM_HT_MASK;
        }
        dim->ht_key[sl] = dk;
        dim->ht_bkt[sl] = bkt;
        dim->ht_wt[sl] = wt;
        s = s3;
    }
    return s;
}

static int probe_dim(const DimHT *dim, int64_t fk) {
    int sl = dim_hash(fk);
    for (;;) {
        int64_t hk = dim->ht_key[sl];
        if (hk == fk) {
            return sl;
        }
        if (hk == -1) {
            return -1;
        }
        sl = (sl + 1) & DIM_HT_MASK;
    }
}

static void run_round(int r, BenchStats *st) {
    BTree bt;
    bt.nkeys = (int64_t *)calloc((size_t)MAX_NODES, sizeof(int64_t));
    bt.next_leaf = (int64_t *)malloc((size_t)MAX_NODES * sizeof(int64_t));
    bt.keys = (int64_t *)calloc((size_t)(MAX_NODES * STRIDE), sizeof(int64_t));
    bt.vals = (int64_t *)calloc((size_t)(MAX_NODES * STRIDE), sizeof(int64_t));
    bt.child = (int64_t *)malloc((size_t)(MAX_NODES * STRIDE) * sizeof(int64_t));
    bt.ins_keys = (int64_t *)malloc((size_t)N_INSERT * sizeof(int64_t));
    for (int i = 0; i < MAX_NODES; i++) {
        bt.next_leaf[i] = -2;
    }
    for (int i = 0; i < MAX_NODES * STRIDE; i++) {
        bt.child[i] = -1;
    }
    bt.next_leaf[0] = -1;
    bt.root = 0;
    bt.num_nodes = 1;
    bt.height = 1;
    bt.leaf_count = 1;

    int64_t s = (135792468LL + (int64_t)r * 26544357LL) & 2147483647LL;
    for (int i = 0; i < N_INSERT; i++) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        int64_t key = (s1 >> 4) & 65535LL;
        int64_t payload = ((s2 >> 4) % 50000LL) + 100LL;
        bt.ins_keys[i] = key;
        btree_insert(&bt, key, payload);
        s = s2;
    }

    if (bt.height > st->height) {
        st->height = bt.height;
    }
    st->leaves += bt.leaf_count;
    st->nodes += bt.num_nodes;
    st->fnv64 = fnv64_u32(st->fnv64, (uint32_t)bt.height);
    st->fnv64 = fnv64_u32(st->fnv64, (uint32_t)bt.leaf_count);
    st->fnv64 = fnv64_u32(st->fnv64, (uint32_t)bt.num_nodes);

    for (int q = 0; q < N_POINT; q++) {
        int64_t s1 = lcg_next(s);
        int64_t qkey = ((q & 3) != 3) ? bt.ins_keys[(s1 >> 4) & 4095LL] : ((s1 >> 4) & 65535LL);
        int64_t val = btree_lookup(&bt, qkey);
        if (val >= 0) {
            st->point_hits++;
            st->point_sum += val;
            st->fnv64 = fnv64_u32(st->fnv64, (uint32_t)((qkey << 16) | val));
        } else {
            st->fnv64 = fnv64_u32(st->fnv64, (uint32_t)(qkey << 16));
        }
        s = s1;
    }

    for (int q = 0; q < N_RANGE; q++) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        int64_t lo = (s1 >> 4) % 58000LL;
        int64_t span = 1500LL + ((s2 >> 4) % 4500LL);
        btree_range_scan(&bt, lo, lo + span, &st->range_rows, &st->range_sum, &st->fnv64);
        s = s2;
    }

    DimHT dim;
    s = build_dim_ht(&dim, s);

    int64_t bkt_cnt[N_BUCKETS];
    int64_t bkt_sum[N_BUCKETS];
    int64_t bkt_min[N_BUCKETS];
    int64_t bkt_max[N_BUCKETS];
    for (int b = 0; b < N_BUCKETS; b++) {
        bkt_cnt[b] = 0;
        bkt_sum[b] = 0;
        bkt_min[b] = INF_VAL;
        bkt_max[b] = -1;
    }

    int leaf = 0;
    while (leaf >= 0) {
        int lbase = leaf << 4;
        int ln = (int)bt.nkeys[leaf];
        for (int i = 0; i < ln; i++) {
            int64_t k = bt.keys[lbase + i];
            int64_t v = bt.vals[lbase + i];
            int sl = probe_dim(&dim, k & 1023LL);
            if (sl >= 0) {
                int b = (int)dim.ht_bkt[sl];
                int64_t metric = v * dim.ht_wt[sl] + (k & 255LL);
                bkt_cnt[b]++;
                bkt_sum[b] += metric;
                if (metric < bkt_min[b]) {
                    bkt_min[b] = metric;
                }
                if (metric > bkt_max[b]) {
                    bkt_max[b] = metric;
                }
                st->join_matches++;
            }
        }
        leaf = (int)bt.next_leaf[leaf];
    }

    for (int b = 0; b < N_BUCKETS; b++) {
        int64_t cnt = bkt_cnt[b];
        int64_t bsum = bkt_sum[b];
        int64_t bmin = (cnt > 0) ? bkt_min[b] : 0;
        int64_t bmax = (cnt > 0) ? bkt_max[b] : 0;
        if (cnt > 0) {
            st->agg_sum += bsum;
            if (bmin < st->agg_min) {
                st->agg_min = bmin;
            }
            if (bmax > st->agg_max) {
                st->agg_max = bmax;
            }
        }
        st->fnv64 = fnv64_u32(st->fnv64, (uint32_t)b);
        st->fnv64 = fnv64_u32(st->fnv64, (uint32_t)cnt);
        st->fnv64 = fnv64_u64(st->fnv64, (uint64_t)bsum);
        st->fnv64 = fnv64_u64(st->fnv64, (uint64_t)bmin);
        st->fnv64 = fnv64_u64(st->fnv64, (uint64_t)bmax);
    }

    free(bt.nkeys);
    free(bt.next_leaf);
    free(bt.keys);
    free(bt.vals);
    free(bt.child);
    free(bt.ins_keys);
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    BenchStats st;
    st.height = 0;
    st.leaves = 0;
    st.nodes = 0;
    st.point_hits = 0;
    st.point_sum = 0;
    st.range_rows = 0;
    st.range_sum = 0;
    st.join_matches = 0;
    st.agg_sum = 0;
    st.agg_min = INF_VAL;
    st.agg_max = 0;
    st.fnv64 = FNV64_OFFSET;

    for (int r = 0; r < scale; r++) {
        run_round(r, &st);
    }
    int64_t out_min = (st.join_matches > 0) ? st.agg_min : 0;

    printf("btree_join scale=%d rounds=%d inserts=%d lookups=%d scans=%d dim=%d\n",
           scale, scale, N_INSERT, N_POINT, N_RANGE, DIM_ROWS);
    printf("tree height=%d leaves=%d nodes=%d point_hits=%lld point_sum=%lld\n",
           st.height, st.leaves, st.nodes, (long long)st.point_hits, (long long)st.point_sum);
    printf("result range_rows=%lld range_sum=%lld join_matches=%lld agg_sum=%lld agg_min=%lld agg_max=%lld fnv64=%016llx\n",
           (long long)st.range_rows,
           (long long)st.range_sum,
           (long long)st.join_matches,
           (long long)st.agg_sum,
           (long long)out_min,
           (long long)st.agg_max,
           (unsigned long long)st.fnv64);
    return 0;
}
