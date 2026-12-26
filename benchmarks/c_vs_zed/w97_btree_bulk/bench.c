/*
 * Flat-Array Order-16 B-Tree Bulk Insert, Point Lookup & Range Scan Benchmark (C99).
 *
 * Bit-exact C99 reference for `benchmarks/c_vs_zed/w97_btree_bulk/bench.zed`.
 * Inserts 65,536 deterministic bijective 63-bit keys into a flat-array order-16 B-tree
 * using top-down preemptive splitting, performs 65,536 point lookups (75% hits, 25% misses)
 * and 4,096 iterative in-order range scans, and prints exact FNV-1a checksums.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    ORDER = 16,
    MAX_KEYS = 15,
    MID_IDX = 7,
    MAX_NODES = 12288,
    N_KEYS = 65536,
    KEY_MASK = 65535,
    N_LOOKUPS = 65536,
    N_RANGES = 4096,
    EXPECTED_HITS = 49152,
    EXPECTED_MISSES = 16384,
    STACK_CAP = 32,
    LOOKUP_STRIDE = 40503,
    LOOKUP_OFFSET = 17,
    RANGE_STRIDE = 1009,
    RANGE_OFFSET = 31,
};

static const uint32_t M31 = 0x7fffffffu;
static const uint32_t FEISTEL_M1 = 668265261u;
static const uint32_t FEISTEL_M2 = 374761393u;
static const uint32_t FEISTEL_K0 = 0x1a2b3c4du;
static const uint32_t FEISTEL_K1 = 0x2f3e4d5cu;
static const uint32_t FEISTEL_K2 = 0x31415926u;
static const uint32_t FEISTEL_K3 = 0x27182818u;
static const uint32_t VAL_MUL = 2654435761u;
static const uint32_t VAL_XOR = 123456789u;
static const int64_t RANGE_WIDTH = 4503599627370496LL; /* 2^52 (~32 keys per window) */
static const int64_t MAX_KEY = 9223372036854775807LL;
static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

typedef struct {
    int64_t *keys;
    int64_t *vals;
    int32_t *ch;
    int32_t *nkeys;
    int32_t *is_leaf;
    int32_t root;
    int32_t num_nodes;
} BTree;

static inline uint32_t feistel_f(uint32_t x, uint32_t k) {
    uint32_t t = (x ^ k) * FEISTEL_M1;
    t ^= t >> 15;
    t *= FEISTEL_M2;
    t ^= t >> 13;
    return t;
}

static inline int64_t gen_key(uint32_t idx) {
    uint32_t h1 = feistel_f(idx, FEISTEL_K0) & M31;
    uint32_t l1 = idx ^ feistel_f(h1, FEISTEL_K1);
    uint32_t h2 = h1 ^ (feistel_f(l1, FEISTEL_K2) & M31);
    uint32_t l2 = l1 ^ feistel_f(h2, FEISTEL_K3);
    return (int64_t)(((uint64_t)h2 << 32) | (uint64_t)l2);
}

static inline int64_t gen_val(uint32_t idx) {
    uint32_t v = ((idx * VAL_MUL) ^ VAL_XOR) & M31;
    return (int64_t)v;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (uv >> (k * 8)) & 0xffu;
        h *= FNV_PRIME;
    }
    return h;
}

static inline int32_t lower_bound_node(const BTree *t, int32_t node, int64_t key) {
    int32_t lo = 0;
    int32_t hi = t->nkeys[node];
    const int64_t *nk = t->keys + (size_t)node * MAX_KEYS;
    while (lo < hi) {
        int32_t mid = (lo + hi) >> 1;
        if (nk[mid] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static void split_child(BTree *t, int32_t parent, int32_t pos) {
    int32_t y = t->ch[parent * ORDER + pos];
    int32_t z = t->num_nodes++;
    int32_t y_leaf = t->is_leaf[y];
    t->is_leaf[z] = y_leaf;
    t->nkeys[z] = MID_IDX;

    int32_t yk = y * MAX_KEYS;
    int32_t zk = z * MAX_KEYS;
    for (int32_t j = 0; j < MID_IDX; j++) {
        t->keys[zk + j] = t->keys[yk + MID_IDX + 1 + j];
        t->vals[zk + j] = t->vals[yk + MID_IDX + 1 + j];
    }

    if (!y_leaf) {
        int32_t yc = y * ORDER;
        int32_t zc = z * ORDER;
        for (int32_t j = 0; j <= MID_IDX; j++) {
            t->ch[zc + j] = t->ch[yc + MID_IDX + 1 + j];
        }
    }

    t->nkeys[y] = MID_IDX;

    int32_t pn = t->nkeys[parent];
    int32_t pc = parent * ORDER;
    for (int32_t j = pn; j > pos; j--) {
        t->ch[pc + j + 1] = t->ch[pc + j];
    }
    t->ch[pc + pos + 1] = z;

    int32_t pk = parent * MAX_KEYS;
    for (int32_t j = pn - 1; j >= pos; j--) {
        t->keys[pk + j + 1] = t->keys[pk + j];
        t->vals[pk + j + 1] = t->vals[pk + j];
    }
    t->keys[pk + pos] = t->keys[yk + MID_IDX];
    t->vals[pk + pos] = t->vals[yk + MID_IDX];
    t->nkeys[parent] = pn + 1;
}

static void btree_insert(BTree *t, int64_t key, int64_t val) {
    if (t->nkeys[t->root] == MAX_KEYS) {
        int32_t old_root = t->root;
        int32_t nr = t->num_nodes++;
        t->root = nr;
        t->is_leaf[nr] = 0;
        t->nkeys[nr] = 0;
        t->ch[nr * ORDER] = old_root;
        split_child(t, nr, 0);
    }

    int32_t cur = t->root;
    for (;;) {
        int32_t n = t->nkeys[cur];
        int32_t pos = lower_bound_node(t, cur, key);
        int32_t base = cur * MAX_KEYS;
        if (pos < n && t->keys[base + pos] == key) {
            t->vals[base + pos] = val;
            return;
        }
        if (t->is_leaf[cur]) {
            for (int32_t j = n - 1; j >= pos; j--) {
                t->keys[base + j + 1] = t->keys[base + j];
                t->vals[base + j + 1] = t->vals[base + j];
            }
            t->keys[base + pos] = key;
            t->vals[base + pos] = val;
            t->nkeys[cur] = n + 1;
            return;
        }
        int32_t ci = t->ch[cur * ORDER + pos];
        if (t->nkeys[ci] == MAX_KEYS) {
            split_child(t, cur, pos);
            int64_t mk = t->keys[base + pos];
            if (key == mk) {
                t->vals[base + pos] = val;
                return;
            }
            if (key > mk) {
                pos++;
            }
        }
        cur = t->ch[cur * ORDER + pos];
    }
}

static int64_t btree_lookup(const BTree *t, int64_t key) {
    int32_t cur = t->root;
    for (;;) {
        int32_t n = t->nkeys[cur];
        int32_t pos = lower_bound_node(t, cur, key);
        int32_t base = cur * MAX_KEYS;
        if (pos < n && t->keys[base + pos] == key) {
            return t->vals[base + pos];
        }
        if (t->is_leaf[cur]) {
            return -1;
        }
        cur = t->ch[cur * ORDER + pos];
    }
}

static int32_t btree_height(const BTree *t) {
    int32_t h = 1;
    int32_t cur = t->root;
    while (!t->is_leaf[cur]) {
        cur = t->ch[cur * ORDER];
        h++;
    }
    return h;
}

static void btree_range_scan(
    const BTree *t,
    int64_t lo_key,
    int64_t hi_key,
    int32_t *st_node,
    int32_t *st_idx,
    int64_t *out_count,
    uint64_t *out_hash
) {
    int32_t sp = 0;
    int32_t cur = t->root;
    for (;;) {
        int32_t pos = lower_bound_node(t, cur, lo_key);
        st_node[sp] = cur;
        st_idx[sp] = pos;
        sp++;
        if (t->is_leaf[cur]) {
            break;
        }
        cur = t->ch[cur * ORDER + pos];
    }

    int64_t cnt = *out_count;
    uint64_t h = *out_hash;
    while (sp > 0) {
        int32_t u = st_node[sp - 1];
        int32_t pos = st_idx[sp - 1];
        if (pos >= t->nkeys[u]) {
            sp--;
            continue;
        }
        int32_t base = u * MAX_KEYS;
        int64_t k = t->keys[base + pos];
        if (k > hi_key) {
            break;
        }
        int64_t v = t->vals[base + pos];
        cnt++;
        h = fnv_i64(fnv_i64(h, k), v);
        st_idx[sp - 1] = pos + 1;
        if (!t->is_leaf[u]) {
            int32_t w = t->ch[u * ORDER + pos + 1];
            for (;;) {
                st_node[sp] = w;
                st_idx[sp] = 0;
                sp++;
                if (t->is_leaf[w]) {
                    break;
                }
                w = t->ch[w * ORDER];
            }
        }
    }
    *out_count = cnt;
    *out_hash = h;
}

int main(void) {
    BTree t;
    t.keys = (int64_t *)calloc((size_t)MAX_NODES * MAX_KEYS, sizeof(int64_t));
    t.vals = (int64_t *)calloc((size_t)MAX_NODES * MAX_KEYS, sizeof(int64_t));
    t.ch = (int32_t *)calloc((size_t)MAX_NODES * ORDER, sizeof(int32_t));
    t.nkeys = (int32_t *)calloc((size_t)MAX_NODES, sizeof(int32_t));
    t.is_leaf = (int32_t *)calloc((size_t)MAX_NODES, sizeof(int32_t));
    if (!t.keys || !t.vals || !t.ch || !t.nkeys || !t.is_leaf) {
        free(t.keys);
        free(t.vals);
        free(t.ch);
        free(t.nkeys);
        free(t.is_leaf);
        return 1;
    }
    t.root = 0;
    t.num_nodes = 1;
    t.is_leaf[0] = 1;

    for (uint32_t i = 0; i < N_KEYS; i++) {
        btree_insert(&t, gen_key(i), gen_val(i));
    }

    int64_t hits = 0;
    int64_t misses = 0;
    uint64_t lookup_hash = FNV_OFFSET;
    for (uint32_t q = 0; q < N_LOOKUPS; q++) {
        int64_t qkey;
        if ((q & 3u) != 3u) {
            uint32_t idx = (q * LOOKUP_STRIDE + LOOKUP_OFFSET) & KEY_MASK;
            qkey = gen_key(idx);
        } else {
            qkey = gen_key(N_KEYS + q);
        }
        int64_t res = btree_lookup(&t, qkey);
        if (res >= 0) {
            hits++;
        } else {
            misses++;
        }
        lookup_hash = fnv_i64(lookup_hash, res);
    }

    int32_t st_node[STACK_CAP];
    int32_t st_idx[STACK_CAP];
    int64_t range_keys = 0;
    uint64_t range_hash = FNV_OFFSET;
    for (uint32_t r = 0; r < N_RANGES; r++) {
        uint32_t idx = (r * RANGE_STRIDE + RANGE_OFFSET) & KEY_MASK;
        int64_t lo_key = gen_key(idx);
        int64_t hi_key = (lo_key > MAX_KEY - RANGE_WIDTH) ? MAX_KEY : (lo_key + RANGE_WIDTH);
        btree_range_scan(&t, lo_key, hi_key, st_node, st_idx, &range_keys, &range_hash);
    }

    int32_t height = btree_height(&t);
    printf(
        "w97_btree_bulk order=%d n=%d nodes=%d height=%d lookups=%d hits=%" PRId64
        " misses=%" PRId64 " ranges=%d range_keys=%" PRId64
        " lookup_hash=%016" PRIx64 " range_hash=%016" PRIx64 "\n",
        ORDER,
        N_KEYS,
        t.num_nodes,
        height,
        N_LOOKUPS,
        hits,
        misses,
        N_RANGES,
        range_keys,
        lookup_hash,
        range_hash
    );

    int rc = (hits == EXPECTED_HITS && misses == EXPECTED_MISSES) ? 0 : 1;
    free(t.keys);
    free(t.vals);
    free(t.ch);
    free(t.nkeys);
    free(t.is_leaf);
    return rc;
}
