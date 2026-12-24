/*
 * In-Memory Order-16 B+Tree Index Benchmark (ISO C99).
 *
 * Exercises deterministic uniform + Zipf(s=1.0) inserts with top-down preemptive
 * leaf/internal splits, bulk updates, point lookups, leaf-sibling range scans,
 * and full B+Tree sorted/separator invariant verification.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_KEYS 15
#define MAX_NODES 1536
#define KEY_MASK 131071
#define ZIPF_N 256
#define N_UNIFORM 3072
#define N_ZIPF 2048
#define N_UPDATES 1536
#define N_LOOKUPS 1024
#define N_SCANS 192

typedef struct {
    int64_t nkeys[MAX_NODES];
    int64_t next_leaf[MAX_NODES];
    int64_t keys[MAX_NODES * 16];
    int64_t vals[MAX_NODES * 16];
    int64_t child[MAX_NODES * 16];
    int64_t ins_keys[N_UNIFORM + N_ZIPF];
    int64_t ins_count;
    int64_t root;
    int64_t num_nodes;
    int64_t height;
    int64_t leaf_count;
    int64_t leaf_splits;
    int64_t internal_splits;
} BPlusTree;

typedef struct {
    int64_t max_height;
    int64_t nodes;
    int64_t leaves;
    int64_t leaf_splits;
    int64_t internal_splits;
    int64_t entries;
    int64_t updates_hit;
    int64_t updates_ins;
    int64_t point_hits;
    int64_t point_sum;
    int64_t scan_rows;
    int64_t scan_sum;
    int64_t invariants_ok;
    uint64_t fnv;
} BenchStats;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int i = 0; i < 4; i++) {
        h ^= (uint64_t)((v >> (i * 8)) & 0xffu);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv_u64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(uv & 0xffffffffULL));
    h = fnv_u32(h, (uint32_t)((uv >> 32) & 0xffffffffULL));
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (int64_t)(c - '0');
    }
    if (acc > 0 && acc <= 1000000) return acc;
    return def_val;
}

static int64_t lower_bound(const int64_t *arr, int64_t base, int64_t n, int64_t key) {
    int64_t lo = 0;
    int64_t hi = n;
    while (lo < hi) {
        int64_t mid = (lo + hi) >> 1;
        if (arr[base + mid] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static void build_zipf_cdf(int64_t *cdf) {
    int64_t acc = 0;
    for (int64_t i = 0; i < ZIPF_N; i++) {
        acc += 1000000LL / (i + 1);
        cdf[i] = acc;
    }
}

static int64_t zipf_key(const int64_t *cdf, int64_t zipf_total, int64_t r1, int64_t round) {
    int64_t u = r1 % zipf_total;
    int64_t rank = lower_bound(cdf, 0, ZIPF_N, u + 1);
    return (rank * 499 + 17 + round * 131) & KEY_MASK;
}

static void split_child(BPlusTree *bt, int64_t p, int64_t ci) {
    int64_t pb = p << 4;
    int64_t y = bt->child[pb + ci];
    int64_t yb = y << 4;
    int64_t z = bt->num_nodes;
    int64_t zb = z << 4;
    int64_t old_nl = bt->next_leaf[y];
    int64_t is_leaf = (old_nl >= -1) ? 1 : 0;
    int64_t pn = bt->nkeys[p];
    int64_t sep = bt->keys[yb + (is_leaf ? 8 : 7)];

    for (int64_t k = 0; k < 7; k++) {
        bt->keys[zb + k] = bt->keys[yb + 8 + k];
    }
    if (is_leaf) {
        for (int64_t k = 0; k < 7; k++) {
            bt->vals[zb + k] = bt->vals[yb + 8 + k];
        }
        bt->next_leaf[z] = old_nl;
        bt->next_leaf[y] = z;
        bt->nkeys[y] = 8;
        bt->nkeys[z] = 7;
        bt->leaf_count += 1;
        bt->leaf_splits += 1;
    } else {
        for (int64_t k = 0; k < 8; k++) {
            bt->child[zb + k] = bt->child[yb + 8 + k];
        }
        bt->next_leaf[z] = -2;
        bt->nkeys[y] = 7;
        bt->nkeys[z] = 7;
        bt->internal_splits += 1;
    }

    for (int64_t j = pn - 1; j >= ci; j--) {
        bt->keys[pb + j + 1] = bt->keys[pb + j];
    }
    bt->keys[pb + ci] = sep;
    for (int64_t j = pn; j >= ci + 1; j--) {
        bt->child[pb + j + 1] = bt->child[pb + j];
    }
    bt->child[pb + ci + 1] = z;
    bt->nkeys[p] = pn + 1;
    bt->num_nodes += 1;
}

/* mode == 0: insert/overwrite; mode == 1: update existing or insert new. Returns 1 if existed. */
static int64_t btree_upsert(BPlusTree *bt, int64_t key, int64_t val, int64_t mode) {
    if (bt->nkeys[bt->root] == MAX_KEYS) {
        int64_t nr = bt->num_nodes;
        bt->nkeys[nr] = 0;
        bt->next_leaf[nr] = -2;
        bt->child[nr << 4] = bt->root;
        bt->num_nodes += 1;
        split_child(bt, nr, 0);
        bt->root = nr;
        bt->height += 1;
    }
    int64_t u = bt->root;
    for (;;) {
        int64_t ub = u << 4;
        int64_t un = bt->nkeys[u];
        if (bt->next_leaf[u] != -2) {
            int64_t pos = lower_bound(bt->keys, ub, un, key);
            if (pos < un && bt->keys[ub + pos] == key) {
                if (mode == 1) {
                    int64_t ov = bt->vals[ub + pos];
                    bt->vals[ub + pos] = (ov * 3 + val) % 1000000 + 1;
                } else {
                    bt->vals[ub + pos] = val;
                }
                return 1;
            }
            for (int64_t j = un - 1; j >= pos; j--) {
                bt->keys[ub + j + 1] = bt->keys[ub + j];
                bt->vals[ub + j + 1] = bt->vals[ub + j];
            }
            bt->keys[ub + pos] = key;
            bt->vals[ub + pos] = (mode == 1) ? (val + 1) : val;
            bt->nkeys[u] = un + 1;
            return 0;
        }
        int64_t ci = lower_bound(bt->keys, ub, un, key + 1);
        int64_t c = bt->child[ub + ci];
        if (bt->nkeys[c] == MAX_KEYS) {
            split_child(bt, u, ci);
            if (key >= bt->keys[ub + ci]) ci += 1;
            u = bt->child[ub + ci];
        } else {
            u = c;
        }
    }
}

static int64_t find_leaf(const BPlusTree *bt, int64_t key) {
    int64_t u = bt->root;
    while (bt->next_leaf[u] == -2) {
        int64_t ub = u << 4;
        int64_t ci = lower_bound(bt->keys, ub, bt->nkeys[u], key + 1);
        u = bt->child[ub + ci];
    }
    return u;
}

static int64_t btree_lookup(const BPlusTree *bt, int64_t key) {
    int64_t leaf = find_leaf(bt, key);
    int64_t lb = leaf << 4;
    int64_t ln = bt->nkeys[leaf];
    int64_t pos = lower_bound(bt->keys, lb, ln, key);
    if (pos < ln && bt->keys[lb + pos] == key) return bt->vals[lb + pos];
    return -1;
}

static int64_t subtree_min_key(const BPlusTree *bt, int64_t u) {
    while (bt->next_leaf[u] == -2) {
        u = bt->child[u << 4];
    }
    return bt->keys[u << 4];
}

static int64_t subtree_max_key(const BPlusTree *bt, int64_t u) {
    while (bt->next_leaf[u] == -2) {
        u = bt->child[(u << 4) + bt->nkeys[u]];
    }
    return bt->keys[(u << 4) + bt->nkeys[u] - 1];
}

static int64_t verify_invariants(const BPlusTree *bt, int64_t *out_entries, uint64_t *h) {
    int64_t ok = 1;
    int64_t leaf = bt->root;
    while (bt->next_leaf[leaf] == -2) {
        leaf = bt->child[leaf << 4];
    }
    int64_t prev_key = -1;
    int64_t chain_leaves = 0;
    int64_t entries = 0;
    int64_t steps = 0;
    while (leaf != -1 && steps <= bt->num_nodes) {
        int64_t lb = leaf << 4;
        int64_t ln = bt->nkeys[leaf];
        if (ln <= 0 || ln > MAX_KEYS || bt->next_leaf[leaf] == -2) ok = 0;
        for (int64_t i = 0; i < ln; i++) {
            int64_t k = bt->keys[lb + i];
            if (k <= prev_key) ok = 0;
            prev_key = k;
            entries += 1;
        }
        chain_leaves += 1;
        leaf = bt->next_leaf[leaf];
        steps += 1;
    }
    if (leaf != -1 || chain_leaves != bt->leaf_count) ok = 0;

    for (int64_t u = 0; u < bt->num_nodes; u++) {
        if (bt->next_leaf[u] == -2) {
            int64_t ub = u << 4;
            int64_t un = bt->nkeys[u];
            if (un <= 0 || un > MAX_KEYS) ok = 0;
            for (int64_t j = 0; j < un; j++) {
                if (j + 1 < un && bt->keys[ub + j] >= bt->keys[ub + j + 1]) ok = 0;
                int64_t lc = bt->child[ub + j];
                int64_t rc = bt->child[ub + j + 1];
                if (lc < 0 || lc >= bt->num_nodes || rc < 0 || rc >= bt->num_nodes) {
                    ok = 0;
                } else {
                    if (subtree_max_key(bt, lc) >= bt->keys[ub + j]) ok = 0;
                    if (subtree_min_key(bt, rc) < bt->keys[ub + j]) ok = 0;
                }
            }
        }
    }
    *out_entries = entries;
    *h = fnv_u32(*h, (uint32_t)entries);
    *h = fnv_u32(*h, (uint32_t)chain_leaves);
    *h = fnv_u32(*h, (uint32_t)ok);
    return ok;
}

static void init_btree(BPlusTree *bt) {
    for (int64_t i = 0; i < MAX_NODES; i++) {
        bt->nkeys[i] = 0;
        bt->next_leaf[i] = -2;
    }
    bt->next_leaf[0] = -1;
    for (int64_t i = 0; i < MAX_NODES * 16; i++) {
        bt->keys[i] = 0;
        bt->vals[i] = 0;
        bt->child[i] = -1;
    }
    bt->ins_count = 0;
    bt->root = 0;
    bt->num_nodes = 1;
    bt->height = 1;
    bt->leaf_count = 1;
    bt->leaf_splits = 0;
    bt->internal_splits = 0;
}

static void run_round(int64_t round, const int64_t *cdf, int64_t zipf_total, BenchStats *st) {
    BPlusTree *bt = (BPlusTree *)malloc(sizeof(BPlusTree));
    if (!bt) exit(1);
    init_btree(bt);

    int64_t s = (135792468LL + round * 26544357LL) & 2147483647LL;
    for (int64_t i = 0; i < N_UNIFORM; i++) {
        s = lcg_next(s);
        int64_t s2 = lcg_next(s);
        int64_t key = (s >> 4) & KEY_MASK;
        int64_t val = ((s2 >> 4) % 50000) + 100;
        btree_upsert(bt, key, val, 0);
        bt->ins_keys[bt->ins_count++] = key;
        s = s2;
    }
    for (int64_t i = 0; i < N_ZIPF; i++) {
        s = lcg_next(s);
        int64_t s2 = lcg_next(s);
        int64_t key = zipf_key(cdf, zipf_total, s >> 4, round);
        int64_t val = ((s2 >> 4) % 50000) + 50100;
        btree_upsert(bt, key, val, 0);
        bt->ins_keys[bt->ins_count++] = key;
        s = s2;
    }

    int64_t uhit = 0;
    int64_t uins = 0;
    for (int64_t i = 0; i < N_UPDATES; i++) {
        s = lcg_next(s);
        int64_t s2 = lcg_next(s);
        int64_t key = ((i & 1) == 0) ? zipf_key(cdf, zipf_total, s >> 4, round) : ((s >> 4) & KEY_MASK);
        int64_t delta = ((s2 >> 4) % 10000) + 7;
        int64_t existed = btree_upsert(bt, key, delta, 1);
        uhit += existed;
        uins += (1 - existed);
        s = s2;
    }

    uint64_t h = st->fnv;
    h = fnv_u32(h, (uint32_t)bt->height);
    h = fnv_u32(h, (uint32_t)bt->num_nodes);
    h = fnv_u32(h, (uint32_t)bt->leaf_count);
    h = fnv_u32(h, (uint32_t)bt->leaf_splits);
    h = fnv_u32(h, (uint32_t)bt->internal_splits);

    int64_t phits = 0;
    int64_t psum = 0;
    for (int64_t q = 0; q < N_LOOKUPS; q++) {
        s = lcg_next(s);
        int64_t r1 = s >> 4;
        int64_t m4 = q & 3;
        int64_t qk = (m4 < 2) ? zipf_key(cdf, zipf_total, r1, round)
                              : ((m4 == 2) ? bt->ins_keys[r1 % bt->ins_count] : (r1 & KEY_MASK));
        int64_t val = btree_lookup(bt, qk);
        if (val >= 0) {
            phits += 1;
            psum += val;
            h = fnv_u32(h, (uint32_t)(((qk & 0xffffLL) << 16) | (val & 0xffffLL)));
        } else {
            h = fnv_u32(h, (uint32_t)((qk & 0xffffLL) << 16));
        }
    }

    int64_t srows = 0;
    int64_t ssum = 0;
    for (int64_t q = 0; q < N_SCANS; q++) {
        s = lcg_next(s);
        int64_t s2 = lcg_next(s);
        int64_t lo_k = (s >> 4) % 118000;
        int64_t hi_k = lo_k + 1200 + ((s2 >> 4) % 4800);
        int64_t leaf = find_leaf(bt, lo_k);
        int64_t done = 0;
        while (leaf != -1 && !done) {
            int64_t lb = leaf << 4;
            int64_t ln = bt->nkeys[leaf];
            int64_t pos = lower_bound(bt->keys, lb, ln, lo_k);
            while (pos < ln && !done) {
                int64_t k = bt->keys[lb + pos];
                if (k > hi_k) {
                    done = 1;
                } else {
                    int64_t v = bt->vals[lb + pos];
                    srows += 1;
                    ssum += v;
                    h = fnv_u64(h, (k << 20) ^ v);
                    pos += 1;
                }
            }
            if (!done) leaf = bt->next_leaf[leaf];
        }
        s = s2;
    }

    int64_t entries = 0;
    int64_t ok = verify_invariants(bt, &entries, &h);

    if (bt->height > st->max_height) st->max_height = bt->height;
    st->nodes += bt->num_nodes;
    st->leaves += bt->leaf_count;
    st->leaf_splits += bt->leaf_splits;
    st->internal_splits += bt->internal_splits;
    st->entries += entries;
    st->updates_hit += uhit;
    st->updates_ins += uins;
    st->point_hits += phits;
    st->point_sum += psum;
    st->scan_rows += srows;
    st->scan_sum += ssum;
    st->invariants_ok = st->invariants_ok && ok;
    st->fnv = h;
    free(bt);
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t cdf[ZIPF_N];
    build_zipf_cdf(cdf);
    int64_t zipf_total = cdf[ZIPF_N - 1];

    BenchStats st = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14695981039346656037ULL};
    for (int64_t r = 0; r < scale; r++) {
        run_round(r, cdf, zipf_total, &st);
    }

    printf("bplus_index_scan scale=%lld rounds=%lld uniform=%d zipf=%d updates=%d lookups=%d scans=%d\n",
           (long long)scale, (long long)scale, N_UNIFORM, N_ZIPF, N_UPDATES, N_LOOKUPS, N_SCANS);
    printf("tree height=%lld nodes=%lld leaves=%lld leaf_splits=%lld internal_splits=%lld entries=%lld "
           "invariants=%s\n",
           (long long)st.max_height, (long long)st.nodes, (long long)st.leaves,
           (long long)st.leaf_splits, (long long)st.internal_splits, (long long)st.entries,
           st.invariants_ok ? "PASS" : "FAIL");
    printf("result updates_hit=%lld updates_ins=%lld point_hits=%lld point_sum=%lld scan_rows=%lld "
           "scan_sum=%lld fnv64=%016llx\n",
           (long long)st.updates_hit, (long long)st.updates_ins, (long long)st.point_hits,
           (long long)st.point_sum, (long long)st.scan_rows, (long long)st.scan_sum,
           (unsigned long long)st.fnv);
    return st.invariants_ok ? 0 : 1;
}
