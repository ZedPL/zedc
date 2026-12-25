/*
 * Deterministic MVCC B+Tree Range Scan Benchmark (C99).
 *
 * Multi-version B+Tree (order 15, linked leaves, flat node & version arenas):
 * multi-version snapshot inserts/updates/deletes, point lookups, snapshot
 * version visibility filtering (xmin/xmax + commit/abort timestamps), and
 * sorted range aggregations with FNV-1a 64-bit checksums.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    ORDER_K = 15,
    KEY_STR = 16,
    CH_STR = 17,
    META_STR = 3,
    VER_STR = 5,
    MAX_NODES = 1536,
    MAX_VERS = 8192,
    MAX_TXNS = 1200,
    INIT_KEYS = 2048,
    INIT_TXNS = 16,
    WORK_TXNS = 1024,
    KEY_SPACE = 8192,
    MUTS_PER_TX = 4,
    LOOKUPS_PER_TX = 32,
    SCANS_PER_TX = 12,
    N_ST = 16
};

typedef struct {
    int64_t meta[MAX_NODES * META_STR];
    int64_t keys[MAX_NODES * KEY_STR];
    int64_t vals[MAX_NODES * CH_STR];
    int64_t ver[MAX_VERS * VER_STR];
    int64_t tx_cts[MAX_TXNS];
    int64_t st[N_ST];
} Tree;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= 0x100000001b3ULL;
    }
    return h;
}

static int64_t parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc > 100000) return 1;
        acc = acc * 10 + (int64_t)(b - '0');
    }
    return (acc > 0 && acc <= 100000) ? acc : 1;
}

static void tree_init(Tree *t, int64_t seed0) {
    memset(t, 0, sizeof(*t));
    t->meta[0] = 1;  /* root is leaf */
    t->meta[1] = 0;  /* nkeys = 0 */
    t->meta[2] = -1; /* next_leaf = -1 */
    t->st[0] = 0;    /* root */
    t->st[1] = 1;    /* n_nodes */
    t->st[2] = 0;    /* n_vers */
    t->st[3] = 1;    /* g_ts */
    t->st[4] = seed0;
}

static int64_t leaf_lb(const int64_t *keys, int64_t node, int64_t n, int64_t key) {
    int64_t base = node * KEY_STR;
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

static int64_t inner_ub(const int64_t *keys, int64_t node, int64_t n, int64_t key) {
    int64_t base = node * KEY_STR;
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

static int64_t find_leaf(const Tree *t, int64_t key) {
    int64_t cur = t->st[0];
    while (t->meta[cur * META_STR] == 0) {
        int64_t n = t->meta[cur * META_STR + 1];
        int64_t idx = inner_ub(t->keys, cur, n, key);
        cur = t->vals[cur * CH_STR + idx];
    }
    return cur;
}

static inline bool tx_visible(const int64_t *tx_cts, int64_t tx_id, int64_t snap_ts, int64_t reader_tx) {
    if (tx_id <= 0 || tx_id >= MAX_TXNS) return false;
    if (tx_id == reader_tx) return true;
    int64_t cts = tx_cts[tx_id];
    return cts > 0 && cts <= snap_ts;
}

typedef struct {
    int64_t found;
    int64_t val;
    int64_t steps;
} VisRes;

static VisRes resolve_version(const Tree *t, int64_t head, int64_t snap_ts, int64_t reader_tx) {
    int64_t cur = head;
    int64_t steps = 0;
    while (cur >= 0 && steps < 64) {
        steps++;
        int64_t vb = cur * VER_STR;
        int64_t xmin = t->ver[vb + 1];
        if (tx_visible(t->tx_cts, xmin, snap_ts, reader_tx)) {
            int64_t xmax = t->ver[vb + 2];
            int64_t flag = t->ver[vb + 4];
            if (flag == 1) {
                return (VisRes){0, 0, steps};
            }
            if (xmax != 0 && tx_visible(t->tx_cts, xmax, snap_ts, reader_tx)) {
                return (VisRes){0, 0, steps};
            }
            return (VisRes){1, t->ver[vb], steps};
        }
        cur = t->ver[vb + 3];
    }
    return (VisRes){0, 0, steps};
}

static int64_t alloc_version(Tree *t, int64_t val, int64_t tx_id, int64_t prev, int64_t flag) {
    int64_t vid = t->st[2];
    if (vid >= MAX_VERS) return -1;
    int64_t vb = vid * VER_STR;
    t->ver[vb] = val;
    t->ver[vb + 1] = tx_id;
    t->ver[vb + 2] = 0;
    t->ver[vb + 3] = prev;
    t->ver[vb + 4] = flag;
    t->st[2] = vid + 1;
    if (prev >= 0) {
        int64_t pb = prev * VER_STR;
        int64_t px = t->ver[pb + 2];
        if (px == 0 || (px > 0 && px < MAX_TXNS && t->tx_cts[px] < 0)) {
            t->ver[pb + 2] = tx_id;
        }
    }
    return vid;
}

static void insert_into_parent(Tree *t, const int64_t *path, int64_t depth, int64_t sep, int64_t rchild) {
    int64_t cur_sep = sep;
    int64_t cur_rc = rchild;
    int64_t lvl = depth - 1;
    while (lvl >= 0) {
        int64_t p = path[lvl];
        int64_t pn = t->meta[p * META_STR + 1];
        int64_t ip = leaf_lb(t->keys, p, pn, cur_sep);
        int64_t kb = p * KEY_STR;
        int64_t cb = p * CH_STR;
        for (int64_t j = pn; j > ip; j--) {
            t->keys[kb + j] = t->keys[kb + j - 1];
            t->vals[cb + j + 1] = t->vals[cb + j];
        }
        t->keys[kb + ip] = cur_sep;
        t->vals[cb + ip + 1] = cur_rc;
        int64_t nn = pn + 1;
        if (nn <= ORDER_K) {
            t->meta[p * META_STR + 1] = nn;
            return;
        }
        /* Split internal node: left=8 keys (0..7), mid=key[8], right=7 keys (9..15) */
        int64_t nid = t->st[1];
        if (nid >= MAX_NODES) {
            t->meta[p * META_STR + 1] = ORDER_K;
            return;
        }
        t->st[1] = nid + 1;
        t->st[5] += 1;
        int64_t mid_key = t->keys[kb + 8];
        int64_t nkb = nid * KEY_STR;
        int64_t ncb = nid * CH_STR;
        for (int64_t j = 0; j < 7; j++) {
            t->keys[nkb + j] = t->keys[kb + 9 + j];
            t->vals[ncb + j] = t->vals[cb + 9 + j];
        }
        t->vals[ncb + 7] = t->vals[cb + 16];
        t->meta[p * META_STR + 1] = 8;
        t->meta[nid * META_STR] = 0;
        t->meta[nid * META_STR + 1] = 7;
        t->meta[nid * META_STR + 2] = -1;
        cur_sep = mid_key;
        cur_rc = nid;
        lvl--;
    }
    /* Create new root */
    int64_t nr = t->st[1];
    if (nr >= MAX_NODES) return;
    t->st[1] = nr + 1;
    t->meta[nr * META_STR] = 0;
    t->meta[nr * META_STR + 1] = 1;
    t->meta[nr * META_STR + 2] = -1;
    t->keys[nr * KEY_STR] = cur_sep;
    t->vals[nr * CH_STR] = t->st[0];
    t->vals[nr * CH_STR + 1] = cur_rc;
    t->st[0] = nr;
}

static void btree_upsert(Tree *t, int64_t key, int64_t val, int64_t tx_id, int64_t flag) {
    int64_t path[8];
    int64_t depth = 0;
    int64_t cur = t->st[0];
    while (t->meta[cur * META_STR] == 0 && depth < 8) {
        path[depth++] = cur;
        int64_t n = t->meta[cur * META_STR + 1];
        int64_t idx = inner_ub(t->keys, cur, n, key);
        cur = t->vals[cur * CH_STR + idx];
    }
    int64_t n = t->meta[cur * META_STR + 1];
    int64_t pos = leaf_lb(t->keys, cur, n, key);
    int64_t kb = cur * KEY_STR;
    int64_t cb = cur * CH_STR;
    if (pos < n && t->keys[kb + pos] == key) {
        int64_t old_head = t->vals[cb + pos];
        int64_t vid = alloc_version(t, val, tx_id, old_head, flag);
        if (vid < 0) return;
        t->vals[cb + pos] = vid;
        if (flag == 1) {
            t->st[8] += 1;
        } else {
            t->st[7] += 1;
        }
        return;
    }
    if (flag == 1) return; /* Do not insert tombstone for absent key */
    int64_t vid = alloc_version(t, val, tx_id, -1, 0);
    if (vid < 0) return;
    t->st[6] += 1;
    for (int64_t j = n; j > pos; j--) {
        t->keys[kb + j] = t->keys[kb + j - 1];
        t->vals[cb + j] = t->vals[cb + j - 1];
    }
    t->keys[kb + pos] = key;
    t->vals[cb + pos] = vid;
    int64_t nn = n + 1;
    if (nn <= ORDER_K) {
        t->meta[cur * META_STR + 1] = nn;
        return;
    }
    /* Split leaf: left=8 keys (0..7), right=8 keys (8..15) */
    int64_t nid = t->st[1];
    if (nid >= MAX_NODES) {
        t->meta[cur * META_STR + 1] = ORDER_K;
        return;
    }
    t->st[1] = nid + 1;
    t->st[5] += 1;
    int64_t nkb = nid * KEY_STR;
    int64_t ncb = nid * CH_STR;
    for (int64_t j = 0; j < 8; j++) {
        t->keys[nkb + j] = t->keys[kb + 8 + j];
        t->vals[ncb + j] = t->vals[cb + 8 + j];
    }
    int64_t old_next = t->meta[cur * META_STR + 2];
    t->meta[cur * META_STR + 1] = 8;
    t->meta[cur * META_STR + 2] = nid;
    t->meta[nid * META_STR] = 1;
    t->meta[nid * META_STR + 1] = 8;
    t->meta[nid * META_STR + 2] = old_next;
    insert_into_parent(t, path, depth, t->keys[nkb], nid);
}

static uint64_t point_lookup(Tree *t, int64_t key, int64_t snap_ts, int64_t reader_tx, uint64_t h) {
    int64_t leaf = find_leaf(t, key);
    int64_t n = t->meta[leaf * META_STR + 1];
    int64_t pos = leaf_lb(t->keys, leaf, n, key);
    if (pos < n && t->keys[leaf * KEY_STR + pos] == key) {
        int64_t head = t->vals[leaf * CH_STR + pos];
        VisRes vr = resolve_version(t, head, snap_ts, reader_tx);
        t->st[13] += vr.steps;
        if (vr.found == 1) {
            t->st[9] += 1;
            return fnv_i64(h, key * 131 + vr.val);
        }
    }
    t->st[10] += 1;
    return h;
}

static uint64_t range_scan(Tree *t, int64_t lo, int64_t hi, int64_t snap_ts, int64_t reader_tx, uint64_t h) {
    int64_t leaf = find_leaf(t, lo);
    int64_t cnt = 0;
    int64_t sum = 0;
    int64_t min_v = 1000000000LL;
    int64_t max_v = -1000000000LL;
    int64_t prev_k = -1;
    int64_t done = 0;
    int64_t steps = 0;
    while (leaf >= 0 && done == 0 && steps < MAX_NODES) {
        steps++;
        int64_t n = t->meta[leaf * META_STR + 1];
        int64_t kb = leaf * KEY_STR;
        int64_t cb = leaf * CH_STR;
        int64_t start = (steps == 1) ? leaf_lb(t->keys, leaf, n, lo) : 0;
        for (int64_t j = start; j < n; j++) {
            int64_t k = t->keys[kb + j];
            if (k > hi) {
                done = 1;
                break;
            }
            if (k > prev_k) {
                prev_k = k;
            }
            VisRes vr = resolve_version(t, t->vals[cb + j], snap_ts, reader_tx);
            t->st[13] += vr.steps;
            if (vr.found == 1) {
                cnt++;
                sum += vr.val;
                if (vr.val < min_v) min_v = vr.val;
                if (vr.val > max_v) max_v = vr.val;
            } else {
                t->st[12] += 1;
            }
        }
        leaf = t->meta[leaf * META_STR + 2];
    }
    t->st[11] += cnt;
    t->st[14] += sum;
    if (cnt == 0) {
        min_v = 0;
        max_v = 0;
    }
    h = fnv_i64(h, cnt * 17 + min_v * 31 + max_v * 53);
    return fnv_i64(h, sum);
}

static uint64_t run_round(Tree *t, int64_t seed0, uint64_t h) {
    tree_init(t, seed0);
    int64_t rng = seed0;
    /* Phase 1: initial multi-tx bulk load */
    for (int64_t tx = 1; tx <= INIT_TXNS; tx++) {
        int64_t per_tx = INIT_KEYS / INIT_TXNS;
        for (int64_t i = 0; i < per_tx; i++) {
            rng = lcg_next(rng);
            int64_t key = (rng >> 8) & (KEY_SPACE - 1);
            rng = lcg_next(rng);
            int64_t val = 100 + ((rng >> 8) % 9000);
            btree_upsert(t, key, val, tx, 0);
        }
        t->st[3] += 1;
        t->tx_cts[tx] = t->st[3];
        t->st[15] += 1;
    }
    int64_t mid_snap = t->st[3];
    /* Phase 2: mixed MVCC workload */
    for (int64_t w = 0; w < WORK_TXNS; w++) {
        int64_t tx = INIT_TXNS + 1 + w;
        rng = lcg_next(rng);
        int64_t g_ts = t->st[3];
        int64_t snap_ts = g_ts;
        if (((rng >> 10) & 3) == 0 && g_ts > 8) {
            int64_t back = ((rng >> 12) % 64) + 1;
            snap_ts = (g_ts > back) ? (g_ts - back) : 1;
        }
        for (int64_t m = 0; m < MUTS_PER_TX; m++) {
            rng = lcg_next(rng);
            int64_t op = (rng >> 8) % 20;
            rng = lcg_next(rng);
            int64_t key = (rng >> 8) & (KEY_SPACE - 1);
            rng = lcg_next(rng);
            int64_t val = 50 + ((rng >> 8) % 9950);
            int64_t flag = (op < 2) ? 1 : 0;
            btree_upsert(t, key, val, tx, flag);
        }
        for (int64_t q = 0; q < LOOKUPS_PER_TX; q++) {
            rng = lcg_next(rng);
            int64_t key = (rng >> 8) & (KEY_SPACE - 1);
            h = point_lookup(t, key, snap_ts, tx, h);
        }
        for (int64_t s = 0; s < SCANS_PER_TX; s++) {
            rng = lcg_next(rng);
            int64_t lo = (rng >> 8) & (KEY_SPACE - 1);
            rng = lcg_next(rng);
            int64_t span = 64 + ((rng >> 8) % 448);
            int64_t hi = lo + span;
            if (hi >= KEY_SPACE) hi = KEY_SPACE - 1;
            h = range_scan(t, lo, hi, snap_ts, tx, h);
        }
        rng = lcg_next(rng);
        if (((rng >> 8) % 20) < 3) {
            t->tx_cts[tx] = -1; /* abort */
        } else {
            t->st[3] += 1;
            t->tx_cts[tx] = t->st[3];
            t->st[15] += 1;
        }
        if (w == WORK_TXNS / 2) {
            mid_snap = t->st[3];
        }
    }
    /* Phase 3: final full-tree sorted verification scans at two snapshots */
    h = range_scan(t, 0, KEY_SPACE - 1, mid_snap, 0, h);
    h = range_scan(t, 0, KEY_SPACE - 1, t->st[3], 0, h);
    t->st[4] = rng;
    for (int64_t i = 0; i < N_ST; i++) {
        h = fnv_i64(h, t->st[i]);
    }
    return h;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    Tree *t = (Tree *)malloc(sizeof(Tree));
    if (!t) return 1;
    int64_t tot[N_ST];
    memset(tot, 0, sizeof(tot));
    uint64_t h = 14695981039346656037ULL;
    for (int64_t r = 0; r < scale; r++) {
        int64_t seed0 = (135792468LL + r * 2654435761LL) & 2147483647LL;
        h = run_round(t, seed0, h);
        for (int64_t i = 0; i < N_ST; i++) {
            tot[i] += t->st[i];
        }
    }
    printf("db_bplus_mvcc_range_scan scale=%" PRId64 " rounds=%" PRId64 " order=%d txns=%" PRId64 "\n",
           scale, scale, ORDER_K, scale * (INIT_TXNS + WORK_TXNS));
    printf("tree nodes=%" PRId64 " splits=%" PRId64 " vers=%" PRId64 " inserts=%" PRId64
           " updates=%" PRId64 " deletes=%" PRId64 "\n",
           tot[1], tot[5], tot[2], tot[6], tot[7], tot[8]);
    printf("mvcc commits=%" PRId64 " pt_hits=%" PRId64 " pt_miss=%" PRId64
           " range_rows=%" PRId64 " range_skip=%" PRId64 " ver_steps=%" PRId64 "\n",
           tot[15], tot[9], tot[10], tot[11], tot[12], tot[13]);
    printf("verify agg_sum=%" PRId64 " fnv64=%016" PRIx64 "\n", tot[14], h);
    free(t);
    return 0;
}
