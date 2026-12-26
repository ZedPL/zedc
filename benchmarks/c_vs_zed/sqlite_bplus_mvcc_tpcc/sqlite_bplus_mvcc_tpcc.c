/* In-Memory B+Tree MVCC Snapshot Isolation Engine + Castagnoli CRC32C WAL
 * + Deterministic TPC-C Order-Entry Benchmark Workload (C99 Reference).
 * Pure deterministic computation, bit-exact parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define B_MAX 15
#define B_SPLIT 7
#define B_STRIDE 16
#define MAX_NODES 4096
#define MAX_VERS 40960
#define MAX_TXNS 4096
#define MAX_UNDO 256
#define WAL_CAP 8192
#define WAL_STRIDE 8

#define N_WH 2
#define N_DIST 4
#define N_CUST 160
#define N_ITEMS 600
#define INIT_ORDERS 20
#define TXNS_PER_ROUND 1600
#define ROUNDS_PER_SCALE 2

#define TBL_WAREHOUSE 1
#define TBL_DISTRICT 2
#define TBL_CUSTOMER 3
#define TBL_ITEM 4
#define TBL_STOCK 5
#define TBL_ORDER 6
#define TBL_NEW_ORDER 7
#define TBL_ORDER_LINE 8

#define TX_ACTIVE 0
#define TX_COMMITTED 1
#define TX_ABORTED 2

#define WAL_BEGIN 1
#define WAL_PUT 2
#define WAL_UPDATE 3
#define WAL_COMMIT 4
#define WAL_ABORT 5

#define CRC32C_POLY 0x82F63B78ULL
#define U32_MASK 0xFFFFFFFFULL
#define FNV_OFFSET_HI 3421674724ULL
#define FNV_OFFSET_LO 2216829733ULL

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Hash64;

typedef struct {
    int64_t found;
    int64_t val1;
    int64_t val2;
    int64_t steps;
} ReadRes;

typedef struct {
    int64_t n_meta[MAX_NODES * 3];
    int64_t n_keys[MAX_NODES * B_STRIDE];
    int64_t n_child[MAX_NODES * B_STRIDE];
    int64_t ver[MAX_VERS * 5];
    int64_t tx[MAX_TXNS * 3];
    int64_t wal[WAL_CAP * WAL_STRIDE];
    int64_t undo_ver[MAX_UNDO];
    int64_t root;
    int64_t n_nodes;
    int64_t n_vers;
    int64_t n_txns;
    int64_t global_ts;
    int64_t wal_lsn;
    int64_t wal_len;
    uint64_t wal_crc;
    int64_t undo_cnt;
    int64_t active_snap_tx;
    int64_t active_snap_age;
    int64_t st[16];
    Hash64 db_h;
    Hash64 wal_h;
    int64_t rng;
} Engine;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline Hash64 fnv64_step(Hash64 h, int64_t v) {
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t x = lo ^ ((uv >> (k * 8)) & 255ULL);
        uint64_t p = x * 435ULL;
        uint64_t nhi = (hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & U32_MASK;
        hi = nhi;
        lo = p & U32_MASK;
    }
    Hash64 out = {hi, lo};
    return out;
}

static inline uint64_t crc32c_u32(uint64_t crc, int64_t w) {
    uint64_t c = crc ^ ((uint64_t)w & U32_MASK);
    for (int i = 0; i < 32; i++) {
        if ((c & 1ULL) != 0ULL) {
            c = (c >> 1) ^ CRC32C_POLY;
        } else {
            c = c >> 1;
        }
    }
    return c & U32_MASK;
}

static inline uint64_t crc32c_u64(uint64_t crc, int64_t v) {
    uint64_t c1 = crc32c_u32(crc, (int64_t)((uint64_t)v & U32_MASK));
    return crc32c_u32(c1, (int64_t)(((uint64_t)v >> 32) & U32_MASK));
}

static inline int64_t mk_key(int64_t tbl, int64_t body) {
    return tbl * 1099511627776LL + body;
}

static inline int64_t k_wh(int64_t w) {
    return mk_key(TBL_WAREHOUSE, w);
}

static inline int64_t k_dist(int64_t w, int64_t d) {
    return mk_key(TBL_DISTRICT, w * 256LL + d);
}

static inline int64_t k_cust(int64_t w, int64_t d, int64_t c) {
    return mk_key(TBL_CUSTOMER, w * 1048576LL + d * 4096LL + c);
}

static inline int64_t k_item(int64_t item) {
    return mk_key(TBL_ITEM, item);
}

static inline int64_t k_stock(int64_t w, int64_t item) {
    return mk_key(TBL_STOCK, w * 65536LL + item);
}

static inline int64_t k_order(int64_t w, int64_t d, int64_t o) {
    return mk_key(TBL_ORDER, w * 16777216LL + d * 262144LL + o);
}

static inline int64_t k_new_order(int64_t w, int64_t d, int64_t o) {
    return mk_key(TBL_NEW_ORDER, w * 16777216LL + d * 262144LL + o);
}

static inline int64_t k_order_line(int64_t w, int64_t d, int64_t o, int64_t ol) {
    return mk_key(TBL_ORDER_LINE, w * 268435456LL + d * 4194304LL + o * 64LL + ol);
}

static void wal_checkpoint(Engine *e) {
    uint64_t rcrc = 0ULL;
    for (int64_t i = 0; i < e->wal_len; i++) {
        int64_t b = i * WAL_STRIDE;
        int64_t lsn = e->wal[b + 0];
        int64_t tx_id = e->wal[b + 1];
        int64_t op = e->wal[b + 2];
        int64_t key = e->wal[b + 3];
        int64_t v1 = e->wal[b + 4];
        int64_t v2 = e->wal[b + 5];
        int64_t pcrc = e->wal[b + 6];
        int64_t fcrc = e->wal[b + 7];
        uint64_t c = crc32c_u64((uint64_t)pcrc, lsn);
        c = crc32c_u64(c, tx_id);
        c = crc32c_u64(c, op);
        c = crc32c_u64(c, key);
        c = crc32c_u64(c, v1);
        c = crc32c_u64(c, v2);
        if ((int64_t)c == fcrc) {
            rcrc = c;
            if (op == WAL_PUT || op == WAL_UPDATE) {
                int64_t tstate = (tx_id > 0 && tx_id <= e->n_txns) ? e->tx[tx_id * 3 + 0] : TX_ABORTED;
                if (tstate == TX_COMMITTED) {
                    e->wal_h = fnv64_step(e->wal_h, key ^ v1 ^ v2);
                }
            }
        }
    }
    e->wal_h = fnv64_step(e->wal_h, (int64_t)rcrc);
    e->wal_len = 0;
    e->st[14] += 1;
}

static void wal_append(Engine *e, int64_t tx_id, int64_t op, int64_t key, int64_t v1, int64_t v2) {
    if (e->wal_len >= WAL_CAP - 2) {
        wal_checkpoint(e);
    }
    e->wal_lsn += 1;
    int64_t lsn = e->wal_lsn;
    uint64_t pcrc = e->wal_crc;
    uint64_t c = crc32c_u64(pcrc, lsn);
    c = crc32c_u64(c, tx_id);
    c = crc32c_u64(c, op);
    c = crc32c_u64(c, key);
    c = crc32c_u64(c, v1);
    c = crc32c_u64(c, v2);
    int64_t b = e->wal_len * WAL_STRIDE;
    e->wal[b + 0] = lsn;
    e->wal[b + 1] = tx_id;
    e->wal[b + 2] = op;
    e->wal[b + 3] = key;
    e->wal[b + 4] = v1;
    e->wal[b + 5] = v2;
    e->wal[b + 6] = (int64_t)pcrc;
    e->wal[b + 7] = (int64_t)c;
    e->wal_len += 1;
    e->wal_crc = c;
    e->st[13] += 1;
}

static int64_t alloc_node(Engine *e, int64_t is_leaf) {
    int64_t id = e->n_nodes;
    e->n_nodes += 1;
    e->n_meta[id * 3 + 0] = is_leaf;
    e->n_meta[id * 3 + 1] = 0;
    e->n_meta[id * 3 + 2] = -1;
    e->st[8] += 1;
    return id;
}

static int64_t alloc_ver(Engine *e, int64_t v1, int64_t v2, int64_t xmin, int64_t prev) {
    int64_t id = e->n_vers;
    e->n_vers += 1;
    int64_t b = id * 5;
    e->ver[b + 0] = v1;
    e->ver[b + 1] = v2;
    e->ver[b + 2] = xmin;
    e->ver[b + 3] = 0;
    e->ver[b + 4] = prev;
    e->st[10] += 1;
    return id;
}

static int64_t btree_lower_bound(const Engine *e, int64_t node, int64_t key) {
    int64_t lo = 0;
    int64_t hi = e->n_meta[node * 3 + 1];
    int64_t base = node * B_STRIDE;
    while (lo < hi) {
        int64_t mid = (lo + hi) >> 1;
        if (e->n_keys[base + mid] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static int64_t btree_find_leaf(const Engine *e, int64_t key) {
    int64_t cur = e->root;
    while (e->n_meta[cur * 3 + 0] == 0) {
        int64_t n = e->n_meta[cur * 3 + 1];
        int64_t base = cur * B_STRIDE;
        int64_t lo = 0;
        int64_t hi = n;
        while (lo < hi) {
            int64_t mid = (lo + hi) >> 1;
            if (e->n_keys[base + mid] <= key) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        cur = e->n_child[base + lo];
    }
    return cur;
}

static void btree_split_child(Engine *e, int64_t parent, int64_t ci) {
    int64_t child = e->n_child[parent * B_STRIDE + ci];
    int64_t is_leaf = e->n_meta[child * 3 + 0];
    int64_t right = alloc_node(e, is_leaf);
    int64_t cbase = child * B_STRIDE;
    int64_t rbase = right * B_STRIDE;
    int64_t pbase = parent * B_STRIDE;
    int64_t promo_key = 0;

    if (is_leaf == 1) {
        int64_t rcnt = B_MAX - B_SPLIT;
        for (int64_t j = 0; j < rcnt; j++) {
            e->n_keys[rbase + j] = e->n_keys[cbase + B_SPLIT + j];
            e->n_child[rbase + j] = e->n_child[cbase + B_SPLIT + j];
        }
        e->n_meta[child * 3 + 1] = B_SPLIT;
        e->n_meta[right * 3 + 1] = rcnt;
        e->n_meta[right * 3 + 2] = e->n_meta[child * 3 + 2];
        e->n_meta[child * 3 + 2] = right;
        promo_key = e->n_keys[rbase + 0];
    } else {
        promo_key = e->n_keys[cbase + B_SPLIT];
        int64_t rcnt = B_MAX - B_SPLIT - 1;
        for (int64_t j = 0; j < rcnt; j++) {
            e->n_keys[rbase + j] = e->n_keys[cbase + B_SPLIT + 1 + j];
        }
        for (int64_t j = 0; j <= rcnt; j++) {
            e->n_child[rbase + j] = e->n_child[cbase + B_SPLIT + 1 + j];
        }
        e->n_meta[child * 3 + 1] = B_SPLIT;
        e->n_meta[right * 3 + 1] = rcnt;
    }

    int64_t pn = e->n_meta[parent * 3 + 1];
    for (int64_t j = pn; j > ci; j--) {
        e->n_keys[pbase + j] = e->n_keys[pbase + j - 1];
        e->n_child[pbase + j + 1] = e->n_child[pbase + j];
    }
    e->n_keys[pbase + ci] = promo_key;
    e->n_child[pbase + ci + 1] = right;
    e->n_meta[parent * 3 + 1] = pn + 1;
    e->st[9] += 1;
}

static void btree_insert_nonfull(Engine *e, int64_t key, int64_t ver_id) {
    int64_t r = e->root;
    if (e->n_meta[r * 3 + 1] == B_MAX) {
        int64_t nr = alloc_node(e, 0);
        e->n_child[nr * B_STRIDE + 0] = r;
        e->root = nr;
        btree_split_child(e, nr, 0);
    }
    int64_t cur = e->root;
    while (e->n_meta[cur * 3 + 0] == 0) {
        int64_t n = e->n_meta[cur * 3 + 1];
        int64_t base = cur * B_STRIDE;
        int64_t lo = 0;
        int64_t hi = n;
        while (lo < hi) {
            int64_t mid = (lo + hi) >> 1;
            if (e->n_keys[base + mid] <= key) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        int64_t ch = e->n_child[base + lo];
        if (e->n_meta[ch * 3 + 1] == B_MAX) {
            btree_split_child(e, cur, lo);
            if (e->n_keys[base + lo] <= key) {
                lo += 1;
            }
            ch = e->n_child[base + lo];
        }
        cur = ch;
    }
    int64_t base = cur * B_STRIDE;
    int64_t n = e->n_meta[cur * 3 + 1];
    int64_t pos = btree_lower_bound(e, cur, key);
    if (pos < n && e->n_keys[base + pos] == key) {
        e->n_child[base + pos] = ver_id;
        return;
    }
    for (int64_t j = n; j > pos; j--) {
        e->n_keys[base + j] = e->n_keys[base + j - 1];
        e->n_child[base + j] = e->n_child[base + j - 1];
    }
    e->n_keys[base + pos] = key;
    e->n_child[base + pos] = ver_id;
    e->n_meta[cur * 3 + 1] = n + 1;
}

static int64_t mvcc_visible(const Engine *e, int64_t vid, int64_t self_tx, int64_t snap_ts) {
    int64_t b = vid * 5;
    int64_t xmin = e->ver[b + 2];
    int64_t xmax = e->ver[b + 3];
    int64_t created = 0;
    if (xmin == self_tx) {
        created = 1;
    } else if (xmin > 0 && e->tx[xmin * 3 + 0] == TX_COMMITTED && e->tx[xmin * 3 + 2] <= snap_ts) {
        created = 1;
    }
    if (created == 0) {
        return 0;
    }
    if (xmax == 0) {
        return 1;
    }
    if (xmax == self_tx) {
        return 0;
    }
    if (e->tx[xmax * 3 + 0] == TX_COMMITTED && e->tx[xmax * 3 + 2] <= snap_ts) {
        return 0;
    }
    return 1;
}

static ReadRes mvcc_read_ver(const Engine *e, int64_t head, int64_t self_tx, int64_t snap_ts) {
    int64_t cur = head;
    int64_t steps = 0;
    while (cur >= 0) {
        steps += 1;
        if (mvcc_visible(e, cur, self_tx, snap_ts) == 1) {
            int64_t b = cur * 5;
            ReadRes r = {1, e->ver[b + 0], e->ver[b + 1], steps};
            return r;
        }
        cur = e->ver[cur * 5 + 4];
    }
    ReadRes r = {0, 0, 0, steps};
    return r;
}

static ReadRes mvcc_get(Engine *e, int64_t key, int64_t self_tx, int64_t snap_ts) {
    int64_t leaf = btree_find_leaf(e, key);
    int64_t n = e->n_meta[leaf * 3 + 1];
    int64_t pos = btree_lower_bound(e, leaf, key);
    int64_t base = leaf * B_STRIDE;
    if (pos < n && e->n_keys[base + pos] == key) {
        ReadRes r = mvcc_read_ver(e, e->n_child[base + pos], self_tx, snap_ts);
        e->st[11] += r.steps;
        return r;
    }
    ReadRes r = {0, 0, 0, 0};
    return r;
}

static int64_t tx_begin(Engine *e, int64_t log_wal) {
    e->n_txns += 1;
    int64_t tid = e->n_txns;
    int64_t sts = e->global_ts;
    e->tx[tid * 3 + 0] = TX_ACTIVE;
    e->tx[tid * 3 + 1] = sts;
    e->tx[tid * 3 + 2] = 0;
    if (log_wal == 1) {
        wal_append(e, tid, WAL_BEGIN, 0, sts, 0);
    }
    return tid;
}

static void tx_commit(Engine *e, int64_t tid, int64_t log_wal) {
    e->global_ts += 1;
    int64_t cts = e->global_ts;
    e->tx[tid * 3 + 0] = TX_COMMITTED;
    e->tx[tid * 3 + 2] = cts;
    if (log_wal == 1) {
        wal_append(e, tid, WAL_COMMIT, 0, cts, 0);
    }
    e->st[5] += 1;
}

static void tx_abort(Engine *e, int64_t tid) {
    for (int64_t i = 0; i < e->undo_cnt; i++) {
        int64_t v = e->undo_ver[i];
        if (v >= 0 && e->ver[v * 5 + 3] == tid) {
            e->ver[v * 5 + 3] = 0;
        }
    }
    e->undo_cnt = 0;
    e->tx[tid * 3 + 0] = TX_ABORTED;
    wal_append(e, tid, WAL_ABORT, 0, 0, 0);
    e->st[6] += 1;
}

/* Returns 1 on success, 0 on First-Committer-Wins write-write conflict. */
static int64_t mvcc_put(Engine *e, int64_t key, int64_t v1, int64_t v2,
                        int64_t tid, int64_t snap_ts, int64_t track_undo, int64_t log_wal) {
    int64_t leaf = btree_find_leaf(e, key);
    int64_t n = e->n_meta[leaf * 3 + 1];
    int64_t pos = btree_lower_bound(e, leaf, key);
    int64_t base = leaf * B_STRIDE;
    if (pos < n && e->n_keys[base + pos] == key) {
        int64_t head = e->n_child[base + pos];
        int64_t hxm = e->ver[head * 5 + 2];
        if (hxm != tid && hxm > 0) {
            int64_t hst = e->tx[hxm * 3 + 0];
            int64_t hcts = e->tx[hxm * 3 + 2];
            if (hst == TX_ACTIVE || (hst == TX_COMMITTED && hcts > snap_ts)) {
                e->st[7] += 1;
                return 0;
            }
        }
        int64_t prev_vis = head;
        if (hxm == tid) {
            e->ver[head * 5 + 0] = v1;
            e->ver[head * 5 + 1] = v2;
            if (log_wal == 1) {
                wal_append(e, tid, WAL_UPDATE, key, v1, v2);
            }
            return 1;
        }
        if (hxm > 0 && e->tx[hxm * 3 + 0] == TX_COMMITTED) {
            e->ver[head * 5 + 3] = tid;
            if (track_undo == 1 && e->undo_cnt < MAX_UNDO) {
                e->undo_ver[e->undo_cnt] = head;
                e->undo_cnt += 1;
            }
        }
        int64_t nv = alloc_ver(e, v1, v2, tid, prev_vis);
        e->n_child[base + pos] = nv;
        if (log_wal == 1) {
            wal_append(e, tid, WAL_UPDATE, key, v1, v2);
        }
        return 1;
    }
    int64_t nv = alloc_ver(e, v1, v2, tid, -1);
    btree_insert_nonfull(e, key, nv);
    if (log_wal == 1) {
        wal_append(e, tid, WAL_PUT, key, v1, v2);
    }
    return 1;
}

static void mvcc_vacuum(Engine *e, int64_t min_active_ts) {
    int64_t cur = e->root;
    while (e->n_meta[cur * 3 + 0] == 0) {
        cur = e->n_child[cur * B_STRIDE + 0];
    }
    while (cur >= 0) {
        int64_t n = e->n_meta[cur * 3 + 1];
        int64_t base = cur * B_STRIDE;
        for (int64_t i = 0; i < n; i++) {
            int64_t head = e->n_child[base + i];
            int64_t prev_v = head;
            int64_t v = (head >= 0) ? e->ver[head * 5 + 4] : -1;
            while (v >= 0) {
                int64_t nxt = e->ver[v * 5 + 4];
                int64_t xmax = e->ver[v * 5 + 3];
                int64_t xmin = e->ver[v * 5 + 2];
                int64_t dead = 0;
                if (xmin > 0 && e->tx[xmin * 3 + 0] == TX_ABORTED) {
                    dead = 1;
                } else if (xmax > 0 && e->tx[xmax * 3 + 0] == TX_COMMITTED &&
                           e->tx[xmax * 3 + 2] < min_active_ts) {
                    dead = 1;
                }
                if (dead == 1) {
                    e->ver[prev_v * 5 + 4] = nxt;
                    e->st[12] += 1;
                } else {
                    prev_v = v;
                }
                v = nxt;
            }
        }
        cur = e->n_meta[cur * 3 + 2];
    }
}

static void init_tpcc_schema(Engine *e) {
    int64_t tid = tx_begin(e, 0);
    int64_t sts = e->tx[tid * 3 + 1];
    for (int64_t i = 1; i <= N_ITEMS; i++) {
        e->rng = lcg_next(e->rng);
        int64_t price = 100 + (e->rng % 9900);
        mvcc_put(e, k_item(i), price, i * 17 + 3, tid, sts, 0, 0);
    }
    for (int64_t w = 1; w <= N_WH; w++) {
        mvcc_put(e, k_wh(w), 30000000LL, 500 + w * 25, tid, sts, 0, 0);
        for (int64_t i = 1; i <= N_ITEMS; i++) {
            e->rng = lcg_next(e->rng);
            int64_t qty = 10 + (e->rng % 91);
            mvcc_put(e, k_stock(w, i), qty, 0, tid, sts, 0, 0);
        }
        for (int64_t d = 1; d <= N_DIST; d++) {
            mvcc_put(e, k_dist(w, d), 3000000LL, INIT_ORDERS + 1, tid, sts, 0, 0);
            for (int64_t c = 1; c <= N_CUST; c++) {
                int64_t bal = -1000 + ((c * 37 + d * 13) % 5000);
                mvcc_put(e, k_cust(w, d, c), bal, 1000LL * 1048576LL + 1LL, tid, sts, 0, 0);
            }
            for (int64_t o = 1; o <= INIT_ORDERS; o++) {
                int64_t c = 1 + ((o * 17 + d * 7) % N_CUST);
                int64_t ol_cnt = 5 + (o % 6);
                int64_t carrier = (o <= 10) ? (1 + (o % 10)) : 0;
                mvcc_put(e, k_order(w, d, o), c, ol_cnt * 65536LL + carrier, tid, sts, 0, 0);
                if (o > 10) {
                    mvcc_put(e, k_new_order(w, d, o), c, 1, tid, sts, 0, 0);
                }
                for (int64_t ol = 1; ol <= ol_cnt; ol++) {
                    e->rng = lcg_next(e->rng);
                    int64_t iid = 1 + (e->rng % N_ITEMS);
                    int64_t qty = 1 + (ol % 8);
                    int64_t amt = qty * (100 + ((iid * 31) % 2000));
                    mvcc_put(e, k_order_line(w, d, o, ol), iid * 65536LL + qty, amt, tid, sts, 0, 0);
                }
            }
        }
    }
    tx_commit(e, tid, 0);
}

static void run_new_order(Engine *e, int64_t tid, int64_t sts) {
    e->st[0] += 1;
    e->undo_cnt = 0;
    e->rng = lcg_next(e->rng);
    int64_t w = 1 + (e->rng % N_WH);
    e->rng = lcg_next(e->rng);
    int64_t d = 1 + (e->rng % N_DIST);
    e->rng = lcg_next(e->rng);
    int64_t c = 1 + (e->rng % N_CUST);
    e->rng = lcg_next(e->rng);
    int64_t ol_cnt = 5 + (e->rng % 7);

    ReadRes wr = mvcc_get(e, k_wh(w), tid, sts);
    ReadRes dr = mvcc_get(e, k_dist(w, d), tid, sts);
    ReadRes cr = mvcc_get(e, k_cust(w, d, c), tid, sts);
    if (wr.found == 0 || dr.found == 0 || cr.found == 0) {
        tx_abort(e, tid);
        return;
    }
    int64_t o_id = dr.val2;
    if (mvcc_put(e, k_dist(w, d), dr.val1, o_id + 1, tid, sts, 1, 1) == 0) {
        tx_abort(e, tid);
        return;
    }
    if (mvcc_put(e, k_order(w, d, o_id), c, ol_cnt * 65536LL, tid, sts, 1, 1) == 0) {
        tx_abort(e, tid);
        return;
    }
    if (mvcc_put(e, k_new_order(w, d, o_id), c, 1, tid, sts, 1, 1) == 0) {
        tx_abort(e, tid);
        return;
    }
    int64_t total_amt = 0;
    for (int64_t ol = 1; ol <= ol_cnt; ol++) {
        e->rng = lcg_next(e->rng);
        int64_t r_rb = e->rng % 100;
        if (ol == ol_cnt && r_rb == 0) {
            tx_abort(e, tid);
            return;
        }
        e->rng = lcg_next(e->rng);
        int64_t iid = 1 + (e->rng % N_ITEMS);
        e->rng = lcg_next(e->rng);
        int64_t qty = 1 + (e->rng % 10);
        ReadRes ir = mvcc_get(e, k_item(iid), tid, sts);
        ReadRes sr = mvcc_get(e, k_stock(w, iid), tid, sts);
        if (ir.found == 0 || sr.found == 0) {
            tx_abort(e, tid);
            return;
        }
        int64_t sqty = sr.val1 - qty;
        if (sqty < 10) {
            sqty += 91;
        }
        int64_t sytd = (sr.val2 >> 16) + qty;
        int64_t socnt = (sr.val2 & 65535LL) + 1;
        if (mvcc_put(e, k_stock(w, iid), sqty, sytd * 65536LL + (socnt & 65535LL), tid, sts, 1, 1) == 0) {
            tx_abort(e, tid);
            return;
        }
        int64_t amt = qty * ir.val1;
        total_amt += amt;
        if (mvcc_put(e, k_order_line(w, d, o_id, ol), iid * 65536LL + qty, amt, tid, sts, 1, 1) == 0) {
            tx_abort(e, tid);
            return;
        }
    }
    tx_commit(e, tid, 1);
    e->db_h = fnv64_step(e->db_h, total_amt ^ (o_id * 256LL) ^ wr.val2);
}

static void run_payment(Engine *e, int64_t tid, int64_t sts) {
    e->st[1] += 1;
    e->undo_cnt = 0;
    e->rng = lcg_next(e->rng);
    int64_t w = 1 + (e->rng % N_WH);
    e->rng = lcg_next(e->rng);
    int64_t d = 1 + (e->rng % N_DIST);
    e->rng = lcg_next(e->rng);
    int64_t c = 1 + (e->rng % N_CUST);
    e->rng = lcg_next(e->rng);
    int64_t h_amt = 100 + (e->rng % 50000);

    ReadRes wr = mvcc_get(e, k_wh(w), tid, sts);
    ReadRes dr = mvcc_get(e, k_dist(w, d), tid, sts);
    ReadRes cr = mvcc_get(e, k_cust(w, d, c), tid, sts);
    if (wr.found == 0 || dr.found == 0 || cr.found == 0) {
        tx_abort(e, tid);
        return;
    }
    if (mvcc_put(e, k_wh(w), wr.val1 + h_amt, wr.val2, tid, sts, 1, 1) == 0) {
        tx_abort(e, tid);
        return;
    }
    if (mvcc_put(e, k_dist(w, d), dr.val1 + h_amt, dr.val2, tid, sts, 1, 1) == 0) {
        tx_abort(e, tid);
        return;
    }
    int64_t nbal = cr.val1 - h_amt;
    int64_t nytd = (cr.val2 >> 20) + h_amt;
    int64_t npcnt = (cr.val2 & 1048575LL) + 1;
    if (mvcc_put(e, k_cust(w, d, c), nbal, nytd * 1048576LL + (npcnt & 1048575LL), tid, sts, 1, 1) == 0) {
        tx_abort(e, tid);
        return;
    }
    tx_commit(e, tid, 1);
    e->db_h = fnv64_step(e->db_h, nbal ^ h_amt ^ npcnt);
}

static void run_order_status(Engine *e, int64_t tid, int64_t sts) {
    e->st[2] += 1;
    e->rng = lcg_next(e->rng);
    int64_t w = 1 + (e->rng % N_WH);
    e->rng = lcg_next(e->rng);
    int64_t d = 1 + (e->rng % N_DIST);
    e->rng = lcg_next(e->rng);
    int64_t c = 1 + (e->rng % N_CUST);

    ReadRes cr = mvcc_get(e, k_cust(w, d, c), tid, sts);
    int64_t lo_k = k_order(w, d, 1);
    int64_t hi_k = k_order(w, d, 65535);
    int64_t leaf = btree_find_leaf(e, lo_k);
    int64_t pos = btree_lower_bound(e, leaf, lo_k);
    int64_t last_o = 0;
    int64_t acc = cr.val1;
    int64_t scanned = 0;
    while (leaf >= 0) {
        int64_t n = e->n_meta[leaf * 3 + 1];
        int64_t base = leaf * B_STRIDE;
        int64_t done = 0;
        for (int64_t i = pos; i < n; i++) {
            int64_t k = e->n_keys[base + i];
            if (k > hi_k) {
                done = 1;
                break;
            }
            ReadRes rr = mvcc_read_ver(e, e->n_child[base + i], tid, sts);
            e->st[11] += rr.steps;
            scanned += 1;
            if (rr.found == 1 && rr.val1 == c) {
                last_o = k & 262143LL;
                acc += rr.val2;
            }
        }
        if (done == 1) {
            break;
        }
        leaf = e->n_meta[leaf * 3 + 2];
        pos = 0;
    }
    if (last_o > 0) {
        int64_t ol_lo = k_order_line(w, d, last_o, 1);
        int64_t ol_hi = k_order_line(w, d, last_o, 32);
        int64_t ol_leaf = btree_find_leaf(e, ol_lo);
        int64_t ol_pos = btree_lower_bound(e, ol_leaf, ol_lo);
        while (ol_leaf >= 0) {
            int64_t n = e->n_meta[ol_leaf * 3 + 1];
            int64_t base = ol_leaf * B_STRIDE;
            int64_t done = 0;
            for (int64_t i = ol_pos; i < n; i++) {
                int64_t k = e->n_keys[base + i];
                if (k > ol_hi) {
                    done = 1;
                    break;
                }
                ReadRes rr = mvcc_read_ver(e, e->n_child[base + i], tid, sts);
                e->st[11] += rr.steps;
                scanned += 1;
                if (rr.found == 1) {
                    acc += rr.val2;
                }
            }
            if (done == 1) {
                break;
            }
            ol_leaf = e->n_meta[ol_leaf * 3 + 2];
            ol_pos = 0;
        }
    }
    e->st[15] += scanned;
    tx_commit(e, tid, 1);
    e->db_h = fnv64_step(e->db_h, acc ^ last_o ^ scanned);
}

static void run_delivery(Engine *e, int64_t tid, int64_t sts) {
    e->st[3] += 1;
    e->undo_cnt = 0;
    e->rng = lcg_next(e->rng);
    int64_t w = 1 + (e->rng % N_WH);
    e->rng = lcg_next(e->rng);
    int64_t carrier = 1 + (e->rng % 10);
    int64_t delivered_sum = 0;
    int64_t scanned = 0;

    for (int64_t d = 1; d <= N_DIST; d++) {
        int64_t lo_k = k_new_order(w, d, 1);
        int64_t hi_k = k_new_order(w, d, 65535);
        int64_t leaf = btree_find_leaf(e, lo_k);
        int64_t pos = btree_lower_bound(e, leaf, lo_k);
        int64_t found_o = 0;
        int64_t found_c = 0;
        while (leaf >= 0 && found_o == 0) {
            int64_t n = e->n_meta[leaf * 3 + 1];
            int64_t base = leaf * B_STRIDE;
            for (int64_t i = pos; i < n; i++) {
                int64_t k = e->n_keys[base + i];
                if (k > hi_k) {
                    leaf = -1;
                    break;
                }
                ReadRes rr = mvcc_read_ver(e, e->n_child[base + i], tid, sts);
                e->st[11] += rr.steps;
                scanned += 1;
                if (rr.found == 1 && rr.val2 == 1) {
                    found_o = k & 262143LL;
                    found_c = rr.val1;
                    break;
                }
            }
            if (found_o == 0 && leaf >= 0) {
                leaf = e->n_meta[leaf * 3 + 2];
                pos = 0;
            }
        }
        if (found_o > 0) {
            if (mvcc_put(e, k_new_order(w, d, found_o), found_c, 0, tid, sts, 1, 1) == 0) {
                tx_abort(e, tid);
                return;
            }
            ReadRes orr = mvcc_get(e, k_order(w, d, found_o), tid, sts);
            if (orr.found == 1) {
                int64_t nv2 = (orr.val2 >> 16) * 65536LL + carrier;
                if (mvcc_put(e, k_order(w, d, found_o), orr.val1, nv2, tid, sts, 1, 1) == 0) {
                    tx_abort(e, tid);
                    return;
                }
            }
            int64_t ol_lo = k_order_line(w, d, found_o, 1);
            int64_t ol_hi = k_order_line(w, d, found_o, 32);
            int64_t ol_leaf = btree_find_leaf(e, ol_lo);
            int64_t ol_pos = btree_lower_bound(e, ol_leaf, ol_lo);
            int64_t ol_sum = 0;
            while (ol_leaf >= 0) {
                int64_t n = e->n_meta[ol_leaf * 3 + 1];
                int64_t base = ol_leaf * B_STRIDE;
                int64_t done = 0;
                for (int64_t i = ol_pos; i < n; i++) {
                    int64_t k = e->n_keys[base + i];
                    if (k > ol_hi) {
                        done = 1;
                        break;
                    }
                    ReadRes rr = mvcc_read_ver(e, e->n_child[base + i], tid, sts);
                    e->st[11] += rr.steps;
                    scanned += 1;
                    if (rr.found == 1) {
                        ol_sum += rr.val2;
                    }
                }
                if (done == 1) {
                    break;
                }
                ol_leaf = e->n_meta[ol_leaf * 3 + 2];
                ol_pos = 0;
            }
            ReadRes cr = mvcc_get(e, k_cust(w, d, found_c), tid, sts);
            if (cr.found == 1) {
                if (mvcc_put(e, k_cust(w, d, found_c), cr.val1 + ol_sum, cr.val2, tid, sts, 1, 1) == 0) {
                    tx_abort(e, tid);
                    return;
                }
            }
            delivered_sum += ol_sum;
        }
    }
    e->st[15] += scanned;
    tx_commit(e, tid, 1);
    e->db_h = fnv64_step(e->db_h, delivered_sum ^ carrier ^ scanned);
}

static void run_stock_level(Engine *e, int64_t tid, int64_t sts) {
    e->st[4] += 1;
    e->rng = lcg_next(e->rng);
    int64_t w = 1 + (e->rng % N_WH);
    e->rng = lcg_next(e->rng);
    int64_t d = 1 + (e->rng % N_DIST);
    e->rng = lcg_next(e->rng);
    int64_t thresh = 15 + (e->rng % 15);

    ReadRes dr = mvcc_get(e, k_dist(w, d), tid, sts);
    int64_t next_o = (dr.found == 1) ? dr.val2 : 21;
    int64_t start_o = (next_o > 20) ? (next_o - 20) : 1;
    int64_t lo_k = k_order_line(w, d, start_o, 1);
    int64_t hi_k = k_order_line(w, d, next_o, 32);
    int64_t leaf = btree_find_leaf(e, lo_k);
    int64_t pos = btree_lower_bound(e, leaf, lo_k);
    int64_t low_cnt = 0;
    int64_t scanned = 0;
    while (leaf >= 0) {
        int64_t n = e->n_meta[leaf * 3 + 1];
        int64_t base = leaf * B_STRIDE;
        int64_t done = 0;
        for (int64_t i = pos; i < n; i++) {
            int64_t k = e->n_keys[base + i];
            if (k > hi_k) {
                done = 1;
                break;
            }
            ReadRes rr = mvcc_read_ver(e, e->n_child[base + i], tid, sts);
            e->st[11] += rr.steps;
            scanned += 1;
            if (rr.found == 1) {
                int64_t iid = rr.val1 >> 16;
                ReadRes sr = mvcc_get(e, k_stock(w, iid), tid, sts);
                if (sr.found == 1 && sr.val1 < thresh) {
                    low_cnt += 1;
                }
            }
        }
        if (done == 1) {
            break;
        }
        leaf = e->n_meta[leaf * 3 + 2];
        pos = 0;
    }
    e->st[15] += scanned;
    tx_commit(e, tid, 1);
    e->db_h = fnv64_step(e->db_h, low_cnt ^ (thresh * 4096LL) ^ scanned);
}

static void run_round(Engine *e, int64_t round_idx) {
    e->root = 0;
    e->n_nodes = 0;
    e->n_vers = 0;
    e->n_txns = 0;
    e->global_ts = 1;
    e->wal_lsn = 0;
    e->wal_len = 0;
    e->undo_cnt = 0;
    e->active_snap_tx = 0;
    e->active_snap_age = 0;
    e->rng = 13371337LL + round_idx * 7919LL;
    e->root = alloc_node(e, 1);
    init_tpcc_schema(e);

    for (int64_t step = 0; step < TXNS_PER_ROUND; step++) {
        if (e->active_snap_tx == 0 && (step & 15) == 3) {
            e->active_snap_tx = tx_begin(e, 1);
            e->active_snap_age = 0;
        }

        /* Every 12th step: open two overlapping writer snapshots to exercise FCW conflicts. */
        if ((step % 12) == 5) {
            int64_t tx_a = tx_begin(e, 1);
            int64_t sts_a = e->tx[tx_a * 3 + 1];
            int64_t tx_b = tx_begin(e, 1);
            int64_t sts_b = e->tx[tx_b * 3 + 1];
            run_payment(e, tx_a, sts_a);
            run_payment(e, tx_b, sts_b);
        } else {
            int64_t tid = tx_begin(e, 1);
            int64_t sts = e->tx[tid * 3 + 1];
            e->rng = lcg_next(e->rng);
            int64_t roll = e->rng % 100;
            if (roll < 45) {
                run_new_order(e, tid, sts);
            } else if (roll < 88) {
                run_payment(e, tid, sts);
            } else if (roll < 92) {
                run_order_status(e, tid, sts);
            } else if (roll < 96) {
                run_delivery(e, tid, sts);
            } else {
                run_stock_level(e, tid, sts);
            }
        }

        if (e->active_snap_tx > 0) {
            e->active_snap_age += 1;
            if (e->active_snap_age >= 12) {
                int64_t stx = e->active_snap_tx;
                int64_t ssts = e->tx[stx * 3 + 1];
                if ((step & 1) == 0) {
                    run_stock_level(e, stx, ssts);
                } else {
                    run_order_status(e, stx, ssts);
                }
                e->active_snap_tx = 0;
                e->active_snap_age = 0;
            }
        }

        if (((step + 1) & 255) == 0) {
            int64_t min_ts = e->global_ts;
            if (e->active_snap_tx > 0) {
                int64_t ssts = e->tx[e->active_snap_tx * 3 + 1];
                if (ssts < min_ts) {
                    min_ts = ssts;
                }
            }
            mvcc_vacuum(e, min_ts);
        }
    }

    if (e->active_snap_tx > 0) {
        int64_t stx = e->active_snap_tx;
        run_order_status(e, stx, e->tx[stx * 3 + 1]);
        e->active_snap_tx = 0;
    }
    if (e->wal_len > 0) {
        wal_checkpoint(e);
    }

    /* Final full-tree leaf scan to fold final visible state into db_h. */
    int64_t snap_end = e->global_ts;
    int64_t cur = e->root;
    while (e->n_meta[cur * 3 + 0] == 0) {
        cur = e->n_child[cur * B_STRIDE + 0];
    }
    int64_t leaf_sum = 0;
    while (cur >= 0) {
        int64_t n = e->n_meta[cur * 3 + 1];
        int64_t base = cur * B_STRIDE;
        for (int64_t i = 0; i < n; i++) {
            ReadRes rr = mvcc_read_ver(e, e->n_child[base + i], 0, snap_end);
            if (rr.found == 1) {
                leaf_sum = (leaf_sum + (e->n_keys[base + i] & 65535LL) + rr.val1 + rr.val2) & 1125899906842623LL;
            }
        }
        cur = e->n_meta[cur * 3 + 2];
    }
    e->db_h = fnv64_step(e->db_h, leaf_sum);
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) {
            scale = (int)v;
        }
    }
    int rounds = ROUNDS_PER_SCALE * scale;
    Engine *e = (Engine *)calloc(1, sizeof(Engine));
    if (e == NULL) {
        return 1;
    }
    e->db_h.hi = FNV_OFFSET_HI;
    e->db_h.lo = FNV_OFFSET_LO;
    e->wal_h.hi = FNV_OFFSET_HI;
    e->wal_h.lo = FNV_OFFSET_LO;
    e->wal_crc = 0ULL;

    for (int r = 0; r < rounds; r++) {
        run_round(e, (int64_t)r);
    }

    printf("sqlite_bplus_mvcc_tpcc scale=%d rounds=%d wh=%d dist=%d cust=%d items=%d\n",
           scale, rounds, N_WH, N_DIST, N_CUST, N_ITEMS);
    printf("txns new_order=%lld payment=%lld order_status=%lld delivery=%lld stock_level=%lld commits=%lld aborts=%lld fcw_conflicts=%lld\n",
           (long long)e->st[0], (long long)e->st[1], (long long)e->st[2], (long long)e->st[3],
           (long long)e->st[4], (long long)e->st[5], (long long)e->st[6], (long long)e->st[7]);
    printf("engine btree_nodes=%lld btree_splits=%lld mvcc_vers=%lld ver_walks=%lld gc_reclaimed=%lld wal_frames=%lld wal_ckpts=%lld range_rows=%lld\n",
           (long long)e->st[8], (long long)e->st[9], (long long)e->st[10], (long long)e->st[11],
           (long long)e->st[12], (long long)e->st[13], (long long)e->st[14], (long long)e->st[15]);
    printf("result db_fnv64=%08llx%08llx wal_fnv64=%08llx%08llx wal_crc32c=%08llx\n",
           (unsigned long long)e->db_h.hi, (unsigned long long)e->db_h.lo,
           (unsigned long long)e->wal_h.hi, (unsigned long long)e->wal_h.lo,
           (unsigned long long)e->wal_crc);

    free(e);
    return 0;
}
