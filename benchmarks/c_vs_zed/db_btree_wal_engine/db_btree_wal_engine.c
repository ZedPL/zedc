/*
 * Order-16 B+Tree Key-Value Index with Append-Only WAL & Crash Replay Recovery (C99).
 *
 * Implements an order-16 B+Tree (MAX_KEYS=15, MAX_CHILD=16) with preemptive leaf and internal
 * splits, leaf-sibling linked range scans, point lookups, in-place updates, chained Castagnoli
 * CRC32C (0x82F63B78) append-only WAL logging, torn-tail crash simulation + full replay
 * recovery verification, and split-32 FNV-1a 64-bit digest.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum {
    ORDER = 16,
    MAX_KEYS = 15,
    MAX_CHILD = 16,
    MAX_NODES = 512,
    WAL_STRIDE = 5,
    MAX_WAL = 1600,
    N_INS = 1024,
    N_UPD = 512,
    N_GET = 1024,
    N_SCAN = 128
};

static const uint32_t CRC32C_POLY = 0x82F63B78U;
static const int64_t U32_MASK = 4294967295LL;

typedef struct {
    int64_t is_leaf[MAX_NODES];
    int64_t nkeys[MAX_NODES];
    int64_t next_leaf[MAX_NODES];
    int64_t keys[MAX_NODES * MAX_KEYS];
    int64_t vals[MAX_NODES * MAX_KEYS];
    int64_t child[MAX_NODES * MAX_CHILD];
    int64_t root;
    int64_t num_nodes;
    int64_t key_count;
    int64_t leaf_splits;
    int64_t int_splits;
    int64_t upd_hits;
} BTree;

typedef struct {
    int64_t buf[MAX_WAL * WAL_STRIDE];
    int64_t count;
    int64_t chain_crc;
} WalLog;

typedef struct {
    int64_t key_count;
    int64_t nodes;
    int64_t leaf_splits;
    int64_t int_splits;
    int64_t point_hits;
    int64_t point_sum;
    int64_t range_rows;
    int64_t range_sum;
    int64_t wal_records;
    int64_t wal_replayed;
    int64_t wal_corrupt;
    int64_t recovery_ok;
    int64_t wal_crc;
    uint64_t checksum;
} Totals;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static void build_crc_tab(int64_t tab[256]) {
    for (int i = 0; i < 256; i++) {
        uint32_t c = (uint32_t)i;
        for (int b = 0; b < 8; b++) {
            c = (c & 1U) ? ((c >> 1) ^ CRC32C_POLY) : (c >> 1);
        }
        tab[i] = (int64_t)c;
    }
}

static int64_t crc32c_word(const int64_t tab[256], int64_t crc0, int64_t w) {
    int64_t c = crc0 & U32_MASK;
    uint64_t u = (uint64_t)w;
    for (int k = 0; k < 8; k++) {
        int64_t byte = (int64_t)((u >> (k * 8)) & 255ULL);
        c = tab[(c ^ byte) & 255LL] ^ (c >> 8);
    }
    return c & U32_MASK;
}

static int64_t crc32c_rec(const int64_t tab[256], int64_t prev_crc, int64_t lsn,
                          int64_t op, int64_t key, int64_t val) {
    int64_t c = prev_crc ^ U32_MASK;
    c = crc32c_word(tab, c, lsn);
    c = crc32c_word(tab, c, op);
    c = crc32c_word(tab, c, key);
    c = crc32c_word(tab, c, val);
    return (c ^ U32_MASK) & U32_MASK;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= 0x100000001b3ULL;
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc > 1000000) return def_val;
        acc = acc * 10 + (int64_t)(b - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static void btree_init(BTree *bt) {
    memset(bt, 0, sizeof(*bt));
    for (int i = 0; i < MAX_NODES; i++) {
        bt->next_leaf[i] = -1;
    }
    bt->is_leaf[0] = 1;
    bt->root = 0;
    bt->num_nodes = 1;
}

static void btree_split_child(BTree *bt, int64_t parent, int64_t ci) {
    int64_t full = bt->child[parent * MAX_CHILD + ci];
    int64_t right = bt->num_nodes;
    bt->num_nodes += 1;
    int64_t sep_key = 0;
    if (bt->is_leaf[full] == 1) {
        bt->is_leaf[right] = 1;
        bt->nkeys[full] = 8;
        bt->nkeys[right] = 7;
        for (int64_t j = 0; j < 7; j++) {
            bt->keys[right * MAX_KEYS + j] = bt->keys[full * MAX_KEYS + 8 + j];
            bt->vals[right * MAX_KEYS + j] = bt->vals[full * MAX_KEYS + 8 + j];
        }
        bt->next_leaf[right] = bt->next_leaf[full];
        bt->next_leaf[full] = right;
        sep_key = bt->keys[right * MAX_KEYS];
        bt->leaf_splits += 1;
    } else {
        bt->is_leaf[right] = 0;
        bt->nkeys[full] = 7;
        bt->nkeys[right] = 7;
        sep_key = bt->keys[full * MAX_KEYS + 7];
        for (int64_t j = 0; j < 7; j++) {
            bt->keys[right * MAX_KEYS + j] = bt->keys[full * MAX_KEYS + 8 + j];
        }
        for (int64_t j = 0; j < 8; j++) {
            bt->child[right * MAX_CHILD + j] = bt->child[full * MAX_CHILD + 8 + j];
        }
        bt->int_splits += 1;
    }
    int64_t pn = bt->nkeys[parent];
    for (int64_t j = pn; j > ci; j--) {
        bt->keys[parent * MAX_KEYS + j] = bt->keys[parent * MAX_KEYS + j - 1];
        bt->child[parent * MAX_CHILD + j + 1] = bt->child[parent * MAX_CHILD + j];
    }
    bt->keys[parent * MAX_KEYS + ci] = sep_key;
    bt->child[parent * MAX_CHILD + ci + 1] = right;
    bt->nkeys[parent] = pn + 1;
}

static void btree_put(BTree *bt, int64_t key, int64_t val) {
    if (bt->nkeys[bt->root] == MAX_KEYS) {
        int64_t old_root = bt->root;
        int64_t nr = bt->num_nodes;
        bt->num_nodes += 1;
        bt->is_leaf[nr] = 0;
        bt->nkeys[nr] = 0;
        bt->child[nr * MAX_CHILD] = old_root;
        bt->root = nr;
        btree_split_child(bt, nr, 0);
    }
    int64_t cur = bt->root;
    while (bt->is_leaf[cur] == 0) {
        int64_t n = bt->nkeys[cur];
        int64_t ci = 0;
        while (ci < n && key >= bt->keys[cur * MAX_KEYS + ci]) {
            ci += 1;
        }
        int64_t ch = bt->child[cur * MAX_CHILD + ci];
        if (bt->nkeys[ch] == MAX_KEYS) {
            btree_split_child(bt, cur, ci);
            if (key >= bt->keys[cur * MAX_KEYS + ci]) {
                ci += 1;
            }
        }
        cur = bt->child[cur * MAX_CHILD + ci];
    }
    int64_t n = bt->nkeys[cur];
    int64_t pos = 0;
    while (pos < n && bt->keys[cur * MAX_KEYS + pos] < key) {
        pos += 1;
    }
    if (pos < n && bt->keys[cur * MAX_KEYS + pos] == key) {
        bt->vals[cur * MAX_KEYS + pos] = val;
        bt->upd_hits += 1;
        return;
    }
    for (int64_t j = n; j > pos; j--) {
        bt->keys[cur * MAX_KEYS + j] = bt->keys[cur * MAX_KEYS + j - 1];
        bt->vals[cur * MAX_KEYS + j] = bt->vals[cur * MAX_KEYS + j - 1];
    }
    bt->keys[cur * MAX_KEYS + pos] = key;
    bt->vals[cur * MAX_KEYS + pos] = val;
    bt->nkeys[cur] = n + 1;
    bt->key_count += 1;
}

static int64_t btree_find_leaf(const BTree *bt, int64_t key) {
    int64_t cur = bt->root;
    while (bt->is_leaf[cur] == 0) {
        int64_t n = bt->nkeys[cur];
        int64_t ci = 0;
        while (ci < n && key >= bt->keys[cur * MAX_KEYS + ci]) {
            ci += 1;
        }
        cur = bt->child[cur * MAX_CHILD + ci];
    }
    return cur;
}

static bool btree_get(const BTree *bt, int64_t key, int64_t *out_val) {
    int64_t leaf = btree_find_leaf(bt, key);
    int64_t n = bt->nkeys[leaf];
    for (int64_t i = 0; i < n; i++) {
        int64_t k = bt->keys[leaf * MAX_KEYS + i];
        if (k == key) {
            *out_val = bt->vals[leaf * MAX_KEYS + i];
            return true;
        }
        if (k > key) return false;
    }
    return false;
}

static void btree_range_scan(const BTree *bt, int64_t lo, int64_t hi,
                             int64_t *out_rows, int64_t *out_sum) {
    int64_t leaf = btree_find_leaf(bt, lo);
    int64_t rows = 0;
    int64_t sum = 0;
    bool done = false;
    while (leaf >= 0 && !done) {
        int64_t n = bt->nkeys[leaf];
        for (int64_t i = 0; i < n; i++) {
            int64_t k = bt->keys[leaf * MAX_KEYS + i];
            if (k > hi) {
                done = true;
                break;
            }
            if (k >= lo) {
                rows += 1;
                sum += bt->vals[leaf * MAX_KEYS + i];
            }
        }
        leaf = bt->next_leaf[leaf];
    }
    *out_rows = rows;
    *out_sum = sum;
}

static void btree_full_digest(const BTree *bt, int64_t *out_cnt, int64_t *out_sum,
                              uint64_t *out_hash) {
    int64_t cur = bt->root;
    while (bt->is_leaf[cur] == 0) {
        cur = bt->child[cur * MAX_CHILD];
    }
    int64_t cnt = 0;
    int64_t sum = 0;
    uint64_t h = 0xcbf29ce484222325ULL;
    while (cur >= 0) {
        int64_t n = bt->nkeys[cur];
        for (int64_t i = 0; i < n; i++) {
            int64_t k = bt->keys[cur * MAX_KEYS + i];
            int64_t v = bt->vals[cur * MAX_KEYS + i];
            cnt += 1;
            sum += v;
            h = fnv_i64(fnv_i64(h, k), v);
        }
        cur = bt->next_leaf[cur];
    }
    *out_cnt = cnt;
    *out_sum = sum;
    *out_hash = h;
}

static void wal_append(WalLog *wal, const int64_t tab[256], int64_t op,
                       int64_t key, int64_t val) {
    int64_t idx = wal->count;
    int64_t lsn = idx + 1;
    int64_t crc = crc32c_rec(tab, wal->chain_crc, lsn, op, key, val);
    int64_t b = idx * WAL_STRIDE;
    wal->buf[b] = lsn;
    wal->buf[b + 1] = op;
    wal->buf[b + 2] = key;
    wal->buf[b + 3] = val;
    wal->buf[b + 4] = crc;
    wal->count = idx + 1;
    wal->chain_crc = crc;
}

static void wal_replay(const WalLog *wal, const int64_t tab[256], BTree *rec,
                       int64_t *out_rep, int64_t *out_rej, int64_t *out_crc) {
    btree_init(rec);
    int64_t prev_crc = 0;
    int64_t rep = 0;
    int64_t rej = 0;
    for (int64_t i = 0; i < wal->count; i++) {
        int64_t b = i * WAL_STRIDE;
        int64_t lsn = wal->buf[b];
        int64_t op = wal->buf[b + 1];
        int64_t key = wal->buf[b + 2];
        int64_t val = wal->buf[b + 3];
        int64_t stored_crc = wal->buf[b + 4];
        int64_t exp_crc = crc32c_rec(tab, prev_crc, lsn, op, key, val);
        if (exp_crc != stored_crc || lsn != i + 1) {
            rej += 1;
            break;
        }
        btree_put(rec, key, val);
        prev_crc = exp_crc;
        rep += 1;
    }
    *out_rep = rep;
    *out_rej = rej;
    *out_crc = prev_crc;
}

static void run_round(const int64_t tab[256], int64_t round_idx, Totals *tot) {
    BTree bt;
    WalLog wal;
    btree_init(&bt);
    memset(&wal, 0, sizeof(wal));
    int64_t rng = (135792468LL + round_idx * 2654435761LL) & 2147483647LL;
    int64_t ins_keys[N_INS];

    for (int64_t i = 0; i < N_INS; i++) {
        rng = lcg_next(rng);
        int64_t k = ((i & 7) == 0) ? (i * 11 + round_idx * 7) : ((rng >> 4) & 16383);
        rng = lcg_next(rng);
        int64_t v = ((rng >> 3) & 65535) + 1;
        ins_keys[i] = k;
        wal_append(&wal, tab, 1, k, v);
        btree_put(&bt, k, v);
    }

    for (int64_t i = 0; i < N_UPD; i++) {
        rng = lcg_next(rng);
        int64_t k = ((i & 3) != 0) ? ins_keys[(rng >> 4) & (N_INS - 1)] : ((rng >> 4) & 16383);
        rng = lcg_next(rng);
        int64_t v = ((rng >> 3) & 65535) + 100001;
        wal_append(&wal, tab, 2, k, v);
        btree_put(&bt, k, v);
    }

    int64_t ph = 0;
    int64_t ps = 0;
    for (int64_t i = 0; i < N_GET; i++) {
        rng = lcg_next(rng);
        int64_t k = ((i & 1) == 0) ? ins_keys[(rng >> 4) & (N_INS - 1)] : ((rng >> 4) & 16383);
        int64_t v = 0;
        if (btree_get(&bt, k, &v)) {
            ph += 1;
            ps += v;
        }
    }

    int64_t rr = 0;
    int64_t rs = 0;
    for (int64_t i = 0; i < N_SCAN; i++) {
        rng = lcg_next(rng);
        int64_t lo = (rng >> 4) & 15871;
        rng = lcg_next(rng);
        int64_t span = 64 + ((rng >> 4) & 511);
        int64_t rows = 0;
        int64_t sum = 0;
        btree_range_scan(&bt, lo, lo + span, &rows, &sum);
        rr += rows;
        rs += sum;
    }

    int64_t c0 = 0, s0 = 0;
    uint64_t h0 = 0;
    btree_full_digest(&bt, &c0, &s0, &h0);

    /* Simulate torn/corrupt tail WAL frame before crash replay. */
    int64_t torn_idx = wal.count;
    int64_t tb = torn_idx * WAL_STRIDE;
    wal.buf[tb] = torn_idx + 1;
    wal.buf[tb + 1] = 2;
    wal.buf[tb + 2] = 42;
    wal.buf[tb + 3] = 999999;
    wal.buf[tb + 4] = wal.chain_crc ^ 1;
    wal.count = torn_idx + 1;

    BTree rec;
    int64_t rep = 0, rej = 0, rep_crc = 0;
    wal_replay(&wal, tab, &rec, &rep, &rej, &rep_crc);

    int64_t c1 = 0, s1 = 0;
    uint64_t h1 = 0;
    btree_full_digest(&rec, &c1, &s1, &h1);
    int64_t ok = (c0 == c1 && s0 == s1 && h0 == h1 && rep == N_INS + N_UPD && rej == 1) ? 1 : 0;

    tot->key_count += c1;
    tot->nodes += bt.num_nodes;
    tot->leaf_splits += bt.leaf_splits;
    tot->int_splits += bt.int_splits;
    tot->point_hits += ph;
    tot->point_sum += ps;
    tot->range_rows += rr;
    tot->range_sum += rs;
    tot->wal_records += wal.count;
    tot->wal_replayed += rep;
    tot->wal_corrupt += rej;
    tot->recovery_ok += ok;
    tot->wal_crc = crc32c_word(tab, tot->wal_crc ^ U32_MASK, rep_crc) ^ U32_MASK;
    tot->wal_crc &= U32_MASK;
    uint64_t h = tot->checksum;
    h = fnv_i64(h, (int64_t)(h1 & 0xffffffffULL));
    h = fnv_i64(h, (int64_t)(h1 >> 32));
    h = fnv_i64(h, c1);
    h = fnv_i64(h, rs);
    h = fnv_i64(h, ps);
    h = fnv_i64(h, rep_crc);
    tot->checksum = h;
}

int main(int argc, char **argv) {
    int64_t scale = ((argc > 1) ? parse_pos_int(argv[1], 1) : 1) & 1048575;
    int64_t tab[256];
    build_crc_tab(tab);
    Totals tot;
    memset(&tot, 0, sizeof(tot));
    tot.checksum = 0xcbf29ce484222325ULL;
    for (int64_t r = 0; r < scale; r++) {
        run_round(tab, r, &tot);
    }
    printf("db_btree_wal_engine scale=%" PRId64 " rounds=%" PRId64 " order=16 inserts=%" PRId64
           " updates=%" PRId64 " lookups=%" PRId64 " scans=%" PRId64 "\n",
           scale, scale, scale * N_INS, scale * N_UPD, scale * N_GET, scale * N_SCAN);
    printf("btree key_count=%" PRId64 " nodes=%" PRId64 " leaf_splits=%" PRId64
           " int_splits=%" PRId64 " point_hits=%" PRId64 " point_sum=%" PRId64 "\n",
           tot.key_count, tot.nodes, tot.leaf_splits, tot.int_splits, tot.point_hits, tot.point_sum);
    printf("scan range_rows=%" PRId64 " range_sum=%" PRId64 " wal_records=%" PRId64
           " wal_replayed=%" PRId64 " wal_corrupt=%" PRId64 " recovery_ok=%" PRId64 "/%" PRId64 "\n",
           tot.range_rows, tot.range_sum, tot.wal_records, tot.wal_replayed, tot.wal_corrupt,
           tot.recovery_ok, scale);
    printf("digest wal_crc=%08" PRIx64 " checksum=%016" PRIx64 "\n",
           (uint64_t)(tot.wal_crc & U32_MASK), tot.checksum);
    return 0;
}
