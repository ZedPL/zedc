/*
 * Page-Oriented B+Tree Database Engine with Slotted Pages & CRC32C Write-Ahead Log
 * Benchmark (C99 Reference).
 *
 * Runs N independent database rounds (1x: N=1 -> 128 ops, 8x: N=8 -> 1024 ops; exact O(N)).
 * Each round operates on 4KB logical slotted pages (512 x 64-bit words = 4096 bytes) with:
 *   - Slotted-page layout: 8-word header, sorted slot directory, downward-growing cells,
 *     fragmentation tracking, and in-page slotted compaction.
 *   - Top-down preemptive-splitting B+Tree (MAX_LEAF_SLOTS=11, MAX_INT_SLOTS=7) supporting
 *     insert, split (leaf/internal/root), update (relocating cell + version bump), delete,
 *     and leaf-linked range scan.
 *   - Append-only Write-Ahead Log (WAL) storing 4KB page frames with Castagnoli CRC32C
 *     (0x82F63B78) checksums.
 *   - Simulated crash + torn-frame injection + WAL replay recovery verifying bit-identical
 *     64-bit FNV-1a B+Tree digest, live key count, and payload sum against the pre-crash tree.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    PAGE_WORDS = 512,
    MAX_PAGES = 64,
    HDR_WORDS = 8,
    MAX_LEAF_SLOTS = 11,
    MAX_INT_SLOTS = 7,
    LEAF_CELL_W = 42,
    INT_CELL_W = 2,
    WAL_HDR_W = 4,
    WAL_FRAME_W = 516,
    MAX_WAL_FRAMES = 256,
    OPS_PER_ROUND = 128,
    P_TYPE = 0,
    P_NSLOTS = 1,
    P_FREE = 2,
    P_NEXT = 3,
    P_LSN = 4,
    P_RCHILD = 5,
    P_FRAG = 6,
    P_CRC = 7,
    TYPE_LEAF = 1,
    TYPE_INT = 2
};

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;
static const uint32_t CRC32C_POLY = 0x82F63B78u;

static uint32_t g_crc_tab[256];

static void init_crc32c_tab(void) {
    for (uint32_t i = 0; i < 256u; i++) {
        uint32_t c = i;
        for (int b = 0; b < 8; b++) {
            c = (c & 1u) ? ((c >> 1) ^ CRC32C_POLY) : (c >> 1);
        }
        g_crc_tab[i] = c;
    }
}

static inline uint32_t crc32c_word(uint32_t crc, int64_t w) {
    uint64_t u = (uint64_t)w;
    for (int b = 0; b < 8; b++) {
        uint32_t byte = (uint32_t)((u >> (b * 8)) & 0xFFu);
        crc = g_crc_tab[(crc ^ byte) & 0xFFu] ^ (crc >> 8);
    }
    return crc;
}

static uint32_t page_compute_crc(const int64_t *pages, int pid) {
    int pb = pid * PAGE_WORDS;
    uint32_t crc = 0xFFFFFFFFu;
    for (int i = 0; i < P_CRC; i++) {
        crc = crc32c_word(crc, pages[pb + i]);
    }
    for (int i = P_CRC + 1; i < PAGE_WORDS; i++) {
        crc = crc32c_word(crc, pages[pb + i]);
    }
    return crc ^ 0xFFFFFFFFu;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h = (h ^ (uint64_t)(v & 0xFFu)) * FNV64_PRIME;
    h = (h ^ (uint64_t)((v >> 8) & 0xFFu)) * FNV64_PRIME;
    h = (h ^ (uint64_t)((v >> 16) & 0xFFu)) * FNV64_PRIME;
    h = (h ^ (uint64_t)((v >> 24) & 0xFFu)) * FNV64_PRIME;
    return h;
}

static inline uint64_t fnv64_u64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv64_u32(h, (uint32_t)(u & 0xFFFFFFFFu));
    h = fnv64_u32(h, (uint32_t)((u >> 32) & 0xFFFFFFFFu));
    return h;
}

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 0x7FFFFFFFLL;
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
    int64_t *pages;
    int64_t *wal;
    int root;
    int num_pages;
    int height;
    int lsn;
    int wal_frames;
    int splits;
    int compactions;
    int updates;
    int deletes;
    int64_t scan_rows;
    int64_t scan_sum;
} DbState;

static void init_page(int64_t *pages, int pid, int ptype, int next_leaf) {
    int pb = pid * PAGE_WORDS;
    memset(pages + pb, 0, (size_t)PAGE_WORDS * sizeof(int64_t));
    pages[pb + P_TYPE] = ptype;
    pages[pb + P_NSLOTS] = 0;
    pages[pb + P_FREE] = PAGE_WORDS;
    pages[pb + P_NEXT] = next_leaf;
    pages[pb + P_LSN] = 0;
    pages[pb + P_RCHILD] = -1;
    pages[pb + P_FRAG] = 0;
    pages[pb + P_CRC] = 0;
}

static void wal_append(DbState *db, int pid) {
    db->lsn++;
    int pb = pid * PAGE_WORDS;
    db->pages[pb + P_LSN] = db->lsn;
    db->pages[pb + P_CRC] = (int64_t)page_compute_crc(db->pages, pid);
    if (db->wal_frames >= MAX_WAL_FRAMES) {
        return;
    }
    int fb = db->wal_frames * WAL_FRAME_W;
    db->wal[fb + 0] = pid;
    db->wal[fb + 1] = db->lsn;
    db->wal[fb + 2] = db->root;
    memcpy(db->wal + fb + WAL_HDR_W, db->pages + pb, (size_t)PAGE_WORDS * sizeof(int64_t));
    uint32_t crc = 0xFFFFFFFFu;
    crc = crc32c_word(crc, db->wal[fb + 0]);
    crc = crc32c_word(crc, db->wal[fb + 1]);
    crc = crc32c_word(crc, db->wal[fb + 2]);
    for (int i = 0; i < PAGE_WORDS; i++) {
        crc = crc32c_word(crc, db->wal[fb + WAL_HDR_W + i]);
    }
    db->wal[fb + 3] = (int64_t)(crc ^ 0xFFFFFFFFu);
    db->wal_frames++;
}

static void write_leaf_cell(int64_t *pages, int pb, int off, int64_t key, int64_t val, int64_t ver) {
    pages[pb + off + 0] = key;
    pages[pb + off + 1] = val;
    pages[pb + off + 2] = ver;
    int64_t tag = ((key * 2654435761LL) ^ (val * 2246822519LL) ^ (ver * 3266489917LL)) & 0xFFFFFFFFLL;
    pages[pb + off + 3] = tag;
    for (int w = 4; w < LEAF_CELL_W; w++) {
        int64_t pw = (key * 131LL + val * 17LL + ver * 97LL + (int64_t)w * 40503LL) & 0xFFFFFFFFLL;
        pages[pb + off + w] = pw;
    }
}

static void compact_leaf_page(DbState *db, int pid) {
    int pb = pid * PAGE_WORDS;
    int n = (int)db->pages[pb + P_NSLOTS];
    int64_t tmp[PAGE_WORDS];
    memcpy(tmp, db->pages + pb, (size_t)PAGE_WORDS * sizeof(int64_t));
    for (int i = HDR_WORDS; i < PAGE_WORDS; i++) {
        db->pages[pb + i] = 0;
    }
    int fp = PAGE_WORDS;
    for (int s = 0; s < n; s++) {
        int old_off = (int)tmp[HDR_WORDS + s];
        fp -= LEAF_CELL_W;
        memcpy(db->pages + pb + fp, tmp + old_off, (size_t)LEAF_CELL_W * sizeof(int64_t));
        db->pages[pb + HDR_WORDS + s] = fp;
    }
    db->pages[pb + P_FREE] = fp;
    db->pages[pb + P_FRAG] = 0;
    db->compactions++;
}

static int leaf_lower_bound(const int64_t *pages, int pb, int n, int64_t key) {
    int lo = 0;
    int hi = n;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        int off = (int)pages[pb + HDR_WORDS + mid];
        if (pages[pb + off] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static int int_upper_bound(const int64_t *pages, int pb, int n, int64_t key) {
    int lo = 0;
    int hi = n;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        int off = (int)pages[pb + HDR_WORDS + mid];
        if (pages[pb + off] <= key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static int int_get_child(const int64_t *pages, int pb, int n, int ci) {
    if (ci < n) {
        int off = (int)pages[pb + HDR_WORDS + ci];
        return (int)pages[pb + off + 1];
    }
    return (int)pages[pb + P_RCHILD];
}

static void int_insert_sep(int64_t *pages, int pid, int ci, int64_t sep, int left_p, int right_p) {
    int pb = pid * PAGE_WORDS;
    int n = (int)pages[pb + P_NSLOTS];
    int fp = (int)pages[pb + P_FREE] - INT_CELL_W;
    pages[pb + fp + 0] = sep;
    pages[pb + fp + 1] = left_p;
    for (int s = n - 1; s >= ci; s--) {
        pages[pb + HDR_WORDS + s + 1] = pages[pb + HDR_WORDS + s];
    }
    pages[pb + HDR_WORDS + ci] = fp;
    if (ci < n) {
        int next_off = (int)pages[pb + HDR_WORDS + ci + 1];
        pages[pb + next_off + 1] = right_p;
    } else {
        pages[pb + P_RCHILD] = right_p;
    }
    pages[pb + P_NSLOTS] = n + 1;
    pages[pb + P_FREE] = fp;
}

static void split_child(DbState *db, int parent_id, int ci) {
    int pb = parent_id * PAGE_WORDS;
    int pn = (int)db->pages[pb + P_NSLOTS];
    int y = int_get_child(db->pages, pb, pn, ci);
    int yb = y * PAGE_WORDS;
    int z = db->num_pages++;
    int zb = z * PAGE_WORDS;
    int y_type = (int)db->pages[yb + P_TYPE];
    int yn = (int)db->pages[yb + P_NSLOTS];
    int64_t sep = 0;

    if (y_type == TYPE_LEAF) {
        int mid = yn / 2;
        int old_next = (int)db->pages[yb + P_NEXT];
        init_page(db->pages, z, TYPE_LEAF, old_next);
        int z_fp = PAGE_WORDS;
        int z_cnt = yn - mid;
        for (int i = 0; i < z_cnt; i++) {
            int off = (int)db->pages[yb + HDR_WORDS + mid + i];
            z_fp -= LEAF_CELL_W;
            memcpy(db->pages + zb + z_fp, db->pages + yb + off, (size_t)LEAF_CELL_W * sizeof(int64_t));
            db->pages[zb + HDR_WORDS + i] = z_fp;
        }
        db->pages[zb + P_NSLOTS] = z_cnt;
        db->pages[zb + P_FREE] = z_fp;
        sep = db->pages[zb + (int)db->pages[zb + HDR_WORDS + 0]];
        db->pages[yb + P_NSLOTS] = mid;
        db->pages[yb + P_NEXT] = z;
        db->pages[yb + P_FRAG] += (int64_t)(z_cnt * LEAF_CELL_W);
        compact_leaf_page(db, y);
    } else {
        int mid = yn / 2;
        init_page(db->pages, z, TYPE_INT, -2);
        int mid_off = (int)db->pages[yb + HDR_WORDS + mid];
        sep = db->pages[yb + mid_off + 0];
        int mid_left = (int)db->pages[yb + mid_off + 1];
        int old_rchild = (int)db->pages[yb + P_RCHILD];
        int z_fp = PAGE_WORDS;
        int z_cnt = yn - mid - 1;
        for (int i = 0; i < z_cnt; i++) {
            int off = (int)db->pages[yb + HDR_WORDS + mid + 1 + i];
            z_fp -= INT_CELL_W;
            db->pages[zb + z_fp + 0] = db->pages[yb + off + 0];
            db->pages[zb + z_fp + 1] = db->pages[yb + off + 1];
            db->pages[zb + HDR_WORDS + i] = z_fp;
        }
        db->pages[zb + P_NSLOTS] = z_cnt;
        db->pages[zb + P_FREE] = z_fp;
        db->pages[zb + P_RCHILD] = old_rchild;
        db->pages[yb + P_NSLOTS] = mid;
        db->pages[yb + P_RCHILD] = mid_left;
    }

    int_insert_sep(db->pages, parent_id, ci, sep, y, z);
    db->splits++;
    wal_append(db, y);
    wal_append(db, z);
    wal_append(db, parent_id);
}

static void leaf_put_key(DbState *db, int pid, int64_t key, int64_t val) {
    int pb = pid * PAGE_WORDS;
    int n = (int)db->pages[pb + P_NSLOTS];
    int pos = leaf_lower_bound(db->pages, pb, n, key);
    if (pos < n) {
        int old_off = (int)db->pages[pb + HDR_WORDS + pos];
        if (db->pages[pb + old_off] == key) {
            int64_t ver = db->pages[pb + old_off + 2] + 1;
            int fp = (int)db->pages[pb + P_FREE];
            if (fp - (HDR_WORDS + n) < LEAF_CELL_W) {
                compact_leaf_page(db, pid);
                fp = (int)db->pages[pb + P_FREE];
            }
            if (fp - (HDR_WORDS + n) >= LEAF_CELL_W) {
                int new_off = fp - LEAF_CELL_W;
                write_leaf_cell(db->pages, pb, new_off, key, val, ver);
                db->pages[pb + HDR_WORDS + pos] = new_off;
                db->pages[pb + P_FREE] = new_off;
                db->pages[pb + P_FRAG] += LEAF_CELL_W;
            } else {
                int cur_off = (int)db->pages[pb + HDR_WORDS + pos];
                write_leaf_cell(db->pages, pb, cur_off, key, val, ver);
            }
            db->updates++;
            wal_append(db, pid);
            return;
        }
    }
    int fp = (int)db->pages[pb + P_FREE];
    if (fp - (HDR_WORDS + n + 1) < LEAF_CELL_W) {
        compact_leaf_page(db, pid);
        fp = (int)db->pages[pb + P_FREE];
    }
    int new_off = fp - LEAF_CELL_W;
    write_leaf_cell(db->pages, pb, new_off, key, val, 1);
    for (int s = n - 1; s >= pos; s--) {
        db->pages[pb + HDR_WORDS + s + 1] = db->pages[pb + HDR_WORDS + s];
    }
    db->pages[pb + HDR_WORDS + pos] = new_off;
    db->pages[pb + P_NSLOTS] = n + 1;
    db->pages[pb + P_FREE] = new_off;
    wal_append(db, pid);
}

static void btree_insert(DbState *db, int64_t key, int64_t val) {
    int rt = db->root;
    int rb = rt * PAGE_WORDS;
    int r_type = (int)db->pages[rb + P_TYPE];
    int r_max = (r_type == TYPE_LEAF) ? MAX_LEAF_SLOTS : MAX_INT_SLOTS;
    if ((int)db->pages[rb + P_NSLOTS] >= r_max) {
        int new_root = db->num_pages++;
        init_page(db->pages, new_root, TYPE_INT, -2);
        db->pages[new_root * PAGE_WORDS + P_RCHILD] = rt;
        db->root = new_root;
        db->height++;
        split_child(db, new_root, 0);
    }
    int u = db->root;
    while (1) {
        int ub = u * PAGE_WORDS;
        if (db->pages[ub + P_TYPE] == TYPE_LEAF) {
            leaf_put_key(db, u, key, val);
            return;
        }
        int un = (int)db->pages[ub + P_NSLOTS];
        int ci = int_upper_bound(db->pages, ub, un, key);
        int c = int_get_child(db->pages, ub, un, ci);
        int cb = c * PAGE_WORDS;
        int c_max = (db->pages[cb + P_TYPE] == TYPE_LEAF) ? MAX_LEAF_SLOTS : MAX_INT_SLOTS;
        if ((int)db->pages[cb + P_NSLOTS] >= c_max) {
            split_child(db, u, ci);
            un = (int)db->pages[ub + P_NSLOTS];
            ci = int_upper_bound(db->pages, ub, un, key);
            c = int_get_child(db->pages, ub, un, ci);
        }
        u = c;
    }
}

static void btree_delete(DbState *db, int64_t key) {
    int u = db->root;
    while (1) {
        int ub = u * PAGE_WORDS;
        int un = (int)db->pages[ub + P_NSLOTS];
        if (db->pages[ub + P_TYPE] == TYPE_LEAF) {
            int pos = leaf_lower_bound(db->pages, ub, un, key);
            if (pos < un) {
                int off = (int)db->pages[ub + HDR_WORDS + pos];
                if (db->pages[ub + off] == key) {
                    for (int s = pos; s < un - 1; s++) {
                        db->pages[ub + HDR_WORDS + s] = db->pages[ub + HDR_WORDS + s + 1];
                    }
                    db->pages[ub + HDR_WORDS + un - 1] = 0;
                    db->pages[ub + P_NSLOTS] = un - 1;
                    db->pages[ub + P_FRAG] += LEAF_CELL_W;
                    db->deletes++;
                    wal_append(db, u);
                }
            }
            return;
        }
        int ci = int_upper_bound(db->pages, ub, un, key);
        u = int_get_child(db->pages, ub, un, ci);
    }
}

static void btree_range_scan(DbState *db, int64_t lo_key, int64_t hi_key) {
    int u = db->root;
    while (db->pages[u * PAGE_WORDS + P_TYPE] == TYPE_INT) {
        int ub = u * PAGE_WORDS;
        int un = (int)db->pages[ub + P_NSLOTS];
        int ci = int_upper_bound(db->pages, ub, un, lo_key);
        u = int_get_child(db->pages, ub, un, ci);
    }
    int cur = u;
    int done = 0;
    while (cur >= 0 && !done) {
        int cb = cur * PAGE_WORDS;
        int cn = (int)db->pages[cb + P_NSLOTS];
        for (int s = 0; s < cn; s++) {
            int off = (int)db->pages[cb + HDR_WORDS + s];
            int64_t k = db->pages[cb + off + 0];
            if (k < lo_key) {
                continue;
            }
            if (k > hi_key) {
                done = 1;
                break;
            }
            db->scan_rows++;
            db->scan_sum += db->pages[cb + off + 1] + db->pages[cb + off + 2];
        }
        cur = (int)db->pages[cb + P_NEXT];
    }
}

typedef struct {
    int64_t live_keys;
    int64_t val_sum;
    uint64_t digest;
} TreeDigest;

static TreeDigest compute_tree_digest(const int64_t *pages, int root) {
    int u = root;
    while (pages[u * PAGE_WORDS + P_TYPE] == TYPE_INT) {
        int ub = u * PAGE_WORDS;
        int un = (int)pages[ub + P_NSLOTS];
        u = int_get_child(pages, ub, un, 0);
    }
    TreeDigest td = {0, 0, FNV64_OFFSET};
    int cur = u;
    int64_t prev_key = -1;
    while (cur >= 0) {
        int cb = cur * PAGE_WORDS;
        int cn = (int)pages[cb + P_NSLOTS];
        td.digest = fnv64_u32(td.digest, (uint32_t)cur);
        td.digest = fnv64_u32(td.digest, (uint32_t)cn);
        td.digest = fnv64_u32(td.digest, (uint32_t)pages[cb + P_CRC]);
        for (int s = 0; s < cn; s++) {
            int off = (int)pages[cb + HDR_WORDS + s];
            int64_t k = pages[cb + off + 0];
            int64_t v = pages[cb + off + 1];
            int64_t ver = pages[cb + off + 2];
            if (k <= prev_key) {
                td.digest = fnv64_u32(td.digest, 0xBADu);
            }
            prev_key = k;
            td.live_keys++;
            td.val_sum += v;
            td.digest = fnv64_u64(td.digest, k);
            td.digest = fnv64_u64(td.digest, v);
            td.digest = fnv64_u64(td.digest, ver);
            td.digest = fnv64_u64(td.digest, pages[cb + off + 3]);
            td.digest = fnv64_u64(td.digest, pages[cb + off + LEAF_CELL_W - 1]);
        }
        cur = (int)pages[cb + P_NEXT];
    }
    return td;
}

typedef struct {
    int64_t total_ops;
    int64_t total_wal_frames;
    int64_t total_replayed;
    int64_t total_corrupt_rej;
    int64_t total_splits;
    int64_t total_compactions;
    int64_t total_live_keys;
    int64_t total_scan_rows;
    int64_t total_scan_sum;
    int64_t recovery_ok;
    uint64_t fnv64;
} BenchStats;

static void run_round(int r, BenchStats *st) {
    int64_t *pages = (int64_t *)calloc((size_t)(MAX_PAGES * PAGE_WORDS), sizeof(int64_t));
    int64_t *wal = (int64_t *)calloc((size_t)(MAX_WAL_FRAMES * WAL_FRAME_W), sizeof(int64_t));
    int64_t *rec_pages = (int64_t *)calloc((size_t)(MAX_PAGES * PAGE_WORDS), sizeof(int64_t));
    int64_t ins_keys[128];
    int ins_cnt = 0;

    DbState db;
    db.pages = pages;
    db.wal = wal;
    db.root = 0;
    db.num_pages = 1;
    db.height = 1;
    db.lsn = 0;
    db.wal_frames = 0;
    db.splits = 0;
    db.compactions = 0;
    db.updates = 0;
    db.deletes = 0;
    db.scan_rows = 0;
    db.scan_sum = 0;

    init_page(db.pages, 0, TYPE_LEAF, -1);
    wal_append(&db, 0);

    int64_t seed = (13579111LL + (int64_t)r * 2654435761LL) & 0x7FFFFFFFLL;
    for (int op = 0; op < OPS_PER_ROUND; op++) {
        seed = lcg_next(seed);
        int64_t s2 = lcg_next(seed);
        seed = s2;
        if (op < 80) {
            int64_t key = ((seed >> 4) % 99991LL) + 1LL;
            int64_t val = ((s2 >> 3) % 50000LL) + 100LL;
            btree_insert(&db, key, val);
            ins_keys[ins_cnt++] = key;
        } else if (op < 104) {
            int idx = (int)((seed >> 5) % ins_cnt);
            int64_t key = ins_keys[idx];
            int64_t val = ((s2 >> 3) % 50000LL) + 200LL;
            btree_insert(&db, key, val);
        } else if (op < 112) {
            int idx = (int)((seed >> 5) % ins_cnt);
            btree_delete(&db, ins_keys[idx]);
        } else if (op < 116) {
            int64_t key = ((seed >> 4) % 99991LL) + 1LL;
            int64_t val = ((s2 >> 3) % 50000LL) + 300LL;
            btree_insert(&db, key, val);
            ins_keys[ins_cnt++] = key;
        } else {
            int idx = (int)((seed >> 5) % ins_cnt);
            int64_t lo = ins_keys[idx];
            btree_range_scan(&db, lo, lo + 18000LL);
        }
    }

    TreeDigest live = compute_tree_digest(db.pages, db.root);

    /* Append one simulated torn WAL tail frame with a flipped payload bit */
    if (db.wal_frames < MAX_WAL_FRAMES) {
        int fb = db.wal_frames * WAL_FRAME_W;
        int prev_fb = (db.wal_frames - 1) * WAL_FRAME_W;
        memcpy(db.wal + fb, db.wal + prev_fb, (size_t)WAL_FRAME_W * sizeof(int64_t));
        db.wal[fb + 1] = db.lsn + 1;
        db.wal[fb + WAL_HDR_W + 17] ^= 1LL;
        db.wal_frames++;
    }

    /* Simulated crash + WAL replay recovery */
    int rec_root = 0;
    int replayed = 0;
    int corrupt_rej = 0;
    for (int f = 0; f < db.wal_frames; f++) {
        int fb = f * WAL_FRAME_W;
        uint32_t crc = 0xFFFFFFFFu;
        crc = crc32c_word(crc, db.wal[fb + 0]);
        crc = crc32c_word(crc, db.wal[fb + 1]);
        crc = crc32c_word(crc, db.wal[fb + 2]);
        for (int i = 0; i < PAGE_WORDS; i++) {
            crc = crc32c_word(crc, db.wal[fb + WAL_HDR_W + i]);
        }
        crc ^= 0xFFFFFFFFu;
        if ((int64_t)crc != db.wal[fb + 3]) {
            corrupt_rej++;
            break;
        }
        int pid = (int)db.wal[fb + 0];
        rec_root = (int)db.wal[fb + 2];
        memcpy(rec_pages + pid * PAGE_WORDS, db.wal + fb + WAL_HDR_W,
               (size_t)PAGE_WORDS * sizeof(int64_t));
        replayed++;
    }

    TreeDigest rec = compute_tree_digest(rec_pages, rec_root);
    int ok = (rec.digest == live.digest && rec.live_keys == live.live_keys && rec.val_sum == live.val_sum)
                 ? 1
                 : 0;

    st->total_ops += OPS_PER_ROUND;
    st->total_wal_frames += db.wal_frames;
    st->total_replayed += replayed;
    st->total_corrupt_rej += corrupt_rej;
    st->total_splits += db.splits;
    st->total_compactions += db.compactions;
    st->total_live_keys += rec.live_keys;
    st->total_scan_rows += db.scan_rows;
    st->total_scan_sum += db.scan_sum;
    st->recovery_ok += ok;
    st->fnv64 = fnv64_u64(st->fnv64, (int64_t)rec.digest);
    st->fnv64 = fnv64_u64(st->fnv64, rec.live_keys);
    st->fnv64 = fnv64_u64(st->fnv64, rec.val_sum);
    st->fnv64 = fnv64_u64(st->fnv64, db.scan_sum);
    st->fnv64 = fnv64_u32(st->fnv64, (uint32_t)db.splits);
    st->fnv64 = fnv64_u32(st->fnv64, (uint32_t)replayed);

    free(pages);
    free(wal);
    free(rec_pages);
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    init_crc32c_tab();

    BenchStats st;
    memset(&st, 0, sizeof(st));
    st.fnv64 = FNV64_OFFSET;

    for (int r = 0; r < scale; r++) {
        run_round(r, &st);
    }

    printf("sqlite_wal_btree scale=%d rounds=%d ops=%lld page_bytes=%d\n",
           scale, scale, (long long)st.total_ops, PAGE_WORDS * 8);
    printf("wal frames=%lld replayed=%lld corrupt_rej=%lld splits=%lld compactions=%lld recovery_ok=%lld/%d\n",
           (long long)st.total_wal_frames,
           (long long)st.total_replayed,
           (long long)st.total_corrupt_rej,
           (long long)st.total_splits,
           (long long)st.total_compactions,
           (long long)st.recovery_ok,
           scale);
    printf("result live_keys=%lld scan_rows=%lld scan_sum=%lld fnv64=%016llx\n",
           (long long)st.total_live_keys,
           (long long)st.total_scan_rows,
           (long long)st.total_scan_sum,
           (unsigned long long)st.fnv64);
    return 0;
}
