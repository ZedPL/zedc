/*
 * Deterministic LSM-Tree Storage Engine with MVCC, Bloom Filters, 4-Way K-Merge
 * Compaction, and Range-Tombstone Point/Scan Queries (C99 Reference).
 *
 * Implements a self-contained LSM-tree engine over flat arenas:
 *   1. MemTable ingestion (PUT, point DEL, and range-tombstone DEL) with
 *      in-place heapsort flush to L0 SSTables and MVCC snapshot milestones.
 *   2. Per-SSTable fence pointers and Kirsch-Mitzenmacher double-hashed Bloom
 *      filters (3840 bits, k=5 probes) tracking probes, rejects, and false positives.
 *   3. 4-way k-merge SSTable compaction (L0 -> L1 -> L2) with exact MVCC
 *      snapshot-bucket version deduplication and range-tombstone garbage collection.
 *   4. Multi-snapshot point lookups and multi-way merge range scans with
 *      range-tombstone masking, strict monotonic key-order verification, and
 *      FNV-1a 64-bit digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MEM_CAP 512
#define MAX_SST 64
#define POOL_CAP 131072
#define BLOOM_WORDS 128
#define BLOOM_BITS 3840
#define BLOOM_K 5
#define MAX_RT 256
#define MAX_SNAPS 4
#define MAX_MERGE 32

#define KEY_SPACE 8192
#define N_WRITES 16500
#define N_LOOKUPS 65536
#define N_SCANS 1024
#define BASE_ROUNDS 4

#define KIND_PUT 1
#define KIND_DEL 2

#define U32_MASK INT64_C(4294967295)
#define LCG_MASK INT64_C(2147483647)

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t *mem_k;
    int64_t *mem_seq;
    int64_t *mem_kind;
    int64_t *mem_val;
    int64_t *sst_live;
    int64_t *sst_lvl;
    int64_t *sst_off;
    int64_t *sst_len;
    int64_t *sst_min;
    int64_t *sst_max;
    int64_t *pool_k;
    int64_t *pool_seq;
    int64_t *pool_kind;
    int64_t *pool_val;
    int64_t *bloom;
    int64_t *rt_lo;
    int64_t *rt_hi;
    int64_t *rt_seq;
    int64_t *snaps;
    int64_t *st;
} Lsm;

typedef struct {
    int64_t found;
    int64_t val;
    int64_t probes;
    int64_t rejects;
    int64_t fp;
    int64_t rt_masked;
} GetRes;

typedef struct {
    int64_t cnt;
    int64_t vsum;
    int64_t order_ok;
    Hash64 h;
} ScanRes;

static int64_t lcg_next(int64_t s) {
    return (s * INT64_C(1103515245) + INT64_C(12345)) & LCG_MASK;
}

static Hash64 fnv64_init(void) {
    Hash64 h;
    h.hi = INT64_C(3421674724);
    h.lo = INT64_C(2216829733);
    return h;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        int64_t byte_v = (v >> (k * 8)) & 255;
        int64_t x = lo ^ byte_v;
        int64_t p = x * 435;
        int64_t nhi = (hi * 435 + (x & 16777215) * 256 + (p >> 32)) & U32_MASK;
        hi = nhi;
        lo = p & U32_MASK;
    }
    h.hi = hi;
    h.lo = lo;
    return h;
}

static void fnv64_hex(Hash64 h, char out[17]) {
    static const char hex[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        int64_t limb = (i < 8) ? h.hi : h.lo;
        int64_t d = (limb >> ((7 - (i & 7)) * 4)) & 15;
        out[i] = hex[d];
    }
    out[16] = '\0';
}

static int64_t parse_scale(const char *s) {
    int64_t acc = 0;
    int ok = (s != NULL && s[0] != '\0');
    for (int i = 0; ok && s[i] != '\0'; i++) {
        int c = (unsigned char)s[i];
        if (c >= 48 && c <= 57 && acc <= 100000) {
            acc = acc * 10 + (c - 48);
        } else {
            ok = 0;
        }
    }
    if (ok && acc > 0 && acc <= 100000) {
        return acc;
    }
    return 1;
}

static int64_t mix32(int64_t x) {
    int64_t u = x & U32_MASK;
    int64_t x1 = ((u ^ (u >> 16)) * INT64_C(73244475)) & U32_MASK;
    int64_t x2 = ((x1 ^ (x1 >> 16)) * INT64_C(73244475)) & U32_MASK;
    return (x2 ^ (x2 >> 16)) & U32_MASK;
}

static void bloom_add(int64_t *bloom, int64_t sid, int64_t key) {
    int64_t h1 = mix32(key + 1);
    int64_t h2 = mix32(key ^ INT64_C(1659022364)) | 1;
    int64_t base = sid * BLOOM_WORDS;
    for (int64_t j = 0; j < BLOOM_K; j++) {
        int64_t pos = ((h1 + j * h2) & U32_MASK) % BLOOM_BITS;
        int64_t w = pos / 30;
        int64_t b = pos % 30;
        bloom[base + w] |= (INT64_C(1) << b);
    }
}

static int64_t bloom_test(const int64_t *bloom, int64_t sid, int64_t key) {
    int64_t h1 = mix32(key + 1);
    int64_t h2 = mix32(key ^ INT64_C(1659022364)) | 1;
    int64_t base = sid * BLOOM_WORDS;
    for (int64_t j = 0; j < BLOOM_K; j++) {
        int64_t pos = ((h1 + j * h2) & U32_MASK) % BLOOM_BITS;
        int64_t w = pos / 30;
        int64_t b = pos % 30;
        if ((bloom[base + w] & (INT64_C(1) << b)) == 0) {
            return 0;
        }
    }
    return 1;
}

static int64_t entry_gt(int64_t k1, int64_t s1, int64_t k2, int64_t s2) {
    if (k1 > k2) {
        return 1;
    }
    if (k1 == k2 && s1 < s2) {
        return 1;
    }
    return 0;
}

static int64_t entry_lt(int64_t k1, int64_t s1, int64_t k2, int64_t s2) {
    if (k1 < k2) {
        return 1;
    }
    if (k1 == k2 && s1 > s2) {
        return 1;
    }
    return 0;
}

static void mem_swap(Lsm *e, int64_t i, int64_t j) {
    int64_t tk = e->mem_k[i];
    int64_t ts = e->mem_seq[i];
    int64_t td = e->mem_kind[i];
    int64_t tv = e->mem_val[i];
    e->mem_k[i] = e->mem_k[j];
    e->mem_seq[i] = e->mem_seq[j];
    e->mem_kind[i] = e->mem_kind[j];
    e->mem_val[i] = e->mem_val[j];
    e->mem_k[j] = tk;
    e->mem_seq[j] = ts;
    e->mem_kind[j] = td;
    e->mem_val[j] = tv;
}

static void mem_sift_down(Lsm *e, int64_t root, int64_t end) {
    int64_t cur = root;
    while (cur * 2 + 1 < end) {
        int64_t left = cur * 2 + 1;
        int64_t right = left + 1;
        int64_t best = cur;
        if (entry_gt(e->mem_k[left], e->mem_seq[left], e->mem_k[best], e->mem_seq[best])) {
            best = left;
        }
        if (right < end &&
            entry_gt(e->mem_k[right], e->mem_seq[right], e->mem_k[best], e->mem_seq[best])) {
            best = right;
        }
        if (best == cur) {
            break;
        }
        mem_swap(e, cur, best);
        cur = best;
    }
}

static void mem_sort(Lsm *e, int64_t n) {
    if (n <= 1) {
        return;
    }
    for (int64_t start = n / 2 - 1; start >= 0; start--) {
        mem_sift_down(e, start, n);
    }
    for (int64_t end = n - 1; end > 0; end--) {
        mem_swap(e, 0, end);
        mem_sift_down(e, 0, end);
    }
}

static int64_t snap_bucket(const int64_t *snaps, int64_t n_snaps, int64_t seq) {
    for (int64_t b = 0; b < n_snaps; b++) {
        if (seq <= snaps[b]) {
            return b;
        }
    }
    return n_snaps;
}

static int64_t rt_max_seq(const Lsm *e, int64_t key, int64_t snap_ts) {
    int64_t n_rt = e->st[4];
    int64_t best = 0;
    for (int64_t i = 0; i < n_rt; i++) {
        int64_t s = e->rt_seq[i];
        if (s <= snap_ts && s > best && e->rt_lo[i] <= key && key < e->rt_hi[i]) {
            best = s;
        }
    }
    return best;
}

static int64_t rt_covered_same_bucket(const Lsm *e, int64_t key, int64_t seq, int64_t b) {
    int64_t n_rt = e->st[4];
    int64_t n_snaps = e->st[5];
    for (int64_t i = 0; i < n_rt; i++) {
        int64_t s = e->rt_seq[i];
        if (s > seq && e->rt_lo[i] <= key && key < e->rt_hi[i]) {
            if (snap_bucket(e->snaps, n_snaps, s) == b) {
                return 1;
            }
        }
    }
    return 0;
}

static int64_t lower_bound_k(const int64_t *arr, int64_t lo, int64_t hi, int64_t key) {
    int64_t l = lo;
    int64_t r = hi;
    while (l < r) {
        int64_t m = l + (r - l) / 2;
        if (arr[m] < key) {
            l = m + 1;
        } else {
            r = m;
        }
    }
    return l;
}

static void compact_level(Lsm *e, int64_t src_lvl) {
    int64_t n_sst = e->st[2];
    int64_t pick[4] = {-1, -1, -1, -1};
    int64_t found = 0;
    for (int64_t i = 0; i < n_sst && found < 4; i++) {
        if (e->sst_live[i] == 1 && e->sst_lvl[i] == src_lvl) {
            pick[found] = i;
            found++;
        }
    }
    if (found < 4) {
        return;
    }
    int64_t p0 = e->sst_off[pick[0]], e0 = p0 + e->sst_len[pick[0]];
    int64_t p1 = e->sst_off[pick[1]], e1 = p1 + e->sst_len[pick[1]];
    int64_t p2 = e->sst_off[pick[2]], e2 = p2 + e->sst_len[pick[2]];
    int64_t p3 = e->sst_off[pick[3]], e3 = p3 + e->sst_len[pick[3]];

    int64_t out_sid = e->st[2];
    int64_t out_off = e->st[3];
    int64_t out_pos = out_off;
    int64_t has_prev = 0;
    int64_t prev_k = 0;
    int64_t prev_b = -1;
    int64_t n_snaps = e->st[5];

    while (p0 < e0 || p1 < e1 || p2 < e2 || p3 < e3) {
        int64_t win = -1;
        int64_t wk = 0;
        int64_t ws = 0;
        if (p0 < e0) {
            win = 0;
            wk = e->pool_k[p0];
            ws = e->pool_seq[p0];
        }
        if (p1 < e1 && (win < 0 || entry_lt(e->pool_k[p1], e->pool_seq[p1], wk, ws))) {
            win = 1;
            wk = e->pool_k[p1];
            ws = e->pool_seq[p1];
        }
        if (p2 < e2 && (win < 0 || entry_lt(e->pool_k[p2], e->pool_seq[p2], wk, ws))) {
            win = 2;
            wk = e->pool_k[p2];
            ws = e->pool_seq[p2];
        }
        if (p3 < e3 && (win < 0 || entry_lt(e->pool_k[p3], e->pool_seq[p3], wk, ws))) {
            win = 3;
            wk = e->pool_k[p3];
            ws = e->pool_seq[p3];
        }
        int64_t idx = (win == 0) ? p0 : (win == 1) ? p1 : (win == 2) ? p2 : p3;
        if (win == 0) p0++;
        else if (win == 1) p1++;
        else if (win == 2) p2++;
        else p3++;

        int64_t k = e->pool_k[idx];
        int64_t s = e->pool_seq[idx];
        int64_t kd = e->pool_kind[idx];
        int64_t v = e->pool_val[idx];
        int64_t b = snap_bucket(e->snaps, n_snaps, s);

        if (has_prev && k == prev_k && b == prev_b) {
            e->st[9]++;
        } else if (rt_covered_same_bucket(e, k, s, b)) {
            e->st[10]++;
        } else {
            e->pool_k[out_pos] = k;
            e->pool_seq[out_pos] = s;
            e->pool_kind[out_pos] = kd;
            e->pool_val[out_pos] = v;
            bloom_add(e->bloom, out_sid, k);
            out_pos++;
            has_prev = 1;
            prev_k = k;
            prev_b = b;
        }
    }
    for (int64_t i = 0; i < 4; i++) {
        e->sst_live[pick[i]] = 0;
    }
    int64_t out_len = out_pos - out_off;
    if (out_len > 0) {
        e->sst_live[out_sid] = 1;
        e->sst_lvl[out_sid] = src_lvl + 1;
        e->sst_off[out_sid] = out_off;
        e->sst_len[out_sid] = out_len;
        e->sst_min[out_sid] = e->pool_k[out_off];
        e->sst_max[out_sid] = e->pool_k[out_pos - 1];
        e->st[2] = out_sid + 1;
        e->st[3] = out_pos;
    }
    if (src_lvl == 0) {
        e->st[7]++;
    } else {
        e->st[8]++;
    }
}

static void flush_memtable(Lsm *e) {
    int64_t n = e->st[0];
    if (n <= 0) {
        return;
    }
    mem_sort(e, n);
    int64_t sid = e->st[2];
    int64_t off = e->st[3];
    for (int64_t i = 0; i < n; i++) {
        e->pool_k[off + i] = e->mem_k[i];
        e->pool_seq[off + i] = e->mem_seq[i];
        e->pool_kind[off + i] = e->mem_kind[i];
        e->pool_val[off + i] = e->mem_val[i];
        bloom_add(e->bloom, sid, e->mem_k[i]);
    }
    e->sst_live[sid] = 1;
    e->sst_lvl[sid] = 0;
    e->sst_off[sid] = off;
    e->sst_len[sid] = n;
    e->sst_min[sid] = e->pool_k[off];
    e->sst_max[sid] = e->pool_k[off + n - 1];
    e->st[0] = 0;
    e->st[2] = sid + 1;
    e->st[3] = off + n;
    e->st[6]++;
    compact_level(e, 0);
    compact_level(e, 1);
}

static GetRes lsm_get(const Lsm *e, int64_t key, int64_t snap_ts) {
    GetRes r = {0, 0, 0, 0, 0, 0};
    int64_t best_seq = 0;
    int64_t best_kind = 0;
    int64_t best_val = 0;
    int64_t mem_len = e->st[0];
    int64_t mp = lower_bound_k(e->mem_k, 0, mem_len, key);
    while (mp < mem_len && e->mem_k[mp] == key && e->mem_seq[mp] > snap_ts) {
        mp++;
    }
    if (mp < mem_len && e->mem_k[mp] == key) {
        best_seq = e->mem_seq[mp];
        best_kind = e->mem_kind[mp];
        best_val = e->mem_val[mp];
    }
    int64_t n_sst = e->st[2];
    for (int64_t sid = n_sst - 1; sid >= 0; sid--) {
        if (e->sst_live[sid] == 1 && key >= e->sst_min[sid] && key <= e->sst_max[sid]) {
            r.probes++;
            if (bloom_test(e->bloom, sid, key) == 0) {
                r.rejects++;
            } else {
                int64_t off = e->sst_off[sid];
                int64_t end = off + e->sst_len[sid];
                int64_t pos = lower_bound_k(e->pool_k, off, end, key);
                if (pos >= end || e->pool_k[pos] != key) {
                    r.fp++;
                } else {
                    while (pos < end && e->pool_k[pos] == key && e->pool_seq[pos] > snap_ts) {
                        pos++;
                    }
                    if (pos < end && e->pool_k[pos] == key && e->pool_seq[pos] > best_seq) {
                        best_seq = e->pool_seq[pos];
                        best_kind = e->pool_kind[pos];
                        best_val = e->pool_val[pos];
                    }
                }
            }
        }
    }
    if (best_seq > 0 && best_kind == KIND_PUT) {
        int64_t rt_s = rt_max_seq(e, key, snap_ts);
        if (rt_s > best_seq) {
            r.rt_masked = 1;
        } else {
            r.found = 1;
            r.val = best_val;
        }
    }
    return r;
}

static ScanRes lsm_scan(const Lsm *e, int64_t lo, int64_t hi, int64_t snap_ts, Hash64 h0) {
    int64_t cur[MAX_MERGE];
    int64_t end[MAX_MERGE];
    int64_t src[MAX_MERGE];
    int64_t nc = 0;

    int64_t mem_len = e->st[0];
    if (mem_len > 0) {
        int64_t mp = lower_bound_k(e->mem_k, 0, mem_len, lo);
        if (mp < mem_len && e->mem_k[mp] < hi) {
            cur[nc] = mp;
            end[nc] = mem_len;
            src[nc] = 0;
            nc++;
        }
    }
    int64_t n_sst = e->st[2];
    for (int64_t sid = 0; sid < n_sst && nc < MAX_MERGE; sid++) {
        if (e->sst_live[sid] == 1 && e->sst_max[sid] >= lo && e->sst_min[sid] < hi) {
            int64_t off = e->sst_off[sid];
            int64_t eend = off + e->sst_len[sid];
            int64_t p = lower_bound_k(e->pool_k, off, eend, lo);
            if (p < eend && e->pool_k[p] < hi) {
                cur[nc] = p;
                end[nc] = eend;
                src[nc] = 1;
                nc++;
            }
        }
    }

    ScanRes res = {0, 0, 1, h0};
    int64_t has_seen = 0;
    int64_t seen_k = 0;
    int64_t has_out = 0;
    int64_t prev_out = 0;

    for (;;) {
        int64_t win = -1;
        int64_t wk = 0;
        int64_t ws = 0;
        for (int64_t c = 0; c < nc; c++) {
            int64_t p = cur[c];
            if (p < end[c]) {
                int64_t ck = (src[c] == 0) ? e->mem_k[p] : e->pool_k[p];
                if (ck < hi) {
                    int64_t cs = (src[c] == 0) ? e->mem_seq[p] : e->pool_seq[p];
                    if (win < 0 || entry_lt(ck, cs, wk, ws)) {
                        win = c;
                        wk = ck;
                        ws = cs;
                    }
                }
            }
        }
        if (win < 0) {
            break;
        }
        int64_t p = cur[win];
        cur[win] = p + 1;
        int64_t kd = (src[win] == 0) ? e->mem_kind[p] : e->pool_kind[p];
        int64_t v = (src[win] == 0) ? e->mem_val[p] : e->pool_val[p];

        if (ws <= snap_ts && (!has_seen || wk != seen_k)) {
            has_seen = 1;
            seen_k = wk;
            if (kd == KIND_PUT && rt_max_seq(e, wk, snap_ts) <= ws) {
                if (has_out && wk <= prev_out) {
                    res.order_ok = 0;
                }
                has_out = 1;
                prev_out = wk;
                res.cnt++;
                res.vsum += v;
                res.h = fnv64_i64(fnv64_i64(res.h, wk), v);
            }
        }
    }
    return res;
}

static Lsm lsm_alloc(void) {
    Lsm e;
    e.mem_k = (int64_t *)calloc(MEM_CAP, sizeof(int64_t));
    e.mem_seq = (int64_t *)calloc(MEM_CAP, sizeof(int64_t));
    e.mem_kind = (int64_t *)calloc(MEM_CAP, sizeof(int64_t));
    e.mem_val = (int64_t *)calloc(MEM_CAP, sizeof(int64_t));
    e.sst_live = (int64_t *)calloc(MAX_SST, sizeof(int64_t));
    e.sst_lvl = (int64_t *)calloc(MAX_SST, sizeof(int64_t));
    e.sst_off = (int64_t *)calloc(MAX_SST, sizeof(int64_t));
    e.sst_len = (int64_t *)calloc(MAX_SST, sizeof(int64_t));
    e.sst_min = (int64_t *)calloc(MAX_SST, sizeof(int64_t));
    e.sst_max = (int64_t *)calloc(MAX_SST, sizeof(int64_t));
    e.pool_k = (int64_t *)calloc(POOL_CAP, sizeof(int64_t));
    e.pool_seq = (int64_t *)calloc(POOL_CAP, sizeof(int64_t));
    e.pool_kind = (int64_t *)calloc(POOL_CAP, sizeof(int64_t));
    e.pool_val = (int64_t *)calloc(POOL_CAP, sizeof(int64_t));
    e.bloom = (int64_t *)calloc(MAX_SST * BLOOM_WORDS, sizeof(int64_t));
    e.rt_lo = (int64_t *)calloc(MAX_RT, sizeof(int64_t));
    e.rt_hi = (int64_t *)calloc(MAX_RT, sizeof(int64_t));
    e.rt_seq = (int64_t *)calloc(MAX_RT, sizeof(int64_t));
    e.snaps = (int64_t *)calloc(MAX_SNAPS, sizeof(int64_t));
    e.st = (int64_t *)calloc(20, sizeof(int64_t));
    return e;
}

static void lsm_free(Lsm *e) {
    free(e->mem_k);
    free(e->mem_seq);
    free(e->mem_kind);
    free(e->mem_val);
    free(e->sst_live);
    free(e->sst_lvl);
    free(e->sst_off);
    free(e->sst_len);
    free(e->sst_min);
    free(e->sst_max);
    free(e->pool_k);
    free(e->pool_seq);
    free(e->pool_kind);
    free(e->pool_val);
    free(e->bloom);
    free(e->rt_lo);
    free(e->rt_hi);
    free(e->rt_seq);
    free(e->snaps);
    free(e->st);
}

static Hash64 run_round(int64_t round_idx, int64_t tot[22], Hash64 h0) {
    Lsm e = lsm_alloc();
    int64_t sd = 135792461 + round_idx * 999983;

    for (int64_t w = 0; w < N_WRITES; w++) {
        int64_t sd1 = lcg_next(sd);
        int64_t sd2 = lcg_next(sd1);
        sd = sd2;
        int64_t seq = e.st[1] + 1;
        e.st[1] = seq;

        if ((w & 127) == 127 && e.st[4] < MAX_RT) {
            int64_t lo = (sd1 >> 7) % (KEY_SPACE - 64);
            int64_t width = 12 + ((sd2 >> 7) & 31);
            int64_t ri = e.st[4];
            e.rt_lo[ri] = lo;
            e.rt_hi[ri] = lo + width;
            e.rt_seq[ri] = seq;
            e.st[4] = ri + 1;
        } else {
            int64_t key = ((w & 3) == 0) ? ((sd1 >> 7) % 1024) : ((sd1 >> 7) % KEY_SPACE);
            int64_t is_del = ((sd2 >> 7) % 100) < 16;
            int64_t val = is_del ? 0 : (((sd2 >> 9) & 1048575) + 1);
            int64_t m = e.st[0];
            e.mem_k[m] = key;
            e.mem_seq[m] = seq;
            e.mem_kind[m] = is_del ? KIND_DEL : KIND_PUT;
            e.mem_val[m] = val;
            e.st[0] = m + 1;
            if (!is_del) {
                e.st[19]++;
            }
            if (m + 1 >= MEM_CAP) {
                flush_memtable(&e);
            }
        }

        if (w == 4124 || w == 8249 || w == 12374 || w == N_WRITES - 1) {
            int64_t ns = e.st[5];
            if (ns < MAX_SNAPS) {
                e.snaps[ns] = seq;
                e.st[5] = ns + 1;
            }
        }
    }

    mem_sort(&e, e.st[0]);

    int64_t lsum = 0;
    Hash64 h = h0;
    for (int64_t q = 0; q < N_LOOKUPS; q++) {
        sd = lcg_next(sd);
        int64_t key = ((q & 3) == 3)
            ? (KEY_SPACE + ((sd >> 7) % 4096))
            : ((sd >> 7) % KEY_SPACE);
        int64_t snap_ts = e.snaps[q & 3];
        GetRes gr = lsm_get(&e, key, snap_ts);
        e.st[11] += gr.probes;
        e.st[12] += gr.rejects;
        e.st[13] += gr.fp;
        e.st[16] += gr.rt_masked;
        if (gr.found == 1) {
            e.st[14]++;
            lsum += gr.val;
            h = fnv64_i64(h, gr.val);
        } else {
            e.st[15]++;
        }
    }

    int64_t ssum = 0;
    int64_t ok_all = 1;
    for (int64_t s = 0; s < N_SCANS; s++) {
        int64_t sd1 = lcg_next(sd);
        int64_t sd2 = lcg_next(sd1);
        sd = sd2;
        int64_t lo = (sd1 >> 7) % (KEY_SPACE - 128);
        int64_t width = 24 + ((sd2 >> 7) & 63);
        int64_t snap_ts = e.snaps[s & 3];
        ScanRes sr = lsm_scan(&e, lo, lo + width, snap_ts, h);
        e.st[17] += sr.cnt;
        ssum += sr.vsum;
        if (sr.order_ok == 0) {
            ok_all = 0;
        }
        h = sr.h;
    }
    e.st[18] = ok_all;

    h = fnv64_i64(fnv64_i64(h, lsum), ssum);
    for (int64_t i = 0; i < 20; i++) {
        tot[i] += e.st[i];
        h = fnv64_i64(h, e.st[i]);
    }
    tot[20] += lsum;
    tot[21] += ssum;

    lsm_free(&e);
    return h;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int64_t rounds = scale * BASE_ROUNDS;
    int64_t tot[22] = {0};
    Hash64 h = fnv64_init();

    for (int64_t r = 0; r < rounds; r++) {
        h = run_round(r, tot, h);
    }

    int64_t ok = (tot[18] == rounds) ? 1 : 0;
    char hex[17];
    fnv64_hex(h, hex);
    printf(
        "db_lsm_bloom_compaction_mvcc scale=%lld rounds=%lld writes=%lld lookups=%lld scans=%lld\n"
        "storage flushes=%lld comp_l0_l1=%lld comp_l1_l2=%lld gc_ver=%lld gc_rt=%lld rt=%lld\n"
        "bloom probes=%lld rejects=%lld fp=%lld\n"
        "queries pt_hits=%lld pt_miss=%lld pt_rt_masked=%lld scan_keys=%lld order_ok=%lld\n"
        "verify lookup_sum=%lld scan_sum=%lld fnv64=%s\n",
        (long long)scale,
        (long long)rounds,
        (long long)(rounds * N_WRITES),
        (long long)(rounds * N_LOOKUPS),
        (long long)(rounds * N_SCANS),
        (long long)tot[6],
        (long long)tot[7],
        (long long)tot[8],
        (long long)tot[9],
        (long long)tot[10],
        (long long)tot[4],
        (long long)tot[11],
        (long long)tot[12],
        (long long)tot[13],
        (long long)tot[14],
        (long long)tot[15],
        (long long)tot[16],
        (long long)tot[17],
        (long long)ok,
        (long long)tot[20],
        (long long)tot[21],
        hex);
    return 0;
}
