/*
 * Deterministic LSM-Tree Leveled Compaction Engine with Partitioned Bloom Filters,
 * Sorted SSTable Merge Iterator, Tombstones, and MVCC Snapshot Point/Range Queries.
 *
 * Compiles cleanly with: gcc -std=c99 -O3 -ffp-contract=off -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MEM_CAP = 384,
    MAX_SST = 128,
    POOL_CAP = 131072,
    BLOOM_PARTS = 8,
    PART_WORDS = 16,
    PART_BITS = 512,
    SST_BLOOM_WORDS = 128,
    BLOOM_K = 5,
    L0_TRIGGER = 4,
    L1_MAX_FILES = 6,
    L1_TARGET_LEN = 768,
    L2_TARGET_LEN = 1536,
    MAX_RT = 256,
    MAX_SNAPS = 4,
    MAX_MERGE = 64,
    KEY_SPACE = 6144,
    N_WRITES = 12000,
    N_LOOKUPS = 32768,
    N_SCANS = 512,
    BASE_ROUNDS = 4,
    KIND_PUT = 1,
    KIND_DEL = 2
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t mem_k[MEM_CAP];
    int64_t mem_seq[MEM_CAP];
    int64_t mem_kind[MEM_CAP];
    int64_t mem_val[MEM_CAP];
    int mem_len;

    int sst_live[MAX_SST];
    int sst_lvl[MAX_SST];
    int sst_off[MAX_SST];
    int sst_len[MAX_SST];
    int64_t sst_min[MAX_SST];
    int64_t sst_max[MAX_SST];
    int sst_cnt;

    int64_t *pool_k;
    int64_t *pool_seq;
    int64_t *pool_kind;
    int64_t *pool_val;
    int pool_len;

    uint32_t *bloom;

    int64_t rt_lo[MAX_RT];
    int64_t rt_hi[MAX_RT];
    int64_t rt_seq[MAX_RT];
    int rt_cnt;

    int64_t snaps[MAX_SNAPS];
    int snap_cnt;

    int64_t seq;
    int64_t flushes;
    int64_t comp_l01;
    int64_t comp_l12;
    int64_t gc_ver;
    int64_t gc_tomb;
    int64_t gc_rt;
    int64_t overflow;
} Lsm;

typedef struct {
    int found;
    int64_t val;
    int64_t probes;
    int64_t rejects;
    int64_t fp;
    int64_t tomb_masked;
} GetRes;

typedef struct {
    int64_t cnt;
    int64_t vsum;
    int order_ok;
    int has_first;
    int64_t first_k;
    int64_t first_v;
    Hash64 h;
} ScanRes;

static Hash64 hash64_init(void) {
    Hash64 h;
    h.hi = 3421674724u;
    h.lo = 2216829733u;
    return h;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        uint64_t x = (uint64_t)(lo ^ (uint32_t)((uv >> (k * 8)) & 255u));
        uint64_t p = x * 435u;
        uint64_t nhi = ((uint64_t)hi * 435u + ((x & 16777215u) << 8) + (p >> 32)) & 0xffffffffu;
        hi = (uint32_t)nhi;
        lo = (uint32_t)(p & 0xffffffffu);
    }
    Hash64 out;
    out.hi = hi;
    out.lo = lo;
    return out;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static uint32_t mix32(int64_t x) {
    uint32_t u = (uint32_t)((uint64_t)x & 0xffffffffu);
    u = (u ^ (u >> 16)) * 73244475u;
    u = (u ^ (u >> 16)) * 73244475u;
    return u ^ (u >> 16);
}

static void bloom_add(uint32_t *bloom, int sid, int64_t key) {
    uint32_t h1 = mix32(key + 1);
    uint32_t h2 = mix32(key ^ 1659022364LL) | 1u;
    int part = (int)((h1 >> 17) & (BLOOM_PARTS - 1));
    int base = sid * SST_BLOOM_WORDS + part * PART_WORDS;
    for (int j = 0; j < BLOOM_K; j++) {
        uint32_t bit = (h1 + (uint32_t)j * h2) & (PART_BITS - 1);
        bloom[base + (int)(bit >> 5)] |= (1u << (bit & 31u));
    }
}

static int bloom_test(const uint32_t *bloom, int sid, int64_t key) {
    uint32_t h1 = mix32(key + 1);
    uint32_t h2 = mix32(key ^ 1659022364LL) | 1u;
    int part = (int)((h1 >> 17) & (BLOOM_PARTS - 1));
    int base = sid * SST_BLOOM_WORDS + part * PART_WORDS;
    for (int j = 0; j < BLOOM_K; j++) {
        uint32_t bit = (h1 + (uint32_t)j * h2) & (PART_BITS - 1);
        if ((bloom[base + (int)(bit >> 5)] & (1u << (bit & 31u))) == 0u) {
            return 0;
        }
    }
    return 1;
}

static int entry_gt(int64_t k1, int64_t s1, int64_t k2, int64_t s2) {
    return (k1 > k2) || (k1 == k2 && s1 < s2);
}

static int entry_lt(int64_t k1, int64_t s1, int64_t k2, int64_t s2) {
    return (k1 < k2) || (k1 == k2 && s1 > s2);
}

static void mem_sift_down(Lsm *e, int root, int end) {
    int cur = root;
    while (cur * 2 + 1 < end) {
        int left = cur * 2 + 1;
        int right = left + 1;
        int best = entry_gt(e->mem_k[left], e->mem_seq[left], e->mem_k[cur], e->mem_seq[cur])
            ? left
            : cur;
        if (right < end
            && entry_gt(e->mem_k[right], e->mem_seq[right], e->mem_k[best], e->mem_seq[best])) {
            best = right;
        }
        if (best == cur) {
            break;
        }
        int64_t tk = e->mem_k[cur];
        int64_t ts = e->mem_seq[cur];
        int64_t td = e->mem_kind[cur];
        int64_t tv = e->mem_val[cur];
        e->mem_k[cur] = e->mem_k[best];
        e->mem_seq[cur] = e->mem_seq[best];
        e->mem_kind[cur] = e->mem_kind[best];
        e->mem_val[cur] = e->mem_val[best];
        e->mem_k[best] = tk;
        e->mem_seq[best] = ts;
        e->mem_kind[best] = td;
        e->mem_val[best] = tv;
        cur = best;
    }
}

static void mem_sort(Lsm *e) {
    int n = e->mem_len;
    if (n <= 1) {
        return;
    }
    for (int i = n / 2 - 1; i >= 0; i--) {
        mem_sift_down(e, i, n);
    }
    for (int end = n - 1; end > 0; end--) {
        int64_t tk = e->mem_k[0];
        int64_t ts = e->mem_seq[0];
        int64_t td = e->mem_kind[0];
        int64_t tv = e->mem_val[0];
        e->mem_k[0] = e->mem_k[end];
        e->mem_seq[0] = e->mem_seq[end];
        e->mem_kind[0] = e->mem_kind[end];
        e->mem_val[0] = e->mem_val[end];
        e->mem_k[end] = tk;
        e->mem_seq[end] = ts;
        e->mem_kind[end] = td;
        e->mem_val[end] = tv;
        mem_sift_down(e, 0, end);
    }
}

static int snap_bucket(const Lsm *e, int64_t seq) {
    int b = 0;
    for (int i = 0; i < e->snap_cnt; i++) {
        if (seq > e->snaps[i]) {
            b++;
        }
    }
    return b;
}

static int64_t oldest_snap_seq(const Lsm *e) {
    if (e->snap_cnt == 0) {
        return e->seq + 1;
    }
    int64_t mn = e->snaps[0];
    for (int i = 1; i < e->snap_cnt; i++) {
        if (e->snaps[i] < mn) {
            mn = e->snaps[i];
        }
    }
    return mn;
}

static int64_t max_rt_seq_for_key(const Lsm *e, int64_t key, int64_t snap_seq) {
    int64_t best = 0;
    for (int i = 0; i < e->rt_cnt; i++) {
        if (e->rt_seq[i] <= snap_seq && key >= e->rt_lo[i] && key < e->rt_hi[i]) {
            if (e->rt_seq[i] > best) {
                best = e->rt_seq[i];
            }
        }
    }
    return best;
}

static int is_masked_by_rt_gc(const Lsm *e, int64_t key, int64_t ver_seq) {
    int vb = snap_bucket(e, ver_seq);
    for (int i = 0; i < e->rt_cnt; i++) {
        if (key >= e->rt_lo[i] && key < e->rt_hi[i] && e->rt_seq[i] > ver_seq) {
            if (snap_bucket(e, e->rt_seq[i]) == vb) {
                return 1;
            }
        }
    }
    return 0;
}

static int alloc_sst(Lsm *e, int lvl, int off, int len) {
    if (e->sst_cnt >= MAX_SST || len <= 0) {
        if (e->sst_cnt >= MAX_SST) {
            e->overflow = 1;
        }
        return -1;
    }
    int sid = e->sst_cnt++;
    e->sst_live[sid] = 1;
    e->sst_lvl[sid] = lvl;
    e->sst_off[sid] = off;
    e->sst_len[sid] = len;
    e->sst_min[sid] = e->pool_k[off];
    e->sst_max[sid] = e->pool_k[off + len - 1];
    memset(e->bloom + (size_t)sid * SST_BLOOM_WORDS, 0, SST_BLOOM_WORDS * sizeof(uint32_t));
    int64_t prev_k = -1;
    for (int i = 0; i < len; i++) {
        int64_t k = e->pool_k[off + i];
        if (i == 0 || k != prev_k) {
            bloom_add(e->bloom, sid, k);
            prev_k = k;
        }
    }
    return sid;
}

static void merge_compact_runs(Lsm *e, const int *runs, int nruns, int dst_lvl, int target_len,
                               int is_bottom) {
    int pos[MAX_MERGE];
    int lim[MAX_MERGE];
    for (int i = 0; i < nruns; i++) {
        pos[i] = e->sst_off[runs[i]];
        lim[i] = pos[i] + e->sst_len[runs[i]];
    }
    int64_t old_snap = oldest_snap_seq(e);
    int cur_off = e->pool_len;
    int cur_len = 0;
    int64_t last_k = -1;
    int last_b = -1;
    int has_last = 0;

    for (;;) {
        int best = -1;
        int64_t bk = 0;
        int64_t bs = 0;
        for (int i = 0; i < nruns; i++) {
            if (pos[i] < lim[i]) {
                int64_t k = e->pool_k[pos[i]];
                int64_t s = e->pool_seq[pos[i]];
                if (best < 0 || entry_lt(k, s, bk, bs)) {
                    best = i;
                    bk = k;
                    bs = s;
                }
            }
        }
        if (best < 0) {
            break;
        }
        int p = pos[best]++;
        int64_t kd = e->pool_kind[p];
        int64_t kv = e->pool_val[p];
        int b = snap_bucket(e, bs);

        int drop = 0;
        if (has_last && bk == last_k && b == last_b) {
            drop = 1;
            e->gc_ver++;
        } else if (kd == KIND_PUT && is_masked_by_rt_gc(e, bk, bs)) {
            drop = 1;
            e->gc_ver++;
        } else if (is_bottom && kd == KIND_DEL && bs <= old_snap) {
            drop = 1;
            e->gc_tomb++;
        }

        if (!drop) {
            if (cur_len >= target_len && (!has_last || bk != last_k)) {
                alloc_sst(e, dst_lvl, cur_off, cur_len);
                cur_off = e->pool_len;
                cur_len = 0;
            }
            if (e->pool_len < POOL_CAP) {
                int wp = e->pool_len++;
                e->pool_k[wp] = bk;
                e->pool_seq[wp] = bs;
                e->pool_kind[wp] = kd;
                e->pool_val[wp] = kv;
                cur_len++;
            } else {
                e->overflow = 1;
            }
        }
        last_k = bk;
        last_b = b;
        has_last = 1;
    }

    if (cur_len > 0) {
        alloc_sst(e, dst_lvl, cur_off, cur_len);
    }
    for (int i = 0; i < nruns; i++) {
        e->sst_live[runs[i]] = 0;
    }
}

static void compact_l0_to_l1(Lsm *e) {
    int runs[MAX_MERGE];
    int nruns = 0;
    int64_t lo = KEY_SPACE;
    int64_t hi = -1;
    for (int s = 0; s < e->sst_cnt; s++) {
        if (e->sst_live[s] && e->sst_lvl[s] == 0 && nruns < MAX_MERGE) {
            runs[nruns++] = s;
            if (e->sst_min[s] < lo) lo = e->sst_min[s];
            if (e->sst_max[s] > hi) hi = e->sst_max[s];
        }
    }
    if (nruns == 0) {
        return;
    }
    for (int s = 0; s < e->sst_cnt; s++) {
        if (e->sst_live[s] && e->sst_lvl[s] == 1 && nruns < MAX_MERGE) {
            if (e->sst_max[s] >= lo && e->sst_min[s] <= hi) {
                runs[nruns++] = s;
            }
        }
    }
    merge_compact_runs(e, runs, nruns, 1, L1_TARGET_LEN, 0);
    e->comp_l01++;
}

static void compact_l1_to_l2(Lsm *e) {
    int pick = -1;
    for (int s = 0; s < e->sst_cnt; s++) {
        if (e->sst_live[s] && e->sst_lvl[s] == 1) {
            if (pick < 0 || e->sst_min[s] < e->sst_min[pick]) {
                pick = s;
            }
        }
    }
    if (pick < 0) {
        return;
    }
    int runs[MAX_MERGE];
    int nruns = 0;
    runs[nruns++] = pick;
    int64_t lo = e->sst_min[pick];
    int64_t hi = e->sst_max[pick];
    for (int s = 0; s < e->sst_cnt; s++) {
        if (e->sst_live[s] && e->sst_lvl[s] == 2 && nruns < MAX_MERGE) {
            if (e->sst_max[s] >= lo && e->sst_min[s] <= hi) {
                runs[nruns++] = s;
            }
        }
    }
    merge_compact_runs(e, runs, nruns, 2, L2_TARGET_LEN, 1);
    e->comp_l12++;
}

static int count_live_level(const Lsm *e, int lvl) {
    int c = 0;
    for (int s = 0; s < e->sst_cnt; s++) {
        if (e->sst_live[s] && e->sst_lvl[s] == lvl) {
            c++;
        }
    }
    return c;
}

static void lsm_flush(Lsm *e) {
    if (e->mem_len == 0) {
        return;
    }
    mem_sort(e);
    int off = e->pool_len;
    int len = e->mem_len;
    if (off + len <= POOL_CAP) {
        for (int i = 0; i < len; i++) {
            e->pool_k[off + i] = e->mem_k[i];
            e->pool_seq[off + i] = e->mem_seq[i];
            e->pool_kind[off + i] = e->mem_kind[i];
            e->pool_val[off + i] = e->mem_val[i];
        }
        e->pool_len += len;
        alloc_sst(e, 0, off, len);
    } else {
        e->overflow = 1;
    }
    e->mem_len = 0;
    e->flushes++;
    if (count_live_level(e, 0) >= L0_TRIGGER) {
        compact_l0_to_l1(e);
    }
    if (count_live_level(e, 1) > L1_MAX_FILES) {
        compact_l1_to_l2(e);
    }
}

static void lsm_write(Lsm *e, int64_t key, int64_t kind, int64_t val) {
    e->seq++;
    int idx = e->mem_len++;
    e->mem_k[idx] = key;
    e->mem_seq[idx] = e->seq;
    e->mem_kind[idx] = kind;
    e->mem_val[idx] = val;
    if (e->mem_len >= MEM_CAP) {
        lsm_flush(e);
    }
}

static void lsm_range_del(Lsm *e, int64_t lo, int64_t hi) {
    e->seq++;
    if (e->rt_cnt < MAX_RT) {
        int idx = e->rt_cnt++;
        e->rt_lo[idx] = lo;
        e->rt_hi[idx] = hi;
        e->rt_seq[idx] = e->seq;
    }
}

static int lower_bound_key(const int64_t *keys, int off, int len, int64_t key) {
    int lo = 0;
    int hi = len;
    while (lo < hi) {
        int mid = lo + (hi - lo) / 2;
        if (keys[off + mid] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return off + lo;
}

static GetRes lsm_get(const Lsm *e, int64_t key, int64_t snap_seq) {
    GetRes r;
    r.found = 0;
    r.val = 0;
    r.probes = 0;
    r.rejects = 0;
    r.fp = 0;
    r.tomb_masked = 0;

    int64_t rt_s = max_rt_seq_for_key(e, key, snap_seq);
    int64_t best_seq = 0;
    int64_t best_kind = 0;
    int64_t best_val = 0;

    /* MemTable is sorted by (key ASC, seq DESC) before query phase */
    int mp = lower_bound_key(e->mem_k, 0, e->mem_len, key);
    while (mp < e->mem_len && e->mem_k[mp] == key) {
        if (e->mem_seq[mp] <= snap_seq) {
            best_seq = e->mem_seq[mp];
            best_kind = e->mem_kind[mp];
            best_val = e->mem_val[mp];
            break;
        }
        mp++;
    }

    /* Probe L0 (newest to oldest), then L1, then L2 */
    for (int lvl = 0; lvl <= 2; lvl++) {
        if (best_seq > 0) {
            break;
        }
        for (int s = e->sst_cnt - 1; s >= 0; s--) {
            if (!e->sst_live[s] || e->sst_lvl[s] != lvl) {
                continue;
            }
            if (key < e->sst_min[s] || key > e->sst_max[s]) {
                continue;
            }
            r.probes++;
            if (!bloom_test(e->bloom, s, key)) {
                r.rejects++;
                continue;
            }
            int off = e->sst_off[s];
            int len = e->sst_len[s];
            int lim = off + len;
            int p = lower_bound_key(e->pool_k, off, len, key);
            if (p >= lim || e->pool_k[p] != key) {
                r.fp++;
                continue;
            }
            while (p < lim && e->pool_k[p] == key) {
                if (e->pool_seq[p] <= snap_seq && e->pool_seq[p] > best_seq) {
                    best_seq = e->pool_seq[p];
                    best_kind = e->pool_kind[p];
                    best_val = e->pool_val[p];
                    break;
                }
                p++;
            }
            if (lvl > 0 && best_seq > 0) {
                break;
            }
        }
    }

    if (best_seq > 0) {
        if (rt_s > best_seq) {
            r.tomb_masked = 1;
        } else if (best_kind == KIND_DEL) {
            r.tomb_masked = 1;
        } else {
            r.found = 1;
            r.val = best_val;
        }
    }
    return r;
}

static ScanRes lsm_scan(const Lsm *e, int64_t lo, int64_t hi, int64_t snap_seq, Hash64 h0) {
    int run_src[MAX_MERGE]; /* -1 = memtable, >= 0 = sst id */
    int run_pos[MAX_MERGE];
    int run_lim[MAX_MERGE];
    int nruns = 0;

    if (e->mem_len > 0) {
        int mp = lower_bound_key(e->mem_k, 0, e->mem_len, lo);
        if (mp < e->mem_len && e->mem_k[mp] < hi) {
            run_src[nruns] = -1;
            run_pos[nruns] = mp;
            run_lim[nruns] = e->mem_len;
            nruns++;
        }
    }
    for (int s = 0; s < e->sst_cnt && nruns < MAX_MERGE; s++) {
        if (!e->sst_live[s]) {
            continue;
        }
        if (e->sst_max[s] < lo || e->sst_min[s] >= hi) {
            continue;
        }
        int off = e->sst_off[s];
        int len = e->sst_len[s];
        int lim = off + len;
        int p = lower_bound_key(e->pool_k, off, len, lo);
        if (p < lim && e->pool_k[p] < hi) {
            run_src[nruns] = s;
            run_pos[nruns] = p;
            run_lim[nruns] = lim;
            nruns++;
        }
    }

    ScanRes r;
    r.cnt = 0;
    r.vsum = 0;
    r.order_ok = 1;
    r.has_first = 0;
    r.first_k = 0;
    r.first_v = 0;
    r.h = h0;

    int64_t seen_k = -1;
    int64_t prev_emit_k = -1;

    for (;;) {
        int best = -1;
        int64_t bk = 0;
        int64_t bs = 0;
        for (int i = 0; i < nruns; i++) {
            int p = run_pos[i];
            if (p < run_lim[i]) {
                int64_t k = (run_src[i] < 0) ? e->mem_k[p] : e->pool_k[p];
                if (k >= hi) {
                    run_pos[i] = run_lim[i];
                    continue;
                }
                int64_t s = (run_src[i] < 0) ? e->mem_seq[p] : e->pool_seq[p];
                if (best < 0 || entry_lt(k, s, bk, bs)) {
                    best = i;
                    bk = k;
                    bs = s;
                }
            }
        }
        if (best < 0) {
            break;
        }
        int p = run_pos[best]++;
        int64_t kd = (run_src[best] < 0) ? e->mem_kind[p] : e->pool_kind[p];
        int64_t kv = (run_src[best] < 0) ? e->mem_val[p] : e->pool_val[p];

        if (bs > snap_seq || bk == seen_k) {
            continue;
        }
        seen_k = bk;
        int64_t rt_s = max_rt_seq_for_key(e, bk, snap_seq);
        if (kd == KIND_PUT && rt_s <= bs) {
            if (r.cnt > 0 && bk <= prev_emit_k) {
                r.order_ok = 0;
            }
            if (!r.has_first) {
                r.has_first = 1;
                r.first_k = bk;
                r.first_v = kv;
            }
            prev_emit_k = bk;
            r.cnt++;
            r.vsum += kv;
            r.h = fnv64_i64(fnv64_i64(r.h, bk), kv);
        }
    }
    return r;
}

static int parse_scale(const char *s) {
    if (!s || !*s) {
        return 1;
    }
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return 1;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 100000) ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int rounds = scale * BASE_ROUNDS;

    Lsm *e = (Lsm *)calloc(1, sizeof(Lsm));
    e->pool_k = (int64_t *)malloc(POOL_CAP * sizeof(int64_t));
    e->pool_seq = (int64_t *)malloc(POOL_CAP * sizeof(int64_t));
    e->pool_kind = (int64_t *)malloc(POOL_CAP * sizeof(int64_t));
    e->pool_val = (int64_t *)malloc(POOL_CAP * sizeof(int64_t));
    e->bloom = (uint32_t *)malloc((size_t)MAX_SST * SST_BLOOM_WORDS * sizeof(uint32_t));

    int64_t tot_flushes = 0;
    int64_t tot_l01 = 0;
    int64_t tot_l12 = 0;
    int64_t tot_gc_ver = 0;
    int64_t tot_gc_tomb = 0;
    int64_t tot_probes = 0;
    int64_t tot_rejects = 0;
    int64_t tot_fp = 0;
    int64_t tot_hits = 0;
    int64_t tot_tomb_masked = 0;
    int64_t tot_scan_keys = 0;
    int64_t tot_lsum = 0;
    int64_t tot_ssum = 0;
    int all_ok = 1;
    Hash64 h = hash64_init();

    for (int r = 0; r < rounds; r++) {
        e->mem_len = 0;
        e->sst_cnt = 0;
        e->pool_len = 0;
        e->rt_cnt = 0;
        e->snap_cnt = 0;
        e->seq = 0;
        e->flushes = 0;
        e->comp_l01 = 0;
        e->comp_l12 = 0;
        e->gc_ver = 0;
        e->gc_tomb = 0;
        e->gc_rt = 0;
        e->overflow = 0;

        int64_t sd = (135792468LL + (int64_t)r * 987654321LL) & 2147483647LL;
        for (int w = 0; w < N_WRITES; w++) {
            sd = lcg_next(sd);
            int64_t op = (sd >> 7) % 100;
            sd = lcg_next(sd);
            int64_t raw = (sd >> 7);
            int64_t key = ((w & 3) == 0) ? (raw % 512) : (raw % KEY_SPACE);
            if (op < 1) {
                int64_t lo = raw % (KEY_SPACE - 64);
                int64_t wid = 8 + ((sd >> 15) & 31);
                lsm_range_del(e, lo, lo + wid);
            } else if (op < 17) {
                lsm_write(e, key, KIND_DEL, 0);
            } else {
                int64_t val = ((key * 31 + w * 17 + r * 13) & 1048575LL) + 1;
                lsm_write(e, key, KIND_PUT, val);
            }
            if (w == 2999 || w == 5999 || w == 8999 || w == 11999) {
                e->snaps[e->snap_cnt++] = e->seq;
            }
        }
        mem_sort(e);

        int64_t r_lsum = 0;
        for (int q = 0; q < N_LOOKUPS; q++) {
            sd = lcg_next(sd);
            int64_t key = ((sd >> 7) % (KEY_SPACE + 1024));
            int64_t snap_s = e->snaps[q & 3];
            GetRes gr = lsm_get(e, key, snap_s);
            tot_probes += gr.probes;
            tot_rejects += gr.rejects;
            tot_fp += gr.fp;
            tot_tomb_masked += gr.tomb_masked;
            if (gr.found) {
                tot_hits++;
                r_lsum += gr.val;
                h = fnv64_i64(h, gr.val);
            }
        }

        int64_t r_ssum = 0;
        for (int s = 0; s < N_SCANS; s++) {
            sd = lcg_next(sd);
            int64_t lo = (sd >> 7) % (KEY_SPACE - 96);
            sd = lcg_next(sd);
            int64_t wid = 20 + ((sd >> 7) & 63);
            int64_t snap_s = e->snaps[s & 3];
            ScanRes sr = lsm_scan(e, lo, lo + wid, snap_s, h);
            h = sr.h;
            tot_scan_keys += sr.cnt;
            r_ssum += sr.vsum;
            if (!sr.order_ok) {
                all_ok = 0;
            }
            if ((s & 15) == 0 && sr.has_first) {
                GetRes chk = lsm_get(e, sr.first_k, snap_s);
                if (!chk.found || chk.val != sr.first_v) {
                    all_ok = 0;
                }
            }
        }

        if (e->overflow) {
            all_ok = 0;
        }
        tot_flushes += e->flushes;
        tot_l01 += e->comp_l01;
        tot_l12 += e->comp_l12;
        tot_gc_ver += e->gc_ver;
        tot_gc_tomb += e->gc_tomb;
        tot_lsum += r_lsum;
        tot_ssum += r_ssum;
        h = fnv64_i64(fnv64_i64(h, r_lsum), r_ssum);
    }

    h = fnv64_i64(fnv64_i64(h, tot_flushes), tot_l01);
    h = fnv64_i64(fnv64_i64(h, tot_l12), tot_gc_ver);
    h = fnv64_i64(fnv64_i64(h, tot_gc_tomb), tot_probes);
    h = fnv64_i64(fnv64_i64(h, tot_rejects), tot_fp);
    h = fnv64_i64(fnv64_i64(h, tot_hits), tot_scan_keys);
    h = fnv64_i64(fnv64_i64(h, tot_lsum), tot_ssum);

    printf(
        "db_lsm_compaction_bloom_mvcc scale=%d rounds=%d writes=%lld lookups=%lld scans=%lld"
        " flushes=%lld comp_l01=%lld comp_l12=%lld gc_ver=%lld gc_tomb=%lld"
        " bloom_probes=%lld bloom_rejects=%lld bloom_fp=%lld pt_hits=%lld"
        " tomb_masked=%lld scan_keys=%lld ok=%d checksum=%08x%08x\n",
        scale,
        rounds,
        (long long)rounds * N_WRITES,
        (long long)rounds * N_LOOKUPS,
        (long long)rounds * N_SCANS,
        (long long)tot_flushes,
        (long long)tot_l01,
        (long long)tot_l12,
        (long long)tot_gc_ver,
        (long long)tot_gc_tomb,
        (long long)tot_probes,
        (long long)tot_rejects,
        (long long)tot_fp,
        (long long)tot_hits,
        (long long)tot_tomb_masked,
        (long long)tot_scan_keys,
        all_ok,
        h.hi,
        h.lo
    );

    free(e->pool_k);
    free(e->pool_seq);
    free(e->pool_kind);
    free(e->pool_val);
    free(e->bloom);
    free(e);
    return all_ok ? 0 : 1;
}
