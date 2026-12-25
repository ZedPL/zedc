/*
 * Deterministic Columnar Vectorized OLAP Engine Benchmark (C99 Reference).
 *
 * Workload: Columnar late-materialization scan with row-group zone-map pruning,
 * 32-way radix-partitioned hash join (orders |><| lineitem), and vectorized
 * open-addressing group-by hash aggregation over synthetic TPC-H-like tables.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    VEC_SIZE = 1024,
    ORD_RG_PER_SCALE = 8,
    LI_RG_PER_SCALE = 32,
    RADIX_PARTS = 32,
    RADIX_MASK = 31,
    CUTOFF_DATE = 1200,
    MAX_QTY = 36,
    MIN_DISC = 2,
    MAX_DISC = 8,
    NUM_GROUPS_CAP = 120,
    AGG_HT_CAP = 256,
    AGG_HT_MASK = 255
};

static const int64_t LCG_A = 1103515245LL;
static const int64_t LCG_C = 12345LL;
static const int64_t LCG_MASK = 2147483647LL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t HASH_RADIX_MULT = 2654435761ULL;
static const uint64_t HASH_SLOT_MULT = 2246822519ULL;

typedef struct {
    int64_t *key;
    int64_t *date;
    int64_t *seg;
    int64_t *prio;
    int64_t *rg_min;
    int64_t *rg_max;
    int64_t n_rows;
    int64_t n_rgs;
} OrdTable;

typedef struct {
    int64_t *key;
    int64_t *ship;
    int64_t *qty;
    int64_t *ext;
    int64_t *disc;
    int64_t *tax;
    int64_t *rf;
    int64_t *ls;
    int64_t *rg_min;
    int64_t *rg_max;
    int64_t n_rows;
    int64_t n_rgs;
} LiTable;

typedef struct {
    int64_t *key;
    int64_t *seg;
    int64_t *prio;
    int64_t len;
    int64_t rg_skip;
    int64_t late_saved;
} SelOrd;

typedef struct {
    int64_t *key;
    int64_t *qty;
    int64_t *rev;
    int64_t *chg;
    int64_t *flags;
    int64_t len;
    int64_t rg_skip;
    int64_t late_saved;
} SelLi;

typedef struct {
    int64_t ht_key[AGG_HT_CAP];
    int64_t ht_gid[AGG_HT_CAP];
    int64_t g_key[NUM_GROUPS_CAP];
    int64_t g_cnt[NUM_GROUPS_CAP];
    int64_t g_qty[NUM_GROUPS_CAP];
    int64_t g_rev[NUM_GROUPS_CAP];
    int64_t g_chg[NUM_GROUPS_CAP];
    int64_t g_min_rev[NUM_GROUPS_CAP];
    int64_t g_max_rev[NUM_GROUPS_CAP];
    int64_t num_groups;
    int64_t join_matches;
    int64_t build_coll;
    int64_t probe_steps;
} AggState;

static inline int64_t lcg_next(int64_t s) {
    return (s * LCG_A + LCG_C) & LCG_MASK;
}

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFU);
        h *= 0x100000001b3ULL;
    }
    return h;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(uv & M32));
    h = fnv_u32(h, (uint32_t)((uv >> 32) & M32));
    return h;
}

static inline int64_t radix_part(int64_t k) {
    uint64_t prod = ((uint64_t)k * HASH_RADIX_MULT) & M32;
    return (int64_t)((prod >> 16) & (uint64_t)RADIX_MASK);
}

static inline int64_t ht_slot(int64_t k, int64_t mask) {
    uint64_t prod = ((uint64_t)k * HASH_SLOT_MULT) & M32;
    return (int64_t)((prod >> 5) & (uint64_t)mask);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') return def_val;
        acc = acc * 10 + (int64_t)(b - '0');
        if (acc > 1000000) return def_val;
    }
    return (acc > 0) ? (int)acc : def_val;
}

static int64_t *alloc_i64(int64_t n) {
    int64_t *p = (int64_t *)calloc((size_t)(n > 0 ? n : 1), sizeof(int64_t));
    if (!p) abort();
    return p;
}

static OrdTable gen_orders(int scale) {
    OrdTable t;
    t.n_rgs = (int64_t)scale * ORD_RG_PER_SCALE;
    t.n_rows = t.n_rgs * VEC_SIZE;
    t.key = alloc_i64(t.n_rows);
    t.date = alloc_i64(t.n_rows);
    t.seg = alloc_i64(t.n_rows);
    t.prio = alloc_i64(t.n_rows);
    t.rg_min = alloc_i64(t.n_rgs);
    t.rg_max = alloc_i64(t.n_rgs);

    int64_t s = 135792469LL;
    for (int64_t rg = 0; rg < t.n_rgs; rg++) {
        int64_t base_date = (rg * 2200LL) / t.n_rgs;
        int64_t rmin = 999999LL;
        int64_t rmax = -1LL;
        int64_t base = rg * VEC_SIZE;
        for (int64_t r = 0; r < VEC_SIZE; r++) {
            int64_t idx = base + r;
            int64_t s1 = lcg_next(s);
            int64_t s2 = lcg_next(s1);
            s = s2;
            int64_t d = base_date + ((s1 >> 4) % 180LL);
            t.key[idx] = idx + 1;
            t.date[idx] = d;
            t.seg[idx] = (s1 >> 16) % 5LL;
            t.prio[idx] = (s2 >> 4) % 4LL;
            if (d < rmin) rmin = d;
            if (d > rmax) rmax = d;
        }
        t.rg_min[rg] = rmin;
        t.rg_max[rg] = rmax;
    }
    return t;
}

static LiTable gen_lineitem(int scale, int64_t ord_rgs) {
    LiTable t;
    t.n_rgs = (int64_t)scale * LI_RG_PER_SCALE;
    t.n_rows = t.n_rgs * VEC_SIZE;
    t.key = alloc_i64(t.n_rows);
    t.ship = alloc_i64(t.n_rows);
    t.qty = alloc_i64(t.n_rows);
    t.ext = alloc_i64(t.n_rows);
    t.disc = alloc_i64(t.n_rows);
    t.tax = alloc_i64(t.n_rows);
    t.rf = alloc_i64(t.n_rows);
    t.ls = alloc_i64(t.n_rows);
    t.rg_min = alloc_i64(t.n_rgs);
    t.rg_max = alloc_i64(t.n_rgs);

    int64_t s = 987654321LL;
    for (int64_t rg = 0; rg < t.n_rgs; rg++) {
        int64_t base_ship = (rg * 2400LL) / t.n_rgs;
        int64_t rmin = 999999LL;
        int64_t rmax = -1LL;
        int64_t base = rg * VEC_SIZE;
        for (int64_t r = 0; r < VEC_SIZE; r++) {
            int64_t idx = base + r;
            int64_t s1 = lcg_next(s);
            int64_t s2 = lcg_next(s1);
            int64_t s3 = lcg_next(s2);
            s = s3;
            int64_t sd = base_ship + ((s1 >> 4) % 160LL);
            int64_t est = sd - (1LL + ((s1 >> 12) % 450LL));
            if (est < 0) est = 0;
            if (est > 2199) est = 2199;
            int64_t erg = (est * ord_rgs) / 2200LL;
            if (erg >= ord_rgs) erg = ord_rgs - 1;
            int64_t ok = erg * VEC_SIZE + ((s2 >> 4) % VEC_SIZE) + 1;
            int64_t q = 1LL + ((s2 >> 16) % 50LL);
            int64_t up = 100LL + ((s3 >> 4) % 2400LL);
            t.key[idx] = ok;
            t.ship[idx] = sd;
            t.qty[idx] = q;
            t.ext[idx] = q * up;
            t.disc[idx] = (s3 >> 16) % 11LL;
            t.tax[idx] = (s3 >> 20) % 9LL;
            t.rf[idx] = (s1 >> 20) % 3LL;
            t.ls[idx] = (s2 >> 24) % 2LL;
            if (sd < rmin) rmin = sd;
            if (sd > rmax) rmax = sd;
        }
        t.rg_min[rg] = rmin;
        t.rg_max[rg] = rmax;
    }
    return t;
}

static SelOrd scan_orders(const OrdTable *t) {
    SelOrd out;
    out.key = alloc_i64(t->n_rows);
    out.seg = alloc_i64(t->n_rows);
    out.prio = alloc_i64(t->n_rows);
    out.len = 0;
    out.rg_skip = 0;
    out.late_saved = 0;

    int64_t sel[VEC_SIZE];
    for (int64_t rg = 0; rg < t->n_rgs; rg++) {
        if (t->rg_min[rg] >= CUTOFF_DATE) {
            out.rg_skip++;
            continue;
        }
        int64_t base = rg * VEC_SIZE;
        int64_t c1 = 0;
        for (int64_t r = 0; r < VEC_SIZE; r++) {
            if (t->date[base + r] < CUTOFF_DATE) {
                sel[c1++] = r;
            }
        }
        out.late_saved += VEC_SIZE - c1;
        int64_t c2 = 0;
        for (int64_t k = 0; k < c1; k++) {
            int64_t r = sel[k];
            int64_t sg = t->seg[base + r];
            if (sg >= 1 && sg <= 3) {
                sel[c2++] = r;
            }
        }
        for (int64_t k = 0; k < c2; k++) {
            int64_t idx = base + sel[k];
            out.key[out.len] = t->key[idx];
            out.seg[out.len] = t->seg[idx];
            out.prio[out.len] = t->prio[idx];
            out.len++;
        }
    }
    return out;
}

static SelLi scan_lineitem(const LiTable *t) {
    SelLi out;
    out.key = alloc_i64(t->n_rows);
    out.qty = alloc_i64(t->n_rows);
    out.rev = alloc_i64(t->n_rows);
    out.chg = alloc_i64(t->n_rows);
    out.flags = alloc_i64(t->n_rows);
    out.len = 0;
    out.rg_skip = 0;
    out.late_saved = 0;

    int64_t sel[VEC_SIZE];
    for (int64_t rg = 0; rg < t->n_rgs; rg++) {
        if (t->rg_max[rg] <= CUTOFF_DATE) {
            out.rg_skip++;
            continue;
        }
        int64_t base = rg * VEC_SIZE;
        int64_t c1 = 0;
        for (int64_t r = 0; r < VEC_SIZE; r++) {
            if (t->ship[base + r] > CUTOFF_DATE) {
                sel[c1++] = r;
            }
        }
        int64_t c2 = 0;
        for (int64_t k = 0; k < c1; k++) {
            int64_t r = sel[k];
            if (t->qty[base + r] <= MAX_QTY) {
                sel[c2++] = r;
            }
        }
        int64_t c3 = 0;
        for (int64_t k = 0; k < c2; k++) {
            int64_t r = sel[k];
            int64_t d = t->disc[base + r];
            if (d >= MIN_DISC && d <= MAX_DISC) {
                sel[c3++] = r;
            }
        }
        out.late_saved += (VEC_SIZE - c1) + (VEC_SIZE - c2);
        for (int64_t k = 0; k < c3; k++) {
            int64_t idx = base + sel[k];
            int64_t rev = t->ext[idx] * (100LL - t->disc[idx]);
            int64_t chg = (rev * (100LL + t->tax[idx])) / 100LL;
            out.key[out.len] = t->key[idx];
            out.qty[out.len] = t->qty[idx];
            out.rev[out.len] = rev;
            out.chg[out.len] = chg;
            out.flags[out.len] = t->rf[idx] * 2LL + t->ls[idx];
            out.len++;
        }
    }
    return out;
}

static void prefix_sum(const int64_t *cnt, int64_t *off) {
    int64_t acc = 0;
    for (int p = 0; p < RADIX_PARTS; p++) {
        off[p] = acc;
        acc += cnt[p];
    }
    off[RADIX_PARTS] = acc;
}

static void radix_part_orders(
    const SelOrd *src,
    int64_t *off,
    int64_t *p_key,
    int64_t *p_seg,
    int64_t *p_prio
) {
    int64_t cnt[RADIX_PARTS] = {0};
    for (int64_t i = 0; i < src->len; i++) {
        cnt[radix_part(src->key[i])]++;
    }
    prefix_sum(cnt, off);
    int64_t cur[RADIX_PARTS];
    memcpy(cur, off, sizeof(cur));
    for (int64_t i = 0; i < src->len; i++) {
        int64_t p = radix_part(src->key[i]);
        int64_t pos = cur[p]++;
        p_key[pos] = src->key[i];
        p_seg[pos] = src->seg[i];
        p_prio[pos] = src->prio[i];
    }
}

static void radix_part_lineitem(
    const SelLi *src,
    int64_t *off,
    int64_t *p_key,
    int64_t *p_qty,
    int64_t *p_rev,
    int64_t *p_chg,
    int64_t *p_flags
) {
    int64_t cnt[RADIX_PARTS] = {0};
    for (int64_t i = 0; i < src->len; i++) {
        cnt[radix_part(src->key[i])]++;
    }
    prefix_sum(cnt, off);
    int64_t cur[RADIX_PARTS];
    memcpy(cur, off, sizeof(cur));
    for (int64_t i = 0; i < src->len; i++) {
        int64_t p = radix_part(src->key[i]);
        int64_t pos = cur[p]++;
        p_key[pos] = src->key[i];
        p_qty[pos] = src->qty[i];
        p_rev[pos] = src->rev[i];
        p_chg[pos] = src->chg[i];
        p_flags[pos] = src->flags[i];
    }
}

static void agg_update(AggState *st, int64_t gkey, int64_t qty, int64_t rev, int64_t chg) {
    int64_t slot = (gkey * 73LL + 19LL) & AGG_HT_MASK;
    while (st->ht_key[slot] != -1 && st->ht_key[slot] != gkey) {
        slot = (slot + 1) & AGG_HT_MASK;
    }
    if (st->ht_key[slot] == -1) {
        int64_t gid = st->num_groups++;
        st->ht_key[slot] = gkey;
        st->ht_gid[slot] = gid;
        st->g_key[gid] = gkey;
        st->g_cnt[gid] = 1;
        st->g_qty[gid] = qty;
        st->g_rev[gid] = rev;
        st->g_chg[gid] = chg;
        st->g_min_rev[gid] = rev;
        st->g_max_rev[gid] = rev;
    } else {
        int64_t gid = st->ht_gid[slot];
        st->g_cnt[gid] += 1;
        st->g_qty[gid] += qty;
        st->g_rev[gid] += rev;
        st->g_chg[gid] += chg;
        if (rev < st->g_min_rev[gid]) st->g_min_rev[gid] = rev;
        if (rev > st->g_max_rev[gid]) st->g_max_rev[gid] = rev;
    }
}

static void join_partition(
    AggState *st,
    const int64_t *po_key,
    const int64_t *po_seg,
    const int64_t *po_prio,
    int64_t b_beg,
    int64_t b_end,
    const int64_t *pl_key,
    const int64_t *pl_qty,
    const int64_t *pl_rev,
    const int64_t *pl_chg,
    const int64_t *pl_flags,
    int64_t p_beg,
    int64_t p_end
) {
    int64_t b_len = b_end - b_beg;
    int64_t p_len = p_end - p_beg;
    if (b_len <= 0 || p_len <= 0) return;

    int64_t cap = 16;
    while (cap < b_len * 2) cap <<= 1;
    int64_t mask = cap - 1;
    int64_t *hk = alloc_i64(cap);
    int64_t *hv = alloc_i64(cap);

    for (int64_t i = b_beg; i < b_end; i++) {
        int64_t k = po_key[i];
        int64_t slot = ht_slot(k, mask);
        while (hk[slot] != 0) {
            st->build_coll++;
            slot = (slot + 1) & mask;
        }
        hk[slot] = k;
        hv[slot] = po_seg[i] * 4LL + po_prio[i];
    }

    for (int64_t j = p_beg; j < p_end; j++) {
        int64_t k = pl_key[j];
        int64_t slot = ht_slot(k, mask);
        int64_t steps = 1;
        while (hk[slot] != 0 && hk[slot] != k) {
            steps++;
            slot = (slot + 1) & mask;
        }
        st->probe_steps += steps;
        if (hk[slot] == k) {
            st->join_matches++;
            int64_t gkey = hv[slot] * 6LL + pl_flags[j];
            agg_update(st, gkey, pl_qty[j], pl_rev[j], pl_chg[j]);
        }
    }

    free(hk);
    free(hv);
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    OrdTable ord = gen_orders(scale);
    LiTable li = gen_lineitem(scale, ord.n_rgs);

    SelOrd so = scan_orders(&ord);
    SelLi sl = scan_lineitem(&li);

    int64_t ord_off[RADIX_PARTS + 1];
    int64_t li_off[RADIX_PARTS + 1];
    int64_t *po_key = alloc_i64(so.len);
    int64_t *po_seg = alloc_i64(so.len);
    int64_t *po_prio = alloc_i64(so.len);
    int64_t *pl_key = alloc_i64(sl.len);
    int64_t *pl_qty = alloc_i64(sl.len);
    int64_t *pl_rev = alloc_i64(sl.len);
    int64_t *pl_chg = alloc_i64(sl.len);
    int64_t *pl_flags = alloc_i64(sl.len);

    radix_part_orders(&so, ord_off, po_key, po_seg, po_prio);
    radix_part_lineitem(&sl, li_off, pl_key, pl_qty, pl_rev, pl_chg, pl_flags);

    AggState *st = (AggState *)calloc(1, sizeof(AggState));
    if (!st) abort();
    for (int i = 0; i < AGG_HT_CAP; i++) st->ht_key[i] = -1;

    for (int p = 0; p < RADIX_PARTS; p++) {
        join_partition(
            st,
            po_key, po_seg, po_prio, ord_off[p], ord_off[p + 1],
            pl_key, pl_qty, pl_rev, pl_chg, pl_flags, li_off[p], li_off[p + 1]
        );
    }

    uint64_t h = 0xcbf29ce484222325ULL;
    h = fnv_i64(h, so.rg_skip);
    h = fnv_i64(h, sl.rg_skip);
    h = fnv_i64(h, so.len);
    h = fnv_i64(h, sl.len);
    h = fnv_i64(h, so.late_saved + sl.late_saved);
    h = fnv_i64(h, st->join_matches);
    h = fnv_i64(h, st->build_coll);
    h = fnv_i64(h, st->probe_steps);
    h = fnv_i64(h, st->num_groups);

    int64_t total_qty = 0;
    int64_t total_rev = 0;
    int64_t total_chg = 0;
    int64_t max_group_rev = 0;
    for (int64_t gk = 0; gk < NUM_GROUPS_CAP; gk++) {
        int64_t slot = (gk * 73LL + 19LL) & AGG_HT_MASK;
        while (st->ht_key[slot] != -1 && st->ht_key[slot] != gk) {
            slot = (slot + 1) & AGG_HT_MASK;
        }
        if (st->ht_key[slot] == gk) {
            int64_t gid = st->ht_gid[slot];
            total_qty += st->g_qty[gid];
            total_rev += st->g_rev[gid];
            total_chg += st->g_chg[gid];
            if (st->g_rev[gid] > max_group_rev) max_group_rev = st->g_rev[gid];
            h = fnv_i64(h, gk);
            h = fnv_i64(h, st->g_cnt[gid]);
            h = fnv_i64(h, st->g_qty[gid]);
            h = fnv_i64(h, st->g_rev[gid]);
            h = fnv_i64(h, st->g_chg[gid]);
            h = fnv_i64(h, st->g_min_rev[gid]);
            h = fnv_i64(h, st->g_max_rev[gid]);
        }
    }

    printf("db_columnar_vectorized scale=%d orders=%lld lineitem=%lld vec_size=%d radix_parts=%d\n",
           scale, (long long)ord.n_rows, (long long)li.n_rows, VEC_SIZE, RADIX_PARTS);
    printf("scan ord_rg_skip=%lld li_rg_skip=%lld ord_sel=%lld li_sel=%lld late_mat_saved=%lld\n",
           (long long)so.rg_skip, (long long)sl.rg_skip, (long long)so.len,
           (long long)sl.len, (long long)(so.late_saved + sl.late_saved));
    printf("join matches=%lld build_coll=%lld probe_steps=%lld groups=%lld\n",
           (long long)st->join_matches, (long long)st->build_coll,
           (long long)st->probe_steps, (long long)st->num_groups);
    printf("agg total_qty=%lld total_rev=%lld total_chg=%lld max_group_rev=%lld fnv64=%016llx\n",
           (long long)total_qty, (long long)total_rev, (long long)total_chg,
           (long long)max_group_rev, (unsigned long long)h);

    free(st);
    free(po_key); free(po_seg); free(po_prio);
    free(pl_key); free(pl_qty); free(pl_rev); free(pl_chg); free(pl_flags);
    free(so.key); free(so.seg); free(so.prio);
    free(sl.key); free(sl.qty); free(sl.rev); free(sl.chg); free(sl.flags);
    free(ord.key); free(ord.date); free(ord.seg); free(ord.prio); free(ord.rg_min); free(ord.rg_max);
    free(li.key); free(li.ship); free(li.qty); free(li.ext); free(li.disc);
    free(li.tax); free(li.rf); free(li.ls); free(li.rg_min); free(li.rg_max);
    return 0;
}
