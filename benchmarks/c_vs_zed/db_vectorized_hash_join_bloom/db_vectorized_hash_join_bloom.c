/*
 * Deterministic Columnar OLAP Vectorized Hash Join with Cache-Line-Blocked
 * Bloom Filter Pushdown, Late Materialization, and Multi-Key Grouped Aggregation.
 *
 * Pure C99 reference implementation (bit-exact with db_vectorized_hash_join_bloom.zed).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define DIM_ROWS          65536
#define JHT_CAP           131072
#define JHT_MASK          131071
#define BLOOM_BLOCKS      4096
#define BLOOM_MASK        4095
#define BLOOM_WORDS       8192
#define VEC_SIZE          2048
#define BATCHES_PER_SCALE 1024
#define GHT_CAP           4096
#define GHT_MASK          4095
#define MAX_GKEYS         2048
#define M31               2147483647LL
#define M32               4294967295LL
#define INF_MIN           9000000000000LL

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t day_lo;
    int64_t day_hi;
    int64_t reg_mask;
    int64_t seg_mask;
    int64_t tier_mask;
    int64_t active_req;
    int64_t having_cnt;
    int64_t having_rev;
} QuerySpec;

typedef struct {
    int64_t built;
    int64_t bprobes;
    int64_t scanned;
    int64_t sel1;
    int64_t bpass;
    int64_t brej;
    int64_t match;
    int64_t bfp;
    int64_t psteps;
    int64_t lsaved;
    int64_t groups;
    int64_t qual;
    int64_t tot_qty;
    int64_t tot_rev;
    int64_t tot_prof;
    int64_t top_key;
    int64_t top_rev;
    Hash64 digest;
} QueryOut;

static inline int64_t mix31(int64_t x) {
    int64_t a = ((x ^ (x >> 7)) * 668265263LL) & M31;
    int64_t b = ((a ^ (a >> 13)) * 374761393LL) & M31;
    return b ^ (b >> 16);
}

static inline int64_t mix31_2(int64_t x) {
    int64_t a = (((x ^ 0x5A3C6E91LL) ^ (x >> 9)) * 224682251LL) & M31;
    int64_t b = ((a ^ (a >> 11)) * 326648991LL) & M31;
    return b ^ (b >> 15);
}

static inline int64_t key_salt(int64_t h) {
    return 1LL + ((h >> 23) & 254LL);
}

static Hash64 fnv64_init(void) {
    Hash64 h;
    h.hi = 3421674724LL;
    h.lo = 2216829733LL;
    return h;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        int64_t byte_v = (int64_t)((uv >> (k * 8)) & 255ULL);
        int64_t x = lo ^ byte_v;
        int64_t p = x * 435LL;
        int64_t nhi = (hi * 435LL + (p >> 32) + (x & 16777215LL) * 256LL) & M32;
        hi = nhi;
        lo = p & M32;
    }
    h.hi = hi;
    h.lo = lo;
    return h;
}

static void fnv64_hex(Hash64 h, char out[17]) {
    static const char hex[] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        int64_t part = (i < 8) ? h.hi : h.lo;
        int shift = (7 - (i & 7)) * 4;
        out[i] = hex[(part >> shift) & 15LL];
    }
    out[16] = '\0';
}

static inline void bloom_insert(int64_t *bloom, int64_t key) {
    int64_t h1 = mix31(key);
    int64_t h2 = mix31_2(key);
    int64_t base = (h1 & BLOOM_MASK) << 1;
    int64_t b0 = (h1 >> 12) & 31LL;
    int64_t b1 = (h1 >> 17) & 31LL;
    int64_t b2 = (h2 >> 6) & 31LL;
    int64_t b3 = (h2 >> 14) & 31LL;
    bloom[base] |= (1LL << b0) | (1LL << b1);
    bloom[base + 1] |= (1LL << b2) | (1LL << b3);
}

static inline int bloom_test(const int64_t *bloom, int64_t key) {
    int64_t h1 = mix31(key);
    int64_t h2 = mix31_2(key);
    int64_t base = (h1 & BLOOM_MASK) << 1;
    int64_t m0 = (1LL << ((h1 >> 12) & 31LL)) | (1LL << ((h1 >> 17) & 31LL));
    int64_t m1 = (1LL << ((h2 >> 6) & 31LL)) | (1LL << ((h2 >> 14) & 31LL));
    return ((bloom[base] & m0) == m0) && ((bloom[base + 1] & m1) == m1);
}

static void init_dim_table(
    int64_t *d_reg, int64_t *d_seg, int64_t *d_tier,
    int64_t *d_act, int64_t *d_disc
) {
    for (int64_t i = 0; i < DIM_ROWS; i++) {
        int64_t h1 = mix31(i + 104729LL);
        int64_t h2 = mix31_2(i + 31337LL);
        d_reg[i] = h1 & 7LL;
        d_seg[i] = (h1 >> 3) & 3LL;
        d_tier[i] = (h1 >> 5) & 7LL;
        d_act[i] = ((h1 >> 8) & 3LL) != 0LL ? 1LL : 0LL;
        d_disc[i] = (h2 % 25LL) * 100LL;
    }
}

static void build_join_ht_and_bloom(
    const QuerySpec *q,
    const int64_t *d_reg, const int64_t *d_seg,
    const int64_t *d_tier, const int64_t *d_act,
    int64_t *jht_key, int64_t *jht_salt, int64_t *jht_row,
    int64_t *bloom,
    int64_t *out_built, int64_t *out_bprobes
) {
    for (int64_t i = 0; i < JHT_CAP; i++) {
        jht_key[i] = 0;
        jht_salt[i] = 0;
        jht_row[i] = -1;
    }
    for (int64_t i = 0; i < BLOOM_WORDS; i++) {
        bloom[i] = 0;
    }
    int64_t built = 0;
    int64_t bprobes = 0;
    for (int64_t i = 0; i < DIM_ROWS; i++) {
        if (((q->reg_mask >> d_reg[i]) & 1LL) == 0LL) continue;
        if (((q->seg_mask >> d_seg[i]) & 1LL) == 0LL) continue;
        if (((q->tier_mask >> d_tier[i]) & 1LL) == 0LL) continue;
        if (q->active_req != 0LL && d_act[i] == 0LL) continue;

        int64_t pk = i + 1LL;
        int64_t h = mix31(pk);
        int64_t salt = key_salt(h);
        int64_t slot = h & JHT_MASK;
        while (jht_key[slot] != 0LL) {
            slot = (slot + 1LL) & JHT_MASK;
            bprobes++;
        }
        bprobes++;
        jht_key[slot] = pk;
        jht_salt[slot] = salt;
        jht_row[slot] = i;
        bloom_insert(bloom, pk);
        built++;
    }
    *out_built = built;
    *out_bprobes = bprobes;
}

static inline void fact_key_day(
    int64_t qid, int64_t batch, int64_t lane,
    int64_t *out_day, int64_t *out_fk
) {
    int64_t row_id = (batch * VEC_SIZE + lane) + qid * 16777216LL;
    int64_t h1 = mix31(row_id + 982451653LL);
    int64_t h2 = mix31_2(row_id + 1299709LL);
    *out_day = h1 % 365LL;
    /* Skewed foreign key: 25% hot range (1..4096), 75% full range (1..65536). */
    int64_t fk = ((h2 & 3LL) == 0LL) ? (1LL + ((h2 >> 2) & 4095LL))
                                     : (1LL + ((h2 >> 2) & 65535LL));
    *out_fk = fk;
}

static inline void fact_late_payload(
    int64_t qid, int64_t batch, int64_t lane,
    int64_t *out_chan, int64_t *out_qty,
    int64_t *out_price, int64_t *out_cost
) {
    int64_t row_id = (batch * VEC_SIZE + lane) + qid * 16777216LL;
    int64_t h3 = mix31(row_id + 424242421LL);
    int64_t h4 = mix31_2(row_id + 777777773LL);
    *out_chan = h3 & 7LL;
    *out_qty = 1LL + ((h3 >> 3) % 20LL);
    int64_t price = 500LL + ((h4 & 4095LL) * 5LL);
    int64_t margin_bps = 2500LL + ((h4 >> 12) % 3500LL);
    *out_price = price;
    *out_cost = (price * (10000LL - margin_bps)) / 10000LL;
}

static QueryOut run_query(
    int64_t qid, const QuerySpec *q, int64_t batches,
    const int64_t *d_reg, const int64_t *d_seg,
    const int64_t *d_tier, const int64_t *d_act, const int64_t *d_disc,
    int64_t *jht_key, int64_t *jht_salt, int64_t *jht_row,
    int64_t *bloom,
    int64_t *f_day, int64_t *f_fk,
    int64_t *sel1, int64_t *sel2, int64_t *m_fidx, int64_t *m_drow,
    int64_t *g_key, int64_t *g_cnt, int64_t *g_qty,
    int64_t *g_rev, int64_t *g_prof, int64_t *g_min, int64_t *g_max
) {
    QueryOut out = {0};
    out.top_key = -1;
    out.top_rev = -1;

    build_join_ht_and_bloom(
        q, d_reg, d_seg, d_tier, d_act,
        jht_key, jht_salt, jht_row, bloom,
        &out.built, &out.bprobes
    );

    for (int64_t i = 0; i < GHT_CAP; i++) {
        g_key[i] = -1;
        g_cnt[i] = 0;
        g_qty[i] = 0;
        g_rev[i] = 0;
        g_prof[i] = 0;
        g_min[i] = INF_MIN;
        g_max[i] = -INF_MIN;
    }

    int64_t groups = 0;

    for (int64_t b = 0; b < batches; b++) {
        /* Stage 1: Vectorized fact scan (day, fk) + date filter -> sel1 */
        int64_t n1 = 0;
        for (int64_t i = 0; i < VEC_SIZE; i++) {
            int64_t day = 0, fk = 0;
            fact_key_day(qid, b, i, &day, &fk);
            f_day[i] = day;
            f_fk[i] = fk;
            if (day >= q->day_lo && day <= q->day_hi) {
                sel1[n1++] = i;
            }
        }
        out.scanned += VEC_SIZE;
        out.sel1 += n1;

        /* Stage 2: Vectorized blocked Bloom filter pushdown -> sel2 */
        int64_t n2 = 0;
        for (int64_t j = 0; j < n1; j++) {
            int64_t idx = sel1[j];
            if (bloom_test(bloom, f_fk[idx])) {
                sel2[n2++] = idx;
            }
        }
        out.bpass += n2;
        out.brej += (n1 - n2);

        /* Stage 3: Vectorized salt-tagged hash join probe -> (m_fidx, m_drow) */
        int64_t nm = 0;
        for (int64_t j = 0; j < n2; j++) {
            int64_t idx = sel2[j];
            int64_t fk = f_fk[idx];
            int64_t h = mix31(fk);
            int64_t salt = key_salt(h);
            int64_t slot = h & JHT_MASK;
            int64_t found_row = -1;
            for (;;) {
                out.psteps++;
                int64_t k = jht_key[slot];
                if (k == 0LL) {
                    break;
                }
                if (jht_salt[slot] == salt && k == fk) {
                    found_row = jht_row[slot];
                    break;
                }
                slot = (slot + 1LL) & JHT_MASK;
            }
            if (found_row >= 0LL) {
                m_fidx[nm] = idx;
                m_drow[nm] = found_row;
                nm++;
            } else {
                out.bfp++;
            }
        }
        out.match += nm;
        out.lsaved += (VEC_SIZE - nm);

        /* Stage 4 & 5: Late materialization + multi-key grouped aggregation */
        for (int64_t j = 0; j < nm; j++) {
            int64_t idx = m_fidx[j];
            int64_t drow = m_drow[j];
            int64_t chan = 0, qty = 0, price = 0, cost = 0;
            fact_late_payload(qid, b, idx, &chan, &qty, &price, &cost);

            int64_t gross = qty * price;
            int64_t net_rev = (gross * (10000LL - d_disc[drow])) / 10000LL;
            int64_t prof = net_rev - qty * cost;
            int64_t dim_grp = ((d_reg[drow] * 4LL + d_seg[drow]) * 8LL) + d_tier[drow];
            int64_t gkey = dim_grp * 8LL + chan;

            int64_t gslot = mix31(gkey + 17LL) & GHT_MASK;
            for (;;) {
                int64_t ck = g_key[gslot];
                if (ck == -1LL) {
                    g_key[gslot] = gkey;
                    g_cnt[gslot] = 1LL;
                    g_qty[gslot] = qty;
                    g_rev[gslot] = net_rev;
                    g_prof[gslot] = prof;
                    g_min[gslot] = net_rev;
                    g_max[gslot] = net_rev;
                    groups++;
                    break;
                }
                if (ck == gkey) {
                    g_cnt[gslot] += 1LL;
                    g_qty[gslot] += qty;
                    g_rev[gslot] += net_rev;
                    g_prof[gslot] += prof;
                    if (net_rev < g_min[gslot]) g_min[gslot] = net_rev;
                    if (net_rev > g_max[gslot]) g_max[gslot] = net_rev;
                    break;
                }
                gslot = (gslot + 1LL) & GHT_MASK;
            }
        }
    }

    out.groups = groups;
    Hash64 h = fnv64_init();
    for (int64_t gk = 0; gk < MAX_GKEYS; gk++) {
        int64_t gslot = mix31(gk + 17LL) & GHT_MASK;
        int64_t found = -1;
        for (;;) {
            int64_t ck = g_key[gslot];
            if (ck == -1LL) break;
            if (ck == gk) {
                found = gslot;
                break;
            }
            gslot = (gslot + 1LL) & GHT_MASK;
        }
        if (found < 0LL) continue;
        int64_t cnt = g_cnt[found];
        int64_t rev = g_rev[found];
        if (cnt >= q->having_cnt && rev >= q->having_rev) {
            int64_t qty = g_qty[found];
            int64_t prof = g_prof[found];
            out.qual++;
            out.tot_qty += qty;
            out.tot_rev += rev;
            out.tot_prof += prof;
            if (rev > out.top_rev || (rev == out.top_rev && gk < out.top_key)) {
                out.top_rev = rev;
                out.top_key = gk;
            }
            h = fnv64_i64(h, gk);
            h = fnv64_i64(h, cnt);
            h = fnv64_i64(h, qty);
            h = fnv64_i64(h, rev);
            h = fnv64_i64(h, prof);
            h = fnv64_i64(h, g_min[found]);
            h = fnv64_i64(h, g_max[found]);
        }
    }
    out.digest = h;
    return out;
}

static int64_t parse_pos_int(const char *s, int64_t defv) {
    if (!s || !*s) return defv;
    int64_t v = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return defv;
        v = v * 10LL + (int64_t)(*p - '0');
        if (v > 1000000LL) return 1000000LL;
    }
    return v > 0LL ? v : defv;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1LL) : 1LL;
    int64_t batches = BATCHES_PER_SCALE * scale;
    int64_t fact_rows = batches * VEC_SIZE;

    int64_t *d_reg = (int64_t *)malloc((size_t)DIM_ROWS * sizeof(int64_t));
    int64_t *d_seg = (int64_t *)malloc((size_t)DIM_ROWS * sizeof(int64_t));
    int64_t *d_tier = (int64_t *)malloc((size_t)DIM_ROWS * sizeof(int64_t));
    int64_t *d_act = (int64_t *)malloc((size_t)DIM_ROWS * sizeof(int64_t));
    int64_t *d_disc = (int64_t *)malloc((size_t)DIM_ROWS * sizeof(int64_t));
    int64_t *jht_key = (int64_t *)malloc((size_t)JHT_CAP * sizeof(int64_t));
    int64_t *jht_salt = (int64_t *)malloc((size_t)JHT_CAP * sizeof(int64_t));
    int64_t *jht_row = (int64_t *)malloc((size_t)JHT_CAP * sizeof(int64_t));
    int64_t *bloom = (int64_t *)malloc((size_t)BLOOM_WORDS * sizeof(int64_t));
    int64_t *f_day = (int64_t *)malloc((size_t)VEC_SIZE * sizeof(int64_t));
    int64_t *f_fk = (int64_t *)malloc((size_t)VEC_SIZE * sizeof(int64_t));
    int64_t *sel1 = (int64_t *)malloc((size_t)VEC_SIZE * sizeof(int64_t));
    int64_t *sel2 = (int64_t *)malloc((size_t)VEC_SIZE * sizeof(int64_t));
    int64_t *m_fidx = (int64_t *)malloc((size_t)VEC_SIZE * sizeof(int64_t));
    int64_t *m_drow = (int64_t *)malloc((size_t)VEC_SIZE * sizeof(int64_t));
    int64_t *g_key = (int64_t *)malloc((size_t)GHT_CAP * sizeof(int64_t));
    int64_t *g_cnt = (int64_t *)malloc((size_t)GHT_CAP * sizeof(int64_t));
    int64_t *g_qty = (int64_t *)malloc((size_t)GHT_CAP * sizeof(int64_t));
    int64_t *g_rev = (int64_t *)malloc((size_t)GHT_CAP * sizeof(int64_t));
    int64_t *g_prof = (int64_t *)malloc((size_t)GHT_CAP * sizeof(int64_t));
    int64_t *g_min = (int64_t *)malloc((size_t)GHT_CAP * sizeof(int64_t));
    int64_t *g_max = (int64_t *)malloc((size_t)GHT_CAP * sizeof(int64_t));

    init_dim_table(d_reg, d_seg, d_tier, d_act, d_disc);

    QuerySpec specs[3] = {
        /* Q0: Highly selective dimension (active, 3 regions, 2 segs, 6 tiers), H1 */
        { 30, 180, 0x15, 0x05, 0x77, 1, 20, 500000 },
        /* Q1: Moderate selectivity (active, 4 regions, 2 segs, 8 tiers), Q2-Q3 */
        { 90, 270, 0x33, 0x0A, 0xFF, 1, 15, 400000 },
        /* Q2: Broad join (all active/inactive, 4 regions, 4 segs, 8 tiers), full yr */
        { 15, 314, 0xAA, 0x0F, 0xFF, 0, 10, 250000 }
    };

    printf(
        "db_vectorized_hash_join_bloom scale=%lld dim_rows=%d batches=%lld fact_rows=%lld vec=%d\n",
        (long long)scale, DIM_ROWS, (long long)batches, (long long)fact_rows, VEC_SIZE
    );

    int64_t sum_built = 0, sum_bprobes = 0, sum_scanned = 0, sum_sel1 = 0;
    int64_t sum_bpass = 0, sum_brej = 0, sum_match = 0, sum_bfp = 0;
    int64_t sum_psteps = 0, sum_lsaved = 0, sum_groups = 0, sum_qual = 0;
    int64_t sum_qty = 0, sum_rev = 0, sum_prof = 0;
    Hash64 grand = fnv64_init();

    for (int64_t qi = 0; qi < 3; qi++) {
        QueryOut r = run_query(
            qi, &specs[qi], batches,
            d_reg, d_seg, d_tier, d_act, d_disc,
            jht_key, jht_salt, jht_row, bloom,
            f_day, f_fk, sel1, sel2, m_fidx, m_drow,
            g_key, g_cnt, g_qty, g_rev, g_prof, g_min, g_max
        );
        char hex[17];
        fnv64_hex(r.digest, hex);
        printf(
            "q%lld built=%lld bprobes=%lld scanned=%lld sel1=%lld bpass=%lld brej=%lld"
            " match=%lld bfp=%lld psteps=%lld lsaved=%lld groups=%lld qual=%lld"
            " top_key=%lld top_rev=%lld fnv64=%s\n",
            (long long)qi, (long long)r.built, (long long)r.bprobes, (long long)r.scanned,
            (long long)r.sel1, (long long)r.bpass, (long long)r.brej, (long long)r.match,
            (long long)r.bfp, (long long)r.psteps, (long long)r.lsaved, (long long)r.groups,
            (long long)r.qual, (long long)r.top_key, (long long)r.top_rev, hex
        );
        sum_built += r.built;
        sum_bprobes += r.bprobes;
        sum_scanned += r.scanned;
        sum_sel1 += r.sel1;
        sum_bpass += r.bpass;
        sum_brej += r.brej;
        sum_match += r.match;
        sum_bfp += r.bfp;
        sum_psteps += r.psteps;
        sum_lsaved += r.lsaved;
        sum_groups += r.groups;
        sum_qual += r.qual;
        sum_qty += r.tot_qty;
        sum_rev += r.tot_rev;
        sum_prof += r.tot_prof;
        grand = fnv64_i64(grand, r.digest.hi);
        grand = fnv64_i64(grand, r.digest.lo);
        grand = fnv64_i64(grand, r.match);
        grand = fnv64_i64(grand, r.bfp);
        grand = fnv64_i64(grand, r.psteps);
    }

    char ghex[17];
    fnv64_hex(grand, ghex);
    printf(
        "total built=%lld bprobes=%lld scanned=%lld sel1=%lld bpass=%lld brej=%lld"
        " match=%lld bfp=%lld psteps=%lld lsaved=%lld groups=%lld qual=%lld"
        " qty=%lld rev=%lld prof=%lld fnv64=%s\n",
        (long long)sum_built, (long long)sum_bprobes, (long long)sum_scanned, (long long)sum_sel1,
        (long long)sum_bpass, (long long)sum_brej, (long long)sum_match, (long long)sum_bfp,
        (long long)sum_psteps, (long long)sum_lsaved, (long long)sum_groups, (long long)sum_qual,
        (long long)sum_qty, (long long)sum_rev, (long long)sum_prof, ghex
    );

    free(d_reg); free(d_seg); free(d_tier); free(d_act); free(d_disc);
    free(jht_key); free(jht_salt); free(jht_row); free(bloom);
    free(f_day); free(f_fk); free(sel1); free(sel2); free(m_fidx); free(m_drow);
    free(g_key); free(g_cnt); free(g_qty); free(g_rev); free(g_prof); free(g_min); free(g_max);
    return 0;
}
