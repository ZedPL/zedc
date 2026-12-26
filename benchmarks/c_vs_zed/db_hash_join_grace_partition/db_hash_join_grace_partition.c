/*
 * Deterministic Grace Partitioned Hash Join + Probe + Grouped Sum/Count Aggregation Benchmark.
 *
 * Phase 1: 32-way radix hash partitioning (histogram -> exclusive prefix sum -> scatter)
 *          of both build relation R and probe relation S into cache-resident SoA partitions.
 * Phase 2: Per-partition chained hash table build (orthogonal hash2) + probe + grouped
 *          (dept, cat) sum/count/qty/min/max aggregation across 512 groups.
 * Phase 3: HAVING filter, top-revenue group selection, and split-32 64-bit FNV-1a digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    NUM_PARTS = 32,
    PART_MASK = 31,
    N_DEPTS = 32,
    N_CATS = 16,
    N_GROUPS = 512,
    BASE_R = 65536,
    BASE_S = 262144,
    BASE_KEY_DOM = 32768,
    SEED_H1 = 16598013,
    SEED_H2 = 1013904223,
    M31 = 2147483647
};

static const int64_t M32 = 4294967295LL;
static const int64_t INF_MIN = 9000000000000LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & (int64_t)M31;
}

static inline int64_t mix31(int64_t x) {
    int64_t x0 = x & (int64_t)M31;
    int64_t a = ((x0 ^ (x0 >> 7)) * 668265263LL) & (int64_t)M31;
    int64_t b = ((a ^ (a >> 13)) * 374761393LL) & (int64_t)M31;
    return b ^ (b >> 16);
}

static inline int64_t part_hash(int64_t key) {
    return mix31(key ^ (int64_t)SEED_H1) & (int64_t)PART_MASK;
}

static inline int64_t probe_hash(int64_t key) {
    return mix31(key ^ (int64_t)SEED_H2);
}

static inline Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        int64_t byte = (int64_t)((uv >> (k * 8)) & 255ULL);
        int64_t x = lo ^ byte;
        int64_t p = x * 435LL;
        int64_t nhi = (hi * 435LL + (p >> 32) + ((x & 16777215LL) << 8)) & M32;
        hi = nhi;
        lo = p & M32;
    }
    Hash64 out = {hi, lo};
    return out;
}

static int64_t next_pow2_min64(int64_t n) {
    int64_t cap = 64;
    while (cap < n) {
        cap <<= 1;
    }
    return cap;
}

static int64_t parse_positive_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t a = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') {
            return 0;
        }
        if (a > 1000000LL) {
            return 0;
        }
        a = a * 10LL + (int64_t)(*p - '0');
    }
    return (a > 0 && a <= 1000000LL) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_positive_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_positive_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t n_r = (int64_t)BASE_R * scale;
    int64_t n_s = (int64_t)BASE_S * scale;
    int64_t key_dom = (int64_t)BASE_KEY_DOM * scale;
    int64_t hot_dom = key_dom >> 4;
    int64_t miss_dom = key_dom >> 1;

    int64_t *r_key = (int64_t *)malloc((size_t)n_r * sizeof(int64_t));
    int64_t *r_dept = (int64_t *)malloc((size_t)n_r * sizeof(int64_t));
    int64_t *r_val = (int64_t *)malloc((size_t)n_r * sizeof(int64_t));
    int64_t *s_key = (int64_t *)malloc((size_t)n_s * sizeof(int64_t));
    int64_t *s_cat = (int64_t *)malloc((size_t)n_s * sizeof(int64_t));
    int64_t *s_qty = (int64_t *)malloc((size_t)n_s * sizeof(int64_t));
    int64_t *s_disc = (int64_t *)malloc((size_t)n_s * sizeof(int64_t));

    int64_t *rp_key = (int64_t *)malloc((size_t)n_r * sizeof(int64_t));
    int64_t *rp_dept = (int64_t *)malloc((size_t)n_r * sizeof(int64_t));
    int64_t *rp_val = (int64_t *)malloc((size_t)n_r * sizeof(int64_t));
    int64_t *sp_key = (int64_t *)malloc((size_t)n_s * sizeof(int64_t));
    int64_t *sp_cat = (int64_t *)malloc((size_t)n_s * sizeof(int64_t));
    int64_t *sp_qty = (int64_t *)malloc((size_t)n_s * sizeof(int64_t));
    int64_t *sp_disc = (int64_t *)malloc((size_t)n_s * sizeof(int64_t));

    if (!r_key || !r_dept || !r_val || !s_key || !s_cat || !s_qty || !s_disc ||
        !rp_key || !rp_dept || !rp_val || !sp_key || !sp_cat || !sp_qty || !sp_disc) {
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    /* Generate build relation R */
    int64_t rng_r = mix31(135792468LL + scale * 7919LL);
    for (int64_t i = 0; i < n_r; i++) {
        int64_t r1 = lcg_next(rng_r);
        int64_t r2 = lcg_next(r1);
        int64_t k = (r1 % 5 == 0) ? (r2 % hot_dom) : (r2 % key_dom);
        r_key[i] = k;
        r_dept[i] = (r1 >> 16) & (N_DEPTS - 1);
        r_val[i] = 10 + (r2 >> 8) % 500;
        rng_r = r2;
    }

    /* Generate probe relation S */
    int64_t rng_s = mix31(987654321LL + scale * 104729LL);
    for (int64_t i = 0; i < n_s; i++) {
        int64_t r1 = lcg_next(rng_s);
        int64_t r2 = lcg_next(r1);
        int64_t bucket = r1 % 20;
        int64_t k;
        if (bucket < 3) {
            k = r2 % hot_dom;
        } else if (bucket < 16) {
            k = r2 % key_dom;
        } else {
            k = key_dom + (r2 % miss_dom);
        }
        s_key[i] = k;
        s_cat[i] = (r1 >> 15) & (N_CATS - 1);
        s_qty[i] = 1 + ((r2 >> 10) % 20);
        s_disc[i] = (r2 >> 20) & 15;
        rng_s = r2;
    }

    /* Phase 1: Grace 32-way radix partitioning (histogram -> prefix sum -> scatter) */
    int64_t r_cnt[NUM_PARTS];
    int64_t s_cnt[NUM_PARTS];
    int64_t r_off[NUM_PARTS + 1];
    int64_t s_off[NUM_PARTS + 1];
    int64_t r_cur[NUM_PARTS];
    int64_t s_cur[NUM_PARTS];
    memset(r_cnt, 0, sizeof(r_cnt));
    memset(s_cnt, 0, sizeof(s_cnt));

    for (int64_t i = 0; i < n_r; i++) {
        r_cnt[part_hash(r_key[i])]++;
    }
    for (int64_t i = 0; i < n_s; i++) {
        s_cnt[part_hash(s_key[i])]++;
    }

    r_off[0] = 0;
    s_off[0] = 0;
    int64_t min_rp = n_r;
    int64_t max_rp = 0;
    int64_t min_sp = n_s;
    int64_t max_sp = 0;
    for (int p = 0; p < NUM_PARTS; p++) {
        r_cur[p] = r_off[p];
        s_cur[p] = s_off[p];
        r_off[p + 1] = r_off[p] + r_cnt[p];
        s_off[p + 1] = s_off[p] + s_cnt[p];
        if (r_cnt[p] < min_rp) min_rp = r_cnt[p];
        if (r_cnt[p] > max_rp) max_rp = r_cnt[p];
        if (s_cnt[p] < min_sp) min_sp = s_cnt[p];
        if (s_cnt[p] > max_sp) max_sp = s_cnt[p];
    }

    for (int64_t i = 0; i < n_r; i++) {
        int64_t p = part_hash(r_key[i]);
        int64_t dst = r_cur[p]++;
        rp_key[dst] = r_key[i];
        rp_dept[dst] = r_dept[i];
        rp_val[dst] = r_val[i];
    }
    for (int64_t i = 0; i < n_s; i++) {
        int64_t p = part_hash(s_key[i]);
        int64_t dst = s_cur[p]++;
        sp_key[dst] = s_key[i];
        sp_cat[dst] = s_cat[i];
        sp_qty[dst] = s_qty[i];
        sp_disc[dst] = s_disc[i];
    }

    /* Phase 2: Per-partition chained hash build + probe + grouped sum/count aggregation */
    int64_t grp_cnt[N_GROUPS];
    int64_t grp_qty[N_GROUPS];
    int64_t grp_sum[N_GROUPS];
    int64_t grp_min[N_GROUPS];
    int64_t grp_max[N_GROUPS];
    for (int g = 0; g < N_GROUPS; g++) {
        grp_cnt[g] = 0;
        grp_qty[g] = 0;
        grp_sum[g] = 0;
        grp_min[g] = INF_MIN;
        grp_max[g] = -1;
    }

    int64_t max_ht_cap = next_pow2_min64(max_rp * 2);
    int64_t *ht_head = (int64_t *)malloc((size_t)max_ht_cap * sizeof(int64_t));
    int64_t *ht_next = (int64_t *)malloc((size_t)(max_rp > 0 ? max_rp : 1) * sizeof(int64_t));
    if (!ht_head || !ht_next) {
        fprintf(stderr, "ht allocation failed\n");
        return 1;
    }

    int64_t tot_build_coll = 0;
    int64_t tot_probe_steps = 0;
    int64_t tot_matches = 0;
    int64_t tot_misses = 0;
    Hash64 part_digest = {3421674724LL, 2216829733LL};

    for (int p = 0; p < NUM_PARTS; p++) {
        int64_t r_lo = r_off[p];
        int64_t r_len = r_cnt[p];
        int64_t s_lo = s_off[p];
        int64_t s_len = s_cnt[p];

        int64_t ht_cap = next_pow2_min64(r_len * 2);
        int64_t ht_mask = ht_cap - 1;
        for (int64_t j = 0; j < ht_cap; j++) {
            ht_head[j] = -1;
        }

        int64_t p_coll = 0;
        for (int64_t li = 0; li < r_len; li++) {
            int64_t slot = probe_hash(rp_key[r_lo + li]) & ht_mask;
            int64_t prev = ht_head[slot];
            if (prev != -1) {
                p_coll++;
            }
            ht_next[li] = prev;
            ht_head[slot] = li;
        }

        int64_t p_steps = 0;
        int64_t p_match = 0;
        int64_t p_miss = 0;
        int64_t p_sum = 0;
        for (int64_t si = 0; si < s_len; si++) {
            int64_t pos = s_lo + si;
            int64_t sk = sp_key[pos];
            int64_t sc = sp_cat[pos];
            int64_t sq = sp_qty[pos];
            int64_t sd = sp_disc[pos];
            int64_t slot = probe_hash(sk) & ht_mask;
            int64_t idx = ht_head[slot];
            int64_t hit = 0;
            while (idx != -1) {
                p_steps++;
                int64_t rpos = r_lo + idx;
                if (rp_key[rpos] == sk) {
                    int64_t net = sq * rp_val[rpos] * (100LL - sd);
                    int64_t gk = rp_dept[rpos] * N_CATS + sc;
                    grp_cnt[gk]++;
                    grp_qty[gk] += sq;
                    grp_sum[gk] += net;
                    if (net < grp_min[gk]) grp_min[gk] = net;
                    if (net > grp_max[gk]) grp_max[gk] = net;
                    p_match++;
                    p_sum += net;
                    hit = 1;
                }
                idx = ht_next[idx];
            }
            if (!hit) {
                p_miss++;
            }
        }

        tot_build_coll += p_coll;
        tot_probe_steps += p_steps;
        tot_matches += p_match;
        tot_misses += p_miss;
        part_digest = fnv64_i64(part_digest, p);
        part_digest = fnv64_i64(part_digest, r_len);
        part_digest = fnv64_i64(part_digest, s_len);
        part_digest = fnv64_i64(part_digest, p_match);
        part_digest = fnv64_i64(part_digest, p_sum);
    }

    /* Phase 3: Final grouped aggregation summary & FNV-1a digest */
    int64_t having_min = 2300LL * scale;
    int64_t active_groups = 0;
    int64_t qual_groups = 0;
    int64_t tot_qty = 0;
    int64_t tot_sum = 0;
    int64_t top_grp = -1;
    int64_t top_sum = -1;
    Hash64 agg_digest = {3421674724LL, 2216829733LL};

    for (int g = 0; g < N_GROUPS; g++) {
        if (grp_cnt[g] > 0) {
            active_groups++;
            tot_qty += grp_qty[g];
            tot_sum += grp_sum[g];
            if (grp_cnt[g] >= having_min) {
                qual_groups++;
            }
            if (grp_sum[g] > top_sum) {
                top_sum = grp_sum[g];
                top_grp = g;
            }
            agg_digest = fnv64_i64(agg_digest, g);
            agg_digest = fnv64_i64(agg_digest, grp_cnt[g]);
            agg_digest = fnv64_i64(agg_digest, grp_qty[g]);
            agg_digest = fnv64_i64(agg_digest, grp_sum[g]);
            agg_digest = fnv64_i64(agg_digest, grp_min[g]);
            agg_digest = fnv64_i64(agg_digest, grp_max[g]);
        }
    }

    Hash64 grand = fnv64_i64(part_digest, agg_digest.hi);
    grand = fnv64_i64(grand, agg_digest.lo);
    grand = fnv64_i64(grand, tot_matches);
    grand = fnv64_i64(grand, tot_sum);

    printf(
        "db_hash_join_grace_partition scale=%lld r=%lld s=%lld parts=%d groups=%d\n",
        (long long)scale, (long long)n_r, (long long)n_s, NUM_PARTS, N_GROUPS
    );
    printf(
        "partition r_min=%lld r_max=%lld s_min=%lld s_max=%lld part_fnv64=%08llx%08llx\n",
        (long long)min_rp, (long long)max_rp, (long long)min_sp, (long long)max_sp,
        (unsigned long long)part_digest.hi, (unsigned long long)part_digest.lo
    );
    printf(
        "join build_coll=%lld probe_steps=%lld matches=%lld misses=%lld\n",
        (long long)tot_build_coll, (long long)tot_probe_steps,
        (long long)tot_matches, (long long)tot_misses
    );
    printf(
        "agg active=%lld qual=%lld qty=%lld sum=%lld top_grp=%lld top_sum=%lld"
        " agg_fnv64=%08llx%08llx fnv64=%08llx%08llx\n",
        (long long)active_groups, (long long)qual_groups, (long long)tot_qty,
        (long long)tot_sum, (long long)top_grp, (long long)top_sum,
        (unsigned long long)agg_digest.hi, (unsigned long long)agg_digest.lo,
        (unsigned long long)grand.hi, (unsigned long long)grand.lo
    );

    free(ht_next);
    free(ht_head);
    free(sp_disc);
    free(sp_qty);
    free(sp_cat);
    free(sp_key);
    free(rp_val);
    free(rp_dept);
    free(rp_key);
    free(s_disc);
    free(s_qty);
    free(s_cat);
    free(s_key);
    free(r_val);
    free(r_dept);
    free(r_key);
    return 0;
}
