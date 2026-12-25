/*
 * DuckDB/Umbra-Style 2-Pass Radix-Partitioned Columnar Hash-Join & Late Materialization
 *
 * Implements:
 *   1. Synthetic columnar build (R: key, cat, val_f64) and probe (S: key, flag, qty_f64) tables.
 *   2. Pass-1 coarse radix histogram, exclusive prefix-sum, and (key, row_id) scatter (16 partitions).
 *   3. Pass-2 fine radix histogram, exclusive prefix-sum, and (key, row_id) scatter (256 leaf partitions).
 *   4. Per-partition open-addressing linear-probing hash table with 8-bit salt tags.
 *   5. Vectorized probe batches emitting matched (r_rid, s_rid) pairs, followed by late payload
 *      materialization of (r_cat, r_val, s_qty) and grouped f64 aggregate sums.
 *
 * Paired 1:1 with `db_columnar_simd_join.zed` (bit-identical stdout at scale 1 and 8).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_BUILD = 65536,
    BASE_PROBE = 262144,
    P1_CNT = 16,
    P2_CNT = 16,
    P_TOTAL = 256,
    P1_MASK = 15,
    P2_MASK = 15,
    N_GROUPS = 64,
    MATCH_BUF = 2048
};

static const int64_t M31 = 2147483647LL;
static const int64_t M32 = 4294967295LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & M31;
}

static inline int64_t hash_key(int64_t k) {
    int64_t a = ((k ^ (k >> 7)) * 668265263LL) & M31;
    int64_t b = ((a ^ (a >> 13)) * 374761393LL) & M31;
    return b ^ (b >> 16);
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 8; k++) {
        int64_t x = lo ^ ((v >> (k * 8)) & 255LL);
        int64_t p = x * 435LL;
        int64_t nhi = (hi * 435LL + (p >> 32) + ((x & 16777215LL) * 256LL)) & M32;
        hi = nhi;
        lo = p & M32;
    }
    Hash64 out = {hi, lo};
    return out;
}

static void init_build_table(
    int64_t n_build,
    int64_t key_space,
    int64_t *r_key,
    int64_t *r_cat,
    double *r_val
) {
    int64_t rng = 135792468LL;
    for (int64_t i = 0; i < n_build; i++) {
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        r_key[i] = (r1 >> 7) % key_space;
        r_cat[i] = (r2 >> 8) & (N_GROUPS - 1);
        r_val[i] = (double)(100LL + (r2 % 9900LL)) * 0.01;
        rng = r2;
    }
}

static void init_probe_table(
    int64_t n_probe,
    int64_t key_space,
    int64_t *s_key,
    int64_t *s_flag,
    double *s_qty
) {
    int64_t rng = 246813579LL;
    int64_t probe_dom = (key_space * 5LL) / 4LL;
    for (int64_t i = 0; i < n_probe; i++) {
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        s_key[i] = (r1 >> 7) % probe_dom;
        s_flag[i] = (r2 >> 12) & 7LL;
        s_qty[i] = (double)(1LL + ((r2 >> 4) % 20LL)) * 0.5;
        rng = r2;
    }
}

static void radix_pass1_build(
    int64_t n,
    const int64_t *keys,
    int64_t *off1,
    int64_t *p1_key,
    int64_t *p1_rid
) {
    int64_t hist[P1_CNT];
    int64_t cur[P1_CNT];
    for (int i = 0; i < P1_CNT; i++) hist[i] = 0;
    for (int64_t i = 0; i < n; i++) {
        int64_t b = hash_key(keys[i]) & P1_MASK;
        hist[b]++;
    }
    int64_t acc = 0;
    for (int i = 0; i < P1_CNT; i++) {
        off1[i] = acc;
        cur[i] = acc;
        acc += hist[i];
    }
    off1[P1_CNT] = acc;
    for (int64_t i = 0; i < n; i++) {
        int64_t k = keys[i];
        int64_t b = hash_key(k) & P1_MASK;
        int64_t dst = cur[b]++;
        p1_key[dst] = k;
        p1_rid[dst] = i;
    }
}

static int64_t radix_pass1_probe(
    int64_t n,
    const int64_t *keys,
    const int64_t *flags,
    int64_t *off1,
    int64_t *p1_key,
    int64_t *p1_rid
) {
    int64_t hist[P1_CNT];
    int64_t cur[P1_CNT];
    for (int i = 0; i < P1_CNT; i++) hist[i] = 0;
    for (int64_t i = 0; i < n; i++) {
        if (flags[i] >= 2) {
            int64_t b = hash_key(keys[i]) & P1_MASK;
            hist[b]++;
        }
    }
    int64_t acc = 0;
    for (int i = 0; i < P1_CNT; i++) {
        off1[i] = acc;
        cur[i] = acc;
        acc += hist[i];
    }
    off1[P1_CNT] = acc;
    for (int64_t i = 0; i < n; i++) {
        if (flags[i] >= 2) {
            int64_t k = keys[i];
            int64_t b = hash_key(k) & P1_MASK;
            int64_t dst = cur[b]++;
            p1_key[dst] = k;
            p1_rid[dst] = i;
        }
    }
    return acc;
}

static void radix_pass2(
    const int64_t *off1,
    const int64_t *p1_key,
    const int64_t *p1_rid,
    int64_t *off2,
    int64_t *p2_key,
    int64_t *p2_rid
) {
    int64_t hist[P2_CNT];
    int64_t cur[P2_CNT];
    for (int p1 = 0; p1 < P1_CNT; p1++) {
        int64_t lo = off1[p1];
        int64_t hi = off1[p1 + 1];
        for (int j = 0; j < P2_CNT; j++) hist[j] = 0;
        for (int64_t i = lo; i < hi; i++) {
            int64_t b = (hash_key(p1_key[i]) >> 4) & P2_MASK;
            hist[b]++;
        }
        int64_t acc = lo;
        int base_p = p1 * P2_CNT;
        for (int j = 0; j < P2_CNT; j++) {
            off2[base_p + j] = acc;
            cur[j] = acc;
            acc += hist[j];
        }
        for (int64_t i = lo; i < hi; i++) {
            int64_t k = p1_key[i];
            int64_t b = (hash_key(k) >> 4) & P2_MASK;
            int64_t dst = cur[b]++;
            p2_key[dst] = k;
            p2_rid[dst] = p1_rid[i];
        }
    }
    off2[P_TOTAL] = off1[P1_CNT];
}

static void materialize_batch(
    int64_t cnt,
    const int64_t *m_r_rid,
    const int64_t *m_s_rid,
    const int64_t *r_cat,
    const double *r_val,
    const double *s_qty,
    int64_t *g_cnt,
    double *g_sum,
    double *g_wsum
) {
    for (int64_t i = 0; i < cnt; i++) {
        int64_t rr = m_r_rid[i];
        int64_t sr = m_s_rid[i];
        int64_t cat = r_cat[rr];
        double rv = r_val[rr];
        double sq = s_qty[sr];
        double prod = rv * sq;
        g_cnt[cat] += 1;
        g_sum[cat] += prod;
        g_wsum[cat] += prod * (1.0 + (double)(cat & 7LL) * 0.125);
    }
}

static int64_t next_pow2(int64_t v) {
    int64_t p = 64;
    while (p < v) p <<= 1;
    return p;
}

static void join_partitions(
    const int64_t *r_off2,
    const int64_t *r_p2_key,
    const int64_t *r_p2_rid,
    const int64_t *s_off2,
    const int64_t *s_p2_key,
    const int64_t *s_p2_rid,
    const int64_t *r_cat,
    const double *r_val,
    const double *s_qty,
    int64_t *g_cnt,
    double *g_sum,
    double *g_wsum,
    int64_t *out_matches,
    int64_t *out_probes
) {
    int64_t max_part_r = 0;
    for (int p = 0; p < P_TOTAL; p++) {
        int64_t cnt = r_off2[p + 1] - r_off2[p];
        if (cnt > max_part_r) max_part_r = cnt;
    }
    int64_t max_ht_cap = next_pow2(max_part_r * 2 + 16);
    int64_t *ht_key = (int64_t *)malloc((size_t)max_ht_cap * sizeof(int64_t));
    int64_t *ht_rid = (int64_t *)malloc((size_t)max_ht_cap * sizeof(int64_t));
    int64_t *ht_salt = (int64_t *)malloc((size_t)max_ht_cap * sizeof(int64_t));
    int64_t m_r_rid[MATCH_BUF];
    int64_t m_s_rid[MATCH_BUF];
    int64_t total_matches = 0;
    int64_t total_probes = 0;
    int64_t mbuf_len = 0;

    for (int p = 0; p < P_TOTAL; p++) {
        int64_t r_lo = r_off2[p];
        int64_t r_hi = r_off2[p + 1];
        int64_t s_lo = s_off2[p];
        int64_t s_hi = s_off2[p + 1];
        int64_t r_cnt = r_hi - r_lo;
        if (r_cnt == 0 || s_lo == s_hi) continue;
        int64_t ht_cap = next_pow2(r_cnt * 2 + 16);
        int64_t ht_mask = ht_cap - 1;
        for (int64_t i = 0; i < ht_cap; i++) {
            ht_key[i] = -1;
            ht_salt[i] = 0;
        }
        for (int64_t i = r_lo; i < r_hi; i++) {
            int64_t k = r_p2_key[i];
            int64_t h = hash_key(k);
            int64_t salt = ((h >> 23) & 255LL) + 1LL;
            int64_t slot = (h >> 8) & ht_mask;
            while (ht_key[slot] != -1) slot = (slot + 1) & ht_mask;
            ht_key[slot] = k;
            ht_rid[slot] = r_p2_rid[i];
            ht_salt[slot] = salt;
        }
        for (int64_t i = s_lo; i < s_hi; i++) {
            int64_t k = s_p2_key[i];
            int64_t srid = s_p2_rid[i];
            int64_t h = hash_key(k);
            int64_t salt = ((h >> 23) & 255LL) + 1LL;
            int64_t slot = (h >> 8) & ht_mask;
            while (ht_salt[slot] != 0) {
                total_probes++;
                if (ht_salt[slot] == salt && ht_key[slot] == k) {
                    m_r_rid[mbuf_len] = ht_rid[slot];
                    m_s_rid[mbuf_len] = srid;
                    mbuf_len++;
                    total_matches++;
                    if (mbuf_len == MATCH_BUF) {
                        materialize_batch(
                            mbuf_len, m_r_rid, m_s_rid, r_cat, r_val, s_qty, g_cnt, g_sum, g_wsum
                        );
                        mbuf_len = 0;
                    }
                }
                slot = (slot + 1) & ht_mask;
            }
            total_probes++;
        }
    }
    if (mbuf_len > 0) {
        materialize_batch(
            mbuf_len, m_r_rid, m_s_rid, r_cat, r_val, s_qty, g_cnt, g_sum, g_wsum
        );
    }
    free(ht_salt);
    free(ht_rid);
    free(ht_key);
    *out_matches = total_matches;
    *out_probes = total_probes;
}

static int64_t parse_scale(const char *s) {
    if (!s || !*s) return 1;
    int64_t a = 0;
    for (const char *p = s; *p; p++) {
        int d = (int)(unsigned char)(*p) - 48;
        if (d < 0 || d > 9 || a > 1000000) return 1;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int64_t n_build = BASE_BUILD * scale;
    int64_t n_probe = BASE_PROBE * scale;
    int64_t key_space = (n_build * 3LL) / 4LL;

    int64_t *r_key = (int64_t *)malloc((size_t)n_build * sizeof(int64_t));
    int64_t *r_cat = (int64_t *)malloc((size_t)n_build * sizeof(int64_t));
    double *r_val = (double *)malloc((size_t)n_build * sizeof(double));
    int64_t *r_p1_key = (int64_t *)malloc((size_t)n_build * sizeof(int64_t));
    int64_t *r_p1_rid = (int64_t *)malloc((size_t)n_build * sizeof(int64_t));
    int64_t *r_p2_key = (int64_t *)malloc((size_t)n_build * sizeof(int64_t));
    int64_t *r_p2_rid = (int64_t *)malloc((size_t)n_build * sizeof(int64_t));

    int64_t *s_key = (int64_t *)malloc((size_t)n_probe * sizeof(int64_t));
    int64_t *s_flag = (int64_t *)malloc((size_t)n_probe * sizeof(int64_t));
    double *s_qty = (double *)malloc((size_t)n_probe * sizeof(double));
    int64_t *s_p1_key = (int64_t *)malloc((size_t)n_probe * sizeof(int64_t));
    int64_t *s_p1_rid = (int64_t *)malloc((size_t)n_probe * sizeof(int64_t));
    int64_t *s_p2_key = (int64_t *)malloc((size_t)n_probe * sizeof(int64_t));
    int64_t *s_p2_rid = (int64_t *)malloc((size_t)n_probe * sizeof(int64_t));

    init_build_table(n_build, key_space, r_key, r_cat, r_val);
    init_probe_table(n_probe, key_space, s_key, s_flag, s_qty);

    int64_t r_off1[P1_CNT + 1];
    int64_t s_off1[P1_CNT + 1];
    int64_t r_off2[P_TOTAL + 1];
    int64_t s_off2[P_TOTAL + 1];

    radix_pass1_build(n_build, r_key, r_off1, r_p1_key, r_p1_rid);
    int64_t s_kept = radix_pass1_probe(n_probe, s_key, s_flag, s_off1, s_p1_key, s_p1_rid);
    radix_pass2(r_off1, r_p1_key, r_p1_rid, r_off2, r_p2_key, r_p2_rid);
    radix_pass2(s_off1, s_p1_key, s_p1_rid, s_off2, s_p2_key, s_p2_rid);

    int64_t g_cnt[N_GROUPS];
    double g_sum[N_GROUPS];
    double g_wsum[N_GROUPS];
    for (int g = 0; g < N_GROUPS; g++) {
        g_cnt[g] = 0;
        g_sum[g] = 0.0;
        g_wsum[g] = 0.0;
    }

    int64_t total_matches = 0;
    int64_t total_probes = 0;
    join_partitions(
        r_off2, r_p2_key, r_p2_rid, s_off2, s_p2_key, s_p2_rid,
        r_cat, r_val, s_qty, g_cnt, g_sum, g_wsum, &total_matches, &total_probes
    );

    double sum_all = 0.0;
    double wsum_all = 0.0;
    Hash64 h = {3421674724LL, 2216829733LL};
    h = fnv64_i64(h, total_matches);
    h = fnv64_i64(h, total_probes);
    h = fnv64_i64(h, s_kept);
    for (int g = 0; g < N_GROUPS; g++) {
        sum_all += g_sum[g];
        wsum_all += g_wsum[g];
        h = fnv64_i64(h, g_cnt[g]);
        h = fnv64_i64(h, round_i64(g_sum[g] * 10000.0));
        h = fnv64_i64(h, round_i64(g_wsum[g] * 10000.0));
    }

    printf(
        "db_columnar_simd_join scale=%lld build=%lld probe=%lld kept=%lld parts=%d "
        "matches=%lld probes=%lld sum_e4=%lld wsum_e4=%lld fnv64=%08llx%08llx\n",
        (long long)scale,
        (long long)n_build,
        (long long)n_probe,
        (long long)s_kept,
        P_TOTAL,
        (long long)total_matches,
        (long long)total_probes,
        (long long)round_i64(sum_all * 10000.0),
        (long long)round_i64(wsum_all * 10000.0),
        (unsigned long long)h.hi,
        (unsigned long long)h.lo
    );

    free(s_p2_rid);
    free(s_p2_key);
    free(s_p1_rid);
    free(s_p1_key);
    free(s_qty);
    free(s_flag);
    free(s_key);
    free(r_p2_rid);
    free(r_p2_key);
    free(r_p1_rid);
    free(r_p1_key);
    free(r_val);
    free(r_cat);
    free(r_key);
    return 0;
}
