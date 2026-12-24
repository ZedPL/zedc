/* In-memory columnar hash-join and multi-key group-by SQL engine benchmark.
 *
 * SQL equivalent:
 *   SELECT d.region, f.dept,
 *          COUNT(*), SUM(f.val * d.weight), MIN(f.val), MAX(f.val)
 *   FROM fact f INNER JOIN dim d ON f.key = d.key
 *   WHERE f.flag != 0
 *   GROUP BY d.region, f.dept
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_DIM = 4096,
    HT_CAP = 8192,
    HT_MASK = 8191,
    N_REGIONS = 8,
    N_DEPTS = 16,
    N_GROUPS = 128,
    LCG_MOD = 2147483647,
    KEY_MOD = 65535
};

static const int64_t INF_VAL = 1000000000LL;
static const uint32_t FNV_OFFSET = 2166136261u;
static const uint32_t FNV_PRIME = 16777619u;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline uint32_t fnv_step(uint32_t h, int64_t v) {
    uint32_t low = (uint32_t)((uint64_t)v & 0xFFFFFFFFu);
    return (h ^ low) * FNV_PRIME;
}

static inline int hash_key(int64_t key) {
    return (int)((key * 40503LL + 1013LL) & HT_MASK);
}

static void build_dim_table(int64_t *dim_key, int64_t *dim_region, int64_t *dim_weight) {
    int64_t s = 135792468LL;
    for (int i = 0; i < N_DIM; i++) {
        dim_key[i] = ((int64_t)i * 40503LL + 17LL) & KEY_MOD;
        s = lcg_next(s);
        dim_region[i] = (s >> 4) & 7LL;
        s = lcg_next(s);
        dim_weight[i] = ((s >> 4) & 15LL) + 1LL;
    }
}

static void build_hash_table(const int64_t *dim_key, int64_t *ht_key, int64_t *ht_row) {
    for (int i = 0; i < HT_CAP; i++) {
        ht_key[i] = -1;
        ht_row[i] = -1;
    }
    for (int i = 0; i < N_DIM; i++) {
        int64_t k = dim_key[i];
        int slot = hash_key(k);
        while (ht_key[slot] != -1) {
            slot = (slot + 1) & HT_MASK;
        }
        ht_key[slot] = k;
        ht_row[slot] = i;
    }
}

static void build_fact_table(
    int n_fact,
    const int64_t *dim_key,
    int64_t *fact_key,
    int64_t *fact_dept,
    int64_t *fact_val,
    int64_t *fact_flag
) {
    int64_t s = 987654321LL;
    for (int i = 0; i < n_fact; i++) {
        s = lcg_next(s);
        int64_t sel = (s >> 3) & 3LL;
        s = lcg_next(s);
        int64_t idx = (s >> 5) & 4095LL;
        if (sel != 0) {
            fact_key[i] = dim_key[idx];
        } else {
            fact_key[i] = 65536LL + idx;
        }
        s = lcg_next(s);
        fact_dept[i] = (s >> 4) & 15LL;
        s = lcg_next(s);
        fact_val[i] = ((s >> 4) % 2000LL) - 500LL;
        s = lcg_next(s);
        fact_flag[i] = (s >> 4) & 3LL;
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int n_fact = (argc > 1) ? parse_pos_int(argv[1], 20000) : 20000;

    int64_t *dim_key = (int64_t *)malloc((size_t)N_DIM * sizeof(int64_t));
    int64_t *dim_region = (int64_t *)malloc((size_t)N_DIM * sizeof(int64_t));
    int64_t *dim_weight = (int64_t *)malloc((size_t)N_DIM * sizeof(int64_t));
    int64_t *ht_key = (int64_t *)malloc((size_t)HT_CAP * sizeof(int64_t));
    int64_t *ht_row = (int64_t *)malloc((size_t)HT_CAP * sizeof(int64_t));
    int64_t *fact_key = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    int64_t *fact_dept = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    int64_t *fact_val = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));
    int64_t *fact_flag = (int64_t *)malloc((size_t)n_fact * sizeof(int64_t));

    if (!dim_key || !dim_region || !dim_weight || !ht_key || !ht_row ||
        !fact_key || !fact_dept || !fact_val || !fact_flag) {
        return 1;
    }

    build_dim_table(dim_key, dim_region, dim_weight);
    build_hash_table(dim_key, ht_key, ht_row);
    build_fact_table(n_fact, dim_key, fact_key, fact_dept, fact_val, fact_flag);

    int64_t grp_cnt[N_GROUPS];
    int64_t grp_sum[N_GROUPS];
    int64_t grp_min[N_GROUPS];
    int64_t grp_max[N_GROUPS];
    for (int g = 0; g < N_GROUPS; g++) {
        grp_cnt[g] = 0;
        grp_sum[g] = 0;
        grp_min[g] = INF_VAL;
        grp_max[g] = -INF_VAL;
    }

    int64_t matched = 0;
    int64_t probes = 0;
    for (int i = 0; i < n_fact; i++) {
        if (fact_flag[i] == 0) continue;
        int64_t k = fact_key[i];
        int slot = hash_key(k);
        int64_t row = -1;
        while (1) {
            probes++;
            int64_t hk = ht_key[slot];
            if (hk == k) {
                row = ht_row[slot];
                break;
            }
            if (hk == -1) break;
            slot = (slot + 1) & HT_MASK;
        }
        if (row >= 0) {
            int64_t reg = dim_region[row];
            int64_t wt = dim_weight[row];
            int64_t dep = fact_dept[i];
            int64_t val = fact_val[i];
            int g = (int)(reg * N_DEPTS + dep);
            matched++;
            grp_cnt[g] += 1;
            grp_sum[g] += val * wt;
            if (val < grp_min[g]) grp_min[g] = val;
            if (val > grp_max[g]) grp_max[g] = val;
        }
    }

    int64_t total_sum = 0;
    int64_t min_all = INF_VAL;
    int64_t max_all = -INF_VAL;
    uint32_t chk = FNV_OFFSET;
    for (int g = 0; g < N_GROUPS; g++) {
        int64_t c = grp_cnt[g];
        int64_t s = grp_sum[g];
        int64_t mn = (c > 0) ? grp_min[g] : 0;
        int64_t mx = (c > 0) ? grp_max[g] : 0;
        total_sum += s;
        if (c > 0 && mn < min_all) min_all = mn;
        if (c > 0 && mx > max_all) max_all = mx;
        chk = fnv_step(chk, c);
        chk = fnv_step(chk, s);
        chk = fnv_step(chk, mn);
        chk = fnv_step(chk, mx);
    }

    printf("bench=columnar_join n_fact=%d n_dim=%d groups=%d matched=%lld probes=%lld\n",
           n_fact, N_DIM, N_GROUPS, (long long)matched, (long long)probes);
    printf("result total_sum=%lld min_all=%lld max_all=%lld checksum=%08x\n",
           (long long)total_sum, (long long)min_all, (long long)max_all, chk);

    free(dim_key);
    free(dim_region);
    free(dim_weight);
    free(ht_key);
    free(ht_row);
    free(fact_key);
    free(fact_dept);
    free(fact_val);
    free(fact_flag);
    return 0;
}
