/*
 * Deterministic Cache-Conscious 2-Pass Radix-Partitioned Equi-Join Benchmark.
 *
 * Columnar SoA tables: 16,384-row build relation R and 16,384-row probe relation S.
 * Phase 1: Pass 1 (4-bit coarse radix, 16 partitions) histogram -> exclusive prefix sum -> scatter.
 * Phase 2: Pass 2 (4-bit fine radix, 16 sub-partitions per coarse bucket = 256 L1-resident partitions).
 * Phase 3: Per-partition chained hash table build (orthogonal probe hash) + equi-join probe
 *          + grouped (dept, region) count/qty/sum/min/max aggregation across 512 groups.
 * Phase 4: HAVING filter, top-revenue group selection, and split-32 64-bit FNV-1a digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_ROWS_R = 16384,
    N_ROWS_S = 16384,
    KEY_DOM = 8192,
    HOT_DOM = 512,
    MISS_DOM = 4096,
    FANOUT = 16,
    RADIX_MASK = 15,
    NUM_PARTS = 256,
    N_DEPTS = 32,
    N_REGIONS = 16,
    N_GROUPS = 512,
    BASE_ROUNDS = 12,
    HAVING_PER_ROUND = 82,
    SEED_RADIX = 16598013,
    SEED_PROBE = 1013904223,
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

static inline int64_t radix_hash(int64_t key) {
    return mix31(key ^ (int64_t)SEED_RADIX);
}

static inline int64_t pass1_bucket(int64_t key) {
    return radix_hash(key) & (int64_t)RADIX_MASK;
}

static inline int64_t pass2_bucket(int64_t key) {
    return (radix_hash(key) >> 4) & (int64_t)RADIX_MASK;
}

static inline int64_t probe_hash(int64_t key) {
    return mix31(key ^ (int64_t)SEED_PROBE);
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

static int64_t next_pow2_min32(int64_t n) {
    int64_t cap = 32;
    while (cap < n) {
        cap <<= 1;
    }
    return cap;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) return 0;
    int64_t a = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || a > 1000000LL) return 0;
        a = a * 10LL + (int64_t)(*p - '0');
    }
    return (a > 0 && a <= 1000000LL) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) return v;
    }
    return 1;
}

static void partition_r_2pass(
    int64_t round_id,
    int64_t *rk, int64_t *rd, int64_t *rv,
    int64_t *tk, int64_t *td, int64_t *tv,
    int64_t *pk, int64_t *pd, int64_t *pv,
    int64_t *f_cnt, int64_t *f_off,
    int64_t *out_min, int64_t *out_max
) {
    int64_t c_cnt[FANOUT], c_off[FANOUT + 1], c_cur[FANOUT];
    memset(c_cnt, 0, sizeof(c_cnt));

    int64_t rng = mix31(135792468LL + (round_id + 1) * 7919LL);
    for (int64_t i = 0; i < N_ROWS_R; i++) {
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        int64_t k = (r1 % 5 == 0) ? (r2 % HOT_DOM) : (r2 % KEY_DOM);
        rk[i] = k;
        rd[i] = (r1 >> 16) & (N_DEPTS - 1);
        rv[i] = 10 + ((r2 >> 8) % 500);
        c_cnt[pass1_bucket(k)]++;
        rng = r2;
    }

    c_off[0] = 0;
    for (int c = 0; c < FANOUT; c++) {
        c_cur[c] = c_off[c];
        c_off[c + 1] = c_off[c] + c_cnt[c];
    }
    for (int64_t i = 0; i < N_ROWS_R; i++) {
        int64_t k = rk[i];
        int64_t dst = c_cur[pass1_bucket(k)]++;
        tk[dst] = k;
        td[dst] = rd[i];
        tv[dst] = rv[i];
    }

    int64_t mn = N_ROWS_R, mx = 0;
    f_off[0] = 0;
    for (int c = 0; c < FANOUT; c++) {
        int64_t lo = c_off[c], hi = c_off[c + 1];
        int64_t l_cnt[FANOUT], l_cur[FANOUT];
        memset(l_cnt, 0, sizeof(l_cnt));
        for (int64_t i = lo; i < hi; i++) l_cnt[pass2_bucket(tk[i])]++;
        int64_t acc = lo;
        for (int f = 0; f < FANOUT; f++) {
            int p = c * FANOUT + f;
            int64_t cnt = l_cnt[f];
            f_cnt[p] = cnt;
            f_off[p] = acc;
            l_cur[f] = acc;
            acc += cnt;
            if (cnt < mn) mn = cnt;
            if (cnt > mx) mx = cnt;
        }
        for (int64_t i = lo; i < hi; i++) {
            int64_t k = tk[i];
            int64_t dst = l_cur[pass2_bucket(k)]++;
            pk[dst] = k;
            pd[dst] = td[i];
            pv[dst] = tv[i];
        }
    }
    f_off[NUM_PARTS] = N_ROWS_R;
    *out_min = mn;
    *out_max = mx;
}

static void partition_s_2pass(
    int64_t round_id,
    int64_t *sk, int64_t *sr, int64_t *sq, int64_t *sd,
    int64_t *tk, int64_t *tr, int64_t *tq, int64_t *td,
    int64_t *pk, int64_t *pr, int64_t *pq, int64_t *pd,
    int64_t *f_cnt, int64_t *f_off,
    int64_t *out_min, int64_t *out_max
) {
    int64_t c_cnt[FANOUT], c_off[FANOUT + 1], c_cur[FANOUT];
    memset(c_cnt, 0, sizeof(c_cnt));

    int64_t rng = mix31(987654321LL + (round_id + 1) * 104729LL);
    for (int64_t i = 0; i < N_ROWS_S; i++) {
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        int64_t bkt = r1 % 20;
        int64_t k = (bkt < 3) ? (r2 % HOT_DOM)
                              : (bkt < 16 ? (r2 % KEY_DOM) : (KEY_DOM + (r2 % MISS_DOM)));
        sk[i] = k;
        sr[i] = (r1 >> 15) & (N_REGIONS - 1);
        sq[i] = 1 + ((r2 >> 10) % 20);
        sd[i] = (r2 >> 20) & 15;
        c_cnt[pass1_bucket(k)]++;
        rng = r2;
    }

    c_off[0] = 0;
    for (int c = 0; c < FANOUT; c++) {
        c_cur[c] = c_off[c];
        c_off[c + 1] = c_off[c] + c_cnt[c];
    }
    for (int64_t i = 0; i < N_ROWS_S; i++) {
        int64_t k = sk[i];
        int64_t dst = c_cur[pass1_bucket(k)]++;
        tk[dst] = k;
        tr[dst] = sr[i];
        tq[dst] = sq[i];
        td[dst] = sd[i];
    }

    int64_t mn = N_ROWS_S, mx = 0;
    f_off[0] = 0;
    for (int c = 0; c < FANOUT; c++) {
        int64_t lo = c_off[c], hi = c_off[c + 1];
        int64_t l_cnt[FANOUT], l_cur[FANOUT];
        memset(l_cnt, 0, sizeof(l_cnt));
        for (int64_t i = lo; i < hi; i++) l_cnt[pass2_bucket(tk[i])]++;
        int64_t acc = lo;
        for (int f = 0; f < FANOUT; f++) {
            int p = c * FANOUT + f;
            int64_t cnt = l_cnt[f];
            f_cnt[p] = cnt;
            f_off[p] = acc;
            l_cur[f] = acc;
            acc += cnt;
            if (cnt < mn) mn = cnt;
            if (cnt > mx) mx = cnt;
        }
        for (int64_t i = lo; i < hi; i++) {
            int64_t k = tk[i];
            int64_t dst = l_cur[pass2_bucket(k)]++;
            pk[dst] = k;
            pr[dst] = tr[i];
            pq[dst] = tq[i];
            pd[dst] = td[i];
        }
    }
    f_off[NUM_PARTS] = N_ROWS_S;
    *out_min = mn;
    *out_max = mx;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t rounds = (int64_t)BASE_ROUNDS * scale;

    int64_t *rk = (int64_t *)malloc((size_t)N_ROWS_R * sizeof(int64_t));
    int64_t *rd = (int64_t *)malloc((size_t)N_ROWS_R * sizeof(int64_t));
    int64_t *rv = (int64_t *)malloc((size_t)N_ROWS_R * sizeof(int64_t));
    int64_t *rtk = (int64_t *)malloc((size_t)N_ROWS_R * sizeof(int64_t));
    int64_t *rtd = (int64_t *)malloc((size_t)N_ROWS_R * sizeof(int64_t));
    int64_t *rtv = (int64_t *)malloc((size_t)N_ROWS_R * sizeof(int64_t));
    int64_t *rpk = (int64_t *)malloc((size_t)N_ROWS_R * sizeof(int64_t));
    int64_t *rpd = (int64_t *)malloc((size_t)N_ROWS_R * sizeof(int64_t));
    int64_t *rpv = (int64_t *)malloc((size_t)N_ROWS_R * sizeof(int64_t));

    int64_t *sk = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));
    int64_t *sr = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));
    int64_t *sq = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));
    int64_t *sd = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));
    int64_t *stk = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));
    int64_t *str = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));
    int64_t *stq = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));
    int64_t *std = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));
    int64_t *spk = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));
    int64_t *spr = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));
    int64_t *spq = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));
    int64_t *spd = (int64_t *)malloc((size_t)N_ROWS_S * sizeof(int64_t));

    int64_t r_cnt[NUM_PARTS], r_off[NUM_PARTS + 1];
    int64_t s_cnt[NUM_PARTS], s_off[NUM_PARTS + 1];
    int64_t g_cnt[N_GROUPS], g_qty[N_GROUPS], g_sum[N_GROUPS];
    int64_t g_min[N_GROUPS], g_max[N_GROUPS];
    for (int g = 0; g < N_GROUPS; g++) {
        g_cnt[g] = 0;
        g_qty[g] = 0;
        g_sum[g] = 0;
        g_min[g] = INF_MIN;
        g_max[g] = -INF_MIN;
    }

    int64_t build_coll = 0, probe_steps = 0, matches = 0, misses = 0;
    int64_t global_r_min = N_ROWS_R, global_r_max = 0;
    int64_t global_s_min = N_ROWS_S, global_s_max = 0;
    Hash64 pdig = {3421674724LL, 2216829733LL};

    int64_t ht_cap_alloc = 256, nxt_cap_alloc = 256;
    int64_t *head = (int64_t *)malloc((size_t)ht_cap_alloc * sizeof(int64_t));
    int64_t *nxt = (int64_t *)malloc((size_t)nxt_cap_alloc * sizeof(int64_t));

    for (int64_t rnd = 0; rnd < rounds; rnd++) {
        int64_t r_mn = 0, r_mx = 0, s_mn = 0, s_mx = 0;
        partition_r_2pass(rnd, rk, rd, rv, rtk, rtd, rtv, rpk, rpd, rpv, r_cnt, r_off, &r_mn, &r_mx);
        partition_s_2pass(rnd, sk, sr, sq, sd, stk, str, stq, std, spk, spr, spq, spd, s_cnt, s_off, &s_mn, &s_mx);
        if (r_mn < global_r_min) global_r_min = r_mn;
        if (r_mx > global_r_max) global_r_max = r_mx;
        if (s_mn < global_s_min) global_s_min = s_mn;
        if (s_mx > global_s_max) global_s_max = s_mx;

        for (int p = 0; p < NUM_PARTS; p++) {
            int64_t r_lo = r_off[p], r_len = r_cnt[p];
            int64_t s_lo = s_off[p], s_len = s_cnt[p];
            pdig = fnv64_i64(fnv64_i64(pdig, r_len), s_len);
            if (r_len == 0) {
                misses += s_len;
                continue;
            }
            if (s_len == 0) continue;
            int64_t ht_cap = next_pow2_min32(r_len * 2);
            if (ht_cap > ht_cap_alloc) {
                ht_cap_alloc = ht_cap;
                head = (int64_t *)realloc(head, (size_t)ht_cap_alloc * sizeof(int64_t));
            }
            if (r_len > nxt_cap_alloc) {
                nxt_cap_alloc = r_len;
                nxt = (int64_t *)realloc(nxt, (size_t)nxt_cap_alloc * sizeof(int64_t));
            }
            for (int64_t j = 0; j < ht_cap; j++) head[j] = -1;
            int64_t ht_mask = ht_cap - 1;
            for (int64_t li = 0; li < r_len; li++) {
                int64_t slot = probe_hash(rpk[r_lo + li]) & ht_mask;
                int64_t prev = head[slot];
                if (prev != -1) build_coll++;
                nxt[li] = prev;
                head[slot] = li;
            }
            for (int64_t si = 0; si < s_len; si++) {
                int64_t skey = spk[s_lo + si];
                int64_t sreg = spr[s_lo + si];
                int64_t sqty = spq[s_lo + si];
                int64_t sdisc = spd[s_lo + si];
                int64_t cur = head[probe_hash(skey) & ht_mask];
                int64_t found = 0;
                while (cur != -1) {
                    probe_steps++;
                    if (rpk[r_lo + cur] == skey) {
                        int64_t rev = (rpv[r_lo + cur] * sqty * (100 - sdisc)) / 100;
                        int64_t g = rpd[r_lo + cur] * N_REGIONS + sreg;
                        g_cnt[g]++;
                        g_qty[g] += sqty;
                        g_sum[g] += rev;
                        if (rev < g_min[g]) g_min[g] = rev;
                        if (rev > g_max[g]) g_max[g] = rev;
                        matches++;
                        found = 1;
                    }
                    cur = nxt[cur];
                }
                if (!found) misses++;
            }
        }
    }

    int64_t having_min = (int64_t)HAVING_PER_ROUND * rounds;
    int64_t active = 0, qual = 0, tot_qty = 0, tot_sum = 0;
    int64_t top_grp = -1, top_sum = -1;
    Hash64 adig = {3421674724LL, 2216829733LL};
    for (int g = 0; g < N_GROUPS; g++) {
        if (g_cnt[g] > 0) {
            active++;
            if (g_cnt[g] >= having_min) qual++;
            tot_qty += g_qty[g];
            tot_sum += g_sum[g];
            if (g_sum[g] > top_sum) {
                top_sum = g_sum[g];
                top_grp = g;
            }
            adig = fnv64_i64(adig, g);
            adig = fnv64_i64(adig, g_cnt[g]);
            adig = fnv64_i64(adig, g_qty[g]);
            adig = fnv64_i64(adig, g_sum[g]);
            adig = fnv64_i64(adig, g_min[g]);
            adig = fnv64_i64(adig, g_max[g]);
        }
    }
    Hash64 grand = fnv64_i64(fnv64_i64(pdig, adig.hi), adig.lo);
    grand = fnv64_i64(fnv64_i64(grand, matches), tot_sum);

    printf(
        "db_radix_partition_join scale=%lld rounds=%lld r=%d s=%d passes=2 fanout=%dx%d parts=%d groups=%d\n",
        (long long)scale, (long long)rounds, N_ROWS_R, N_ROWS_S, FANOUT, FANOUT, NUM_PARTS, N_GROUPS
    );
    printf(
        "partition r_min=%lld r_max=%lld s_min=%lld s_max=%lld part_fnv64=%08llx%08llx\n",
        (long long)global_r_min, (long long)global_r_max, (long long)global_s_min, (long long)global_s_max,
        (unsigned long long)pdig.hi, (unsigned long long)pdig.lo
    );
    printf(
        "join build_coll=%lld probe_steps=%lld matches=%lld misses=%lld\n",
        (long long)build_coll, (long long)probe_steps, (long long)matches, (long long)misses
    );
    printf(
        "agg active=%lld qual=%lld qty=%lld sum=%lld top_grp=%lld top_sum=%lld agg_fnv64=%08llx%08llx fnv64=%08llx%08llx\n",
        (long long)active, (long long)qual, (long long)tot_qty, (long long)tot_sum,
        (long long)top_grp, (long long)top_sum,
        (unsigned long long)adig.hi, (unsigned long long)adig.lo,
        (unsigned long long)grand.hi, (unsigned long long)grand.lo
    );

    free(head); free(nxt);
    free(rk); free(rd); free(rv); free(rtk); free(rtd); free(rtv); free(rpk); free(rpd); free(rpv);
    free(sk); free(sr); free(sq); free(sd); free(stk); free(str); free(stq); free(std);
    free(spk); free(spr); free(spq); free(spd);
    return 0;
}
