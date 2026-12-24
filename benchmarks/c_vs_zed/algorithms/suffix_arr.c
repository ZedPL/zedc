#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum {
    BASE_N = 4096,
    RAW_N_MIN = 256,
    ALPHABET = 256,
    LCG_SEED = 13371337,
    LCG_MUL = 1103515245,
    LCG_ADD = 12345,
    LCG_MASK = 2147483647,
    BASE_A = 65,
    BASE_C = 67,
    BASE_G = 71,
    BASE_T = 84
};

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static inline int lcg_next(int s) {
    return (int)(((int64_t)s * (int64_t)LCG_MUL + (int64_t)LCG_ADD) & (int64_t)LCG_MASK);
}

static inline int dna_base(int code) {
    switch (code & 3) {
        case 0: return BASE_A;
        case 1: return BASE_C;
        case 2: return BASE_G;
        default: return BASE_T;
    }
}

static inline int mutate_base(int ch) {
    if (ch == BASE_A) return BASE_C;
    if (ch == BASE_C) return BASE_G;
    if (ch == BASE_G) return BASE_T;
    return BASE_A;
}

static inline uint64_t fnv64_step(uint64_t h, uint32_t v) {
    h ^= (uint64_t)v;
    return h * FNV64_PRIME;
}

static uint64_t fnv64_array(const int *a, int n) {
    uint64_t h = FNV64_OFFSET;
    for (int i = 0; i < n; i++) {
        h = fnv64_step(h, (uint32_t)a[i]);
    }
    return h;
}

static uint64_t fnv64_combine(uint64_t a, uint64_t b, uint64_t c) {
    uint64_t h = FNV64_OFFSET;
    h = fnv64_step(h, (uint32_t)(a >> 32));
    h = fnv64_step(h, (uint32_t)(a & 0xffffffffU));
    h = fnv64_step(h, (uint32_t)(b >> 32));
    h = fnv64_step(h, (uint32_t)(b & 0xffffffffU));
    h = fnv64_step(h, (uint32_t)(c >> 32));
    h = fnv64_step(h, (uint32_t)(c & 0xffffffffU));
    return h;
}

static void build_corpus(int *text, int n) {
    int s = LCG_SEED;
    for (int i = 0; i < n; i++) {
        s = lcg_next(s);
        if (i >= 64 && ((i >> 4) & 3) == 3) {
            int src = i - 32 - (((i >> 6) * 17) & 31);
            if (((s >> 16) & 15) == 0) {
                text[i] = dna_base((s >> 8) & 3);
            } else {
                text[i] = text[src];
            }
        } else {
            text[i] = dna_base((s >> 16) & 3);
        }
    }
}

static void build_suffix_array(const int *text, int n, int *sa, int *tmp_sa, int *rk, int *tmp_rk, int *cnt) {
    for (int c = 0; c < ALPHABET; c++) cnt[c] = 0;
    for (int i = 0; i < n; i++) cnt[text[i]]++;
    for (int c = 1; c < ALPHABET; c++) cnt[c] += cnt[c - 1];
    for (int i = n - 1; i >= 0; i--) {
        int c = text[i];
        cnt[c]--;
        sa[cnt[c]] = i;
    }

    rk[sa[0]] = 1;
    int classes = 1;
    for (int i = 1; i < n; i++) {
        if (text[sa[i]] != text[sa[i - 1]]) classes++;
        rk[sa[i]] = classes;
    }

    for (int k = 1; k < n && classes < n; k *= 2) {
        int p = 0;
        for (int i = n - k; i < n; i++) {
            tmp_sa[p++] = i;
        }
        for (int j = 0; j < n; j++) {
            if (sa[j] >= k) {
                tmp_sa[p++] = sa[j] - k;
            }
        }

        for (int c = 0; c <= classes; c++) cnt[c] = 0;
        for (int i = 0; i < n; i++) cnt[rk[tmp_sa[i]]]++;
        for (int c = 1; c <= classes; c++) cnt[c] += cnt[c - 1];
        for (int i = n - 1; i >= 0; i--) {
            int idx = tmp_sa[i];
            int c = rk[idx];
            cnt[c]--;
            sa[cnt[c]] = idx;
        }

        tmp_rk[sa[0]] = 1;
        int new_classes = 1;
        for (int i = 1; i < n; i++) {
            int cur = sa[i];
            int prev = sa[i - 1];
            int c2 = (cur + k < n) ? rk[cur + k] : 0;
            int p2 = (prev + k < n) ? rk[prev + k] : 0;
            if (rk[cur] != rk[prev] || c2 != p2) new_classes++;
            tmp_rk[cur] = new_classes;
        }

        int *swap_p = rk;
        rk = tmp_rk;
        tmp_rk = swap_p;
        classes = new_classes;
    }
}

static void build_kasai_lcp(const int *text, const int *sa, int n, int *rank, int *lcp,
                            int *max_lcp_out, int64_t *lcp_sum_out) {
    for (int i = 0; i < n; i++) {
        rank[sa[i]] = i;
        lcp[i] = 0;
    }
    int h = 0;
    int max_lcp = 0;
    int64_t lcp_sum = 0;
    for (int i = 0; i < n; i++) {
        int r = rank[i];
        if (r > 0) {
            int j = sa[r - 1];
            while (i + h < n && j + h < n && text[i + h] == text[j + h]) {
                h++;
            }
            lcp[r] = h;
            if (h > max_lcp) max_lcp = h;
            lcp_sum += (int64_t)h;
            if (h > 0) h--;
        } else {
            h = 0;
        }
    }
    *max_lcp_out = max_lcp;
    *lcp_sum_out = lcp_sum;
}

static int verify_sa_lcp(const int *text, const int *sa, const int *lcp, const int *rank, int n) {
    for (int i = 0; i < n; i++) {
        int s = sa[i];
        if (s < 0 || s >= n || rank[s] != i) return 0;
    }
    for (int i = 1; i < n; i++) {
        int p = sa[i - 1];
        int c = sa[i];
        int l = lcp[i];
        if (l < 0 || p + l > n || c + l > n) return 0;
        if (p + l < n) {
            if (c + l >= n || text[p + l] >= text[c + l]) return 0;
        }
    }
    return 1;
}

static int cmp_suffix_pat(const int *text, int n, int suf, int pat_pos, int plen, int mut_idx, int mut_ch) {
    for (int j = 0; j < plen; j++) {
        if (suf + j >= n) return -1;
        int a = text[suf + j];
        int b = (j == mut_idx) ? mut_ch : text[pat_pos + j];
        if (a < b) return -1;
        if (a > b) return 1;
    }
    return 0;
}

static int lower_bound_sa(const int *text, const int *sa, int n, int pat_pos, int plen,
                          int mut_idx, int mut_ch) {
    int lo = 0;
    int hi = n;
    while (lo < hi) {
        int mid = lo + ((hi - lo) >> 1);
        if (cmp_suffix_pat(text, n, sa[mid], pat_pos, plen, mut_idx, mut_ch) < 0) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static int upper_bound_sa(const int *text, const int *sa, int n, int pat_pos, int plen,
                          int mut_idx, int mut_ch) {
    int lo = 0;
    int hi = n;
    while (lo < hi) {
        int mid = lo + ((hi - lo) >> 1);
        if (cmp_suffix_pat(text, n, sa[mid], pat_pos, plen, mut_idx, mut_ch) <= 0) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

typedef struct {
    int64_t total_matches;
    int hit_queries;
    uint64_t qry_fnv;
} QueryRes;

static QueryRes run_queries(const int *text, const int *sa, int n, int n_queries) {
    QueryRes res = {0, 0, FNV64_OFFSET};
    for (int q = 0; q < n_queries; q++) {
        int kind = q & 3;
        int plen = (kind == 3) ? (3 + (q % 3)) : (4 + (q % 9));
        int span = n - plen;
        int pat_pos = (q * 997 + 13) % span;
        int mut_idx = (kind == 1) ? (plen >> 1) : -1;
        int mut_ch = (kind == 1) ? mutate_base(text[pat_pos + mut_idx]) : 0;
        int lo = lower_bound_sa(text, sa, n, pat_pos, plen, mut_idx, mut_ch);
        int hi = upper_bound_sa(text, sa, n, pat_pos, plen, mut_idx, mut_ch);
        int cnt = hi - lo;
        res.total_matches += (int64_t)cnt;
        if (cnt > 0) res.hit_queries++;
        res.qry_fnv = fnv64_step(res.qry_fnv, (uint32_t)cnt);
    }
    return res;
}

int main(int argc, char **argv) {
    int arg = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) arg = v;
    }
    int n = (arg >= RAW_N_MIN) ? arg : (BASE_N * arg);
    int scale = (arg >= RAW_N_MIN) ? (n / BASE_N) : arg;
    int n_queries = n / 16;
    int cnt_cap = (n + 1 > ALPHABET) ? (n + 1) : ALPHABET;

    int *text = (int *)malloc((size_t)n * sizeof(int));
    int *sa = (int *)malloc((size_t)n * sizeof(int));
    int *tmp_sa = (int *)malloc((size_t)n * sizeof(int));
    int *rk = (int *)malloc((size_t)n * sizeof(int));
    int *tmp_rk = (int *)malloc((size_t)n * sizeof(int));
    int *cnt = (int *)malloc((size_t)cnt_cap * sizeof(int));
    int *rank = (int *)malloc((size_t)n * sizeof(int));
    int *lcp = (int *)malloc((size_t)n * sizeof(int));
    if (!text || !sa || !tmp_sa || !rk || !tmp_rk || !cnt || !rank || !lcp) {
        fprintf(stderr, "allocation failed\n");
        free(text);
        free(sa);
        free(tmp_sa);
        free(rk);
        free(tmp_rk);
        free(cnt);
        free(rank);
        free(lcp);
        return 1;
    }

    int64_t t0 = now_ns();
    build_corpus(text, n);
    build_suffix_array(text, n, sa, tmp_sa, rk, tmp_rk, cnt);
    int max_lcp = 0;
    int64_t lcp_sum = 0;
    build_kasai_lcp(text, sa, n, rank, lcp, &max_lcp, &lcp_sum);
    int verified = verify_sa_lcp(text, sa, lcp, rank, n);
    QueryRes qres = run_queries(text, sa, n, n_queries);
    uint64_t sa_fnv = fnv64_array(sa, n);
    uint64_t lcp_fnv = fnv64_array(lcp, n);
    uint64_t all_fnv = fnv64_combine(sa_fnv, lcp_fnv, qres.qry_fnv);
    int64_t t1 = now_ns();

    printf("bench=suffix_arr scale=%d n=%d queries=%d max_lcp=%d lcp_sum=%lld "
           "total_matches=%lld hit_queries=%d verified=%d\n",
           scale, n, n_queries, max_lcp, (long long)lcp_sum,
           (long long)qres.total_matches, qres.hit_queries, verified);
    printf("result sa_fnv=%016llx lcp_fnv=%016llx qry_fnv=%016llx all_fnv=%016llx\n",
           (unsigned long long)sa_fnv, (unsigned long long)lcp_fnv,
           (unsigned long long)qres.qry_fnv, (unsigned long long)all_fnv);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));

    free(text);
    free(sa);
    free(tmp_sa);
    free(rk);
    free(tmp_rk);
    free(cnt);
    free(rank);
    free(lcp);
    return (verified == 1) ? 0 : 1;
}
