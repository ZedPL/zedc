/* SA-IS Linear-Time Suffix Array + Burrows-Wheeler Transform + FM-Index Backward Search
 * (C99 Reference). Pure deterministic computation, bit-exact parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GENOME_LEN 65536
#define ALPHABET 5
#define OCC_SHIFT 6
#define OCC_STEP 64
#define SA_SHIFT 4
#define SA_MASK 15
#define BASE_ROUNDS 3
#define QUERIES_PER_ROUND 4096
#define MAX_LOCATE 4
#define LF_VERIFY_LEN 512

static inline uint32_t xorshift32(uint32_t x) {
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return x;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static inline int is_lms(const uint8_t *t, int i) {
    return i > 0 && t[i] == 1 && t[i - 1] == 0;
}

static void get_buckets(const int *cnt, int *bkt, int k, int end) {
    int sum = 0;
    if (end) {
        for (int c = 0; c < k; c++) {
            sum += cnt[c];
            bkt[c] = sum - 1;
        }
    } else {
        for (int c = 0; c < k; c++) {
            bkt[c] = sum;
            sum += cnt[c];
        }
    }
}

static void induce_sort(const int *s, int *sa, const uint8_t *t,
                        const int *cnt, int *bkt, int n, int k) {
    get_buckets(cnt, bkt, k, 0);
    for (int i = 0; i < n; i++) {
        int j = sa[i] - 1;
        if (j >= 0 && t[j] == 0) {
            int c = s[j];
            sa[bkt[c]++] = j;
        }
    }
    get_buckets(cnt, bkt, k, 1);
    for (int i = n - 1; i >= 0; i--) {
        int j = sa[i] - 1;
        if (j >= 0 && t[j] == 1) {
            int c = s[j];
            sa[bkt[c]--] = j;
        }
    }
}

static int lms_equal(const int *s, const uint8_t *t, int n, int a, int b) {
    for (int d = 0; d < n; d++) {
        if (s[a + d] != s[b + d] || t[a + d] != t[b + d]) return 0;
        if (d > 0 && (is_lms(t, a + d) || is_lms(t, b + d))) return 1;
    }
    return 1;
}

static void sais_build(const int *s, int *sa, int n, int k) {
    uint8_t *t = (uint8_t *)malloc((size_t)n);
    int *cnt = (int *)calloc((size_t)k, sizeof(int));
    int *bkt = (int *)malloc((size_t)k * sizeof(int));

    t[n - 1] = 1;
    for (int i = n - 2; i >= 0; i--) {
        if (s[i] < s[i + 1]) {
            t[i] = 1;
        } else if (s[i] > s[i + 1]) {
            t[i] = 0;
        } else {
            t[i] = t[i + 1];
        }
    }
    for (int i = 0; i < n; i++) cnt[s[i]]++;
    for (int i = 0; i < n; i++) sa[i] = -1;

    get_buckets(cnt, bkt, k, 1);
    for (int i = 1; i < n; i++) {
        if (is_lms(t, i)) {
            int c = s[i];
            sa[bkt[c]--] = i;
        }
    }
    induce_sort(s, sa, t, cnt, bkt, n, k);

    int n1 = 0;
    for (int i = 0; i < n; i++) {
        if (is_lms(t, sa[i])) sa[n1++] = sa[i];
    }
    for (int i = n1; i < n; i++) sa[i] = -1;

    int name = 0;
    int prev = -1;
    for (int i = 0; i < n1; i++) {
        int pos = sa[i];
        int diff = (prev == -1) ? 1 : !lms_equal(s, t, n, prev, pos);
        if (diff) {
            name++;
            prev = pos;
        }
        sa[n1 + (pos >> 1)] = name - 1;
    }

    int *s1 = (int *)malloc((size_t)n1 * sizeof(int));
    int *sa1 = (int *)malloc((size_t)n1 * sizeof(int));
    int j = 0;
    for (int i = n1; i < n; i++) {
        if (sa[i] >= 0) s1[j++] = sa[i];
    }

    if (name < n1) {
        sais_build(s1, sa1, n1, name);
    } else {
        for (int i = 0; i < n1; i++) sa1[s1[i]] = i;
    }

    int *lms_pos = s1;
    j = 0;
    for (int i = 1; i < n; i++) {
        if (is_lms(t, i)) lms_pos[j++] = i;
    }

    for (int i = 0; i < n; i++) sa[i] = -1;
    get_buckets(cnt, bkt, k, 1);
    for (int i = n1 - 1; i >= 0; i--) {
        int p = lms_pos[sa1[i]];
        int c = s[p];
        sa[bkt[c]--] = p;
    }
    induce_sort(s, sa, t, cnt, bkt, n, k);

    free(sa1);
    free(s1);
    free(bkt);
    free(cnt);
    free(t);
}

static void gen_genome(int *text, int n, uint32_t seed) {
    uint32_t rng = seed ? seed : 1U;
    int body = n - 1;
    int i = 0;
    while (i < body) {
        rng = xorshift32(rng);
        if (i >= 256 && (rng & 7U) == 0U && i + 96 < body) {
            rng = xorshift32(rng);
            int copy_len = 64 + (int)(rng & 63U);
            if (i + copy_len > body) copy_len = body - i;
            rng = xorshift32(rng);
            int span = i - copy_len;
            int src = span > 0 ? (int)(rng % (uint32_t)span) : 0;
            for (int k = 0; k < copy_len; k++) {
                rng = xorshift32(rng);
                int sym = text[src + k];
                if ((rng & 31U) == 0U) sym = (sym & 3) + 1;
                text[i + k] = sym;
            }
            i += copy_len;
        } else if ((rng & 15U) == 1U && i + 48 < body) {
            int motif_len = 6 + (int)((rng >> 4) & 7U);
            int reps = 4 + (int)((rng >> 8) & 3U);
            int motif[16];
            for (int m = 0; m < motif_len; m++) {
                rng = xorshift32(rng);
                motif[m] = 1 + (int)(rng & 3U);
            }
            for (int r = 0; r < reps && i < body; r++) {
                for (int m = 0; m < motif_len && i < body; m++) {
                    text[i++] = motif[m];
                }
            }
        } else {
            int v = (int)(rng & 15U);
            int sym = v < 4 ? 1 : (v < 9 ? 2 : (v < 13 ? 3 : 4));
            text[i++] = sym;
        }
    }
    text[body] = 0;
}

static inline int fm_rank(const int *bwt, const int *occ, int sym, int pos) {
    int blk = pos >> OCC_SHIFT;
    int cnt = occ[blk * ALPHABET + sym];
    int start = blk << OCC_SHIFT;
    for (int i = start; i < pos; i++) {
        if (bwt[i] == sym) cnt++;
    }
    return cnt;
}

typedef struct {
    int64_t bwt_runs;
    int64_t primary_sum;
    int64_t lf_ok;
    int64_t matched;
    int64_t hits;
    int64_t located;
    int64_t lf_steps;
    uint64_t index_hash;
    uint64_t query_hash;
} BenchStats;

static void run_round(int r, int n, int *text, int *sa, int *bwt,
                      int *occ, int *sa_samp, BenchStats *st) {
    uint32_t seed = 2463534242U ^ (uint32_t)((r + 1) * 2654435761U);
    gen_genome(text, n, seed);
    sais_build(text, sa, n, ALPHABET);

    int c_tbl[ALPHABET + 1];
    int freq[ALPHABET];
    for (int c = 0; c < ALPHABET; c++) freq[c] = 0;

    int n_blks = (n >> OCC_SHIFT) + 1;
    int runs = 0;
    int prev_sym = -1;
    int primary = 0;

    for (int i = 0; i < n; i++) {
        if ((i & (OCC_STEP - 1)) == 0) {
            int base = (i >> OCC_SHIFT) * ALPHABET;
            for (int c = 0; c < ALPHABET; c++) occ[base + c] = freq[c];
        }
        int s_pos = sa[i];
        if ((i & SA_MASK) == 0) sa_samp[i >> SA_SHIFT] = s_pos;
        if (s_pos == 0) primary = i;
        int sym = s_pos > 0 ? text[s_pos - 1] : 0;
        bwt[i] = sym;
        freq[sym]++;
        if (sym != prev_sym) {
            runs++;
            prev_sym = sym;
        }
    }
    {
        int last_base = (n_blks - 1) * ALPHABET;
        for (int c = 0; c < ALPHABET; c++) occ[last_base + c] = freq[c];
    }
    c_tbl[0] = 0;
    for (int c = 0; c < ALPHABET; c++) c_tbl[c + 1] = c_tbl[c] + freq[c];

    st->bwt_runs += (int64_t)runs;
    st->primary_sum += (int64_t)primary;

    for (int i = 0; i < n; i += 16) {
        st->index_hash = fnv64_step(st->index_hash, (int64_t)sa[i] * 7 + (int64_t)bwt[i]);
    }

    int row = 0;
    for (int k = 0; k < LF_VERIFY_LEN; k++) {
        int sym = bwt[row];
        if (sym == text[n - 2 - k]) st->lf_ok++;
        row = c_tbl[sym] + fm_rank(bwt, occ, sym, row);
    }

    uint32_t qrng = seed ^ 0x9E3779B9U;
    int pat[32];
    int max_origin = n - 40;
    for (int q = 0; q < QUERIES_PER_ROUND; q++) {
        qrng = xorshift32(qrng);
        int qlen = 12 + (int)(qrng & 15U);
        qrng = xorshift32(qrng);
        int origin = (int)(qrng % (uint32_t)max_origin);
        for (int k = 0; k < qlen; k++) pat[k] = text[origin + k];
        if ((q & 3) == 3) {
            int mid = qlen >> 1;
            pat[mid] = (pat[mid] & 3) + 1;
        }

        int lo = 0;
        int hi = n;
        for (int p = qlen - 1; p >= 0 && lo < hi; p--) {
            int sym = pat[p];
            lo = c_tbl[sym] + fm_rank(bwt, occ, sym, lo);
            hi = c_tbl[sym] + fm_rank(bwt, occ, sym, hi);
        }

        int cnt = hi > lo ? hi - lo : 0;
        st->query_hash = fnv64_step(st->query_hash, (int64_t)cnt * 131 + (int64_t)lo);
        if (cnt > 0) {
            st->matched++;
            st->hits += (int64_t)cnt;
            int lim = cnt < MAX_LOCATE ? cnt : MAX_LOCATE;
            for (int m = 0; m < lim; m++) {
                int cur = lo + m;
                int steps = 0;
                while ((cur & SA_MASK) != 0) {
                    int sym = bwt[cur];
                    cur = c_tbl[sym] + fm_rank(bwt, occ, sym, cur);
                    steps++;
                }
                int pos = sa_samp[cur >> SA_SHIFT] + steps;
                if (pos >= n) pos -= n;
                if (pos + qlen <= n && text[pos] == pat[0] &&
                    text[pos + qlen - 1] == pat[qlen - 1]) {
                    st->located++;
                }
                st->lf_steps += (int64_t)steps;
                st->query_hash = fnv64_step(st->query_hash, (int64_t)pos);
            }
        }
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000) scale = (int)v;
    }
    int rounds = BASE_ROUNDS * scale;
    int n = GENOME_LEN;
    int n_blks = (n >> OCC_SHIFT) + 1;
    int n_samp = (n >> SA_SHIFT) + 1;

    int *text = (int *)malloc((size_t)n * sizeof(int));
    int *sa = (int *)malloc((size_t)n * sizeof(int));
    int *bwt = (int *)malloc((size_t)n * sizeof(int));
    int *occ = (int *)malloc((size_t)(n_blks * ALPHABET) * sizeof(int));
    int *sa_samp = (int *)malloc((size_t)n_samp * sizeof(int));

    BenchStats st;
    memset(&st, 0, sizeof(st));
    st.index_hash = 14695981039346656037ULL;
    st.query_hash = 14695981039346656037ULL;

    for (int r = 0; r < rounds; r++) {
        run_round(r, n, text, sa, bwt, occ, sa_samp, &st);
    }

    int64_t total_q = (int64_t)rounds * (int64_t)QUERIES_PER_ROUND;
    int64_t total_lf = (int64_t)rounds * (int64_t)LF_VERIFY_LEN;
    printf("bio_sais_bwt_fm_search scale=%d n=%d rounds=%d queries=%lld\n",
           scale, n, rounds, (long long)total_q);
    printf("index bwt_runs=%lld primary_sum=%lld lf_verify=%lld/%lld\n",
           (long long)st.bwt_runs, (long long)st.primary_sum,
           (long long)st.lf_ok, (long long)total_lf);
    printf("search matched=%lld hits=%lld located=%lld lf_steps=%lld\n",
           (long long)st.matched, (long long)st.hits,
           (long long)st.located, (long long)st.lf_steps);
    printf("result index_fnv64=%016llx query_fnv64=%016llx\n",
           (unsigned long long)st.index_hash, (unsigned long long)st.query_hash);

    free(sa_samp);
    free(occ);
    free(bwt);
    free(sa);
    free(text);
    return 0;
}
