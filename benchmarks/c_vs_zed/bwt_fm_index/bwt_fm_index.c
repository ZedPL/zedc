/*
 * Burrows-Wheeler Transform + Suffix Array (doubling sort) + Checkpointed FM-Index
 * Backward Search Benchmark (ISO C99 reference).
 *
 * CLI: bwt_fm_index [scale]   (default scale = 1)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    ALPHA = 5,
    CK_SHIFT = 5,
    CK_MASK = 31,
    BASE_TEXT_LEN = 8192,
    BASE_QUERIES = 8000
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static inline uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static inline Fnv64 fnv_mix_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t lo1 = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t tlo = lo1 * 435u;
        uint64_t hi1 = ((uint64_t)h.hi * 435u + lo1 * 256u + (tlo >> 32)) & 0xFFFFFFFFu;
        h.hi = (uint32_t)hi1;
        h.lo = (uint32_t)(tlo & 0xFFFFFFFFu);
    }
    return h;
}

static void gen_text(int32_t *t, int text_len) {
    uint32_t s = 2463534242u;
    int pos = 0;
    while (pos < text_len) {
        uint32_t s1 = xorshift32(s);
        if (pos >= 64 && (s1 & 3u) == 0u) {
            uint32_t s2 = xorshift32(s1);
            uint32_t mask = (pos >= 512) ? 511u : 63u;
            int dist = 1 + (int)(s2 & mask);
            int rlen = 8 + (int)((s2 >> 10) & 15u);
            int end_p = pos + rlen;
            if (end_p > text_len) end_p = text_len;
            uint32_t sc = s2;
            while (pos < end_p) {
                sc = xorshift32(sc);
                if ((sc & 15u) == 0u) {
                    t[pos] = 1 + (int)((sc >> 4) & 3u);
                } else {
                    t[pos] = t[pos - dist];
                }
                pos++;
            }
            s = sc;
        } else {
            t[pos] = 1 + (int)((s1 >> 2) & 3u);
            pos++;
            s = s1;
        }
    }
    t[text_len] = 0;
}

static int build_sa(const int32_t *t, int n, int32_t *sa) {
    int32_t *sa2 = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    int32_t *rk = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    int32_t *rk2 = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    int32_t *cnt = (int32_t *)calloc((size_t)(n + 1), sizeof(int32_t));
    if (!sa2 || !rk || !rk2 || !cnt) {
        free(sa2);
        free(rk);
        free(rk2);
        free(cnt);
        return -1;
    }

    for (int i = 0; i < n; i++) cnt[t[i]]++;
    for (int c = 1; c < ALPHA; c++) cnt[c] += cnt[c - 1];
    for (int i = n - 1; i >= 0; i--) {
        int c = t[i];
        cnt[c]--;
        sa[cnt[c]] = i;
    }
    rk[sa[0]] = 0;
    int classes = 1;
    for (int i = 1; i < n; i++) {
        if (t[sa[i]] != t[sa[i - 1]]) classes++;
        rk[sa[i]] = classes - 1;
    }

    int rounds = 0;
    for (int k = 1; k < n && classes < n; k <<= 1) {
        for (int i = 0; i < n; i++) {
            int p = sa[i] - k;
            if (p < 0) p += n;
            sa2[i] = p;
        }
        for (int i = 0; i < classes; i++) cnt[i] = 0;
        for (int i = 0; i < n; i++) cnt[rk[sa2[i]]]++;
        for (int i = 1; i < classes; i++) cnt[i] += cnt[i - 1];
        for (int i = n - 1; i >= 0; i--) {
            int p = sa2[i];
            int r = rk[p];
            cnt[r]--;
            sa[cnt[r]] = p;
        }
        rk2[sa[0]] = 0;
        int new_cls = 1;
        for (int i = 1; i < n; i++) {
            int a = sa[i - 1];
            int b = sa[i];
            int a2 = a + k;
            if (a2 >= n) a2 -= n;
            int b2 = b + k;
            if (b2 >= n) b2 -= n;
            if (rk[a] != rk[b] || rk[a2] != rk[b2]) new_cls++;
            rk2[b] = new_cls - 1;
        }
        int32_t *tmp = rk;
        rk = rk2;
        rk2 = tmp;
        classes = new_cls;
        rounds++;
    }

    free(sa2);
    free(rk);
    free(rk2);
    free(cnt);
    return rounds;
}

static void build_fm(const int32_t *t, const int32_t *sa, int n,
                     int32_t *bwt, int32_t *c_tab, int32_t *occ_cp) {
    int32_t tot[ALPHA] = {0, 0, 0, 0, 0};
    for (int i = 0; i < n; i++) {
        int p = sa[i];
        int ch = (p == 0) ? t[n - 1] : t[p - 1];
        bwt[i] = ch;
        tot[ch]++;
    }
    c_tab[0] = 0;
    for (int c = 0; c < ALPHA; c++) {
        c_tab[c + 1] = c_tab[c] + tot[c];
    }
    int32_t cur[ALPHA] = {0, 0, 0, 0, 0};
    for (int i = 0; i <= n; i++) {
        if ((i & CK_MASK) == 0) {
            int base = (i >> CK_SHIFT) * ALPHA;
            for (int c = 0; c < ALPHA; c++) {
                occ_cp[base + c] = cur[c];
            }
        }
        if (i < n) {
            cur[bwt[i]]++;
        }
    }
}

static inline int occ_at(const int32_t *bwt, const int32_t *occ_cp, int c, int pos) {
    int blk = pos >> CK_SHIFT;
    int res = occ_cp[blk * ALPHA + c];
    int start = blk << CK_SHIFT;
    for (int j = start; j < pos; j++) {
        if (bwt[j] == c) res++;
    }
    return res;
}

static int verify_lf_roundtrip(const int32_t *t, const int32_t *bwt,
                               const int32_t *c_tab, const int32_t *occ_cp, int n) {
    if (t[n - 1] != 0) return 0;
    int row = 0;
    int ok = 1;
    for (int step = 0; step < n - 1; step++) {
        int idx = n - 2 - step;
        int ch = bwt[row];
        if (ch != t[idx]) ok = 0;
        row = c_tab[ch] + occ_at(bwt, occ_cp, ch, row);
    }
    if (bwt[row] != 0) ok = 0;
    return ok;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }
    int text_len = BASE_TEXT_LEN * scale;
    int n = text_len + 1;
    int num_queries = BASE_QUERIES * scale;
    int num_cp = (n >> CK_SHIFT) + 1;

    int32_t *t = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    int32_t *sa = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    int32_t *bwt = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    int32_t *occ_cp = (int32_t *)malloc((size_t)(num_cp * ALPHA) * sizeof(int32_t));
    int32_t c_tab[ALPHA + 1];
    if (!t || !sa || !bwt || !occ_cp) {
        free(t);
        free(sa);
        free(bwt);
        free(occ_cp);
        return 1;
    }

    gen_text(t, text_len);
    int rounds = build_sa(t, n, sa);
    build_fm(t, sa, n, bwt, c_tab, occ_cp);
    int lf_ok = verify_lf_roundtrip(t, bwt, c_tab, occ_cp, n);

    int bwt_runs = 1;
    for (int i = 1; i < n; i++) {
        if (bwt[i] != bwt[i - 1]) bwt_runs++;
    }

    Fnv64 chk = {3421674724u, 2216829733u};
    for (int i = 0; i < n; i++) {
        chk = fnv_mix_u32(chk, (uint32_t)sa[i]);
        chk = fnv_mix_u32(chk, (uint32_t)bwt[i]);
    }

    uint32_t qs = 3054198961u;
    int64_t total_hits = 0;
    int64_t matched_q = 0;
    int64_t max_hits = 0;
    int q_ok = 1;

    for (int q = 0; q < num_queries; q++) {
        uint32_t s1 = xorshift32(qs);
        int plen = 4 + (int)((s1 & 1023u) % 10u);
        uint32_t s2 = xorshift32(s1);
        int start = (int)(s2 % (uint32_t)(text_len - plen));
        int mutate = ((q & 3) == 0);
        uint32_t s3 = xorshift32(s2);
        int mut_pos = mutate ? (int)((s3 & 15u) % (uint32_t)plen) : -1;
        int mut_sym = 1 + (int)((s3 >> 4) & 3u);

        int lo = 0;
        int hi = n;
        for (int step = 0; step < plen && lo < hi; step++) {
            int j = plen - 1 - step;
            int ch = (j == mut_pos) ? mut_sym : t[start + j];
            lo = c_tab[ch] + occ_at(bwt, occ_cp, ch, lo);
            hi = c_tab[ch] + occ_at(bwt, occ_cp, ch, hi);
        }
        int hits = (hi > lo) ? (hi - lo) : 0;
        if (!mutate && hits < 1) q_ok = 0;
        total_hits += hits;
        if (hits > 0) matched_q++;
        if (hits > max_hits) max_hits = hits;
        chk = fnv_mix_u32(fnv_mix_u32(chk, (uint32_t)hits), (uint32_t)lo);
        qs = s3;
    }

    int ok = (rounds >= 0) && lf_ok && q_ok && (sa[0] == n - 1);
    printf("bench=bwt_fm_index scale=%d text_len=%d sa_rounds=%d bwt_runs=%d lf_roundtrip=%s\n",
           scale, n, rounds, bwt_runs, lf_ok ? "PASS" : "FAIL");
    printf("queries=%d matched=%lld total_hits=%lld max_hits=%lld check=%s\n",
           num_queries, (long long)matched_q, (long long)total_hits, (long long)max_hits,
           ok ? "PASS" : "FAIL");
    printf("fnv1a64=%08x%08x\n", chk.hi, chk.lo);

    free(t);
    free(sa);
    free(bwt);
    free(occ_cp);
    return ok ? 0 : 1;
}
