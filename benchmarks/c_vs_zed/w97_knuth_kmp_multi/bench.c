/*
 * Bit-Exact C99 Benchmark: Multi-Pattern Knuth-Morris-Pratt (KMP) Prefix-Function
 * Substring Search running 64 deterministic patterns across a 512 KiB pseudo-DNA text.
 *
 * Bit-exact counterpart to `bench.zed` (`PortCaps = []`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    TEXT_LEN = 524288,
    NUM_PATTERNS = 64,
    MAX_PAT_LEN = 16,
    LCG_MASK = 2147483647,
    SEED_TEXT = 246813579,
    SEED_PAT = 975318642
};

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static void generate_dna_text(int *text) {
    int64_t sd = SEED_TEXT;
    for (int i = 0; i < TEXT_LEN; ++i) {
        sd = lcg_next(sd);
        if ((i & 63) < 12) {
            text[i] = ((i >> 6) + (i & 3)) & 3;
        } else {
            text[i] = (int)((sd >> 16) & 3);
        }
    }
}

static int64_t generate_pattern(int p, int64_t sd, int *pat, int *out_len) {
    int pat_len = 5 + (p & 7);
    if (p < 32) {
        for (int j = 0; j < pat_len; ++j) {
            sd = lcg_next(sd);
            pat[j] = (int)((sd >> 16) & 3);
        }
    } else {
        int period = 2 + (p & 3);
        for (int j = 0; j < period; ++j) {
            sd = lcg_next(sd);
            pat[j] = (int)((sd >> 16) & 3);
        }
        for (int j = period; j < pat_len - 1; ++j) {
            pat[j] = pat[j - period];
        }
        sd = lcg_next(sd);
        pat[pat_len - 1] = (int)((sd >> 16) & 3);
    }
    *out_len = pat_len;
    return sd;
}

static int64_t compute_prefix_function(const int *pat, int pat_len, int *pi) {
    pi[0] = 0;
    int64_t pi_sum = 0;
    for (int i = 1; i < pat_len; ++i) {
        int k = pi[i - 1];
        while (k > 0 && pat[k] != pat[i]) {
            k = pi[k - 1];
        }
        if (pat[k] == pat[i]) {
            k += 1;
        }
        pi[i] = k;
        pi_sum += (int64_t)k;
    }
    return pi_sum;
}

typedef struct {
    int64_t matches;
    int64_t pos_sum;
} SearchRes;

static SearchRes kmp_search(const int *text, const int *pat, const int *pi, int pat_len) {
    int q = 0;
    int64_t matches = 0;
    int64_t pos_sum = 0;
    for (int i = 0; i < TEXT_LEN; ++i) {
        int ch = text[i];
        while (q > 0 && pat[q] != ch) {
            q = pi[q - 1];
        }
        if (pat[q] == ch) {
            q += 1;
        }
        if (q == pat_len) {
            matches += 1;
            pos_sum += (int64_t)(i - pat_len + 1);
            q = pi[q - 1];
        }
    }
    SearchRes res;
    res.matches = matches;
    res.pos_sum = pos_sum;
    return res;
}

int main(void) {
    int *text = (int *)malloc((size_t)TEXT_LEN * sizeof(int));
    if (!text) {
        return 1;
    }
    generate_dna_text(text);

    int pat[MAX_PAT_LEN];
    int pi[MAX_PAT_LEN];
    int64_t sd = SEED_PAT;
    int64_t total_pi_sum = 0;
    int64_t total_matches = 0;
    int64_t total_pos_sum = 0;

    for (int p = 0; p < NUM_PATTERNS; ++p) {
        int pat_len = 0;
        sd = generate_pattern(p, sd, pat, &pat_len);
        total_pi_sum += compute_prefix_function(pat, pat_len, pi);
        SearchRes r = kmp_search(text, pat, pi, pat_len);
        total_matches += r.matches;
        total_pos_sum += r.pos_sum;
    }

    printf("w97_knuth_kmp_multi text_bytes=%d patterns=%d pi_sum=%lld matches=%lld pos_sum=%lld\n",
           TEXT_LEN,
           NUM_PATTERNS,
           (long long)total_pi_sum,
           (long long)total_matches,
           (long long)total_pos_sum);

    free(text);
    return 0;
}
