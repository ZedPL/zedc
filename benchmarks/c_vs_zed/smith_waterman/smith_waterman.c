/*
 * Bioinformatics Smith-Waterman Local Sequence Alignment Benchmark (C99 Reference).
 *
 * Aligns `N * 16` deterministic 128-residue protein sequence pairs (1x: N=1, 8x: N=8)
 * using Gotoh affine gap penalties (gap_open=11, gap_ext=1), the symmetric 20x20
 * BLOSUM62 substitution matrix, and full 3-state (H/E/F) local traceback with
 * 64-bit FNV-1a verification over scores, coordinates, lengths, and edit paths.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define SEQ_LEN 128
#define ALPHABET 20
#define GAP_OPEN 11
#define GAP_EXT 1
#define NEG_INF (-1000000000)

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

/* Standard symmetric 20x20 BLOSUM62 matrix (A R N D C Q E G H I L K M F P S T W Y V). */
static const int BLOSUM62[ALPHABET * ALPHABET] = {
     4, -1, -2, -2,  0, -1, -1,  0, -2, -1, -1, -1, -1, -2, -1,  1,  0, -3, -2,  0,
    -1,  5,  0, -2, -3,  1,  0, -2,  0, -3, -2,  2, -1, -3, -2, -1, -1, -3, -2, -3,
    -2,  0,  6,  1, -3,  0,  0,  0,  1, -3, -3,  0, -2, -3, -2,  1,  0, -4, -2, -3,
    -2, -2,  1,  6, -3,  0,  2, -1, -1, -3, -4, -1, -3, -3, -1,  0, -1, -4, -3, -3,
     0, -3, -3, -3,  9, -3, -4, -3, -3, -1, -1, -3, -1, -2, -3, -1, -1, -2, -2, -1,
    -1,  1,  0,  0, -3,  5,  2, -2,  0, -3, -2,  1,  0, -3, -1,  0, -1, -2, -1, -2,
    -1,  0,  0,  2, -4,  2,  5, -2,  0, -3, -3,  1, -2, -3, -1,  0, -1, -3, -2, -2,
     0, -2,  0, -1, -3, -2, -2,  6, -2, -4, -4, -2, -3, -3, -2,  0, -2, -2, -3, -3,
    -2,  0,  1, -1, -3,  0,  0, -2,  8, -3, -3, -1, -2, -1, -2, -1, -2, -2,  2, -3,
    -1, -3, -3, -3, -1, -3, -3, -4, -3,  4,  2, -3,  1,  0, -3, -2, -1, -3, -1,  3,
    -1, -2, -3, -4, -1, -2, -3, -4, -3,  2,  4, -2,  2,  0, -3, -2, -1, -2, -1,  1,
    -1,  2,  0, -1, -3,  1,  1, -2, -1, -3, -2,  5, -1, -3, -1,  0, -1, -3, -2, -2,
    -1, -1, -2, -3, -1,  0, -2, -3, -2,  1,  2, -1,  5,  0, -2, -1, -1, -1, -1,  1,
    -2, -3, -3, -3, -2, -3, -3, -3, -1,  0,  0, -3,  0,  6, -4, -2, -2,  1,  3, -1,
    -1, -2, -2, -1, -3, -1, -1, -2, -2, -3, -3, -1, -2, -4,  7, -1, -1, -4, -3, -2,
     1, -1,  1,  0, -1,  0,  0,  0, -1, -2, -2,  0, -1, -2, -1,  4,  1, -3, -2, -2,
     0, -1,  0, -1, -1, -1, -1, -2, -2, -1, -1, -1, -1, -2, -1,  1,  5, -2, -2,  0,
    -3, -3, -4, -4, -2, -2, -3, -2, -2, -3, -2, -3, -1,  1, -4, -3, -2, 11,  2, -3,
    -2, -2, -2, -3, -2, -1, -2, -3,  2, -1, -1, -2, -1,  3, -3, -2, -2,  2,  7, -1,
     0, -3, -3, -3, -1, -2, -2, -3, -3,  3,  1, -2,  1, -1, -2, -2,  0, -3, -1,  4
};

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static inline uint32_t rng_next(uint32_t s) {
    return (uint32_t)((uint64_t)s * 1664525ULL + 1013904223ULL);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return (acc > 0) ? (int)acc : def_val;
}

static void generate_pair(int pair_idx, int *seq_a, int *seq_b) {
    uint32_t rng = (uint32_t)((uint64_t)(pair_idx + 1) * 2654435761ULL ^ 0x9E3779B9ULL);
    for (int i = 0; i < SEQ_LEN; i++) {
        rng = rng_next(rng);
        seq_a[i] = (int)((rng >> 16) % ALPHABET);
    }

    int src = (pair_idx % 17) - 8;
    for (int j = 0; j < SEQ_LEN; j++) {
        rng = rng_next(rng);
        int roll = (int)((rng >> 16) % 100);
        if (src >= 0 && src < SEQ_LEN) {
            if (roll < 56) {
                seq_b[j] = seq_a[src];
                src += 1;
            } else if (roll < 78) {
                rng = rng_next(rng);
                int delta = 1 + (int)((rng >> 16) % (ALPHABET - 1));
                seq_b[j] = (seq_a[src] + delta) % ALPHABET;
                src += 1;
            } else if (roll < 89) {
                /* Insertion in seq_b (gap in seq_a). */
                rng = rng_next(rng);
                seq_b[j] = (int)((rng >> 16) % ALPHABET);
            } else {
                /* Deletion in seq_b (gap in seq_b): skip 1-2 residues in seq_a. */
                rng = rng_next(rng);
                int skip = 1 + (int)((rng >> 16) % 2);
                src += skip;
                if (src < SEQ_LEN) {
                    seq_b[j] = seq_a[src];
                    src += 1;
                } else {
                    rng = rng_next(rng);
                    seq_b[j] = (int)((rng >> 16) % ALPHABET);
                }
            }
        } else {
            rng = rng_next(rng);
            seq_b[j] = (int)((rng >> 16) % ALPHABET);
            src += 1;
        }
    }
}

typedef struct {
    int best_score;
    int best_i;
    int best_j;
    int aln_len;
    int matches;
    int gaps;
    uint64_t fnv64;
} PairResult;

static PairResult align_pair(
    const int *seq_a,
    const int *seq_b,
    int *h_prev,
    int *h_curr,
    int *f_row,
    int *tb,
    uint64_t hash_in
) {
    for (int j = 0; j <= SEQ_LEN; j++) {
        h_prev[j] = 0;
        f_row[j] = NEG_INF;
    }

    int best_score = 0;
    int best_i = 0;
    int best_j = 0;

    for (int i = 1; i <= SEQ_LEN; i++) {
        int a_res = seq_a[i - 1];
        int row_off = (i - 1) * SEQ_LEN;
        int e_val = NEG_INF;
        h_curr[0] = 0;

        for (int j = 1; j <= SEQ_LEN; j++) {
            int b_res = seq_b[j - 1];
            int sub = BLOSUM62[a_res * ALPHABET + b_res];

            int e_open = h_curr[j - 1] - GAP_OPEN;
            int e_ext = e_val - GAP_EXT;
            int e_is_ext = (e_ext >= e_open) ? 1 : 0;
            e_val = e_is_ext ? e_ext : e_open;

            int f_open = h_prev[j] - GAP_OPEN;
            int f_ext = f_row[j] - GAP_EXT;
            int f_is_ext = (f_ext >= f_open) ? 1 : 0;
            int f_val = f_is_ext ? f_ext : f_open;
            f_row[j] = f_val;

            int diag = h_prev[j - 1] + sub;
            int h_val = 0;
            int dir = 0;
            if (diag > h_val) {
                h_val = diag;
                dir = 1;
            }
            if (e_val > h_val) {
                h_val = e_val;
                dir = 2;
            }
            if (f_val > h_val) {
                h_val = f_val;
                dir = 3;
            }

            h_curr[j] = h_val;
            tb[row_off + (j - 1)] = dir | (e_is_ext << 2) | (f_is_ext << 3);

            if (h_val > best_score) {
                best_score = h_val;
                best_i = i;
                best_j = j;
            }
        }

        for (int j = 0; j <= SEQ_LEN; j++) {
            h_prev[j] = h_curr[j];
        }
    }

    /* Full 3-state Gotoh local traceback from (best_i, best_j). */
    int ti = best_i;
    int tj = best_j;
    int state = 0;
    int aln_len = 0;
    int matches = 0;
    int gaps = 0;
    uint64_t h = hash_in;

    h = fnv64_u32(h, (uint32_t)best_score);
    h = fnv64_u32(h, (uint32_t)best_i);
    h = fnv64_u32(h, (uint32_t)best_j);

    while (ti > 0 && tj > 0) {
        int code = tb[(ti - 1) * SEQ_LEN + (tj - 1)];
        if (state == 0) {
            int dir = code & 3;
            if (dir == 0) {
                break;
            } else if (dir == 1) {
                aln_len += 1;
                if (seq_a[ti - 1] == seq_b[tj - 1]) {
                    matches += 1;
                }
                h = fnv64_byte(h, 1u);
                ti -= 1;
                tj -= 1;
            } else if (dir == 2) {
                aln_len += 1;
                gaps += 1;
                h = fnv64_byte(h, 2u);
                state = ((code & 4) != 0) ? 1 : 0;
                tj -= 1;
            } else {
                aln_len += 1;
                gaps += 1;
                h = fnv64_byte(h, 3u);
                state = ((code & 8) != 0) ? 2 : 0;
                ti -= 1;
            }
        } else if (state == 1) {
            aln_len += 1;
            gaps += 1;
            h = fnv64_byte(h, 2u);
            state = ((code & 4) != 0) ? 1 : 0;
            tj -= 1;
        } else {
            aln_len += 1;
            gaps += 1;
            h = fnv64_byte(h, 3u);
            state = ((code & 8) != 0) ? 2 : 0;
            ti -= 1;
        }
    }

    h = fnv64_u32(h, (uint32_t)aln_len);
    h = fnv64_u32(h, (uint32_t)matches);
    h = fnv64_u32(h, (uint32_t)gaps);

    PairResult res;
    res.best_score = best_score;
    res.best_i = best_i;
    res.best_j = best_j;
    res.aln_len = aln_len;
    res.matches = matches;
    res.gaps = gaps;
    res.fnv64 = h;
    return res;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_pairs = scale * 16;

    int *seq_a = (int *)malloc((size_t)SEQ_LEN * sizeof(int));
    int *seq_b = (int *)malloc((size_t)SEQ_LEN * sizeof(int));
    int *h_prev = (int *)malloc((size_t)(SEQ_LEN + 1) * sizeof(int));
    int *h_curr = (int *)malloc((size_t)(SEQ_LEN + 1) * sizeof(int));
    int *f_row = (int *)malloc((size_t)(SEQ_LEN + 1) * sizeof(int));
    int *tb = (int *)malloc((size_t)(SEQ_LEN * SEQ_LEN) * sizeof(int));
    if (!seq_a || !seq_b || !h_prev || !h_curr || !f_row || !tb) {
        free(seq_a);
        free(seq_b);
        free(h_prev);
        free(h_curr);
        free(f_row);
        free(tb);
        return 1;
    }

    int max_score = 0;
    int64_t sum_scores = 0;
    int64_t sum_aln_len = 0;
    int64_t total_matches = 0;
    int64_t total_gaps = 0;
    uint64_t fnv64 = FNV64_OFFSET;

    for (int p = 0; p < num_pairs; p++) {
        generate_pair(p, seq_a, seq_b);
        PairResult r = align_pair(seq_a, seq_b, h_prev, h_curr, f_row, tb, fnv64);
        if (r.best_score > max_score) {
            max_score = r.best_score;
        }
        sum_scores += (int64_t)r.best_score;
        sum_aln_len += (int64_t)r.aln_len;
        total_matches += (int64_t)r.matches;
        total_gaps += (int64_t)r.gaps;
        fnv64 = r.fnv64;
    }

    free(seq_a);
    free(seq_b);
    free(h_prev);
    free(h_curr);
    free(f_row);
    free(tb);

    printf("smith_waterman scale=%d pairs=%d seq_len=%d gap_open=%d gap_ext=%d\n",
           scale, num_pairs, SEQ_LEN, GAP_OPEN, GAP_EXT);
    printf("result max_score=%d sum_scores=%lld sum_aln_len=%lld total_matches=%lld total_gaps=%lld fnv64=%016llx\n",
           max_score,
           (long long)sum_scores,
           (long long)sum_aln_len,
           (long long)total_matches,
           (long long)total_gaps,
           (unsigned long long)fnv64);
    return 0;
}
