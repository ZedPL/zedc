/*
 * Smith-Waterman Affine-Gap (Gotoh) DNA Sequence Alignment DP Kernel (Strict C99).
 *
 * Deterministic workload (fixed xorshift32 seed, zero external inputs):
 *   - 64 homologous DNA sequence pairs (Q_LEN = 256, R_LEN = 256; 4,194,304 DP cells)
 *   - Kimura 2-parameter transition/transversion scoring (match=+4, transition=-2, transversion=-4)
 *   - Gotoh affine gap penalties (gap_open=6, gap_ext=2; penalty(k) = 6 + 2*(k-1))
 *   - Linear-row H/F recurrence with packed 4-bit traceback grid (reused scratch buffers)
 *   - Exact 3-state Gotoh traceback + independent alignment score verification on every pair
 *   - Split-32 64-bit FNV-1a checksum parity with Pure Zed (bio_smith_waterman_dp.zed)
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    Q_LEN = 256,
    R_LEN = 256,
    NUM_PAIRS = 64,
    SCORE_MATCH = 4,
    SCORE_TRANSITION = -2,
    SCORE_TRANSVERSION = -4,
    GAP_OPEN = 6,
    GAP_EXT = 2,
    NEG_INF = -100000000,
    TB_E_EXT = 4,
    TB_F_EXT = 8
};

static const uint32_t SEED_INIT = 8502026U;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;

typedef struct {
    int32_t score;
    int32_t best_i;
    int32_t best_j;
} Peak;

typedef struct {
    int32_t start_i;
    int32_t start_j;
    int32_t matches;
    int32_t mismatches;
    int32_t ins;
    int32_t dels;
    int32_t gaps;
    int32_t vscore;
} TraceStats;

static uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static uint64_t fnv64_mix_i64(uint64_t h, int64_t v) {
    return (h ^ (uint64_t)v) * FNV64_PRIME;
}

static int32_t sub_dna(int32_t a, int32_t b) {
    if (a == b) {
        return SCORE_MATCH;
    }
    if ((a ^ b) == 2) {
        return SCORE_TRANSITION;
    }
    return SCORE_TRANSVERSION;
}

static uint32_t gen_dna_pair(int32_t *qry, int32_t *ref, uint32_t seed) {
    uint32_t s = seed;
    for (int32_t j = 0; j < R_LEN; j++) {
        s = xorshift32(s);
        ref[j] = (int32_t)((s >> 3) & 3U);
    }

    s = xorshift32(s);
    int32_t r_start = 16 + (int32_t)((s >> 5) & 31U);
    int32_t q_start = 16 + (int32_t)((s >> 10) & 31U);
    int32_t raw_core = 144 + (int32_t)((s >> 15) & 31U);
    int32_t max_core = Q_LEN - 8 - q_start;
    int32_t core_len = (raw_core > max_core) ? max_core : raw_core;
    int32_t core_end = q_start + core_len;

    for (int32_t i = 0; i < q_start; i++) {
        s = xorshift32(s);
        qry[i] = (int32_t)((s >> 4) & 3U);
    }

    int32_t qi = q_start;
    int32_t ri = r_start;
    while (qi < core_end) {
        s = xorshift32(s);
        if (ri >= R_LEN) {
            qry[qi] = (int32_t)((s >> 6) & 3U);
            qi++;
        } else {
            uint32_t r = (s >> 8) & 255U;
            if (r < 28U) {
                int32_t alt = (ref[ri] + 1 + (int32_t)((s >> 16) % 3U)) & 3;
                qry[qi] = alt;
                qi++;
                ri++;
            } else if (r < 42U) {
                s = xorshift32(s);
                int32_t glen = 1 + (int32_t)((s >> 6) & 3U);
                for (int32_t g = 0; g < glen && qi < core_end; g++) {
                    s = xorshift32(s);
                    qry[qi] = (int32_t)((s >> 5) & 3U);
                    qi++;
                }
            } else if (r < 56U && ri + 1 < R_LEN) {
                s = xorshift32(s);
                int32_t glen = 1 + (int32_t)((s >> 6) & 3U);
                ri = (ri + glen < R_LEN) ? (ri + glen) : (R_LEN - 1);
            } else {
                qry[qi] = ref[ri];
                qi++;
                ri++;
            }
        }
    }

    while (qi < Q_LEN) {
        s = xorshift32(s);
        qry[qi] = (int32_t)((s >> 7) & 3U);
        qi++;
    }
    return s;
}

static Peak sw_gotoh_dp(
    const int32_t *qry,
    const int32_t *ref,
    int32_t *h_row,
    int32_t *f_row,
    int32_t *tb
) {
    for (int32_t j = 0; j <= R_LEN; j++) {
        h_row[j] = 0;
        f_row[j] = NEG_INF;
    }

    int32_t best_score = 0;
    int32_t best_i = 0;
    int32_t best_j = 0;

    for (int32_t i = 1; i <= Q_LEN; i++) {
        int32_t qb = qry[i - 1];
        int32_t h_diag = 0;
        int32_t h_left = 0;
        int32_t e_val = NEG_INF;
        int32_t row_off = (i - 1) * R_LEN;

        for (int32_t j = 1; j <= R_LEN; j++) {
            int32_t h_up = h_row[j];
            int32_t f_up = f_row[j];

            int32_t e_open = h_left - GAP_OPEN;
            int32_t e_ext = e_val - GAP_EXT;
            int32_t e_new = (e_ext >= e_open) ? e_ext : e_open;
            int32_t e_flag = (e_ext >= e_open) ? TB_E_EXT : 0;

            int32_t f_open = h_up - GAP_OPEN;
            int32_t f_ext = f_up - GAP_EXT;
            int32_t f_new = (f_ext >= f_open) ? f_ext : f_open;
            int32_t f_flag = (f_ext >= f_open) ? TB_F_EXT : 0;

            int32_t diag = h_diag + sub_dna(qb, ref[j - 1]);
            int32_t h_new = 0;
            int32_t h_src = 0;
            if (diag > h_new) {
                h_new = diag;
                h_src = 1;
            }
            if (e_new > h_new) {
                h_new = e_new;
                h_src = 2;
            }
            if (f_new > h_new) {
                h_new = f_new;
                h_src = 3;
            }

            h_row[j] = h_new;
            f_row[j] = f_new;
            tb[row_off + (j - 1)] = h_src + e_flag + f_flag;

            if (h_new > best_score) {
                best_score = h_new;
                best_i = i;
                best_j = j;
            }

            h_diag = h_up;
            h_left = h_new;
            e_val = e_new;
        }
    }

    Peak pk = {best_score, best_i, best_j};
    return pk;
}

static TraceStats sw_traceback_verify(
    const int32_t *qry,
    const int32_t *ref,
    const int32_t *tb,
    Peak pk
) {
    int32_t ci = pk.best_i;
    int32_t cj = pk.best_j;
    int32_t state = 0;
    int32_t matches = 0;
    int32_t mismatches = 0;
    int32_t ins = 0;
    int32_t dels = 0;
    int32_t gaps = 0;
    int32_t vscore = 0;

    while (ci > 0 && cj > 0 && state >= 0) {
        int32_t code = tb[(ci - 1) * R_LEN + (cj - 1)];
        if (state == 0) {
            int32_t src = code & 3;
            if (src == 0) {
                state = -1;
            } else if (src == 1) {
                int32_t qa = qry[ci - 1];
                int32_t rb = ref[cj - 1];
                vscore += sub_dna(qa, rb);
                if (qa == rb) {
                    matches++;
                } else {
                    mismatches++;
                }
                ci--;
                cj--;
            } else if (src == 2) {
                state = 1;
            } else {
                state = 2;
            }
        } else if (state == 1) {
            dels++;
            if ((code & TB_E_EXT) != 0) {
                vscore -= GAP_EXT;
            } else {
                vscore -= GAP_OPEN;
                gaps++;
                state = 0;
            }
            cj--;
        } else {
            ins++;
            if ((code & TB_F_EXT) != 0) {
                vscore -= GAP_EXT;
            } else {
                vscore -= GAP_OPEN;
                gaps++;
                state = 0;
            }
            ci--;
        }
    }

    TraceStats st = {ci, cj, matches, mismatches, ins, dels, gaps, vscore};
    return st;
}

int main(void) {
    int32_t *qry = (int32_t *)malloc((size_t)Q_LEN * sizeof(int32_t));
    int32_t *ref = (int32_t *)malloc((size_t)R_LEN * sizeof(int32_t));
    int32_t *h_row = (int32_t *)malloc((size_t)(R_LEN + 1) * sizeof(int32_t));
    int32_t *f_row = (int32_t *)malloc((size_t)(R_LEN + 1) * sizeof(int32_t));
    int32_t *tb = (int32_t *)malloc((size_t)(Q_LEN * R_LEN) * sizeof(int32_t));
    if (!qry || !ref || !h_row || !f_row || !tb) {
        free(qry);
        free(ref);
        free(h_row);
        free(f_row);
        free(tb);
        return 1;
    }

    uint32_t seed = SEED_INIT;
    int64_t total_score = 0;
    int64_t max_score = 0;
    int64_t total_matches = 0;
    int64_t total_mismatches = 0;
    int64_t total_gaps = 0;
    int64_t total_gap_bases = 0;
    int64_t verified = 0;
    uint64_t chk = FNV64_OFFSET;

    for (int32_t p = 0; p < NUM_PAIRS; p++) {
        seed = gen_dna_pair(qry, ref, seed);
        Peak pk = sw_gotoh_dp(qry, ref, h_row, f_row, tb);
        TraceStats ts = sw_traceback_verify(qry, ref, tb, pk);

        total_score += pk.score;
        if (pk.score > max_score) {
            max_score = pk.score;
        }
        total_matches += ts.matches;
        total_mismatches += ts.mismatches;
        total_gaps += ts.gaps;
        total_gap_bases += ts.ins + ts.dels;
        if (ts.vscore == pk.score && pk.score > 0) {
            verified++;
        }

        chk = fnv64_mix_i64(chk, pk.score);
        chk = fnv64_mix_i64(chk, ts.start_i);
        chk = fnv64_mix_i64(chk, ts.start_j);
        chk = fnv64_mix_i64(chk, pk.best_i);
        chk = fnv64_mix_i64(chk, pk.best_j);
        chk = fnv64_mix_i64(chk, ts.matches);
        chk = fnv64_mix_i64(chk, ts.mismatches);
        chk = fnv64_mix_i64(chk, ts.ins);
        chk = fnv64_mix_i64(chk, ts.dels);
        chk = fnv64_mix_i64(chk, ts.gaps);
    }

    int64_t all_ok = (verified == NUM_PAIRS && total_score > 0) ? 1 : 0;
    printf(
        "bio_smith_waterman_dp pairs=%d qlen=%d rlen=%d total_score=%" PRId64
        " max_score=%" PRId64 " matches=%" PRId64 " mismatches=%" PRId64
        " gaps=%" PRId64 " gap_bases=%" PRId64 " verified=%" PRId64 "/%d"
        " ok=%" PRId64 " checksum=%016" PRIx64 "\n",
        NUM_PAIRS,
        Q_LEN,
        R_LEN,
        total_score,
        max_score,
        total_matches,
        total_mismatches,
        total_gaps,
        total_gap_bases,
        verified,
        NUM_PAIRS,
        all_ok,
        chk
    );

    free(qry);
    free(ref);
    free(h_row);
    free(f_row);
    free(tb);
    return all_ok ? 0 : 1;
}
