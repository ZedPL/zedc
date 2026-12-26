/* FM-Index Burrows-Wheeler Backward Exact Seed Search + Banded Affine-Gap
 * Gotoh / Smith-Waterman Local Alignment Benchmark (C99 Reference).
 * Pure deterministic computation, bit-exact parity with Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define REF_LEN 32768
#define OCC_STEP 32
#define OCC_SHIFT 5
#define OCC_MASK 31
#define OCC_BUCKETS ((REF_LEN >> OCC_SHIFT) + 1)
#define SA_STEP 8
#define SA_SHIFT 3
#define SA_MASK 7
#define SA_SAMP_LEN ((REF_LEN >> SA_SHIFT) + 1)

#define BASE_READS 2048
#define READ_LEN 96
#define N_SEEDS 4
#define SEED_LEN 12
#define MAX_HITS_PER_SEED 4
#define MAX_CANDS 6
#define PAD 16
#define MAX_TLEN (READ_LEN + 2 * PAD)
#define BAND 16

#define MATCH_SCORE 2
#define MISMATCH_PEN 4
#define GAP_OPEN 6
#define GAP_EXT 1
#define GAP_OE (GAP_OPEN + GAP_EXT)
#define NEG_INF (-1000000)

typedef struct {
    int ref[REF_LEN];
    int bwt[REF_LEN];
    int c_tbl[5];
    int occ[OCC_BUCKETS * 4];
    int sa_samp[SA_SAMP_LEN];
    int sa_rounds;
} FmIndex;

typedef struct {
    int score;
    int end_i;
    int end_j;
    int cells;
} SwRes;

static inline int imax2(int a, int b) { return a > b ? a : b; }
static inline int imin2(int a, int b) { return a < b ? a : b; }

static inline uint32_t rng_next(uint32_t *st) {
    *st = (*st * 1664525U + 1013904223U);
    return *st;
}

static inline uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static void build_reference(int *ref) {
    uint32_t st = 314159265U;
    for (int i = 0; i < REF_LEN - 1; i++) {
        uint32_t r = rng_next(&st);
        ref[i] = (int)((r >> 16) & 3U) + 1;
    }
    ref[REF_LEN - 1] = 0;
    /* Inject 64 short 32-bp interspersed repeats to exercise multi-hit FM intervals */
    for (int rep = 0; rep < 64; rep++) {
        uint32_t r1 = rng_next(&st);
        uint32_t r2 = rng_next(&st);
        int src = (int)((r1 >> 16) % (REF_LEN - 64));
        int dst = (int)((r2 >> 16) % (REF_LEN - 64));
        if (src != dst) {
            for (int k = 0; k < 32; k++) {
                ref[dst + k] = ref[src + k];
            }
        }
    }
}

static void build_fm_index(FmIndex *fm) {
    int n = REF_LEN;
    int *sa = (int *)malloc((size_t)n * sizeof(int));
    int *tmp = (int *)malloc((size_t)n * sizeof(int));
    int *rk = (int *)malloc((size_t)n * sizeof(int));
    int *nrk = (int *)malloc((size_t)n * sizeof(int));
    int *cnt = (int *)malloc((size_t)(n + 8) * sizeof(int));

    for (int i = 0; i < n; i++) {
        sa[i] = i;
        rk[i] = fm->ref[i] + 1;
    }
    int classes = 6;
    int rounds = 0;

    for (int k = 1; k < n; k <<= 1) {
        rounds++;
        for (int c = 0; c < classes; c++) cnt[c] = 0;
        for (int i = 0; i < n; i++) {
            int key2 = (i + k < n) ? rk[i + k] : 0;
            cnt[key2]++;
        }
        int sum = 0;
        for (int c = 0; c < classes; c++) {
            int v = cnt[c];
            cnt[c] = sum;
            sum += v;
        }
        for (int i = 0; i < n; i++) {
            int key2 = (i + k < n) ? rk[i + k] : 0;
            tmp[cnt[key2]++] = i;
        }

        for (int c = 0; c < classes; c++) cnt[c] = 0;
        for (int i = 0; i < n; i++) {
            cnt[rk[tmp[i]]]++;
        }
        sum = 0;
        for (int c = 0; c < classes; c++) {
            int v = cnt[c];
            cnt[c] = sum;
            sum += v;
        }
        for (int i = 0; i < n; i++) {
            int idx = tmp[i];
            sa[cnt[rk[idx]]++] = idx;
        }

        nrk[sa[0]] = 1;
        int cls = 1;
        for (int p = 1; p < n; p++) {
            int cur = sa[p];
            int prv = sa[p - 1];
            int c1 = rk[cur];
            int p1 = rk[prv];
            int c2 = (cur + k < n) ? rk[cur + k] : 0;
            int p2 = (prv + k < n) ? rk[prv + k] : 0;
            if (c1 != p1 || c2 != p2) {
                cls++;
            }
            nrk[cur] = cls;
        }
        for (int i = 0; i < n; i++) rk[i] = nrk[i];
        classes = cls + 1;
        if (cls == n) break;
    }
    fm->sa_rounds = rounds;

    int freq[5] = {0, 0, 0, 0, 0};
    int run[4] = {0, 0, 0, 0};
    for (int i = 0; i < n; i++) {
        if ((i & OCC_MASK) == 0) {
            int b = (i >> OCC_SHIFT) * 4;
            fm->occ[b + 0] = run[0];
            fm->occ[b + 1] = run[1];
            fm->occ[b + 2] = run[2];
            fm->occ[b + 3] = run[3];
        }
        if ((i & SA_MASK) == 0) {
            fm->sa_samp[i >> SA_SHIFT] = sa[i];
        }
        int s = sa[i];
        int ch = (s == 0) ? fm->ref[n - 1] : fm->ref[s - 1];
        fm->bwt[i] = ch;
        freq[ch]++;
        if (ch >= 1 && ch <= 4) {
            run[ch - 1]++;
        }
    }
    int last_b = (n >> OCC_SHIFT) * 4;
    fm->occ[last_b + 0] = run[0];
    fm->occ[last_b + 1] = run[1];
    fm->occ[last_b + 2] = run[2];
    fm->occ[last_b + 3] = run[3];

    int acc = 0;
    for (int c = 0; c < 5; c++) {
        fm->c_tbl[c] = acc;
        acc += freq[c];
    }

    free(sa);
    free(tmp);
    free(rk);
    free(nrk);
    free(cnt);
}

static inline int fm_occ(const FmIndex *fm, int sym, int pos) {
    int blk = pos >> OCC_SHIFT;
    int base = blk << OCC_SHIFT;
    int cnt = fm->occ[blk * 4 + (sym - 1)];
    for (int i = base; i < pos; i++) {
        if (fm->bwt[i] == sym) cnt++;
    }
    return cnt;
}

static inline int fm_locate(const FmIndex *fm, int sa_idx, int64_t *lf_steps_out) {
    int cur = sa_idx;
    int steps = 0;
    while ((cur & SA_MASK) != 0) {
        int ch = fm->bwt[cur];
        if (ch == 0) {
            *lf_steps_out += (int64_t)steps;
            return steps;
        }
        cur = fm->c_tbl[ch] + fm_occ(fm, ch, cur);
        steps++;
    }
    *lf_steps_out += (int64_t)steps;
    int pos = fm->sa_samp[cur >> SA_SHIFT] + steps;
    if (pos >= REF_LEN) pos -= REF_LEN;
    return pos;
}

static void generate_read(const int *ref, uint32_t *st, int *q) {
    uint32_t mr = rng_next(st);
    int mode = (int)((mr >> 16) & 15U);
    if (mode < 13) {
        uint32_t lr = rng_next(st);
        int orig = (int)((lr >> 16) % (REF_LEN - READ_LEN - 16)) + 8;
        int ri = orig;
        for (int qi = 0; qi < READ_LEN; qi++) {
            uint32_t er = rng_next(st);
            int ev = (int)((er >> 16) & 63U);
            if (ev == 0) {
                if (ri + 1 < REF_LEN - 2) ri++;
                q[qi] = ref[ri];
                if (ri + 1 < REF_LEN - 1) ri++;
            } else if (ev == 1) {
                uint32_t br = rng_next(st);
                q[qi] = (int)((br >> 16) & 3U) + 1;
            } else if (ev < 5) {
                uint32_t sr = rng_next(st);
                int delta = (int)((sr >> 16) % 3U) + 1;
                q[qi] = ((ref[ri] - 1 + delta) & 3) + 1;
                if (ri + 1 < REF_LEN - 1) ri++;
            } else {
                q[qi] = ref[ri];
                if (ri + 1 < REF_LEN - 1) ri++;
            }
        }
    } else {
        for (int qi = 0; qi < READ_LEN; qi++) {
            uint32_t br = rng_next(st);
            q[qi] = (int)((br >> 16) & 3U) + 1;
        }
    }
}

static SwRes banded_gotoh_sw(
    const int *q,
    int qlen,
    const int *ref,
    int win_start,
    int tlen,
    int shift,
    int *h_row,
    int *v_row
) {
    for (int j = 0; j <= tlen; j++) {
        h_row[j] = 0;
        v_row[j] = NEG_INF;
    }
    int best_score = 0;
    int best_i = 0;
    int best_j = 0;
    int cells = 0;

    for (int i = 1; i <= qlen; i++) {
        int j_lo = imax2(1, i + shift - BAND);
        int j_hi = imin2(tlen, i + shift + BAND);
        if (j_lo > j_hi) continue;
        int qb = q[i - 1];
        int diag = h_row[j_lo - 1];
        int h_left = 0;
        int f_cur = NEG_INF;

        for (int j = j_lo; j <= j_hi; j++) {
            int h_up = h_row[j];
            int v_up = v_row[j];
            int v_new = imax2(h_up - GAP_OE, v_up - GAP_EXT);
            int f_new = imax2(h_left - GAP_OE, f_cur - GAP_EXT);
            int tb = ref[win_start + j - 1];
            int sub = diag + ((qb == tb) ? MATCH_SCORE : -MISMATCH_PEN);
            int m1 = imax2(sub, v_new);
            int m2 = imax2(m1, f_new);
            int h_new = (m2 > 0) ? m2 : 0;

            h_row[j] = h_new;
            v_row[j] = v_new;
            diag = h_up;
            h_left = h_new;
            f_cur = f_new;
            cells++;

            if (h_new > best_score) {
                best_score = h_new;
                best_i = i;
                best_j = j;
            }
        }
    }

    SwRes res;
    res.score = best_score;
    res.end_i = best_i;
    res.end_j = best_j;
    res.cells = cells;
    return res;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int n_reads = BASE_READS * scale;

    FmIndex *fm = (FmIndex *)calloc(1, sizeof(FmIndex));
    build_reference(fm->ref);
    build_fm_index(fm);

    int q[READ_LEN];
    int cands[MAX_CANDS];
    int h_row[MAX_TLEN + 1];
    int v_row[MAX_TLEN + 1];

    uint32_t rng = 987654321U;
    uint64_t csum = 14695981039346656037ULL;
    int64_t seed_hits = 0;
    int64_t lf_steps = 0;
    int64_t total_cands = 0;
    int64_t total_cells = 0;
    int64_t mapped_reads = 0;
    int64_t score_sum = 0;

    for (int r = 0; r < n_reads; r++) {
        generate_read(fm->ref, &rng, q);

        int n_cands = 0;
        int r_hits = 0;
        for (int s = 0; s < N_SEEDS; s++) {
            int soff = 6 + s * 24;
            int lo = 0;
            int hi = REF_LEN;
            for (int k = SEED_LEN - 1; k >= 0; k--) {
                int sym = q[soff + k];
                lo = fm->c_tbl[sym] + fm_occ(fm, sym, lo);
                hi = fm->c_tbl[sym] + fm_occ(fm, sym, hi);
                if (lo >= hi) break;
            }
            if (lo < hi) {
                int take = imin2(hi - lo, MAX_HITS_PER_SEED);
                r_hits += take;
                for (int h = 0; h < take; h++) {
                    int ref_pos = fm_locate(fm, lo + h, &lf_steps);
                    int cand = ref_pos - soff;
                    if (cand < 0) cand = 0;
                    if (cand > REF_LEN - 2) cand = REF_LEN - 2;
                    int dup = 0;
                    for (int ci = 0; ci < n_cands; ci++) {
                        int d = cands[ci] - cand;
                        if (d >= -4 && d <= 4) {
                            dup = 1;
                            break;
                        }
                    }
                    if (!dup && n_cands < MAX_CANDS) {
                        cands[n_cands++] = cand;
                    }
                }
            }
        }
        seed_hits += (int64_t)r_hits;
        total_cands += (int64_t)n_cands;

        int best_sc = 0;
        int best_pos = -1;
        int best_ei = 0;
        int best_ej = 0;
        for (int ci = 0; ci < n_cands; ci++) {
            int anchor = cands[ci];
            int win_start = imax2(0, anchor - PAD);
            int win_end = imin2(REF_LEN - 1, anchor + READ_LEN + PAD);
            int tlen = win_end - win_start;
            int shift = anchor - win_start;
            SwRes sw = banded_gotoh_sw(q, READ_LEN, fm->ref, win_start, tlen, shift, h_row, v_row);
            total_cells += (int64_t)sw.cells;
            int better = 0;
            if (sw.score > best_sc) {
                better = 1;
            } else if (sw.score == best_sc && sw.score > 0) {
                if (best_pos < 0 || anchor < best_pos) {
                    better = 1;
                }
            }
            if (better) {
                best_sc = sw.score;
                best_pos = anchor;
                best_ei = sw.end_i;
                best_ej = sw.end_j;
            }
        }

        if (best_sc >= 40) {
            mapped_reads++;
        }
        score_sum += (int64_t)best_sc;
        uint64_t upacked = ((uint64_t)(uint32_t)best_sc << 32) ^
                           ((uint64_t)(uint32_t)(best_pos + 1) << 16) ^
                           ((uint64_t)(uint32_t)best_ei << 8) ^
                           (uint64_t)(uint32_t)best_ej ^
                           ((uint64_t)(uint32_t)r_hits << 48) ^
                           ((uint64_t)(uint32_t)n_cands << 56);
        int64_t packed = (int64_t)upacked;
        csum = fnv64_step(csum, packed);
    }

    csum = fnv64_step(csum, seed_hits);
    csum = fnv64_step(csum, lf_steps);
    csum = fnv64_step(csum, total_cands);
    csum = fnv64_step(csum, total_cells);
    csum = fnv64_step(csum, mapped_reads);
    csum = fnv64_step(csum, score_sum);

    int ok = (fm->c_tbl[4] < REF_LEN && fm->sa_rounds > 0 && mapped_reads > 0) ? 1 : 0;
    printf("genome_smith_waterman_fm scale=%d ref=%d reads=%d read_len=%d band=%d sa_rounds=%d\n",
           scale, REF_LEN, n_reads, READ_LEN, BAND, fm->sa_rounds);
    printf("stats seed_hits=%lld lf_steps=%lld cands=%lld dp_cells=%lld mapped=%lld score_sum=%lld\n",
           (long long)seed_hits, (long long)lf_steps, (long long)total_cands,
           (long long)total_cells, (long long)mapped_reads, (long long)score_sum);
    printf("result ok=%d checksum=%016llx\n", ok, (unsigned long long)csum);

    free(fm);
    return 0;
}
