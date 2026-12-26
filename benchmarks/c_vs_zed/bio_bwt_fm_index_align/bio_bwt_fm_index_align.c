/*
 * Burrows-Wheeler Transform + FM-Index (C-Table & Occ-Checkpoint) Exact and
 * 1-Mismatch Seed Alignment over Synthetic DNA Reads (C99).
 *
 * Bit-exact C99 counterpart to `bio_bwt_fm_index_align.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    REF_LEN = 8192,
    N_TOT = 8193,
    READ_LEN = 24,
    BASE_READS = 6400,
    OCC_STEP = 64,
    SA_STEP = 16,
    NUM_REPEATS = 32,
    REPEAT_LEN = 32,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    GENOME_SEED = 246813579,
    READ_SEED = 975318642
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t n_tot;
    int64_t sa_rounds;
    int64_t primary_idx;
    int64_t *bwt;
    int64_t *c_tab;
    int64_t *occ;
    int64_t *sa_samp;
} FmIndex;

typedef struct {
    int64_t exact_cnt;
    int64_t mm1_cnt;
    int64_t best_l;
    int64_t best_mpos;
} AlignHit;

typedef struct {
    int64_t exact_reads;
    int64_t exact_hits;
    int64_t mm1_reads;
    int64_t mm1_hits;
    int64_t unmapped_reads;
    int64_t loc_sum;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)M31;
}

static inline U64 fnv_init(void) {
    U64 h = {FNV_INIT_HI, FNV_INIT_LO};
    return h;
}

static inline U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t nh = (h.hi * 435ULL + ((x * 435ULL) >> 32) + ((x & 16777215ULL) << 8)) & M32;
        h.hi = nh;
        h.lo = (x * 435ULL) & M32;
    }
    return h;
}

static int64_t *xcalloc_i64(size_t n) {
    int64_t *p = (int64_t *)calloc(n > 0 ? n : 1, sizeof(int64_t));
    if (!p) {
        fprintf(stderr, "oom\n");
        exit(2);
    }
    return p;
}

static int64_t *build_genome(void) {
    int64_t *g = xcalloc_i64((size_t)N_TOT);
    int64_t seed = GENOME_SEED;
    for (int64_t i = 0; i < REF_LEN; ++i) {
        seed = lcg_next(seed);
        g[i] = 1 + ((seed >> 16) & 3);
    }
    int64_t span = REF_LEN - 64;
    for (int64_t m = 0; m < NUM_REPEATS; ++m) {
        seed = lcg_next(seed);
        int64_t src = (seed >> 8) % span;
        seed = lcg_next(seed);
        int64_t dst = (seed >> 8) % span;
        for (int64_t j = 0; j < REPEAT_LEN; ++j) {
            g[dst + j] = g[src + j];
        }
    }
    g[REF_LEN] = 0;
    return g;
}

static int64_t *build_sa(const int64_t *genome, int64_t n, int64_t *out_rounds) {
    int64_t *sa = xcalloc_i64((size_t)n);
    int64_t *tmp_sa = xcalloc_i64((size_t)n);
    int64_t *rank = xcalloc_i64((size_t)n);
    int64_t *new_rank = xcalloc_i64((size_t)n);
    int64_t *cnt = xcalloc_i64((size_t)n + 8);
    int64_t *off = xcalloc_i64((size_t)n + 8);

    for (int64_t i = 0; i < n; ++i) {
        sa[i] = i;
        rank[i] = genome[i];
    }

    int64_t classes = 5;
    int64_t k = 1;
    int64_t rounds = 0;

    while (k < n && classes < n) {
        /* Pass 1: counting sort by second key rank[(i + k) % n] */
        for (int64_t c = 0; c < classes; ++c) {
            cnt[c] = 0;
        }
        for (int64_t i = 0; i < n; ++i) {
            int64_t pos = i + k;
            if (pos >= n) {
                pos -= n;
            }
            cnt[rank[pos]] += 1;
        }
        int64_t acc = 0;
        for (int64_t c = 0; c < classes; ++c) {
            off[c] = acc;
            acc += cnt[c];
        }
        for (int64_t i = 0; i < n; ++i) {
            int64_t pos = i + k;
            if (pos >= n) {
                pos -= n;
            }
            int64_t key = rank[pos];
            int64_t p = off[key];
            tmp_sa[p] = i;
            off[key] = p + 1;
        }

        /* Pass 2: stable counting sort tmp_sa by first key rank[tmp_sa[i]] */
        for (int64_t c = 0; c < classes; ++c) {
            cnt[c] = 0;
        }
        for (int64_t i = 0; i < n; ++i) {
            cnt[rank[tmp_sa[i]]] += 1;
        }
        acc = 0;
        for (int64_t c = 0; c < classes; ++c) {
            off[c] = acc;
            acc += cnt[c];
        }
        for (int64_t i = 0; i < n; ++i) {
            int64_t idx = tmp_sa[i];
            int64_t key = rank[idx];
            int64_t p = off[key];
            sa[p] = idx;
            off[key] = p + 1;
        }

        /* Re-rank equivalence classes */
        new_rank[sa[0]] = 0;
        int64_t cls = 1;
        for (int64_t i = 1; i < n; ++i) {
            int64_t prev = sa[i - 1];
            int64_t curr = sa[i];
            int64_t pk = prev + k;
            if (pk >= n) {
                pk -= n;
            }
            int64_t ck = curr + k;
            if (ck >= n) {
                ck -= n;
            }
            if (rank[prev] != rank[curr] || rank[pk] != rank[ck]) {
                cls += 1;
            }
            new_rank[curr] = cls - 1;
        }

        int64_t *swap_r = rank;
        rank = new_rank;
        new_rank = swap_r;
        classes = cls;
        rounds += 1;
        k *= 2;
    }

    free(tmp_sa);
    free(rank);
    free(new_rank);
    free(cnt);
    free(off);
    *out_rounds = rounds;
    return sa;
}

static FmIndex build_fm_index(const int64_t *genome, int64_t n) {
    int64_t sa_rounds = 0;
    int64_t *sa = build_sa(genome, n, &sa_rounds);

    int64_t n_chk = (n / OCC_STEP) + 1;
    int64_t n_samp = (n + SA_STEP - 1) / SA_STEP;

    FmIndex fm;
    fm.n_tot = n;
    fm.sa_rounds = sa_rounds;
    fm.primary_idx = -1;
    fm.bwt = xcalloc_i64((size_t)n);
    fm.c_tab = xcalloc_i64(5);
    fm.occ = xcalloc_i64((size_t)(n_chk * 4));
    fm.sa_samp = xcalloc_i64((size_t)n_samp);

    int64_t c_cnt[5] = {0, 0, 0, 0, 0};

    for (int64_t i = 0; i < n; ++i) {
        if ((i % OCC_STEP) == 0) {
            int64_t base = (i / OCC_STEP) * 4;
            fm.occ[base + 0] = c_cnt[1];
            fm.occ[base + 1] = c_cnt[2];
            fm.occ[base + 2] = c_cnt[3];
            fm.occ[base + 3] = c_cnt[4];
        }
        int64_t s = sa[i];
        if ((i % SA_STEP) == 0) {
            fm.sa_samp[i / SA_STEP] = s;
        }
        int64_t ch = (s == 0) ? genome[n - 1] : genome[s - 1];
        fm.bwt[i] = ch;
        c_cnt[ch] += 1;
        if (s == 0) {
            fm.primary_idx = i;
        }
    }

    fm.c_tab[0] = 0;
    fm.c_tab[1] = c_cnt[0];
    fm.c_tab[2] = fm.c_tab[1] + c_cnt[1];
    fm.c_tab[3] = fm.c_tab[2] + c_cnt[2];
    fm.c_tab[4] = fm.c_tab[3] + c_cnt[3];

    free(sa);
    return fm;
}

static inline int64_t fm_occ(const FmIndex *fm, int64_t c, int64_t idx) {
    int64_t blk = idx / OCC_STEP;
    int64_t start = blk * OCC_STEP;
    int64_t cnt = fm->occ[blk * 4 + (c - 1)];
    for (int64_t j = start; j < idx; ++j) {
        if (fm->bwt[j] == c) {
            cnt += 1;
        }
    }
    return cnt;
}

static int64_t fm_locate(const FmIndex *fm, int64_t pos) {
    int64_t steps = 0;
    while ((pos % SA_STEP) != 0) {
        int64_t c = fm->bwt[pos];
        if (c == 0) {
            pos = 0;
        } else {
            pos = fm->c_tab[c] + fm_occ(fm, c, pos);
        }
        steps += 1;
    }
    return (fm->sa_samp[pos / SA_STEP] + steps) % fm->n_tot;
}

static void fm_exact_range(
    const FmIndex *fm,
    const int64_t *read,
    int64_t start_pos,
    int64_t end_pos,
    int64_t l,
    int64_t r,
    int64_t *out_l,
    int64_t *out_r
) {
    for (int64_t p = end_pos - 1; p >= start_pos && l < r; --p) {
        int64_t c = read[p];
        l = fm->c_tab[c] + fm_occ(fm, c, l);
        r = fm->c_tab[c] + fm_occ(fm, c, r);
    }
    *out_l = l;
    *out_r = r;
}

static AlignHit align_read(const FmIndex *fm, const int64_t *read) {
    int64_t suf_l[READ_LEN + 1];
    int64_t suf_r[READ_LEN + 1];
    suf_l[READ_LEN] = 0;
    suf_r[READ_LEN] = fm->n_tot;

    int64_t cur_l = 0;
    int64_t cur_r = fm->n_tot;
    for (int64_t step = 0; step < READ_LEN; ++step) {
        int64_t p = READ_LEN - 1 - step;
        if (cur_l < cur_r) {
            int64_t c = read[p];
            cur_l = fm->c_tab[c] + fm_occ(fm, c, cur_l);
            cur_r = fm->c_tab[c] + fm_occ(fm, c, cur_r);
        }
        suf_l[p] = cur_l;
        suf_r[p] = cur_r;
    }

    if (suf_l[0] < suf_r[0]) {
        AlignHit hit = {suf_r[0] - suf_l[0], 0, suf_l[0], -1};
        return hit;
    }

    int64_t mm1_cnt = 0;
    int64_t best_l = -1;
    int64_t best_mpos = -1;

    for (int64_t step = 0; step < READ_LEN; ++step) {
        int64_t p = READ_LEN - 1 - step;
        int64_t sl = suf_l[p + 1];
        int64_t sr = suf_r[p + 1];
        if (sl < sr) {
            int64_t orig = read[p];
            for (int64_t alt = 1; alt <= 4; ++alt) {
                if (alt != orig) {
                    int64_t l1 = fm->c_tab[alt] + fm_occ(fm, alt, sl);
                    int64_t r1 = fm->c_tab[alt] + fm_occ(fm, alt, sr);
                    if (l1 < r1) {
                        int64_t l2 = l1;
                        int64_t r2 = r1;
                        fm_exact_range(fm, read, 0, p, l1, r1, &l2, &r2);
                        if (l2 < r2) {
                            if (best_l < 0) {
                                best_l = l2;
                                best_mpos = p;
                            }
                            mm1_cnt += (r2 - l2);
                        }
                    }
                }
            }
        }
    }

    AlignHit hit = {0, mm1_cnt, best_l, best_mpos};
    return hit;
}

static int64_t gen_read(const int64_t *genome, int64_t *rd, int64_t seed, int64_t kind) {
    int64_t max_pos = REF_LEN - READ_LEN;
    if (kind < 9) {
        seed = lcg_next(seed);
        int64_t pos = (seed >> 8) % max_pos;
        for (int64_t j = 0; j < READ_LEN; ++j) {
            rd[j] = genome[pos + j];
        }
        if (kind >= 4 && kind <= 7) {
            seed = lcg_next(seed);
            int64_t mpos = (seed >> 10) % READ_LEN;
            int64_t delta = 1 + ((seed >> 20) % 3);
            rd[mpos] = 1 + ((rd[mpos] - 1 + delta) % 4);
        } else if (kind == 8) {
            int64_t half = READ_LEN / 2;
            seed = lcg_next(seed);
            int64_t mpos1 = (seed >> 10) % half;
            int64_t d1 = 1 + ((seed >> 20) % 3);
            rd[mpos1] = 1 + ((rd[mpos1] - 1 + d1) % 4);
            seed = lcg_next(seed);
            int64_t mpos2 = half + ((seed >> 10) % half);
            int64_t d2 = 1 + ((seed >> 20) % 3);
            rd[mpos2] = 1 + ((rd[mpos2] - 1 + d2) % 4);
        }
    } else {
        for (int64_t j = 0; j < READ_LEN; ++j) {
            seed = lcg_next(seed);
            rd[j] = 1 + ((seed >> 16) & 3);
        }
    }
    return seed;
}

static int64_t verify_alignment(const int64_t *genome, const int64_t *rd, int64_t loc, int64_t exp_mm) {
    if (loc < 0 || loc + READ_LEN > REF_LEN) {
        return 0;
    }
    int64_t mm = 0;
    for (int64_t j = 0; j < READ_LEN; ++j) {
        if (genome[loc + j] != rd[j]) {
            mm += 1;
        }
    }
    return (mm == exp_mm) ? 1 : 0;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !*s) {
        return 0;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; ++p) {
        if (*p < '0' || *p > '9') {
            return 0;
        }
        int64_t d = (int64_t)(*p - '0');
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_reads = (int64_t)BASE_READS * scale;

    int64_t *genome = build_genome();
    FmIndex fm = build_fm_index(genome, N_TOT);

    int64_t idx_ok = (fm.primary_idx >= 0 && fm.c_tab[0] == 0 && fm.c_tab[1] == 1 &&
                      fm_locate(&fm, fm.primary_idx) == 0 && fm_locate(&fm, 0) == REF_LEN)
                         ? 1
                         : 0;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();
    sum.h = fnv_i64(sum.h, fm.sa_rounds);
    sum.h = fnv_i64(sum.h, fm.primary_idx);
    for (int64_t c = 0; c < 5; ++c) {
        sum.h = fnv_i64(sum.h, fm.c_tab[c]);
    }
    if (!idx_ok) {
        sum.verify_err += 1;
    }

    int64_t rd[READ_LEN];
    int64_t seed = READ_SEED;

    for (int64_t r = 0; r < total_reads; ++r) {
        seed = gen_read(genome, rd, seed, r % 10);
        AlignHit hit = align_read(&fm, rd);
        int64_t loc = -1;
        int64_t vok = 1;
        if (hit.exact_cnt > 0) {
            loc = fm_locate(&fm, hit.best_l);
            vok = verify_alignment(genome, rd, loc, 0);
            sum.exact_reads += 1;
            sum.exact_hits += hit.exact_cnt;
            sum.loc_sum += loc;
            if (!vok) {
                sum.verify_err += 1;
            }
        } else if (hit.mm1_cnt > 0) {
            loc = fm_locate(&fm, hit.best_l);
            vok = verify_alignment(genome, rd, loc, 1);
            sum.mm1_reads += 1;
            sum.mm1_hits += hit.mm1_cnt;
            sum.loc_sum += loc;
            if (!vok) {
                sum.verify_err += 1;
            }
        } else {
            sum.unmapped_reads += 1;
        }
        sum.h = fnv_i64(sum.h, hit.exact_cnt);
        sum.h = fnv_i64(sum.h, hit.mm1_cnt);
        sum.h = fnv_i64(sum.h, loc + 1);
        sum.h = fnv_i64(sum.h, hit.best_mpos + 2);
        sum.h = fnv_i64(sum.h, vok);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_reads);
    hf = fnv_i64(hf, sum.exact_reads);
    hf = fnv_i64(hf, sum.exact_hits);
    hf = fnv_i64(hf, sum.mm1_reads);
    hf = fnv_i64(hf, sum.mm1_hits);
    hf = fnv_i64(hf, sum.unmapped_reads);
    hf = fnv_i64(hf, sum.loc_sum);

    int64_t ok = (sum.verify_err == 0 && sum.exact_reads > 0 && sum.mm1_reads > 0 &&
                  sum.unmapped_reads > 0 &&
                  sum.exact_reads + sum.mm1_reads + sum.unmapped_reads == total_reads)
                     ? 1
                     : 0;

    printf(
        "bio_bwt_fm_index_align scale=%" PRId64 " ref_len=%" PRId64 " reads=%" PRId64
        " sa_rounds=%" PRId64 " primary=%" PRId64 " exact_reads=%" PRId64
        " exact_hits=%" PRId64 " mm1_reads=%" PRId64 " mm1_hits=%" PRId64
        " unmapped=%" PRId64 " loc_sum=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        (int64_t)REF_LEN,
        total_reads,
        fm.sa_rounds,
        fm.primary_idx,
        sum.exact_reads,
        sum.exact_hits,
        sum.mm1_reads,
        sum.mm1_hits,
        sum.unmapped_reads,
        sum.loc_sum,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(fm.bwt);
    free(fm.c_tab);
    free(fm.occ);
    free(fm.sa_samp);
    free(genome);
    return ok ? 0 : 1;
}
