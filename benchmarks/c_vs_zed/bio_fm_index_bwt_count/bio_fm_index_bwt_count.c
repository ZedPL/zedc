/*
 * Bioinformatics Suffix-Array BWT + 2-Bit-Plane Wavelet-Checkpointed FM-Index
 * Exact & 1-Mismatch Backward-Search DNA Read Aligner Benchmark (C99 Reference).
 *
 * Deterministic 4-stage genomics pipeline:
 *   1. Synthetic 65,536-bp reference genome with regional GC/AT blocks and
 *      interspersed 128-bp / 256-bp mutated repeats (5-symbol alphabet: $=0, A=1, C=2, G=3, T=4).
 *   2. O(N log N) prefix-doubling Suffix Array construction via two-pass counting sort
 *      with early exit, BWT derivation, and sampled SA (step=16).
 *   3. 2-bit-plane wavelet-tree occurrence checkpoints (32-symbol blocks) with O(1)
 *      SWAR popcount32 rank queries (`occ`) and O(1) wavelet symbol decoding (`bwt_at`).
 *   4. `scale * 50,000` 32-bp DNA read alignments (40% exact, 50% 1-SNP, 10% 2-SNP):
 *      exact backward search, suffix-pruned 1-mismatch backward search, sampled-SA
 *      LF-mapping coordinate location, Hamming-distance verification, and split-32
 *      64-bit FNV-1a checksum parity.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GENOME_LEN 65536
#define READ_LEN 32
#define READS_BASE 50000
#define SA_STEP 16
#define BLK_BITS 5
#define BLK_SIZE 32
#define NUM_BLKS (GENOME_LEN / BLK_SIZE)
#define NUM_SA_SAMPLES (GENOME_LEN / SA_STEP)

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int exact_cnt;
    int mm1_cnt;
    int best_l;
    int best_r;
    int best_mpos;
    int has_hit;
} AlignHit;

typedef struct {
    int c_tab[6];
    int primary_idx;
    int sa_rounds;
    int *occ_cp;
    uint32_t *wt_hi;
    uint32_t *wt_lo;
    int *sa_sample;
} FmIndex;

static uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static Fnv64 fnv_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; ++k) {
        uint32_t b = (v >> (k * 8)) & 0xFFu;
        uint32_t lo1 = h.lo ^ b;
        uint64_t tlo = (uint64_t)lo1 * 435ULL;
        uint64_t thi = (uint64_t)h.hi * 435ULL + (uint64_t)lo1 * 256ULL + (tlo >> 32);
        h.hi = (uint32_t)(thi & 0xFFFFFFFFULL);
        h.lo = (uint32_t)(tlo & 0xFFFFFFFFULL);
    }
    return h;
}

static int popcount32(uint32_t x) {
    x = x - ((x >> 1) & 0x55555555u);
    x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
    x = (x + (x >> 4)) & 0x0F0F0F0Fu;
    return (int)((x * 0x01010101u) >> 24);
}

static uint32_t generate_genome(int *genome, uint32_t seed) {
    int i = 0;
    while (i < GENOME_LEN - 1) {
        seed = xorshift32(seed);
        if (i >= 512 && (seed & 31u) < 4u) {
            int rlen = ((seed >> 5) & 1u) ? 256 : 128;
            if (i + rlen > GENOME_LEN - 1) {
                rlen = (GENOME_LEN - 1) - i;
            }
            seed = xorshift32(seed);
            int src = (int)(seed % (uint32_t)(i - 256));
            for (int k = 0; k < rlen; ++k) {
                int base = genome[src + k];
                seed = xorshift32(seed);
                if ((seed & 63u) == 0u) {
                    base = (base % 4) + 1;
                }
                genome[i + k] = base;
            }
            i += rlen;
        } else {
            int region = (i >> 10) & 3;
            uint32_t r = seed & 15u;
            int base;
            if (region == 0) {
                base = (r < 5u) ? 2 : (r < 10u) ? 3 : (r < 13u) ? 1 : 4;
            } else if (region == 1) {
                base = (r < 5u) ? 1 : (r < 10u) ? 4 : (r < 13u) ? 2 : 3;
            } else {
                base = (int)(r & 3u) + 1;
            }
            genome[i] = base;
            i += 1;
        }
    }
    genome[GENOME_LEN - 1] = 0;
    return seed;
}

static int build_suffix_array(const int *text, int *sa, int *rk, int *tmp_sa, int *tmp_rk, int *cnt) {
    int n = GENOME_LEN;
    int alpha = 5;
    for (int i = 0; i < alpha; ++i) {
        cnt[i] = 0;
    }
    for (int i = 0; i < n; ++i) {
        cnt[text[i]] += 1;
    }
    for (int i = 1; i < alpha; ++i) {
        cnt[i] += cnt[i - 1];
    }
    for (int i = n - 1; i >= 0; --i) {
        int c = text[i];
        cnt[c] -= 1;
        sa[cnt[c]] = i;
    }
    rk[sa[0]] = 0;
    int classes = 1;
    for (int i = 1; i < n; ++i) {
        if (text[sa[i]] != text[sa[i - 1]]) {
            classes += 1;
        }
        rk[sa[i]] = classes - 1;
    }

    int rounds = 0;
    for (int h = 1; h < n && classes < n; h <<= 1) {
        rounds += 1;
        for (int i = 0; i < n; ++i) {
            int p = sa[i] - h;
            if (p < 0) {
                p += n;
            }
            tmp_sa[i] = p;
        }
        for (int i = 0; i < classes; ++i) {
            cnt[i] = 0;
        }
        for (int i = 0; i < n; ++i) {
            cnt[rk[tmp_sa[i]]] += 1;
        }
        for (int i = 1; i < classes; ++i) {
            cnt[i] += cnt[i - 1];
        }
        for (int i = n - 1; i >= 0; --i) {
            int p = tmp_sa[i];
            int c = rk[p];
            cnt[c] -= 1;
            sa[cnt[c]] = p;
        }
        tmp_rk[sa[0]] = 0;
        int new_classes = 1;
        for (int i = 1; i < n; ++i) {
            int cur = sa[i];
            int prev = sa[i - 1];
            int cur2 = cur + h;
            if (cur2 >= n) {
                cur2 -= n;
            }
            int prev2 = prev + h;
            if (prev2 >= n) {
                prev2 -= n;
            }
            if (rk[cur] != rk[prev] || rk[cur2] != rk[prev2]) {
                new_classes += 1;
            }
            tmp_rk[cur] = new_classes - 1;
        }
        for (int i = 0; i < n; ++i) {
            rk[i] = tmp_rk[i];
        }
        classes = new_classes;
    }
    return rounds;
}

static void build_fm_index(const int *text, const int *sa, FmIndex *fm) {
    int n = GENOME_LEN;
    int counts[5] = {0, 0, 0, 0, 0};
    fm->primary_idx = 0;

    for (int b = 0; b < NUM_BLKS; ++b) {
        fm->occ_cp[b * 4 + 0] = counts[1];
        fm->occ_cp[b * 4 + 1] = counts[2];
        fm->occ_cp[b * 4 + 2] = counts[3];
        fm->occ_cp[b * 4 + 3] = counts[4];
        uint32_t hi_mask = 0u;
        uint32_t lo_mask = 0u;
        int base_idx = b << BLK_BITS;
        for (int j = 0; j < BLK_SIZE; ++j) {
            int idx = base_idx + j;
            int s = sa[idx];
            if ((idx & (SA_STEP - 1)) == 0) {
                fm->sa_sample[idx >> 4] = s;
            }
            int prev = (s == 0) ? (n - 1) : (s - 1);
            int sym = text[prev];
            counts[sym] += 1;
            if (sym == 0) {
                fm->primary_idx = idx;
            } else {
                uint32_t bit = 1u << j;
                if (sym >= 3) {
                    hi_mask |= bit;
                }
                if (sym == 2 || sym == 4) {
                    lo_mask |= bit;
                }
            }
        }
        fm->wt_hi[b] = hi_mask;
        fm->wt_lo[b] = lo_mask;
    }
    fm->occ_cp[NUM_BLKS * 4 + 0] = counts[1];
    fm->occ_cp[NUM_BLKS * 4 + 1] = counts[2];
    fm->occ_cp[NUM_BLKS * 4 + 2] = counts[3];
    fm->occ_cp[NUM_BLKS * 4 + 3] = counts[4];

    fm->c_tab[0] = 0;
    for (int sym = 0; sym < 5; ++sym) {
        fm->c_tab[sym + 1] = fm->c_tab[sym] + counts[sym];
    }
}

static int fm_occ(const FmIndex *fm, int sym, int pos) {
    int blk = pos >> BLK_BITS;
    int rem = pos & (BLK_SIZE - 1);
    int res = fm->occ_cp[blk * 4 + (sym - 1)];
    if (rem == 0) {
        return res;
    }
    uint32_t mask = (1u << rem) - 1u;
    uint32_t hi = fm->wt_hi[blk];
    uint32_t lo = fm->wt_lo[blk];
    uint32_t bits;
    if (sym == 1) {
        bits = (~hi) & (~lo) & mask;
        int c = popcount32(bits);
        int blk_start = blk << BLK_BITS;
        if (fm->primary_idx >= blk_start && fm->primary_idx < pos) {
            c -= 1;
        }
        return res + c;
    } else if (sym == 2) {
        bits = (~hi) & lo & mask;
    } else if (sym == 3) {
        bits = hi & (~lo) & mask;
    } else {
        bits = hi & lo & mask;
    }
    return res + popcount32(bits);
}

static int fm_bwt_at(const FmIndex *fm, int pos) {
    if (pos == fm->primary_idx) {
        return 0;
    }
    int blk = pos >> BLK_BITS;
    int bit = pos & (BLK_SIZE - 1);
    int hi = (int)((fm->wt_hi[blk] >> bit) & 1u);
    int lo = (int)((fm->wt_lo[blk] >> bit) & 1u);
    return (hi << 1) + lo + 1;
}

static int fm_locate(const FmIndex *fm, int sa_idx) {
    int p = sa_idx;
    int steps = 0;
    while ((p & (SA_STEP - 1)) != 0) {
        int sym = fm_bwt_at(fm, p);
        if (sym == 0) {
            return steps;
        }
        p = fm->c_tab[sym] + fm_occ(fm, sym, p);
        steps += 1;
    }
    int pos = fm->sa_sample[p >> 4] + steps;
    if (pos >= GENOME_LEN) {
        pos -= GENOME_LEN;
    }
    return pos;
}

static void backward_exact_range(const FmIndex *fm, const int *read, int start_i, int l, int r, int *out_l, int *out_r) {
    for (int i = start_i; i >= 0 && l < r; --i) {
        int c = read[i];
        l = fm->c_tab[c] + fm_occ(fm, c, l);
        r = fm->c_tab[c] + fm_occ(fm, c, r);
    }
    *out_l = l;
    *out_r = r;
}

static AlignHit align_read(const FmIndex *fm, const int *read) {
    AlignHit hit;
    hit.exact_cnt = 0;
    hit.mm1_cnt = 0;
    hit.best_l = 0;
    hit.best_r = 0;
    hit.best_mpos = -1;
    hit.has_hit = 0;

    int el = 0;
    int er = GENOME_LEN;
    backward_exact_range(fm, read, READ_LEN - 1, el, er, &el, &er);
    if (el < er) {
        hit.exact_cnt = er - el;
        hit.best_l = el;
        hit.best_r = er;
        hit.best_mpos = -1;
        hit.has_hit = 1;
        return hit;
    }

    int sl = 0;
    int sr = GENOME_LEN;
    for (int pos = READ_LEN - 1; pos >= 0 && sl < sr; --pos) {
        int orig = read[pos];
        for (int alt = 1; alt <= 4; ++alt) {
            if (alt == orig) {
                continue;
            }
            int ml = fm->c_tab[alt] + fm_occ(fm, alt, sl);
            int mr = fm->c_tab[alt] + fm_occ(fm, alt, sr);
            if (ml < mr) {
                int fl = ml;
                int fr = mr;
                if (pos > 0) {
                    backward_exact_range(fm, read, pos - 1, fl, fr, &fl, &fr);
                }
                if (fl < fr) {
                    hit.mm1_cnt += (fr - fl);
                    if (!hit.has_hit) {
                        hit.best_l = fl;
                        hit.best_r = fr;
                        hit.best_mpos = pos;
                        hit.has_hit = 1;
                    }
                }
            }
        }
        sl = fm->c_tab[orig] + fm_occ(fm, orig, sl);
        sr = fm->c_tab[orig] + fm_occ(fm, orig, sr);
    }
    return hit;
}

static int verify_alignment(const int *genome, const int *read, int loc, int max_mm) {
    if (loc < 0 || loc + READ_LEN > GENOME_LEN - 1) {
        return 0;
    }
    int mm = 0;
    for (int i = 0; i < READ_LEN; ++i) {
        if (genome[loc + i] != read[i]) {
            mm += 1;
        }
    }
    return (mm <= max_mm) ? 1 : 0;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) {
        return 1;
    }
    int64_t acc = 0;
    for (int i = 0; s[i]; ++i) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int n_reads = scale * READS_BASE;

    int *genome = (int *)malloc((size_t)GENOME_LEN * sizeof(int));
    int *sa = (int *)malloc((size_t)GENOME_LEN * sizeof(int));
    int *rk = (int *)malloc((size_t)GENOME_LEN * sizeof(int));
    int *tmp_sa = (int *)malloc((size_t)GENOME_LEN * sizeof(int));
    int *tmp_rk = (int *)malloc((size_t)GENOME_LEN * sizeof(int));
    int *cnt = (int *)malloc((size_t)GENOME_LEN * sizeof(int));

    FmIndex fm;
    fm.occ_cp = (int *)malloc((size_t)((NUM_BLKS + 1) * 4) * sizeof(int));
    fm.wt_hi = (uint32_t *)malloc((size_t)NUM_BLKS * sizeof(uint32_t));
    fm.wt_lo = (uint32_t *)malloc((size_t)NUM_BLKS * sizeof(uint32_t));
    fm.sa_sample = (int *)malloc((size_t)NUM_SA_SAMPLES * sizeof(int));

    if (!genome || !sa || !rk || !tmp_sa || !tmp_rk || !cnt ||
        !fm.occ_cp || !fm.wt_hi || !fm.wt_lo || !fm.sa_sample) {
        return 1;
    }

    uint32_t seed = 0x243F6A88u;
    seed = generate_genome(genome, seed);
    fm.sa_rounds = build_suffix_array(genome, sa, rk, tmp_sa, tmp_rk, cnt);
    build_fm_index(genome, sa, &fm);

    Fnv64 h = {3421674724u, 2216829733u};
    h = fnv_u32(h, (uint32_t)fm.sa_rounds);
    h = fnv_u32(h, (uint32_t)fm.primary_idx);
    for (int sym = 0; sym <= 5; ++sym) {
        h = fnv_u32(h, (uint32_t)fm.c_tab[sym]);
    }
    for (int i = 0; i < NUM_SA_SAMPLES; i += 64) {
        h = fnv_u32(h, (uint32_t)fm.sa_sample[i]);
    }
    for (int b = 0; b < NUM_BLKS; b += 32) {
        h = fnv_u32(h, fm.wt_hi[b]);
        h = fnv_u32(h, fm.wt_lo[b]);
    }

    int read[READ_LEN];
    int64_t exact_reads = 0;
    int64_t exact_hits = 0;
    int64_t mm1_reads = 0;
    int64_t mm1_hits = 0;
    int64_t unmapped_reads = 0;
    int64_t loc_sum = 0;
    int64_t verified_reads = 0;
    int64_t aligned_reads = 0;

    for (int r = 0; r < n_reads; ++r) {
        seed = xorshift32(seed);
        int src = (int)(seed % (uint32_t)(GENOME_LEN - 1 - READ_LEN));
        for (int k = 0; k < READ_LEN; ++k) {
            read[k] = genome[src + k];
        }
        int mode = r % 10;
        if (mode >= 4 && mode <= 8) {
            seed = xorshift32(seed);
            int mp = (int)(seed & 31u);
            read[mp] = (read[mp] % 4) + 1;
        } else if (mode == 9) {
            seed = xorshift32(seed);
            int mp1 = (int)(seed & 31u);
            seed = xorshift32(seed);
            int mp2 = (int)(seed & 31u);
            if (mp2 == mp1) {
                mp2 = (mp1 + 7) & 31;
            }
            read[mp1] = (read[mp1] % 4) + 1;
            read[mp2] = (read[mp2] % 4) + 1;
        }

        AlignHit hit = align_read(&fm, read);
        int loc = -1;
        int ok = 0;
        if (hit.exact_cnt > 0) {
            exact_reads += 1;
            exact_hits += hit.exact_cnt;
            aligned_reads += 1;
            loc = fm_locate(&fm, hit.best_l);
            loc_sum += loc;
            ok = verify_alignment(genome, read, loc, 0);
            verified_reads += ok;
        } else if (hit.mm1_cnt > 0) {
            mm1_reads += 1;
            mm1_hits += hit.mm1_cnt;
            aligned_reads += 1;
            loc = fm_locate(&fm, hit.best_l);
            loc_sum += loc;
            ok = verify_alignment(genome, read, loc, 1);
            verified_reads += ok;
        } else {
            unmapped_reads += 1;
        }

        h = fnv_u32(h, (uint32_t)hit.exact_cnt);
        h = fnv_u32(h, (uint32_t)hit.mm1_cnt);
        h = fnv_u32(h, (uint32_t)(loc + 1));
        h = fnv_u32(h, (uint32_t)(hit.best_mpos + 2));
        h = fnv_u32(h, (uint32_t)ok);
    }

    printf(
        "bio_fm_index_bwt_count scale=%d ref_len=%d reads=%d read_len=%d sa_step=%d blk=%d\n",
        scale,
        GENOME_LEN,
        n_reads,
        READ_LEN,
        SA_STEP,
        BLK_SIZE
    );
    printf(
        "index sa_rounds=%d primary=%d c_a=%d c_c=%d c_g=%d c_t=%d\n",
        fm.sa_rounds,
        fm.primary_idx,
        fm.c_tab[1],
        fm.c_tab[2],
        fm.c_tab[3],
        fm.c_tab[4]
    );
    printf(
        "align exact_reads=%lld exact_hits=%lld mm1_reads=%lld mm1_hits=%lld unmapped=%lld "
        "loc_sum=%lld verified=%lld/%lld fnv64=%08x%08x\n",
        (long long)exact_reads,
        (long long)exact_hits,
        (long long)mm1_reads,
        (long long)mm1_hits,
        (long long)unmapped_reads,
        (long long)loc_sum,
        (long long)verified_reads,
        (long long)aligned_reads,
        h.hi,
        h.lo
    );

    free(genome);
    free(sa);
    free(rk);
    free(tmp_sa);
    free(tmp_rk);
    free(cnt);
    free(fm.occ_cp);
    free(fm.wt_hi);
    free(fm.wt_lo);
    free(fm.sa_sample);
    return 0;
}
