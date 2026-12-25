/*
 * Burrows-Wheeler Transform + Suffix Array + Checkpointed FM-Index Backward Search
 * over a 64 KB DNA genome answering 4096 exact & 1-mismatch k-mer queries
 * (forward and reverse-complement strands), outputting total matches and FNV-1a 64-bit hash.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GENOME_LEN 65536
#define TEXT_N (GENOME_LEN + 1)
#define ALPHA 5
#define CK_SHIFT 6
#define CK_MASK 63
#define N_CP ((TEXT_N >> CK_SHIFT) + 2)
#define N_QUERIES 4096
#define KMER_LEN 24
#define INIT_SEED 1369949085U
#define QUERY_SEED 608135816U

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int exact_hits;
    int mm1_hits;
    Fnv64 chk;
} SearchRes;

static uint32_t xorshift32(uint32_t s0) {
    uint32_t s1 = s0 ^ (s0 << 13);
    uint32_t s2 = s1 ^ (s1 >> 17);
    return s2 ^ (s2 << 5);
}

static Fnv64 fnv_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t lo1 = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255U));
        uint64_t tlo = lo1 * 435ULL;
        uint64_t nh = (uint64_t)h.hi * 435ULL + lo1 * 256ULL + (tlo >> 32);
        h.hi = (uint32_t)(nh & 0xffffffffULL);
        h.lo = (uint32_t)(tlo & 0xffffffffULL);
    }
    return h;
}

static void gen_genome(int *text) {
    uint32_t st = INIT_SEED;
    for (int i = 0; i < GENOME_LEN; i++) {
        st = xorshift32(st);
        text[i] = 1 + (int)(st & 3U);
    }
    for (int r = 0; r < 128; r++) {
        st = xorshift32(st);
        int src = (int)(st & 4095U);
        st = xorshift32(st);
        int dst = 4096 + (int)(st % (uint32_t)(GENOME_LEN - 4096 - 128));
        st = xorshift32(st);
        int rlen = 32 + (int)(st & 63U);
        int inv = ((r & 3) == 3) ? 1 : 0;
        for (int k = 0; k < rlen; k++) {
            int base = inv ? (5 - text[src + rlen - 1 - k]) : text[src + k];
            st = xorshift32(st);
            if ((st & 31U) == 0U) {
                base = 1 + (base & 3);
            }
            text[dst + k] = base;
        }
    }
    text[GENOME_LEN] = 0;
}

static int build_sa(const int *text, int *sa) {
    int *sa2 = (int *)malloc((size_t)TEXT_N * sizeof(int));
    int *rk = (int *)malloc((size_t)TEXT_N * sizeof(int));
    int *rk2 = (int *)malloc((size_t)TEXT_N * sizeof(int));
    int *cnt = (int *)malloc((size_t)TEXT_N * sizeof(int));

    for (int i = 0; i < ALPHA; i++) {
        cnt[i] = 0;
    }
    for (int i = 0; i < TEXT_N; i++) {
        cnt[text[i]] += 1;
    }
    for (int i = 1; i < ALPHA; i++) {
        cnt[i] += cnt[i - 1];
    }
    for (int i = TEXT_N - 1; i >= 0; i--) {
        int c = text[i];
        cnt[c] -= 1;
        sa[cnt[c]] = i;
    }
    rk[sa[0]] = 0;
    int classes = 1;
    for (int i = 1; i < TEXT_N; i++) {
        if (text[sa[i]] != text[sa[i - 1]]) {
            classes += 1;
        }
        rk[sa[i]] = classes - 1;
    }

    int rounds = 0;
    for (int k = 1; k < TEXT_N && classes < TEXT_N; k <<= 1) {
        for (int i = 0; i < TEXT_N; i++) {
            int p = sa[i] - k;
            sa2[i] = (p < 0) ? (p + TEXT_N) : p;
        }
        for (int i = 0; i < classes; i++) {
            cnt[i] = 0;
        }
        for (int i = 0; i < TEXT_N; i++) {
            cnt[rk[sa2[i]]] += 1;
        }
        for (int i = 1; i < classes; i++) {
            cnt[i] += cnt[i - 1];
        }
        for (int i = TEXT_N - 1; i >= 0; i--) {
            int idx = sa2[i];
            int r = rk[idx];
            cnt[r] -= 1;
            sa[cnt[r]] = idx;
        }
        rk2[sa[0]] = 0;
        int new_cls = 1;
        for (int i = 1; i < TEXT_N; i++) {
            int cur = sa[i];
            int prev = sa[i - 1];
            int c2 = (cur + k < TEXT_N) ? (cur + k) : (cur + k - TEXT_N);
            int p2 = (prev + k < TEXT_N) ? (prev + k) : (prev + k - TEXT_N);
            if (rk[cur] != rk[prev] || rk[c2] != rk[p2]) {
                new_cls += 1;
            }
            rk2[cur] = new_cls - 1;
        }
        int *tmp = rk;
        rk = rk2;
        rk2 = tmp;
        classes = new_cls;
        rounds += 1;
    }

    free(sa2);
    free(rk);
    free(rk2);
    free(cnt);
    return rounds;
}

static void build_fm(const int *text, const int *sa, int *bwt, int *c_tab, int *occ_cp) {
    int tot[ALPHA] = {0, 0, 0, 0, 0};
    for (int i = 0; i < TEXT_N; i++) {
        int pos = sa[i];
        int sym = (pos == 0) ? text[TEXT_N - 1] : text[pos - 1];
        bwt[i] = sym;
        tot[sym] += 1;
    }
    c_tab[0] = 0;
    for (int s = 1; s < ALPHA; s++) {
        c_tab[s] = c_tab[s - 1] + tot[s - 1];
    }
    int r1 = 0, r2 = 0, r3 = 0, r4 = 0;
    for (int i = 0; i < TEXT_N; i++) {
        if ((i & CK_MASK) == 0) {
            int blk = (i >> CK_SHIFT) * 4;
            occ_cp[blk + 0] = r1;
            occ_cp[blk + 1] = r2;
            occ_cp[blk + 2] = r3;
            occ_cp[blk + 3] = r4;
        }
        int sym = bwt[i];
        if (sym == 1) {
            r1 += 1;
        } else if (sym == 2) {
            r2 += 1;
        } else if (sym == 3) {
            r3 += 1;
        } else if (sym == 4) {
            r4 += 1;
        }
    }
    int last_blk = ((TEXT_N + CK_MASK) >> CK_SHIFT) * 4;
    occ_cp[last_blk + 0] = r1;
    occ_cp[last_blk + 1] = r2;
    occ_cp[last_blk + 2] = r3;
    occ_cp[last_blk + 3] = r4;
}

static int fm_occ(const int *bwt, const int *occ_cp, int sym, int pos) {
    int blk = pos >> CK_SHIFT;
    int start = blk << CK_SHIFT;
    int acc = occ_cp[blk * 4 + (sym - 1)];
    for (int i = start; i < pos; i++) {
        if (bwt[i] == sym) {
            acc += 1;
        }
    }
    return acc;
}

static int verify_lf(const int *text, const int *bwt, const int *c_tab, const int *occ_cp) {
    int row = 0;
    for (int step = 0; step < GENOME_LEN; step++) {
        int c = bwt[row];
        if (c != text[GENOME_LEN - 1 - step]) {
            return 0;
        }
        row = c_tab[c] + fm_occ(bwt, occ_cp, c, row);
    }
    return (bwt[row] == 0) ? 1 : 0;
}

static int count_bwt_runs(const int *bwt) {
    int runs = 1;
    for (int i = 1; i < TEXT_N; i++) {
        if (bwt[i] != bwt[i - 1]) {
            runs += 1;
        }
    }
    return runs;
}

static SearchRes search_kmer(
    const int *sa,
    const int *bwt,
    const int *c_tab,
    const int *occ_cp,
    const int *qbuf,
    int *suf_lo,
    int *suf_hi,
    Fnv64 chk
) {
    int lo = 0;
    int hi = TEXT_N;
    for (int p = KMER_LEN - 1; p >= 0; p--) {
        suf_lo[p] = lo;
        suf_hi[p] = hi;
        if (lo < hi) {
            int c = qbuf[p];
            lo = c_tab[c] + fm_occ(bwt, occ_cp, c, lo);
            hi = c_tab[c] + fm_occ(bwt, occ_cp, c, hi);
        }
    }
    int exact_hits = (lo < hi) ? (hi - lo) : 0;
    if (exact_hits > 0) {
        int lim = (exact_hits < 4) ? exact_hits : 4;
        for (int t = 0; t < lim; t++) {
            chk = fnv_u32(chk, (uint32_t)sa[lo + t]);
        }
    }
    int mm1_hits = 0;
    for (int p = KMER_LEN - 1; p >= 0; p--) {
        int base_lo = suf_lo[p];
        int base_hi = suf_hi[p];
        if (base_lo < base_hi) {
            int orig = qbuf[p];
            for (int alt = 1; alt <= 4; alt++) {
                if (alt != orig) {
                    int mlo = c_tab[alt] + fm_occ(bwt, occ_cp, alt, base_lo);
                    int mhi = c_tab[alt] + fm_occ(bwt, occ_cp, alt, base_hi);
                    for (int j = p - 1; j >= 0 && mlo < mhi; j--) {
                        int cj = qbuf[j];
                        mlo = c_tab[cj] + fm_occ(bwt, occ_cp, cj, mlo);
                        mhi = c_tab[cj] + fm_occ(bwt, occ_cp, cj, mhi);
                    }
                    if (mlo < mhi) {
                        int cnt = mhi - mlo;
                        mm1_hits += cnt;
                        chk = fnv_u32(chk, (uint32_t)(cnt * 65537 + sa[mlo]));
                    }
                }
            }
        }
    }
    SearchRes res = {exact_hits, mm1_hits, chk};
    return res;
}

int main(void) {
    int *text = (int *)malloc((size_t)TEXT_N * sizeof(int));
    int *sa = (int *)malloc((size_t)TEXT_N * sizeof(int));
    int *bwt = (int *)malloc((size_t)TEXT_N * sizeof(int));
    int *occ_cp = (int *)calloc((size_t)(N_CP * 4), sizeof(int));
    int c_tab[ALPHA];

    gen_genome(text);
    int sa_rounds = build_sa(text, sa);
    build_fm(text, sa, bwt, c_tab, occ_cp);
    int lf_ok = verify_lf(text, bwt, c_tab, occ_cp);
    int bwt_runs = count_bwt_runs(bwt);

    Fnv64 chk = {3421674724U, 2216829733U};
    for (int i = 0; i < TEXT_N; i += 8) {
        chk = fnv_u32(chk, (uint32_t)(sa[i] * 8 + bwt[i]));
    }

    int qbuf[KMER_LEN];
    int rbuf[KMER_LEN];
    int suf_lo[KMER_LEN];
    int suf_hi[KMER_LEN];
    uint32_t qst = QUERY_SEED;
    int64_t exact_q = 0;
    int64_t mm1_q = 0;
    int64_t exact_hits_sum = 0;
    int64_t mm1_hits_sum = 0;
    int64_t max_hits = 0;

    for (int q = 0; q < N_QUERIES; q++) {
        qst = xorshift32(qst);
        int start = (int)(qst % (uint32_t)(GENOME_LEN - KMER_LEN));
        for (int j = 0; j < KMER_LEN; j++) {
            qbuf[j] = text[start + j];
        }
        int mode = q & 7;
        if (mode >= 4 && mode < 7) {
            qst = xorshift32(qst);
            int mpos = (int)(qst % (uint32_t)KMER_LEN);
            qst = xorshift32(qst);
            int delta = 1 + (int)(qst % 3U);
            qbuf[mpos] = 1 + ((qbuf[mpos] - 1 + delta) & 3);
        } else if (mode == 7) {
            qst = xorshift32(qst);
            int mpos1 = (int)(qst % (uint32_t)KMER_LEN);
            int mpos2 = (mpos1 + 7) % KMER_LEN;
            qbuf[mpos1] = 1 + (qbuf[mpos1] & 3);
            qbuf[mpos2] = 1 + (qbuf[mpos2] & 3);
        }
        for (int j = 0; j < KMER_LEN; j++) {
            rbuf[j] = 5 - qbuf[KMER_LEN - 1 - j];
        }

        SearchRes fwd = search_kmer(sa, bwt, c_tab, occ_cp, qbuf, suf_lo, suf_hi, chk);
        SearchRes rev = search_kmer(sa, bwt, c_tab, occ_cp, rbuf, suf_lo, suf_hi, fwd.chk);
        int ex = fwd.exact_hits + rev.exact_hits;
        int m1 = fwd.mm1_hits + rev.mm1_hits;
        if (ex > 0) {
            exact_q += 1;
        }
        if (m1 > 0) {
            mm1_q += 1;
        }
        exact_hits_sum += ex;
        mm1_hits_sum += m1;
        int64_t qtot = (int64_t)ex + (int64_t)m1;
        if (qtot > max_hits) {
            max_hits = qtot;
        }
        chk = fnv_u32(rev.chk, (uint32_t)(ex * 1024 + m1));
    }

    int64_t total_matches = exact_hits_sum + mm1_hits_sum;
    printf(
        "bwt_fm_index_search genome=%d queries=%d kmer=%d sa_rounds=%d bwt_runs=%d lf_ok=%d "
        "exact_q=%lld mm1_q=%lld exact_hits=%lld mm1_hits=%lld total_matches=%lld max_hits=%lld "
        "fnv64=%08x%08x\n",
        GENOME_LEN,
        N_QUERIES,
        KMER_LEN,
        sa_rounds,
        bwt_runs,
        lf_ok,
        (long long)exact_q,
        (long long)mm1_q,
        (long long)exact_hits_sum,
        (long long)mm1_hits_sum,
        (long long)total_matches,
        (long long)max_hits,
        chk.hi,
        chk.lo
    );

    int sa0 = sa[0];
    free(text);
    free(sa);
    free(bwt);
    free(occ_cp);
    return (lf_ok == 1 && sa0 == GENOME_LEN) ? 0 : 1;
}
