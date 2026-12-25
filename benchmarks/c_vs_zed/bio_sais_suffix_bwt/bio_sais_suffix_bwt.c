/* Linear-time SA-IS Suffix Array + Burrows-Wheeler Transform + FM-Index LF-Mapping Backward Search.
 * Deterministic C99 reference benchmark for C99-vs-Zed comparison.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define GENOME_LEN 65536
#define ALPHABET_K 6
#define OCC_STRIDE 64
#define SA_STRIDE 16
#define QUERIES_PER_CONTIG 4096
#define MAX_LOCATE_PER_QUERY 4
#define M32 0xFFFFFFFFu

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64Pair;

/* Exact 64-bit xorshift64 implemented with 32-bit halves so C99 and Zed are bit-identical. */
static U64Pair xs64_next(U64Pair st) {
    uint32_t hi = st.hi;
    uint32_t lo = st.lo;
    /* x ^= x << 13 */
    hi ^= ((hi << 13) | (lo >> 19)) & M32;
    lo ^= (lo << 13) & M32;
    /* x ^= x >> 7 */
    lo ^= ((lo >> 7) | (hi << 25)) & M32;
    hi ^= (hi >> 7) & M32;
    /* x ^= x << 17 */
    hi ^= ((hi << 17) | (lo >> 15)) & M32;
    lo ^= (lo << 17) & M32;
    U64Pair out = { hi, lo };
    return out;
}

/* Exact 64-bit FNV-1a mix of a 32-bit value using 32-bit halves (prime = 0x100000001b3). */
static U64Pair fnv_mix_u32(U64Pair h, uint32_t v) {
    uint32_t hi = h.hi;
    uint32_t lo = h.lo;
    for (int b = 0; b < 4; ++b) {
        uint32_t byte = (v >> (b * 8)) & 255u;
        uint32_t xlo = lo ^ byte;
        uint64_t plo = (uint64_t)xlo * 435u;
        uint64_t nh = (uint64_t)hi * 435u + (plo >> 32) + ((uint64_t)(xlo & 0xFFFFFFu) << 8);
        hi = (uint32_t)(nh & M32);
        lo = (uint32_t)(plo & M32);
    }
    U64Pair out = { hi, lo };
    return out;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9) return def_val;
        acc = acc * 10 + d;
        if (acc > 1000000) return def_val;
    }
    return (acc > 0) ? (int)acc : def_val;
}

static uint32_t rand_base(uint32_t r) {
    /* Biased DNA + rare N: A=1, C=2, G=3, T=4, N=5 */
    uint32_t m = r & 127u;
    if (m < 36u) return 1u;
    if (m < 66u) return 2u;
    if (m < 96u) return 3u;
    if (m < 126u) return 4u;
    return 5u;
}

/* Generate synthetic genomic contig with repeats & segmental duplications + trailing sentinel 0. */
static void gen_genome(int contig_id, int32_t *s, int n) {
    int len = n - 1;
    U64Pair rng = {
        (uint32_t)(0x9E3779B9u ^ ((uint32_t)(contig_id + 1) * 0x85EBCA6Bu)),
        (uint32_t)(0x7F4A7C15u ^ ((uint32_t)(contig_id + 1) * 0xC2B2AE35u))
    };
    if (rng.hi == 0u && rng.lo == 0u) rng.lo = 1u;

    for (int i = 0; i < len; ++i) {
        rng = xs64_next(rng);
        s[i] = (int32_t)rand_base(rng.lo);
    }

    /* Inject 192 tandem microsatellite repeats (forces deep LMS collisions). */
    for (int r = 0; r < 192; ++r) {
        rng = xs64_next(rng);
        int motif_len = 4 + (int)(rng.lo % 9u);
        int copies = 6 + (int)((rng.lo >> 4) % 9u);
        int span = motif_len * copies;
        int pos = (int)(rng.hi % (uint32_t)(len - span - 1));
        for (int c = 1; c < copies; ++c) {
            for (int j = 0; j < motif_len; ++j) {
                s[pos + c * motif_len + j] = s[pos + j];
            }
        }
    }

    /* Inject 128 segmental duplications with ~3% SNP divergence. */
    for (int d = 0; d < 128; ++d) {
        rng = xs64_next(rng);
        int blk = 64 + (int)(rng.lo % 129u);
        int src = (int)(rng.hi % (uint32_t)(len - blk - 1));
        rng = xs64_next(rng);
        int dst = (int)(rng.hi % (uint32_t)(len - blk - 1));
        if (dst == src) continue;
        for (int j = 0; j < blk; ++j) {
            int32_t ch = s[src + j];
            rng = xs64_next(rng);
            if ((rng.lo & 31u) == 0u) {
                ch = (int32_t)(1u + ((rng.lo >> 5) & 3u));
            }
            s[dst + j] = ch;
        }
    }

    s[len] = 0; /* Unique lexicographically smallest sentinel '$' */
}

static void get_buckets(const int32_t *s, int n, int32_t *bkt, int k, int end_flag) {
    for (int i = 0; i < k; ++i) bkt[i] = 0;
    for (int i = 0; i < n; ++i) bkt[s[i]] += 1;
    int32_t sum = 0;
    for (int i = 0; i < k; ++i) {
        sum += bkt[i];
        bkt[i] = end_flag ? sum : (sum - bkt[i]);
    }
}

static void induce_sort(const int32_t *s, int32_t *sa, const int32_t *t, int32_t *bkt, int n, int k) {
    /* L-type induced sort (left-to-right). */
    get_buckets(s, n, bkt, k, 0);
    for (int i = 0; i < n; ++i) {
        int32_t j = sa[i] - 1;
        if (j >= 0 && t[j] == 0) {
            int32_t c = s[j];
            sa[bkt[c]] = j;
            bkt[c] += 1;
        }
    }
    /* S-type induced sort (right-to-left). */
    get_buckets(s, n, bkt, k, 1);
    for (int i = n - 1; i >= 0; --i) {
        int32_t j = sa[i] - 1;
        if (j >= 0 && t[j] == 1) {
            int32_t c = s[j];
            bkt[c] -= 1;
            sa[bkt[c]] = j;
        }
    }
}

static int lms_substrings_equal(const int32_t *s, const int32_t *t, int n, int32_t a, int32_t b) {
    for (int off = 0; off < n; ++off) {
        int32_t pa = a + off;
        int32_t pb = b + off;
        int lms_a = (pa > 0 && t[pa] == 1 && t[pa - 1] == 0);
        int lms_b = (pb > 0 && t[pb] == 1 && t[pb - 1] == 0);
        if (off > 0 && lms_a && lms_b) return 1;
        if (s[pa] != s[pb] || t[pa] != t[pb]) return 0;
        if (off > 0 && (lms_a || lms_b)) return 0;
    }
    return 1;
}

/* Linear-time SA-IS (Nong-Zhang-Chan 2009) suffix array construction. */
static int sais(const int32_t *s, int32_t *sa, int n, int k) {
    int32_t *t = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    int32_t *bkt = (int32_t *)malloc((size_t)k * sizeof(int32_t));

    /* 1. Classify suffixes as S-type (1) or L-type (0). */
    t[n - 1] = 1;
    for (int i = n - 2; i >= 0; --i) {
        if (s[i] < s[i + 1]) {
            t[i] = 1;
        } else if (s[i] > s[i + 1]) {
            t[i] = 0;
        } else {
            t[i] = t[i + 1];
        }
    }

    /* 2. Place all LMS positions into S-bucket tails. */
    for (int i = 0; i < n; ++i) sa[i] = -1;
    get_buckets(s, n, bkt, k, 1);
    for (int i = 1; i < n; ++i) {
        if (t[i] == 1 && t[i - 1] == 0) {
            int32_t c = s[i];
            bkt[c] -= 1;
            sa[bkt[c]] = i;
        }
    }

    /* 3. Induced-sort all LMS substrings. */
    induce_sort(s, sa, t, bkt, n, k);

    /* 4. Compact sorted LMS indices to sa[0..n1-1]. */
    int n1 = 0;
    for (int i = 0; i < n; ++i) {
        int32_t p = sa[i];
        if (p > 0 && t[p] == 1 && t[p - 1] == 0) {
            sa[n1] = p;
            n1 += 1;
        }
    }

    /* 5. Assign lexicographical names to LMS substrings. */
    for (int i = n1; i < n; ++i) sa[i] = -1;
    int32_t name = 0;
    int32_t prev = -1;
    for (int i = 0; i < n1; ++i) {
        int32_t pos = sa[i];
        if (prev >= 0 && !lms_substrings_equal(s, t, n, prev, pos)) {
            name += 1;
        }
        prev = pos;
        sa[n1 + (pos >> 1)] = name;
    }

    /* Compact reduced string s1 and record original LMS positions. */
    int32_t *s1 = (int32_t *)malloc((size_t)n1 * sizeof(int32_t));
    int32_t *sa1 = (int32_t *)malloc((size_t)n1 * sizeof(int32_t));
    int32_t *lms_pos = (int32_t *)malloc((size_t)n1 * sizeof(int32_t));
    int j = 0;
    for (int i = n1; i < n; ++i) {
        if (sa[i] >= 0) {
            s1[j] = sa[i];
            j += 1;
        }
    }
    int m = 0;
    for (int i = 1; i < n; ++i) {
        if (t[i] == 1 && t[i - 1] == 0) {
            lms_pos[m] = i;
            m += 1;
        }
    }

    /* 6. Recurse if LMS names are not all unique. */
    int depth = 1;
    if (name + 1 < n1) {
        depth += sais(s1, sa1, n1, name + 1);
    } else {
        for (int i = 0; i < n1; ++i) {
            sa1[s1[i]] = i;
        }
    }

    /* 7. Final induced sort from sorted LMS order. */
    for (int i = 0; i < n; ++i) sa[i] = -1;
    get_buckets(s, n, bkt, k, 1);
    for (int i = n1 - 1; i >= 0; --i) {
        int32_t p = lms_pos[sa1[i]];
        int32_t c = s[p];
        bkt[c] -= 1;
        sa[bkt[c]] = p;
    }
    induce_sort(s, sa, t, bkt, n, k);

    free(lms_pos);
    free(sa1);
    free(s1);
    free(bkt);
    free(t);
    return depth;
}

/* O(n) exact suffix array verification via inverse suffix array (ISA). */
static int verify_sa(const int32_t *s, const int32_t *sa, int n) {
    if (sa[0] != n - 1) return 0;
    int32_t *isa = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    for (int i = 0; i < n; ++i) isa[i] = -1;
    for (int i = 0; i < n; ++i) {
        int32_t p = sa[i];
        if (p < 0 || p >= n || isa[p] != -1) {
            free(isa);
            return 0;
        }
        isa[p] = i;
    }
    int ok = 1;
    for (int i = 0; i < n - 1; ++i) {
        int32_t a = sa[i];
        int32_t b = sa[i + 1];
        if (s[a] > s[b]) {
            ok = 0;
            break;
        }
        if (s[a] == s[b]) {
            int32_t ra = (a + 1 < n) ? isa[a + 1] : -1;
            int32_t rb = (b + 1 < n) ? isa[b + 1] : -1;
            if (ra >= rb) {
                ok = 0;
                break;
            }
        }
    }
    free(isa);
    return ok;
}

static int32_t fm_occ(const int32_t *bwt, const int32_t *occ, int c, int pos) {
    int blk = pos >> 6;
    int base = blk << 6;
    int32_t cnt = occ[blk * ALPHABET_K + c];
    for (int i = base; i < pos; ++i) {
        if (bwt[i] == c) cnt += 1;
    }
    return cnt;
}

static int32_t fm_locate(const int32_t *bwt, const int32_t *occ, const int32_t *c_tbl,
                         const int32_t *sa_samp, int n, int32_t row) {
    int32_t steps = 0;
    while ((row & (SA_STRIDE - 1)) != 0) {
        int32_t c = bwt[row];
        row = c_tbl[c] + fm_occ(bwt, occ, c, row);
        steps += 1;
    }
    int32_t pos = sa_samp[row >> 4] + steps;
    return (pos >= n) ? (pos - n) : pos;
}

typedef struct {
    int64_t total_hits;
    int64_t matched_q;
    int64_t located_ok;
    int64_t bwt_runs;
    int64_t max_depth;
    int all_ok;
    U64Pair fnv;
} ContigRes;

static ContigRes run_contig(int contig_id, U64Pair fnv_in) {
    int n = GENOME_LEN + 1;
    int num_blks = (n / OCC_STRIDE) + 2;
    int num_samp = (n / SA_STRIDE) + 2;

    int32_t *s = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    int32_t *sa = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    int32_t *bwt = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    int32_t *occ = (int32_t *)calloc((size_t)(num_blks * ALPHABET_K), sizeof(int32_t));
    int32_t *sa_samp = (int32_t *)malloc((size_t)num_samp * sizeof(int32_t));
    int32_t c_tbl[ALPHABET_K + 1];
    int32_t counts[ALPHABET_K];

    gen_genome(contig_id, s, n);
    int depth = sais(s, sa, n, ALPHABET_K);
    int ok = verify_sa(s, sa, n);

    /* Build BWT, C-table, checkpoint Occ table, and sampled SA. */
    for (int c = 0; c < ALPHABET_K; ++c) counts[c] = 0;
    int64_t runs = 0;
    int32_t prev_b = -1;
    for (int i = 0; i < n; ++i) {
        if ((i & (OCC_STRIDE - 1)) == 0) {
            int blk = i >> 6;
            for (int c = 0; c < ALPHABET_K; ++c) {
                occ[blk * ALPHABET_K + c] = counts[c];
            }
        }
        if ((i & (SA_STRIDE - 1)) == 0) {
            sa_samp[i >> 4] = sa[i];
        }
        int32_t p = sa[i];
        int32_t ch = (p == 0) ? 0 : s[p - 1];
        bwt[i] = ch;
        counts[ch] += 1;
        if (ch != prev_b) {
            runs += 1;
            prev_b = ch;
        }
    }
    c_tbl[0] = 0;
    for (int c = 0; c < ALPHABET_K; ++c) {
        c_tbl[c + 1] = c_tbl[c] + counts[c];
    }

    /* Verify BWT LF-mapping inversion over 4096 trailing symbols. */
    int32_t lf_row = 0;
    int inv_steps = 4096;
    for (int step = 0; step < inv_steps; ++step) {
        int32_t ch = bwt[lf_row];
        int32_t expect = s[n - 2 - step];
        if (ch != expect) ok = 0;
        lf_row = c_tbl[ch] + fm_occ(bwt, occ, ch, lf_row);
    }

    /* FM-index backward search + sampled-SA locate benchmark workload. */
    U64Pair qrng = {
        (uint32_t)(0xD1B54A35u ^ ((uint32_t)(contig_id + 1) * 0x94D049BBu)),
        (uint32_t)(0x2545F491u ^ ((uint32_t)(contig_id + 1) * 0x4F6CDD1Du))
    };
    if (qrng.hi == 0u && qrng.lo == 0u) qrng.lo = 1u;

    int32_t pat[32];
    int64_t total_hits = 0;
    int64_t matched_q = 0;
    int64_t located_ok = 0;
    U64Pair fnv = fnv_mix_u32(fnv_in, (uint32_t)runs);
    fnv = fnv_mix_u32(fnv, (uint32_t)lf_row);

    for (int q = 0; q < QUERIES_PER_CONTIG; ++q) {
        qrng = xs64_next(qrng);
        int qlen = 10 + (int)(qrng.lo % 15u); /* 10..24 bp */
        int qpos = (int)(qrng.hi % (uint32_t)(GENOME_LEN - qlen));
        for (int j = 0; j < qlen; ++j) pat[j] = s[qpos + j];

        /* Every 4th query gets a SNP mutation (exercises zero-hit backward search). */
        if ((q & 3) == 3) {
            int mpos = (int)((qrng.lo >> 8) % (uint32_t)qlen);
            pat[mpos] = 1 + (pat[mpos] % 4);
        }

        int32_t lo = 0;
        int32_t hi = n;
        for (int j = qlen - 1; j >= 0 && lo < hi; --j) {
            int32_t ch = pat[j];
            lo = c_tbl[ch] + fm_occ(bwt, occ, ch, lo);
            hi = c_tbl[ch] + fm_occ(bwt, occ, ch, hi);
        }

        int32_t hits = (hi > lo) ? (hi - lo) : 0;
        total_hits += hits;
        if (hits > 0) {
            matched_q += 1;
            int loc_n = (hits < MAX_LOCATE_PER_QUERY) ? hits : MAX_LOCATE_PER_QUERY;
            for (int h = 0; h < loc_n; ++h) {
                int32_t loc = fm_locate(bwt, occ, c_tbl, sa_samp, n, lo + h);
                int match_ok = (loc >= 0 && loc + qlen <= GENOME_LEN);
                for (int j = 0; j < qlen && match_ok; ++j) {
                    if (s[loc + j] != pat[j]) match_ok = 0;
                }
                if (match_ok) {
                    located_ok += 1;
                } else {
                    ok = 0;
                }
                fnv = fnv_mix_u32(fnv, (uint32_t)loc);
            }
        }
        fnv = fnv_mix_u32(fnv, (uint32_t)lo);
        fnv = fnv_mix_u32(fnv, (uint32_t)hi);
    }

    free(sa_samp);
    free(occ);
    free(bwt);
    free(sa);
    free(s);

    ContigRes res = { total_hits, matched_q, located_ok, runs, (int64_t)depth, ok, fnv };
    return res;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t total_hits = 0;
    int64_t matched_q = 0;
    int64_t located_ok = 0;
    int64_t bwt_runs = 0;
    int64_t max_depth = 0;
    int all_ok = 1;
    U64Pair fnv = { 0xCBF29CE4u, 0x84222325u };

    for (int c = 0; c < scale; ++c) {
        ContigRes r = run_contig(c, fnv);
        total_hits += r.total_hits;
        matched_q += r.matched_q;
        located_ok += r.located_ok;
        bwt_runs += r.bwt_runs;
        if (r.max_depth > max_depth) max_depth = r.max_depth;
        if (!r.all_ok) all_ok = 0;
        fnv = r.fnv;
    }

    printf("bio_sais_suffix_bwt scale=%d len=%d queries=%d sais_depth=%lld bwt_runs=%lld\n",
           scale, GENOME_LEN, scale * QUERIES_PER_CONTIG,
           (long long)max_depth, (long long)bwt_runs);
    printf("result matched=%lld hits=%lld located=%lld check=%s fnv64=%08x%08x\n",
           (long long)matched_q, (long long)total_hits, (long long)located_ok,
           all_ok ? "PASS" : "FAIL", fnv.hi, fnv.lo);
    return all_ok ? 0 : 1;
}
