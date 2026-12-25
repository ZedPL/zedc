/*
 * Bioinformatics Myers 64-Bit Bit-Parallel Edit Distance + Banded Smith-Waterman
 * Affine-Gap DP + CIGAR Traceback Benchmark (C99 Reference).
 *
 * Pipeline:
 *   1. Deterministic synthetic 16,384 bp DNA genome + mutated 192 bp reads (SNPs,
 *      multi-base insertions/deletions) with 20 candidate reference windows per read
 *      (1 true locus, 2 mutated near-repeats, 17 background genomic decoys).
 *   2. Multi-word Myers 64-bit bit-parallel semi-global (infix) edit-distance filter
 *      across 3 x 64-bit pattern words (192 bp) and 224 bp reference windows.
 *   3. Banded Smith-Waterman affine-gap DP (Gotoh 3-state local alignment, band=20,
 *      match=+2, mismatch=-4, gap_open=6, gap_ext=2) with 4-bit packed traceback.
 *   4. Run-length-encoded forward CIGAR backtracking, independent CIGAR score replay
 *      verification, and 64-bit FNV-1a checksum across all Myers/SW/CIGAR outputs.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    GENOME_LEN    = 16384,
    READ_LEN      = 192,
    MYERS_WORDS   = 3,
    WIN_LEN       = 224,
    CAND_PER_READ = 20,
    ED_THRESH     = 52,
    BAND          = 20,
    BW            = 41,
    MATCH_SC      = 2,
    MISMATCH_SC   = -4,
    GAP_OPEN      = 6,
    GAP_EXT       = 2,
    GAP_OE        = 8,
    NEG_INF       = -100000000,
    READS_BASE    = 512,
    MAX_CIGAR     = 420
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

static inline Fnv64 fnv_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; ++k) {
        uint32_t lo1 = h.lo ^ ((v >> (k * 8)) & 0xFFu);
        uint64_t tlo = (uint64_t)lo1 * 435ULL;
        uint32_t nhi = (uint32_t)((uint64_t)h.hi * 435ULL + (uint64_t)lo1 * 256ULL + (tlo >> 32));
        h.hi = nhi;
        h.lo = (uint32_t)tlo;
    }
    return h;
}

static uint32_t build_genome(int *genome, uint32_t seed) {
    int prev = 0;
    for (int i = 0; i < GENOME_LEN; ++i) {
        seed = xorshift32(seed);
        int island = (i >> 8) & 3;
        int r = (int)((seed >> 5) & 15u);
        int base;
        if (r < 6) {
            base = (island == 0 || island == 2) ? (r & 1 ? 1 : 2) : (r & 1 ? 0 : 3);
        } else if (r < 10) {
            base = (prev + (int)((seed >> 11) & 3u)) & 3;
        } else {
            base = (int)((seed >> 14) & 3u);
        }
        genome[i] = base;
        prev = base;
    }
    return seed;
}

static uint32_t gen_mutated_read(const int *genome, int start_pos, int *read, uint32_t seed) {
    int qi = 0;
    int gi = start_pos;
    while (qi < READ_LEN) {
        seed = xorshift32(seed);
        if (gi >= GENOME_LEN) {
            read[qi] = (int)((seed >> 5) & 3u);
            qi += 1;
        } else {
            int r = (int)((seed >> 8) & 255u);
            int drift = (gi - start_pos) - qi;
            if (r < 14) {
                int alt = (genome[gi] + 1 + (int)((seed >> 16) % 3u)) & 3;
                read[qi] = alt;
                qi += 1;
                gi += 1;
            } else if (r < 18 && drift > -10) {
                int step = 1 + (int)((seed >> 19) & 1u);
                if (qi + step > READ_LEN) {
                    step = READ_LEN - qi;
                }
                for (int k = 0; k < step; ++k) {
                    seed = xorshift32(seed);
                    read[qi + k] = (int)((seed >> 5) & 3u);
                }
                qi += step;
            } else if (r < 22 && drift < 10 && gi + 2 < GENOME_LEN) {
                int step = 1 + (int)((seed >> 19) & 1u);
                gi += step;
            } else {
                read[qi] = genome[gi];
                qi += 1;
                gi += 1;
            }
        }
    }
    return seed;
}

static uint32_t fill_window(
    const int *genome,
    int true_pos,
    int cid,
    int *win,
    uint32_t seed
) {
    if (cid == 0) {
        seed = xorshift32(seed);
        int jitter = (int)((seed >> 6) % 17u) - 8;
        int pos = true_pos - 16 + jitter;
        if (pos < 0) pos = 0;
        if (pos + WIN_LEN > GENOME_LEN) pos = GENOME_LEN - WIN_LEN;
        for (int j = 0; j < WIN_LEN; ++j) {
            win[j] = genome[pos + j];
        }
        return seed;
    }
    if (cid <= 2) {
        seed = xorshift32(seed);
        int jitter = (int)((seed >> 6) % 15u) - 7;
        int pos = true_pos - 16 + jitter;
        if (pos < 0) pos = 0;
        if (pos + WIN_LEN > GENOME_LEN) pos = GENOME_LEN - WIN_LEN;
        int rate = (cid == 1) ? 44 : 72;
        for (int j = 0; j < WIN_LEN; ++j) {
            seed = xorshift32(seed);
            int b = genome[pos + j];
            if ((int)((seed >> 8) & 255u) < rate) {
                b = (b + 1 + (int)((seed >> 16) % 3u)) & 3;
            }
            win[j] = b;
        }
        return seed;
    }
    seed = xorshift32(seed);
    int pos = (int)((seed >> 3) % (uint32_t)(GENOME_LEN - WIN_LEN));
    for (int j = 0; j < WIN_LEN; ++j) {
        win[j] = genome[pos + j];
    }
    return seed;
}

static void build_peq(const int *read, uint64_t peq[4 * MYERS_WORDS]) {
    for (int i = 0; i < 4 * MYERS_WORDS; ++i) {
        peq[i] = 0ULL;
    }
    for (int i = 0; i < READ_LEN; ++i) {
        int ch = read[i];
        int w = i >> 6;
        int bit = i & 63;
        peq[ch * MYERS_WORDS + w] |= (1ULL << bit);
    }
}

static void myers_semiglobal(
    const uint64_t peq[4 * MYERS_WORDS],
    const int *win,
    int *out_ed,
    int *out_end_j
) {
    uint64_t vp[MYERS_WORDS];
    uint64_t vn[MYERS_WORDS];
    for (int b = 0; b < MYERS_WORDS; ++b) {
        vp[b] = ~0ULL;
        vn[b] = 0ULL;
    }
    int score = READ_LEN;
    int best_ed = READ_LEN;
    int best_j = 0;
    for (int j = 0; j < WIN_LEN; ++j) {
        int base_off = win[j] * MYERS_WORDS;
        int hin = 0;
        for (int b = 0; b < MYERS_WORDS; ++b) {
            uint64_t pv = vp[b];
            uint64_t mv = vn[b];
            uint64_t eq = peq[base_off + b];
            uint64_t xv = eq | mv;
            uint64_t eqm = eq | (hin < 0 ? 1ULL : 0ULL);
            uint64_t xh = (((eqm & pv) + pv) ^ pv) | eqm;
            uint64_t ph = mv | ~(xh | pv);
            uint64_t mh = pv & xh;
            int hout = (int)((ph >> 63) & 1ULL) - (int)((mh >> 63) & 1ULL);
            uint64_t ph_s = (ph << 1) | (hin > 0 ? 1ULL : 0ULL);
            uint64_t mh_s = (mh << 1) | (hin < 0 ? 1ULL : 0ULL);
            vp[b] = mh_s | ~(xv | ph_s);
            vn[b] = ph_s & xv;
            hin = hout;
        }
        score += hin;
        if (score < best_ed) {
            best_ed = score;
            best_j = j;
        }
    }
    *out_ed = best_ed;
    *out_end_j = best_j;
}

typedef struct {
    int score;
    int best_i;
    int best_k;
    int best_j;
} SwBest;

static SwBest sw_banded_dp(
    const int *q,
    const int *win,
    int diag_off,
    int *hp,
    int *hc,
    int *ep,
    int *ec,
    int *tb
) {
    for (int k = 0; k < BW; ++k) {
        hp[k] = 0;
        ep[k] = NEG_INF;
    }
    SwBest best = {0, 0, 0, 0};
    for (int i = 0; i < READ_LEN; ++i) {
        int qi = q[i];
        int row_off = i * BW;
        int h_left = 0;
        int f_prev = NEG_INF;
        for (int k = 0; k < BW; ++k) {
            int j = i + diag_off + (k - BAND);
            if (j < 0 || j >= WIN_LEN) {
                hc[k] = 0;
                ec[k] = NEG_INF;
                tb[row_off + k] = 0;
                h_left = 0;
                f_prev = NEG_INF;
                continue;
            }
            int h_diag = (i == 0 || j == 0) ? 0 : hp[k];
            int sc_diag = h_diag + (qi == win[j] ? MATCH_SC : MISMATCH_SC);

            int e_val = NEG_INF;
            int e_flag = 0;
            if (i > 0 && k + 1 < BW) {
                int e_open = hp[k + 1] - GAP_OE;
                int e_ext = ep[k + 1] - GAP_EXT;
                if (e_ext > e_open) {
                    e_val = e_ext;
                    e_flag = 4;
                } else {
                    e_val = e_open;
                    e_flag = 0;
                }
            }

            int f_val = NEG_INF;
            int f_flag = 0;
            if (j > 0 && k > 0) {
                int f_open = h_left - GAP_OE;
                int f_ext = f_prev - GAP_EXT;
                if (f_ext > f_open) {
                    f_val = f_ext;
                    f_flag = 8;
                } else {
                    f_val = f_open;
                    f_flag = 0;
                }
            }

            int h_val = 0;
            int h_src = 0;
            if (sc_diag > h_val) {
                h_val = sc_diag;
                h_src = 1;
            }
            if (e_val > h_val) {
                h_val = e_val;
                h_src = 2;
            }
            if (f_val > h_val) {
                h_val = f_val;
                h_src = 3;
            }

            hc[k] = h_val;
            ec[k] = e_val;
            tb[row_off + k] = h_src | e_flag | f_flag;
            h_left = h_val;
            f_prev = f_val;

            if (h_val > best.score) {
                best.score = h_val;
                best.best_i = i;
                best.best_k = k;
                best.best_j = j;
            }
        }
        for (int k = 0; k < BW; ++k) {
            hp[k] = hc[k];
            ep[k] = ec[k];
        }
    }
    return best;
}

typedef struct {
    int n_ops;
    int cm;
    int ci;
    int cd;
    int q_start;
    int t_start;
} CigarInfo;

static CigarInfo sw_backtrack(
    const int *tb,
    SwBest best,
    int diag_off,
    int *crev,
    int *cfwd
) {
    CigarInfo info = {0, 0, 0, 0, 0, 0};
    if (best.score <= 0) {
        return info;
    }
    int i = best.best_i;
    int k = best.best_k;
    int state = 0;
    int n_rev = 0;
    while (i >= 0 && k >= 0 && k < BW) {
        int j = i + diag_off + (k - BAND);
        if (j < 0 || j >= WIN_LEN) {
            break;
        }
        int cell = tb[i * BW + k];
        int op = -1;
        int next_state = 0;
        if (state == 0) {
            int src = cell & 3;
            if (src == 0) {
                break;
            }
            if (src == 1) {
                op = 0;
                i -= 1;
                next_state = 0;
            } else if (src == 2) {
                op = 1;
                next_state = (cell & 4) ? 1 : 0;
                i -= 1;
                k += 1;
            } else {
                op = 2;
                next_state = (cell & 8) ? 2 : 0;
                k -= 1;
            }
        } else if (state == 1) {
            op = 1;
            next_state = (cell & 4) ? 1 : 0;
            i -= 1;
            k += 1;
        } else {
            op = 2;
            next_state = (cell & 8) ? 2 : 0;
            k -= 1;
        }
        state = next_state;
        if (op == 0) {
            info.cm += 1;
        } else if (op == 1) {
            info.ci += 1;
        } else {
            info.cd += 1;
        }
        if (n_rev > 0 && (crev[n_rev - 1] & 3) == op) {
            crev[n_rev - 1] += 4;
        } else if (n_rev < MAX_CIGAR) {
            crev[n_rev] = 4 | op;
            n_rev += 1;
        }
    }
    for (int idx = 0; idx < n_rev; ++idx) {
        cfwd[idx] = crev[n_rev - 1 - idx];
    }
    info.n_ops = n_rev;
    info.q_start = best.best_i + 1 - (info.cm + info.ci);
    info.t_start = best.best_j + 1 - (info.cm + info.cd);
    return info;
}

static int verify_cigar(
    const int *q,
    const int *win,
    const int *cfwd,
    CigarInfo info,
    int expected_score
) {
    if (expected_score <= 0) {
        return info.n_ops == 0 ? 1 : 0;
    }
    int qi = info.q_start;
    int ti = info.t_start;
    int sc = 0;
    for (int idx = 0; idx < info.n_ops; ++idx) {
        int code = cfwd[idx];
        int op = code & 3;
        int len = code >> 2;
        if (op == 0) {
            for (int c = 0; c < len; ++c) {
                if (qi < 0 || qi >= READ_LEN || ti < 0 || ti >= WIN_LEN) {
                    return 0;
                }
                sc += (q[qi] == win[ti]) ? MATCH_SC : MISMATCH_SC;
                qi += 1;
                ti += 1;
            }
        } else if (op == 1) {
            sc -= GAP_OPEN + GAP_EXT * len;
            qi += len;
        } else {
            sc -= GAP_OPEN + GAP_EXT * len;
            ti += len;
        }
    }
    return sc == expected_score ? 1 : 0;
}

static int parse_scale(const char *s) {
    int acc = 0;
    int ok = (s[0] != '\0');
    for (int i = 0; s[i] != '\0' && ok; ++i) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && acc * 10 + d <= 1000000) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0) ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int n_reads = READS_BASE * scale;

    int *genome = (int *)calloc((size_t)GENOME_LEN, sizeof(int));
    int *read = (int *)calloc((size_t)READ_LEN, sizeof(int));
    int *wins = (int *)calloc((size_t)(CAND_PER_READ * WIN_LEN), sizeof(int));
    int *cand_ed = (int *)calloc((size_t)CAND_PER_READ, sizeof(int));
    int *cand_end = (int *)calloc((size_t)CAND_PER_READ, sizeof(int));
    int *hp = (int *)calloc((size_t)BW, sizeof(int));
    int *hc = (int *)calloc((size_t)BW, sizeof(int));
    int *ep = (int *)calloc((size_t)BW, sizeof(int));
    int *ec = (int *)calloc((size_t)BW, sizeof(int));
    int *tb = (int *)calloc((size_t)(READ_LEN * BW), sizeof(int));
    int *crev = (int *)calloc((size_t)MAX_CIGAR, sizeof(int));
    int *cfwd = (int *)calloc((size_t)MAX_CIGAR, sizeof(int));
    uint64_t peq[4 * MYERS_WORDS];

    if (!genome || !read || !wins || !cand_ed || !cand_end || !hp || !hc || !ep || !ec || !tb || !crev ||
        !cfwd) {
        return 1;
    }

    uint32_t seed = 2654435769u;
    seed = build_genome(genome, seed);

    Fnv64 h = {3421674724u, 2216829733u};
    int64_t myers_evals = 0;
    int64_t myers_total_ed = 0;
    int64_t sw_evals = 0;
    int64_t sw_total_score = 0;
    int64_t total_ops = 0;
    int64_t total_m = 0;
    int64_t total_i = 0;
    int64_t total_d = 0;
    int64_t verified = 0;

    for (int rid = 0; rid < n_reads; ++rid) {
        seed = xorshift32(seed);
        int true_pos = 32 + (int)((seed >> 4) % (uint32_t)(GENOME_LEN - WIN_LEN - 64));
        seed = gen_mutated_read(genome, true_pos, read, seed);
        build_peq(read, peq);

        int best_cid = 0;
        int best_ed = READ_LEN + 1;
        for (int cid = 0; cid < CAND_PER_READ; ++cid) {
            int *w = wins + cid * WIN_LEN;
            seed = fill_window(genome, true_pos, cid, w, seed);
            int ed = 0;
            int end_j = 0;
            myers_semiglobal(peq, w, &ed, &end_j);
            cand_ed[cid] = ed;
            cand_end[cid] = end_j;
            myers_evals += 1;
            myers_total_ed += ed;
            h = fnv_u32(h, (uint32_t)ed);
            h = fnv_u32(h, (uint32_t)end_j);
            if (ed < best_ed) {
                best_ed = ed;
                best_cid = cid;
            }
        }

        for (int cid = 0; cid < CAND_PER_READ; ++cid) {
            if (cid != best_cid && cand_ed[cid] > ED_THRESH) {
                continue;
            }
            const int *w = wins + cid * WIN_LEN;
            int diag_off = cand_end[cid] - (READ_LEN - 1);
            if (diag_off < -BAND) diag_off = -BAND;
            if (diag_off > WIN_LEN - READ_LEN + BAND) diag_off = WIN_LEN - READ_LEN + BAND;

            SwBest sw = sw_banded_dp(read, w, diag_off, hp, hc, ep, ec, tb);
            CigarInfo cig = sw_backtrack(tb, sw, diag_off, crev, cfwd);
            int ok = verify_cigar(read, w, cfwd, cig, sw.score);

            sw_evals += 1;
            sw_total_score += sw.score;
            total_ops += cig.n_ops;
            total_m += cig.cm;
            total_i += cig.ci;
            total_d += cig.cd;
            verified += ok;

            h = fnv_u32(h, (uint32_t)sw.score);
            h = fnv_u32(h, (uint32_t)cig.q_start);
            h = fnv_u32(h, (uint32_t)cig.t_start);
            h = fnv_u32(h, (uint32_t)cig.n_ops);
            for (int idx = 0; idx < cig.n_ops; ++idx) {
                h = fnv_u32(h, (uint32_t)cfwd[idx]);
            }
        }
    }

    printf(
        "bio_myers_banded_sw_align scale=%d reads=%d qlen=%d win=%d cands=%d band=%d\n",
        scale,
        n_reads,
        READ_LEN,
        WIN_LEN,
        CAND_PER_READ,
        BAND
    );
    printf(
        "myers evals=%lld total_ed=%lld sw_evals=%lld sw_score=%lld\n",
        (long long)myers_evals,
        (long long)myers_total_ed,
        (long long)sw_evals,
        (long long)sw_total_score
    );
    printf(
        "cigar ops=%lld m=%lld i=%lld d=%lld verified=%lld/%lld fnv64=%08x%08x\n",
        (long long)total_ops,
        (long long)total_m,
        (long long)total_i,
        (long long)total_d,
        (long long)verified,
        (long long)sw_evals,
        h.hi,
        h.lo
    );

    free(genome);
    free(read);
    free(wins);
    free(cand_ed);
    free(cand_end);
    free(hp);
    free(hc);
    free(ep);
    free(ec);
    free(tb);
    free(crev);
    free(cfwd);
    return 0;
}
