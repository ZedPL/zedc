#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    ALPHA = 5,
    REF_LEN = 4096,
    TEXT_N = 4097,
    CK_SHIFT = 5,
    CK_MASK = 31,
    NUM_CP = 129,
    READ_LEN = 96,
    SEED_LEN = 14,
    NUM_SEEDS = 5,
    MAX_HITS_PER_SEED = 4,
    MAX_CANDS = 6,
    BAND = 12,
    BAND_W = 25,
    READS_PER_SCALE = 256,
    MATCH_SC = 2,
    MISMATCH_SC = -4,
    GAP_OPEN = 6,
    GAP_EXT = 1,
    MIN_MAP_SCORE = 60,
    NEG_INF = -100000000
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int32_t *sa;
    int32_t *bwt;
    int32_t c_tab[ALPHA];
    int32_t *occ_cp;
} FmIndex;

typedef struct {
    int32_t score;
    int32_t ref_pos;
    int32_t cigar_m;
    int32_t cigar_id;
} SwHit;

static inline uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static inline Fnv64 fnv_mix_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; ++k) {
        uint64_t lo1 = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t tlo = lo1 * 435u;
        uint64_t nhi = (uint64_t)h.hi * 435u + lo1 * 256u + (tlo >> 32);
        h.hi = (uint32_t)(nhi & 0xFFFFFFFFu);
        h.lo = (uint32_t)(tlo & 0xFFFFFFFFu);
    }
    return h;
}

static void gen_ref(int32_t *ref) {
    uint32_t s = 2654435769u;
    for (int i = 0; i < REF_LEN; ++i) {
        s = xorshift32(s);
        ref[i] = 1 + (int32_t)((s >> 3) & 3u);
    }
    for (int r = 0; r < 16; ++r) {
        int src = 64 + r * 192;
        int dst = 320 + r * 224;
        if (dst + 48 <= REF_LEN) {
            for (int j = 0; j < 48; ++j) {
                s = xorshift32(s);
                if ((s & 31u) == 0u) {
                    ref[dst + j] = 1 + (int32_t)((s >> 5) & 3u);
                } else {
                    ref[dst + j] = ref[src + j];
                }
            }
        }
    }
    ref[REF_LEN] = 0;
}

static void build_sa(const int32_t *ref, int32_t *sa) {
    int32_t *rk = (int32_t *)malloc((size_t)TEXT_N * sizeof(int32_t));
    int32_t *nrk = (int32_t *)malloc((size_t)TEXT_N * sizeof(int32_t));
    int32_t *tmp = (int32_t *)malloc((size_t)TEXT_N * sizeof(int32_t));
    int32_t *cnt = (int32_t *)malloc((size_t)(TEXT_N + 2) * sizeof(int32_t));
    for (int i = 0; i < TEXT_N; ++i) {
        sa[i] = i;
        rk[i] = ref[i];
    }
    int m = ALPHA;
    for (int k = 1; k < TEXT_N; k <<= 1) {
        int m2 = m + 1;
        for (int i = 0; i < m2; ++i) cnt[i] = 0;
        for (int i = 0; i < TEXT_N; ++i) {
            int key = (i + k < TEXT_N) ? (rk[i + k] + 1) : 0;
            cnt[key]++;
        }
        int acc = 0;
        for (int i = 0; i < m2; ++i) {
            int c = cnt[i];
            cnt[i] = acc;
            acc += c;
        }
        for (int i = 0; i < TEXT_N; ++i) {
            int idx = sa[i];
            int key = (idx + k < TEXT_N) ? (rk[idx + k] + 1) : 0;
            tmp[cnt[key]++] = idx;
        }
        for (int i = 0; i < m; ++i) cnt[i] = 0;
        for (int i = 0; i < TEXT_N; ++i) cnt[rk[tmp[i]]]++;
        acc = 0;
        for (int i = 0; i < m; ++i) {
            int c = cnt[i];
            cnt[i] = acc;
            acc += c;
        }
        for (int i = 0; i < TEXT_N; ++i) {
            int idx = tmp[i];
            sa[cnt[rk[idx]]++] = idx;
        }
        nrk[sa[0]] = 0;
        int classes = 1;
        for (int i = 1; i < TEXT_N; ++i) {
            int a = sa[i - 1];
            int b = sa[i];
            int a2 = (a + k < TEXT_N) ? rk[a + k] : -1;
            int b2 = (b + k < TEXT_N) ? rk[b + k] : -1;
            if (rk[a] != rk[b] || a2 != b2) classes++;
            nrk[b] = classes - 1;
        }
        int32_t *swp = rk;
        rk = nrk;
        nrk = swp;
        m = classes;
        if (classes == TEXT_N) break;
    }
    free(rk);
    free(nrk);
    free(tmp);
    free(cnt);
}

static void build_fm(const int32_t *ref, FmIndex *fm) {
    build_sa(ref, fm->sa);
    int32_t run[ALPHA] = {0, 0, 0, 0, 0};
    for (int i = 0; i < TEXT_N; ++i) {
        if ((i & CK_MASK) == 0) {
            int base = (i >> CK_SHIFT) * ALPHA;
            for (int c = 0; c < ALPHA; ++c) fm->occ_cp[base + c] = run[c];
        }
        int b = (fm->sa[i] == 0) ? 0 : ref[fm->sa[i] - 1];
        fm->bwt[i] = b;
        run[b]++;
    }
    int acc = 0;
    for (int c = 0; c < ALPHA; ++c) {
        fm->c_tab[c] = acc;
        acc += run[c];
    }
}

static inline int fm_occ(const FmIndex *fm, int c, int pos) {
    int cp = pos >> CK_SHIFT;
    int base = cp << CK_SHIFT;
    int acc = fm->occ_cp[cp * ALPHA + c];
    for (int i = base; i < pos; ++i) {
        if (fm->bwt[i] == c) acc++;
    }
    return acc;
}

static void fm_search(const FmIndex *fm, const int32_t *q, int q_off, int q_len, int *out_l, int *out_r) {
    int l = 0;
    int r = TEXT_N;
    for (int k = q_len - 1; k >= 0 && l < r; --k) {
        int c = q[q_off + k];
        l = fm->c_tab[c] + fm_occ(fm, c, l);
        r = fm->c_tab[c] + fm_occ(fm, c, r);
    }
    *out_l = l;
    *out_r = r;
}

static void gen_read(const int32_t *ref, int read_id, int32_t *q_fwd, int32_t *q_rev) {
    uint32_t s = ((uint32_t)(1973011 + read_id * 1103515245u)) | 1u;
    s = xorshift32(s);
    int noise = (read_id % 13 == 12);
    int true_strand = (int)(s & 1u);
    s = xorshift32(s);
    int max_orig = REF_LEN - READ_LEN - 8;
    int rp = (int)(s % (uint32_t)max_orig);
    int32_t raw[READ_LEN];
    if (noise) {
        for (int i = 0; i < READ_LEN; ++i) {
            s = xorshift32(s);
            raw[i] = 1 + (int32_t)((s >> 4) & 3u);
        }
    } else {
        for (int i = 0; i < READ_LEN; ++i) {
            s = xorshift32(s);
            uint32_t r = s & 63u;
            if (r == 0u) {
                raw[i] = 1 + (int32_t)((s >> 6) & 3u);
            } else if (r == 1u && rp + 1 < REF_LEN) {
                rp++;
                raw[i] = ref[rp];
                if (rp + 1 < REF_LEN) rp++;
            } else if (r == 2u || r == 3u) {
                int b = ref[rp];
                int step = 1 + (int)((s >> 6) % 3u);
                raw[i] = 1 + ((b - 1 + step) & 3);
                if (rp + 1 < REF_LEN) rp++;
            } else {
                raw[i] = ref[rp];
                if (rp + 1 < REF_LEN) rp++;
            }
        }
    }
    for (int i = 0; i < READ_LEN; ++i) {
        int b = raw[i];
        int rcb = 5 - raw[READ_LEN - 1 - i];
        if (true_strand == 0) {
            q_fwd[i] = b;
            q_rev[i] = rcb;
        } else {
            q_fwd[i] = rcb;
            q_rev[i] = b;
        }
    }
}

static SwHit banded_sw(
    const int32_t *ref,
    const int32_t *q,
    int anchor,
    int32_t *h_prev,
    int32_t *h_curr,
    int32_t *f_prev,
    int32_t *f_curr,
    int32_t *tb
) {
    int w_start = anchor - BAND;
    if (w_start < 0) w_start = 0;
    int w_end = anchor + READ_LEN + BAND;
    if (w_end > REF_LEN) w_end = REF_LEN;
    int w_len = w_end - w_start;
    int base_off = anchor - w_start;

    int best_sc = 0;
    int best_i = -1;
    int best_d = -1;

    for (int i = 0; i < READ_LEN; ++i) {
        int j_center = base_off + i;
        int e_curr = NEG_INF;
        int row_off = i * BAND_W;
        for (int d = 0; d < BAND_W; ++d) {
            int j = j_center + (d - BAND);
            if (j < 0 || j >= w_len) {
                h_curr[d] = 0;
                f_curr[d] = NEG_INF;
                e_curr = NEG_INF;
                tb[row_off + d] = 0;
            } else {
                int diag_h = (i == 0 || j == 0) ? 0 : h_prev[d];
                int up_h = (i == 0 || d + 1 >= BAND_W) ? NEG_INF : h_prev[d + 1];
                int up_f = (i == 0 || d + 1 >= BAND_W) ? NEG_INF : f_prev[d + 1];
                int fo = up_h - GAP_OPEN - GAP_EXT;
                int fe = up_f - GAP_EXT;
                int f_val = (fo > fe) ? fo : fe;

                int left_h = (d == 0) ? NEG_INF : h_curr[d - 1];
                int eo = left_h - GAP_OPEN - GAP_EXT;
                int ee = e_curr - GAP_EXT;
                int e_val = (eo > ee) ? eo : ee;

                int sub = (q[i] == ref[w_start + j]) ? MATCH_SC : MISMATCH_SC;
                int m_val = diag_h + sub;

                int h_val = 0;
                int dir = 0;
                if (m_val > h_val) {
                    h_val = m_val;
                    dir = 1;
                }
                if (f_val > h_val) {
                    h_val = f_val;
                    dir = 2;
                }
                if (e_val > h_val) {
                    h_val = e_val;
                    dir = 3;
                }
                h_curr[d] = h_val;
                f_curr[d] = f_val;
                e_curr = e_val;
                tb[row_off + d] = dir;
                if (h_val > best_sc) {
                    best_sc = h_val;
                    best_i = i;
                    best_d = d;
                }
            }
        }
        int32_t *tmp = h_prev;
        h_prev = h_curr;
        h_curr = tmp;
        tmp = f_prev;
        f_prev = f_curr;
        f_curr = tmp;
    }

    int ci = best_i;
    int cd = best_d;
    int cm = 0;
    int cid = 0;
    int ref_pos = anchor;
    while (ci >= 0 && cd >= 0 && cd < BAND_W) {
        int dir = tb[ci * BAND_W + cd];
        if (dir == 0) break;
        if (dir == 1) {
            cm++;
            ref_pos = anchor + ci + (cd - BAND);
            ci--;
        } else if (dir == 2) {
            cid++;
            ci--;
            cd++;
        } else {
            cid++;
            cd--;
        }
    }
    SwHit hit = {best_sc, ref_pos, cm, cid};
    return hit;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *s = argv[1];
    if (!s || !s[0]) return 1;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        int d = s[i] - '0';
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int num_reads = scale * READS_PER_SCALE;

    int32_t *ref = (int32_t *)malloc((size_t)TEXT_N * sizeof(int32_t));
    FmIndex fm;
    fm.sa = (int32_t *)malloc((size_t)TEXT_N * sizeof(int32_t));
    fm.bwt = (int32_t *)malloc((size_t)TEXT_N * sizeof(int32_t));
    fm.occ_cp = (int32_t *)malloc((size_t)(NUM_CP * ALPHA) * sizeof(int32_t));

    gen_ref(ref);
    build_fm(ref, &fm);

    Fnv64 h = {3421674724u, 2216829733u};
    for (int c = 0; c < ALPHA; ++c) h = fnv_mix_u32(h, (uint32_t)fm.c_tab[c]);
    for (int i = 0; i < TEXT_N; i += 64) h = fnv_mix_u32(h, (uint32_t)fm.sa[i]);

    int32_t q_fwd[READ_LEN];
    int32_t q_rev[READ_LEN];
    int32_t h_prev[BAND_W];
    int32_t h_curr[BAND_W];
    int32_t f_prev[BAND_W];
    int32_t f_curr[BAND_W];
    int32_t tb[READ_LEN * BAND_W];

    int64_t mapped = 0;
    int64_t rev_mapped = 0;
    int64_t exact_seeds = 0;
    int64_t sw_evals = 0;
    int64_t score_sum = 0;
    int64_t sec_sum = 0;
    int64_t cigar_m = 0;
    int64_t cigar_id = 0;

    for (int rid = 0; rid < num_reads; ++rid) {
        gen_read(ref, rid, q_fwd, q_rev);
        int cand_pos[MAX_CANDS];
        int cand_strand[MAX_CANDS];
        int n_cands = 0;

        for (int strand = 0; strand < 2; ++strand) {
            const int32_t *q = (strand == 0) ? q_fwd : q_rev;
            for (int si = 0; si < NUM_SEEDS; ++si) {
                int soff = 4 + si * 18;
                int l = 0, r = 0;
                fm_search(&fm, q, soff, SEED_LEN, &l, &r);
                if (r > l) {
                    exact_seeds++;
                    int lim = (r < l + MAX_HITS_PER_SEED) ? r : (l + MAX_HITS_PER_SEED);
                    for (int hi = l; hi < lim && n_cands < MAX_CANDS; ++hi) {
                        int est = fm.sa[hi] - soff;
                        if (est < 0) est = 0;
                        if (est >= REF_LEN) est = REF_LEN - 1;
                        int dup = 0;
                        for (int c = 0; c < n_cands; ++c) {
                            int diff = cand_pos[c] - est;
                            if (diff < 0) diff = -diff;
                            if (cand_strand[c] == strand && diff <= 8) {
                                dup = 1;
                                break;
                            }
                        }
                        if (!dup) {
                            cand_pos[n_cands] = est;
                            cand_strand[n_cands] = strand;
                            n_cands++;
                        }
                    }
                }
            }
        }

        int best_sc = 0;
        int sec_sc = 0;
        int best_strand = 0;
        int best_pos = 0;
        int best_cm = 0;
        int best_cid = 0;
        for (int c = 0; c < n_cands; ++c) {
            const int32_t *q = (cand_strand[c] == 0) ? q_fwd : q_rev;
            SwHit hit = banded_sw(ref, q, cand_pos[c], h_prev, h_curr, f_prev, f_curr, tb);
            sw_evals++;
            if (hit.score > best_sc) {
                sec_sc = best_sc;
                best_sc = hit.score;
                best_strand = cand_strand[c];
                best_pos = hit.ref_pos;
                best_cm = hit.cigar_m;
                best_cid = hit.cigar_id;
            } else if (hit.score > sec_sc) {
                sec_sc = hit.score;
            }
        }

        int is_map = (best_sc >= MIN_MAP_SCORE) ? 1 : 0;
        if (is_map) {
            mapped++;
            if (best_strand == 1) rev_mapped++;
            score_sum += best_sc;
            sec_sum += sec_sc;
            cigar_m += best_cm;
            cigar_id += best_cid;
        }
        h = fnv_mix_u32(h, (uint32_t)rid);
        h = fnv_mix_u32(h, (uint32_t)(is_map * 2 + best_strand));
        h = fnv_mix_u32(h, (uint32_t)best_sc);
        h = fnv_mix_u32(h, (uint32_t)sec_sc);
        h = fnv_mix_u32(h, (uint32_t)best_pos);
        h = fnv_mix_u32(h, (uint32_t)(best_cm * 256 + best_cid));
    }

    printf("bio_bwa_fm_align scale=%d ref_len=%d reads=%d read_len=%d seed_len=%d band=%d\n",
           scale, REF_LEN, num_reads, READ_LEN, SEED_LEN, BAND);
    printf("result mapped=%lld rev_mapped=%lld exact_seeds=%lld sw_evals=%lld score_sum=%lld "
           "sec_sum=%lld cigar_m=%lld cigar_id=%lld fnv64=%08x%08x\n",
           (long long)mapped, (long long)rev_mapped, (long long)exact_seeds, (long long)sw_evals,
           (long long)score_sum, (long long)sec_sum, (long long)cigar_m, (long long)cigar_id,
           h.hi, h.lo);

    free(ref);
    free(fm.sa);
    free(fm.bwt);
    free(fm.occ_cp);
    return 0;
}
