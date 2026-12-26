#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    SEQ_LEN = 192,
    BAND = 20,
    BW = 2 * BAND + 1,
    DNA_PAIRS_BASE = 128,
    PROT_PAIRS_BASE = 96,
    DNA_MATCH = 2,
    DNA_MISMATCH = -4,
    DNA_GAP_OPEN = 4,
    DNA_GAP_EXT = 2,
    PROT_GAP_OPEN = 11,
    PROT_GAP_EXT = 1,
    NEG_INF = -100000000,
    MAX_CIGAR = 2 * SEQ_LEN + 4
};

/* Standard 20x20 BLOSUM62 amino acid substitution matrix (ARNDCQEGHILKMFPSTWYV). */
static const int BLOSUM62[400] = {
     4,-1,-2,-2, 0,-1,-1, 0,-2,-1,-1,-1,-1,-2,-1, 1, 0,-3,-2, 0,
    -1, 5, 0,-2,-3, 1, 0,-2, 0,-3,-2, 2,-1,-3,-2,-1,-1,-3,-2,-3,
    -2, 0, 6, 1,-3, 0, 0, 0, 1,-3,-3, 0,-2,-3,-2, 1, 0,-4,-2,-3,
    -2,-2, 1, 6,-3, 0, 2,-1,-1,-3,-4,-1,-3,-3,-1, 0,-1,-4,-3,-3,
     0,-3,-3,-3, 9,-3,-4,-3,-3,-1,-1,-3,-1,-2,-3,-1,-1,-2,-2,-1,
    -1, 1, 0, 0,-3, 5, 2,-2, 0,-3,-2, 1, 0,-3,-1, 0,-1,-2,-1,-2,
    -1, 0, 0, 2,-4, 2, 5,-2, 0,-3,-3, 1,-2,-3,-1, 0,-1,-3,-2,-2,
     0,-2, 0,-1,-3,-2,-2, 6,-2,-4,-4,-2,-3,-3,-2, 0,-2,-2,-3,-3,
    -2, 0, 1,-1,-3, 0, 0,-2, 8,-3,-3,-1,-2,-1,-2,-1,-2,-2, 2,-3,
    -1,-3,-3,-3,-1,-3,-3,-4,-3, 4, 2,-3, 1, 0,-3,-2,-1,-3,-1, 3,
    -1,-2,-3,-4,-1,-2,-3,-4,-3, 2, 4,-2, 2, 0,-3,-2,-1,-2,-1, 1,
    -1, 2, 0,-1,-3, 1, 1,-2,-1,-3,-2, 5,-1,-3,-1, 0,-1,-3,-2,-2,
    -1,-1,-2,-3,-1, 0,-2,-3,-2, 1, 2,-1, 5, 0,-2,-1,-1,-1,-1, 1,
    -2,-3,-3,-3,-2,-3,-3,-3,-1, 0, 0,-3, 0, 6,-4,-2,-2, 1, 3,-1,
    -1,-2,-2,-1,-3,-1,-1,-2,-2,-3,-3,-1,-2,-4, 7,-1,-1,-4,-3,-2,
     1,-1, 1, 0,-1, 0, 0, 0,-1,-2,-2, 0,-1,-2,-1, 4, 1,-3,-2,-2,
     0,-1, 0,-1,-1,-1,-1,-2,-2,-1,-1,-1,-1,-2,-1, 1, 5,-2,-2, 0,
    -3,-3,-4,-4,-2,-2,-3,-2,-2,-3,-2,-3,-1, 1,-4,-3,-2,11, 2,-3,
    -2,-2,-2,-3,-2,-1,-2,-3, 2,-1,-1,-2,-1, 3,-3,-2,-2, 2, 7,-1,
     0,-3,-3,-3,-1,-2,-2,-3,-3, 3, 1,-2, 1,-1,-2,-2, 0,-3,-1, 4
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int score;
    int end_i;
    int end_j;
} AlignPeak;

typedef struct {
    int n_ops;
    int start_i;
    int start_j;
    int cm;
    int cd;
    int ci;
} TraceRes;

typedef struct {
    int q[SEQ_LEN];
    int t[SEQ_LEN];
    int hp[BW];
    int hc[BW];
    int fp[BW];
    int fc[BW];
    int tb[(SEQ_LEN + 1) * BW];
    int crev[MAX_CIGAR];
    int cfwd[MAX_CIGAR];
} Work;

static uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static Fnv64 fnv_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t lo1 = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t tlo = lo1 * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + lo1 * 256ULL + (tlo >> 32)) & 0xffffffffULL;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(tlo & 0xffffffffULL);
    }
    return h;
}

static Fnv64 fnv_i64(Fnv64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    h = fnv_u32(h, (uint32_t)(u & 0xffffffffULL));
    h = fnv_u32(h, (uint32_t)((u >> 32) & 0xffffffffULL));
    return h;
}

static int sub_score(int is_prot, int a, int b) {
    if (is_prot) {
        return BLOSUM62[a * 20 + b];
    }
    return (a == b) ? DNA_MATCH : DNA_MISMATCH;
}

/* Generate a realistic local-alignment pair: random flanking regions + homologous core with indels. */
static uint32_t gen_local_pair(int *q, int *t, int is_prot, uint32_t s) {
    int alpha = is_prot ? 20 : 4;
    for (int i = 0; i < SEQ_LEN; i++) {
        s = xorshift32(s);
        t[i] = (int)((s >> 3) % (uint32_t)alpha);
    }
    s = xorshift32(s);
    int flank_l = 16 + (int)((s >> 5) & 31u);
    s = xorshift32(s);
    int core_len = 96 + (int)((s >> 7) & 31u);
    if (flank_l + core_len > SEQ_LEN - 12) {
        core_len = SEQ_LEN - 12 - flank_l;
    }
    s = xorshift32(s);
    int init_shift = (int)((s >> 9) % 13u) - 6;
    int qi = 0;
    while (qi < flank_l) {
        s = xorshift32(s);
        q[qi] = (int)((s >> 4) % (uint32_t)alpha);
        qi++;
    }
    int ti = flank_l + init_shift;
    if (ti < 0) ti = 0;
    if (ti >= SEQ_LEN) ti = SEQ_LEN - 1;
    int core_end = flank_l + core_len;
    while (qi < core_end) {
        if (ti >= SEQ_LEN) {
            s = xorshift32(s);
            q[qi] = (int)((s >> 6) % (uint32_t)alpha);
            qi++;
        } else {
            s = xorshift32(s);
            uint32_t r = (s >> 8) & 255u;
            int drift = ti - qi;
            if (r < 24u) {
                int alt = (t[ti] + 1 + (int)((s >> 16) % (uint32_t)(alpha - 1))) % alpha;
                q[qi] = alt;
                qi++;
                ti++;
            } else if (r < 34u && drift > -(BAND - 6)) {
                s = xorshift32(s);
                int glen = 1 + (int)((s >> 6) & 3u);
                for (int g = 0; g < glen && qi < core_end; g++) {
                    s = xorshift32(s);
                    q[qi] = (int)((s >> 5) % (uint32_t)alpha);
                    qi++;
                }
            } else if (r < 44u && drift < (BAND - 6) && ti + 1 < SEQ_LEN) {
                s = xorshift32(s);
                int glen = 1 + (int)((s >> 6) & 3u);
                if (ti + glen < SEQ_LEN) {
                    ti += glen;
                } else {
                    ti++;
                }
            } else {
                q[qi] = t[ti];
                qi++;
                ti++;
            }
        }
    }
    while (qi < SEQ_LEN) {
        s = xorshift32(s);
        q[qi] = (int)((s >> 4) % (uint32_t)alpha);
        qi++;
    }
    return s;
}

static AlignPeak sw_banded_dp(Work *w, int is_prot, int gap_open, int gap_ext) {
    int gap_oe = gap_open + gap_ext;
    for (int b = 0; b < BW; b++) {
        w->hp[b] = 0;
        w->fp[b] = NEG_INF;
    }
    int best_score = 0;
    int best_i = 0;
    int best_j = 0;

    for (int i = 1; i <= SEQ_LEN; i++) {
        int j_lo = i - BAND;
        if (j_lo < 1) j_lo = 1;
        int j_hi = i + BAND;
        if (j_hi > SEQ_LEN) j_hi = SEQ_LEN;
        int qch = w->q[i - 1];
        int row_off = i * BW;
        int e_cur = NEG_INF;
        int h_left = 0;

        for (int b = 0; b < BW; b++) {
            w->hc[b] = 0;
            w->fc[b] = NEG_INF;
        }

        for (int j = j_lo; j <= j_hi; j++) {
            int b = j - i + BAND;
            int h_diag = w->hp[b];
            int h_up = (b + 1 < BW) ? w->hp[b + 1] : NEG_INF;
            int f_up = (b + 1 < BW) ? w->fp[b + 1] : NEG_INF;

            int e_open = (j > j_lo) ? (h_left - gap_oe) : NEG_INF;
            int e_ext = (j > j_lo) ? (e_cur - gap_ext) : NEG_INF;
            int e_bit = 0;
            if (e_ext >= e_open) {
                e_cur = e_ext;
                e_bit = 1;
            } else {
                e_cur = e_open;
                e_bit = 0;
            }

            int f_open = (h_up > NEG_INF) ? (h_up - gap_oe) : NEG_INF;
            int f_ext = (f_up > NEG_INF) ? (f_up - gap_ext) : NEG_INF;
            int f_cur = NEG_INF;
            int f_bit = 0;
            if (f_ext >= f_open) {
                f_cur = f_ext;
                f_bit = 1;
            } else {
                f_cur = f_open;
                f_bit = 0;
            }

            int diag = h_diag + sub_score(is_prot, qch, w->t[j - 1]);
            int h_cur = 0;
            int h_st = 0;
            if (diag > h_cur) {
                h_cur = diag;
                h_st = 1;
            }
            if (e_cur > h_cur) {
                h_cur = e_cur;
                h_st = 2;
            }
            if (f_cur > h_cur) {
                h_cur = f_cur;
                h_st = 3;
            }

            w->hc[b] = h_cur;
            w->fc[b] = f_cur;
            w->tb[row_off + b] = h_st | (e_bit << 2) | (f_bit << 3);
            h_left = h_cur;

            if (h_cur > best_score) {
                best_score = h_cur;
                best_i = i;
                best_j = j;
            }
        }
        for (int b = 0; b < BW; b++) {
            w->hp[b] = w->hc[b];
            w->fp[b] = w->fc[b];
        }
    }
    AlignPeak pk = {best_score, best_i, best_j};
    return pk;
}

static TraceRes sw_traceback(Work *w, int end_i, int end_j) {
    int ci = end_i;
    int cj = end_j;
    int st = 0;
    int n_rev = 0;
    int cm = 0;
    int cd = 0;
    int ci_cnt = 0;

    while (ci > 0 && cj > 0) {
        int b = cj - ci + BAND;
        if (b < 0 || b >= BW) break;
        int code = w->tb[ci * BW + b];
        int op = -1;
        if (st == 0) {
            int h_st = code & 3;
            if (h_st == 0) break;
            if (h_st == 1) {
                op = 0;
                ci--;
                cj--;
                st = 0;
            } else if (h_st == 2) {
                op = 1;
                int e_ext = (code >> 2) & 1;
                cj--;
                st = e_ext ? 1 : 0;
            } else {
                op = 2;
                int f_ext = (code >> 3) & 1;
                ci--;
                st = f_ext ? 2 : 0;
            }
        } else if (st == 1) {
            op = 1;
            int e_ext = (code >> 2) & 1;
            cj--;
            st = e_ext ? 1 : 0;
        } else {
            op = 2;
            int f_ext = (code >> 3) & 1;
            ci--;
            st = f_ext ? 2 : 0;
        }
        if (op == 0) cm++;
        else if (op == 1) cd++;
        else ci_cnt++;

        if (n_rev > 0 && (w->crev[n_rev - 1] & 3) == op) {
            int prev = w->crev[n_rev - 1];
            w->crev[n_rev - 1] = op | (((prev >> 2) + 1) << 2);
        } else {
            w->crev[n_rev] = op | (1 << 2);
            n_rev++;
        }
    }
    for (int k = 0; k < n_rev; k++) {
        w->cfwd[k] = w->crev[n_rev - 1 - k];
    }
    TraceRes tr = {n_rev, ci, cj, cm, cd, ci_cnt};
    return tr;
}

static int verify_local_cigar(
    const Work *w,
    int is_prot,
    int gap_open,
    int gap_ext,
    int start_i,
    int start_j,
    int end_i,
    int end_j,
    int expected_score,
    int n_ops
) {
    if (expected_score == 0) {
        return (n_ops == 0 && start_i == end_i && start_j == end_j) ? 1 : 0;
    }
    int qi = start_i;
    int ti = start_j;
    int sc = 0;
    int band_ok = 1;
    int prefix_pos = 1;

    for (int k = 0; k < n_ops; k++) {
        int entry = w->cfwd[k];
        int op = entry & 3;
        int len = entry >> 2;
        if (len <= 0) return 0;
        if (op == 0) {
            for (int r = 0; r < len; r++) {
                if (qi >= SEQ_LEN || ti >= SEQ_LEN) return 0;
                sc += sub_score(is_prot, w->q[qi], w->t[ti]);
                qi++;
                ti++;
                int diff = ti - qi;
                if (diff < -BAND || diff > BAND) band_ok = 0;
                if (sc <= 0) prefix_pos = 0;
            }
        } else if (op == 1) {
            sc -= gap_open + len * gap_ext;
            ti += len;
            int diff = ti - qi;
            if (ti > SEQ_LEN || diff < -BAND || diff > BAND) band_ok = 0;
            if (sc <= 0) prefix_pos = 0;
        } else {
            sc -= gap_open + len * gap_ext;
            qi += len;
            int diff = ti - qi;
            if (qi > SEQ_LEN || diff < -BAND || diff > BAND) band_ok = 0;
            if (sc <= 0) prefix_pos = 0;
        }
    }
    return (band_ok && prefix_pos && qi == end_i && ti == end_j && sc == expected_score) ? 1 : 0;
}

static int64_t parse_pos_int(const char *s, int64_t defv) {
    if (!s || !s[0]) return defv;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return defv;
        int d = s[i] - '0';
        if (acc > 100000) return defv;
        acc = acc * 10 + d;
    }
    return (acc > 0) ? acc : defv;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_dna = scale * DNA_PAIRS_BASE;
    int64_t n_prot = scale * PROT_PAIRS_BASE;
    int64_t n_total = n_dna + n_prot;

    Work *w = (Work *)calloc(1, sizeof(Work));
    if (!w) return 2;

    uint32_t seed = 0x51a7c3d9u;
    Fnv64 h = {3421674724u, 2216829733u};
    int64_t dna_score = 0;
    int64_t prot_score = 0;
    int64_t total_ops = 0;
    int64_t total_m = 0;
    int64_t total_d = 0;
    int64_t total_i = 0;
    int64_t verified = 0;

    for (int64_t pid = 0; pid < n_total; pid++) {
        int is_prot = (pid >= n_dna) ? 1 : 0;
        int go = is_prot ? PROT_GAP_OPEN : DNA_GAP_OPEN;
        int ge = is_prot ? PROT_GAP_EXT : DNA_GAP_EXT;

        seed = gen_local_pair(w->q, w->t, is_prot, seed);
        AlignPeak pk = sw_banded_dp(w, is_prot, go, ge);
        TraceRes tr = sw_traceback(w, pk.end_i, pk.end_j);
        int ok = verify_local_cigar(
            w, is_prot, go, ge, tr.start_i, tr.start_j, pk.end_i, pk.end_j, pk.score, tr.n_ops
        );

        if (is_prot) prot_score += pk.score;
        else dna_score += pk.score;
        total_ops += tr.n_ops;
        total_m += tr.cm;
        total_d += tr.cd;
        total_i += tr.ci;
        verified += ok;

        h = fnv_u32(h, (uint32_t)pid);
        h = fnv_u32(h, (uint32_t)pk.score);
        h = fnv_u32(h, (uint32_t)((tr.start_i << 16) | pk.end_i));
        h = fnv_u32(h, (uint32_t)((tr.start_j << 16) | pk.end_j));
        h = fnv_u32(h, (uint32_t)tr.n_ops);
        for (int k = 0; k < tr.n_ops; k++) {
            h = fnv_u32(h, (uint32_t)w->cfwd[k]);
        }
    }

    h = fnv_i64(h, dna_score);
    h = fnv_i64(h, prot_score);
    h = fnv_i64(h, total_ops);
    h = fnv_i64(h, total_m);
    h = fnv_i64(h, total_d);
    h = fnv_i64(h, total_i);
    h = fnv_i64(h, verified);

    int64_t all_ok = (verified == n_total && dna_score > 0 && prot_score > 0) ? 1 : 0;
    printf(
        "bio_smith_waterman_banded_align scale=%" PRId64 " pairs=%" PRId64
        " dna_pairs=%" PRId64 " prot_pairs=%" PRId64 " qlen=%d band=%d"
        " dna_score=%" PRId64 " prot_score=%" PRId64 " cigar_ops=%" PRId64
        " aligned_m=%" PRId64 " aligned_d=%" PRId64 " aligned_i=%" PRId64
        " verified=%" PRId64 "/%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        n_total,
        n_dna,
        n_prot,
        SEQ_LEN,
        BAND,
        dna_score,
        prot_score,
        total_ops,
        total_m,
        total_d,
        total_i,
        verified,
        n_total,
        all_ok,
        h.hi,
        h.lo
    );

    free(w);
    return all_ok ? 0 : 1;
}
