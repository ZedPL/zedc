#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    ALPHA = 20,
    SEQ_LEN = 256,
    BAND = 48,
    BW = 2 * BAND + 1,
    N_PAIRS = 256,
    N_ROUNDS = 4,
    NEG_INF = -100000000
};

/* BLOSUM62-style 20x20 symmetric substitution matrix (A R N D C Q E G H I L K M F P S T W Y V). */
static const int BLOSUM[ALPHA * ALPHA] = {
    /* A */  4, -1, -2, -2,  0, -1, -1,  0, -2, -1, -1, -1, -1, -2, -1,  1,  0, -3, -2,  0,
    /* R */ -1,  5,  0, -2, -3,  1,  0, -2,  0, -3, -2,  2, -1, -3, -2, -1, -1, -3, -2, -3,
    /* N */ -2,  0,  6,  1, -3,  0,  0,  0,  1, -3, -3,  0, -2, -3, -2,  1,  0, -4, -2, -3,
    /* D */ -2, -2,  1,  6, -3,  0,  2, -1, -1, -3, -4, -1, -3, -3, -1,  0, -1, -4, -3, -3,
    /* C */  0, -3, -3, -3,  9, -3, -4, -3, -3, -1, -1, -3, -1, -2, -3, -1, -1, -2, -2, -1,
    /* Q */ -1,  1,  0,  0, -3,  5,  2, -2,  0, -3, -2,  1,  0, -3, -1,  0, -1, -2, -1, -2,
    /* E */ -1,  0,  0,  2, -4,  2,  5, -2,  0, -3, -3,  1, -2, -3, -1,  0, -1, -3, -2, -2,
    /* G */  0, -2,  0, -1, -3, -2, -2,  6, -2, -4, -4, -2, -3, -3, -2,  0, -2, -2, -3, -3,
    /* H */ -2,  0,  1, -1, -3,  0,  0, -2,  8, -3, -3, -1, -2, -1, -2, -1, -2, -2,  2, -3,
    /* I */ -1, -3, -3, -3, -1, -3, -3, -4, -3,  4,  2, -3,  1,  0, -3, -2, -1, -3, -1,  3,
    /* L */ -1, -2, -3, -4, -1, -2, -3, -4, -3,  2,  4, -2,  2,  0, -3, -2, -1, -2, -1,  1,
    /* K */ -1,  2,  0, -1, -3,  1,  1, -2, -1, -3, -2,  5, -1, -3, -1,  0, -1, -3, -2, -2,
    /* M */ -1, -1, -2, -3, -1,  0, -2, -3, -2,  1,  2, -1,  5,  0, -2, -1, -1, -1, -1,  1,
    /* F */ -2, -3, -3, -3, -2, -3, -3, -3, -1,  0,  0, -3,  0,  6, -4, -2, -2,  1,  3, -1,
    /* P */ -1, -2, -2, -1, -3, -1, -1, -2, -2, -3, -3, -1, -2, -4,  7, -1, -1, -4, -3, -2,
    /* S */  1, -1,  1,  0, -1,  0,  0,  0, -1, -2, -2,  0, -1, -2, -1,  4,  1, -3, -2, -2,
    /* T */  0, -1,  0, -1, -1, -1, -1, -2, -2, -1, -1, -1, -1, -2, -1,  1,  5, -2, -2,  0,
    /* W */ -3, -3, -4, -4, -2, -2, -3, -2, -2, -3, -2, -3, -1,  1, -4, -3, -2, 11,  2, -3,
    /* Y */ -2, -2, -2, -3, -2, -1, -2, -3,  2, -1, -1, -2, -1,  3, -3, -2, -2,  2,  7, -1,
    /* V */  0, -3, -3, -3, -1, -2, -2, -3, -3,  3,  1, -2,  1, -1, -2, -2,  0, -3, -1,  4
};

static const int GAP_OPEN_TBL[N_ROUNDS] = { 10, 11, 9, 12 };
static const int GAP_EXT_TBL[N_ROUNDS] = { 1, 1, 2, 1 };

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int best_score;
    int best_i;
    int best_j;
} AlignPeak;

typedef struct {
    int replay_score;
    int start_i;
    int start_j;
    int n_mat;
    int n_ins;
    int n_del;
    Fnv64 tb_hash;
} TraceRes;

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

static uint32_t gen_pair(int *q, int *t, uint32_t s) {
    for (int i = 0; i < SEQ_LEN; i++) {
        s = xorshift32(s);
        t[i] = (int)((s >> 3) % (uint32_t)ALPHA);
    }
    /* Local homologous core within [core_start, core_end) flanked by unrelated tails. */
    s = xorshift32(s);
    int core_start = 16 + (int)((s >> 5) & 31u);
    s = xorshift32(s);
    int core_len = 128 + (int)((s >> 5) & 63u);
    int core_end = core_start + core_len;
    if (core_end > SEQ_LEN - 12) {
        core_end = SEQ_LEN - 12;
    }

    int qi = 0;
    while (qi < core_start) {
        s = xorshift32(s);
        q[qi] = (int)((s >> 5) % (uint32_t)ALPHA);
        qi++;
    }
    s = xorshift32(s);
    int ti = core_start + (int)((s >> 7) & 15u) - 8;
    if (ti < 0) {
        ti = 0;
    }

    while (qi < core_end) {
        if (ti >= SEQ_LEN) {
            s = xorshift32(s);
            q[qi] = (int)((s >> 5) % (uint32_t)ALPHA);
            qi++;
        } else {
            s = xorshift32(s);
            uint32_t r = (s >> 8) & 255u;
            int drift = ti - qi;
            if (r < 48u) {
                int alt = (t[ti] + 1 + (int)((s >> 16) % (uint32_t)(ALPHA - 1))) % ALPHA;
                q[qi] = alt;
                qi++;
                ti++;
            } else if (r < 64u && drift < BAND - 10) {
                int dlen = 1 + (int)((s >> 16) & 3u);
                int max_d = BAND - 10 - drift;
                if (SEQ_LEN - ti < max_d) {
                    max_d = SEQ_LEN - ti;
                }
                int step = dlen < max_d ? dlen : max_d;
                ti += step > 0 ? step : 1;
            } else if (r < 80u && drift > -(BAND - 10)) {
                int ilen = 1 + (int)((s >> 16) & 3u);
                int max_i = BAND - 10 + drift;
                if (core_end - qi < max_i) {
                    max_i = core_end - qi;
                }
                int step = ilen < max_i ? ilen : max_i;
                if (step < 1) {
                    step = 1;
                }
                for (int k = 0; k < step; k++) {
                    s = xorshift32(s);
                    q[qi + k] = (int)((s >> 5) % (uint32_t)ALPHA);
                }
                qi += step;
            } else {
                q[qi] = t[ti];
                qi++;
                ti++;
            }
        }
    }
    while (qi < SEQ_LEN) {
        s = xorshift32(s);
        q[qi] = (int)((s >> 5) % (uint32_t)ALPHA);
        qi++;
    }
    return s;
}

static AlignPeak sw_banded_dp(
    const int *q,
    const int *t,
    int gap_open,
    int gap_ext,
    int *hp,
    int *hc,
    int *fp,
    int *fc,
    int *tb
) {
    int gap_oe = gap_open + gap_ext;
    for (int b = 0; b < BW; b++) {
        int j = b - BAND;
        hp[b] = (j < 0) ? NEG_INF : 0;
        fp[b] = NEG_INF;
    }

    int best_score = 0;
    int best_i = 0;
    int best_j = 0;

    for (int i = 1; i <= SEQ_LEN; i++) {
        int j_lo = i - BAND;
        if (j_lo < 1) {
            j_lo = 1;
        }
        int j_hi = i + BAND;
        if (j_hi > SEQ_LEN) {
            j_hi = SEQ_LEN;
        }

        if (i <= BAND) {
            int b0 = BAND - i;
            hc[b0] = 0;
            fc[b0] = NEG_INF;
        }

        int prev_h = (i <= BAND) ? 0 : NEG_INF;
        int prev_e = NEG_INF;
        int q_row = q[i - 1] * ALPHA;
        int tb_base = (i - 1) * BW;

        for (int j = j_lo; j <= j_hi; j++) {
            int b = j - i + BAND;
            int m_sc = hp[b] + BLOSUM[q_row + t[j - 1]];

            int e_open = prev_h - gap_oe;
            int e_ext = prev_e - gap_ext;
            int e_is_ext = e_ext > e_open;
            int e_sc = e_is_ext ? e_ext : e_open;

            int up_h = (b + 1 < BW) ? hp[b + 1] : NEG_INF;
            int up_f = (b + 1 < BW) ? fp[b + 1] : NEG_INF;
            int f_open = up_h - gap_oe;
            int f_ext = up_f - gap_ext;
            int f_is_ext = f_ext > f_open;
            int f_sc = f_is_ext ? f_ext : f_open;

            int h_sc = 0;
            int dir = 0;
            if (m_sc > h_sc) {
                h_sc = m_sc;
                dir = 1;
            }
            if (f_sc > h_sc) {
                h_sc = f_sc;
                dir = 2;
            }
            if (e_sc > h_sc) {
                h_sc = e_sc;
                dir = 3;
            }

            hc[b] = h_sc;
            fc[b] = f_sc;
            tb[tb_base + b] = dir + (e_is_ext ? 4 : 0) + (f_is_ext ? 8 : 0);
            prev_h = h_sc;
            prev_e = e_sc;

            if (h_sc > best_score) {
                best_score = h_sc;
                best_i = i;
                best_j = j;
            }
        }

        int *tmp_h = hp;
        hp = hc;
        hc = tmp_h;
        int *tmp_f = fp;
        fp = fc;
        fc = tmp_f;
    }

    AlignPeak peak;
    peak.best_score = best_score;
    peak.best_i = best_i;
    peak.best_j = best_j;
    return peak;
}

static TraceRes sw_traceback(
    const int *q,
    const int *t,
    const int *tb,
    int gap_open,
    int gap_ext,
    AlignPeak peak,
    Fnv64 h_in
) {
    int gap_oe = gap_open + gap_ext;
    int i = peak.best_i;
    int j = peak.best_j;
    int st = 0;
    int replay = 0;
    int n_mat = 0;
    int n_ins = 0;
    int n_del = 0;
    Fnv64 h = h_in;

    h = fnv_u32(h, (uint32_t)peak.best_score);
    h = fnv_u32(h, (uint32_t)((peak.best_i << 16) | peak.best_j));

    while (i > 0 && j > 0) {
        int b = j - i + BAND;
        int code = tb[(i - 1) * BW + b];
        int eff = (st == 0) ? (code & 3) : st;
        if (eff == 0) {
            break;
        }
        uint32_t tok = (uint32_t)((eff << 20) | (i << 10) | j);
        h = fnv_u32(h, tok);
        if (eff == 1) {
            replay += BLOSUM[q[i - 1] * ALPHA + t[j - 1]];
            n_mat++;
            i--;
            j--;
            st = 0;
        } else if (eff == 2) {
            int is_ext = (code & 8) != 0;
            replay -= is_ext ? gap_ext : gap_oe;
            n_ins++;
            i--;
            st = is_ext ? 2 : 0;
        } else {
            int is_ext = (code & 4) != 0;
            replay -= is_ext ? gap_ext : gap_oe;
            n_del++;
            j--;
            st = is_ext ? 3 : 0;
        }
    }

    h = fnv_u32(h, (uint32_t)((i << 16) | j));

    TraceRes res;
    res.replay_score = replay;
    res.start_i = i;
    res.start_j = j;
    res.n_mat = n_mat;
    res.n_ins = n_ins;
    res.n_del = n_del;
    res.tb_hash = h;
    return res;
}

int main(void) {
    int *qs = (int *)calloc((size_t)(N_PAIRS * SEQ_LEN), sizeof(int));
    int *ts = (int *)calloc((size_t)(N_PAIRS * SEQ_LEN), sizeof(int));
    int *hp = (int *)calloc((size_t)BW, sizeof(int));
    int *hc = (int *)calloc((size_t)BW, sizeof(int));
    int *fp = (int *)calloc((size_t)BW, sizeof(int));
    int *fc = (int *)calloc((size_t)BW, sizeof(int));
    int *tb = (int *)calloc((size_t)(SEQ_LEN * BW), sizeof(int));
    if (!qs || !ts || !hp || !hc || !fp || !fc || !tb) {
        return 1;
    }

    uint32_t seed = 0x51a7c3d9u;
    for (int p = 0; p < N_PAIRS; p++) {
        seed = gen_pair(qs + p * SEQ_LEN, ts + p * SEQ_LEN, seed);
    }

    int64_t sum_score = 0;
    int64_t sum_mat = 0;
    int64_t sum_ins = 0;
    int64_t sum_del = 0;
    int64_t sum_span = 0;
    int max_score = 0;
    int verify_ok = 0;
    Fnv64 chk = { 3421674724u, 2216829733u };

    for (int r = 0; r < N_ROUNDS; r++) {
        int gap_open = GAP_OPEN_TBL[r];
        int gap_ext = GAP_EXT_TBL[r];
        for (int p = 0; p < N_PAIRS; p++) {
            const int *q = qs + p * SEQ_LEN;
            const int *t = ts + p * SEQ_LEN;
            AlignPeak pk = sw_banded_dp(q, t, gap_open, gap_ext, hp, hc, fp, fc, tb);
            TraceRes tr = sw_traceback(q, t, tb, gap_open, gap_ext, pk, chk);
            sum_score += (int64_t)pk.best_score;
            sum_mat += (int64_t)tr.n_mat;
            sum_ins += (int64_t)tr.n_ins;
            sum_del += (int64_t)tr.n_del;
            sum_span += (int64_t)((pk.best_i - tr.start_i) + (pk.best_j - tr.start_j));
            if (pk.best_score > max_score) {
                max_score = pk.best_score;
            }
            if (tr.replay_score == pk.best_score) {
                verify_ok++;
            }
            chk = tr.tb_hash;
        }
    }

    printf(
        "smith_waterman_banded pairs=%d len=%d band=%d rounds=%d sum_score=%lld max_score=%d "
        "mat=%lld ins=%lld del=%lld span=%lld verify=%d/%d tb_fnv64=%08x%08x\n",
        N_PAIRS,
        SEQ_LEN,
        BAND,
        N_ROUNDS,
        (long long)sum_score,
        max_score,
        (long long)sum_mat,
        (long long)sum_ins,
        (long long)sum_del,
        (long long)sum_span,
        verify_ok,
        N_PAIRS * N_ROUNDS,
        chk.hi,
        chk.lo
    );

    free(qs);
    free(ts);
    free(hp);
    free(hc);
    free(fp);
    free(fc);
    free(tb);
    return (verify_ok == N_PAIRS * N_ROUNDS) ? 0 : 1;
}
