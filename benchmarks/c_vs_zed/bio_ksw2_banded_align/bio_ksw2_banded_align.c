#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    SEQ_LEN = 192,
    BAND = 16,
    BW = 2 * BAND + 1,
    MATCH_SC = 2,
    MISMATCH_SC = -4,
    GAP_OPEN = 4,
    GAP_EXT = 2,
    GAP_OE = GAP_OPEN + GAP_EXT,
    NEG_INF = -100000000,
    PAIRS_BASE = 256,
    MAX_CIGAR = 2 * SEQ_LEN + 4
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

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
        t[i] = (int)((s >> 3) & 3u);
    }
    int qi = 0;
    int ti = 0;
    while (qi < SEQ_LEN) {
        if (ti >= SEQ_LEN) {
            s = xorshift32(s);
            q[qi] = (int)((s >> 5) & 3u);
            qi++;
        } else {
            s = xorshift32(s);
            uint32_t r = (s >> 8) & 255u;
            int drift = ti - qi;
            if (r < 16u) {
                int alt = (t[ti] + 1 + (int)((s >> 16) & 2u)) & 3;
                q[qi] = alt;
                qi++;
                ti++;
            } else if (r < 26u && drift < BAND - 5) {
                int dlen = 1 + (int)((s >> 16) & 3u);
                int max_d = BAND - 5 - drift;
                if (SEQ_LEN - ti < max_d) max_d = SEQ_LEN - ti;
                int step = dlen < max_d ? dlen : max_d;
                ti += step > 0 ? step : 1;
            } else if (r < 36u && drift > -(BAND - 5)) {
                int ilen = 1 + (int)((s >> 16) & 3u);
                int max_i = BAND - 5 + drift;
                if (SEQ_LEN - qi < max_i) max_i = SEQ_LEN - qi;
                int step = ilen < max_i ? ilen : max_i;
                for (int k = 0; k < step; k++) {
                    s = xorshift32(s);
                    q[qi + k] = (int)((s >> 5) & 3u);
                }
                qi += step;
            } else {
                q[qi] = t[ti];
                qi++;
                ti++;
            }
        }
    }
    return s;
}

static int dp_align(const int *q, const int *t, int *hp, int *hc, int *fp, int *fc, int *tb) {
    for (int b = 0; b < BW; b++) {
        int j = b - BAND;
        hp[b] = (j < 0) ? NEG_INF : (j == 0 ? 0 : -(GAP_OPEN + j * GAP_EXT));
        fp[b] = NEG_INF;
    }

    for (int i = 1; i <= SEQ_LEN; i++) {
        int j_lo = i - BAND;
        if (j_lo < 1) j_lo = 1;
        int j_hi = i + BAND;
        if (j_hi > SEQ_LEN) j_hi = SEQ_LEN;

        if (i <= BAND) {
            int b0 = BAND - i;
            hc[b0] = -(GAP_OPEN + i * GAP_EXT);
            fc[b0] = -(GAP_OPEN + i * GAP_EXT);
        }

        int prev_h = (j_lo == 1 && i <= BAND) ? -(GAP_OPEN + i * GAP_EXT) : NEG_INF;
        int prev_e = NEG_INF;
        int qb = q[i - 1];
        int tb_base = (i - 1) * BW;

        for (int j = j_lo; j <= j_hi; j++) {
            int b = j - i + BAND;
            int m_sc = hp[b] + (qb == t[j - 1] ? MATCH_SC : MISMATCH_SC);

            int e_open = prev_h - GAP_OE;
            int e_ext = prev_e - GAP_EXT;
            int e_is_ext = e_ext > e_open;
            int e_sc = e_is_ext ? e_ext : e_open;

            int up_h = (b + 1 < BW) ? hp[b + 1] : NEG_INF;
            int up_f = (b + 1 < BW) ? fp[b + 1] : NEG_INF;
            int f_open = up_h - GAP_OE;
            int f_ext = up_f - GAP_EXT;
            int f_is_ext = f_ext > f_open;
            int f_sc = f_is_ext ? f_ext : f_open;

            int h_sc = m_sc;
            int dir = 0;
            if (f_sc > h_sc) {
                h_sc = f_sc;
                dir = 1;
            }
            if (e_sc > h_sc) {
                h_sc = e_sc;
                dir = 2;
            }

            hc[b] = h_sc;
            fc[b] = f_sc;
            tb[tb_base + b] = dir + (e_is_ext ? 4 : 0) + (f_is_ext ? 8 : 0);
            prev_h = h_sc;
            prev_e = e_sc;
        }

        int *tmp_h = hp;
        hp = hc;
        hc = tmp_h;
        int *tmp_f = fp;
        fp = fc;
        fc = tmp_f;
    }

    return hp[BAND];
}

static int backtrack(const int *tb, int *crev, int *cfwd, int *out_m, int *out_i, int *out_d) {
    int i = SEQ_LEN;
    int j = SEQ_LEN;
    int st = 0;
    int n_rev = 0;
    int cur_op = -1;
    int cur_len = 0;
    int cm = 0;
    int ci = 0;
    int cd = 0;

    while (i > 0 || j > 0) {
        int op = 0;
        if (i == 0) {
            op = 2;
            j--;
            st = 2;
        } else if (j == 0) {
            op = 1;
            i--;
            st = 1;
        } else {
            int b = j - i + BAND;
            int code = tb[(i - 1) * BW + b];
            int eff = (st == 0) ? (code & 3) : st;
            if (eff == 0) {
                op = 0;
                i--;
                j--;
                st = 0;
            } else if (eff == 1) {
                op = 1;
                i--;
                st = (code & 8) ? 1 : 0;
            } else {
                op = 2;
                j--;
                st = (code & 4) ? 2 : 0;
            }
        }
        if (op == 0) {
            cm++;
        } else if (op == 1) {
            ci++;
        } else {
            cd++;
        }
        if (op == cur_op) {
            cur_len++;
        } else {
            if (cur_op >= 0) {
                crev[n_rev++] = cur_len * 4 + cur_op;
            }
            cur_op = op;
            cur_len = 1;
        }
    }
    if (cur_op >= 0) {
        crev[n_rev++] = cur_len * 4 + cur_op;
    }
    for (int k = 0; k < n_rev; k++) {
        cfwd[k] = crev[n_rev - 1 - k];
    }
    *out_m = cm;
    *out_i = ci;
    *out_d = cd;
    return n_rev;
}

static int verify_cigar(const int *q, const int *t, const int *cfwd, int n_ops, int dp_score) {
    int qi = 0;
    int ti = 0;
    int sc = 0;
    for (int k = 0; k < n_ops; k++) {
        int packed = cfwd[k];
        int op = packed & 3;
        int len = packed >> 2;
        if (op == 0) {
            for (int m = 0; m < len; m++) {
                sc += (q[qi + m] == t[ti + m]) ? MATCH_SC : MISMATCH_SC;
            }
            qi += len;
            ti += len;
        } else if (op == 1) {
            sc -= (GAP_OPEN + len * GAP_EXT);
            qi += len;
        } else {
            sc -= (GAP_OPEN + len * GAP_EXT);
            ti += len;
        }
    }
    return (qi == SEQ_LEN && ti == SEQ_LEN && sc == dp_score) ? 1 : 0;
}

static int parse_scale(const char *s) {
    if (!s || !*s) return 1;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return 1;
        int d = *p - '0';
        if (acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int n_pairs = PAIRS_BASE * scale;

    int q[SEQ_LEN];
    int t[SEQ_LEN];
    int hp[BW];
    int hc[BW];
    int fp[BW];
    int fc[BW];
    int *tb = (int *)calloc((size_t)(SEQ_LEN * BW), sizeof(int));
    int crev[MAX_CIGAR];
    int cfwd[MAX_CIGAR];
    if (!tb) return 1;

    uint32_t seed = 2654435769u;
    Fnv64 h = {0xcbf29ce4u, 0x84222325u};
    int64_t total_score = 0;
    int64_t total_ops = 0;
    int64_t total_m = 0;
    int64_t total_i = 0;
    int64_t total_d = 0;
    int64_t verified = 0;

    for (int pid = 0; pid < n_pairs; pid++) {
        seed = gen_pair(q, t, seed);
        int sc = dp_align(q, t, hp, hc, fp, fc, tb);
        int cm = 0, ci = 0, cd = 0;
        int n_ops = backtrack(tb, crev, cfwd, &cm, &ci, &cd);
        int ok = verify_cigar(q, t, cfwd, n_ops, sc);

        total_score += sc;
        total_ops += n_ops;
        total_m += cm;
        total_i += ci;
        total_d += cd;
        verified += ok;

        h = fnv_u32(h, (uint32_t)pid);
        h = fnv_u32(h, (uint32_t)sc);
        h = fnv_u32(h, (uint32_t)n_ops);
        for (int k = 0; k < n_ops; k++) {
            h = fnv_u32(h, (uint32_t)cfwd[k]);
        }
    }

    printf("bio_ksw2_banded_align scale=%d pairs=%d qlen=%d band=%d\n", scale, n_pairs, SEQ_LEN, BAND);
    printf("result total_score=%lld cigar_ops=%lld cigar_m=%lld cigar_i=%lld cigar_d=%lld "
           "verified=%lld/%d fnv64=%08x%08x\n",
           (long long)total_score, (long long)total_ops, (long long)total_m, (long long)total_i,
           (long long)total_d, (long long)verified, n_pairs, h.hi, h.lo);

    free(tb);
    return 0;
}
