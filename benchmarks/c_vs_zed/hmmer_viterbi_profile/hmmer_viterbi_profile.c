#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    PROF_LEN = 64,
    SEQ_LEN = 128,
    ALPHABET = 20,
    SEQS_PER_SCALE = 32,
    LUT_SIZE = 8192,
    NEG_INF = -100000000,
    NEG_HALF = -50000000,
    POST_THRESH = -710
};

static const uint32_t U32_MASK = 0xffffffffu;
static const uint64_t FNV64_OFF = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;

typedef struct {
    int32_t emit_m[(PROF_LEN + 1) * ALPHABET];
    int32_t emit_i[(PROF_LEN + 1) * ALPHABET];
    int32_t t_mm[PROF_LEN + 1];
    int32_t t_mi[PROF_LEN + 1];
    int32_t t_md[PROF_LEN + 1];
    int32_t t_im[PROF_LEN + 1];
    int32_t t_ii[PROF_LEN + 1];
    int32_t t_dm[PROF_LEN + 1];
    int32_t t_dd[PROF_LEN + 1];
    int32_t t_bm[PROF_LEN + 1];
    int32_t t_me[PROF_LEN + 1];
    int32_t cons[PROF_LEN + 1];
    int32_t lut[LUT_SIZE];
} ProfHmm;

typedef struct {
    int32_t vm_prev[PROF_LEN + 1];
    int32_t vm_curr[PROF_LEN + 1];
    int32_t vi_prev[PROF_LEN + 1];
    int32_t vi_curr[PROF_LEN + 1];
    int32_t vd_prev[PROF_LEN + 1];
    int32_t vd_curr[PROF_LEN + 1];
    int32_t tb[SEQ_LEN * PROF_LEN];
    int32_t fm[(SEQ_LEN + 1) * (PROF_LEN + 1)];
    int32_t fi_prev[PROF_LEN + 1];
    int32_t fi_curr[PROF_LEN + 1];
    int32_t fd_prev[PROF_LEN + 1];
    int32_t fd_curr[PROF_LEN + 1];
    int32_t bm_next[PROF_LEN + 1];
    int32_t bm_curr[PROF_LEN + 1];
    int32_t bi_next[PROF_LEN + 1];
    int32_t bi_curr[PROF_LEN + 1];
    int32_t bd_curr[PROF_LEN + 1];
    int32_t seq[SEQ_LEN];
} Workspace;

static uint32_t xs32(uint32_t s) {
    uint32_t a = (s ^ (s << 13)) & U32_MASK;
    uint32_t b = a ^ (a >> 17);
    return (b ^ (b << 5)) & U32_MASK;
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xffu);
        h *= FNV64_PRIME;
    }
    return h;
}

static int32_t logsum_entry(int32_t d) {
    double xs = (double)d / 16384.0;
    double term = 1.0;
    double e = 1.0;
    for (int n = 1; n <= 10; n++) {
        term = term * (-xs) / (double)n;
        e = e + term;
    }
    e = e * e;
    e = e * e;
    e = e * e;
    e = e * e;
    double t = e / (2.0 + e);
    double t2 = t * t;
    double p = t;
    double s = 0.0;
    for (int k = 0; k < 6; k++) {
        s = s + p / (double)(2 * k + 1);
        p = p * t2;
    }
    return (int32_t)(2048.0 * s + 0.5);
}

static int32_t logadd(const int32_t *lut, int32_t a, int32_t b) {
    if (a <= NEG_HALF) {
        return b;
    }
    if (b <= NEG_HALF) {
        return a;
    }
    if (a >= b) {
        int32_t diff = a - b;
        return a + (diff < LUT_SIZE ? lut[diff] : 0);
    }
    int32_t diff = b - a;
    return b + (diff < LUT_SIZE ? lut[diff] : 0);
}

static void init_model(ProfHmm *m) {
    for (int d = 0; d < LUT_SIZE; d++) {
        m->lut[d] = logsum_entry(d);
    }
    uint32_t s = 0x9e3779b9u;
    for (int i = 0; i < (PROF_LEN + 1) * ALPHABET; i++) {
        m->emit_m[i] = 0;
        m->emit_i[i] = 0;
    }
    for (int k = 0; k <= PROF_LEN; k++) {
        m->t_mm[k] = 0;
        m->t_mi[k] = 0;
        m->t_md[k] = 0;
        m->t_im[k] = 0;
        m->t_ii[k] = 0;
        m->t_dm[k] = 0;
        m->t_dd[k] = 0;
        m->t_bm[k] = NEG_INF;
        m->t_me[k] = NEG_INF;
        m->cons[k] = 0;
    }
    for (int k = 1; k <= PROF_LEN; k++) {
        s = xs32(s);
        int32_t c1 = (int32_t)(s % ALPHABET);
        s = xs32(s);
        int32_t c2 = (c1 + 1 + (int32_t)(s % (ALPHABET - 1))) % ALPHABET;
        m->cons[k] = c1;
        int conserved = (k % 4) != 0;
        for (int a = 0; a < ALPHABET; a++) {
            s = xs32(s);
            int32_t em = 0;
            if (conserved) {
                if (a == c1) {
                    em = 2400 + (int32_t)(s % 512u);
                } else if (a == c2) {
                    em = 900 + (int32_t)(s % 384u);
                } else {
                    em = -1400 + (int32_t)(s % 1200u);
                }
            } else {
                if (a == c1) {
                    em = 1100 + (int32_t)(s % 384u);
                } else {
                    em = -600 + (int32_t)(s % 900u);
                }
            }
            m->emit_m[k * ALPHABET + a] = em;
            s = xs32(s);
            m->emit_i[k * ALPHABET + a] = -120 + (int32_t)(s % 201u);
        }
        s = xs32(s);
        m->t_mm[k] = -95 + (int32_t)(s % 61u);
        s = xs32(s);
        m->t_mi[k] = -2800 + (int32_t)(s % 601u);
        s = xs32(s);
        m->t_md[k] = -2900 + (int32_t)(s % 601u);
        s = xs32(s);
        m->t_im[k] = -950 + (int32_t)(s % 301u);
        s = xs32(s);
        m->t_ii[k] = -750 + (int32_t)(s % 301u);
        s = xs32(s);
        m->t_dm[k] = -850 + (int32_t)(s % 301u);
        s = xs32(s);
        m->t_dd[k] = -900 + (int32_t)(s % 301u);
        m->t_bm[k] = (k == 1) ? -256 : (-1400 - k * 8);
        m->t_me[k] = (k == PROF_LEN) ? -128 : (-1400 - (PROF_LEN - k) * 8);
    }
}

static void gen_sequence(int32_t seq_idx, const ProfHmm *m, int32_t *seq) {
    uint32_t s = ((uint32_t)seq_idx * 2654435761u + 1013904223u) ^ 0x12345678u;
    if (s == 0u) {
        s = 1u;
    }
    int is_homolog = (seq_idx % 4) != 3;
    s = xs32(s);
    int32_t start_pos = 16 + (int32_t)(s % 32u);
    int32_t prof_k = 1;
    for (int i = 0; i < SEQ_LEN; i++) {
        s = xs32(s);
        if (!is_homolog || i < start_pos || prof_k > PROF_LEN) {
            seq[i] = (int32_t)(s % ALPHABET);
        } else {
            uint32_t r = s % 100u;
            if (r < 65u) {
                seq[i] = m->cons[prof_k];
                prof_k += 1;
            } else if (r < 85u) {
                s = xs32(s);
                seq[i] = (int32_t)(s % ALPHABET);
                prof_k += 1;
            } else if (r < 93u) {
                s = xs32(s);
                seq[i] = (int32_t)(s % ALPHABET);
            } else {
                prof_k += 2;
                seq[i] = (prof_k <= PROF_LEN) ? m->cons[prof_k] : (int32_t)(s % ALPHABET);
            }
        }
    }
}

static void run_viterbi(
    const ProfHmm *m,
    Workspace *w,
    int32_t *out_best,
    int32_t *out_bi,
    int32_t *out_bk
) {
    for (int k = 0; k <= PROF_LEN; k++) {
        w->vm_prev[k] = NEG_INF;
        w->vi_prev[k] = NEG_INF;
        w->vd_prev[k] = NEG_INF;
    }
    int32_t best = NEG_INF;
    int32_t best_i = 1;
    int32_t best_k = 1;
    for (int i = 1; i <= SEQ_LEN; i++) {
        int32_t a = w->seq[i - 1];
        w->vm_curr[0] = NEG_INF;
        w->vi_curr[0] = NEG_INF;
        w->vd_curr[0] = NEG_INF;
        for (int k = 1; k <= PROF_LEN; k++) {
            int32_t best_m = m->t_bm[k];
            int32_t m_src = 0;
            int32_t c_m = w->vm_prev[k - 1] + m->t_mm[k];
            if (c_m > best_m) {
                best_m = c_m;
                m_src = 1;
            }
            int32_t c_i = w->vi_prev[k - 1] + m->t_im[k];
            if (c_i > best_m) {
                best_m = c_i;
                m_src = 2;
            }
            int32_t c_d = w->vd_prev[k - 1] + m->t_dm[k];
            if (c_d > best_m) {
                best_m = c_d;
                m_src = 3;
            }
            int32_t vm = best_m + m->emit_m[k * ALPHABET + a];

            int32_t i_m = w->vm_prev[k] + m->t_mi[k];
            int32_t i_i = w->vi_prev[k] + m->t_ii[k];
            int32_t i_src = (i_i > i_m) ? 1 : 0;
            int32_t vi = (i_src == 1 ? i_i : i_m) + m->emit_i[k * ALPHABET + a];

            int32_t d_m = w->vm_curr[k - 1] + m->t_md[k];
            int32_t d_d = w->vd_curr[k - 1] + m->t_dd[k];
            int32_t d_src = (d_d > d_m) ? 1 : 0;
            int32_t vd = (d_src == 1) ? d_d : d_m;

            w->vm_curr[k] = vm;
            w->vi_curr[k] = vi;
            w->vd_curr[k] = vd;
            w->tb[(i - 1) * PROF_LEN + (k - 1)] = m_src + i_src * 4 + d_src * 8;

            int32_t ex = vm + m->t_me[k];
            if (ex > best) {
                best = ex;
                best_i = i;
                best_k = k;
            }
        }
        for (int k = 0; k <= PROF_LEN; k++) {
            w->vm_prev[k] = w->vm_curr[k];
            w->vi_prev[k] = w->vi_curr[k];
            w->vd_prev[k] = w->vd_curr[k];
        }
    }
    *out_best = best;
    *out_bi = best_i;
    *out_bk = best_k;
}

static void run_traceback(
    const Workspace *w,
    int32_t best_i,
    int32_t best_k,
    int64_t *tot_m,
    int64_t *tot_i,
    int64_t *tot_d,
    uint64_t *fnv
) {
    int32_t st = 1;
    int32_t i = best_i;
    int32_t k = best_k;
    uint64_t h = *fnv;
    while (st != 0 && i >= 1 && k >= 1) {
        uint32_t step = (uint32_t)(st * 65536 + i * 256 + k);
        h = fnv64_u32(h, step);
        int32_t code = w->tb[(i - 1) * PROF_LEN + (k - 1)];
        if (st == 1) {
            *tot_m += 1;
            st = code & 3;
            i -= 1;
            k -= 1;
        } else if (st == 2) {
            *tot_i += 1;
            st = ((code >> 2) & 1) == 0 ? 1 : 2;
            i -= 1;
        } else {
            *tot_d += 1;
            st = ((code >> 3) & 1) == 0 ? 1 : 3;
            k -= 1;
        }
    }
    *fnv = h;
}

static int32_t run_forward(const ProfHmm *m, Workspace *w) {
    int32_t stride = PROF_LEN + 1;
    for (int k = 0; k <= PROF_LEN; k++) {
        w->fm[k] = NEG_INF;
        w->fi_prev[k] = NEG_INF;
        w->fd_prev[k] = NEG_INF;
    }
    int32_t fwd_total = NEG_INF;
    for (int i = 1; i <= SEQ_LEN; i++) {
        int32_t a = w->seq[i - 1];
        int32_t row = i * stride;
        int32_t prow = (i - 1) * stride;
        w->fm[row] = NEG_INF;
        w->fi_curr[0] = NEG_INF;
        w->fd_curr[0] = NEG_INF;
        for (int k = 1; k <= PROF_LEN; k++) {
            int32_t s1 = logadd(m->lut, m->t_bm[k], w->fm[prow + k - 1] + m->t_mm[k]);
            int32_t s2 = logadd(m->lut, w->fi_prev[k - 1] + m->t_im[k], w->fd_prev[k - 1] + m->t_dm[k]);
            int32_t fm = logadd(m->lut, s1, s2) + m->emit_m[k * ALPHABET + a];
            int32_t fi = logadd(m->lut, w->fm[prow + k] + m->t_mi[k], w->fi_prev[k] + m->t_ii[k])
                + m->emit_i[k * ALPHABET + a];
            int32_t fd = logadd(m->lut, w->fm[row + k - 1] + m->t_md[k], w->fd_curr[k - 1] + m->t_dd[k]);
            w->fm[row + k] = fm;
            w->fi_curr[k] = fi;
            w->fd_curr[k] = fd;
            fwd_total = logadd(m->lut, fwd_total, fm + m->t_me[k]);
        }
        for (int k = 0; k <= PROF_LEN; k++) {
            w->fi_prev[k] = w->fi_curr[k];
            w->fd_prev[k] = w->fd_curr[k];
        }
    }
    return fwd_total;
}

static int32_t run_backward(const ProfHmm *m, Workspace *w, int32_t fwd_total, int64_t *high_post) {
    int32_t stride = PROF_LEN + 1;
    for (int k = 0; k <= PROF_LEN; k++) {
        w->bm_next[k] = NEG_INF;
        w->bi_next[k] = NEG_INF;
    }
    int32_t bwd_total = NEG_INF;
    int64_t hp = 0;
    for (int i = SEQ_LEN; i >= 1; i--) {
        int32_t a_cur = w->seq[i - 1];
        int32_t a_nxt = (i < SEQ_LEN) ? w->seq[i] : 0;
        int32_t row = i * stride;
        w->bm_curr[0] = NEG_INF;
        w->bi_curr[0] = NEG_INF;
        w->bd_curr[0] = NEG_INF;
        for (int k = PROF_LEN; k >= 1; k--) {
            int32_t next_m_em = (i < SEQ_LEN && k < PROF_LEN)
                ? (m->emit_m[(k + 1) * ALPHABET + a_nxt] + w->bm_next[k + 1])
                : NEG_INF;
            int32_t next_i_em = (i < SEQ_LEN)
                ? (m->emit_i[k * ALPHABET + a_nxt] + w->bi_next[k])
                : NEG_INF;

            int32_t bd_m = (i < SEQ_LEN && k < PROF_LEN) ? (m->t_dm[k + 1] + next_m_em) : NEG_INF;
            int32_t bd_d = (k < PROF_LEN) ? (m->t_dd[k + 1] + w->bd_curr[k + 1]) : NEG_INF;
            int32_t bd = logadd(m->lut, bd_m, bd_d);

            int32_t bi_m = (i < SEQ_LEN && k < PROF_LEN) ? (m->t_im[k + 1] + next_m_em) : NEG_INF;
            int32_t bi_i = (i < SEQ_LEN) ? (m->t_ii[k] + next_i_em) : NEG_INF;
            int32_t bi = logadd(m->lut, bi_m, bi_i);

            int32_t bm_m = (i < SEQ_LEN && k < PROF_LEN) ? (m->t_mm[k + 1] + next_m_em) : NEG_INF;
            int32_t bm_i = (i < SEQ_LEN) ? (m->t_mi[k] + next_i_em) : NEG_INF;
            int32_t bm_d = (k < PROF_LEN) ? (m->t_md[k + 1] + w->bd_curr[k + 1]) : NEG_INF;
            int32_t bm = logadd(m->lut, logadd(m->lut, m->t_me[k], bm_m), logadd(m->lut, bm_i, bm_d));

            w->bd_curr[k] = bd;
            w->bi_curr[k] = bi;
            w->bm_curr[k] = bm;

            int32_t entry = m->t_bm[k] + m->emit_m[k * ALPHABET + a_cur] + bm;
            bwd_total = logadd(m->lut, bwd_total, entry);
            if (w->fm[row + k] + bm - fwd_total >= POST_THRESH) {
                hp += 1;
            }
        }
        for (int k = 0; k <= PROF_LEN; k++) {
            w->bm_next[k] = w->bm_curr[k];
            w->bi_next[k] = w->bi_curr[k];
        }
    }
    *high_post += hp;
    return bwd_total;
}

static int32_t parse_pos_int(const char *s, int32_t fallback) {
    if (s == NULL || s[0] == '\0') {
        return fallback;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return fallback;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) {
            return fallback;
        }
    }
    return acc > 0 ? (int32_t)acc : fallback;
}

int main(int argc, char **argv) {
    int32_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int32_t num_seqs = scale * SEQS_PER_SCALE;
    ProfHmm *model = (ProfHmm *)malloc(sizeof(ProfHmm));
    Workspace *ws = (Workspace *)malloc(sizeof(Workspace));
    if (model == NULL || ws == NULL) {
        free(model);
        free(ws);
        return 1;
    }
    init_model(model);
    int64_t sum_vit = 0;
    int64_t sum_fwd = 0;
    int64_t sum_bwd = 0;
    int64_t tot_m = 0;
    int64_t tot_i = 0;
    int64_t tot_d = 0;
    int64_t tot_hp = 0;
    uint64_t fnv = FNV64_OFF;

    for (int32_t sidx = 0; sidx < num_seqs; sidx++) {
        gen_sequence(sidx, model, ws->seq);
        int32_t vit = 0;
        int32_t bi = 1;
        int32_t bk = 1;
        run_viterbi(model, ws, &vit, &bi, &bk);
        run_traceback(ws, bi, bk, &tot_m, &tot_i, &tot_d, &fnv);
        int32_t fwd = run_forward(model, ws);
        int64_t hp = 0;
        int32_t bwd = run_backward(model, ws, fwd, &hp);
        sum_vit += vit;
        sum_fwd += fwd;
        sum_bwd += bwd;
        tot_hp += hp;
        fnv = fnv64_u32(fnv, (uint32_t)vit);
        fnv = fnv64_u32(fnv, (uint32_t)fwd);
        fnv = fnv64_u32(fnv, (uint32_t)bwd);
        fnv = fnv64_u32(fnv, (uint32_t)hp);
    }

    printf(
        "hmmer_viterbi_profile scale=%d seqs=%d seq_len=%d prof_len=%d alphabet=%d\n"
        "result sum_vit=%lld sum_fwd=%lld sum_bwd=%lld vit_m=%lld vit_i=%lld vit_d=%lld "
        "high_post=%lld fnv64=%016llx\n",
        scale,
        num_seqs,
        SEQ_LEN,
        PROF_LEN,
        ALPHABET,
        (long long)sum_vit,
        (long long)sum_fwd,
        (long long)sum_bwd,
        (long long)tot_m,
        (long long)tot_i,
        (long long)tot_d,
        (long long)tot_hp,
        (unsigned long long)fnv
    );
    free(ws);
    free(model);
    return 0;
}
