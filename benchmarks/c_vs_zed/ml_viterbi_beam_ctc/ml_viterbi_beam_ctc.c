/*
 * Speech ASR CTC Prefix Beam Search & Viterbi Forced Alignment Benchmark
 *
 * Deterministic log-semiring CTC decoder over 256 frames x 40 symbols (blank + 39 phonemes):
 *   - Synthetic acoustic emission log-posteriors (256 x 40) via exact log-softmax
 *   - (1) CTC Greedy Best-Path Decoding (blank & repeat collapse)
 *   - (2) CTC Prefix Beam Search (beam=16, top_k=10, prefix trie + O(1) edge/candidate hash)
 *   - (3) CTC Viterbi Forced Alignment (max-plus semiring + 256-frame backpointer trace)
 *   - (4) CTC Forward Log-Likelihood (log-sum-exp semiring)
 *
 * Strict C99 reference compiled with:
 *   gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror ml_viterbi_beam_ctc.c -o c_bench -lm
 *
 * Bit-exact deterministic output parity with ml_viterbi_beam_ctc.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    T_FRAMES = 256,
    V_SYMS = 40,
    N_UTTS = 16,
    BEAM_WIDTH = 16,
    TOP_K = 10,
    TARGET_LEN = 32,
    STATE_LEN = 65, /* 2 * TARGET_LEN + 1 */
    LOGP_LEN = T_FRAMES * V_SYMS,
    BP_LEN = T_FRAMES * STATE_LEN,
    MAX_TRIE = 4200,
    TRIE_HT_CAP = 8192,
    TRIE_HT_MASK = 8191,
    CAND_CAP = 256,
    CAND_HT_CAP = 512,
    CAND_HT_MASK = 511,
    INIT_SEED = 246813579
};

static const double NEG_INF = -1.0e30;
static const double NEG_INF_THRESH = -5.0e29;
static const double LN2_HI = 0.69314718055994530942;
static const double SQRT2 = 1.41421356237309504880;
static const double INV_SQRT2 = 0.70710678118654752440;

static const uint32_t FNV_INIT_HI = 3421674724u;
static const uint32_t FNV_INIT_LO = 2216829733u;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t LCG_MUL = 1103515245LL;
static const int64_t LCG_INC = 12345LL;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0 + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : (0 - k);
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1) != 0) {
            acc = acc * base;
        }
        int64_t ne = e >> 1;
        e = ne;
        if (ne > 0) {
            base = base * base;
        }
    }
    return p * acc;
}

static double fast_log(double x) {
    if (x <= 0.0) {
        return NEG_INF;
    }
    double m = x;
    int64_t e = 0;
    while (m >= SQRT2) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < INV_SQRT2) {
        m = m * 2.0;
        e = e - 1;
    }
    double y = (m - 1.0) / (m + 1.0);
    double y2 = y * y;
    double poly = 1.0 + y2 * (1.0 / 3.0 + y2 * (1.0 / 5.0 + y2 * (1.0 / 7.0
        + y2 * (1.0 / 9.0 + y2 * (1.0 / 11.0 + y2 * (1.0 / 13.0))))));
    return (double)e * LN2_HI + 2.0 * y * poly;
}

static double logaddexp(double a, double b) {
    if (a <= NEG_INF_THRESH) {
        return b;
    }
    if (b <= NEG_INF_THRESH) {
        return a;
    }
    double m = a >= b ? a : b;
    double d = (a >= b ? b : a) - m;
    if (d < -40.0) {
        return m;
    }
    return m + fast_log(1.0 + fast_exp(d));
}

static void f64_bits_hl(double x, uint32_t *out_hi, uint32_t *out_lo) {
    if (x == 0.0) {
        *out_hi = 0u;
        *out_lo = 0u;
        return;
    }
    double ax = fabs_d(x);
    int small = (ax < 0.0009765625 && ax > 0.0);
    double m = small ? (ax * 1024.0) : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (e > 0 ? (m - 1.0) : (m * 0.5)) * 1048576.0;
    int64_t mhi = ((int64_t)t) & 1048575LL;
    uint32_t whi = (uint32_t)((x < 0.0 ? 2147483648LL : 0LL) + e * 1048576LL + mhi);
    uint32_t wlo = (uint32_t)(((int64_t)((t - (double)mhi) * 4294967296.0)) & 4294967295LL);
    *out_hi = whi;
    *out_lo = wlo;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(h.hi ^ whi) * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32))
        & 4294967295ULL;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static Hash64 fnv64_f64(Hash64 h, double x) {
    uint32_t whi = 0u;
    uint32_t wlo = 0u;
    f64_bits_hl(x, &whi, &wlo);
    return fnv64_mix(h, whi, wlo);
}

static int64_t gen_utterance(
    int64_t seed,
    int64_t *target,
    int64_t *ext_states,
    double *logp
) {
    int64_t s = seed;
    for (int64_t k = 0; k < TARGET_LEN; k++) {
        s = lcg_next(s);
        int64_t sym = 1 + (s % (V_SYMS - 1));
        target[k] = sym;
        ext_states[2 * k] = 0;
        ext_states[2 * k + 1] = sym;
    }
    ext_states[STATE_LEN - 1] = 0;

    for (int64_t t = 0; t < T_FRAMES; t++) {
        int64_t seg = t / 8;
        int64_t rem = t - seg * 8;
        int64_t main_sym = target[seg];
        int64_t alt_sym = 1 + ((main_sym + 6) % (V_SYMS - 1));
        int64_t base = t * V_SYMS;
        double max_z = NEG_INF;
        for (int64_t sym = 0; sym < V_SYMS; sym++) {
            s = lcg_next(s);
            double noise = ((double)(s & 65535LL) * (1.0 / 32768.0) - 1.0) * 0.85;
            double z = -1.2 + noise;
            if (sym == 0) {
                if (rem == 0 || rem == 7) {
                    z = z + 3.1;
                } else if (rem == 1 || rem == 6) {
                    z = z + 1.5;
                } else {
                    z = z + 0.6;
                }
            } else if (sym == main_sym) {
                if (rem >= 2 && rem <= 5) {
                    z = z + 3.4;
                } else if (rem == 1 || rem == 6) {
                    z = z + 1.7;
                }
            } else if (sym == alt_sym && (rem == 3 || rem == 4)) {
                z = z + 2.35;
            }
            logp[base + sym] = z;
            if (z > max_z) {
                max_z = z;
            }
        }
        double sum_exp = 0.0;
        for (int64_t sym = 0; sym < V_SYMS; sym++) {
            sum_exp = sum_exp + fast_exp(logp[base + sym] - max_z);
        }
        double lse = max_z + fast_log(sum_exp);
        for (int64_t sym = 0; sym < V_SYMS; sym++) {
            logp[base + sym] = logp[base + sym] - lse;
        }
    }
    return s;
}

typedef struct {
    int64_t sym_count;
    double score;
    Hash64 hh;
} GreedyRes;

static GreedyRes run_greedy(const double *logp, Hash64 hh) {
    int64_t prev = 0;
    int64_t count = 0;
    double score = 0.0;
    Hash64 h = hh;
    for (int64_t t = 0; t < T_FRAMES; t++) {
        int64_t base = t * V_SYMS;
        int64_t best_s = 0;
        double best_v = logp[base];
        for (int64_t s = 1; s < V_SYMS; s++) {
            double v = logp[base + s];
            if (v > best_v) {
                best_v = v;
                best_s = s;
            }
        }
        score = score + best_v;
        if (best_s != 0 && best_s != prev) {
            count = count + 1;
            h = fnv64_mix(h, 0u, (uint32_t)best_s);
        }
        prev = best_s;
    }
    h = fnv64_f64(h, score);
    GreedyRes res;
    res.sym_count = count;
    res.score = score;
    res.hh = h;
    return res;
}

typedef struct {
    int64_t *trie_par;
    int64_t *trie_sym;
    int64_t *trie_ht_key;
    int64_t *trie_ht_val;
    int64_t *trie_ht_gen;
    int64_t *beam_tid;
    double *beam_pb;
    double *beam_pnb;
    double *beam_ptot;
    int64_t *cand_key;
    int64_t *cand_tid;
    int64_t *cand_par;
    int64_t *cand_sym;
    double *cand_pb;
    double *cand_pnb;
    double *cand_ptot;
    int64_t *cand_ht_key;
    int64_t *cand_ht_idx;
    int64_t *cand_ht_gen;
    int64_t *topk_sym;
    double *topk_val;
    int64_t *path_buf;
} BeamScratch;

static int64_t trie_ht_find(const BeamScratch *bs, int64_t key, int64_t gen) {
    int64_t slot = ((key * 2654435761LL) >> 12) & TRIE_HT_MASK;
    while (bs->trie_ht_gen[slot] == gen) {
        if (bs->trie_ht_key[slot] == key) {
            return bs->trie_ht_val[slot];
        }
        slot = (slot + 1) & TRIE_HT_MASK;
    }
    return -1;
}

static void trie_ht_put(BeamScratch *bs, int64_t key, int64_t val, int64_t gen) {
    int64_t slot = ((key * 2654435761LL) >> 12) & TRIE_HT_MASK;
    while (bs->trie_ht_gen[slot] == gen) {
        if (bs->trie_ht_key[slot] == key) {
            bs->trie_ht_val[slot] = val;
            return;
        }
        slot = (slot + 1) & TRIE_HT_MASK;
    }
    bs->trie_ht_gen[slot] = gen;
    bs->trie_ht_key[slot] = key;
    bs->trie_ht_val[slot] = val;
}

static int64_t cand_get_or_add(
    BeamScratch *bs,
    int64_t *cand_len,
    int64_t ckey,
    int64_t tid,
    int64_t par,
    int64_t sym,
    int64_t fgen
) {
    int64_t slot = ((ckey * 2654435761LL) >> 16) & CAND_HT_MASK;
    while (bs->cand_ht_gen[slot] == fgen) {
        if (bs->cand_ht_key[slot] == ckey) {
            return bs->cand_ht_idx[slot];
        }
        slot = (slot + 1) & CAND_HT_MASK;
    }
    int64_t idx = *cand_len;
    *cand_len = idx + 1;
    bs->cand_ht_gen[slot] = fgen;
    bs->cand_ht_key[slot] = ckey;
    bs->cand_ht_idx[slot] = idx;
    bs->cand_key[idx] = ckey;
    bs->cand_tid[idx] = tid;
    bs->cand_par[idx] = par;
    bs->cand_sym[idx] = sym;
    bs->cand_pb[idx] = NEG_INF;
    bs->cand_pnb[idx] = NEG_INF;
    bs->cand_ptot[idx] = NEG_INF;
    return idx;
}

static void select_topk_nonblank(const double *logp, int64_t base, int64_t *topk_sym, double *topk_val) {
    for (int64_t k = 0; k < TOP_K; k++) {
        topk_sym[k] = -1;
        topk_val[k] = NEG_INF;
    }
    for (int64_t s = 1; s < V_SYMS; s++) {
        double v = logp[base + s];
        if (v > topk_val[TOP_K - 1]) {
            int64_t pos = TOP_K - 1;
            while (pos > 0 && v > topk_val[pos - 1]) {
                topk_val[pos] = topk_val[pos - 1];
                topk_sym[pos] = topk_sym[pos - 1];
                pos = pos - 1;
            }
            topk_val[pos] = v;
            topk_sym[pos] = s;
        }
    }
}

typedef struct {
    int64_t best_len;
    double best_score;
    Hash64 hh;
} BeamRes;

static BeamRes run_prefix_beam(const double *logp, BeamScratch *bs, int64_t utt_id, Hash64 hh) {
    int64_t trie_gen = utt_id + 1;
    bs->trie_par[0] = -1;
    bs->trie_sym[0] = 0;
    int64_t trie_len = 1;

    int64_t n_beams = 1;
    bs->beam_tid[0] = 0;
    bs->beam_pb[0] = 0.0;
    bs->beam_pnb[0] = NEG_INF;
    bs->beam_ptot[0] = 0.0;

    for (int64_t t = 0; t < T_FRAMES; t++) {
        int64_t fgen = utt_id * (T_FRAMES + 2) + t + 1;
        int64_t base = t * V_SYMS;
        double lp_blank = logp[base];
        select_topk_nonblank(logp, base, bs->topk_sym, bs->topk_val);

        int64_t cand_len = 0;
        for (int64_t b = 0; b < n_beams; b++) {
            int64_t tid = bs->beam_tid[b];
            double pb = bs->beam_pb[b];
            double pnb = bs->beam_pnb[b];
            double ptot = bs->beam_ptot[b];
            int64_t last_sym = bs->trie_sym[tid];

            /* Blank transition: stays at tid */
            int64_t b_idx = cand_get_or_add(bs, &cand_len, tid, tid, bs->trie_par[tid], last_sym, fgen);
            bs->cand_pb[b_idx] = logaddexp(bs->cand_pb[b_idx], ptot + lp_blank);

            /* Top-K non-blank transitions */
            for (int64_t k = 0; k < TOP_K; k++) {
                int64_t c = bs->topk_sym[k];
                double lp_c = bs->topk_val[k];
                if (c == last_sym) {
                    if (pnb > NEG_INF_THRESH) {
                        bs->cand_pnb[b_idx] = logaddexp(bs->cand_pnb[b_idx], pnb + lp_c);
                    }
                    if (pb > NEG_INF_THRESH) {
                        int64_t ekey = tid * 64 + c;
                        int64_t existing = trie_ht_find(bs, ekey, trie_gen);
                        int64_t ckey = existing >= 0 ? existing : (MAX_TRIE + ekey);
                        int64_t c_idx = cand_get_or_add(bs, &cand_len, ckey, existing, tid, c, fgen);
                        bs->cand_pnb[c_idx] = logaddexp(bs->cand_pnb[c_idx], pb + lp_c);
                    }
                } else {
                    int64_t ekey = tid * 64 + c;
                    int64_t existing = trie_ht_find(bs, ekey, trie_gen);
                    int64_t ckey = existing >= 0 ? existing : (MAX_TRIE + ekey);
                    int64_t c_idx = cand_get_or_add(bs, &cand_len, ckey, existing, tid, c, fgen);
                    bs->cand_pnb[c_idx] = logaddexp(bs->cand_pnb[c_idx], ptot + lp_c);
                }
            }
        }

        for (int64_t i = 0; i < cand_len; i++) {
            bs->cand_ptot[i] = logaddexp(bs->cand_pb[i], bs->cand_pnb[i]);
        }

        int64_t keep = cand_len < BEAM_WIDTH ? cand_len : BEAM_WIDTH;
        for (int64_t k = 0; k < keep; k++) {
            int64_t best_i = k;
            double best_s = bs->cand_ptot[k];
            int64_t best_k = bs->cand_key[k];
            for (int64_t j = k + 1; j < cand_len; j++) {
                double js = bs->cand_ptot[j];
                int64_t jk = bs->cand_key[j];
                if (js > best_s || (js == best_s && jk < best_k)) {
                    best_i = j;
                    best_s = js;
                    best_k = jk;
                }
            }
            if (best_i != k) {
                int64_t tk = bs->cand_key[k];
                int64_t tt = bs->cand_tid[k];
                int64_t tp = bs->cand_par[k];
                int64_t ts = bs->cand_sym[k];
                double tpb = bs->cand_pb[k];
                double tpnb = bs->cand_pnb[k];
                double tpt = bs->cand_ptot[k];
                bs->cand_key[k] = bs->cand_key[best_i];
                bs->cand_tid[k] = bs->cand_tid[best_i];
                bs->cand_par[k] = bs->cand_par[best_i];
                bs->cand_sym[k] = bs->cand_sym[best_i];
                bs->cand_pb[k] = bs->cand_pb[best_i];
                bs->cand_pnb[k] = bs->cand_pnb[best_i];
                bs->cand_ptot[k] = bs->cand_ptot[best_i];
                bs->cand_key[best_i] = tk;
                bs->cand_tid[best_i] = tt;
                bs->cand_par[best_i] = tp;
                bs->cand_sym[best_i] = ts;
                bs->cand_pb[best_i] = tpb;
                bs->cand_pnb[best_i] = tpnb;
                bs->cand_ptot[best_i] = tpt;
            }
            int64_t tid = bs->cand_tid[k];
            if (tid < 0) {
                tid = trie_len;
                trie_len = trie_len + 1;
                int64_t par = bs->cand_par[k];
                int64_t sym = bs->cand_sym[k];
                bs->trie_par[tid] = par;
                bs->trie_sym[tid] = sym;
                trie_ht_put(bs, par * 64 + sym, tid, trie_gen);
            }
            bs->beam_tid[k] = tid;
            bs->beam_pb[k] = bs->cand_pb[k];
            bs->beam_pnb[k] = bs->cand_pnb[k];
            bs->beam_ptot[k] = bs->cand_ptot[k];
        }
        n_beams = keep;
    }

    Hash64 h = hh;
    int64_t cur = bs->beam_tid[0];
    int64_t plen = 0;
    while (cur > 0) {
        bs->path_buf[plen] = bs->trie_sym[cur];
        plen = plen + 1;
        cur = bs->trie_par[cur];
    }
    for (int64_t i = plen - 1; i >= 0; i--) {
        h = fnv64_mix(h, 0u, (uint32_t)bs->path_buf[i]);
    }
    for (int64_t b = 0; b < n_beams; b++) {
        h = fnv64_f64(h, bs->beam_ptot[b]);
    }
    BeamRes res;
    res.best_len = plen;
    res.best_score = bs->beam_ptot[0];
    res.hh = h;
    return res;
}

typedef struct {
    double viterbi_score;
    double forward_ll;
    Hash64 hh;
} AlignRes;

static AlignRes run_viterbi_and_forward(
    const double *logp,
    const int64_t *ext_states,
    double *vit_prev,
    double *vit_cur,
    double *fwd_prev,
    double *fwd_cur,
    int64_t *bp,
    int64_t *align_path,
    Hash64 hh
) {
    for (int64_t u = 0; u < STATE_LEN; u++) {
        vit_prev[u] = NEG_INF;
        fwd_prev[u] = NEG_INF;
    }
    vit_prev[0] = logp[ext_states[0]];
    vit_prev[1] = logp[ext_states[1]];
    fwd_prev[0] = logp[ext_states[0]];
    fwd_prev[1] = logp[ext_states[1]];
    for (int64_t u = 0; u < STATE_LEN; u++) {
        bp[u] = u;
    }

    for (int64_t t = 1; t < T_FRAMES; t++) {
        int64_t lbase = t * V_SYMS;
        int64_t bbase = t * STATE_LEN;
        for (int64_t u = 0; u < STATE_LEN; u++) {
            int64_t sym = ext_states[u];
            double emit = logp[lbase + sym];

            double vbest = vit_prev[u];
            int64_t vfrom = u;
            double fsum = fwd_prev[u];

            if (u >= 1) {
                double v1 = vit_prev[u - 1];
                if (v1 > vbest) {
                    vbest = v1;
                    vfrom = u - 1;
                }
                fsum = logaddexp(fsum, fwd_prev[u - 1]);
            }
            if (u >= 2 && sym != 0 && sym != ext_states[u - 2]) {
                double v2 = vit_prev[u - 2];
                if (v2 > vbest) {
                    vbest = v2;
                    vfrom = u - 2;
                }
                fsum = logaddexp(fsum, fwd_prev[u - 2]);
            }
            vit_cur[u] = vbest <= NEG_INF_THRESH ? NEG_INF : (vbest + emit);
            fwd_cur[u] = fsum <= NEG_INF_THRESH ? NEG_INF : (fsum + emit);
            bp[bbase + u] = vfrom;
        }
        for (int64_t u = 0; u < STATE_LEN; u++) {
            vit_prev[u] = vit_cur[u];
            fwd_prev[u] = fwd_cur[u];
        }
    }

    int64_t end_u = STATE_LEN - 1;
    double vscore = vit_prev[STATE_LEN - 1];
    if (vit_prev[STATE_LEN - 2] > vscore) {
        vscore = vit_prev[STATE_LEN - 2];
        end_u = STATE_LEN - 2;
    }
    double fll = logaddexp(fwd_prev[STATE_LEN - 1], fwd_prev[STATE_LEN - 2]);

    int64_t cur_u = end_u;
    for (int64_t t = T_FRAMES - 1; t >= 0; t--) {
        align_path[t] = cur_u;
        cur_u = bp[t * STATE_LEN + cur_u];
    }

    Hash64 h = hh;
    for (int64_t t = 0; t < T_FRAMES; t++) {
        h = fnv64_mix(h, 0u, (uint32_t)align_path[t]);
    }
    h = fnv64_f64(h, vscore);
    h = fnv64_f64(h, fll);

    AlignRes res;
    res.viterbi_score = vscore;
    res.forward_ll = fll;
    res.hh = h;
    return res;
}

int main(void) {
    int64_t *target = (int64_t *)calloc((size_t)TARGET_LEN, sizeof(int64_t));
    int64_t *ext_states = (int64_t *)calloc((size_t)STATE_LEN, sizeof(int64_t));
    double *logp = (double *)calloc((size_t)LOGP_LEN, sizeof(double));
    double *vit_prev = (double *)calloc((size_t)STATE_LEN, sizeof(double));
    double *vit_cur = (double *)calloc((size_t)STATE_LEN, sizeof(double));
    double *fwd_prev = (double *)calloc((size_t)STATE_LEN, sizeof(double));
    double *fwd_cur = (double *)calloc((size_t)STATE_LEN, sizeof(double));
    int64_t *bp = (int64_t *)calloc((size_t)BP_LEN, sizeof(int64_t));
    int64_t *align_path = (int64_t *)calloc((size_t)T_FRAMES, sizeof(int64_t));

    BeamScratch bs;
    bs.trie_par = (int64_t *)calloc((size_t)MAX_TRIE, sizeof(int64_t));
    bs.trie_sym = (int64_t *)calloc((size_t)MAX_TRIE, sizeof(int64_t));
    bs.trie_ht_key = (int64_t *)calloc((size_t)TRIE_HT_CAP, sizeof(int64_t));
    bs.trie_ht_val = (int64_t *)calloc((size_t)TRIE_HT_CAP, sizeof(int64_t));
    bs.trie_ht_gen = (int64_t *)calloc((size_t)TRIE_HT_CAP, sizeof(int64_t));
    bs.beam_tid = (int64_t *)calloc((size_t)BEAM_WIDTH, sizeof(int64_t));
    bs.beam_pb = (double *)calloc((size_t)BEAM_WIDTH, sizeof(double));
    bs.beam_pnb = (double *)calloc((size_t)BEAM_WIDTH, sizeof(double));
    bs.beam_ptot = (double *)calloc((size_t)BEAM_WIDTH, sizeof(double));
    bs.cand_key = (int64_t *)calloc((size_t)CAND_CAP, sizeof(int64_t));
    bs.cand_tid = (int64_t *)calloc((size_t)CAND_CAP, sizeof(int64_t));
    bs.cand_par = (int64_t *)calloc((size_t)CAND_CAP, sizeof(int64_t));
    bs.cand_sym = (int64_t *)calloc((size_t)CAND_CAP, sizeof(int64_t));
    bs.cand_pb = (double *)calloc((size_t)CAND_CAP, sizeof(double));
    bs.cand_pnb = (double *)calloc((size_t)CAND_CAP, sizeof(double));
    bs.cand_ptot = (double *)calloc((size_t)CAND_CAP, sizeof(double));
    bs.cand_ht_key = (int64_t *)calloc((size_t)CAND_HT_CAP, sizeof(int64_t));
    bs.cand_ht_idx = (int64_t *)calloc((size_t)CAND_HT_CAP, sizeof(int64_t));
    bs.cand_ht_gen = (int64_t *)calloc((size_t)CAND_HT_CAP, sizeof(int64_t));
    bs.topk_sym = (int64_t *)calloc((size_t)TOP_K, sizeof(int64_t));
    bs.topk_val = (double *)calloc((size_t)TOP_K, sizeof(double));
    bs.path_buf = (int64_t *)calloc((size_t)T_FRAMES, sizeof(int64_t));

    int64_t seed = INIT_SEED;
    int64_t greedy_syms = 0;
    int64_t beam_syms = 0;
    double viterbi_sum = 0.0;
    double beam_sum = 0.0;
    double fwd_sum = 0.0;
    Hash64 hh;
    hh.hi = FNV_INIT_HI;
    hh.lo = FNV_INIT_LO;

    for (int64_t u = 0; u < N_UTTS; u++) {
        seed = gen_utterance(seed, target, ext_states, logp);
        GreedyRes gr = run_greedy(logp, hh);
        BeamRes br = run_prefix_beam(logp, &bs, u, gr.hh);
        AlignRes ar = run_viterbi_and_forward(
            logp, ext_states, vit_prev, vit_cur, fwd_prev, fwd_cur, bp, align_path, br.hh
        );
        greedy_syms = greedy_syms + gr.sym_count;
        beam_syms = beam_syms + br.best_len;
        viterbi_sum = viterbi_sum + ar.viterbi_score;
        beam_sum = beam_sum + br.best_score;
        fwd_sum = fwd_sum + ar.forward_ll;
        hh = ar.hh;
    }

    uint32_t vh = 0u, vl = 0u, bh = 0u, bl = 0u, fh = 0u, fl = 0u;
    f64_bits_hl(viterbi_sum, &vh, &vl);
    f64_bits_hl(beam_sum, &bh, &bl);
    f64_bits_hl(fwd_sum, &fh, &fl);

    printf(
        "ml_viterbi_beam_ctc frames=%d syms=%d utts=%d beam=%d topk=%d target_len=%d "
        "greedy_syms=%lld beam_syms=%lld viterbi_bits=%08x%08x beam_bits=%08x%08x "
        "fwd_bits=%08x%08x checksum=%08x%08x\n",
        T_FRAMES,
        V_SYMS,
        N_UTTS,
        BEAM_WIDTH,
        TOP_K,
        TARGET_LEN,
        (long long)greedy_syms,
        (long long)beam_syms,
        vh,
        vl,
        bh,
        bl,
        fh,
        fl,
        hh.hi,
        hh.lo
    );

    free(target);
    free(ext_states);
    free(logp);
    free(vit_prev);
    free(vit_cur);
    free(fwd_prev);
    free(fwd_cur);
    free(bp);
    free(align_path);
    free(bs.trie_par);
    free(bs.trie_sym);
    free(bs.trie_ht_key);
    free(bs.trie_ht_val);
    free(bs.trie_ht_gen);
    free(bs.beam_tid);
    free(bs.beam_pb);
    free(bs.beam_pnb);
    free(bs.beam_ptot);
    free(bs.cand_key);
    free(bs.cand_tid);
    free(bs.cand_par);
    free(bs.cand_sym);
    free(bs.cand_pb);
    free(bs.cand_pnb);
    free(bs.cand_ptot);
    free(bs.cand_ht_key);
    free(bs.cand_ht_idx);
    free(bs.cand_ht_gen);
    free(bs.topk_sym);
    free(bs.topk_val);
    free(bs.path_buf);
    return 0;
}
