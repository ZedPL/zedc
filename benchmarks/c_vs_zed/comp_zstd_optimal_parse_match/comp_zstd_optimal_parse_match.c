// Zstd-style hash-chain match finder + 2-pass DP optimal LZ parse + FSE bitstream cost.
// Deterministic C99 benchmark paired 1:1 with comp_zstd_optimal_parse_match.zed.

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BLOCK_SIZE = 4096,
    HASH_SIZE = 4096,
    HASH_MASK = 4095,
    CHAIN_DEPTH = 32,
    MAX_CANDS = 6,
    MIN_MATCH = 3,
    MAX_MATCH = 131,
    INF_COST = 1000000000,
    LIT_LOG = 8,
    LL_LOG = 6,
    ML_LOG = 6,
    OF_LOG = 5,
    N_LIT = 256,
    N_LL = 36,
    N_ML = 53,
    N_OF = 16
};

typedef struct {
    int64_t hi;
    int64_t lo;
} Fnv64;

typedef struct {
    int64_t cand_cnt[BLOCK_SIZE];
    int64_t cand_len[BLOCK_SIZE * MAX_CANDS];
    int64_t cand_off[BLOCK_SIZE * MAX_CANDS];
    int64_t chain_steps;
} MatchList;

typedef struct {
    int64_t lit_cost[N_LIT];
    int64_t ll_cost[N_LL];
    int64_t ml_cost[N_ML];
    int64_t of_cost[N_OF];
} CostModel;

typedef struct {
    int64_t lits[BLOCK_SIZE];
    int64_t n_lits;
    int64_t seq_ll[BLOCK_SIZE];
    int64_t seq_ml[BLOCK_SIZE];
    int64_t seq_off[BLOCK_SIZE];
    int64_t seq_rep[BLOCK_SIZE];
    int64_t n_seqs;
    int64_t rep_matches;
    int64_t total_price_q8;
} ParseOut;

static Fnv64 fnv_step(Fnv64 h, int64_t b) {
    int64_t x = h.lo ^ (b & 255);
    Fnv64 r;
    r.hi = (h.hi * 435 + ((x * 435) >> 32) + (x & 16777215) * 256) & 4294967295LL;
    r.lo = (x * 435) & 4294967295LL;
    return r;
}

static Fnv64 fnv_u32(Fnv64 h, int64_t v) {
    h = fnv_step(h, v & 255);
    h = fnv_step(h, (v >> 8) & 255);
    h = fnv_step(h, (v >> 16) & 255);
    return fnv_step(h, (v >> 24) & 255);
}

static int64_t ilog2_pos(int64_t v) {
    int64_t b = 0;
    while (v > 1) {
        v >>= 1;
        b++;
    }
    return b;
}

static int64_t log2_q8(int64_t v) {
    int64_t k = ilog2_pos(v);
    int64_t base = (int64_t)1 << k;
    return (k << 8) + (((v - base) << 8) / base);
}

static int64_t ll_code(int64_t ll) {
    if (ll < 16) return ll;
    int64_t k = ilog2_pos(ll);
    int64_t c = 16 + (k - 4) * 2 + ((ll >> (k - 1)) & 1);
    return c > 35 ? 35 : c;
}

static int64_t ll_extra(int64_t c) {
    return c < 16 ? 0 : ((c - 16) / 2) + 3;
}

static int64_t ml_code(int64_t ml) {
    int64_t m = ml - 3;
    if (m < 32) return m;
    int64_t k = ilog2_pos(m);
    int64_t c = 32 + (k - 5) * 2 + ((m >> (k - 1)) & 1);
    return c > 52 ? 52 : c;
}

static int64_t ml_extra(int64_t c) {
    return c < 32 ? 0 : ((c - 32) / 2) + 4;
}

static int64_t of_code(int64_t ov) {
    int64_t c = ilog2_pos(ov);
    return c > 15 ? 15 : c;
}

static int64_t hash4(const int64_t *buf, int64_t p) {
    int64_t v = buf[p] + (buf[p + 1] << 8) + (buf[p + 2] << 16) + (buf[p + 3] << 24);
    return (((v * 2654435761LL) & 4294967295LL) >> 20) & HASH_MASK;
}

static void gen_block(int64_t *dst, int64_t blk_id) {
    static const char *motifs[8] = {
        "{\"k\":\"node-01\",\"v\":1042,\"ok\":1}\n",
        "{\"k\":\"node-02\",\"v\":2084,\"ok\":1}\n",
        "{\"k\":\"edge-04\",\"v\":4096,\"ok\":0}\n",
        "{\"k\":\"edge-08\",\"v\":8192,\"ok\":1}\n",
        "GET /v2/metrics?dc=us-w2&q=1 HTTP/1.1\n",
        "GET /v2/metrics?dc=eu-c1&q=2 HTTP/1.1\n",
        "POST /v2/ingest?dc=us-e1&b=8 HTTP/1.1\n",
        "ERR timeout retry=3 shard=17 code=504\n"
    };
    int64_t s = (1515704321LL + blk_id * 2654435LL) & 4294967295LL;
    int64_t n = 0;
    while (n < BLOCK_SIZE) {
        s = (s * 1664525LL + 1013904223LL) & 4294967295LL;
        int64_t r = (s >> 16) & 65535;
        int64_t mode = r & 7;
        if (mode < 5) {
            const char *m = motifs[(r >> 3) & 7];
            int64_t mut_pos = (r >> 6) & 31;
            int64_t mut_val = 48 + (((r >> 11) + blk_id) % 10);
            int64_t i = 0;
            while (m[i] != 0 && n < BLOCK_SIZE) {
                dst[n] = (i == mut_pos) ? mut_val : (int64_t)(unsigned char)m[i];
                n++;
                i++;
            }
        } else if (mode < 7 && n >= 64) {
            int64_t off = 16 + ((r >> 3) & 255);
            if (off > n) off = n;
            int64_t len = 6 + ((r >> 11) & 31);
            for (int64_t k = 0; k < len && n < BLOCK_SIZE; k++) {
                dst[n] = dst[n - off];
                n++;
            }
        } else {
            int64_t len = 8 + ((r >> 3) & 15);
            for (int64_t k = 0; k < len && n < BLOCK_SIZE; k++) {
                s = (s * 1664525LL + 1013904223LL) & 4294967295LL;
                dst[n] = 32 + (((s >> 16) & 65535) % 95);
                n++;
            }
        }
    }
}

static void find_matches(const int64_t *src, MatchList *ml) {
    int64_t head[HASH_SIZE];
    int64_t prev[BLOCK_SIZE];
    for (int64_t i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int64_t i = 0; i < BLOCK_SIZE; i++) {
        prev[i] = -1;
        ml->cand_cnt[i] = 0;
    }
    int64_t steps = 0;
    for (int64_t p = 0; p < BLOCK_SIZE; p++) {
        if (p + 3 >= BLOCK_SIZE) continue;
        int64_t h = hash4(src, p);
        int64_t cand = head[h];
        int64_t best_len = MIN_MATCH - 1;
        int64_t cnt = 0;
        int64_t lim = BLOCK_SIZE - p;
        if (lim > MAX_MATCH) lim = MAX_MATCH;
        int64_t depth = 0;
        while (cand >= 0 && depth < CHAIN_DEPTH && cnt < MAX_CANDS && best_len < lim) {
            steps++;
            if (src[cand + best_len] == src[p + best_len] && src[cand] == src[p]) {
                int64_t l = 0;
                while (l < lim && src[cand + l] == src[p + l]) l++;
                if (l > best_len) {
                    ml->cand_len[p * MAX_CANDS + cnt] = l;
                    ml->cand_off[p * MAX_CANDS + cnt] = p - cand;
                    cnt++;
                    best_len = l;
                }
            }
            cand = prev[cand];
            depth++;
        }
        ml->cand_cnt[p] = cnt;
        prev[p] = head[h];
        head[h] = p;
    }
    ml->chain_steps = steps;
}

static void init_default_costs(CostModel *cm) {
    for (int64_t i = 0; i < N_LIT; i++) cm->lit_cost[i] = 6 * 256;
    for (int64_t i = 0; i < N_LL; i++) cm->ll_cost[i] = (i < 8 ? 3 : 5) * 256;
    for (int64_t i = 0; i < N_ML; i++) cm->ml_cost[i] = (i < 16 ? 4 : 6) * 256;
    for (int64_t i = 0; i < N_OF; i++) cm->of_cost[i] = (i < 4 ? 3 : 4) * 256;
}

static void fse_normalize(const int64_t *freq, int64_t n_sym, int64_t tlog, int64_t *norm) {
    int64_t L = (int64_t)1 << tlog;
    int64_t total = 0;
    for (int64_t s = 0; s < n_sym; s++) total += freq[s];
    if (total == 0) {
        for (int64_t s = 0; s < n_sym; s++) norm[s] = (s == 0) ? L : 0;
        return;
    }
    int64_t sum = 0;
    for (int64_t s = 0; s < n_sym; s++) {
        if (freq[s] == 0) {
            norm[s] = 0;
        } else {
            int64_t v = (freq[s] * L + total / 2) / total;
            if (v < 1) v = 1;
            norm[s] = v;
            sum += v;
        }
    }
    while (sum < L) {
        int64_t best_s = -1;
        int64_t best_err = -INF_COST;
        for (int64_t s = 0; s < n_sym; s++) {
            if (freq[s] > 0) {
                int64_t err = freq[s] * L - norm[s] * total;
                if (best_s < 0 || err > best_err) {
                    best_s = s;
                    best_err = err;
                }
            }
        }
        norm[best_s]++;
        sum++;
    }
    while (sum > L) {
        int64_t best_s = -1;
        int64_t best_err = INF_COST;
        for (int64_t s = 0; s < n_sym; s++) {
            if (norm[s] > 1) {
                int64_t err = freq[s] * L - (norm[s] - 1) * total;
                if (best_s < 0 || err <= best_err) {
                    best_s = s;
                    best_err = err;
                }
            }
        }
        norm[best_s]--;
        sum--;
    }
}

static void costs_from_norm(const int64_t *norm, int64_t n_sym, int64_t tlog, int64_t *cost) {
    int64_t top = tlog << 8;
    for (int64_t s = 0; s < n_sym; s++) {
        if (norm[s] > 0) {
            int64_t c = top - log2_q8(norm[s]);
            cost[s] = c < 16 ? 16 : c;
        } else {
            cost[s] = (tlog + 2) << 8;
        }
    }
}

typedef struct {
    int64_t total_bits;
    int64_t final_state;
    int64_t bs_hash;
} FseEncRes;

static FseEncRes fse_encode_syms(
    const int64_t *syms, int64_t n_syms, const int64_t *norm, int64_t n_sym, int64_t tlog
) {
    int64_t L = (int64_t)1 << tlog;
    int64_t mask = L - 1;
    int64_t step = (L >> 1) + (L >> 3) + 3;
    int64_t sym_tab[256];
    int64_t state_tab[256];
    int64_t sym_start[256];
    int64_t cumul[256];
    int64_t max_bits[256];
    int64_t min_st[256];

    int64_t pos = 0;
    for (int64_t s = 0; s < n_sym; s++) {
        for (int64_t c = 0; c < norm[s]; c++) {
            sym_tab[pos] = s;
            pos = (pos + step) & mask;
        }
    }
    int64_t acc = 0;
    for (int64_t s = 0; s < n_sym; s++) {
        sym_start[s] = acc;
        cumul[s] = acc;
        acc += norm[s];
        if (norm[s] > 0) {
            int64_t k = tlog - ilog2_pos(norm[s]);
            max_bits[s] = k;
            min_st[s] = norm[s] << k;
        } else {
            max_bits[s] = 0;
            min_st[s] = L;
        }
    }
    for (int64_t u = 0; u < L; u++) {
        int64_t s = sym_tab[u];
        state_tab[cumul[s]] = L + u;
        cumul[s]++;
    }
    FseEncRes res = {0, L, 2166136261LL};
    if (n_syms == 0) return res;

    int64_t state = state_tab[sym_start[syms[n_syms - 1]]];
    int64_t bits = 0;
    int64_t bh = 2166136261LL;
    for (int64_t i = n_syms - 2; i >= 0; i--) {
        int64_t s = syms[i];
        int64_t nb = max_bits[s] - (state < min_st[s] ? 1 : 0);
        int64_t out_b = state & (((int64_t)1 << nb) - 1);
        bits += nb;
        bh = ((bh ^ (out_b + nb * 31)) * 16777619LL) & 4294967295LL;
        state = state_tab[sym_start[s] + (state >> nb) - norm[s]];
    }
    bits += tlog;
    bh = ((bh ^ (state - L)) * 16777619LL) & 4294967295LL;
    res.total_bits = bits;
    res.final_state = state - L;
    res.bs_hash = bh;
    return res;
}

static void dp_optimal_parse(
    const int64_t *src, const MatchList *ml, const CostModel *cm, ParseOut *out
) {
    int64_t price[BLOCK_SIZE + 1];
    int64_t b_len[BLOCK_SIZE + 1];
    int64_t b_off[BLOCK_SIZE + 1];
    int64_t b_rep[BLOCK_SIZE + 1];
    int64_t litlen[BLOCK_SIZE + 1];
    int64_t r0[BLOCK_SIZE + 1];
    int64_t r1[BLOCK_SIZE + 1];
    int64_t r2[BLOCK_SIZE + 1];

    for (int64_t i = 0; i <= BLOCK_SIZE; i++) {
        price[i] = INF_COST;
        b_len[i] = 0;
        b_off[i] = 0;
        b_rep[i] = 0;
        litlen[i] = 0;
        r0[i] = 1;
        r1[i] = 4;
        r2[i] = 8;
    }
    price[0] = 0;

    for (int64_t p = 0; p < BLOCK_SIZE; p++) {
        int64_t cur_p = price[p];
        if (cur_p >= INF_COST) continue;
        int64_t cur_ll = litlen[p];
        int64_t cr0 = r0[p], cr1 = r1[p], cr2 = r2[p];

        int64_t lit_p = cur_p + cm->lit_cost[src[p]];
        if (lit_p < price[p + 1]) {
            price[p + 1] = lit_p;
            b_len[p + 1] = 0;
            b_off[p + 1] = 0;
            b_rep[p + 1] = 0;
            litlen[p + 1] = cur_ll + 1;
            r0[p + 1] = cr0;
            r1[p + 1] = cr1;
            r2[p + 1] = cr2;
        }

        int64_t llc = ll_code(cur_ll);
        int64_t base_c = cur_p + cm->ll_cost[llc] + (ll_extra(llc) << 8);
        int64_t lim = BLOCK_SIZE - p;
        if (lim > MAX_MATCH) lim = MAX_MATCH;

        for (int64_t k = 0; k < 3; k++) {
            int64_t ro = (k == 0) ? cr0 : (k == 1 ? cr1 : cr2);
            if (p >= ro && lim >= MIN_MATCH && src[p] == src[p - ro]
                && src[p + 1] == src[p - ro + 1] && src[p + 2] == src[p - ro + 2]) {
                int64_t l = MIN_MATCH;
                while (l < lim && src[p + l] == src[p - ro + l]) l++;
                int64_t rc = k + 1;
                int64_t oc = of_code(rc);
                int64_t oc_c = cm->of_cost[oc] + (oc << 8);
                int64_t nr0 = ro;
                int64_t nr1 = (k == 0) ? cr1 : cr0;
                int64_t nr2 = (k == 2) ? cr1 : cr2;
                int64_t lo_l = l > 6 ? l - 3 : MIN_MATCH;
                for (int64_t len = lo_l; len <= l; len++) {
                    int64_t mc = ml_code(len);
                    int64_t cc = base_c + oc_c + cm->ml_cost[mc] + (ml_extra(mc) << 8);
                    if (cc < price[p + len]) {
                        price[p + len] = cc;
                        b_len[p + len] = len;
                        b_off[p + len] = ro;
                        b_rep[p + len] = rc;
                        litlen[p + len] = 0;
                        r0[p + len] = nr0;
                        r1[p + len] = nr1;
                        r2[p + len] = nr2;
                    }
                }
            }
        }

        int64_t cnt = ml->cand_cnt[p];
        for (int64_t c = 0; c < cnt; c++) {
            int64_t l = ml->cand_len[p * MAX_CANDS + c];
            int64_t off = ml->cand_off[p * MAX_CANDS + c];
            int64_t ov = off + 3;
            int64_t nr0 = off, nr1 = cr0, nr2 = cr1;
            if (off == cr0) { ov = 1; nr0 = cr0; nr1 = cr1; nr2 = cr2; }
            else if (off == cr1) { ov = 2; nr0 = cr1; nr1 = cr0; nr2 = cr2; }
            else if (off == cr2) { ov = 3; nr0 = cr2; nr1 = cr0; nr2 = cr1; }
            int64_t oc = of_code(ov);
            int64_t oc_c = cm->of_cost[oc] + (oc << 8);
            int64_t lo_l = l > 6 ? l - 3 : MIN_MATCH;
            for (int64_t len = lo_l; len <= l; len++) {
                int64_t mc = ml_code(len);
                int64_t cc = base_c + oc_c + cm->ml_cost[mc] + (ml_extra(mc) << 8);
                if (cc < price[p + len]) {
                    price[p + len] = cc;
                    b_len[p + len] = len;
                    b_off[p + len] = off;
                    b_rep[p + len] = ov;
                    litlen[p + len] = 0;
                    r0[p + len] = nr0;
                    r1[p + len] = nr1;
                    r2[p + len] = nr2;
                }
            }
        }
    }

    int64_t rev_len[BLOCK_SIZE];
    int64_t rev_off[BLOCK_SIZE];
    int64_t rev_rep[BLOCK_SIZE];
    int64_t n_tok = 0;
    int64_t pos = BLOCK_SIZE;
    while (pos > 0) {
        int64_t l = b_len[pos];
        rev_len[n_tok] = l;
        rev_off[n_tok] = b_off[pos];
        rev_rep[n_tok] = b_rep[pos];
        n_tok++;
        pos -= (l == 0 ? 1 : l);
    }

    out->n_lits = 0;
    out->n_seqs = 0;
    out->rep_matches = 0;
    out->total_price_q8 = price[BLOCK_SIZE];
    int64_t cur_pos = 0;
    int64_t run_ll = 0;
    for (int64_t t = n_tok - 1; t >= 0; t--) {
        int64_t l = rev_len[t];
        if (l == 0) {
            out->lits[out->n_lits++] = src[cur_pos];
            cur_pos++;
            run_ll++;
        } else {
            out->seq_ll[out->n_seqs] = run_ll;
            out->seq_ml[out->n_seqs] = l;
            out->seq_off[out->n_seqs] = rev_off[t];
            out->seq_rep[out->n_seqs] = rev_rep[t];
            out->n_seqs++;
            if (rev_rep[t] <= 3) out->rep_matches++;
            cur_pos += l;
            run_ll = 0;
        }
    }
}

static int64_t verify_roundtrip(const int64_t *src, const ParseOut *po) {
    int64_t dec[BLOCK_SIZE];
    int64_t lp = 0;
    int64_t dp = 0;
    for (int64_t s = 0; s < po->n_seqs; s++) {
        int64_t ll = po->seq_ll[s];
        for (int64_t k = 0; k < ll; k++) dec[dp++] = po->lits[lp++];
        int64_t ml = po->seq_ml[s];
        int64_t off = po->seq_off[s];
        for (int64_t k = 0; k < ml; k++) {
            dec[dp] = dec[dp - off];
            dp++;
        }
    }
    while (lp < po->n_lits) dec[dp++] = po->lits[lp++];
    if (dp != BLOCK_SIZE) return 0;
    for (int64_t i = 0; i < BLOCK_SIZE; i++) {
        if (dec[i] != src[i]) return 0;
    }
    return 1;
}

static void adapt_costs(const ParseOut *po, CostModel *cm) {
    int64_t f_lit[N_LIT] = {0}, f_ll[N_LL] = {0}, f_ml[N_ML] = {0}, f_of[N_OF] = {0};
    int64_t n_lit[N_LIT], n_ll[N_LL], n_ml[N_ML], n_of[N_OF];
    for (int64_t i = 0; i < po->n_lits; i++) f_lit[po->lits[i]]++;
    for (int64_t i = 0; i < po->n_seqs; i++) {
        f_ll[ll_code(po->seq_ll[i])]++;
        f_ml[ml_code(po->seq_ml[i])]++;
        f_of[of_code(po->seq_rep[i])]++;
    }
    fse_normalize(f_lit, N_LIT, LIT_LOG, n_lit);
    fse_normalize(f_ll, N_LL, LL_LOG, n_ll);
    fse_normalize(f_ml, N_ML, ML_LOG, n_ml);
    fse_normalize(f_of, N_OF, OF_LOG, n_of);
    costs_from_norm(n_lit, N_LIT, LIT_LOG, cm->lit_cost);
    costs_from_norm(n_ll, N_LL, LL_LOG, cm->ll_cost);
    costs_from_norm(n_ml, N_ML, ML_LOG, cm->ml_cost);
    costs_from_norm(n_of, N_OF, OF_LOG, cm->of_cost);
}

static int64_t encode_fse_block(const ParseOut *po, Fnv64 *h) {
    int64_t f_lit[N_LIT] = {0}, f_ll[N_LL] = {0}, f_ml[N_ML] = {0}, f_of[N_OF] = {0};
    int64_t n_lit[N_LIT], n_ll[N_LL], n_ml[N_ML], n_of[N_OF];
    int64_t s_ll[BLOCK_SIZE], s_ml[BLOCK_SIZE], s_of[BLOCK_SIZE];
    int64_t extra_bits = 0;

    for (int64_t i = 0; i < po->n_lits; i++) f_lit[po->lits[i]]++;
    for (int64_t i = 0; i < po->n_seqs; i++) {
        int64_t c_ll = ll_code(po->seq_ll[i]);
        int64_t c_ml = ml_code(po->seq_ml[i]);
        int64_t c_of = of_code(po->seq_rep[i]);
        s_ll[i] = c_ll;
        s_ml[i] = c_ml;
        s_of[i] = c_of;
        f_ll[c_ll]++;
        f_ml[c_ml]++;
        f_of[c_of]++;
        extra_bits += ll_extra(c_ll) + ml_extra(c_ml) + c_of;
    }
    fse_normalize(f_lit, N_LIT, LIT_LOG, n_lit);
    fse_normalize(f_ll, N_LL, LL_LOG, n_ll);
    fse_normalize(f_ml, N_ML, ML_LOG, n_ml);
    fse_normalize(f_of, N_OF, OF_LOG, n_of);

    FseEncRes rl = fse_encode_syms(po->lits, po->n_lits, n_lit, N_LIT, LIT_LOG);
    FseEncRes r1 = fse_encode_syms(s_ll, po->n_seqs, n_ll, N_LL, LL_LOG);
    FseEncRes r2 = fse_encode_syms(s_ml, po->n_seqs, n_ml, N_ML, ML_LOG);
    FseEncRes r3 = fse_encode_syms(s_of, po->n_seqs, n_of, N_OF, OF_LOG);

    *h = fnv_u32(*h, rl.bs_hash);
    *h = fnv_u32(*h, r1.bs_hash);
    *h = fnv_u32(*h, r2.bs_hash);
    *h = fnv_u32(*h, r3.bs_hash);
    *h = fnv_u32(*h, (rl.final_state << 16) + (r1.final_state << 8) + r2.final_state + r3.final_state);
    return rl.total_bits + r1.total_bits + r2.total_bits + r3.total_bits + extra_bits;
}

int main(int argc, char **argv) {
    int64_t scale = 1;
    if (argc > 1) {
        const char *s = argv[1];
        int64_t acc = 0;
        int ok = (s[0] != 0);
        for (int i = 0; s[i] != 0 && ok; i++) {
            int d = (int)(unsigned char)s[i] - 48;
            if (d >= 0 && d <= 9 && acc * 10 + d <= 1000000) acc = acc * 10 + d;
            else ok = 0;
        }
        if (ok && acc > 0) scale = acc;
    }
    int64_t total_blocks = scale * 4;
    Fnv64 h = {3421674724LL, 2216829733LL};
    int64_t tot_seqs = 0, tot_lits = 0, tot_rep = 0, tot_steps = 0;
    int64_t tot_p1 = 0, tot_p2 = 0, tot_fse = 0, tot_ok = 0;

    static int64_t src[BLOCK_SIZE];
    static MatchList ml;
    static CostModel cm;
    static ParseOut po;

    for (int64_t blk = 0; blk < total_blocks; blk++) {
        gen_block(src, blk);
        find_matches(src, &ml);
        init_default_costs(&cm);
        dp_optimal_parse(src, &ml, &cm, &po);
        int64_t p1_bits = (po.total_price_q8 + 128) >> 8;
        adapt_costs(&po, &cm);
        dp_optimal_parse(src, &ml, &cm, &po);
        int64_t p2_bits = (po.total_price_q8 + 128) >> 8;
        int64_t fse_bits = encode_fse_block(&po, &h);
        int64_t ok = verify_roundtrip(src, &po);
        h = fnv_u32(h, po.n_seqs * 65536 + po.n_lits);
        h = fnv_u32(h, p1_bits * 65536 + p2_bits);
        tot_seqs += po.n_seqs;
        tot_lits += po.n_lits;
        tot_rep += po.rep_matches;
        tot_steps += ml.chain_steps;
        tot_p1 += p1_bits;
        tot_p2 += p2_bits;
        tot_fse += fse_bits;
        tot_ok += ok;
    }

    printf("comp_zstd_optimal_parse_match scale=%lld blocks=%lld block_size=%d chain_depth=%d\n",
           (long long)scale, (long long)total_blocks, BLOCK_SIZE, CHAIN_DEPTH);
    printf("result raw_bytes=%lld seqs=%lld lits=%lld rep_matches=%lld chain_steps=%lld "
           "p1_bits=%lld p2_bits=%lld fse_bits=%lld roundtrip_ok=%lld fnv64=%08llx%08llx\n",
           (long long)(total_blocks * BLOCK_SIZE), (long long)tot_seqs, (long long)tot_lits,
           (long long)tot_rep, (long long)tot_steps, (long long)tot_p1, (long long)tot_p2,
           (long long)tot_fse, (long long)(tot_ok == total_blocks ? 1 : 0),
           (unsigned long long)h.hi, (unsigned long long)h.lo);
    return 0;
}
