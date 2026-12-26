/*
 * Deterministic Compiler Lexer Benchmark (C99):
 * Thompson NFA Construction + Lazy Subset-Construction DFA Execution +
 * Longest-Match (Maximal Munch) Tokenization.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    SIGMA = 16, MAX_NFA = 128, MAX_DFA = 512,
    DFA_HT_SIZE = 1024, DFA_HT_MASK = 1023,
    N_RULES = 12, STREAM_LEN = 32768, BASE_ROUNDS = 48,
    NFA_CLASS = 0, NFA_SPLIT = 1, NFA_ACCEPT = 2
};

enum {
    M_ALL = 65535, M_WS = 3, M_NL = 2, M_ZERO = 4, M_BIN = 12, M_DEC = 28,
    M_HEX = 252, M_EXP = 32, M_B = 64, M_X = 256, M_ID_START = 992,
    M_ID_CONT = 1020, M_DOT = 1024, M_SLASH = 2048, M_STAR = 4096,
    M_QUOTE = 8192, M_BSLASH = 16384, M_OP = 32768, M_PUNCT = 39936,
    M_NOT_NL = 65533, M_NOT_STAR = 61439, M_NOT_STAR_SLASH = 59391,
    M_STR_CHAR = 40957
};

typedef struct {
    int64_t kind[MAX_NFA], mask[MAX_NFA], out1[MAX_NFA], out2[MAX_NFA];
    int64_t n_states, start;
} Nfa;

typedef struct { int64_t s, e; } Frag;

typedef struct {
    int64_t sets[MAX_DFA * 4], trans[MAX_DFA * SIGMA], accept[MAX_DFA];
    int64_t ht[DFA_HT_SIZE], stk[MAX_NFA];
    int64_t n_states, cache_hits, cache_misses, eps_pops;
} LazyDfa;

static inline int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int64_t nfa_add(Nfa *n, int64_t kind, int64_t mask, int64_t o1, int64_t o2) {
    int64_t id = n->n_states;
    n->kind[id] = kind; n->mask[id] = mask; n->out1[id] = o1; n->out2[id] = o2;
    n->n_states = id + 1;
    return id;
}

static Frag th_class(Nfa *n, int64_t mask) {
    int64_t id = nfa_add(n, NFA_CLASS, mask, -1, -1);
    Frag f = { id, id };
    return f;
}

static Frag th_cat(Nfa *n, Frag a, Frag b) {
    n->out1[a.e] = b.s;
    Frag f = { a.s, b.e };
    return f;
}

static Frag th_alt(Nfa *n, Frag a, Frag b) {
    int64_t s = nfa_add(n, NFA_SPLIT, 0, a.s, b.s);
    int64_t e = nfa_add(n, NFA_SPLIT, 0, -1, -1);
    n->out1[a.e] = e; n->out1[b.e] = e;
    Frag f = { s, e };
    return f;
}

static Frag th_star(Nfa *n, Frag a) {
    int64_t e = nfa_add(n, NFA_SPLIT, 0, -1, -1);
    int64_t s = nfa_add(n, NFA_SPLIT, 0, a.s, e);
    n->out1[a.e] = s;
    Frag f = { s, e };
    return f;
}

static Frag th_plus(Nfa *n, Frag a) {
    int64_t e = nfa_add(n, NFA_SPLIT, 0, -1, a.s);
    n->out1[a.e] = e;
    Frag f = { a.s, e };
    return f;
}

static Frag th_opt(Nfa *n, Frag a) {
    int64_t e = nfa_add(n, NFA_SPLIT, 0, -1, -1);
    int64_t s = nfa_add(n, NFA_SPLIT, 0, a.s, e);
    n->out1[a.e] = e;
    Frag f = { s, e };
    return f;
}

static int64_t th_rule(Nfa *n, Frag a, int64_t rule_id) {
    int64_t acc = nfa_add(n, NFA_ACCEPT, rule_id, -1, -1);
    n->out1[a.e] = acc;
    return a.s;
}

static void build_lexer_nfa(Nfa *n) {
    n->n_states = 0; n->start = -1;
    Frag c0 = th_class(n, M_ZERO), cx = th_class(n, M_X);
    Frag f1a = th_cat(n, c0, cx), chx = th_class(n, M_HEX);
    Frag f1b = th_plus(n, chx);
    int64_t r1 = th_rule(n, th_cat(n, f1a, f1b), 1);

    Frag c0b = th_class(n, M_ZERO), cb = th_class(n, M_B);
    Frag f2a = th_cat(n, c0b, cb), cbn = th_class(n, M_BIN);
    Frag f2b = th_plus(n, cbn);
    int64_t r2 = th_rule(n, th_cat(n, f2a, f2b), 2);

    Frag ce = th_class(n, M_EXP), cop = th_class(n, M_OP), fop = th_opt(n, cop);
    Frag fea = th_cat(n, ce, fop), cd1 = th_class(n, M_DEC), feb = th_plus(n, cd1);
    Frag ep = th_opt(n, th_cat(n, fea, feb));
    Frag cd2 = th_class(n, M_DEC), fd2 = th_plus(n, cd2), cdt = th_class(n, M_DOT);
    Frag f3a = th_cat(n, fd2, cdt), cd3 = th_class(n, M_DEC), fd3 = th_plus(n, cd3);
    int64_t r3 = th_rule(n, th_cat(n, th_cat(n, f3a, fd3), ep), 3);

    Frag cd4 = th_class(n, M_DEC);
    int64_t r4 = th_rule(n, th_plus(n, cd4), 4);

    Frag cis = th_class(n, M_ID_START), cic = th_class(n, M_ID_CONT);
    Frag f5b = th_star(n, cic);
    int64_t r5 = th_rule(n, th_cat(n, cis, f5b), 5);

    Frag cs1 = th_class(n, M_SLASH), cs2 = th_class(n, M_SLASH);
    Frag f6a = th_cat(n, cs1, cs2), cnl = th_class(n, M_NOT_NL), f6b = th_star(n, cnl);
    int64_t r6 = th_rule(n, th_cat(n, f6a, f6b), 6);

    Frag cns = th_class(n, M_NOT_STAR), cst1 = th_class(n, M_STAR), fst1 = th_plus(n, cst1);
    Frag cnss = th_class(n, M_NOT_STAR_SLASH), fbc = th_cat(n, fst1, cnss);
    Frag bb = th_star(n, th_alt(n, cns, fbc));
    Frag csl1 = th_class(n, M_SLASH), cst2 = th_class(n, M_STAR);
    Frag f7b = th_cat(n, th_cat(n, csl1, cst2), bb);
    Frag cst3 = th_class(n, M_STAR), fst3 = th_plus(n, cst3);
    Frag f7c = th_cat(n, f7b, fst3), csl2 = th_class(n, M_SLASH);
    int64_t r7 = th_rule(n, th_cat(n, f7c, csl2), 7);

    Frag csc = th_class(n, M_STR_CHAR), cbs = th_class(n, M_BSLASH), cnn = th_class(n, M_NOT_NL);
    Frag sb = th_star(n, th_alt(n, csc, th_cat(n, cbs, cnn)));
    Frag cq1 = th_class(n, M_QUOTE), f8a = th_cat(n, cq1, sb), cq2 = th_class(n, M_QUOTE);
    int64_t r8 = th_rule(n, th_cat(n, f8a, cq2), 8);

    Frag d1 = th_class(n, M_DOT), d2 = th_class(n, M_DOT);
    int64_t r9 = th_rule(n, th_cat(n, d1, d2), 9);

    Frag o1 = th_class(n, M_OP), o2 = th_class(n, M_OP);
    int64_t r10 = th_rule(n, th_cat(n, o1, o2), 10);

    int64_t r11 = th_rule(n, th_class(n, M_PUNCT), 11);

    Frag cw = th_class(n, M_WS);
    int64_t r12 = th_rule(n, th_plus(n, cw), 12);

    int64_t rs[N_RULES] = { r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12 };
    int64_t root = rs[0];
    for (int i = 1; i < N_RULES; i++) root = nfa_add(n, NFA_SPLIT, 0, root, rs[i]);
    n->start = root;
}

static void eps_closure(const Nfa *n, LazyDfa *d, int64_t w[4], int64_t top) {
    while (top > 0) {
        top--;
        int64_t u = d->stk[top];
        d->eps_pops++;
        if (n->kind[u] == NFA_SPLIT) {
            int64_t o1 = n->out1[u];
            if (o1 >= 0) {
                int64_t wi = o1 >> 5, bit = 1LL << (o1 & 31);
                if ((w[wi] & bit) == 0) { w[wi] |= bit; d->stk[top++] = o1; }
            }
            int64_t o2 = n->out2[u];
            if (o2 >= 0) {
                int64_t wi = o2 >> 5, bit = 1LL << (o2 & 31);
                if ((w[wi] & bit) == 0) { w[wi] |= bit; d->stk[top++] = o2; }
            }
        }
    }
}

static int64_t set_best_accept(const Nfa *n, const int64_t w[4]) {
    int64_t best = 0;
    for (int64_t wi = 0; wi < 4; wi++) {
        int64_t word = w[wi];
        if (word == 0) continue;
        for (int64_t b = 0; b < 32; b++) {
            if ((word & (1LL << b)) != 0) {
                int64_t st = (wi << 5) + b;
                if (st < n->n_states && n->kind[st] == NFA_ACCEPT) {
                    int64_t rid = n->mask[st];
                    if (best == 0 || rid < best) best = rid;
                }
            }
        }
    }
    return best;
}

static int64_t dfa_intern(const Nfa *n, LazyDfa *d, const int64_t w[4]) {
    if ((w[0] | w[1] | w[2] | w[3]) == 0) return 0;
    int64_t h = (w[0] * 16777619LL) ^ (w[1] * 33554467LL) ^
                (w[2] * 67108879LL) ^ (w[3] * 134217757LL);
    int64_t slot = ((h ^ (h >> 16)) & DFA_HT_MASK);
    for (int64_t p = 0; p < DFA_HT_SIZE; p++) {
        int64_t idx = (slot + p) & DFA_HT_MASK;
        int64_t cur = d->ht[idx];
        if (cur < 0) {
            int64_t id = d->n_states;
            if (id >= MAX_DFA) return 0;
            d->n_states = id + 1;
            d->sets[id * 4 + 0] = w[0]; d->sets[id * 4 + 1] = w[1];
            d->sets[id * 4 + 2] = w[2]; d->sets[id * 4 + 3] = w[3];
            for (int64_t c = 0; c < SIGMA; c++) d->trans[id * SIGMA + c] = -1;
            d->accept[id] = set_best_accept(n, w);
            d->ht[idx] = id;
            return id;
        }
        if (d->sets[cur * 4 + 0] == w[0] && d->sets[cur * 4 + 1] == w[1] &&
            d->sets[cur * 4 + 2] == w[2] && d->sets[cur * 4 + 3] == w[3]) {
            return cur;
        }
    }
    return 0;
}

static void dfa_reset(const Nfa *n, LazyDfa *d) {
    for (int64_t i = 0; i < DFA_HT_SIZE; i++) d->ht[i] = -1;
    for (int64_t c = 0; c < SIGMA; c++) d->trans[c] = 0;
    d->sets[0] = 0; d->sets[1] = 0; d->sets[2] = 0; d->sets[3] = 0;
    d->accept[0] = 0; d->n_states = 1;
    int64_t w[4] = { 0, 0, 0, 0 };
    w[n->start >> 5] |= (1LL << (n->start & 31));
    d->stk[0] = n->start;
    eps_closure(n, d, w, 1);
    (void)dfa_intern(n, d, w);
}

static int64_t dfa_step_lazy(const Nfa *n, LazyDfa *d, int64_t state, int64_t sym) {
    d->cache_misses++;
    int64_t w[4] = { 0, 0, 0, 0 };
    int64_t top = 0, sbit = 1LL << sym, base = state * 4;
    for (int64_t wi = 0; wi < 4; wi++) {
        int64_t word = d->sets[base + wi];
        if (word == 0) continue;
        for (int64_t b = 0; b < 32; b++) {
            if ((word & (1LL << b)) != 0) {
                int64_t st = (wi << 5) + b;
                if (st < n->n_states && n->kind[st] == NFA_CLASS &&
                    (n->mask[st] & sbit) != 0) {
                    int64_t o1 = n->out1[st];
                    if (o1 >= 0) {
                        int64_t ow = o1 >> 5, ob = 1LL << (o1 & 31);
                        if ((w[ow] & ob) == 0) { w[ow] |= ob; d->stk[top++] = o1; }
                    }
                }
            }
        }
    }
    if (top > 0) eps_closure(n, d, w, top);
    int64_t nxt = dfa_intern(n, d, w);
    d->trans[state * SIGMA + sym] = nxt;
    return nxt;
}

static int64_t gen_stream(int64_t *buf, int64_t len, int64_t seed) {
    int64_t s = seed, pos = 0;
    while (pos < len) {
        s = lcg_next(s);
        int64_t k = (s >> 16) & 15;
        if (k == 0 && pos + 10 < len) {
            buf[pos++] = 2; buf[pos++] = 8;
            s = lcg_next(s);
            int64_t n = (s >> 16) & 7;
            for (int64_t i = 0; i < n && pos < len; i++) {
                s = lcg_next(s); buf[pos++] = 2 + (((s >> 16) & 255) % 6);
            }
        } else if (k == 1 && pos + 8 < len) {
            buf[pos++] = 2; buf[pos++] = 6;
            s = lcg_next(s);
            int64_t n = 1 + ((s >> 16) & 5);
            for (int64_t i = 0; i < n && pos < len; i++) {
                s = lcg_next(s); buf[pos++] = 2 + ((s >> 16) & 1);
            }
        } else if (k == 2 && pos + 14 < len) {
            s = lcg_next(s);
            int64_t n1 = 1 + ((s >> 16) & 3);
            for (int64_t i = 0; i < n1 && pos < len; i++) {
                s = lcg_next(s); buf[pos++] = 2 + (((s >> 16) & 255) % 3);
            }
            buf[pos++] = 10;
            s = lcg_next(s);
            int64_t n2 = 1 + ((s >> 16) & 3);
            for (int64_t i = 0; i < n2 && pos < len; i++) {
                s = lcg_next(s); buf[pos++] = 2 + (((s >> 16) & 255) % 3);
            }
            s = lcg_next(s);
            int64_t ef = (s >> 16) & 15;
            if ((ef & 3) != 0 && pos + 4 < len) {
                buf[pos++] = 5;
                if ((ef & 4) != 0) buf[pos++] = 15;
                if ((ef & 8) != 0) {
                    buf[pos++] = 2 + (((s >> 20) & 255) % 3);
                    buf[pos++] = 2 + (((s >> 24) & 255) % 3);
                }
            }
        } else if (k >= 3 && k <= 5) {
            s = lcg_next(s);
            buf[pos++] = 5 + (((s >> 16) & 255) % 5);
            int64_t n = (s >> 20) & 7;
            for (int64_t i = 0; i < n && pos < len; i++) {
                s = lcg_next(s); buf[pos++] = 2 + ((s >> 16) & 7);
            }
        } else if (k == 6 && pos + 12 < len) {
            buf[pos++] = 11; buf[pos++] = 11;
            s = lcg_next(s);
            int64_t n = 2 + ((s >> 16) & 7);
            for (int64_t i = 0; i < n && pos < len; i++) {
                s = lcg_next(s);
                int64_t c = (s >> 16) & 15;
                buf[pos++] = (c == 1) ? 0 : c;
            }
            if (pos < len) buf[pos++] = 1;
        } else if (k == 7 && pos + 14 < len) {
            buf[pos++] = 11; buf[pos++] = 12;
            s = lcg_next(s);
            int64_t n = 2 + ((s >> 16) & 7);
            for (int64_t i = 0; i < n && pos < len; i++) {
                s = lcg_next(s);
                int64_t r = (s >> 16) & 15;
                buf[pos++] = ((r & 3) == 0) ? 12 : (5 + (r % 5));
            }
            if (((s >> 20) & 3) != 0 && pos + 2 < len) {
                buf[pos++] = 12; buf[pos++] = 11;
            }
        } else if (k == 8 && pos + 14 < len) {
            buf[pos++] = 13;
            s = lcg_next(s);
            int64_t n = 1 + ((s >> 16) & 5);
            for (int64_t i = 0; i < n && pos + 2 < len; i++) {
                s = lcg_next(s);
                int64_t r = (s >> 16) & 15;
                if ((r & 3) == 0) { buf[pos++] = 14; buf[pos++] = 13; }
                else { buf[pos++] = 5 + (r % 5); }
            }
            if (((s >> 20) & 3) != 0 && pos < len) buf[pos++] = 13;
            else if (pos < len) buf[pos++] = 1;
        } else if (k == 9 && pos + 2 < len) {
            s = lcg_next(s);
            int64_t sym = (((s >> 16) & 1) == 0) ? 10 : 15;
            buf[pos++] = sym; buf[pos++] = sym;
        } else if (k == 10 || k == 11) {
            s = lcg_next(s);
            int64_t n = 1 + ((s >> 16) & 5);
            for (int64_t i = 0; i < n && pos < len; i++) {
                s = lcg_next(s); buf[pos++] = 2 + (((s >> 16) & 255) % 3);
            }
        } else {
            s = lcg_next(s);
            int64_t r = (s >> 16) & 15;
            buf[pos++] = (r & 1);
            if (pos < len && (r & 2) != 0) {
                int64_t p = (r >> 2) & 3;
                buf[pos++] = (p == 0) ? 10 : (p == 1) ? 11 : (p == 2) ? 12 : 15;
            }
        }
        if (pos < len) {
            s = lcg_next(s);
            int64_t r = (s >> 16) & 3;
            if (r != 0) buf[pos++] = (r & 1);
        }
    }
    return s;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    const char *p = argv[1];
    if (!p || !*p) return 1;
    int64_t a = 0;
    for (; *p; p++) {
        int c = (unsigned char)*p - 48;
        if (c < 0 || c > 9 || a > 1000000) return 1;
        a = a * 10 + c;
    }
    return (a > 0 && a <= 1000000) ? (int)a : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int64_t rounds = (int64_t)BASE_ROUNDS * scale;
    Nfa *nfa = (Nfa *)calloc(1, sizeof(Nfa));
    LazyDfa *dfa = (LazyDfa *)calloc(1, sizeof(LazyDfa));
    int64_t *stream = (int64_t *)calloc(STREAM_LEN, sizeof(int64_t));
    if (!nfa || !dfa || !stream) return 1;

    build_lexer_nfa(nfa);
    uint64_t dfa_h = 14695981039346656037ULL, tok_h = 14695981039346656037ULL;
    for (int64_t i = 0; i < nfa->n_states; i++) {
        dfa_h = fnv64_i64(dfa_h, nfa->kind[i]);
        dfa_h = fnv64_i64(dfa_h, nfa->mask[i]);
        dfa_h = fnv64_i64(dfa_h, nfa->out1[i]);
        dfa_h = fnv64_i64(dfa_h, nfa->out2[i]);
    }

    int64_t tot_tokens = 0, tot_matched = 0, tot_rollbacks = 0, tot_errors = 0;
    int64_t tot_dfa_states = 0, tot_resets = 0;
    int64_t rule_cnt[N_RULES + 1];
    for (int i = 0; i <= N_RULES; i++) rule_cnt[i] = 0;

    int64_t seed = 91192026LL;
    for (int64_t r = 0; r < rounds; r++) {
        if ((r & 1) == 0) { dfa_reset(nfa, dfa); tot_resets++; }
        seed = gen_stream(stream, STREAM_LEN, seed);
        int64_t pos = 0;
        while (pos < STREAM_LEN) {
            int64_t st = 1, cur = pos, last_rule = 0, last_pos = pos;
            while (cur < STREAM_LEN) {
                int64_t sym = stream[cur];
                int64_t nxt = dfa->trans[st * SIGMA + sym];
                if (nxt < 0) nxt = dfa_step_lazy(nfa, dfa, st, sym);
                else dfa->cache_hits++;
                if (nxt == 0) break;
                st = nxt; cur++;
                int64_t acc = dfa->accept[st];
                if (acc != 0) { last_rule = acc; last_pos = cur; }
            }
            if (last_rule != 0) {
                int64_t tlen = last_pos - pos;
                tot_tokens++; tot_matched += tlen; tot_rollbacks += (cur - last_pos);
                rule_cnt[last_rule]++;
                tok_h = fnv64_i64(tok_h, (last_rule << 20) | (tlen << 8) | (pos & 255));
                pos = last_pos;
            } else {
                tot_errors++;
                tok_h = fnv64_i64(tok_h, (15LL << 20) | stream[pos]);
                pos++;
            }
        }
        tot_dfa_states += dfa->n_states;
        dfa_h = fnv64_i64(dfa_h, dfa->n_states);
    }

    for (int i = 1; i <= N_RULES; i++) dfa_h = fnv64_i64(dfa_h, rule_cnt[i]);

    printf("compiler_thompson_dfa_exec scale=%d rounds=%lld stream_len=%d"
           " nfa_states=%lld rules=%d sigma=%d\n",
           scale, (long long)rounds, STREAM_LEN, (long long)nfa->n_states, N_RULES, SIGMA);
    printf("dfa resets=%lld sum_states=%lld hits=%lld misses=%lld eps_pops=%lld\n",
           (long long)tot_resets, (long long)tot_dfa_states, (long long)dfa->cache_hits,
           (long long)dfa->cache_misses, (long long)dfa->eps_pops);
    printf("lex tokens=%lld matched=%lld rollbacks=%lld errors=%lld num=%lld id=%lld cmt=%lld str=%lld\n",
           (long long)tot_tokens, (long long)tot_matched, (long long)tot_rollbacks,
           (long long)tot_errors,
           (long long)(rule_cnt[1] + rule_cnt[2] + rule_cnt[3] + rule_cnt[4]),
           (long long)rule_cnt[5],
           (long long)(rule_cnt[6] + rule_cnt[7]),
           (long long)rule_cnt[8]);
    printf("result dfa_fnv64=%016llx tok_fnv64=%016llx\n",
           (unsigned long long)dfa_h, (unsigned long long)tok_h);
    free(nfa); free(dfa); free(stream);
    return 0;
}
