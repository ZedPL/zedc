/*
 * Regex Parser -> Thompson NFA -> Subset Construction DFA -> Hopcroft DFA Minimization
 * + Multi-Pattern Corpus Matching Benchmark (C99 Reference).
 *
 * Bit-exact deterministic counterpart to `sys_regex_thompson_dfa_min.zed`.
 * Fixed PRNG seed, zero UB, `-std=c99 -O3 -Wall -Wextra -Werror` clean.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_ROUNDS = 384,
    PATTERNS_PER_ROUND = 8,
    BANKS_PER_ROUND = 2,
    PATS_PER_BANK = 4,
    CORPUS_LEN = 4096,
    EQUIV_SAMPLES = 32,
    MAX_MATCH_WINDOW = 64,
    ALPHA = 16,
    ALPHA_MASK = 65535,

    MAX_PAT_LEN = 96,
    MAX_AST = 256,
    MAX_NFA = 128,
    NFA_WORDS = 4,
    MAX_DFA = 512,
    HT_SIZE = 1024,
    HT_MASK = 1023,
    MAX_TAGS = 8,

    AST_CHAR = 1,
    AST_CONCAT = 2,
    AST_ALT = 3,
    AST_STAR = 4,
    AST_PLUS = 5,
    AST_OPT = 6,
    AST_EPS = 7,

    NFA_EPS = 0,
    NFA_CHAR = 1,
    NFA_SPLIT = 2,
    NFA_ACCEPT = 3
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static Fnv64 fnv64_init(void) {
    Fnv64 h;
    h.hi = 3421674724u;
    h.lo = 2216829733u;
    return h;
}

static Fnv64 fnv64_u32(Fnv64 h, uint32_t v) {
    int k;
    for (k = 0; k < 4; k++) {
        uint64_t xlo = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t tlo = xlo * 435ull;
        uint64_t nhi = ((uint64_t)h.hi * 435ull + xlo * 256ull + (tlo >> 32)) & 0xFFFFFFFFull;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(tlo & 0xFFFFFFFFull);
    }
    return h;
}

static uint32_t xorshift32(uint32_t s) {
    uint32_t x = (s == 0u) ? 2463534242u : s;
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return x;
}

static int sym_to_ascii(int sym) {
    int s = sym & 15;
    if (s < 12) {
        return 97 + s; /* 'a'..'l' */
    }
    return 48 + (s - 12); /* '0'..'3' */
}

static int ascii_to_sym(int ch) {
    if (ch >= 97 && ch <= 108) {
        return ch - 97;
    }
    if (ch >= 48 && ch <= 51) {
        return 12 + (ch - 48);
    }
    return -1;
}

static int push_ch(int *buf, int len, int ch) {
    if (len < MAX_PAT_LEN) {
        buf[len] = ch;
        return len + 1;
    }
    return len;
}

static int push_sym(int *buf, int len, int sym) {
    return push_ch(buf, len, sym_to_ascii(sym));
}

/* Procedurally generate 8 distinct, syntactically rich regex archetypes per round. */
static int gen_pattern(int *buf, int arch, uint32_t seed) {
    uint32_t s1 = xorshift32(seed);
    uint32_t s2 = xorshift32(s1);
    uint32_t s3 = xorshift32(s2);
    int a = (int)(s1 & 7u);
    int b = (int)((s1 >> 3) & 7u);
    int c = (int)(4u + ((s2) & 7u));
    int d = (int)(12u + ((s2 >> 4) & 3u));
    int e = (int)((s3) & 11u);
    int n = 0;

    if (b == a) {
        b = (a + 1) & 7;
    }
    if (c == b) {
        c = 4 + ((c - 3) & 7);
    }

    if (arch == 0) {
        /* Redundant alternation + Kleene star: (ab|ab)+[lo-hi]?d */
        int lo = (a < b) ? a : b;
        int hi = (a < b) ? b : a;
        n = push_ch(buf, n, 40); /* '(' */
        n = push_sym(buf, n, a);
        n = push_sym(buf, n, b);
        n = push_ch(buf, n, 124); /* '|' */
        n = push_sym(buf, n, a);
        n = push_sym(buf, n, b);
        n = push_ch(buf, n, 41); /* ')' */
        n = push_ch(buf, n, 43); /* '+' */
        n = push_ch(buf, n, 91); /* '[' */
        n = push_sym(buf, n, lo);
        n = push_ch(buf, n, 45); /* '-' */
        n = push_sym(buf, n, hi);
        n = push_ch(buf, n, 93); /* ']' */
        n = push_ch(buf, n, 63); /* '?' */
        n = push_sym(buf, n, d);
    } else if (arch == 1) {
        /* Classic NFA-to-DFA state explosion & minimization: (a|b)*a(a|b)(a|c) */
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, a);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, b);
        n = push_ch(buf, n, 41);
        n = push_ch(buf, n, 42); /* '*' */
        n = push_sym(buf, n, a);
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, a);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, b);
        n = push_ch(buf, n, 41);
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, a);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, c);
        n = push_ch(buf, n, 41);
    } else if (arch == 2) {
        /* Overlapping char classes + redundant branch: ([lo-hi]+d|(lo|lo+1|lo+2)+d)e? */
        int lo = (a < 8) ? a : 4;
        int hi = lo + 3;
        n = push_ch(buf, n, 40);
        n = push_ch(buf, n, 91);
        n = push_sym(buf, n, lo);
        n = push_ch(buf, n, 45);
        n = push_sym(buf, n, hi);
        n = push_ch(buf, n, 93);
        n = push_ch(buf, n, 43);
        n = push_sym(buf, n, d);
        n = push_ch(buf, n, 124);
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, lo);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, lo + 1);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, lo + 2);
        n = push_ch(buf, n, 41);
        n = push_ch(buf, n, 43);
        n = push_sym(buf, n, d);
        n = push_ch(buf, n, 41);
        n = push_sym(buf, n, e);
        n = push_ch(buf, n, 63);
    } else if (arch == 3) {
        /* Negated class + wildcard + quantifier: [^lo-hi]c+.d */
        int lo = (a < 9) ? a : 5;
        int hi = lo + 2;
        n = push_ch(buf, n, 91);
        n = push_ch(buf, n, 94); /* '^' */
        n = push_sym(buf, n, lo);
        n = push_ch(buf, n, 45);
        n = push_sym(buf, n, hi);
        n = push_ch(buf, n, 93);
        n = push_sym(buf, n, c);
        n = push_ch(buf, n, 43);
        n = push_ch(buf, n, 46); /* '.' */
        n = push_sym(buf, n, d);
    } else if (arch == 4) {
        /* Identifier-like token with redundant prefix: (a|b)[0-3]+(c|e)* */
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, a);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, b);
        n = push_ch(buf, n, 41);
        n = push_ch(buf, n, 91);
        n = push_sym(buf, n, 12);
        n = push_ch(buf, n, 45);
        n = push_sym(buf, n, 15);
        n = push_ch(buf, n, 93);
        n = push_ch(buf, n, 43);
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, c);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, e);
        n = push_ch(buf, n, 41);
        n = push_ch(buf, n, 42);
    } else if (arch == 5) {
        /* Nested equivalent suffixes: (ac|bc)(d|e)+|(a|b)c[de]+ */
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, a);
        n = push_sym(buf, n, c);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, b);
        n = push_sym(buf, n, c);
        n = push_ch(buf, n, 41);
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, d);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, e);
        n = push_ch(buf, n, 41);
        n = push_ch(buf, n, 43);
        n = push_ch(buf, n, 124);
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, a);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, b);
        n = push_ch(buf, n, 41);
        n = push_sym(buf, n, c);
        n = push_ch(buf, n, 91);
        n = push_sym(buf, n, d);
        n = push_sym(buf, n, e);
        n = push_ch(buf, n, 93);
        n = push_ch(buf, n, 43);
    } else if (arch == 6) {
        /* Optional chain + loop: a?b*(c|d)(e|a)*b */
        n = push_sym(buf, n, a);
        n = push_ch(buf, n, 63);
        n = push_sym(buf, n, b);
        n = push_ch(buf, n, 42);
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, c);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, d);
        n = push_ch(buf, n, 41);
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, e);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, a);
        n = push_ch(buf, n, 41);
        n = push_ch(buf, n, 42);
        n = push_sym(buf, n, b);
    } else {
        /* Multi-branch keyword/motif: (ab|cd)(e?d|a+b) */
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, a);
        n = push_sym(buf, n, b);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, c);
        n = push_sym(buf, n, d);
        n = push_ch(buf, n, 41);
        n = push_ch(buf, n, 40);
        n = push_sym(buf, n, e);
        n = push_ch(buf, n, 63);
        n = push_sym(buf, n, d);
        n = push_ch(buf, n, 124);
        n = push_sym(buf, n, a);
        n = push_ch(buf, n, 43);
        n = push_sym(buf, n, b);
        n = push_ch(buf, n, 41);
    }
    return n;
}

/* =========================================================================
 * Stage 1: Recursive-Descent Regex Parser -> Flat AST
 * ========================================================================= */

typedef struct {
    int kind[MAX_AST];
    int a[MAX_AST];
    int b[MAX_AST];
    int n;
    int pos;
    const int *pat;
    int len;
} Parser;

static int ast_add(Parser *p, int k, int a, int b) {
    int id = p->n;
    if (id < MAX_AST) {
        p->kind[id] = k;
        p->a[id] = a;
        p->b[id] = b;
        p->n = id + 1;
        return id;
    }
    return MAX_AST - 1;
}

static int parse_expr(Parser *p);

static int parse_class(Parser *p) {
    int neg = 0;
    int mask = 0;
    p->pos++; /* skip '[' */
    if (p->pos < p->len && p->pat[p->pos] == 94) {
        neg = 1;
        p->pos++;
    }
    while (p->pos < p->len && p->pat[p->pos] != 93) {
        int s1 = ascii_to_sym(p->pat[p->pos]);
        p->pos++;
        if (s1 >= 0) {
            if (p->pos + 1 < p->len && p->pat[p->pos] == 45 && p->pat[p->pos + 1] != 93) {
                int s2 = ascii_to_sym(p->pat[p->pos + 1]);
                p->pos += 2;
                if (s2 >= s1) {
                    int s;
                    for (s = s1; s <= s2; s++) {
                        mask |= (1 << s);
                    }
                } else if (s2 >= 0) {
                    int s;
                    for (s = s2; s <= s1; s++) {
                        mask |= (1 << s);
                    }
                }
            } else {
                mask |= (1 << s1);
            }
        }
    }
    if (p->pos < p->len && p->pat[p->pos] == 93) {
        p->pos++;
    }
    if (neg) {
        mask = ALPHA_MASK ^ mask;
    }
    return ast_add(p, AST_CHAR, mask, 0);
}

static int parse_atom(Parser *p) {
    int ch = p->pat[p->pos];
    if (ch == 40) { /* '(' */
        int inner;
        p->pos++;
        inner = parse_expr(p);
        if (p->pos < p->len && p->pat[p->pos] == 41) {
            p->pos++;
        }
        return inner;
    }
    if (ch == 91) { /* '[' */
        return parse_class(p);
    }
    if (ch == 46) { /* '.' */
        p->pos++;
        return ast_add(p, AST_CHAR, ALPHA_MASK, 0);
    }
    p->pos++;
    {
        int sym = ascii_to_sym(ch);
        int mask = (sym >= 0) ? (1 << sym) : 0;
        return ast_add(p, AST_CHAR, mask, 0);
    }
}

static int parse_factor(Parser *p) {
    int node = parse_atom(p);
    while (p->pos < p->len) {
        int ch = p->pat[p->pos];
        if (ch == 42) { /* '*' */
            p->pos++;
            node = ast_add(p, AST_STAR, node, 0);
        } else if (ch == 43) { /* '+' */
            p->pos++;
            node = ast_add(p, AST_PLUS, node, 0);
        } else if (ch == 63) { /* '?' */
            p->pos++;
            node = ast_add(p, AST_OPT, node, 0);
        } else {
            break;
        }
    }
    return node;
}

static int parse_term(Parser *p) {
    int has_node = 0;
    int node = 0;
    while (p->pos < p->len) {
        int ch = p->pat[p->pos];
        if (ch == 41 || ch == 124) { /* ')' or '|' */
            break;
        }
        {
            int rhs = parse_factor(p);
            if (!has_node) {
                node = rhs;
                has_node = 1;
            } else {
                node = ast_add(p, AST_CONCAT, node, rhs);
            }
        }
    }
    if (!has_node) {
        return ast_add(p, AST_EPS, 0, 0);
    }
    return node;
}

static int parse_expr(Parser *p) {
    int node = parse_term(p);
    while (p->pos < p->len && p->pat[p->pos] == 124) {
        int rhs;
        p->pos++;
        rhs = parse_term(p);
        node = ast_add(p, AST_ALT, node, rhs);
    }
    return node;
}

/* =========================================================================
 * Stage 2: Thompson's Construction (AST -> NFA)
 * ========================================================================= */

typedef struct {
    int kind[MAX_NFA];
    int mask[MAX_NFA];
    int out1[MAX_NFA];
    int out2[MAX_NFA];
    int n;
} Nfa;

typedef struct {
    int start;
    int end;
} Frag;

static int nfa_add(Nfa *nfa, int k, int m, int o1, int o2) {
    int id = nfa->n;
    if (id < MAX_NFA) {
        nfa->kind[id] = k;
        nfa->mask[id] = m;
        nfa->out1[id] = o1;
        nfa->out2[id] = o2;
        nfa->n = id + 1;
        return id;
    }
    return MAX_NFA - 1;
}

static Frag build_thompson(const Parser *p, Nfa *nfa, int node) {
    int k = p->kind[node];
    Frag f;
    if (k == AST_EPS) {
        int s = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        f.start = s;
        f.end = s;
        return f;
    }
    if (k == AST_CHAR) {
        int s = nfa_add(nfa, NFA_CHAR, p->a[node], -1, -1);
        f.start = s;
        f.end = s;
        return f;
    }
    if (k == AST_CONCAT) {
        Frag l = build_thompson(p, nfa, p->a[node]);
        Frag r = build_thompson(p, nfa, p->b[node]);
        nfa->out1[l.end] = r.start;
        f.start = l.start;
        f.end = r.end;
        return f;
    }
    if (k == AST_ALT) {
        Frag l = build_thompson(p, nfa, p->a[node]);
        Frag r = build_thompson(p, nfa, p->b[node]);
        int s = nfa_add(nfa, NFA_SPLIT, 0, l.start, r.start);
        int e = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        nfa->out1[l.end] = e;
        nfa->out1[r.end] = e;
        f.start = s;
        f.end = e;
        return f;
    }
    if (k == AST_STAR) {
        Frag c = build_thompson(p, nfa, p->a[node]);
        int e = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        int s = nfa_add(nfa, NFA_SPLIT, 0, c.start, e);
        nfa->out1[c.end] = s;
        f.start = s;
        f.end = e;
        return f;
    }
    if (k == AST_PLUS) {
        Frag c = build_thompson(p, nfa, p->a[node]);
        int e = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        int sp = nfa_add(nfa, NFA_SPLIT, 0, c.start, e);
        nfa->out1[c.end] = sp;
        f.start = c.start;
        f.end = e;
        return f;
    }
    /* AST_OPT */
    {
        Frag c = build_thompson(p, nfa, p->a[node]);
        int e = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        int s = nfa_add(nfa, NFA_SPLIT, 0, c.start, e);
        nfa->out1[c.end] = e;
        f.start = s;
        f.end = e;
        return f;
    }
}

/* =========================================================================
 * Stage 3: Subset Construction (Powerset NFA -> DFA)
 * ========================================================================= */

typedef struct {
    uint32_t w0;
    uint32_t w1;
    uint32_t w2;
    uint32_t w3;
} BitSet128;

static int bs_get(BitSet128 bs, int idx) {
    int w = idx >> 5;
    uint32_t b = 1u << (idx & 31);
    if (w == 0) {
        return (bs.w0 & b) != 0u;
    }
    if (w == 1) {
        return (bs.w1 & b) != 0u;
    }
    if (w == 2) {
        return (bs.w2 & b) != 0u;
    }
    return (bs.w3 & b) != 0u;
}

static BitSet128 bs_set(BitSet128 bs, int idx) {
    int w = idx >> 5;
    uint32_t b = 1u << (idx & 31);
    if (w == 0) {
        bs.w0 |= b;
    } else if (w == 1) {
        bs.w1 |= b;
    } else if (w == 2) {
        bs.w2 |= b;
    } else {
        bs.w3 |= b;
    }
    return bs;
}

static uint32_t bs_hash(BitSet128 bs) {
    uint64_t h1 = (uint64_t)(bs.w0 ^ (bs.w0 >> 11) ^ ((bs.w1 & 65535u) << 7));
    uint64_t h2 = (uint64_t)(bs.w1 >> 9) ^ ((uint64_t)bs.w2 * 131ull) ^ ((uint64_t)bs.w3 * 257ull);
    return (uint32_t)((h1 ^ h2) & (uint64_t)HT_MASK);
}

static BitSet128 eps_closure(const Nfa *nfa, BitSet128 seed, int *stk) {
    BitSet128 bs = seed;
    int sp = 0;
    int s;
    for (s = 0; s < nfa->n; s++) {
        if (bs_get(bs, s)) {
            stk[sp++] = s;
        }
    }
    while (sp > 0) {
        int u = stk[--sp];
        int k = nfa->kind[u];
        if (k == NFA_EPS) {
            int v = nfa->out1[u];
            if (v >= 0 && !bs_get(bs, v)) {
                bs = bs_set(bs, v);
                stk[sp++] = v;
            }
        } else if (k == NFA_SPLIT) {
            int v1 = nfa->out1[u];
            int v2 = nfa->out2[u];
            if (v1 >= 0 && !bs_get(bs, v1)) {
                bs = bs_set(bs, v1);
                stk[sp++] = v1;
            }
            if (v2 >= 0 && !bs_get(bs, v2)) {
                bs = bs_set(bs, v2);
                stk[sp++] = v2;
            }
        }
    }
    return bs;
}

static int compute_acc_tag(const Nfa *nfa, BitSet128 bs) {
    int best = 0;
    int s;
    for (s = 0; s < nfa->n; s++) {
        if (bs_get(bs, s) && nfa->kind[s] == NFA_ACCEPT) {
            int t = nfa->mask[s];
            if (t > 0 && (best == 0 || t < best)) {
                best = t;
            }
        }
    }
    return best;
}

typedef struct {
    int n;
    int dead;
    int trans[MAX_DFA * ALPHA];
    int acc[MAX_DFA];
} Dfa;

typedef struct {
    uint32_t sets[MAX_DFA * NFA_WORDS];
    int ht[HT_SIZE];
    int stk[MAX_NFA];
    /* Hopcroft workspace */
    int inv_head[MAX_DFA * ALPHA];
    int inv_next[MAX_DFA * ALPHA];
    int elems[MAX_DFA];
    int pos_of[MAX_DFA];
    int blk_of[MAX_DFA];
    int blk_start[MAX_DFA];
    int blk_size[MAX_DFA];
    int wl[MAX_DFA];
    int in_wl[MAX_DFA];
    int splitter[MAX_DFA];
    int touched[MAX_DFA];
    int hit_cnt[MAX_DFA];
    int remap[MAX_DFA];
    int bfs_q[MAX_DFA];
} Workspace;

static int dfa_find_or_add(Dfa *dfa, Workspace *ws, const Nfa *nfa, BitSet128 bs) {
    uint32_t slot = bs_hash(bs);
    int probe;
    for (probe = 0; probe < HT_SIZE; probe++) {
        int id = ws->ht[slot];
        if (id == -1) {
            int nid = dfa->n;
            if (nid >= MAX_DFA) {
                return 0;
            }
            ws->sets[nid * 4 + 0] = bs.w0;
            ws->sets[nid * 4 + 1] = bs.w1;
            ws->sets[nid * 4 + 2] = bs.w2;
            ws->sets[nid * 4 + 3] = bs.w3;
            dfa->acc[nid] = compute_acc_tag(nfa, bs);
            ws->ht[slot] = nid;
            dfa->n = nid + 1;
            return nid;
        }
        if (ws->sets[id * 4 + 0] == bs.w0 && ws->sets[id * 4 + 1] == bs.w1 &&
            ws->sets[id * 4 + 2] == bs.w2 && ws->sets[id * 4 + 3] == bs.w3) {
            return id;
        }
        slot = (slot + 1u) & (uint32_t)HT_MASK;
    }
    return 0;
}

static void subset_construct(const Nfa *nfa, int start_state, Dfa *dfa, Workspace *ws) {
    int i;
    int qh = 0;
    BitSet128 init = {0u, 0u, 0u, 0u};
    for (i = 0; i < HT_SIZE; i++) {
        ws->ht[i] = -1;
    }
    dfa->n = 0;
    dfa->dead = -1;
    init = bs_set(init, start_state);
    init = eps_closure(nfa, init, ws->stk);
    (void)dfa_find_or_add(dfa, ws, nfa, init);

    while (qh < dfa->n) {
        BitSet128 cur;
        int c;
        cur.w0 = ws->sets[qh * 4 + 0];
        cur.w1 = ws->sets[qh * 4 + 1];
        cur.w2 = ws->sets[qh * 4 + 2];
        cur.w3 = ws->sets[qh * 4 + 3];
        for (c = 0; c < ALPHA; c++) {
            BitSet128 mv = {0u, 0u, 0u, 0u};
            int s;
            int bit_c = 1 << c;
            for (s = 0; s < nfa->n; s++) {
                if (bs_get(cur, s) && nfa->kind[s] == NFA_CHAR && (nfa->mask[s] & bit_c) != 0) {
                    int dst = nfa->out1[s];
                    if (dst >= 0) {
                        mv = bs_set(mv, dst);
                    }
                }
            }
            {
                BitSet128 cl = eps_closure(nfa, mv, ws->stk);
                int nid = dfa_find_or_add(dfa, ws, nfa, cl);
                dfa->trans[qh * ALPHA + c] = nid;
            }
        }
        qh++;
    }
}

/* =========================================================================
 * Stage 4: Hopcroft DFA Minimization + Canonical BFS Remapping
 * ========================================================================= */

static int find_dead_state(const Dfa *dfa) {
    int d;
    for (d = 0; d < dfa->n; d++) {
        if (dfa->acc[d] == 0) {
            int c;
            int all_self = 1;
            for (c = 0; c < ALPHA; c++) {
                if (dfa->trans[d * ALPHA + c] != d) {
                    all_self = 0;
                    break;
                }
            }
            if (all_self) {
                return d;
            }
        }
    }
    return -1;
}

static void hopcroft_minimize(const Dfa *dfa, Dfa *min_dfa, Workspace *ws) {
    int n = dfa->n;
    int i, c, t;
    int num_blks = 0;
    int wl_sp = 0;
    int fill = 0;

    /* 1. Build inverse transition lists */
    for (i = 0; i < n * ALPHA; i++) {
        ws->inv_head[i] = -1;
    }
    for (i = 0; i < n * ALPHA; i++) {
        int dst = dfa->trans[i];
        int sym = i & (ALPHA - 1);
        int bucket = dst * ALPHA + sym;
        ws->inv_next[i] = ws->inv_head[bucket];
        ws->inv_head[bucket] = i;
    }

    /* 2. Initial partition grouped by accepting tag 0..MAX_TAGS */
    for (i = 0; i < n; i++) {
        ws->hit_cnt[i] = 0;
        ws->in_wl[i] = 0;
    }
    for (t = 0; t <= MAX_TAGS; t++) {
        int start = fill;
        for (i = 0; i < n; i++) {
            if (dfa->acc[i] == t) {
                ws->elems[fill] = i;
                ws->pos_of[i] = fill;
                ws->blk_of[i] = num_blks;
                fill++;
            }
        }
        if (fill > start) {
            ws->blk_start[num_blks] = start;
            ws->blk_size[num_blks] = fill - start;
            ws->wl[wl_sp++] = num_blks;
            ws->in_wl[num_blks] = 1;
            num_blks++;
        }
    }

    /* 3. Hopcroft refinement loop */
    while (wl_sp > 0) {
        int a_blk = ws->wl[--wl_sp];
        int a_start = ws->blk_start[a_blk];
        int a_sz = ws->blk_size[a_blk];
        int k;
        ws->in_wl[a_blk] = 0;
        for (k = 0; k < a_sz; k++) {
            ws->splitter[k] = ws->elems[a_start + k];
        }
        for (c = 0; c < ALPHA; c++) {
            int ntouched = 0;
            int ti;
            for (k = 0; k < a_sz; k++) {
                int dst = ws->splitter[k];
                int e = ws->inv_head[dst * ALPHA + c];
                while (e != -1) {
                    int x = e >> 4;
                    int b = ws->blk_of[x];
                    int hc = ws->hit_cnt[b];
                    if (hc == 0) {
                        ws->touched[ntouched++] = b;
                    }
                    {
                        int px = ws->pos_of[x];
                        int swap_pos = ws->blk_start[b] + hc;
                        int y = ws->elems[swap_pos];
                        ws->elems[px] = y;
                        ws->pos_of[y] = px;
                        ws->elems[swap_pos] = x;
                        ws->pos_of[x] = swap_pos;
                    }
                    ws->hit_cnt[b] = hc + 1;
                    e = ws->inv_next[e];
                }
            }
            for (ti = 0; ti < ntouched; ti++) {
                int b = ws->touched[ti];
                int hc = ws->hit_cnt[b];
                int bsz = ws->blk_size[b];
                ws->hit_cnt[b] = 0;
                if (hc > 0 && hc < bsz) {
                    int nb = num_blks++;
                    int b_st = ws->blk_start[b];
                    int nb_st, nb_sz, idx;
                    if (hc <= bsz - hc) {
                        nb_st = b_st;
                        nb_sz = hc;
                        ws->blk_start[b] = b_st + hc;
                        ws->blk_size[b] = bsz - hc;
                    } else {
                        nb_st = b_st + hc;
                        nb_sz = bsz - hc;
                        ws->blk_size[b] = hc;
                    }
                    ws->blk_start[nb] = nb_st;
                    ws->blk_size[nb] = nb_sz;
                    for (idx = nb_st; idx < nb_st + nb_sz; idx++) {
                        ws->blk_of[ws->elems[idx]] = nb;
                    }
                    ws->wl[wl_sp++] = nb;
                    ws->in_wl[nb] = 1;
                }
            }
        }
    }

    /* 4. Canonical BFS remapping from start block */
    for (i = 0; i < num_blks; i++) {
        ws->remap[i] = -1;
    }
    {
        int start_b = ws->blk_of[0];
        int qh = 0;
        int min_n = 1;
        ws->remap[start_b] = 0;
        ws->bfs_q[0] = start_b;
        while (qh < min_n) {
            int cb = ws->bfs_q[qh];
            int rep = ws->elems[ws->blk_start[cb]];
            min_dfa->acc[qh] = dfa->acc[rep];
            for (c = 0; c < ALPHA; c++) {
                int tb = ws->blk_of[dfa->trans[rep * ALPHA + c]];
                int nid = ws->remap[tb];
                if (nid == -1) {
                    nid = min_n;
                    ws->remap[tb] = nid;
                    ws->bfs_q[min_n] = tb;
                    min_n++;
                }
                min_dfa->trans[qh * ALPHA + c] = nid;
            }
            qh++;
        }
        min_dfa->n = min_n;
        min_dfa->dead = find_dead_state(min_dfa);
    }
}

static Fnv64 hash_dfa(Fnv64 h, const Dfa *dfa) {
    int d, c;
    h = fnv64_u32(h, (uint32_t)dfa->n);
    for (d = 0; d < dfa->n; d++) {
        h = fnv64_u32(h, (uint32_t)dfa->acc[d]);
        for (c = 0; c < ALPHA; c++) {
            h = fnv64_u32(h, (uint32_t)dfa->trans[d * ALPHA + c]);
        }
    }
    return h;
}

static int run_dfa_full(const Dfa *dfa, const int *buf, int len) {
    int st = 0;
    int i;
    for (i = 0; i < len; i++) {
        st = dfa->trans[st * ALPHA + buf[i]];
    }
    return dfa->acc[st];
}

typedef struct {
    int64_t ast_nodes;
    int64_t nfa_states;
    int64_t dfa_states;
    int64_t min_states;
    int64_t equiv_ok;
    int64_t equiv_fail;
    int64_t matches;
    int64_t match_bytes;
    Fnv64 dfa_chk;
    Fnv64 match_chk;
} BenchRes;

static BenchRes run_suite(int rounds) {
    static Parser parser;
    static Nfa nfa;
    static Dfa dfa;
    static Dfa min_dfa;
    static Workspace ws;
    static int pat_buf[MAX_PAT_LEN];
    static int sample_buf[32];
    static int corpus[CORPUS_LEN];

    BenchRes res;
    int r;
    uint32_t rng = 305419896u; /* 0x12345678 */

    res.ast_nodes = 0;
    res.nfa_states = 0;
    res.dfa_states = 0;
    res.min_states = 0;
    res.equiv_ok = 0;
    res.equiv_fail = 0;
    res.matches = 0;
    res.match_bytes = 0;
    res.dfa_chk = fnv64_init();
    res.match_chk = fnv64_init();

    for (r = 0; r < rounds; r++) {
        int p, b, i;
        uint32_t round_seed = xorshift32(rng ^ (uint32_t)(r * 2654435761u + 17u));
        rng = round_seed;

        /* 1. Single-pattern pipeline + live DFA vs Min-DFA equivalence check */
        for (p = 0; p < PATTERNS_PER_ROUND; p++) {
            uint32_t pseed = xorshift32(round_seed ^ (uint32_t)((p + 1) * 977u));
            int plen = gen_pattern(pat_buf, p, pseed);
            int root;
            Frag f;
            int acc;

            parser.n = 0;
            parser.pos = 0;
            parser.pat = pat_buf;
            parser.len = plen;
            root = parse_expr(&parser);

            nfa.n = 0;
            f = build_thompson(&parser, &nfa, root);
            acc = nfa_add(&nfa, NFA_ACCEPT, p + 1, -1, -1);
            nfa.out1[f.end] = acc;

            subset_construct(&nfa, f.start, &dfa, &ws);
            hopcroft_minimize(&dfa, &min_dfa, &ws);

            res.ast_nodes += parser.n;
            res.nfa_states += nfa.n;
            res.dfa_states += dfa.n;
            res.min_states += min_dfa.n;
            res.dfa_chk = hash_dfa(res.dfa_chk, &min_dfa);

            /* Verify DFA == Min-DFA on 32 deterministic strings */
            {
                uint32_t ss = xorshift32(pseed ^ 1337u);
                int k;
                for (k = 0; k < EQUIV_SAMPLES; k++) {
                    int slen = 1 + (int)(ss & 15u);
                    int j;
                    ss = xorshift32(ss);
                    for (j = 0; j < slen; j++) {
                        ss = xorshift32(ss);
                        sample_buf[j] = (int)(ss & 15u);
                    }
                    {
                        int r1 = run_dfa_full(&dfa, sample_buf, slen);
                        int r2 = run_dfa_full(&min_dfa, sample_buf, slen);
                        if (r1 == r2) {
                            res.equiv_ok++;
                        } else {
                            res.equiv_fail++;
                        }
                        if (r2 != 0) {
                            res.match_chk = fnv64_u32(res.match_chk, (uint32_t)(r2 * 31 + slen));
                        }
                    }
                }
            }
        }

        /* 2. Generate deterministic 4096-symbol corpus with motif bursts */
        {
            uint32_t cs = xorshift32(round_seed ^ 0xA5A55A5Au);
            for (i = 0; i < CORPUS_LEN; i++) {
                cs = xorshift32(cs);
                /* Bias 50% toward low symbols 0..7 so motifs fire frequently */
                if ((cs & 1u) != 0u) {
                    corpus[i] = (int)((cs >> 4) & 7u);
                } else {
                    corpus[i] = (int)((cs >> 4) & 15u);
                }
            }
        }

        /* 3. Multi-pattern combined NFA -> Subset DFA -> Hopcroft Min -> Corpus Scan */
        for (b = 0; b < BANKS_PER_ROUND; b++) {
            int bank_start = -1;
            int k;
            nfa.n = 0;
            for (k = 0; k < PATS_PER_BANK; k++) {
                int arch = b * PATS_PER_BANK + k;
                uint32_t pseed = xorshift32(round_seed ^ (uint32_t)((arch + 1) * 977u));
                int plen = gen_pattern(pat_buf, arch, pseed);
                int root;
                Frag f;
                int acc;

                parser.n = 0;
                parser.pos = 0;
                parser.pat = pat_buf;
                parser.len = plen;
                root = parse_expr(&parser);

                f = build_thompson(&parser, &nfa, root);
                acc = nfa_add(&nfa, NFA_ACCEPT, k + 1, -1, -1);
                nfa.out1[f.end] = acc;

                if (bank_start == -1) {
                    bank_start = f.start;
                } else {
                    bank_start = nfa_add(&nfa, NFA_SPLIT, 0, bank_start, f.start);
                }
                res.ast_nodes += parser.n;
            }

            subset_construct(&nfa, bank_start, &dfa, &ws);
            hopcroft_minimize(&dfa, &min_dfa, &ws);

            res.nfa_states += nfa.n;
            res.dfa_states += dfa.n;
            res.min_states += min_dfa.n;
            res.dfa_chk = hash_dfa(res.dfa_chk, &min_dfa);

            /* Leftmost-longest multi-pattern corpus tokenizer scan */
            {
                int pos = 0;
                int dead = min_dfa.dead;
                while (pos < CORPUS_LEN) {
                    int st = 0;
                    int lim = pos + MAX_MATCH_WINDOW;
                    int j = pos;
                    int best_tag = 0;
                    int best_len = 0;
                    if (lim > CORPUS_LEN) {
                        lim = CORPUS_LEN;
                    }
                    while (j < lim) {
                        st = min_dfa.trans[st * ALPHA + corpus[j]];
                        j++;
                        if (min_dfa.acc[st] != 0) {
                            best_tag = min_dfa.acc[st];
                            best_len = j - pos;
                        }
                        if (st == dead) {
                            break;
                        }
                    }
                    if (best_tag != 0) {
                        res.matches++;
                        res.match_bytes += best_len;
                        res.match_chk = fnv64_u32(
                            res.match_chk,
                            (uint32_t)((pos << 12) ^ (best_tag << 8) ^ best_len));
                        pos += best_len;
                    } else {
                        pos++;
                    }
                }
            }
        }
    }

    return res;
}

static int parse_pos_int(const char *s, int def_val) {
    int acc = 0;
    int i = 0;
    if (!s || s[0] == '\0') {
        return def_val;
    }
    while (s[i] != '\0') {
        int ch = (unsigned char)s[i];
        if (ch < 48 || ch > 57) {
            return def_val;
        }
        acc = acc * 10 + (ch - 48);
        if (acc > 1000000) {
            return def_val;
        }
        i++;
    }
    return (acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int rounds = scale * BASE_ROUNDS;
    BenchRes res = run_suite(rounds);
    printf("sys_regex_thompson_dfa_min scale=%d rounds=%d ast=%lld nfa=%lld\n",
           scale, rounds, (long long)res.ast_nodes, (long long)res.nfa_states);
    printf("dfa states=%lld min_states=%lld equiv_ok=%lld equiv_fail=%lld fnv64=%08x%08x\n",
           (long long)res.dfa_states, (long long)res.min_states,
           (long long)res.equiv_ok, (long long)res.equiv_fail,
           res.dfa_chk.hi, res.dfa_chk.lo);
    printf("corpus matches=%lld bytes=%lld fnv64=%08x%08x\n",
           (long long)res.matches, (long long)res.match_bytes,
           res.match_chk.hi, res.match_chk.lo);
    return 0;
}
