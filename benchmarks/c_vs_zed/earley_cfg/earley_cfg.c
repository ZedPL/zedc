/*
 * Full Earley Context-Free Grammar Chart Parser Benchmark (C99 Reference).
 *
 * Implements a complete Earley chart parser (fixed-point nullable analysis, predictor
 * with Aycock-Horspool nullable advancement, scanner, completer, and exact packed
 * parse-forest derivation counting mod 1e9+7) over an ambiguous 26-rule arithmetic,
 * boolean, ternary, unary, and function-call grammar. Parses N*32 deterministic
 * token streams (7/8 valid ambiguous expressions, 1/8 syntax-corrupted streams)
 * and verifies bit-identical 64-bit FNV-1a checksums and O(N) scaling.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    TOK_ID = 0,
    TOK_NUM = 1,
    TOK_PLUS = 2,
    TOK_MINUS = 3,
    TOK_STAR = 4,
    TOK_LPAREN = 5,
    TOK_RPAREN = 6,
    TOK_COMMA = 7,
    TOK_AND = 8,
    TOK_OR = 9,
    TOK_NOT = 10,
    TOK_EQ = 11,
    TOK_LT = 12,
    TOK_QMARK = 13,
    TOK_COLON = 14,

    NT_BASE = 16,
    NT_BOP = 0,
    NT_UOP = 1,
    NT_OPTMOD = 2,
    NT_E = 3,
    NT_ARGTAIL = 4,
    NT_ARGLIST = 5,
    NT_OPTCOMMA = 6,
    NT_ARGS = 7,
    NT_S = 8,

    NUM_NT = 9,
    NUM_RULES = 26,
    NUM_STATES = 65,
    MAX_LEN = 64,
    MAX_POS = 65,
    MAX_SET = 4288,
    CHART_SLOTS = MAX_POS * MAX_POS * NUM_STATES,
    NT_SLOTS = NUM_NT * MAX_POS * MAX_POS,
    WAYS_MOD = 1000000007
};

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

typedef struct {
    int lhs[NUM_RULES];
    int rlen[NUM_RULES];
    int rstart[NUM_RULES];
    int rhs[NUM_RULES * 5];
    int nt_rstart[NUM_NT];
    int nt_rend[NUM_NT];
    int nullable[NUM_NT];
    int st_rule[NUM_STATES];
    int st_dot[NUM_STATES];
    int st_lhs[NUM_STATES];
    int st_next[NUM_STATES];
    int st_prev[NUM_STATES];
    int st_done[NUM_STATES];
} Grammar;

typedef struct {
    int *present;
    int *ways;
    int *items;
    int *chart_len;
    int *predicted;
    int *nt_ways;
    int *nt_gen;
    int gen;
} Chart;

static void add_rule(Grammar *g, int r, int lhs, int len,
                     int s0, int s1, int s2, int s3, int s4) {
    g->lhs[r] = lhs;
    g->rlen[r] = len;
    g->rhs[r * 5 + 0] = s0;
    g->rhs[r * 5 + 1] = s1;
    g->rhs[r * 5 + 2] = s2;
    g->rhs[r * 5 + 3] = s3;
    g->rhs[r * 5 + 4] = s4;
}

static void init_grammar(Grammar *g) {
    int sbop = NT_BASE + NT_BOP;
    int suop = NT_BASE + NT_UOP;
    int som = NT_BASE + NT_OPTMOD;
    int se = NT_BASE + NT_E;
    int sat = NT_BASE + NT_ARGTAIL;
    int sal = NT_BASE + NT_ARGLIST;
    int soc = NT_BASE + NT_OPTCOMMA;
    int sargs = NT_BASE + NT_ARGS;

    add_rule(g, 0, NT_BOP, 1, TOK_PLUS, -1, -1, -1, -1);
    add_rule(g, 1, NT_BOP, 1, TOK_MINUS, -1, -1, -1, -1);
    add_rule(g, 2, NT_BOP, 1, TOK_STAR, -1, -1, -1, -1);
    add_rule(g, 3, NT_BOP, 1, TOK_AND, -1, -1, -1, -1);
    add_rule(g, 4, NT_BOP, 1, TOK_OR, -1, -1, -1, -1);
    add_rule(g, 5, NT_BOP, 1, TOK_EQ, -1, -1, -1, -1);
    add_rule(g, 6, NT_BOP, 1, TOK_LT, -1, -1, -1, -1);

    add_rule(g, 7, NT_UOP, 1, TOK_MINUS, -1, -1, -1, -1);
    add_rule(g, 8, NT_UOP, 1, TOK_NOT, -1, -1, -1, -1);

    add_rule(g, 9, NT_OPTMOD, 0, -1, -1, -1, -1, -1);
    add_rule(g, 10, NT_OPTMOD, 1, suop, -1, -1, -1, -1);

    add_rule(g, 11, NT_E, 3, se, sbop, se, -1, -1);
    add_rule(g, 12, NT_E, 5, se, TOK_QMARK, se, TOK_COLON, se);
    add_rule(g, 13, NT_E, 2, suop, se, -1, -1, -1);
    add_rule(g, 14, NT_E, 3, TOK_LPAREN, se, TOK_RPAREN, -1, -1);
    add_rule(g, 15, NT_E, 4, TOK_ID, TOK_LPAREN, sargs, TOK_RPAREN, -1);
    add_rule(g, 16, NT_E, 1, TOK_ID, -1, -1, -1, -1);
    add_rule(g, 17, NT_E, 1, TOK_NUM, -1, -1, -1, -1);

    add_rule(g, 18, NT_ARGTAIL, 0, -1, -1, -1, -1, -1);
    add_rule(g, 19, NT_ARGTAIL, 3, TOK_COMMA, se, sat, -1, -1);

    add_rule(g, 20, NT_ARGLIST, 2, se, sat, -1, -1, -1);

    add_rule(g, 21, NT_OPTCOMMA, 0, -1, -1, -1, -1, -1);
    add_rule(g, 22, NT_OPTCOMMA, 1, TOK_COMMA, -1, -1, -1, -1);

    add_rule(g, 23, NT_ARGS, 0, -1, -1, -1, -1, -1);
    add_rule(g, 24, NT_ARGS, 2, sal, soc, -1, -1, -1);

    add_rule(g, 25, NT_S, 2, som, se, -1, -1, -1);

    for (int nt = 0; nt < NUM_NT; nt++) {
        g->nt_rstart[nt] = -1;
        g->nt_rend[nt] = -1;
        g->nullable[nt] = 0;
    }

    int st = 0;
    for (int r = 0; r < NUM_RULES; r++) {
        int nt = g->lhs[r];
        if (g->nt_rstart[nt] < 0) {
            g->nt_rstart[nt] = r;
        }
        g->nt_rend[nt] = r + 1;
        g->rstart[r] = st;
        int len = g->rlen[r];
        for (int d = 0; d <= len; d++) {
            g->st_rule[st] = r;
            g->st_dot[st] = d;
            g->st_lhs[st] = nt;
            g->st_next[st] = (d < len) ? g->rhs[r * 5 + d] : -1;
            g->st_prev[st] = (d > 0) ? g->rhs[r * 5 + d - 1] : -1;
            g->st_done[st] = (d == len) ? 1 : 0;
            st++;
        }
    }

    int changed = 1;
    while (changed) {
        changed = 0;
        for (int r = 0; r < NUM_RULES; r++) {
            int nt = g->lhs[r];
            if (g->nullable[nt]) {
                continue;
            }
            int all_null = 1;
            for (int i = 0; i < g->rlen[r]; i++) {
                int sym = g->rhs[r * 5 + i];
                if (sym < NT_BASE || !g->nullable[sym - NT_BASE]) {
                    all_null = 0;
                    break;
                }
            }
            if (all_null) {
                g->nullable[nt] = 1;
                changed = 1;
            }
        }
    }
}

static inline int slot_idx(int k, int orig, int st) {
    return (k * MAX_POS + orig) * NUM_STATES + st;
}

static inline int nt_slot(int nt, int orig, int k) {
    return (nt * MAX_POS + orig) * MAX_POS + k;
}

static inline void chart_add(Chart *c, int k, int orig, int st) {
    int sl = slot_idx(k, orig, st);
    if (c->present[sl] != c->gen) {
        c->present[sl] = c->gen;
        int idx = c->chart_len[k];
        c->items[k * MAX_SET + idx] = (orig << 7) | st;
        c->chart_len[k] = idx + 1;
    }
}

static void earley_recognize(const Grammar *g, Chart *c, const int *toks, int n) {
    c->gen++;
    for (int k = 0; k <= n; k++) {
        c->chart_len[k] = 0;
    }
    chart_add(c, 0, 0, g->rstart[25]);

    for (int k = 0; k <= n; k++) {
        for (int idx = 0; idx < c->chart_len[k]; idx++) {
            int packed = c->items[k * MAX_SET + idx];
            int orig = packed >> 7;
            int st = packed & 127;
            if (!g->st_done[st]) {
                int sym = g->st_next[st];
                if (sym >= NT_BASE) {
                    int b = sym - NT_BASE;
                    int psl = k * NUM_NT + b;
                    if (c->predicted[psl] != c->gen) {
                        c->predicted[psl] = c->gen;
                        for (int r = g->nt_rstart[b]; r < g->nt_rend[b]; r++) {
                            chart_add(c, k, k, g->rstart[r]);
                        }
                    }
                    if (g->nullable[b]) {
                        chart_add(c, k, orig, st + 1);
                    }
                } else if (k < n && toks[k] == sym) {
                    chart_add(c, k + 1, orig, st + 1);
                }
            } else {
                int lhs_sym = NT_BASE + g->st_lhs[st];
                int olen = c->chart_len[orig];
                int obase = orig * MAX_SET;
                for (int j = 0; j < olen; j++) {
                    int ppack = c->items[obase + j];
                    int pst = ppack & 127;
                    if (g->st_next[pst] == lhs_sym) {
                        chart_add(c, k, ppack >> 7, pst + 1);
                    }
                }
            }
        }
    }
}

static int count_parse_forest(const Grammar *g, Chart *c, int n) {
    int gen = c->gen;
    for (int k = 0; k <= n; k++) {
        for (int orig = k; orig >= 0; orig--) {
            for (int nt = 0; nt < NUM_NT; nt++) {
                int64_t nt_acc = 0;
                int r0 = g->nt_rstart[nt];
                int r1 = g->nt_rend[nt];
                for (int r = r0; r < r1; r++) {
                    int st0 = g->rstart[r];
                    int len = g->rlen[r];
                    for (int d = 0; d <= len; d++) {
                        if ((r == 11 || r == 12) && d == 1) {
                            continue;
                        }
                        int st = st0 + d;
                        int sl = slot_idx(k, orig, st);
                        if (c->present[sl] != gen) {
                            continue;
                        }
                        int64_t w = 0;
                        if (d == 0) {
                            w = 1;
                        } else {
                            int sym = g->st_prev[st];
                            if (sym < NT_BASE) {
                                if (k > 0) {
                                    int psl = slot_idx(k - 1, orig, st - 1);
                                    if (c->present[psl] == gen) {
                                        w = c->ways[psl];
                                    }
                                }
                            } else {
                                int b = sym - NT_BASE;
                                for (int j = orig; j <= k; j++) {
                                    int psl = slot_idx(j, orig, st - 1);
                                    if (c->present[psl] == gen) {
                                        int nsl = nt_slot(b, j, k);
                                        if (c->nt_gen[nsl] == gen) {
                                            int64_t bw = c->nt_ways[nsl];
                                            if (bw > 0) {
                                                w = (w + (int64_t)c->ways[psl] * bw) % WAYS_MOD;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        c->ways[sl] = (int)w;
                        if (d == len) {
                            nt_acc += w;
                            if (nt_acc >= WAYS_MOD) {
                                nt_acc -= WAYS_MOD;
                            }
                        }
                    }
                }
                int nsl = nt_slot(nt, orig, k);
                c->nt_gen[nsl] = gen;
                c->nt_ways[nsl] = (int)nt_acc;
                if (nt == NT_E) {
                    int s11 = g->rstart[11] + 1;
                    int sl11 = slot_idx(k, orig, s11);
                    if (c->present[sl11] == gen) {
                        c->ways[sl11] = (int)nt_acc;
                    }
                    int s12 = g->rstart[12] + 1;
                    int sl12 = slot_idx(k, orig, s12);
                    if (c->present[sl12] == gen) {
                        c->ways[sl12] = (int)nt_acc;
                    }
                }
            }
        }
    }
    int root_sl = nt_slot(NT_S, 0, n);
    return (c->nt_gen[root_sl] == gen) ? c->nt_ways[root_sl] : 0;
}

static inline uint32_t rng_next(uint32_t *s) {
    *s = (*s * 1664525u + 1013904223u) & 0xFFFFFFFFu;
    return *s;
}

static int pick_bop(uint32_t v) {
    static const int bops[7] = {
        TOK_PLUS, TOK_MINUS, TOK_STAR, TOK_AND, TOK_OR, TOK_EQ, TOK_LT
    };
    return bops[v % 7u];
}

static int append_atom(int *toks, int pos, int max_n, uint32_t *rng) {
    uint32_t r = rng_next(rng) >> 16;
    int kind = (int)(r % 10u);
    if (kind < 4 || pos + 4 > max_n) {
        toks[pos] = (r & 1u) ? TOK_ID : TOK_NUM;
        return pos + 1;
    }
    if (kind == 4) {
        toks[pos] = TOK_ID;
        toks[pos + 1] = TOK_LPAREN;
        toks[pos + 2] = TOK_RPAREN;
        return pos + 3;
    }
    if (kind == 5 && pos + 5 <= max_n) {
        toks[pos] = TOK_ID;
        toks[pos + 1] = TOK_LPAREN;
        toks[pos + 2] = (r & 2u) ? TOK_ID : TOK_NUM;
        if ((r & 4u) && pos + 5 <= max_n) {
            toks[pos + 3] = TOK_COMMA;
            toks[pos + 4] = TOK_RPAREN;
            return pos + 5;
        }
        toks[pos + 3] = TOK_RPAREN;
        return pos + 4;
    }
    if (kind == 6 && pos + 7 <= max_n) {
        toks[pos] = TOK_ID;
        toks[pos + 1] = TOK_LPAREN;
        toks[pos + 2] = TOK_ID;
        toks[pos + 3] = TOK_COMMA;
        toks[pos + 4] = TOK_NUM;
        if ((r & 2u) && pos + 7 <= max_n) {
            toks[pos + 5] = TOK_COMMA;
            toks[pos + 6] = TOK_RPAREN;
            return pos + 7;
        }
        toks[pos + 5] = TOK_RPAREN;
        return pos + 6;
    }
    if (kind == 7 && pos + 5 <= max_n) {
        toks[pos] = TOK_LPAREN;
        toks[pos + 1] = TOK_ID;
        toks[pos + 2] = pick_bop(rng_next(rng) >> 16);
        toks[pos + 3] = TOK_NUM;
        toks[pos + 4] = TOK_RPAREN;
        return pos + 5;
    }
    if (pos + 2 <= max_n) {
        toks[pos] = (r & 1u) ? TOK_MINUS : TOK_NOT;
        toks[pos + 1] = (r & 2u) ? TOK_ID : TOK_NUM;
        return pos + 2;
    }
    toks[pos] = TOK_ID;
    return pos + 1;
}

static int gen_stream(int stream_idx, int *toks) {
    uint32_t rng = ((uint32_t)stream_idx * 2654435761u + 1013904223u) & 0xFFFFFFFFu;
    int target = 34 + (int)((rng_next(&rng) >> 16) % 21u);
    int pos = 0;

    if (((rng_next(&rng) >> 16) % 3u) == 0u) {
        toks[pos++] = ((rng_next(&rng) >> 16) & 1u) ? TOK_NOT : TOK_MINUS;
    }
    pos = append_atom(toks, pos, MAX_LEN, &rng);

    while (pos + 2 < target) {
        uint32_t r = rng_next(&rng) >> 16;
        if ((r % 5u) == 0u && pos + 5 <= target) {
            toks[pos++] = TOK_QMARK;
            pos = append_atom(toks, pos, MAX_LEN - 2, &rng);
            toks[pos++] = TOK_COLON;
            pos = append_atom(toks, pos, MAX_LEN, &rng);
        } else {
            toks[pos++] = pick_bop(r);
            pos = append_atom(toks, pos, MAX_LEN, &rng);
        }
    }

    if ((stream_idx & 7) == 7 && pos > 0) {
        toks[pos - 1] = TOK_PLUS;
    }
    return pos;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_streams = scale * 32;

    Grammar g;
    init_grammar(&g);

    Chart c;
    c.present = (int *)calloc(CHART_SLOTS, sizeof(int));
    c.ways = (int *)calloc(CHART_SLOTS, sizeof(int));
    c.items = (int *)calloc(MAX_POS * MAX_SET, sizeof(int));
    c.chart_len = (int *)calloc(MAX_POS, sizeof(int));
    c.predicted = (int *)calloc(MAX_POS * NUM_NT, sizeof(int));
    c.nt_ways = (int *)calloc(NT_SLOTS, sizeof(int));
    c.nt_gen = (int *)calloc(NT_SLOTS, sizeof(int));
    c.gen = 0;

    int toks[MAX_LEN];
    int accepted = 0;
    int rejected = 0;
    int64_t total_items = 0;
    int64_t ways_sum = 0;
    uint64_t h = FNV64_OFFSET;
    int s_done_st = g.rstart[25] + g.rlen[25];

    for (int i = 0; i < num_streams; i++) {
        int n = gen_stream(i, toks);
        earley_recognize(&g, &c, toks, n);
        int stream_items = 0;
        for (int k = 0; k <= n; k++) {
            stream_items += c.chart_len[k];
        }
        int rec = (c.present[slot_idx(n, 0, s_done_st)] == c.gen) ? 1 : 0;
        int w = rec ? count_parse_forest(&g, &c, n) : 0;
        int ok = (rec && w > 0) ? 1 : 0;
        if (ok) {
            accepted++;
        } else {
            rejected++;
        }
        total_items += (int64_t)stream_items;
        ways_sum = (ways_sum + (int64_t)w) % WAYS_MOD;
        h = fnv64_u32(h, (uint32_t)n);
        h = fnv64_u32(h, (uint32_t)ok);
        h = fnv64_u32(h, (uint32_t)stream_items);
        h = fnv64_u32(h, (uint32_t)w);
    }

    printf("earley_cfg scale=%d streams=%d rules=%d nonterms=%d\n",
           scale, num_streams, NUM_RULES, NUM_NT);
    printf("result accepted=%d rejected=%d chart_items=%lld parse_ways_sum=%lld fnv64=%016llx\n",
           accepted, rejected, (long long)total_items, (long long)ways_sum,
           (unsigned long long)h);

    free(c.present);
    free(c.ways);
    free(c.items);
    free(c.chart_len);
    free(c.predicted);
    free(c.nt_ways);
    free(c.nt_gen);
    return 0;
}
