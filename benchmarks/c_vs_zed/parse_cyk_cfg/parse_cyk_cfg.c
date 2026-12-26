/*
 * Bottom-up CYK Dynamic-Programming CFG Parser Benchmark (C99 reference).
 *
 * Parses repeated deterministic 64-token arithmetic/boolean inputs over a
 * 16-nonterminal, 24-rule Chomsky Normal Form (CNF) grammar with exact
 * derivation-count dynamic programming modulo 1,000,000,007 and 64-bit FNV-1a
 * checksums.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    TOK_LEN = 64,
    NUM_NT = 16,
    NUM_TOK = 12,
    NUM_RULES = 24,
    WAYS_MOD = 1000000007
};

/* Terminal token kinds (0..11) */
enum {
    T_NUM = 0,
    T_ID = 1,
    T_BOOL = 2,
    T_PLUS = 3,
    T_MINUS = 4,
    T_MUL = 5,
    T_CMP = 6,
    T_AND = 7,
    T_OR = 8,
    T_NOT = 9,
    T_LPAREN = 10,
    T_RPAREN = 11
};

/* Nonterminal IDs (0..15) */
enum {
    NT_S = 0,
    NT_B = 1,
    NT_E = 2,
    NT_LP = 3,
    NT_RP = 4,
    NT_OP_A = 5,
    NT_OP_C = 6,
    NT_OP_L = 7,
    NT_UN_B = 8,
    NT_UN_E = 9,
    NT_R_A = 10,
    NT_R_C = 11,
    NT_R_L = 12,
    NT_P_E = 13,
    NT_P_B = 14,
    NT_F = 15
};

/* Generator worklist symbol tags */
enum {
    GEN_B = 1,
    GEN_E = 2,
    GEN_RP = 3,
    GEN_OP_A = 4,
    GEN_OP_C = 5,
    GEN_OP_L = 6
};

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 255ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int64_t popcount16(int64_t m) {
    int64_t c = 0;
    int64_t x = m;
    while (x != 0) {
        c += (x & 1LL);
        x >>= 1;
    }
    return c;
}

static void init_grammar(
    int64_t tok_mask[NUM_TOK],
    int64_t rule_lhs[NUM_RULES],
    int64_t rule_rhs1[NUM_RULES],
    int64_t rule_rhs2[NUM_RULES],
    int64_t rule_a_bit[NUM_RULES],
    int64_t rule_b_bit[NUM_RULES],
    int64_t rule_c_bit[NUM_RULES]
) {
    tok_mask[T_NUM] = (1LL << NT_S) | (1LL << NT_E) | (1LL << NT_F);
    tok_mask[T_ID] = (1LL << NT_S) | (1LL << NT_B) | (1LL << NT_E) | (1LL << NT_F);
    tok_mask[T_BOOL] = (1LL << NT_S) | (1LL << NT_B);
    tok_mask[T_PLUS] = (1LL << NT_OP_A);
    tok_mask[T_MINUS] = (1LL << NT_OP_A) | (1LL << NT_UN_E);
    tok_mask[T_MUL] = (1LL << NT_OP_A);
    tok_mask[T_CMP] = (1LL << NT_OP_C);
    tok_mask[T_AND] = (1LL << NT_OP_L);
    tok_mask[T_OR] = (1LL << NT_OP_L);
    tok_mask[T_NOT] = (1LL << NT_UN_B);
    tok_mask[T_LPAREN] = (1LL << NT_LP);
    tok_mask[T_RPAREN] = (1LL << NT_RP);

    const int64_t rules[NUM_RULES][3] = {
        { NT_S, NT_B, NT_R_L },
        { NT_S, NT_E, NT_R_C },
        { NT_S, NT_UN_B, NT_B },
        { NT_S, NT_LP, NT_P_B },
        { NT_S, NT_E, NT_R_A },
        { NT_S, NT_F, NT_R_A },
        { NT_S, NT_UN_E, NT_E },
        { NT_S, NT_LP, NT_P_E },
        { NT_B, NT_B, NT_R_L },
        { NT_B, NT_E, NT_R_C },
        { NT_B, NT_UN_B, NT_B },
        { NT_B, NT_LP, NT_P_B },
        { NT_E, NT_E, NT_R_A },
        { NT_E, NT_F, NT_R_A },
        { NT_E, NT_UN_E, NT_E },
        { NT_E, NT_LP, NT_P_E },
        { NT_F, NT_UN_E, NT_F },
        { NT_F, NT_LP, NT_P_E },
        { NT_R_A, NT_OP_A, NT_E },
        { NT_R_A, NT_OP_A, NT_F },
        { NT_R_C, NT_OP_C, NT_E },
        { NT_R_L, NT_OP_L, NT_B },
        { NT_P_E, NT_E, NT_RP },
        { NT_P_B, NT_B, NT_RP }
    };

    for (int r = 0; r < NUM_RULES; r++) {
        rule_lhs[r] = rules[r][0];
        rule_rhs1[r] = rules[r][1];
        rule_rhs2[r] = rules[r][2];
        rule_a_bit[r] = 1LL << rules[r][0];
        rule_b_bit[r] = 1LL << rules[r][1];
        rule_c_bit[r] = 1LL << rules[r][2];
    }
}

static void gen_tokens(int64_t toks[TOK_LEN], int64_t seed, int64_t start_is_bool, int64_t perturb) {
    int64_t stk_sym[128];
    int64_t stk_len[128];
    int64_t sp = 0;
    int64_t out = 0;
    int64_t rng = seed;

    stk_sym[0] = start_is_bool ? GEN_B : GEN_E;
    stk_len[0] = TOK_LEN;
    sp = 1;

    while (sp > 0) {
        sp -= 1;
        int64_t sym = stk_sym[sp];
        int64_t len = stk_len[sp];

        if (sym == GEN_RP) {
            toks[out++] = T_RPAREN;
        } else if (sym == GEN_OP_A) {
            rng = lcg_next(rng);
            int64_t c = (rng >> 8) % 3;
            toks[out++] = (c == 0) ? T_PLUS : ((c == 1) ? T_MINUS : T_MUL);
        } else if (sym == GEN_OP_C) {
            toks[out++] = T_CMP;
        } else if (sym == GEN_OP_L) {
            rng = lcg_next(rng);
            toks[out++] = (((rng >> 8) & 1LL) == 0) ? T_AND : T_OR;
        } else if (len == 1) {
            rng = lcg_next(rng);
            if (sym == GEN_B) {
                toks[out++] = (((rng >> 8) % 3) == 0) ? T_ID : T_BOOL;
            } else {
                toks[out++] = (((rng >> 8) % 3) == 0) ? T_ID : T_NUM;
            }
        } else if (len == 2) {
            toks[out++] = (sym == GEN_B) ? T_NOT : T_MINUS;
            stk_sym[sp] = sym;
            stk_len[sp] = 1;
            sp += 1;
        } else {
            rng = lcg_next(rng);
            int64_t kind = (rng >> 8) % 16;
            if (kind < 2) {
                /* Unary prefix */
                toks[out++] = (sym == GEN_B) ? T_NOT : T_MINUS;
                stk_sym[sp] = sym;
                stk_len[sp] = len - 1;
                sp += 1;
            } else if (kind < 5) {
                /* Parenthesized expression */
                toks[out++] = T_LPAREN;
                stk_sym[sp] = GEN_RP;
                stk_len[sp] = 1;
                sp += 1;
                stk_sym[sp] = sym;
                stk_len[sp] = len - 2;
                sp += 1;
            } else {
                /* Binary expression */
                rng = lcg_next(rng);
                int64_t left_len = 1 + ((rng >> 8) % (len - 2));
                int64_t right_len = len - 1 - left_len;
                if (sym == GEN_B) {
                    rng = lcg_next(rng);
                    if (((rng >> 8) & 1LL) == 0) {
                        stk_sym[sp] = GEN_E;
                        stk_len[sp] = right_len;
                        sp += 1;
                        stk_sym[sp] = GEN_OP_C;
                        stk_len[sp] = 1;
                        sp += 1;
                        stk_sym[sp] = GEN_E;
                        stk_len[sp] = left_len;
                        sp += 1;
                    } else {
                        stk_sym[sp] = GEN_B;
                        stk_len[sp] = right_len;
                        sp += 1;
                        stk_sym[sp] = GEN_OP_L;
                        stk_len[sp] = 1;
                        sp += 1;
                        stk_sym[sp] = GEN_B;
                        stk_len[sp] = left_len;
                        sp += 1;
                    }
                } else {
                    stk_sym[sp] = GEN_E;
                    stk_len[sp] = right_len;
                    sp += 1;
                    stk_sym[sp] = GEN_OP_A;
                    stk_len[sp] = 1;
                    sp += 1;
                    stk_sym[sp] = GEN_E;
                    stk_len[sp] = left_len;
                    sp += 1;
                }
            }
        }
    }

    if (perturb != 0) {
        rng = lcg_next(rng);
        int64_t pos = (rng >> 8) % TOK_LEN;
        rng = lcg_next(rng);
        int64_t delta = 1 + ((rng >> 8) % 5);
        toks[pos] = (toks[pos] + delta) % NUM_TOK;
    }
}

typedef struct {
    int64_t ways_s;
    int64_t ways_b;
    int64_t ways_e;
    int64_t cells;
    int64_t nt_hits;
} ParseRes;

static ParseRes cyk_parse(
    const int64_t toks[TOK_LEN],
    const int64_t tok_mask[NUM_TOK],
    const int64_t rule_lhs[NUM_RULES],
    const int64_t rule_rhs1[NUM_RULES],
    const int64_t rule_rhs2[NUM_RULES],
    const int64_t rule_a_bit[NUM_RULES],
    const int64_t rule_b_bit[NUM_RULES],
    const int64_t rule_c_bit[NUM_RULES],
    int64_t *dp,
    int64_t *mask
) {
    int64_t cells = 0;
    int64_t nt_hits = 0;

    /* Length-1 spans (lexical rules) */
    for (int64_t i = 0; i < TOK_LEN; i++) {
        int64_t m = tok_mask[toks[i]];
        int64_t cell = i * TOK_LEN + i;
        int64_t base = cell * NUM_NT;
        mask[cell] = m;
        for (int64_t nt = 0; nt < NUM_NT; nt++) {
            if ((m & (1LL << nt)) != 0) {
                dp[base + nt] = 1;
            }
        }
        if (m != 0) {
            cells += 1;
            nt_hits += popcount16(m);
        }
    }

    /* Length 2..TOK_LEN spans (binary CNF rules) */
    for (int64_t span_len = 2; span_len <= TOK_LEN; span_len++) {
        int64_t max_i = TOK_LEN - span_len;
        for (int64_t i = 0; i <= max_i; i++) {
            int64_t j = i + span_len - 1;
            int64_t cell = i * TOK_LEN + j;
            int64_t base = cell * NUM_NT;
            int64_t m_cur = 0;
            for (int64_t k = i; k < j; k++) {
                int64_t l_cell = i * TOK_LEN + k;
                int64_t r_cell = (k + 1) * TOK_LEN + j;
                int64_t ml = mask[l_cell];
                int64_t mr = mask[r_cell];
                if (ml != 0 && mr != 0) {
                    int64_t l_base = l_cell * NUM_NT;
                    int64_t r_base = r_cell * NUM_NT;
                    for (int64_t r = 0; r < NUM_RULES; r++) {
                        if ((ml & rule_b_bit[r]) != 0 && (mr & rule_c_bit[r]) != 0) {
                            int64_t lhs = rule_lhs[r];
                            int64_t lbit = rule_a_bit[r];
                            int64_t prev = ((m_cur & lbit) != 0) ? dp[base + lhs] : 0;
                            int64_t lv = dp[l_base + rule_rhs1[r]];
                            int64_t rv = dp[r_base + rule_rhs2[r]];
                            int64_t prod = (lv * rv) % WAYS_MOD;
                            int64_t nv = prev + prod;
                            if (nv >= WAYS_MOD) {
                                nv -= WAYS_MOD;
                            }
                            dp[base + lhs] = nv;
                            m_cur |= lbit;
                        }
                    }
                }
            }
            mask[cell] = m_cur;
            if (m_cur != 0) {
                cells += 1;
                nt_hits += popcount16(m_cur);
            }
        }
    }

    int64_t top_cell = TOK_LEN - 1;
    int64_t top_mask = mask[top_cell];
    int64_t top_base = top_cell * NUM_NT;
    ParseRes res;
    res.ways_s = ((top_mask & (1LL << NT_S)) != 0) ? dp[top_base + NT_S] : 0;
    res.ways_b = ((top_mask & (1LL << NT_B)) != 0) ? dp[top_base + NT_B] : 0;
    res.ways_e = ((top_mask & (1LL << NT_E)) != 0) ? dp[top_base + NT_E] : 0;
    res.cells = cells;
    res.nt_hits = nt_hits;
    return res;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    int64_t a = 0;
    int ok = (*s != '\0');
    for (; *s != '\0' && ok; s++) {
        int d = (unsigned char)(*s) - 48;
        if (d >= 0 && d <= 9 && a <= 1000000) {
            a = a * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t n_inputs = 256 * scale;

    int64_t tok_mask[NUM_TOK];
    int64_t rule_lhs[NUM_RULES];
    int64_t rule_rhs1[NUM_RULES];
    int64_t rule_rhs2[NUM_RULES];
    int64_t rule_a_bit[NUM_RULES];
    int64_t rule_b_bit[NUM_RULES];
    int64_t rule_c_bit[NUM_RULES];
    init_grammar(tok_mask, rule_lhs, rule_rhs1, rule_rhs2, rule_a_bit, rule_b_bit, rule_c_bit);

    int64_t *dp = (int64_t *)calloc((size_t)(TOK_LEN * TOK_LEN * NUM_NT), sizeof(int64_t));
    int64_t *mask = (int64_t *)calloc((size_t)(TOK_LEN * TOK_LEN), sizeof(int64_t));
    if (!dp || !mask) {
        free(dp);
        free(mask);
        return 1;
    }

    int64_t toks[TOK_LEN];
    int64_t accepted = 0;
    int64_t bool_ok = 0;
    int64_t arith_ok = 0;
    int64_t sum_ways_mod = 0;
    int64_t total_cells = 0;
    int64_t total_nt_hits = 0;
    uint64_t h = 14695981039346656037ULL;

    for (int64_t ei = 0; ei < n_inputs; ei++) {
        int64_t seed = (135792468LL + ei * 2654435761LL) & 2147483647LL;
        int64_t start_is_bool = ((ei & 1LL) == 0) ? 1 : 0;
        int64_t perturb = ((ei & 3LL) == 3) ? 1 : 0;
        gen_tokens(toks, seed, start_is_bool, perturb);

        ParseRes pr = cyk_parse(
            toks,
            tok_mask,
            rule_lhs,
            rule_rhs1,
            rule_rhs2,
            rule_a_bit,
            rule_b_bit,
            rule_c_bit,
            dp,
            mask
        );

        if (pr.ways_s > 0) {
            accepted += 1;
        }
        if (pr.ways_b > 0) {
            bool_ok += 1;
        }
        if (pr.ways_e > 0) {
            arith_ok += 1;
        }
        sum_ways_mod = (sum_ways_mod + pr.ways_s) % WAYS_MOD;
        total_cells += pr.cells;
        total_nt_hits += pr.nt_hits;

        h = fnv64_i64(h, pr.ways_s);
        h = fnv64_i64(h, pr.ways_b);
        h = fnv64_i64(h, pr.ways_e);
        h = fnv64_i64(h, pr.cells);
        h = fnv64_i64(h, pr.nt_hits);
    }

    printf(
        "parse_cyk_cfg scale=%" PRId64 " inputs=%" PRId64 " len=%d nts=%d rules=%d\n",
        scale,
        n_inputs,
        TOK_LEN,
        NUM_NT,
        NUM_RULES
    );
    printf(
        "parse accepted=%" PRId64 " bool_ok=%" PRId64 " arith_ok=%" PRId64 " sum_ways_mod=%" PRId64 "\n",
        accepted,
        bool_ok,
        arith_ok,
        sum_ways_mod
    );
    printf(
        "chart cells=%" PRId64 " nt_hits=%" PRId64 " fnv64=%016" PRIx64 "\n",
        total_cells,
        total_nt_hits,
        h
    );

    free(dp);
    free(mask);
    return 0;
}
