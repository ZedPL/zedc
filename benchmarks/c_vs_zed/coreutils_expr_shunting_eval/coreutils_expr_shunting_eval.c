/*
 * Coreutils `expr` Arithmetic + Comparison + Precedence Expression Parser &
 * Evaluator using Dijkstra's Shunting-Yard Algorithm (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_expr_shunting_eval.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_EXPRS = 8192,
    MAX_BUF = 512,
    MAX_TOKS = 192,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 26544357
};

enum {
    TOK_NUM = 1,
    TOK_LPAREN = 2,
    TOK_RPAREN = 3,
    TOK_OR = 4,
    TOK_AND = 5,
    TOK_EQ = 6,
    TOK_NE = 7,
    TOK_LT = 8,
    TOK_LE = 9,
    TOK_GT = 10,
    TOK_GE = 11,
    TOK_ADD = 12,
    TOK_SUB = 13,
    TOK_MUL = 14,
    TOK_DIV = 15,
    TOK_MOD = 16,
    TOK_UPLUS = 17,
    TOK_UMINUS = 18
};

enum {
    STATUS_OK = 0,
    STATUS_DIV0 = 1,
    STATUS_SYNTAX = 2
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t buf[MAX_BUF];
    int64_t tok_k[MAX_TOKS];
    int64_t tok_v[MAX_TOKS];
    int64_t rpn_k[MAX_TOKS];
    int64_t rpn_v[MAX_TOKS];
    int64_t op_stk[MAX_TOKS];
    int64_t val_stk[MAX_TOKS];
} Workspace;

typedef struct {
    int64_t total_bytes;
    int64_t total_tokens;
    int64_t total_rpn;
    int64_t ok_eval;
    int64_t div0_count;
    int64_t syn_err_count;
    int64_t truthy_count;
    int64_t val_sum;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static int64_t wrap_s31(int64_t x) {
    uint64_t u = ((uint64_t)x) & 2147483647ULL;
    return u >= 1073741824ULL ? (int64_t)u - 2147483648LL : (int64_t)u;
}

static int64_t trunc_div(int64_t a, int64_t b) {
    int64_t ua = a < 0 ? -a : a;
    int64_t ub = b < 0 ? -b : b;
    int64_t q = ua / ub;
    return ((a < 0) != (b < 0)) ? -q : q;
}

static int64_t trunc_rem(int64_t a, int64_t b) {
    return a - trunc_div(a, b) * b;
}

static int64_t op_prec(int64_t k) {
    if (k == TOK_OR) {
        return 1;
    }
    if (k == TOK_AND) {
        return 2;
    }
    if (k >= TOK_EQ && k <= TOK_GE) {
        return 3;
    }
    if (k == TOK_ADD || k == TOK_SUB) {
        return 4;
    }
    if (k >= TOK_MUL && k <= TOK_MOD) {
        return 5;
    }
    if (k == TOK_UPLUS || k == TOK_UMINUS) {
        return 6;
    }
    return 0;
}

static int64_t op_left_assoc(int64_t k) {
    return (k == TOK_UPLUS || k == TOK_UMINUS) ? 0 : 1;
}

static int64_t push_b(int64_t *buf, int64_t len, int64_t ch) {
    if (len < MAX_BUF) {
        buf[len] = ch;
        return len + 1;
    }
    return len;
}

static int64_t push_uint(int64_t *buf, int64_t len, int64_t v) {
    if (v >= 100) {
        len = push_b(buf, len, 48 + (v / 100) % 10);
        len = push_b(buf, len, 48 + (v / 10) % 10);
        len = push_b(buf, len, 48 + v % 10);
    } else if (v >= 10) {
        len = push_b(buf, len, 48 + (v / 10) % 10);
        len = push_b(buf, len, 48 + v % 10);
    } else {
        len = push_b(buf, len, 48 + v);
    }
    return len;
}

static int64_t push_binop(int64_t *buf, int64_t len, int64_t op_id) {
    len = push_b(buf, len, 32);
    if (op_id == 0) {
        len = push_b(buf, len, 124);
    } else if (op_id == 1) {
        len = push_b(buf, len, 38);
    } else if (op_id == 2) {
        len = push_b(buf, len, 61);
    } else if (op_id == 3) {
        len = push_b(buf, len, 33);
        len = push_b(buf, len, 61);
    } else if (op_id == 4) {
        len = push_b(buf, len, 60);
    } else if (op_id == 5) {
        len = push_b(buf, len, 60);
        len = push_b(buf, len, 61);
    } else if (op_id == 6) {
        len = push_b(buf, len, 62);
    } else if (op_id == 7) {
        len = push_b(buf, len, 62);
        len = push_b(buf, len, 61);
    } else if (op_id == 8) {
        len = push_b(buf, len, 43);
    } else if (op_id == 9) {
        len = push_b(buf, len, 45);
    } else if (op_id == 10) {
        len = push_b(buf, len, 42);
    } else if (op_id == 11) {
        len = push_b(buf, len, 47);
    } else {
        len = push_b(buf, len, 37);
    }
    return push_b(buf, len, 32);
}

static int64_t gen_expr(int64_t idx, int64_t *buf) {
    int64_t s = lcg_next((SEED_BASE + idx * SEED_STRIDE) & M31);
    int64_t n_terms = 7 + (idx % 14);
    int64_t edge_mode = (idx % 32 == 31) ? ((idx / 32) % 3 + 1) : 0;
    int64_t len = 0;
    int64_t depth = 0;

    for (int64_t t = 0; t < n_terms; ++t) {
        if (t > 0) {
            s = lcg_next(s);
            int64_t op_id = (s >> 8) % 13;
            if (edge_mode == 1 && t == n_terms - 1) {
                op_id = 11 + ((idx / 32) % 2);
            }
            len = push_binop(buf, len, op_id);
        }

        s = lcg_next(s);
        if (depth < 4 && t + 1 < n_terms && ((s >> 10) % 5) == 0) {
            len = push_b(buf, len, 40);
            depth += 1;
        }

        s = lcg_next(s);
        int64_t uroll = (s >> 12) % 8;
        if (uroll == 0) {
            len = push_b(buf, len, 45);
        } else if (uroll == 1 && edge_mode == 3) {
            len = push_b(buf, len, 45);
            len = push_b(buf, len, 45);
        } else if (uroll == 2) {
            len = push_b(buf, len, 43);
        }

        if (edge_mode == 1 && t == n_terms - 1) {
            len = push_b(buf, len, 40);
            len = push_uint(buf, len, 7);
            len = push_binop(buf, len, 9);
            len = push_uint(buf, len, 7);
            len = push_b(buf, len, 41);
        } else {
            s = lcg_next(s);
            int64_t val = 1 + ((s >> 8) % 999);
            if (((s >> 20) % 11) == 0) {
                val = 0;
            }
            len = push_uint(buf, len, val);
        }

        s = lcg_next(s);
        if (depth > 0 && ((s >> 11) % 3) == 0) {
            len = push_b(buf, len, 41);
            depth -= 1;
        }
    }

    while (depth > 0) {
        len = push_b(buf, len, 41);
        depth -= 1;
    }

    if (edge_mode == 2) {
        len = push_b(buf, len, 41);
    }
    return len;
}

static int64_t lex_expr(
    const int64_t *buf,
    int64_t len,
    int64_t *tok_k,
    int64_t *tok_v,
    int64_t *out_n
) {
    int64_t i = 0;
    int64_t n = 0;
    int64_t expect_operand = 1;

    while (i < len) {
        int64_t c = buf[i];
        if (c == 32 || c == 9) {
            i += 1;
            continue;
        }
        if (n >= MAX_TOKS) {
            *out_n = n;
            return STATUS_SYNTAX;
        }
        if (c >= 48 && c <= 57) {
            int64_t acc = 0;
            while (i < len && buf[i] >= 48 && buf[i] <= 57) {
                acc = wrap_s31(acc * 10 + (buf[i] - 48));
                i += 1;
            }
            tok_k[n] = TOK_NUM;
            tok_v[n] = acc;
            n += 1;
            expect_operand = 0;
            continue;
        }
        if (c == 40) {
            tok_k[n] = TOK_LPAREN;
            tok_v[n] = 0;
            n += 1;
            i += 1;
            expect_operand = 1;
        } else if (c == 41) {
            tok_k[n] = TOK_RPAREN;
            tok_v[n] = 0;
            n += 1;
            i += 1;
            expect_operand = 0;
        } else if (c == 124) {
            tok_k[n] = TOK_OR;
            tok_v[n] = 0;
            n += 1;
            i += 1;
            expect_operand = 1;
        } else if (c == 38) {
            tok_k[n] = TOK_AND;
            tok_v[n] = 0;
            n += 1;
            i += 1;
            expect_operand = 1;
        } else if (c == 61) {
            tok_k[n] = TOK_EQ;
            tok_v[n] = 0;
            n += 1;
            i += 1;
            expect_operand = 1;
        } else if (c == 33 && i + 1 < len && buf[i + 1] == 61) {
            tok_k[n] = TOK_NE;
            tok_v[n] = 0;
            n += 1;
            i += 2;
            expect_operand = 1;
        } else if (c == 60) {
            if (i + 1 < len && buf[i + 1] == 61) {
                tok_k[n] = TOK_LE;
                i += 2;
            } else {
                tok_k[n] = TOK_LT;
                i += 1;
            }
            tok_v[n] = 0;
            n += 1;
            expect_operand = 1;
        } else if (c == 62) {
            if (i + 1 < len && buf[i + 1] == 61) {
                tok_k[n] = TOK_GE;
                i += 2;
            } else {
                tok_k[n] = TOK_GT;
                i += 1;
            }
            tok_v[n] = 0;
            n += 1;
            expect_operand = 1;
        } else if (c == 43) {
            tok_k[n] = expect_operand ? TOK_UPLUS : TOK_ADD;
            tok_v[n] = 0;
            n += 1;
            i += 1;
            expect_operand = 1;
        } else if (c == 45) {
            tok_k[n] = expect_operand ? TOK_UMINUS : TOK_SUB;
            tok_v[n] = 0;
            n += 1;
            i += 1;
            expect_operand = 1;
        } else if (c == 42) {
            tok_k[n] = TOK_MUL;
            tok_v[n] = 0;
            n += 1;
            i += 1;
            expect_operand = 1;
        } else if (c == 47) {
            tok_k[n] = TOK_DIV;
            tok_v[n] = 0;
            n += 1;
            i += 1;
            expect_operand = 1;
        } else if (c == 37) {
            tok_k[n] = TOK_MOD;
            tok_v[n] = 0;
            n += 1;
            i += 1;
            expect_operand = 1;
        } else {
            *out_n = n;
            return STATUS_SYNTAX;
        }
    }

    *out_n = n;
    return STATUS_OK;
}

static int64_t shunting_yard(
    const int64_t *tok_k,
    const int64_t *tok_v,
    int64_t n_toks,
    int64_t *rpn_k,
    int64_t *rpn_v,
    int64_t *op_stk,
    int64_t *out_rpn
) {
    int64_t rpn_n = 0;
    int64_t op_sp = 0;

    for (int64_t i = 0; i < n_toks; ++i) {
        int64_t k = tok_k[i];
        int64_t v = tok_v[i];
        if (k == TOK_NUM) {
            rpn_k[rpn_n] = TOK_NUM;
            rpn_v[rpn_n] = v;
            rpn_n += 1;
        } else if (k == TOK_LPAREN) {
            op_stk[op_sp] = TOK_LPAREN;
            op_sp += 1;
        } else if (k == TOK_RPAREN) {
            int64_t found_lp = 0;
            while (op_sp > 0) {
                int64_t top = op_stk[op_sp - 1];
                op_sp -= 1;
                if (top == TOK_LPAREN) {
                    found_lp = 1;
                    break;
                }
                rpn_k[rpn_n] = top;
                rpn_v[rpn_n] = 0;
                rpn_n += 1;
            }
            if (!found_lp) {
                *out_rpn = rpn_n;
                return STATUS_SYNTAX;
            }
        } else {
            int64_t p_cur = op_prec(k);
            int64_t left = op_left_assoc(k);
            while (op_sp > 0) {
                int64_t top = op_stk[op_sp - 1];
                if (top == TOK_LPAREN) {
                    break;
                }
                int64_t p_top = op_prec(top);
                if (p_top > p_cur || (p_top == p_cur && left)) {
                    op_sp -= 1;
                    rpn_k[rpn_n] = top;
                    rpn_v[rpn_n] = 0;
                    rpn_n += 1;
                } else {
                    break;
                }
            }
            op_stk[op_sp] = k;
            op_sp += 1;
        }
    }

    while (op_sp > 0) {
        int64_t top = op_stk[op_sp - 1];
        op_sp -= 1;
        if (top == TOK_LPAREN) {
            *out_rpn = rpn_n;
            return STATUS_SYNTAX;
        }
        rpn_k[rpn_n] = top;
        rpn_v[rpn_n] = 0;
        rpn_n += 1;
    }

    *out_rpn = rpn_n;
    return STATUS_OK;
}

static int64_t eval_rpn(
    const int64_t *rpn_k,
    const int64_t *rpn_v,
    int64_t rpn_n,
    int64_t *val_stk,
    int64_t *out_val
) {
    int64_t vsp = 0;

    for (int64_t i = 0; i < rpn_n; ++i) {
        int64_t k = rpn_k[i];
        if (k == TOK_NUM) {
            val_stk[vsp] = rpn_v[i];
            vsp += 1;
        } else if (k == TOK_UPLUS || k == TOK_UMINUS) {
            if (vsp < 1) {
                *out_val = 0;
                return STATUS_SYNTAX;
            }
            if (k == TOK_UMINUS) {
                val_stk[vsp - 1] = wrap_s31(-val_stk[vsp - 1]);
            }
        } else {
            if (vsp < 2) {
                *out_val = 0;
                return STATUS_SYNTAX;
            }
            int64_t b = val_stk[vsp - 1];
            int64_t a = val_stk[vsp - 2];
            int64_t res = 0;
            if (k == TOK_OR) {
                res = (a != 0) ? a : b;
            } else if (k == TOK_AND) {
                res = (a != 0 && b != 0) ? a : 0;
            } else if (k == TOK_EQ) {
                res = (a == b) ? 1 : 0;
            } else if (k == TOK_NE) {
                res = (a != b) ? 1 : 0;
            } else if (k == TOK_LT) {
                res = (a < b) ? 1 : 0;
            } else if (k == TOK_LE) {
                res = (a <= b) ? 1 : 0;
            } else if (k == TOK_GT) {
                res = (a > b) ? 1 : 0;
            } else if (k == TOK_GE) {
                res = (a >= b) ? 1 : 0;
            } else if (k == TOK_ADD) {
                res = wrap_s31(a + b);
            } else if (k == TOK_SUB) {
                res = wrap_s31(a - b);
            } else if (k == TOK_MUL) {
                res = wrap_s31(a * b);
            } else if (k == TOK_DIV) {
                if (b == 0) {
                    *out_val = 0;
                    return STATUS_DIV0;
                }
                res = wrap_s31(trunc_div(a, b));
            } else {
                if (b == 0) {
                    *out_val = 0;
                    return STATUS_DIV0;
                }
                res = wrap_s31(trunc_rem(a, b));
            }
            val_stk[vsp - 2] = res;
            vsp -= 1;
        }
    }

    if (vsp != 1) {
        *out_val = 0;
        return STATUS_SYNTAX;
    }
    *out_val = val_stk[0];
    return STATUS_OK;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_exprs = (int64_t)BASE_EXPRS * scale;

    Workspace *ws = (Workspace *)calloc(1, sizeof(Workspace));
    if (ws == NULL) {
        return 1;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t idx = 0; idx < total_exprs; ++idx) {
        int64_t blen = gen_expr(idx, ws->buf);
        int64_t n_toks = 0;
        int64_t rpn_n = 0;
        int64_t val = 0;
        int64_t st = lex_expr(ws->buf, blen, ws->tok_k, ws->tok_v, &n_toks);
        if (st == STATUS_OK) {
            st = shunting_yard(
                ws->tok_k, ws->tok_v, n_toks, ws->rpn_k, ws->rpn_v, ws->op_stk, &rpn_n
            );
        }
        if (st == STATUS_OK) {
            st = eval_rpn(ws->rpn_k, ws->rpn_v, rpn_n, ws->val_stk, &val);
        }

        sum.total_bytes += blen;
        sum.total_tokens += n_toks;
        sum.total_rpn += rpn_n;
        if (st == STATUS_OK) {
            sum.ok_eval += 1;
            if (val != 0) {
                sum.truthy_count += 1;
            }
            sum.val_sum = wrap_s31(sum.val_sum + val);
        } else if (st == STATUS_DIV0) {
            sum.div0_count += 1;
        } else {
            sum.syn_err_count += 1;
        }
        sum.h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(sum.h, st), val), n_toks), rpn_n);
    }

    free(ws);

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_exprs);
    hf = fnv_i64(hf, sum.total_bytes);
    hf = fnv_i64(hf, sum.total_tokens);
    hf = fnv_i64(hf, sum.total_rpn);
    hf = fnv_i64(hf, sum.ok_eval);
    hf = fnv_i64(hf, sum.div0_count);
    hf = fnv_i64(hf, sum.syn_err_count);
    hf = fnv_i64(hf, sum.truthy_count);
    hf = fnv_i64(hf, sum.val_sum);

    int64_t ok = (sum.ok_eval + sum.div0_count + sum.syn_err_count == total_exprs &&
                  sum.ok_eval > 0 && sum.div0_count > 0 && sum.syn_err_count > 0)
                     ? 1
                     : 0;

    printf(
        "coreutils_expr_shunting_eval scale=%" PRId64 " exprs=%" PRId64
        " bytes=%" PRId64 " tokens=%" PRId64 " rpn=%" PRId64
        " ok_eval=%" PRId64 " div0=%" PRId64 " syn_err=%" PRId64
        " truthy=%" PRId64 " val_sum=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_exprs,
        sum.total_bytes,
        sum.total_tokens,
        sum.total_rpn,
        sum.ok_eval,
        sum.div0_count,
        sum.syn_err_count,
        sum.truthy_count,
        sum.val_sum,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
