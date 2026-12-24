/*
 * End-to-End Toy Imperative Language Compiler, Constant-Folding/DCE Pass,
 * Peephole Bytecode Optimizer, and Register-Machine VM Benchmark (C99 Reference).
 *
 * Pipeline per synthesized program (N * 32 programs; 1x: 32, 8x: 256):
 *   1. Deterministic imperative source synthesis (4 arithmetic/branch/loop kernels + fold blocks)
 *   2. Flat-array Lexer (packed 64-bit tokens: kind:5 | val; vars a..z -> r0..r25, temps r26..r63)
 *   3. Recursive-Descent / Precedence-Climbing Parser into flat 5-int AST arena
 *   4. AST Constant-Folding, Algebraic Simplification (x+0, x*1, x*0, x-0, x-x, x/1, --x) & DCE
 *   5. Flat Register-Bytecode Emitter (64-bit RISC words: op:5 | dst:12 | a:6 | imm32) + Peephole
 *   6. Register-Machine Bytecode Execution + 64-bit FNV-1a verification digest
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum TokKind {
    TK_LET = 1, TK_IF = 2, TK_ELSE = 3, TK_WHILE = 4, TK_RET = 5,
    TK_INT = 6, TK_IDENT = 7, TK_LPAR = 8, TK_RPAR = 9, TK_LBRC = 10,
    TK_RBRC = 11, TK_SEMI = 12, TK_ASSIGN = 13, TK_ADD = 14, TK_SUB = 15,
    TK_MUL = 16, TK_DIV = 17, TK_MOD = 18, TK_EQ = 19, TK_NE = 20,
    TK_LT = 21, TK_LE = 22, TK_GT = 23, TK_GE = 24, TK_EOF = 25
};

enum AstKind {
    AST_NOP = 0, AST_CONST = 1, AST_VAR = 2, AST_UNARY = 3, AST_BINOP = 4,
    AST_ASSIGN = 5, AST_IF = 6, AST_WHILE = 7, AST_RET = 8, AST_SEQ = 9
};

enum OpCode {
    OP_NOP = 0, OP_LOADI = 1, OP_MOV = 2, OP_NEG = 3,
    OP_ADD = 4, OP_SUB = 5, OP_MUL = 6, OP_DIV = 7, OP_MOD = 8,
    OP_EQ = 9, OP_NE = 10, OP_LT = 11, OP_LE = 12, OP_GT = 13, OP_GE = 14,
    OP_ADDI = 15, OP_SUBI = 16, OP_MULI = 17, OP_MODI = 18, OP_LTI = 19, OP_EQI = 20,
    OP_JMP = 21, OP_JZ = 22, OP_RET = 23
};

static const int TMP_BASE = 26;
static const int64_t IMM_BIAS = 2147483648LL;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline int64_t pack_tok(int kind, int64_t val) { return (int64_t)kind + (val << 5); }
static inline int64_t pack_inst(int op, int dst, int a, int64_t b) {
    return (int64_t)op + ((int64_t)dst << 5) + ((int64_t)a << 17) + ((b + IMM_BIAS) << 23);
}
static inline int inst_op(int64_t w) { return (int)(w & 31LL); }
static inline int inst_dst(int64_t w) { return (int)((w >> 5) & 4095LL); }
static inline int inst_a(int64_t w) { return (int)((w >> 17) & 63LL); }
static inline int64_t inst_b(int64_t w) { return (w >> 23) - IMM_BIAS; }

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}
static inline uint64_t fnv64_u32(uint64_t h, int64_t v) {
    uint32_t u = (uint32_t)((uint64_t)v & 0xFFFFFFFFULL);
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}
static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    return fnv64_u32(fnv64_u32(h, v), (int64_t)((uint64_t)v >> 32));
}
static inline int64_t lcg_next(int64_t s) { return (s * 1103515245LL + 12345LL) & 2147483647LL; }
static inline int64_t sdiv(int64_t a, int64_t b) { return (b == 0) ? 0 : (a / b); }
static inline int64_t smod(int64_t a, int64_t b) { return (b == 0) ? 0 : (a % b); }

typedef struct { uint8_t *data; int len; int cap; } ByteBuf;
typedef struct { int64_t *data; int len; int cap; } IntVec;

static void bb_init(ByteBuf *b, int cap) { b->data = (uint8_t *)malloc((size_t)cap); b->len = 0; b->cap = cap; }
static void bb_free(ByteBuf *b) { free(b->data); b->data = NULL; b->len = 0; b->cap = 0; }
static void bb_reserve(ByteBuf *b, int extra) {
    if (b->len + extra <= b->cap) return;
    int ncap = b->cap > 0 ? b->cap * 2 : 256;
    while (ncap < b->len + extra) ncap *= 2;
    b->data = (uint8_t *)realloc(b->data, (size_t)ncap);
    b->cap = ncap;
}
static void bb_str(ByteBuf *b, const char *s) {
    int n = (int)strlen(s);
    bb_reserve(b, n);
    memcpy(b->data + b->len, s, (size_t)n);
    b->len += n;
}
static void bb_int(ByteBuf *b, int64_t v) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%lld", (long long)v);
    if (n > 0) { bb_reserve(b, n); memcpy(b->data + b->len, tmp, (size_t)n); b->len += n; }
}

static void iv_init(IntVec *v, int cap) {
    v->data = (int64_t *)malloc((size_t)cap * sizeof(int64_t)); v->len = 0; v->cap = cap;
}
static void iv_free(IntVec *v) { free(v->data); v->data = NULL; v->len = 0; v->cap = 0; }
static inline void iv_push(IntVec *v, int64_t x) {
    if (v->len >= v->cap) {
        v->cap = v->cap > 0 ? v->cap * 2 : 128;
        v->data = (int64_t *)realloc(v->data, (size_t)v->cap * sizeof(int64_t));
    }
    v->data[v->len++] = x;
}
static inline int ast_push(IntVec *ns, int64_t k, int64_t d, int64_t a, int64_t b, int64_t c) {
    int id = ns->len / 5;
    iv_push(ns, k); iv_push(ns, d); iv_push(ns, a); iv_push(ns, b); iv_push(ns, c);
    return id;
}

/* --- Stage 0: Deterministic Imperative Program Synthesizer --- */

static void synth_prog(ByteBuf *b, int pid) {
    int64_t s0 = lcg_next(1337LL + (int64_t)pid * 7919LL);
    int64_t s1 = lcg_next(s0);
    int64_t s2 = lcg_next(s1);
    int64_t h1 = 3 + (s0 % 9), h2 = 2 + ((s0 >> 4) % 7), h3 = 4 + ((s0 >> 8) % 11);

    b->len = 0;
    bb_str(b, "let s=("); bb_int(b, h1); bb_str(b, "+"); bb_int(b, h2);
    bb_str(b, ")*"); bb_int(b, h3); bb_str(b, "- -("); bb_int(b, h2 + 1); bb_str(b, ")+(6/2);");

    int64_t sd = s1;
    for (int k = 0; k < 6; k++) {
        int64_t d = lcg_next(sd);
        int64_t c1 = 2 + (d % 13), c2 = 1 + ((d >> 5) % 11), c3 = 3 + ((d >> 10) % 9);
        sd = d;
        bb_str(b, "let w=("); bb_int(b, c1); bb_str(b, "+"); bb_int(b, c2); bb_str(b, ")*");
        bb_int(b, c3); bb_str(b, "-("); bb_int(b, c1); bb_str(b, "*0)+(0+"); bb_int(b, c2);
        bb_str(b, ");w=(w+0)*1-0;if("); bb_int(b, c1); bb_str(b, "+"); bb_int(b, c2);
        bb_str(b, "=="); bb_int(b, c1 + c2);
        bb_str(b, "){s=(s+w/1-(w-w))%1000000007;}else{s=s+"); bb_int(b, c3 * 111);
        bb_str(b, ";}if("); bb_int(b, c2); bb_str(b, "-"); bb_int(b, c2);
        bb_str(b, "){w=w*9+1;}else{w=w+(0*s);}w=w;");
    }

    int kind = pid % 4;
    if (kind == 0) {
        bb_str(b, "let x=("); bb_int(b, h1); bb_str(b, "*3+7)*1+0;let i=5-5;let m=");
        bb_int(b, 1700 + (s2 % 400)); bb_str(b, "+(4*0);while(i<m){x=(x*");
        bb_int(b, 17 + ((s2 >> 5) % 41)); bb_str(b, "+"); bb_int(b, 29 + ((s2 >> 10) % 83));
        bb_str(b, "+(i*0))%"); bb_int(b, 997 + ((s2 >> 15) % 500) * 2);
        bb_str(b, ";let t=(x+0)*1;if(t%3==0){s=(s+t*2-(t-t))%1000000007;}else{"
                  "if(t%2==0){s=(s+t/1+i)%1000000007;}else{s=(s+t*3+1)%1000000007;}}"
                  "t=t;i=i+1;}return (s+(0+x)-0)%1000000007;s=s+12345;");
    } else if (kind == 1) {
        int64_t st = 35 + (s2 % 65);
        bb_str(b, "let n="); bb_int(b, st); bb_str(b, "*1+0;let e=");
        bb_int(b, st + 115 + ((s2 >> 6) % 35));
        bb_str(b, "-(7-7);let k=0;while(3*2-6){k=k+999;}while(n<e){let c=n+0;let p=c*1;"
                  "while(c>1){if(c%2==0){c=(c/2)*1;}else{c=c*3+1+(n*0);}if(c>p){p=c-0;}"
                  "k=k+1;}s=(s+p+k/1)%1000000007;s=s;n=n+1;}return (s+k)%1000000007;k=0;");
    } else if (kind == 2) {
        bb_str(b, "let i=1*1;let m="); bb_int(b, 34 + (s2 % 8));
        bb_str(b, "+0;if(2*4!=8){s=42;}else{s=s+(3+4);}while(i<=m){let j=1;while(j<=m){let a=i*");
        bb_int(b, 3 + ((s2 >> 4) % 11)); bb_str(b, "+j+7;let b=j*"); bb_int(b, 5 + ((s2 >> 9) % 13));
        bb_str(b, "+i+3;while(b!=0){let r=(a%b)+(b*0);a=b*1;b=r-0;}if(a<=2){s=(s+i*j+1)%1000000007;}"
                  "else{s=(s+a*7-(i-i))%1000000007;}j=j+1;}i=i+1;}i=i;return (0+s)%1000000007;return 1;");
    } else {
        bb_str(b, "let u=1+0;let v=(2+"); bb_int(b, 1 + ((s2 >> 10) % 5));
        bb_str(b, ")*1;let k=0;let f="); bb_int(b, 30 + (s2 % 25));
        bb_str(b, "+(0*7);while(k<f){let t=(u+v+(k-k))%1000000007;u=v;v=t;k=k+1;}"
                  "s=(s+v)%1000000007;let c=3;let m="); bb_int(b, 1300 + ((s2 >> 5) % 300));
        bb_str(b, "-0;if(10/2==5){s=(s+17)%1000000007;}else{s=0;}while(c<=m){let d=3;let p=1;"
                  "while(d*d<=c){if(c%d==0){p=0;}d=d+2;}if(p==1){s=(s+c*3+1)%1000000007;}"
                  "c=c+2;}c=c;return (s/1)%1000000007;s=0;");
    }
}

/* --- Stage 1: Flat-Array Lexer --- */

static int kw_kind(const uint8_t *src, int off, int len) {
    if (len == 3 && memcmp(src + off, "let", 3) == 0) return TK_LET;
    if (len == 2 && memcmp(src + off, "if", 2) == 0) return TK_IF;
    if (len == 4 && memcmp(src + off, "else", 4) == 0) return TK_ELSE;
    if (len == 5 && memcmp(src + off, "while", 5) == 0) return TK_WHILE;
    if (len == 6 && memcmp(src + off, "return", 6) == 0) return TK_RET;
    return 0;
}

static int lex_prog(const ByteBuf *src, IntVec *toks) {
    toks->len = 0;
    int p = 0, n = src->len;
    const uint8_t *s = src->data;
    while (p < n) {
        uint8_t c = s[p];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') { p++; continue; }
        if (c >= '0' && c <= '9') {
            int64_t v = 0;
            while (p < n && s[p] >= '0' && s[p] <= '9') { v = v * 10 + (int64_t)(s[p] - '0'); p++; }
            iv_push(toks, pack_tok(TK_INT, v));
            continue;
        }
        if (c >= 'a' && c <= 'z') {
            int st = p;
            while (p < n && s[p] >= 'a' && s[p] <= 'z') p++;
            int kw = kw_kind(s, st, p - st);
            iv_push(toks, kw > 0 ? (int64_t)kw : pack_tok(TK_IDENT, (int64_t)(c - 'a')));
            continue;
        }
        uint8_t nx = (p + 1 < n) ? s[p + 1] : 0;
        if (c == '=' && nx == '=') { iv_push(toks, TK_EQ); p += 2; }
        else if (c == '!' && nx == '=') { iv_push(toks, TK_NE); p += 2; }
        else if (c == '<' && nx == '=') { iv_push(toks, TK_LE); p += 2; }
        else if (c == '>' && nx == '=') { iv_push(toks, TK_GE); p += 2; }
        else if (c == '(') { iv_push(toks, TK_LPAR); p++; }
        else if (c == ')') { iv_push(toks, TK_RPAR); p++; }
        else if (c == '{') { iv_push(toks, TK_LBRC); p++; }
        else if (c == '}') { iv_push(toks, TK_RBRC); p++; }
        else if (c == ';') { iv_push(toks, TK_SEMI); p++; }
        else if (c == '=') { iv_push(toks, TK_ASSIGN); p++; }
        else if (c == '+') { iv_push(toks, TK_ADD); p++; }
        else if (c == '-') { iv_push(toks, TK_SUB); p++; }
        else if (c == '*') { iv_push(toks, TK_MUL); p++; }
        else if (c == '/') { iv_push(toks, TK_DIV); p++; }
        else if (c == '%') { iv_push(toks, TK_MOD); p++; }
        else if (c == '<') { iv_push(toks, TK_LT); p++; }
        else if (c == '>') { iv_push(toks, TK_GT); p++; }
        else { return 0; }
    }
    iv_push(toks, TK_EOF);
    return 1;
}

/* --- Stage 2: Recursive-Descent / Precedence-Climbing Flat-Arena Parser --- */

typedef struct { const IntVec *toks; IntVec *ns; int pos; int ok; } Parser;

static inline int p_tk(const Parser *p) {
    return (p->pos < p->toks->len) ? (int)(p->toks->data[p->pos] & 31LL) : TK_EOF;
}
static inline int64_t p_val(const Parser *p) {
    return (p->pos < p->toks->len) ? (p->toks->data[p->pos] >> 5) : 0;
}
static inline void p_exp(Parser *p, int tk) {
    if (p->ok && p_tk(p) == tk) p->pos++;
    else p->ok = 0;
}

static int parse_seq(Parser *p, int end_tk);

static int parse_expr(Parser *p, int min_p) {
    if (!p->ok) return -1;
    int tk = p_tk(p);
    int lhs = -1;
    if (tk == TK_INT || tk == TK_IDENT) {
        int64_t v = p_val(p); p->pos++;
        lhs = ast_push(p->ns, tk == TK_INT ? AST_CONST : AST_VAR, v, -1, -1, -1);
    } else if (tk == TK_SUB) {
        p->pos++;
        int sub = parse_expr(p, 4);
        lhs = ast_push(p->ns, AST_UNARY, TK_SUB, sub, -1, -1);
    } else if (tk == TK_LPAR) {
        p->pos++;
        lhs = parse_expr(p, 1);
        p_exp(p, TK_RPAR);
    } else { p->ok = 0; return -1; }

    while (p->ok) {
        int op = p_tk(p);
        int pr = (op >= TK_EQ && op <= TK_GE) ? 1 : (op == TK_ADD || op == TK_SUB) ? 2
               : (op >= TK_MUL && op <= TK_MOD) ? 3 : 0;
        if (pr < min_p) break;
        p->pos++;
        int rhs = parse_expr(p, pr + 1);
        lhs = ast_push(p->ns, AST_BINOP, op, lhs, rhs, -1);
    }
    return lhs;
}

static int parse_stmt(Parser *p) {
    if (!p->ok) return -1;
    int tk = p_tk(p);
    if (tk == TK_LET || tk == TK_IDENT) {
        int is_let = (tk == TK_LET) ? 1 : 0;
        if (is_let) p->pos++;
        if (p_tk(p) != TK_IDENT) { p->ok = 0; return -1; }
        int64_t slot = p_val(p); p->pos++;
        p_exp(p, TK_ASSIGN);
        int e = parse_expr(p, 1);
        p_exp(p, TK_SEMI);
        return ast_push(p->ns, AST_ASSIGN, slot, e, is_let, -1);
    }
    if (tk == TK_IF || tk == TK_WHILE) {
        p->pos++; p_exp(p, TK_LPAR);
        int cond = parse_expr(p, 1);
        p_exp(p, TK_RPAR); p_exp(p, TK_LBRC);
        int tb = parse_seq(p, TK_RBRC);
        p_exp(p, TK_RBRC);
        if (tk == TK_WHILE) return ast_push(p->ns, AST_WHILE, 0, cond, tb, -1);
        int eb = -1;
        if (p->ok && p_tk(p) == TK_ELSE) {
            p->pos++; p_exp(p, TK_LBRC); eb = parse_seq(p, TK_RBRC); p_exp(p, TK_RBRC);
        }
        return ast_push(p->ns, AST_IF, 0, cond, tb, eb);
    }
    if (tk == TK_RET) {
        p->pos++;
        int e = parse_expr(p, 1);
        p_exp(p, TK_SEMI);
        return ast_push(p->ns, AST_RET, 0, e, -1, -1);
    }
    p->ok = 0;
    return -1;
}

static int parse_seq(Parser *p, int end_tk) {
    int head = -1, prev = -1;
    while (p->ok && p_tk(p) != end_tk && p_tk(p) != TK_EOF) {
        int st = parse_stmt(p);
        if (!p->ok) return -1;
        int cell = ast_push(p->ns, AST_SEQ, 0, st, -1, -1);
        if (head < 0) head = cell; else p->ns->data[prev * 5 + 3] = cell;
        prev = cell;
    }
    return head;
}

/* --- Stage 3: AST Constant-Folding, Algebraic Simplification & DCE Pass --- */

static int64_t eval_bin(int op, int64_t a, int64_t b) {
    switch (op) {
        case TK_ADD: return a + b;
        case TK_SUB: return a - b;
        case TK_MUL: return a * b;
        case TK_DIV: return sdiv(a, b);
        case TK_MOD: return smod(a, b);
        case TK_EQ:  return a == b ? 1 : 0;
        case TK_NE:  return a != b ? 1 : 0;
        case TK_LT:  return a < b ? 1 : 0;
        case TK_LE:  return a <= b ? 1 : 0;
        case TK_GT:  return a > b ? 1 : 0;
        default:     return a >= b ? 1 : 0;
    }
}

static int fold_expr(IntVec *ns, int id, int64_t *folded) {
    if (id < 0) return -1;
    int64_t *d = ns->data;
    int b = id * 5, k = (int)d[b];
    if (k == AST_UNARY) {
        int fa = fold_expr(ns, (int)d[b + 2], folded);
        int ka = (int)d[fa * 5];
        if (ka == AST_CONST) {
            d[b] = AST_CONST; d[b + 1] = -d[fa * 5 + 1]; d[b + 2] = -1; d[b + 3] = -1;
            (*folded)++; return id;
        }
        if (ka == AST_UNARY) { (*folded)++; return (int)d[fa * 5 + 2]; }
        d[b + 2] = fa;
        return id;
    }
    if (k == AST_BINOP) {
        int op = (int)d[b + 1];
        int fa = fold_expr(ns, (int)d[b + 2], folded);
        int fb = fold_expr(ns, (int)d[b + 3], folded);
        int ka = (int)d[fa * 5]; int64_t da = d[fa * 5 + 1];
        int kb = (int)d[fb * 5]; int64_t db = d[fb * 5 + 1];
        if (ka == AST_CONST && kb == AST_CONST && ((op != TK_DIV && op != TK_MOD) || db != 0)) {
            d[b] = AST_CONST; d[b + 1] = eval_bin(op, da, db); d[b + 2] = -1; d[b + 3] = -1;
            (*folded)++; return id;
        }
        if (((op == TK_ADD || op == TK_SUB) && kb == AST_CONST && db == 0) ||
            ((op == TK_MUL || op == TK_DIV) && kb == AST_CONST && db == 1)) { (*folded)++; return fa; }
        if ((op == TK_ADD && ka == AST_CONST && da == 0) ||
            (op == TK_MUL && ka == AST_CONST && da == 1)) { (*folded)++; return fb; }
        if ((op == TK_SUB && ka == AST_VAR && kb == AST_VAR && da == db) ||
            (op == TK_MUL && ((kb == AST_CONST && db == 0) || (ka == AST_CONST && da == 0)))) {
            d[b] = AST_CONST; d[b + 1] = 0; d[b + 2] = -1; d[b + 3] = -1;
            (*folded)++; return id;
        }
        d[b + 2] = fa; d[b + 3] = fb;
    }
    return id;
}

static int fold_stmt(IntVec *ns, int id, int64_t *folded) {
    if (id < 0) return -1;
    int64_t *d = ns->data;
    int b = id * 5, k = (int)d[b];
    if (k == AST_ASSIGN) {
        int fe = fold_expr(ns, (int)d[b + 2], folded);
        if (d[b + 3] == 0 && d[fe * 5] == AST_VAR && d[fe * 5 + 1] == d[b + 1]) {
            d[b] = AST_NOP; d[b + 1] = 0; d[b + 2] = -1; d[b + 3] = -1;
            (*folded)++; return id;
        }
        d[b + 2] = fe;
    } else if (k == AST_RET) {
        d[b + 2] = fold_expr(ns, (int)d[b + 2], folded);
    } else if (k == AST_IF) {
        int fc = fold_expr(ns, (int)d[b + 2], folded);
        if (d[fc * 5] == AST_CONST) {
            (*folded)++;
            int br = (d[fc * 5 + 1] != 0) ? (int)d[b + 3] : (int)d[b + 4];
            if (br >= 0) { int fb = fold_stmt(ns, br, folded); if (fb >= 0) return fb; }
            d[b] = AST_NOP; return id;
        }
        d[b + 2] = fc;
        d[b + 3] = fold_stmt(ns, (int)d[b + 3], folded);
        d[b + 4] = fold_stmt(ns, (int)d[b + 4], folded);
    } else if (k == AST_WHILE) {
        int fc = fold_expr(ns, (int)d[b + 2], folded);
        if (d[fc * 5] == AST_CONST && d[fc * 5 + 1] == 0) { d[b] = AST_NOP; (*folded)++; return id; }
        d[b + 2] = fc;
        d[b + 3] = fold_stmt(ns, (int)d[b + 3], folded);
    } else if (k == AST_SEQ) {
        for (int cur = id; cur >= 0;) {
            int cb = cur * 5;
            int fs = fold_stmt(ns, (int)d[cb + 2], folded);
            d[cb + 2] = fs;
            int nxt = (int)d[cb + 3];
            if (fs >= 0 && d[fs * 5] == AST_RET && nxt >= 0) {
                int dc = 0;
                for (int t = nxt; t >= 0; t = (int)d[t * 5 + 3]) dc++;
                d[cb + 3] = -1; (*folded) += dc; break;
            }
            cur = nxt;
        }
    }
    return id;
}

/* --- Stage 4: Flat 64-bit RISC Register-Bytecode Emitter + Single-Pass Peephole Optimizer --- */

static int emit_expr(const IntVec *ns, IntVec *code, int id, int tmp) {
    const int64_t *d = ns->data;
    int b = id * 5, k = (int)d[b];
    if (k == AST_VAR) return (int)d[b + 1];
    if (k == AST_CONST) { iv_push(code, pack_inst(OP_LOADI, tmp, 0, d[b + 1])); return tmp; }
    if (k == AST_UNARY) {
        int ra = emit_expr(ns, code, (int)d[b + 2], tmp);
        iv_push(code, pack_inst(OP_NEG, tmp, ra, 0)); return tmp;
    }
    int ra = emit_expr(ns, code, (int)d[b + 2], tmp);
    int rb = emit_expr(ns, code, (int)d[b + 3], ra == tmp ? tmp + 1 : tmp);
    iv_push(code, pack_inst((int)(d[b + 1] - 10), tmp, ra, rb));
    return tmp;
}

static void emit_stmt(const IntVec *ns, IntVec *code, int id) {
    if (id < 0) return;
    const int64_t *d = ns->data;
    int b = id * 5, k = (int)d[b];
    if (k == AST_ASSIGN) {
        int v = (int)d[b + 1], r = emit_expr(ns, code, (int)d[b + 2], TMP_BASE);
        if (r != v) iv_push(code, pack_inst(OP_MOV, v, r, 0));
    } else if (k == AST_RET) {
        int r = emit_expr(ns, code, (int)d[b + 2], TMP_BASE);
        iv_push(code, pack_inst(OP_RET, 0, r, 0));
    } else if (k == AST_IF) {
        int rc = emit_expr(ns, code, (int)d[b + 2], TMP_BASE);
        int je = code->len;
        iv_push(code, pack_inst(OP_JZ, 0, rc, 0));
        emit_stmt(ns, code, (int)d[b + 3]);
        if (d[b + 4] >= 0) {
            int jn = code->len;
            iv_push(code, pack_inst(OP_JMP, 0, 0, 0));
            code->data[je] = pack_inst(OP_JZ, code->len, rc, 0);
            emit_stmt(ns, code, (int)d[b + 4]);
            code->data[jn] = pack_inst(OP_JMP, code->len, 0, 0);
        } else { code->data[je] = pack_inst(OP_JZ, code->len, rc, 0); }
    } else if (k == AST_WHILE) {
        int lp_pc = code->len;
        int rc = emit_expr(ns, code, (int)d[b + 2], TMP_BASE);
        int jx = code->len;
        iv_push(code, pack_inst(OP_JZ, 0, rc, 0));
        emit_stmt(ns, code, (int)d[b + 3]);
        iv_push(code, pack_inst(OP_JMP, lp_pc, 0, 0));
        code->data[jx] = pack_inst(OP_JZ, code->len, rc, 0);
    } else if (k == AST_SEQ) {
        for (int cur = id; cur >= 0; cur = (int)d[cur * 5 + 3]) emit_stmt(ns, code, (int)d[cur * 5 + 2]);
    }
}

static inline int map_imm_op(int op) {
    switch (op) {
        case OP_ADD: return OP_ADDI; case OP_SUB: return OP_SUBI; case OP_MUL: return OP_MULI;
        case OP_MOD: return OP_MODI; case OP_LT:  return OP_LTI;  case OP_EQ:  return OP_EQI;
        default: return 0;
    }
}

static int64_t peephole_opt(IntVec *code, IntVec *out) {
    int n = code->len;
    int64_t *c = code->data;
    int64_t folded = 0;
    int *tg = (int *)calloc((size_t)(n + 1), sizeof(int));
    int *rm = (int *)malloc((size_t)(n + 1) * sizeof(int));

    for (int i = 0; i < n; i++) {
        int op = inst_op(c[i]);
        if (op == OP_JMP || op == OP_JZ) { int t = inst_dst(c[i]); if (t >= 0 && t <= n) tg[t] = 1; }
    }

    for (int i = 0; i < n; i++) {
        int64_t w = c[i];
        int op = inst_op(w), dst = inst_dst(w), a = inst_a(w);
        int64_t bv = inst_b(w);
        if (op == OP_MOV && dst == a) {
            c[i] = 0; folded++;
        } else if (op >= OP_LOADI && op <= OP_EQI && op != OP_MOV && dst >= TMP_BASE &&
                   i + 1 < n && !tg[i + 1]) {
            int64_t w2 = c[i + 1];
            int op2 = inst_op(w2), d2 = inst_dst(w2), a2 = inst_a(w2);
            int64_t b2 = inst_b(w2);
            if (op == OP_LOADI) {
                int iop = map_imm_op(op2);
                int64_t nw = -1;
                if (op2 == OP_MOV && a2 == dst) nw = pack_inst(OP_LOADI, d2, 0, bv);
                else if (op2 == OP_NEG && a2 == dst) nw = pack_inst(OP_LOADI, d2, 0, -bv);
                else if (op2 == OP_JZ && a2 == dst) nw = (bv == 0) ? pack_inst(OP_JMP, d2, 0, 0) : 0;
                else if (op2 >= OP_ADD && op2 <= OP_GE && b2 == dst && a2 != dst && iop > 0)
                    nw = pack_inst(iop, d2, a2, bv);
                else if (a2 == dst && b2 != dst && (op2 == OP_ADD || op2 == OP_MUL || op2 == OP_EQ))
                    nw = pack_inst(iop, d2, (int)b2, bv);
                if (nw >= 0) { c[i] = 0; c[i + 1] = nw; folded++; }
            } else if (op2 == OP_MOV && a2 == dst) {
                c[i] = pack_inst(op, d2, a, bv); c[i + 1] = 0; folded++;
            }
        }
    }

    int out_n = 0;
    for (int i = 0; i < n; i++) { rm[i] = out_n; if (inst_op(c[i]) != OP_NOP) out_n++; }
    rm[n] = out_n;
    out->len = 0;
    for (int i = 0; i < n; i++) {
        int64_t w = c[i];
        int op = inst_op(w);
        if (op == OP_NOP) continue;
        if (op == OP_JMP || op == OP_JZ) w = pack_inst(op, rm[inst_dst(w)], inst_a(w), 0);
        iv_push(out, w);
    }
    free(tg); free(rm);
    return folded;
}

/* --- Stage 5: Flat Register-Machine Bytecode Evaluator --- */

static int64_t exec_vm(const IntVec *code, int64_t *exec_cnt) {
    int64_t r[64];
    memset(r, 0, sizeof(r));
    int n = code->len, pc = 0;
    const int64_t *c = code->data;
    int64_t steps = 0, ret = 0;
    while (pc >= 0 && pc < n) {
        int64_t w = c[pc];
        int op = inst_op(w), dst = inst_dst(w), a = inst_a(w);
        int64_t bv = inst_b(w);
        steps++;
        switch (op) {
            case OP_LOADI: r[dst] = bv; pc++; break;
            case OP_MOV:   r[dst] = r[a]; pc++; break;
            case OP_NEG:   r[dst] = -r[a]; pc++; break;
            case OP_ADD:   r[dst] = r[a] + r[(int)bv]; pc++; break;
            case OP_SUB:   r[dst] = r[a] - r[(int)bv]; pc++; break;
            case OP_MUL:   r[dst] = r[a] * r[(int)bv]; pc++; break;
            case OP_DIV:   r[dst] = sdiv(r[a], r[(int)bv]); pc++; break;
            case OP_MOD:   r[dst] = smod(r[a], r[(int)bv]); pc++; break;
            case OP_EQ:    r[dst] = r[a] == r[(int)bv] ? 1 : 0; pc++; break;
            case OP_NE:    r[dst] = r[a] != r[(int)bv] ? 1 : 0; pc++; break;
            case OP_LT:    r[dst] = r[a] < r[(int)bv] ? 1 : 0; pc++; break;
            case OP_LE:    r[dst] = r[a] <= r[(int)bv] ? 1 : 0; pc++; break;
            case OP_GT:    r[dst] = r[a] > r[(int)bv] ? 1 : 0; pc++; break;
            case OP_GE:    r[dst] = r[a] >= r[(int)bv] ? 1 : 0; pc++; break;
            case OP_ADDI:  r[dst] = r[a] + bv; pc++; break;
            case OP_SUBI:  r[dst] = r[a] - bv; pc++; break;
            case OP_MULI:  r[dst] = r[a] * bv; pc++; break;
            case OP_MODI:  r[dst] = smod(r[a], bv); pc++; break;
            case OP_LTI:   r[dst] = r[a] < bv ? 1 : 0; pc++; break;
            case OP_EQI:   r[dst] = r[a] == bv ? 1 : 0; pc++; break;
            case OP_JMP:   pc = dst; break;
            case OP_JZ:    pc = r[a] == 0 ? dst : pc + 1; break;
            default:       ret = r[a]; *exec_cnt = steps; return ret;
        }
    }
    *exec_cnt = steps;
    return ret;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int nprogs = scale * 32;
    ByteBuf src;
    IntVec toks, ast, raw_code, opt_code;
    bb_init(&src, 4096); iv_init(&toks, 1024); iv_init(&ast, 4096);
    iv_init(&raw_code, 512); iv_init(&opt_code, 512);

    int64_t tot_toks = 0, tot_nodes = 0, tot_folded = 0, tot_exec = 0, acc_sum = 0;
    uint64_t h = FNV64_OFFSET;
    int ok_all = 1;

    for (int p = 0; p < nprogs; p++) {
        synth_prog(&src, p);
        int lex_ok = lex_prog(&src, &toks);
        int p_toks = toks.len - 1;
        ast.len = 0;
        Parser ps = {&toks, &ast, 0, lex_ok};
        int root = parse_seq(&ps, TK_EOF);
        int p_nodes = ast.len / 5;
        if (!ps.ok || p_tk(&ps) != TK_EOF) { ok_all = 0; continue; }

        int64_t f_ast = 0;
        root = fold_stmt(&ast, root, &f_ast);
        raw_code.len = 0;
        emit_stmt(&ast, &raw_code, root);
        if (raw_code.len < 1 || inst_op(raw_code.data[raw_code.len - 1]) != OP_RET) {
            iv_push(&raw_code, pack_inst(OP_LOADI, TMP_BASE, 0, 0));
            iv_push(&raw_code, pack_inst(OP_RET, 0, TMP_BASE, 0));
        }
        int64_t p_folded = f_ast + peephole_opt(&raw_code, &opt_code);
        int64_t p_exec = 0;
        int64_t ret_val = exec_vm(&opt_code, &p_exec);

        tot_toks += p_toks; tot_nodes += p_nodes; tot_folded += p_folded;
        tot_exec += p_exec; acc_sum += ret_val;
        h = fnv64_u32(fnv64_u32(fnv64_u32(h, p_toks), p_nodes), p_folded);
        for (int i = 0; i < opt_code.len; i++) h = fnv64_i64(h, opt_code.data[i]);
        h = fnv64_u32(fnv64_u32(h, p_exec), ret_val);
    }

    bb_free(&src); iv_free(&toks); iv_free(&ast); iv_free(&raw_code); iv_free(&opt_code);
    printf("bench=toy_compiler scale=%d programs=%d tokens=%lld ast_nodes=%lld folded_ops=%lld\n",
           scale, nprogs, (long long)tot_toks, (long long)tot_nodes, (long long)tot_folded);
    printf("result bytecode_exec=%lld acc_sum=%lld fnv64=%016llx\n",
           (long long)tot_exec, (long long)acc_sum, (unsigned long long)h);
    return ok_all ? 0 : 1;
}
