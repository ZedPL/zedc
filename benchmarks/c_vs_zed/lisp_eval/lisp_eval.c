/*
 * Arena-Based Mini-Lisp/Scheme S-Expression Lexer, Parser, Lexically-Scoped
 * Closure Evaluator & Cheney Copying GC Benchmark (C99 Reference).
 *
 * Parses and evaluates N * 64 rounds of Fibonacci, list-map/fold, Church
 * numerals, and metacircular list-reverse programs in a flat tagged-cell
 * two-space Cheney copying GC arena (1x: N=1, 8x: N=8).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_ROUNDS = 64,
    HALF_CAP = 2048,
    HEAP_SLOTS = HALF_CAP * 2,
    KSTK_CAP = 512,
    PSTK_CAP = 128,
    TOK_CAP = 1024,
    SRC_CAP = 1024,
    NIL = -1,
    TAG_INT = 1,
    TAG_SYM = 2,
    TAG_PAIR = 3,
    TAG_PRIM = 4,
    TAG_CLOS = 5,
    TAG_BOOL = 6,
    TAG_FWD = 7,
    TAG_BIND = 8,
    TK_LP = 1,
    TK_RP = 2,
    TK_INT = 3,
    TK_SYM = 4,
    TK_EOF = 5,
    K_IF = 1,
    K_BEGIN = 2,
    K_DEFINE = 3,
    K_APP_FN = 4,
    K_APP_ARGS = 5
};

static const int64_t SYM_QUOTE = 2995289047LL;
static const int64_t SYM_IF = 959999494LL;
static const int64_t SYM_LAMBDA = 2131063274LL;
static const int64_t SYM_DEFINE = 1788839250LL;
static const int64_t SYM_BEGIN = 1748273790LL;
static const int64_t SYM_TRUE = 1271456658LL;
static const int64_t SYM_FALSE = 1506343324LL;
static const int64_t SYM_NIL = 228849900LL;

static const int64_t PRIM_SYMS[12] = {
    772578730LL,   /* + */
    671913016LL,   /* - */
    789356349LL,   /* * */
    3848448840LL,  /* div */
    3751703171LL,  /* mod */
    940354920LL,   /* = */
    957132539LL,   /* < */
    3879754536LL,  /* cons */
    74733793LL,    /* car */
    4068248400LL,  /* cdr */
    4219208961LL,  /* null? */
    765103498LL    /* pair? */
};

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int i = 0; i < 8; i++) {
        h = fnv64_byte(h, (uint32_t)((u >> (i * 8)) & 0xFFu));
    }
    return h;
}

typedef struct {
    int64_t cells[HEAP_SLOTS * 3];
    int64_t kstk[KSTK_CAP * 5];
    int64_t pstk[PSTK_CAP * 2];
    int64_t toks[TOK_CAP * 2];
    int64_t space;
    int64_t hp;
    int64_t ksp;
    int64_t psp;
    int64_t ctrl;
    int64_t env;
    int64_t genv;
    int64_t r0;
    int64_t r1;
    int64_t r2;
    int64_t gc_count;
    int64_t last_live;
    int64_t peak_live;
} Vm;

static inline int64_t c_tag(const Vm *vm, int64_t p) { return vm->cells[p * 3]; }
static inline int64_t c_a(const Vm *vm, int64_t p) { return vm->cells[p * 3 + 1]; }
static inline int64_t c_b(const Vm *vm, int64_t p) { return vm->cells[p * 3 + 2]; }

static int64_t cheney_copy(Vm *vm, int64_t p, int64_t *free_p) {
    if (p < 0) return NIL;
    int64_t t = vm->cells[p * 3];
    if (t == TAG_FWD) return vm->cells[p * 3 + 1];
    int64_t dst = *free_p;
    *free_p = dst + 1;
    vm->cells[dst * 3] = t;
    vm->cells[dst * 3 + 1] = vm->cells[p * 3 + 1];
    vm->cells[dst * 3 + 2] = vm->cells[p * 3 + 2];
    vm->cells[p * 3] = TAG_FWD;
    vm->cells[p * 3 + 1] = dst;
    return dst;
}

static void cheney_gc(Vm *vm, int64_t *pa, int64_t *pb, int is_ptr_a, int is_ptr_b) {
    int64_t to_base = (1 - vm->space) * HALF_CAP;
    int64_t free_p = to_base;
    int64_t scan = to_base;

    vm->ctrl = cheney_copy(vm, vm->ctrl, &free_p);
    vm->env = cheney_copy(vm, vm->env, &free_p);
    vm->genv = cheney_copy(vm, vm->genv, &free_p);
    vm->r0 = cheney_copy(vm, vm->r0, &free_p);
    vm->r1 = cheney_copy(vm, vm->r1, &free_p);
    vm->r2 = cheney_copy(vm, vm->r2, &free_p);
    if (is_ptr_a) *pa = cheney_copy(vm, *pa, &free_p);
    if (is_ptr_b) *pb = cheney_copy(vm, *pb, &free_p);

    for (int64_t i = 0; i < vm->ksp; i++) {
        int64_t base = i * 5;
        int64_t kt = vm->kstk[base];
        if (kt != K_DEFINE) {
            vm->kstk[base + 1] = cheney_copy(vm, vm->kstk[base + 1], &free_p);
        }
        vm->kstk[base + 2] = cheney_copy(vm, vm->kstk[base + 2], &free_p);
        vm->kstk[base + 3] = cheney_copy(vm, vm->kstk[base + 3], &free_p);
        vm->kstk[base + 4] = cheney_copy(vm, vm->kstk[base + 4], &free_p);
    }
    for (int64_t i = 0; i < vm->psp; i++) {
        vm->pstk[i * 2] = cheney_copy(vm, vm->pstk[i * 2], &free_p);
        vm->pstk[i * 2 + 1] = cheney_copy(vm, vm->pstk[i * 2 + 1], &free_p);
    }

    while (scan < free_p) {
        int64_t t = vm->cells[scan * 3];
        if (t == TAG_PAIR || t == TAG_CLOS) {
            vm->cells[scan * 3 + 1] = cheney_copy(vm, vm->cells[scan * 3 + 1], &free_p);
            vm->cells[scan * 3 + 2] = cheney_copy(vm, vm->cells[scan * 3 + 2], &free_p);
        } else if (t == TAG_BIND) {
            vm->cells[scan * 3 + 2] = cheney_copy(vm, vm->cells[scan * 3 + 2], &free_p);
        }
        scan++;
    }

    vm->space = 1 - vm->space;
    vm->hp = free_p;
    vm->gc_count++;
    vm->last_live = free_p - to_base;
    if (vm->last_live > vm->peak_live) vm->peak_live = vm->last_live;
}

static int64_t alloc_cell(Vm *vm, int64_t tag, int64_t a, int64_t b) {
    int64_t limit = (vm->space + 1) * HALF_CAP;
    if (vm->hp >= limit) {
        int pa = (tag == TAG_PAIR || tag == TAG_CLOS);
        int pb = (tag == TAG_PAIR || tag == TAG_CLOS || tag == TAG_BIND);
        cheney_gc(vm, &a, &b, pa, pb);
    }
    int64_t p = vm->hp;
    vm->hp = p + 1;
    vm->cells[p * 3] = tag;
    vm->cells[p * 3 + 1] = a;
    vm->cells[p * 3 + 2] = b;
    return p;
}

static void init_genv(Vm *vm) {
    vm->ctrl = NIL;
    vm->env = NIL;
    vm->r0 = NIL;
    vm->r1 = NIL;
    vm->r2 = NIL;
    vm->ksp = 0;
    vm->psp = 0;
    vm->genv = alloc_cell(vm, TAG_PAIR, NIL, NIL);
    for (int i = 0; i < 12; i++) {
        int64_t pr = alloc_cell(vm, TAG_PRIM, i, 0);
        int64_t bd = alloc_cell(vm, TAG_BIND, PRIM_SYMS[i], pr);
        int64_t cur = c_a(vm, vm->genv);
        int64_t node = alloc_cell(vm, TAG_PAIR, bd, cur);
        vm->cells[vm->genv * 3 + 1] = node;
    }
}

static int is_space(int c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\r';
}

static int is_digit(int c) {
    return c >= '0' && c <= '9';
}

static int64_t lex_src(Vm *vm, const char *src, int64_t len) {
    int64_t pos = 0;
    int64_t ntok = 0;
    while (pos < len) {
        int c = (unsigned char)src[pos];
        if (is_space(c)) {
            pos++;
        } else if (c == ';') {
            while (pos < len && src[pos] != '\n') pos++;
        } else if (c == '(') {
            vm->toks[ntok * 2] = TK_LP;
            vm->toks[ntok * 2 + 1] = 0;
            ntok++;
            pos++;
        } else if (c == ')') {
            vm->toks[ntok * 2] = TK_RP;
            vm->toks[ntok * 2 + 1] = 0;
            ntok++;
            pos++;
        } else if (is_digit(c) || (c == '-' && pos + 1 < len && is_digit((unsigned char)src[pos + 1]))) {
            int neg = 0;
            if (c == '-') {
                neg = 1;
                pos++;
            }
            int64_t v = 0;
            while (pos < len && is_digit((unsigned char)src[pos])) {
                v = v * 10 + ((unsigned char)src[pos] - '0');
                pos++;
            }
            vm->toks[ntok * 2] = TK_INT;
            vm->toks[ntok * 2 + 1] = neg ? -v : v;
            ntok++;
        } else {
            uint32_t h = 2166136261u;
            while (pos < len) {
                int ch = (unsigned char)src[pos];
                if (is_space(ch) || ch == '(' || ch == ')' || ch == ';') break;
                h = (h ^ (uint32_t)ch) * 16777619u;
                pos++;
            }
            vm->toks[ntok * 2] = TK_SYM;
            vm->toks[ntok * 2 + 1] = (int64_t)h;
            ntok++;
        }
    }
    vm->toks[ntok * 2] = TK_EOF;
    vm->toks[ntok * 2 + 1] = 0;
    return ntok;
}

static void pstk_append(Vm *vm, int64_t val) {
    int64_t node = alloc_cell(vm, TAG_PAIR, val, NIL);
    int64_t top = vm->psp - 1;
    int64_t head = vm->pstk[top * 2];
    int64_t tail = vm->pstk[top * 2 + 1];
    if (head == NIL) {
        vm->pstk[top * 2] = node;
        vm->pstk[top * 2 + 1] = node;
    } else {
        vm->cells[tail * 3 + 2] = node;
        vm->pstk[top * 2 + 1] = node;
    }
}

static int64_t parse_program(Vm *vm, int64_t ntok) {
    vm->psp = 1;
    vm->pstk[0] = NIL;
    vm->pstk[1] = NIL;
    int64_t beg = alloc_cell(vm, TAG_SYM, SYM_BEGIN, 0);
    pstk_append(vm, beg);
    for (int64_t i = 0; i < ntok; i++) {
        int64_t tk = vm->toks[i * 2];
        int64_t tv = vm->toks[i * 2 + 1];
        if (tk == TK_LP) {
            vm->pstk[vm->psp * 2] = NIL;
            vm->pstk[vm->psp * 2 + 1] = NIL;
            vm->psp++;
        } else if (tk == TK_RP) {
            vm->psp--;
            int64_t lst = vm->pstk[vm->psp * 2];
            pstk_append(vm, lst);
        } else if (tk == TK_INT) {
            int64_t cell = alloc_cell(vm, TAG_INT, tv, 0);
            pstk_append(vm, cell);
        } else if (tk == TK_SYM) {
            int64_t cell = NIL;
            if (tv == SYM_TRUE) cell = alloc_cell(vm, TAG_BOOL, 1, 0);
            else if (tv == SYM_FALSE) cell = alloc_cell(vm, TAG_BOOL, 0, 0);
            else if (tv == SYM_NIL) cell = NIL;
            else cell = alloc_cell(vm, TAG_SYM, tv, 0);
            pstk_append(vm, cell);
        }
    }
    int64_t root = vm->pstk[0];
    vm->psp = 0;
    return root;
}

static int64_t env_lookup(const Vm *vm, int64_t env, int64_t sym) {
    int64_t cur = env;
    while (cur != NIL && cur != vm->genv) {
        int64_t bd = c_a(vm, cur);
        if (c_a(vm, bd) == sym) return c_b(vm, bd);
        cur = c_b(vm, cur);
    }
    int64_t g = c_a(vm, vm->genv);
    while (g != NIL) {
        int64_t bd = c_a(vm, g);
        if (c_a(vm, bd) == sym) return c_b(vm, bd);
        g = c_b(vm, g);
    }
    return NIL;
}

static void push_k(Vm *vm, int64_t kt, int64_t ka, int64_t kb, int64_t kc, int64_t kenv) {
    int64_t b = vm->ksp * 5;
    vm->kstk[b] = kt;
    vm->kstk[b + 1] = ka;
    vm->kstk[b + 2] = kb;
    vm->kstk[b + 3] = kc;
    vm->kstk[b + 4] = kenv;
    vm->ksp++;
}

static int apply_prim(Vm *vm, int64_t pid, int64_t rev_args) {
    int64_t v0 = NIL;
    int64_t v1 = NIL;
    if (rev_args != NIL) {
        int64_t next = c_b(vm, rev_args);
        if (next == NIL) {
            v0 = c_a(vm, rev_args);
        } else {
            v1 = c_a(vm, rev_args);
            v0 = c_a(vm, next);
        }
    }
    if (pid == 0) vm->ctrl = alloc_cell(vm, TAG_INT, c_a(vm, v0) + c_a(vm, v1), 0);
    else if (pid == 1) vm->ctrl = alloc_cell(vm, TAG_INT, c_a(vm, v0) - c_a(vm, v1), 0);
    else if (pid == 2) vm->ctrl = alloc_cell(vm, TAG_INT, c_a(vm, v0) * c_a(vm, v1), 0);
    else if (pid == 3) {
        int64_t d = c_a(vm, v1);
        vm->ctrl = alloc_cell(vm, TAG_INT, d != 0 ? c_a(vm, v0) / d : 0, 0);
    } else if (pid == 4) {
        int64_t d = c_a(vm, v1);
        vm->ctrl = alloc_cell(vm, TAG_INT, d != 0 ? c_a(vm, v0) % d : 0, 0);
    } else if (pid == 5) {
        int eq = (v0 == v1) || (v0 != NIL && v1 != NIL && c_tag(vm, v0) == c_tag(vm, v1) &&
                                c_a(vm, v0) == c_a(vm, v1));
        vm->ctrl = alloc_cell(vm, TAG_BOOL, eq ? 1 : 0, 0);
    } else if (pid == 6) {
        vm->ctrl = alloc_cell(vm, TAG_BOOL, c_a(vm, v0) < c_a(vm, v1) ? 1 : 0, 0);
    } else if (pid == 7) {
        vm->ctrl = alloc_cell(vm, TAG_PAIR, v0, v1);
    } else if (pid == 8) {
        vm->ctrl = (v0 != NIL) ? c_a(vm, v0) : NIL;
    } else if (pid == 9) {
        vm->ctrl = (v0 != NIL) ? c_b(vm, v0) : NIL;
    } else if (pid == 10) {
        vm->ctrl = alloc_cell(vm, TAG_BOOL, v0 == NIL ? 1 : 0, 0);
    } else {
        int isp = (v0 != NIL && c_tag(vm, v0) == TAG_PAIR);
        vm->ctrl = alloc_cell(vm, TAG_BOOL, isp ? 1 : 0, 0);
    }
    return 1;
}

static int apply_fn(Vm *vm, int64_t fn_val, int64_t rev_args) {
    if (c_tag(vm, fn_val) == TAG_PRIM) {
        return apply_prim(vm, c_a(vm, fn_val), rev_args);
    }
    /* Closure: reverse args into vm->r1, then bind params onto clos.env in vm->r2 */
    vm->r0 = fn_val;
    vm->r1 = NIL;
    vm->r2 = rev_args;
    while (vm->r2 != NIL) {
        int64_t item = c_a(vm, vm->r2);
        vm->r2 = c_b(vm, vm->r2);
        vm->r1 = alloc_cell(vm, TAG_PAIR, item, vm->r1);
    }
    int64_t code = c_a(vm, vm->r0);
    vm->r2 = c_b(vm, vm->r0); /* new env starts at closure's captured lexical env */
    int64_t params = c_a(vm, code);
    vm->ctrl = params;
    while (vm->ctrl != NIL && vm->r1 != NIL) {
        int64_t sym_id = c_a(vm, c_a(vm, vm->ctrl));
        int64_t arg_v = c_a(vm, vm->r1);
        vm->ctrl = c_b(vm, vm->ctrl);
        vm->r1 = c_b(vm, vm->r1);
        int64_t bd = alloc_cell(vm, TAG_BIND, sym_id, arg_v);
        vm->r2 = alloc_cell(vm, TAG_PAIR, bd, vm->r2);
    }
    vm->ctrl = c_b(vm, c_a(vm, vm->r0)); /* body expr */
    vm->env = vm->r2;
    vm->r0 = NIL;
    vm->r1 = NIL;
    vm->r2 = NIL;
    return 0; /* EVAL */
}

static int64_t eval_program(Vm *vm, int64_t root) {
    vm->ctrl = root;
    vm->env = vm->genv;
    vm->ksp = 0;
    int mode = 0; /* 0 = EVAL, 1 = APPLY_K */

    while (1) {
        if (mode == 0) {
            int64_t e = vm->ctrl;
            if (e == NIL) {
                mode = 1;
            } else {
                int64_t t = c_tag(vm, e);
                if (t == TAG_INT || t == TAG_BOOL || t == TAG_PRIM || t == TAG_CLOS) {
                    mode = 1;
                } else if (t == TAG_SYM) {
                    vm->ctrl = env_lookup(vm, vm->env, c_a(vm, e));
                    mode = 1;
                } else {
                    int64_t hd = c_a(vm, e);
                    int64_t rest = c_b(vm, e);
                    if (hd != NIL && c_tag(vm, hd) == TAG_SYM) {
                        int64_t s = c_a(vm, hd);
                        if (s == SYM_QUOTE) {
                            vm->ctrl = c_a(vm, rest);
                            mode = 1;
                            continue;
                        } else if (s == SYM_IF) {
                            int64_t cond_e = c_a(vm, rest);
                            int64_t r1 = c_b(vm, rest);
                            int64_t then_e = c_a(vm, r1);
                            int64_t else_e = c_a(vm, c_b(vm, r1));
                            push_k(vm, K_IF, then_e, else_e, NIL, vm->env);
                            vm->ctrl = cond_e;
                            continue;
                        } else if (s == SYM_LAMBDA) {
                            int64_t params = c_a(vm, rest);
                            int64_t body = c_a(vm, c_b(vm, rest));
                            int64_t code = alloc_cell(vm, TAG_PAIR, params, body);
                            vm->ctrl = alloc_cell(vm, TAG_CLOS, code, vm->env);
                            mode = 1;
                            continue;
                        } else if (s == SYM_DEFINE) {
                            int64_t sym_id = c_a(vm, c_a(vm, rest));
                            int64_t val_e = c_a(vm, c_b(vm, rest));
                            push_k(vm, K_DEFINE, sym_id, NIL, NIL, vm->env);
                            vm->ctrl = val_e;
                            continue;
                        } else if (s == SYM_BEGIN) {
                            if (rest == NIL) {
                                vm->ctrl = NIL;
                                mode = 1;
                            } else if (c_b(vm, rest) == NIL) {
                                vm->ctrl = c_a(vm, rest);
                            } else {
                                push_k(vm, K_BEGIN, c_b(vm, rest), NIL, NIL, vm->env);
                                vm->ctrl = c_a(vm, rest);
                            }
                            continue;
                        }
                    }
                    push_k(vm, K_APP_FN, rest, NIL, NIL, vm->env);
                    vm->ctrl = hd;
                }
            }
        } else {
            if (vm->ksp == 0) {
                int64_t res = vm->ctrl;
                return (res != NIL && c_tag(vm, res) == TAG_INT) ? c_a(vm, res) : 0;
            }
            vm->ksp--;
            int64_t b = vm->ksp * 5;
            int64_t kt = vm->kstk[b];
            int64_t ka = vm->kstk[b + 1];
            int64_t kb = vm->kstk[b + 2];
            int64_t kc = vm->kstk[b + 3];
            int64_t kenv = vm->kstk[b + 4];
            if (kt == K_IF) {
                int truthy = !(vm->ctrl != NIL && c_tag(vm, vm->ctrl) == TAG_BOOL &&
                               c_a(vm, vm->ctrl) == 0);
                vm->ctrl = truthy ? ka : kb;
                vm->env = kenv;
                mode = 0;
            } else if (kt == K_BEGIN) {
                if (c_b(vm, ka) == NIL) {
                    vm->ctrl = c_a(vm, ka);
                    vm->env = kenv;
                    mode = 0;
                } else {
                    push_k(vm, K_BEGIN, c_b(vm, ka), NIL, NIL, kenv);
                    vm->ctrl = c_a(vm, ka);
                    vm->env = kenv;
                    mode = 0;
                }
            } else if (kt == K_DEFINE) {
                int64_t bd = alloc_cell(vm, TAG_BIND, ka, vm->ctrl);
                int64_t cur = c_a(vm, vm->genv);
                int64_t node = alloc_cell(vm, TAG_PAIR, bd, cur);
                vm->cells[vm->genv * 3 + 1] = node;
                mode = 1;
            } else if (kt == K_APP_FN) {
                if (ka == NIL) {
                    mode = apply_fn(vm, vm->ctrl, NIL);
                } else {
                    push_k(vm, K_APP_ARGS, vm->ctrl, NIL, c_b(vm, ka), kenv);
                    vm->ctrl = c_a(vm, ka);
                    vm->env = kenv;
                    mode = 0;
                }
            } else {
                vm->r0 = ka;
                vm->r1 = kc;
                vm->r2 = kenv;
                int64_t nrev = alloc_cell(vm, TAG_PAIR, vm->ctrl, kb);
                int64_t fn_v = vm->r0;
                int64_t rem = vm->r1;
                int64_t ev = vm->r2;
                vm->r0 = NIL;
                vm->r1 = NIL;
                vm->r2 = NIL;
                if (rem == NIL) {
                    mode = apply_fn(vm, fn_v, nrev);
                } else {
                    push_k(vm, K_APP_ARGS, fn_v, nrev, c_b(vm, rem), ev);
                    vm->ctrl = c_a(vm, rem);
                    vm->env = ev;
                    mode = 0;
                }
            }
        }
    }
}

static int64_t run_program(Vm *vm, const char *src) {
    init_genv(vm);
    int64_t ntok = lex_src(vm, src, (int64_t)strlen(src));
    int64_t root = parse_program(vm, ntok);
    return eval_program(vm, root);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int v = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        v = v * 10 + (*p - '0');
    }
    return v > 0 ? v : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int rounds = scale * BASE_ROUNDS;

    Vm *vm = (Vm *)calloc(1, sizeof(Vm));
    if (!vm) return 1;

    int64_t fib_sum = 0;
    int64_t mf_sum = 0;
    int64_t ch_sum = 0;
    int64_t rev_sum = 0;
    uint64_t h = FNV64_OFFSET;
    char buf[SRC_CAP];

    for (int r = 0; r < rounds; r++) {
        int n_fib = 10 + (r % 3);
        snprintf(buf, sizeof(buf),
                 "(define fib (lambda (n) (if (< n 2) n (+ (fib (- n 1)) (fib (- n 2))))))"
                 " (fib %d)",
                 n_fib);
        int64_t r_fib = run_program(vm, buf);

        int a = 2 + (r % 5);
        int b = 1 + (r % 7);
        snprintf(buf, sizeof(buf),
                 "(define mklist (lambda (n acc) (if (= n 0) acc (mklist (- n 1) (cons n acc)))))"
                 " (define map (lambda (f xs) (if (null? xs) nil (cons (f (car xs)) (map f (cdr xs))))))"
                 " (define fold (lambda (f acc xs) (if (null? xs) acc (fold f (f acc (car xs)) (cdr xs)))))"
                 " (define make-lin (lambda (a b) (lambda (x) (+ (* a x) b))))"
                 " (fold (lambda (acc x) (+ acc x)) 0 (map (make-lin %d %d) (mklist 24 nil)))",
                 a, b);
        int64_t r_mf = run_program(vm, buf);

        int k_ch = 2 + (r % 4);
        snprintf(buf, sizeof(buf),
                 "(define zero (lambda (f) (lambda (x) x)))"
                 " (define succ (lambda (n) (lambda (f) (lambda (x) (f ((n f) x))))))"
                 " (define add (lambda (m n) (lambda (f) (lambda (x) ((m f) ((n f) x))))))"
                 " (define mul (lambda (m n) (lambda (f) (m (n f)))))"
                 " (define to-int (lambda (n) ((n (lambda (x) (+ x 1))) 0)))"
                 " (define c1 (succ zero)) (define c2 (succ c1)) (define c3 (succ c2))"
                 " (define c4 (add c2 c2)) (define c5 (add c2 c3))"
                 " (to-int (add (mul c%d c5) (mul c3 c3)))",
                 k_ch);
        int64_t r_ch = run_program(vm, buf);

        int k_rev = 1 + (r % 9);
        snprintf(buf, sizeof(buf),
                 "(define rev (lambda (xs acc) (if (null? xs) acc (rev (cdr xs) (cons (car xs) acc)))))"
                 " (define meval (lambda (e) (if (pair? e)"
                 " (if (= (car e) 1) (car (cdr e))"
                 " (if (= (car e) 2) (rev (meval (car (cdr e))) nil)"
                 " (if (= (car e) 3) (cons (meval (car (cdr e))) (meval (car (cdr (cdr e)))))"
                 " (car (meval (car (cdr e))))))) e)))"
                 " (define wsum (lambda (xs w acc) (if (null? xs) acc"
                 " (wsum (cdr xs) (+ w 1) (+ acc (* w (car xs)))))))"
                 " (wsum (meval (quote (2 (3 %d (2 (1 (1 2 3 4 5 6 7 8))))))) 1 0)",
                 k_rev);
        int64_t r_rev = run_program(vm, buf);

        fib_sum += r_fib;
        mf_sum += r_mf;
        ch_sum += r_ch;
        rev_sum += r_rev;
        h = fnv64_i64(h, r_fib);
        h = fnv64_i64(h, r_mf);
        h = fnv64_i64(h, r_ch);
        h = fnv64_i64(h, r_rev);
    }

    int64_t dummy_a = NIL;
    int64_t dummy_b = NIL;
    cheney_gc(vm, &dummy_a, &dummy_b, 0, 0);
    h = fnv64_i64(h, vm->gc_count);
    h = fnv64_i64(h, vm->last_live);

    printf("lisp_eval scale=%d rounds=%d arena_half=%d\n", scale, rounds, HALF_CAP);
    printf("eval fib=%lld map_fold=%lld church=%lld rev=%lld\n",
           (long long)fib_sum, (long long)mf_sum, (long long)ch_sum, (long long)rev_sum);
    printf("gc collections=%lld live_cells=%lld peak_live=%lld fnv64=%016llx\n",
           (long long)vm->gc_count, (long long)vm->last_live, (long long)vm->peak_live,
           (unsigned long long)h);

    free(vm);
    return 0;
}
