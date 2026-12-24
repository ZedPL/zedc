/*
 * Warren Abstract Machine (WAM) Prolog Bytecode Interpreter (C99 Reference).
 *
 * Implements a tagged-cell heap term representation (REF, STR, FUN, CON, LIS),
 * iterative Push-Down List (PDL) unification, trail stack with unwinding,
 * environment frames with choice-point stack protection, and choice-point
 * backtracking. Executes compiled WAM bytecode for append/3, split3/4,
 * split_zip/2 (compound pair/2 structures), and N-Queens (N=6, 7, 8) all-solutions
 * proof queries, producing 100% byte-for-byte identical stdout and 64-bit FNV-1a
 * digest against Pure-Zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    TAG_REF = 0,
    TAG_STR = 1,
    TAG_FUN = 2,
    TAG_CON = 3,
    TAG_LIS = 4,

    OP_ALLOCATE = 1,
    OP_DEALLOCATE = 2,
    OP_CALL = 3,
    OP_EXECUTE = 4,
    OP_PROCEED = 5,
    OP_TRY_ME_ELSE = 6,
    OP_RETRY_ME_ELSE = 7,
    OP_TRUST_ME = 8,
    OP_PUT_VAR = 9,
    OP_PUT_VAL = 10,
    OP_PUT_CON = 11,
    OP_PUT_LIST = 12,
    OP_PUT_STR = 13,
    OP_GET_VAR = 14,
    OP_GET_VAL = 15,
    OP_GET_CON = 16,
    OP_GET_LIST = 17,
    OP_GET_STR = 18,
    OP_UNIFY_VAR = 19,
    OP_UNIFY_VAL = 20,
    OP_UNIFY_CON = 21,
    OP_NEQ_DIAG = 22,
    OP_ADD1 = 23,

    H_CAP = 32768,
    T_CAP = 8192,
    E_CAP = 16384,
    B_CAP = 16384,
    P_CAP = 2048,
    X_CAP = 16,

    PC_APPEND = 0,
    PC_SELECT = 12,
    PC_SAFE = 25,
    PC_QUEENS = 35,
    PC_ZIP_PAIR = 58,
    PC_SPLIT3 = 77,
    PC_SPLIT_ZIP = 89,
    PROG_INSNS = 100
};

typedef struct {
    int64_t heap[H_CAP];
    int64_t trail[T_CAP];
    int64_t xreg[X_CAP];
    int64_t env[E_CAP];
    int64_t cps[B_CAP];
    int64_t pdl[P_CAP];
    int64_t h;
    int64_t tr;
    int64_t e;
    int64_t etop;
    int64_t b;
    int64_t btop;
    int64_t hb;
    int64_t pc;
    int64_t cp;
    int64_t s;
    int64_t mode;
    int64_t ok;
    int64_t halted;
    int64_t steps;
    int64_t unifys;
    int64_t backtracks;
    int64_t trails;
    int64_t max_h;
} Wam;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static void fnv_u32_le(Fnv64 *f, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t x = (uint64_t)(f->lo ^ ((v >> (k * 8)) & 255U));
        uint64_t plo = x * 435ULL;
        uint64_t hi = (uint64_t)f->hi * 435ULL + (plo >> 32) + ((x & 16777215ULL) << 8);
        f->hi = (uint32_t)(hi & 0xFFFFFFFFULL);
        f->lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    }
}

static int64_t deref(const int64_t *heap, int64_t a) {
    for (;;) {
        int64_t cell = heap[a];
        if ((cell & 7) != TAG_REF) {
            return a;
        }
        int64_t nxt = cell >> 3;
        if (nxt == a) {
            return a;
        }
        a = nxt;
    }
}

static void bind_cell(Wam *vm, int64_t a, int64_t cell) {
    vm->heap[a] = cell;
    if (a < vm->hb) {
        vm->trail[vm->tr++] = a;
        vm->trails++;
    }
}

static int64_t get_slot(const Wam *vm, int64_t slot, int64_t is_y) {
    return is_y ? vm->env[vm->e + 3 + slot] : vm->xreg[slot];
}

static void set_slot(Wam *vm, int64_t slot, int64_t is_y, int64_t val) {
    if (is_y) {
        vm->env[vm->e + 3 + slot] = val;
    } else {
        vm->xreg[slot] = val;
    }
}

static int unify(Wam *vm, int64_t a0, int64_t b0) {
    vm->unifys++;
    int64_t ptop = 2;
    vm->pdl[0] = a0;
    vm->pdl[1] = b0;
    while (ptop > 0) {
        ptop -= 2;
        int64_t d1 = deref(vm->heap, vm->pdl[ptop]);
        int64_t d2 = deref(vm->heap, vm->pdl[ptop + 1]);
        if (d1 == d2) {
            continue;
        }
        int64_t c1 = vm->heap[d1];
        int64_t t1 = c1 & 7;
        int64_t c2 = vm->heap[d2];
        int64_t t2 = c2 & 7;
        if (t1 == TAG_REF && t2 == TAG_REF) {
            if (d1 > d2) {
                bind_cell(vm, d1, (d2 << 3) | TAG_REF);
            } else {
                bind_cell(vm, d2, (d1 << 3) | TAG_REF);
            }
        } else if (t1 == TAG_REF) {
            bind_cell(vm, d1, (d2 << 3) | TAG_REF);
        } else if (t2 == TAG_REF) {
            bind_cell(vm, d2, (d1 << 3) | TAG_REF);
        } else if (t1 != t2) {
            return 0;
        } else if (t1 == TAG_CON) {
            if (c1 != c2) {
                return 0;
            }
        } else if (t1 == TAG_LIS) {
            int64_t v1 = c1 >> 3;
            int64_t v2 = c2 >> 3;
            vm->pdl[ptop] = v1;
            vm->pdl[ptop + 1] = v2;
            vm->pdl[ptop + 2] = v1 + 1;
            vm->pdl[ptop + 3] = v2 + 1;
            ptop += 4;
        } else if (t1 == TAG_STR) {
            int64_t v1 = c1 >> 3;
            int64_t v2 = c2 >> 3;
            if (vm->heap[v1] != vm->heap[v2]) {
                return 0;
            }
            int64_t ar = (vm->heap[v1] >> 3) & 15;
            for (int64_t k = 0; k < ar; k++) {
                vm->pdl[ptop] = v1 + 1 + k;
                vm->pdl[ptop + 1] = v2 + 1 + k;
                ptop += 2;
            }
        } else {
            return 0;
        }
    }
    return 1;
}

static void fail_step(Wam *vm) {
    vm->backtracks++;
    if (vm->b < 0) {
        vm->ok = 0;
        vm->halted = 1;
    } else {
        vm->pc = vm->cps[vm->b + 1];
        vm->ok = 1;
    }
}

static void restore_cp(Wam *vm, int pop_cp, int64_t next_alt) {
    int64_t b = vm->b;
    int64_t prev_b = vm->cps[b + 0];
    int64_t saved_e = vm->cps[b + 2];
    int64_t saved_etop = vm->cps[b + 3];
    int64_t saved_cp = vm->cps[b + 4];
    int64_t saved_tr = vm->cps[b + 5];
    int64_t saved_h = vm->cps[b + 6];
    int64_t nargs = vm->cps[b + 7];
    while (vm->tr > saved_tr) {
        vm->tr--;
        int64_t a = vm->trail[vm->tr];
        vm->heap[a] = (a << 3) | TAG_REF;
    }
    for (int64_t i = 0; i < nargs; i++) {
        vm->xreg[i] = vm->cps[b + 8 + i];
    }
    vm->e = saved_e;
    vm->etop = saved_etop;
    vm->cp = saved_cp;
    vm->h = saved_h;
    if (pop_cp) {
        vm->btop = b;
        vm->b = prev_b;
        vm->hb = (prev_b >= 0) ? vm->cps[prev_b + 6] : 0;
    } else {
        vm->cps[b + 1] = next_alt;
    }
}

static void step_vm(Wam *vm, const int64_t *code) {
    int64_t base = vm->pc * 4;
    int64_t op = code[base + 0];
    int64_t a = code[base + 1];
    int64_t b = code[base + 2];
    int64_t c = code[base + 3];
    vm->steps++;

    if (op == OP_ALLOCATE) {
        int64_t ne = vm->etop;
        vm->env[ne + 0] = vm->e;
        vm->env[ne + 1] = vm->cp;
        vm->env[ne + 2] = a;
        vm->e = ne;
        vm->etop = ne + 3 + a;
        vm->pc++;
    } else if (op == OP_DEALLOCATE) {
        int64_t ce = vm->env[vm->e + 0];
        int64_t scp = vm->env[vm->e + 1];
        int64_t e_end = (ce >= 0) ? (ce + 3 + vm->env[ce + 2]) : 0;
        int64_t b_end = (vm->b >= 0) ? vm->cps[vm->b + 3] : 0;
        vm->e = ce;
        vm->cp = scp;
        vm->etop = (e_end > b_end) ? e_end : b_end;
        vm->pc++;
    } else if (op == OP_CALL) {
        vm->cp = vm->pc + 1;
        vm->pc = a;
    } else if (op == OP_EXECUTE) {
        vm->pc = a;
    } else if (op == OP_PROCEED) {
        vm->pc = vm->cp;
    } else if (op == OP_TRY_ME_ELSE) {
        int64_t nb = vm->btop;
        vm->cps[nb + 0] = vm->b;
        vm->cps[nb + 1] = a;
        vm->cps[nb + 2] = vm->e;
        vm->cps[nb + 3] = vm->etop;
        vm->cps[nb + 4] = vm->cp;
        vm->cps[nb + 5] = vm->tr;
        vm->cps[nb + 6] = vm->h;
        vm->cps[nb + 7] = b;
        for (int64_t i = 0; i < b; i++) {
            vm->cps[nb + 8 + i] = vm->xreg[i];
        }
        vm->b = nb;
        vm->btop = nb + 8 + b;
        vm->hb = vm->h;
        vm->pc++;
    } else if (op == OP_RETRY_ME_ELSE) {
        restore_cp(vm, 0, a);
        vm->pc++;
    } else if (op == OP_TRUST_ME) {
        restore_cp(vm, 1, 0);
        vm->pc++;
    } else if (op == OP_PUT_VAR) {
        int64_t ha = vm->h++;
        vm->heap[ha] = (ha << 3) | TAG_REF;
        vm->xreg[a] = ha;
        set_slot(vm, b, c, ha);
        vm->pc++;
    } else if (op == OP_PUT_VAL) {
        vm->xreg[a] = get_slot(vm, b, c);
        vm->pc++;
    } else if (op == OP_PUT_CON) {
        int64_t ha = vm->h++;
        vm->heap[ha] = (b << 3) | TAG_CON;
        vm->xreg[a] = ha;
        vm->pc++;
    } else if (op == OP_PUT_LIST) {
        int64_t ha = vm->h++;
        vm->heap[ha] = ((ha + 1) << 3) | TAG_LIS;
        vm->xreg[a] = ha;
        vm->mode = 1;
        vm->pc++;
    } else if (op == OP_PUT_STR) {
        int64_t ha = vm->h;
        vm->heap[ha] = ((ha + 1) << 3) | TAG_STR;
        vm->heap[ha + 1] = (((b * 16 + c) << 3) | TAG_FUN);
        vm->xreg[a] = ha;
        vm->h = ha + 2;
        vm->mode = 1;
        vm->pc++;
    } else if (op == OP_GET_VAR) {
        set_slot(vm, b, c, vm->xreg[a]);
        vm->pc++;
    } else if (op == OP_GET_VAL) {
        if (unify(vm, vm->xreg[a], get_slot(vm, b, c))) {
            vm->pc++;
        } else {
            fail_step(vm);
        }
    } else if (op == OP_GET_CON) {
        int64_t d = deref(vm->heap, vm->xreg[a]);
        int64_t cell = vm->heap[d];
        int64_t t = cell & 7;
        if (t == TAG_REF) {
            bind_cell(vm, d, (b << 3) | TAG_CON);
            vm->pc++;
        } else if (t == TAG_CON && (cell >> 3) == b) {
            vm->pc++;
        } else {
            fail_step(vm);
        }
    } else if (op == OP_GET_LIST) {
        int64_t d = deref(vm->heap, vm->xreg[a]);
        int64_t cell = vm->heap[d];
        int64_t t = cell & 7;
        if (t == TAG_REF) {
            bind_cell(vm, d, (vm->h << 3) | TAG_LIS);
            vm->mode = 1;
            vm->pc++;
        } else if (t == TAG_LIS) {
            vm->s = cell >> 3;
            vm->mode = 0;
            vm->pc++;
        } else {
            fail_step(vm);
        }
    } else if (op == OP_GET_STR) {
        int64_t d = deref(vm->heap, vm->xreg[a]);
        int64_t cell = vm->heap[d];
        int64_t t = cell & 7;
        int64_t fcell = ((b * 16 + c) << 3) | TAG_FUN;
        if (t == TAG_REF) {
            bind_cell(vm, d, (vm->h << 3) | TAG_STR);
            vm->heap[vm->h++] = fcell;
            vm->mode = 1;
            vm->pc++;
        } else if (t == TAG_STR && vm->heap[cell >> 3] == fcell) {
            vm->s = (cell >> 3) + 1;
            vm->mode = 0;
            vm->pc++;
        } else {
            fail_step(vm);
        }
    } else if (op == OP_UNIFY_VAR) {
        if (vm->mode == 0) {
            set_slot(vm, a, b, vm->s++);
        } else {
            int64_t ha = vm->h++;
            vm->heap[ha] = (ha << 3) | TAG_REF;
            set_slot(vm, a, b, ha);
        }
        vm->pc++;
    } else if (op == OP_UNIFY_VAL) {
        if (vm->mode == 0) {
            int64_t sa = vm->s++;
            if (unify(vm, sa, get_slot(vm, a, b))) {
                vm->pc++;
            } else {
                fail_step(vm);
            }
        } else {
            int64_t ha = vm->h++;
            vm->heap[ha] = (get_slot(vm, a, b) << 3) | TAG_REF;
            vm->pc++;
        }
    } else if (op == OP_UNIFY_CON) {
        if (vm->mode == 0) {
            int64_t d = deref(vm->heap, vm->s++);
            int64_t cell = vm->heap[d];
            int64_t t = cell & 7;
            if (t == TAG_REF) {
                bind_cell(vm, d, (a << 3) | TAG_CON);
                vm->pc++;
            } else if (t == TAG_CON && (cell >> 3) == a) {
                vm->pc++;
            } else {
                fail_step(vm);
            }
        } else {
            int64_t ha = vm->h++;
            vm->heap[ha] = (a << 3) | TAG_CON;
            vm->pc++;
        }
    } else if (op == OP_NEQ_DIAG) {
        int64_t q = vm->heap[deref(vm->heap, vm->xreg[a])] >> 3;
        int64_t q0 = vm->heap[deref(vm->heap, vm->xreg[b])] >> 3;
        int64_t dist = vm->heap[deref(vm->heap, vm->xreg[c])] >> 3;
        if (q != q0 && q - q0 != dist && q0 - q != dist) {
            vm->pc++;
        } else {
            fail_step(vm);
        }
    } else if (op == OP_ADD1) {
        int64_t d = vm->heap[deref(vm->heap, vm->xreg[a])] >> 3;
        int64_t ha = vm->h++;
        vm->heap[ha] = ((d + 1) << 3) | TAG_CON;
        vm->xreg[b] = ha;
        vm->pc++;
    }
    if (vm->h > vm->max_h) {
        vm->max_h = vm->h;
    }
}

static void emit(int64_t *code, int *n, int64_t op, int64_t a, int64_t b, int64_t c) {
    int base = (*n) * 4;
    code[base + 0] = op;
    code[base + 1] = a;
    code[base + 2] = b;
    code[base + 3] = c;
    (*n)++;
}

static void build_program(int64_t *code) {
    int n = 0;
    /* append/3 @ 0 */
    emit(code, &n, OP_TRY_ME_ELSE, 4, 3, 0);
    emit(code, &n, OP_GET_CON, 0, 0, 0);
    emit(code, &n, OP_GET_VAL, 1, 2, 0);
    emit(code, &n, OP_PROCEED, 0, 0, 0);
    emit(code, &n, OP_TRUST_ME, 3, 0, 0);
    emit(code, &n, OP_GET_LIST, 0, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 3, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 0, 0, 0);
    emit(code, &n, OP_GET_LIST, 2, 0, 0);
    emit(code, &n, OP_UNIFY_VAL, 3, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 2, 0, 0);
    emit(code, &n, OP_EXECUTE, PC_APPEND, 3, 0);
    /* select/3 @ 12 */
    emit(code, &n, OP_TRY_ME_ELSE, 17, 3, 0);
    emit(code, &n, OP_GET_LIST, 1, 0, 0);
    emit(code, &n, OP_UNIFY_VAL, 0, 0, 0);
    emit(code, &n, OP_UNIFY_VAL, 2, 0, 0);
    emit(code, &n, OP_PROCEED, 0, 0, 0);
    emit(code, &n, OP_TRUST_ME, 3, 0, 0);
    emit(code, &n, OP_GET_LIST, 1, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 3, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 1, 0, 0);
    emit(code, &n, OP_GET_LIST, 2, 0, 0);
    emit(code, &n, OP_UNIFY_VAL, 3, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 2, 0, 0);
    emit(code, &n, OP_EXECUTE, PC_SELECT, 3, 0);
    /* safe/3 @ 25 */
    emit(code, &n, OP_TRY_ME_ELSE, 28, 3, 0);
    emit(code, &n, OP_GET_CON, 1, 0, 0);
    emit(code, &n, OP_PROCEED, 0, 0, 0);
    emit(code, &n, OP_TRUST_ME, 3, 0, 0);
    emit(code, &n, OP_GET_LIST, 1, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 3, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 1, 0, 0);
    emit(code, &n, OP_NEQ_DIAG, 0, 3, 2);
    emit(code, &n, OP_ADD1, 2, 2, 0);
    emit(code, &n, OP_EXECUTE, PC_SAFE, 3, 0);
    /* queens/3 @ 35 */
    emit(code, &n, OP_TRY_ME_ELSE, 39, 3, 0);
    emit(code, &n, OP_GET_CON, 0, 0, 0);
    emit(code, &n, OP_GET_VAL, 1, 2, 0);
    emit(code, &n, OP_PROCEED, 0, 0, 0);
    emit(code, &n, OP_TRUST_ME, 3, 0, 0);
    emit(code, &n, OP_ALLOCATE, 4, 0, 0);
    emit(code, &n, OP_GET_VAR, 1, 0, 1);
    emit(code, &n, OP_GET_VAR, 2, 1, 1);
    emit(code, &n, OP_PUT_VAL, 1, 0, 0);
    emit(code, &n, OP_PUT_VAR, 0, 2, 1);
    emit(code, &n, OP_PUT_VAR, 2, 3, 1);
    emit(code, &n, OP_CALL, PC_SELECT, 3, 0);
    emit(code, &n, OP_PUT_VAL, 0, 2, 1);
    emit(code, &n, OP_PUT_VAL, 1, 0, 1);
    emit(code, &n, OP_PUT_CON, 2, 1, 0);
    emit(code, &n, OP_CALL, PC_SAFE, 3, 0);
    emit(code, &n, OP_PUT_LIST, 1, 0, 0);
    emit(code, &n, OP_UNIFY_VAL, 2, 1, 0);
    emit(code, &n, OP_UNIFY_VAL, 0, 1, 0);
    emit(code, &n, OP_PUT_VAL, 0, 3, 1);
    emit(code, &n, OP_PUT_VAL, 2, 1, 1);
    emit(code, &n, OP_DEALLOCATE, 0, 0, 0);
    emit(code, &n, OP_EXECUTE, PC_QUEENS, 3, 0);
    /* zip_pair/3 @ 58 */
    emit(code, &n, OP_TRY_ME_ELSE, 63, 3, 0);
    emit(code, &n, OP_GET_CON, 0, 0, 0);
    emit(code, &n, OP_GET_CON, 1, 0, 0);
    emit(code, &n, OP_GET_CON, 2, 0, 0);
    emit(code, &n, OP_PROCEED, 0, 0, 0);
    emit(code, &n, OP_TRUST_ME, 3, 0, 0);
    emit(code, &n, OP_GET_LIST, 0, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 3, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 0, 0, 0);
    emit(code, &n, OP_GET_LIST, 1, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 4, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 1, 0, 0);
    emit(code, &n, OP_PUT_STR, 5, 1, 2);
    emit(code, &n, OP_UNIFY_VAL, 3, 0, 0);
    emit(code, &n, OP_UNIFY_VAL, 4, 0, 0);
    emit(code, &n, OP_GET_LIST, 2, 0, 0);
    emit(code, &n, OP_UNIFY_VAL, 5, 0, 0);
    emit(code, &n, OP_UNIFY_VAR, 2, 0, 0);
    emit(code, &n, OP_EXECUTE, PC_ZIP_PAIR, 3, 0);
    /* split3/4 @ 77 */
    emit(code, &n, OP_ALLOCATE, 3, 0, 0);
    emit(code, &n, OP_GET_VAR, 2, 0, 1);
    emit(code, &n, OP_GET_VAR, 3, 1, 1);
    emit(code, &n, OP_PUT_VAL, 2, 0, 0);
    emit(code, &n, OP_PUT_VAL, 0, 1, 0);
    emit(code, &n, OP_PUT_VAR, 1, 2, 1);
    emit(code, &n, OP_CALL, PC_APPEND, 3, 0);
    emit(code, &n, OP_PUT_VAL, 0, 0, 1);
    emit(code, &n, OP_PUT_VAL, 1, 1, 1);
    emit(code, &n, OP_PUT_VAL, 2, 2, 1);
    emit(code, &n, OP_DEALLOCATE, 0, 0, 0);
    emit(code, &n, OP_EXECUTE, PC_APPEND, 3, 0);
    /* split_zip/2 @ 89 */
    emit(code, &n, OP_ALLOCATE, 3, 0, 0);
    emit(code, &n, OP_GET_VAR, 1, 0, 1);
    emit(code, &n, OP_PUT_VAL, 2, 0, 0);
    emit(code, &n, OP_PUT_VAR, 0, 1, 1);
    emit(code, &n, OP_PUT_VAR, 1, 2, 1);
    emit(code, &n, OP_CALL, PC_APPEND, 3, 0);
    emit(code, &n, OP_PUT_VAL, 0, 1, 1);
    emit(code, &n, OP_PUT_VAL, 1, 2, 1);
    emit(code, &n, OP_PUT_VAL, 2, 0, 1);
    emit(code, &n, OP_DEALLOCATE, 0, 0, 0);
    emit(code, &n, OP_EXECUTE, PC_ZIP_PAIR, 3, 0);
}

static void reset_vm(Wam *vm) {
    vm->h = 0;
    vm->tr = 0;
    vm->e = -1;
    vm->etop = 0;
    vm->b = -1;
    vm->btop = 0;
    vm->hb = 0;
    vm->pc = 0;
    vm->cp = -1;
    vm->s = 0;
    vm->mode = 0;
    vm->ok = 1;
    vm->halted = 0;
}

static int64_t alloc_var(Wam *vm) {
    int64_t ha = vm->h++;
    vm->heap[ha] = (ha << 3) | TAG_REF;
    return ha;
}

static int64_t alloc_con(Wam *vm, int64_t val) {
    int64_t ha = vm->h++;
    vm->heap[ha] = (val << 3) | TAG_CON;
    return ha;
}

static int64_t alloc_range_list(Wam *vm, int64_t lo, int64_t hi) {
    int64_t tail = alloc_con(vm, 0);
    for (int64_t v = hi; v >= lo; v--) {
        int64_t node = vm->h;
        vm->heap[node] = ((node + 1) << 3) | TAG_LIS;
        vm->heap[node + 1] = (v << 3) | TAG_CON;
        vm->heap[node + 2] = (tail << 3) | TAG_REF;
        vm->h = node + 3;
        tail = node;
    }
    return tail;
}

static void hash_term(Wam *vm, int64_t root, Fnv64 *f) {
    int64_t sp = 1;
    vm->pdl[0] = root;
    while (sp > 0) {
        int64_t a = deref(vm->heap, vm->pdl[--sp]);
        int64_t cell = vm->heap[a];
        int64_t t = cell & 7;
        fnv_u32_le(f, (uint32_t)t);
        if (t == TAG_CON) {
            fnv_u32_le(f, (uint32_t)(cell >> 3));
        } else if (t == TAG_LIS) {
            int64_t v = cell >> 3;
            vm->pdl[sp++] = v + 1;
            vm->pdl[sp++] = v;
        } else if (t == TAG_STR) {
            int64_t v = cell >> 3;
            int64_t fn = vm->heap[v] >> 3;
            int64_t ar = fn & 15;
            fnv_u32_le(f, (uint32_t)fn);
            for (int64_t k = ar - 1; k >= 0; k--) {
                vm->pdl[sp++] = v + 1 + k;
            }
        }
    }
}

static int64_t run_all(Wam *vm, const int64_t *code, int64_t entry,
                       const int64_t *outs, int nouts, Fnv64 *f) {
    int64_t sols = 0;
    vm->pc = entry;
    vm->cp = -1;
    vm->halted = 0;
    while (!vm->halted) {
        step_vm(vm, code);
        if (!vm->halted && vm->pc < 0) {
            sols++;
            for (int i = 0; i < nouts; i++) {
                hash_term(vm, outs[i], f);
            }
            fail_step(vm);
        }
    }
    return sols;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    long long acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int rounds = 4 * scale;
    int64_t code[PROG_INSNS * 4];
    build_program(code);

    Wam *vm = (Wam *)calloc(1, sizeof(Wam));
    if (!vm) {
        return 1;
    }

    Fnv64 fnv = {3421674724U, 2216829733U};
    int64_t app_sols = 0;
    int64_t sp3_sols = 0;
    int64_t zip_sols = 0;
    int64_t q6_sols = 0;
    int64_t q7_sols = 0;
    int64_t q8_sols = 0;

    for (int r = 0; r < rounds; r++) {
        reset_vm(vm);
        int64_t a0 = alloc_var(vm);
        int64_t b0 = alloc_var(vm);
        int64_t l20 = alloc_range_list(vm, 1, 20);
        vm->xreg[0] = a0;
        vm->xreg[1] = b0;
        vm->xreg[2] = l20;
        int64_t o2[2] = {a0, b0};
        app_sols += run_all(vm, code, PC_APPEND, o2, 2, &fnv);

        reset_vm(vm);
        int64_t l12 = alloc_range_list(vm, 1, 12);
        int64_t s1 = alloc_var(vm);
        int64_t s2 = alloc_var(vm);
        int64_t s3 = alloc_var(vm);
        vm->xreg[0] = l12;
        vm->xreg[1] = s1;
        vm->xreg[2] = s2;
        vm->xreg[3] = s3;
        int64_t o3[3] = {s1, s2, s3};
        sp3_sols += run_all(vm, code, PC_SPLIT3, o3, 3, &fnv);

        reset_vm(vm);
        int64_t lz = alloc_range_list(vm, 1, 20);
        int64_t oz = alloc_var(vm);
        vm->xreg[0] = lz;
        vm->xreg[1] = oz;
        int64_t o1[1] = {oz};
        zip_sols += run_all(vm, code, PC_SPLIT_ZIP, o1, 1, &fnv);

        int ns[3] = {6, 7, 8};
        for (int qi = 0; qi < 3; qi++) {
            reset_vm(vm);
            int64_t ql = alloc_range_list(vm, 1, ns[qi]);
            int64_t qnil = alloc_con(vm, 0);
            int64_t qsol = alloc_var(vm);
            vm->xreg[0] = ql;
            vm->xreg[1] = qnil;
            vm->xreg[2] = qsol;
            int64_t oq[1] = {qsol};
            int64_t cnt = run_all(vm, code, PC_QUEENS, oq, 1, &fnv);
            if (qi == 0) {
                q6_sols += cnt;
            } else if (qi == 1) {
                q7_sols += cnt;
            } else {
                q8_sols += cnt;
            }
        }
    }

    printf("prolog_wam_vm scale=%d rounds=%d insns=%d\n", scale, rounds, PROG_INSNS);
    printf("queries append=%lld split3=%lld split_zip=%lld queens6=%lld queens7=%lld queens8=%lld\n",
           (long long)app_sols, (long long)sp3_sols, (long long)zip_sols,
           (long long)q6_sols, (long long)q7_sols, (long long)q8_sols);
    printf("wam steps=%lld unifys=%lld backtracks=%lld trails=%lld max_heap=%lld fnv64=%08x%08x\n",
           (long long)vm->steps, (long long)vm->unifys, (long long)vm->backtracks,
           (long long)vm->trails, (long long)vm->max_h, fnv.hi, fnv.lo);

    free(vm);
    return 0;
}
