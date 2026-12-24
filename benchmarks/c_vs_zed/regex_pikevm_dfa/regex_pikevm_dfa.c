/*
 * Thompson NFA Bytecode + PikeVM Submatch Capture + Lazy Subset-Construction DFA Regex Engine
 * ISO C99 reference benchmark (bit-identical parity with Pure-Zed regex_pikevm_dfa.zed).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MAX_CAPS = 6,
    NSLOTS = 12,
    MAX_NFA = 128,
    MAX_DFA = 256,
    ALPHA = 128,
    PATHO_N = 28
};

/* Bytecode ops: 0=CHAR 1=ANY 2=CLASS 3=SPLIT 4=SAVE 5=MATCH */
typedef struct {
    int32_t nd[MAX_NFA * 4];
    int32_t nnd;
    uint32_t cls[64 * 8];
    int32_t ncls;
    int32_t start;
    int32_t ncaps;
} Nfa;

typedef struct {
    int32_t cur_pc[MAX_NFA];
    int32_t nxt_pc[MAX_NFA];
    int32_t cur_sl[MAX_NFA * NSLOTS];
    int32_t nxt_sl[MAX_NFA * NSLOTS];
    int32_t gen[MAX_NFA];
    int32_t stk_pc[256];
    int32_t stk_sl[256 * NSLOTS];
    int32_t best[NSLOTS];
    int32_t g_id;
} PikeBuf;

typedef struct {
    int32_t matched;
    int32_t vis;
    int32_t slots[NSLOTS];
} PikeRes;

typedef struct {
    uint32_t keys[MAX_DFA * 4];
    int32_t is_match[MAX_DFA];
    int32_t trans[MAX_DFA * ALPHA];
    int32_t nstates;
    uint32_t sw[4];
    int32_t sm;
    int64_t hits;
    int64_t misses;
    int32_t flushes;
} DfaCache;

typedef struct {
    int32_t matched;
    int32_t first_end;
    int32_t last_end;
} DfaRes;

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    h ^= (uint64_t)v;
    return h * UINT64_C(1099511628211);
}

static uint32_t lcg_next(uint32_t s) {
    return (s * 1103515245u + 12345u) & 0x7fffffffu;
}

static void cls_set(uint32_t *cls, int32_t base, int32_t c) {
    uint32_t bv = (uint32_t)c & 255u;
    cls[base + (int32_t)(bv >> 5)] |= (1u << (bv & 31u));
}

static int32_t parse_class(const char *pat, int32_t i, int32_t n, Nfa *nfa, int32_t *cid_out) {
    int32_t cid = nfa->ncls++;
    int32_t base = cid * 8;
    for (int32_t k = 0; k < 8; k++) nfa->cls[base + k] = 0u;
    while (i < n && (unsigned char)pat[i] != ']') {
        int32_t lo = (unsigned char)pat[i];
        if (i + 2 < n && pat[i + 1] == '-' && pat[i + 2] != ']') {
            int32_t hi = (unsigned char)pat[i + 2];
            for (int32_t ch = lo; ch <= hi; ch++) cls_set(nfa->cls, base, ch);
            i += 3;
        } else {
            cls_set(nfa->cls, base, lo);
            i += 1;
        }
    }
    *cid_out = cid;
    return (i < n && pat[i] == ']') ? (i + 1) : i;
}

static int32_t simple_tok(int32_t c) {
    if (c == '.') return 2 * 256;
    if (c == ')') return 5 * 256;
    if (c == '|') return 6 * 256;
    if (c == '*') return 8 * 256;
    if (c == '+') return 9 * 256;
    if (c == '?') return 10 * 256;
    return 1 * 256 + c;
}

static int32_t tokenize(const char *pat, Nfa *nfa, int32_t *out) {
    int32_t raw[512];
    int32_t nr = 0;
    int32_t n = (int32_t)strlen(pat);
    int32_t gid = 1;
    int32_t i = 0;
    while (i < n) {
        int32_t c = (unsigned char)pat[i];
        if (c == '\\' && i + 1 < n) {
            raw[nr++] = 256 + (unsigned char)pat[i + 1];
            i += 2;
        } else if (c == '[') {
            int32_t cid = 0;
            i = parse_class(pat, i + 1, n, nfa, &cid);
            raw[nr++] = 768 + cid;
        } else if (c == '(') {
            int32_t g = (gid < MAX_CAPS) ? gid : 0;
            if (gid < MAX_CAPS) gid++;
            raw[nr++] = 1024 + g;
            i += 1;
        } else {
            raw[nr++] = simple_tok(c);
            i += 1;
        }
    }
    nfa->ncaps = gid;
    int32_t no = 0;
    for (int32_t k = 0; k < nr; k++) {
        int32_t cur = raw[k];
        int32_t ck = cur >> 8;
        if (k > 0) {
            int32_t pk = raw[k - 1] >> 8;
            if ((pk <= 3 || pk == 5 || pk >= 8) && ck <= 4) {
                out[no++] = 7 * 256; /* CAT */
            }
        }
        out[no++] = cur;
    }
    return no;
}

static int32_t prec(int32_t kind) {
    if (kind == 6) return 1; /* ALT */
    if (kind == 7) return 2; /* CAT */
    if (kind >= 8 && kind <= 10) return 3;
    return 0;
}

static int32_t to_postfix(const int32_t *toks, int32_t nt, int32_t *pf) {
    int32_t ops[256];
    int32_t nop = 0;
    int32_t npf = 0;
    for (int32_t i = 0; i < nt; i++) {
        int32_t t = toks[i];
        int32_t k = t >> 8;
        if (k <= 3) {
            pf[npf++] = t;
        } else if (k == 4) {
            ops[nop++] = t;
        } else if (k == 5) {
            while (nop > 0 && (ops[nop - 1] >> 8) != 4) {
                pf[npf++] = ops[--nop];
            }
            if (nop > 0) {
                int32_t g = ops[--nop] & 255;
                if (g > 0) pf[npf++] = 11 * 256 + g; /* CAP(g) */
            }
        } else if (k >= 8 && k <= 10) {
            pf[npf++] = t;
        } else {
            int32_t p = prec(k);
            while (nop > 0 && (ops[nop - 1] >> 8) != 4 && prec(ops[nop - 1] >> 8) >= p) {
                pf[npf++] = ops[--nop];
            }
            ops[nop++] = t;
        }
    }
    while (nop > 0) pf[npf++] = ops[--nop];
    return npf;
}

static int32_t add_node(Nfa *nfa, int32_t op, int32_t arg, int32_t o1, int32_t o2) {
    int32_t pc = nfa->nnd++;
    nfa->nd[pc * 4 + 0] = op;
    nfa->nd[pc * 4 + 1] = arg;
    nfa->nd[pc * 4 + 2] = o1;
    nfa->nd[pc * 4 + 3] = o2;
    return pc;
}

static void patch_list(Nfa *nfa, int32_t p, int32_t target) {
    while (p >= 0) {
        int32_t idx = (p >> 1) * 4 + 2 + (p & 1);
        int32_t nxt = nfa->nd[idx];
        nfa->nd[idx] = target;
        p = nxt;
    }
}

static int32_t append_list(Nfa *nfa, int32_t l1, int32_t l2) {
    if (l1 < 0) return l2;
    int32_t p = l1;
    for (;;) {
        int32_t idx = (p >> 1) * 4 + 2 + (p & 1);
        if (nfa->nd[idx] < 0) {
            nfa->nd[idx] = l2;
            return l1;
        }
        p = nfa->nd[idx];
    }
}

static void compile_regex(const char *pat, Nfa *nfa) {
    nfa->nnd = 0;
    nfa->ncls = 0;
    nfa->start = 0;
    nfa->ncaps = 1;
    int32_t toks[512], pf[512];
    int32_t nt = tokenize(pat, nfa, toks);
    int32_t npf = to_postfix(toks, nt, pf);
    int32_t fs[256], fo[256];
    int32_t top = 0;
    for (int32_t i = 0; i < npf; i++) {
        int32_t t = pf[i];
        int32_t k = t >> 8;
        int32_t arg = t & 255;
        if (k <= 3) {
            int32_t pc = add_node(nfa, k - 1, arg, -1, -1);
            fs[top] = pc;
            fo[top] = pc * 2;
            top++;
        } else if (k == 7) { /* CAT */
            int32_t s2 = fs[--top], o2 = fo[top];
            int32_t s1 = fs[--top], o1 = fo[top];
            patch_list(nfa, o1, s2);
            fs[top] = s1;
            fo[top] = o2;
            top++;
        } else if (k == 6) { /* ALT */
            int32_t s2 = fs[--top], o2 = fo[top];
            int32_t s1 = fs[--top], o1 = fo[top];
            int32_t pc = add_node(nfa, 3, 0, s1, s2);
            fs[top] = pc;
            fo[top] = append_list(nfa, o1, o2);
            top++;
        } else if (k == 8) { /* STAR */
            int32_t s1 = fs[--top], o1 = fo[top];
            int32_t pc = add_node(nfa, 3, 0, s1, -1);
            patch_list(nfa, o1, pc);
            fs[top] = pc;
            fo[top] = pc * 2 + 1;
            top++;
        } else if (k == 9) { /* PLUS */
            int32_t s1 = fs[--top], o1 = fo[top];
            int32_t pc = add_node(nfa, 3, 0, s1, -1);
            patch_list(nfa, o1, pc);
            fs[top] = s1;
            fo[top] = pc * 2 + 1;
            top++;
        } else if (k == 10) { /* OPT */
            int32_t s1 = fs[--top], o1 = fo[top];
            int32_t pc = add_node(nfa, 3, 0, s1, -1);
            fs[top] = pc;
            fo[top] = append_list(nfa, o1, pc * 2 + 1);
            top++;
        } else if (k == 11) { /* CAP(g) */
            int32_t s1 = fs[--top], o1 = fo[top];
            int32_t op_pc = add_node(nfa, 4, arg * 2, s1, -1);
            int32_t cl_pc = add_node(nfa, 4, arg * 2 + 1, -1, -1);
            patch_list(nfa, o1, cl_pc);
            fs[top] = op_pc;
            fo[top] = cl_pc * 2;
            top++;
        }
    }
    int32_t m_pc = add_node(nfa, 5, 0, -1, -1);
    int32_t s1_pc = add_node(nfa, 4, 1, m_pc, -1);
    int32_t s0_pc = add_node(nfa, 4, 0, fs[0], -1);
    patch_list(nfa, fo[0], s1_pc);
    nfa->start = s0_pc;
}

static int32_t char_matches(const Nfa *nfa, int32_t pc, int32_t ch) {
    int32_t op = nfa->nd[pc * 4];
    int32_t arg = nfa->nd[pc * 4 + 1];
    if (op == 0) return ch == arg;
    if (op == 1) return 1;
    if (op == 2) {
        uint32_t bv = (uint32_t)ch & 255u;
        return (int32_t)((nfa->cls[arg * 8 + (int32_t)(bv >> 5)] >> (bv & 31u)) & 1u);
    }
    return 0;
}

static void pike_add(
    const Nfa *nfa,
    PikeBuf *pb,
    int32_t pc0,
    const int32_t *src_sl,
    int32_t *dst_pc,
    int32_t *dst_sl,
    int32_t *dst_len,
    int32_t sp,
    int32_t *vis
) {
    int32_t top = 1;
    pb->stk_pc[0] = pc0;
    for (int32_t k = 0; k < NSLOTS; k++) pb->stk_sl[k] = src_sl[k];
    while (top > 0) {
        top--;
        int32_t pc = pb->stk_pc[top];
        if (pc < 0 || pb->gen[pc] == pb->g_id) continue;
        pb->gen[pc] = pb->g_id;
        (*vis)++;
        int32_t op = nfa->nd[pc * 4];
        int32_t arg = nfa->nd[pc * 4 + 1];
        int32_t o1 = nfa->nd[pc * 4 + 2];
        int32_t o2 = nfa->nd[pc * 4 + 3];
        if (op == 3) { /* SPLIT */
            for (int32_t k = 0; k < NSLOTS; k++) {
                pb->stk_sl[(top + 1) * NSLOTS + k] = pb->stk_sl[top * NSLOTS + k];
            }
            pb->stk_pc[top] = o2;
            pb->stk_pc[top + 1] = o1;
            top += 2;
        } else if (op == 4) { /* SAVE */
            if (arg >= 0 && arg < NSLOTS) pb->stk_sl[top * NSLOTS + arg] = sp;
            pb->stk_pc[top] = o1;
            top += 1;
        } else {
            int32_t dl = *dst_len;
            dst_pc[dl] = pc;
            for (int32_t k = 0; k < NSLOTS; k++) {
                dst_sl[dl * NSLOTS + k] = pb->stk_sl[top * NSLOTS + k];
            }
            *dst_len = dl + 1;
        }
    }
}

static PikeRes pike_search(const Nfa *nfa, PikeBuf *pb, const uint8_t *text, int32_t tlen) {
    int32_t init_sl[NSLOTS];
    for (int32_t k = 0; k < NSLOTS; k++) {
        init_sl[k] = -1;
        pb->best[k] = -1;
    }
    int32_t clen = 0, vis = 0, matched = 0;
    pb->g_id++;
    pike_add(nfa, pb, nfa->start, init_sl, pb->cur_pc, pb->cur_sl, &clen, 0, &vis);
    for (int32_t sp = 0; sp <= tlen; sp++) {
        int32_t ch = (sp < tlen) ? (int32_t)text[sp] : -1;
        int32_t nlen = 0;
        pb->g_id++;
        for (int32_t i = 0; i < clen; i++) {
            int32_t pc = pb->cur_pc[i];
            int32_t op = nfa->nd[pc * 4];
            if (op == 5) {
                for (int32_t k = 0; k < NSLOTS; k++) pb->best[k] = pb->cur_sl[i * NSLOTS + k];
                matched = 1;
                break;
            }
            if (ch >= 0 && char_matches(nfa, pc, ch)) {
                pike_add(
                    nfa, pb, nfa->nd[pc * 4 + 2], &pb->cur_sl[i * NSLOTS],
                    pb->nxt_pc, pb->nxt_sl, &nlen, sp + 1, &vis
                );
            }
        }
        if (!matched && sp < tlen) {
            pike_add(nfa, pb, nfa->start, init_sl, pb->nxt_pc, pb->nxt_sl, &nlen, sp + 1, &vis);
        }
        clen = nlen;
        for (int32_t i = 0; i < clen; i++) {
            pb->cur_pc[i] = pb->nxt_pc[i];
            for (int32_t k = 0; k < NSLOTS; k++) {
                pb->cur_sl[i * NSLOTS + k] = pb->nxt_sl[i * NSLOTS + k];
            }
        }
        if (clen == 0 && matched) break;
    }
    PikeRes res;
    res.matched = matched;
    res.vis = vis;
    for (int32_t k = 0; k < NSLOTS; k++) res.slots[k] = pb->best[k];
    return res;
}

static void dfa_init_cache(DfaCache *dc) {
    dc->nstates = 0;
    dc->sw[0] = dc->sw[1] = dc->sw[2] = dc->sw[3] = 0u;
    dc->sm = 0;
    dc->hits = 0;
    dc->misses = 0;
    dc->flushes = 0;
    for (int32_t i = 0; i < MAX_DFA * ALPHA; i++) dc->trans[i] = -1;
}

static int32_t dfa_eps_closure(const Nfa *nfa, uint32_t w[4]) {
    int32_t stk[MAX_NFA];
    int32_t top = 0;
    int32_t is_m = 0;
    for (int32_t wi = 0; wi < 4; wi++) {
        uint32_t m = w[wi];
        for (int32_t b = 0; b < 32; b++) {
            if ((m >> b) & 1u) stk[top++] = wi * 32 + b;
        }
    }
    while (top > 0) {
        int32_t pc = stk[--top];
        int32_t op = nfa->nd[pc * 4];
        if (op == 5) {
            is_m = 1;
        } else if (op == 3 || op == 4) {
            int32_t o1 = nfa->nd[pc * 4 + 2];
            if (o1 >= 0 && ((w[o1 >> 5] >> (o1 & 31)) & 1u) == 0u) {
                w[o1 >> 5] |= (1u << (o1 & 31));
                stk[top++] = o1;
            }
            if (op == 3) {
                int32_t o2 = nfa->nd[pc * 4 + 3];
                if (o2 >= 0 && ((w[o2 >> 5] >> (o2 & 31)) & 1u) == 0u) {
                    w[o2 >> 5] |= (1u << (o2 & 31));
                    stk[top++] = o2;
                }
            }
        }
    }
    return is_m;
}

static int32_t dfa_intern(DfaCache *dc, const uint32_t w[4], int32_t is_m, int32_t *flushed) {
    *flushed = 0;
    for (int32_t d = 0; d < dc->nstates; d++) {
        if (dc->keys[d * 4 + 0] == w[0] && dc->keys[d * 4 + 1] == w[1]
            && dc->keys[d * 4 + 2] == w[2] && dc->keys[d * 4 + 3] == w[3]) {
            return d;
        }
    }
    if (dc->nstates >= MAX_DFA) {
        dc->nstates = 0;
        dc->flushes++;
        *flushed = 1;
        for (int32_t i = 0; i < MAX_DFA * ALPHA; i++) dc->trans[i] = -1;
        for (int32_t k = 0; k < 4; k++) dc->keys[k] = dc->sw[k];
        dc->is_match[0] = dc->sm;
        dc->nstates = 1;
        if (dc->sw[0] == w[0] && dc->sw[1] == w[1] && dc->sw[2] == w[2] && dc->sw[3] == w[3]) {
            return 0;
        }
    }
    int32_t d = dc->nstates++;
    for (int32_t k = 0; k < 4; k++) dc->keys[d * 4 + k] = w[k];
    dc->is_match[d] = is_m;
    return d;
}

static DfaRes dfa_search(const Nfa *nfa, DfaCache *dc, const uint8_t *text, int32_t tlen) {
    if (dc->nstates == 0) {
        uint32_t w[4] = {0u, 0u, 0u, 0u};
        w[nfa->start >> 5] |= (1u << (nfa->start & 31));
        dc->sm = dfa_eps_closure(nfa, w);
        for (int32_t k = 0; k < 4; k++) dc->sw[k] = w[k];
        int32_t fl = 0;
        (void)dfa_intern(dc, w, dc->sm, &fl);
    }
    int32_t st = 0;
    int32_t matched = dc->is_match[0];
    int32_t first_end = matched ? 0 : -1;
    int32_t last_end = matched ? 0 : -1;
    for (int32_t i = 0; i < tlen; i++) {
        int32_t ch = (int32_t)(text[i] & 127u);
        int32_t nxt = dc->trans[st * ALPHA + ch];
        if (nxt >= 0) {
            dc->hits++;
            st = nxt;
        } else {
            dc->misses++;
            uint32_t nw[4] = {dc->sw[0], dc->sw[1], dc->sw[2], dc->sw[3]};
            for (int32_t wi = 0; wi < 4; wi++) {
                uint32_t m = dc->keys[st * 4 + wi];
                for (int32_t b = 0; b < 32; b++) {
                    if ((m >> b) & 1u) {
                        int32_t pc = wi * 32 + b;
                        if (char_matches(nfa, pc, ch)) {
                            int32_t o1 = nfa->nd[pc * 4 + 2];
                            if (o1 >= 0) nw[o1 >> 5] |= (1u << (o1 & 31));
                        }
                    }
                }
            }
            int32_t nm = dfa_eps_closure(nfa, nw);
            int32_t fl = 0;
            nxt = dfa_intern(dc, nw, nm, &fl);
            if (!fl) dc->trans[st * ALPHA + ch] = nxt;
            st = nxt;
        }
        if (dc->is_match[st]) {
            if (!matched) {
                matched = 1;
                first_end = i + 1;
            }
            last_end = i + 1;
        }
    }
    DfaRes res = {matched, first_end, last_end};
    return res;
}

static int32_t push_str(uint8_t *buf, int32_t n, const char *s) {
    while (*s) buf[n++] = (uint8_t)(*s++);
    return n;
}

static int32_t push_dec(uint8_t *buf, int32_t n, int32_t v, int32_t minw) {
    uint8_t tmp[16];
    int32_t k = 0;
    do {
        tmp[k++] = (uint8_t)('0' + (v % 10));
        v /= 10;
    } while (v > 0 || k < minw);
    while (k > 0) buf[n++] = tmp[--k];
    return n;
}

static int32_t push_hex4(uint8_t *buf, int32_t n, uint32_t v) {
    static const char HX[17] = "0123456789abcdef";
    for (int32_t k = 3; k >= 0; k--) buf[n++] = (uint8_t)HX[(v >> (k * 4)) & 15u];
    return n;
}

static int32_t gen_log_line(int32_t idx, uint32_t *rng, uint8_t *buf) {
    static const char *LV[4] = {"ERROR ", "WARN ", "INFO ", "DEBUG "};
    static const char *MD[4] = {"[auth_svc] ", "[pay_gw] ", "[edge_9] ", "[db_pool] "};
    static const char *US[4] = {"alice", "bob.dev", "svc_ops", "carol-9"};
    static const char *DM[4] = {"corp.io ", "mail.example.org ", "cloud.net ", "lab.dev "};
    static const char *MT[4] = {"GET ", "POST ", "PUT ", "DELETE "};
    static const char *PT[4] = {
        "/api/v2/users/profile ", "/api/v1/orders/create ",
        "/api/v3/sessions/id9 ", "/healthz "
    };
    static const char *OT[4] = {
        "timeout waiting code=504", "ok done code=200",
        "refused peer code=403", "idle"
    };
    int32_t n = 0;
    uint32_t r = lcg_next(*rng);
    n = push_dec(buf, n, 2020 + (int32_t)(r % 7u), 4); buf[n++] = '-';
    r = lcg_next(r); n = push_dec(buf, n, 1 + (int32_t)(r % 12u), 2); buf[n++] = '-';
    r = lcg_next(r); n = push_dec(buf, n, 1 + (int32_t)(r % 28u), 2); buf[n++] = 'T';
    r = lcg_next(r); n = push_dec(buf, n, (int32_t)(r % 24u), 2); buf[n++] = ':';
    r = lcg_next(r); n = push_dec(buf, n, (int32_t)(r % 60u), 2); buf[n++] = ':';
    r = lcg_next(r); n = push_dec(buf, n, (int32_t)(r % 60u), 2);
    n = push_str(buf, n, "Z ");
    r = lcg_next(r); n = push_str(buf, n, LV[r & 3u]);
    r = lcg_next(r); n = push_str(buf, n, MD[r & 3u]);
    r = lcg_next(r);
    if ((r % 3u) != 0u) {
        n = push_str(buf, n, US[r & 3u]);
        buf[n++] = '@';
        r = lcg_next(r);
        n = push_str(buf, n, DM[r & 3u]);
    } else {
        n = push_str(buf, n, "anon ");
    }
    r = lcg_next(r);
    n = push_dec(buf, n, 10 + (int32_t)(r % 220u), 1); buf[n++] = '.';
    r = lcg_next(r);
    n = push_dec(buf, n, (int32_t)(r & 255u), 1); buf[n++] = '.';
    r = lcg_next(r);
    n = push_dec(buf, n, (int32_t)(r & 255u), 1); buf[n++] = '.';
    n = push_dec(buf, n, 1 + (int32_t)((r >> 8) % 254u), 1);
    if ((r & 1u) == 0u) {
        buf[n++] = ':';
        n = push_dec(buf, n, 8000 + (int32_t)(r % 999u), 4);
    }
    buf[n++] = ' ';
    r = lcg_next(r); n = push_str(buf, n, MT[r & 3u]);
    r = lcg_next(r); n = push_str(buf, n, PT[r & 3u]);
    r = lcg_next(r);
    if ((r % 3u) == 0u) {
        int32_t stc = ((r & 1u) == 0u) ? 200 : (((r % 3u) == 0u) ? 404 : 503);
        n = push_str(buf, n, "status=");
        n = push_dec(buf, n, stc, 3);
        buf[n++] = ' ';
    } else if ((r % 3u) == 1u) {
        n = push_str(buf, n, "latency=");
        n = push_dec(buf, n, 1 + (int32_t)(r % 250u), 1);
        buf[n++] = '.';
        n = push_dec(buf, n, (int32_t)((r >> 3) % 10u), 1);
        n = push_str(buf, n, "ms ");
    } else {
        n = push_str(buf, n, "noop ");
    }
    r = lcg_next(r);
    if ((r % 3u) == 0u) {
        n = push_str(buf, n, "req_");
        n = push_hex4(buf, n, (r >> 4) & 0xffffu);
        buf[n++] = '-';
        n = push_hex4(buf, n, (uint32_t)idx & 0xffffu);
        buf[n++] = ' ';
    } else if ((r % 3u) == 1u) {
        n = push_str(buf, n, "trace_");
        n = push_hex4(buf, n, (r >> 3) & 0xffffu);
        buf[n++] = '-';
        n = push_hex4(buf, n, (uint32_t)(idx * 7) & 0xffffu);
        buf[n++] = ' ';
    } else {
        n = push_str(buf, n, "no_id ");
    }
    r = lcg_next(r);
    n = push_str(buf, n, OT[r & 3u]);
    *rng = r;
    return n;
}

static int32_t parse_pos_int(const char *s, int32_t def_val) {
    int64_t acc = 0;
    int32_t ok = (*s != '\0');
    for (; *s && ok; s++) {
        if (*s >= '0' && *s <= '9' && acc <= 1000000) acc = acc * 10 + (*s - '0');
        else ok = 0;
    }
    return (ok && acc > 0 && acc <= 1000000) ? (int32_t)acc : def_val;
}

static int32_t run_adv_case(
    const Nfa *nfa, DfaCache *dc, PikeBuf *pb,
    const uint8_t *txt, int32_t tlen, int32_t exp_m,
    uint64_t *fnv, int64_t *p_vis
) {
    PikeRes pr = pike_search(nfa, pb, txt, tlen);
    DfaRes dr = dfa_search(nfa, dc, txt, tlen);
    *p_vis += pr.vis;
    *fnv = fnv64_u32(*fnv, (uint32_t)pr.matched);
    *fnv = fnv64_u32(*fnv, (uint32_t)dr.matched);
    *fnv = fnv64_u32(*fnv, (uint32_t)dr.first_end);
    *fnv = fnv64_u32(*fnv, (uint32_t)dr.last_end);
    for (int32_t k = 0; k < NSLOTS; k++) *fnv = fnv64_u32(*fnv, (uint32_t)pr.slots[k]);
    return (pr.matched == exp_m && dr.matched == exp_m) ? 1 : 0;
}

int main(int argc, char **argv) {
    int32_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int32_t num_lines = 256 * scale;
    static const char *PATS[8] = {
        "(202[0-9])-([0-9][0-9])-([0-9][0-9])T([0-9][0-9]:[0-9][0-9]:[0-9][0-9])Z",
        "(ERROR|WARN|INFO|DEBUG) \\[([a-z0-9_]+)\\]",
        "([a-z0-9_.-]+)@([a-z0-9-]+(\\.[a-z0-9-]+)+)",
        "([0-9]+\\.[0-9]+\\.[0-9]+\\.[0-9]+)(:[0-9]+)?",
        "(GET|POST|PUT|DELETE) (/api/v([0-9]+)(/[a-z0-9_-]+)+)",
        "(status=([245][0-9][0-9])|latency=([0-9]+(\\.[0-9]+)?)ms)",
        "(req|trace)_([a-f0-9]+)-([a-f0-9]+)",
        "(timeout|refused|reset|ok).*code=([0-9]+)"
    };
    Nfa nfas[8];
    DfaCache *dcs = (DfaCache *)malloc(8 * sizeof(DfaCache));
    PikeBuf *pb = (PikeBuf *)calloc(1, sizeof(PikeBuf));
    for (int32_t p = 0; p < 8; p++) {
        compile_regex(PATS[p], &nfas[p]);
        dfa_init_cache(&dcs[p]);
    }

    uint64_t fnv = UINT64_C(14695981039346656037);
    int64_t p_vis = 0;

    /* Adversarial backtracking-killer suite (3 patterns x 2 inputs = 6 cases) */
    char p1[160];
    int32_t pn = 0;
    p1[pn++] = '(';
    for (int32_t i = 0; i < PATHO_N; i++) { p1[pn++] = 'a'; p1[pn++] = '?'; }
    p1[pn++] = ')';
    p1[pn++] = '(';
    for (int32_t i = 0; i < PATHO_N; i++) p1[pn++] = 'a';
    p1[pn++] = ')';
    p1[pn] = '\0';

    Nfa adv_nfa[3];
    DfaCache *adv_dc = (DfaCache *)malloc(3 * sizeof(DfaCache));
    compile_regex(p1, &adv_nfa[0]);
    compile_regex("((a+)+)b", &adv_nfa[1]);
    compile_regex("((a|aa)+)b", &adv_nfa[2]);
    for (int32_t k = 0; k < 3; k++) dfa_init_cache(&adv_dc[k]);

    uint8_t s1m[32], s1f[32], s2m[48], s2f[48], s3m[40], s3f[40];
    for (int32_t i = 0; i < PATHO_N; i++) { s1m[i] = 'a'; s1f[i] = 'a'; }
    s1f[PATHO_N - 1] = 'b';
    for (int32_t i = 0; i < 40; i++) { s2m[i] = 'a'; s2f[i] = 'a'; }
    s2m[40] = 'b'; s2f[40] = 'c';
    for (int32_t i = 0; i < 36; i++) { s3m[i] = 'a'; s3f[i] = 'a'; }
    s3m[36] = 'b'; s3f[36] = 'c';

    int32_t adv_ok = 1;
    adv_ok &= run_adv_case(&adv_nfa[0], &adv_dc[0], pb, s1m, PATHO_N, 1, &fnv, &p_vis);
    adv_ok &= run_adv_case(&adv_nfa[0], &adv_dc[0], pb, s1f, PATHO_N, 0, &fnv, &p_vis);
    adv_ok &= run_adv_case(&adv_nfa[1], &adv_dc[1], pb, s2m, 41, 1, &fnv, &p_vis);
    adv_ok &= run_adv_case(&adv_nfa[1], &adv_dc[1], pb, s2f, 41, 0, &fnv, &p_vis);
    adv_ok &= run_adv_case(&adv_nfa[2], &adv_dc[2], pb, s3m, 37, 1, &fnv, &p_vis);
    adv_ok &= run_adv_case(&adv_nfa[2], &adv_dc[2], pb, s3f, 37, 0, &fnv, &p_vis);

    int64_t p_matches = 0, p_cap_bytes = 0, d_matches = 0;
    int32_t agree_ok = 1;
    uint32_t rng = 133742u;
    uint8_t line[256];
    for (int32_t li = 0; li < num_lines; li++) {
        int32_t tlen = gen_log_line(li, &rng, line);
        for (int32_t pi = 0; pi < 8; pi++) {
            PikeRes pr = pike_search(&nfas[pi], pb, line, tlen);
            DfaRes dr = dfa_search(&nfas[pi], &dcs[pi], line, tlen);
            p_vis += pr.vis;
            if (pr.matched != dr.matched) agree_ok = 0;
            if (pr.matched) {
                p_matches++;
                for (int32_t g = 0; g < MAX_CAPS; g++) {
                    int32_t a = pr.slots[g * 2], b = pr.slots[g * 2 + 1];
                    if (a >= 0 && b >= a) p_cap_bytes += (b - a);
                }
                fnv = fnv64_u32(fnv, (uint32_t)li);
                fnv = fnv64_u32(fnv, (uint32_t)pi);
                for (int32_t k = 0; k < NSLOTS; k++) fnv = fnv64_u32(fnv, (uint32_t)pr.slots[k]);
            }
            if (dr.matched) d_matches++;
            fnv = fnv64_u32(fnv, (uint32_t)dr.matched);
            fnv = fnv64_u32(fnv, (uint32_t)dr.first_end);
            fnv = fnv64_u32(fnv, (uint32_t)dr.last_end);
        }
    }

    int64_t d_states = 0, d_hits = 0, d_misses = 0;
    for (int32_t p = 0; p < 8; p++) {
        d_states += dcs[p].nstates;
        d_hits += dcs[p].hits;
        d_misses += dcs[p].misses;
    }
    for (int32_t k = 0; k < 3; k++) {
        d_states += adv_dc[k].nstates;
        d_hits += adv_dc[k].hits;
        d_misses += adv_dc[k].misses;
    }

    printf(
        "regex_pikevm_dfa scale=%d lines=%d patterns=8 adv_ok=%d agree_ok=%d\n"
        "pike_matches=%lld pike_cap_bytes=%lld pike_states=%lld\n"
        "dfa_matches=%lld dfa_states=%lld dfa_hits=%lld dfa_misses=%lld fnv64=%016llx\n",
        scale, num_lines, adv_ok, agree_ok,
        (long long)p_matches, (long long)p_cap_bytes, (long long)p_vis,
        (long long)d_matches, (long long)d_states, (long long)d_hits, (long long)d_misses,
        (unsigned long long)fnv
    );
    free(dcs);
    free(adv_dc);
    free(pb);
    return (adv_ok == 1 && agree_ok == 1) ? 0 : 1;
}
