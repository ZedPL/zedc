#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum {
    LOG_LINES = 2000,
    TOK_LIT = 1,
    TOK_ANY = 2,
    TOK_RANGE = 3,
    TOK_LPAREN = 4,
    TOK_RPAREN = 5,
    TOK_ALT = 6,
    TOK_CONCAT = 7,
    TOK_STAR = 8,
    TOK_PLUS = 9,
    TOK_QMARK = 10,

    OP_LIT = 0,
    OP_ANY = 1,
    OP_RANGE = 2,
    OP_SPLIT = 3,
    OP_MATCH = 4
};

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static uint32_t fnv1a_step(uint32_t h, uint32_t v) {
    return (h ^ v) * 16777619u;
}

typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

static void iv_push(IntVec *v, int x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 128;
        v->data = (int *)realloc(v->data, (size_t)v->cap * sizeof(int));
    }
    v->data[v->len++] = x;
}

/* Token array uses stride 2: [kind, arg]. */
static void tokenize_regex(const char *pat, IntVec *toks) {
    int n = (int)strlen(pat);
    IntVec raw = {NULL, 0, 0};
    int i = 0;
    while (i < n) {
        uint8_t c = (uint8_t)pat[i];
        if (c == '\\' && i + 1 < n) {
            iv_push(&raw, TOK_LIT);
            iv_push(&raw, (uint8_t)pat[i + 1]);
            i += 2;
        } else if (c == '[') {
            i++;
            iv_push(&raw, TOK_LPAREN);
            iv_push(&raw, 0);
            int first = 1;
            while (i < n && pat[i] != ']') {
                if (!first) {
                    iv_push(&raw, TOK_ALT);
                    iv_push(&raw, 0);
                }
                first = 0;
                uint8_t lo = (uint8_t)pat[i];
                if (i + 2 < n && pat[i + 1] == '-' && pat[i + 2] != ']') {
                    uint8_t hi = (uint8_t)pat[i + 2];
                    iv_push(&raw, TOK_RANGE);
                    iv_push(&raw, ((int)lo << 8) | (int)hi);
                    i += 3;
                } else {
                    iv_push(&raw, TOK_LIT);
                    iv_push(&raw, (int)lo);
                    i++;
                }
            }
            if (i < n && pat[i] == ']') i++;
            iv_push(&raw, TOK_RPAREN);
            iv_push(&raw, 0);
        } else if (c == '.') {
            iv_push(&raw, TOK_ANY); iv_push(&raw, 0); i++;
        } else if (c == '(') {
            iv_push(&raw, TOK_LPAREN); iv_push(&raw, 0); i++;
        } else if (c == ')') {
            iv_push(&raw, TOK_RPAREN); iv_push(&raw, 0); i++;
        } else if (c == '|') {
            iv_push(&raw, TOK_ALT); iv_push(&raw, 0); i++;
        } else if (c == '*') {
            iv_push(&raw, TOK_STAR); iv_push(&raw, 0); i++;
        } else if (c == '+') {
            iv_push(&raw, TOK_PLUS); iv_push(&raw, 0); i++;
        } else if (c == '?') {
            iv_push(&raw, TOK_QMARK); iv_push(&raw, 0); i++;
        } else {
            iv_push(&raw, TOK_LIT); iv_push(&raw, (int)c); i++;
        }
    }

    int m = raw.len / 2;
    for (int k = 0; k < m; k++) {
        int tk = raw.data[k * 2];
        int ta = raw.data[k * 2 + 1];
        if (k > 0) {
            int pk = raw.data[(k - 1) * 2];
            int prev_ends = (pk == TOK_LIT || pk == TOK_ANY || pk == TOK_RANGE ||
                             pk == TOK_RPAREN || pk == TOK_STAR || pk == TOK_PLUS || pk == TOK_QMARK);
            int cur_starts = (tk == TOK_LIT || tk == TOK_ANY || tk == TOK_RANGE || tk == TOK_LPAREN);
            if (prev_ends && cur_starts) {
                iv_push(toks, TOK_CONCAT);
                iv_push(toks, 0);
            }
        }
        iv_push(toks, tk);
        iv_push(toks, ta);
    }
    free(raw.data);
}

static int op_prec(int k) {
    if (k == TOK_ALT) return 1;
    if (k == TOK_CONCAT) return 2;
    return 0;
}

static void to_postfix(const IntVec *toks, IntVec *post) {
    IntVec ops = {NULL, 0, 0};
    int m = toks->len / 2;
    for (int i = 0; i < m; i++) {
        int k = toks->data[i * 2];
        int a = toks->data[i * 2 + 1];
        if (k == TOK_LIT || k == TOK_ANY || k == TOK_RANGE ||
            k == TOK_STAR || k == TOK_PLUS || k == TOK_QMARK) {
            iv_push(post, k);
            iv_push(post, a);
        } else if (k == TOK_LPAREN) {
            iv_push(&ops, k);
        } else if (k == TOK_RPAREN) {
            while (ops.len > 0 && ops.data[ops.len - 1] != TOK_LPAREN) {
                iv_push(post, ops.data[--ops.len]);
                iv_push(post, 0);
            }
            if (ops.len > 0) ops.len--;
        } else {
            int pr = op_prec(k);
            while (ops.len > 0 && ops.data[ops.len - 1] != TOK_LPAREN &&
                   op_prec(ops.data[ops.len - 1]) >= pr) {
                iv_push(post, ops.data[--ops.len]);
                iv_push(post, 0);
            }
            iv_push(&ops, k);
        }
    }
    while (ops.len > 0) {
        iv_push(post, ops.data[--ops.len]);
        iv_push(post, 0);
    }
    free(ops.data);
}

/* NFA state stride 4: [op, arg, out1, out2]. */
static int nfa_add(IntVec *nfa, int op, int arg, int o1, int o2) {
    int id = nfa->len / 4;
    iv_push(nfa, op);
    iv_push(nfa, arg);
    iv_push(nfa, o1);
    iv_push(nfa, o2);
    return id;
}

static void nfa_patch(IntVec *nfa, int state_id, int target) {
    int base = state_id * 4;
    if (nfa->data[base + 2] == -2) nfa->data[base + 2] = target;
    if (nfa->data[base + 3] == -2) nfa->data[base + 3] = target;
}

static int compile_nfa(const char *pat, IntVec *nfa) {
    IntVec toks = {NULL, 0, 0};
    IntVec post = {NULL, 0, 0};
    tokenize_regex(pat, &toks);
    to_postfix(&toks, &post);

    /* Fragment stack stores pairs: [start_state, end_state]. */
    IntVec f_start = {NULL, 0, 0};
    IntVec f_end = {NULL, 0, 0};
    int m = post.len / 2;
    for (int i = 0; i < m; i++) {
        int k = post.data[i * 2];
        int a = post.data[i * 2 + 1];
        if (k == TOK_LIT) {
            int s = nfa_add(nfa, OP_LIT, a, -2, -1);
            iv_push(&f_start, s); iv_push(&f_end, s);
        } else if (k == TOK_ANY) {
            int s = nfa_add(nfa, OP_ANY, 0, -2, -1);
            iv_push(&f_start, s); iv_push(&f_end, s);
        } else if (k == TOK_RANGE) {
            int s = nfa_add(nfa, OP_RANGE, a, -2, -1);
            iv_push(&f_start, s); iv_push(&f_end, s);
        } else if (k == TOK_CONCAT) {
            int s2 = f_start.data[--f_start.len], e2 = f_end.data[--f_end.len];
            int s1 = f_start.data[--f_start.len], e1 = f_end.data[--f_end.len];
            nfa_patch(nfa, e1, s2);
            iv_push(&f_start, s1); iv_push(&f_end, e2);
        } else if (k == TOK_ALT) {
            int s2 = f_start.data[--f_start.len], e2 = f_end.data[--f_end.len];
            int s1 = f_start.data[--f_start.len], e1 = f_end.data[--f_end.len];
            int sp = nfa_add(nfa, OP_SPLIT, 0, s1, s2);
            int jn = nfa_add(nfa, OP_SPLIT, 0, -2, -1);
            nfa_patch(nfa, e1, jn);
            nfa_patch(nfa, e2, jn);
            iv_push(&f_start, sp); iv_push(&f_end, jn);
        } else if (k == TOK_QMARK) {
            int s1 = f_start.data[--f_start.len], e1 = f_end.data[--f_end.len];
            int jn = nfa_add(nfa, OP_SPLIT, 0, -2, -1);
            int sp = nfa_add(nfa, OP_SPLIT, 0, s1, jn);
            nfa_patch(nfa, e1, jn);
            iv_push(&f_start, sp); iv_push(&f_end, jn);
        } else if (k == TOK_STAR) {
            int s1 = f_start.data[--f_start.len], e1 = f_end.data[--f_end.len];
            int jn = nfa_add(nfa, OP_SPLIT, 0, -2, -1);
            int sp = nfa_add(nfa, OP_SPLIT, 0, s1, jn);
            nfa_patch(nfa, e1, sp);
            iv_push(&f_start, sp); iv_push(&f_end, jn);
        } else if (k == TOK_PLUS) {
            int s1 = f_start.data[--f_start.len], e1 = f_end.data[--f_end.len];
            int jn = nfa_add(nfa, OP_SPLIT, 0, -2, -1);
            int sp = nfa_add(nfa, OP_SPLIT, 0, s1, jn);
            nfa_patch(nfa, e1, sp);
            iv_push(&f_start, s1); iv_push(&f_end, jn);
        }
    }
    int ms = nfa_add(nfa, OP_MATCH, 0, -1, -1);
    int st = f_start.data[0];
    nfa_patch(nfa, f_end.data[0], ms);

    free(toks.data);
    free(post.data);
    free(f_start.data);
    free(f_end.data);
    return st;
}

static void add_thread(const IntVec *nfa, int st, int start_pos, int gen,
                       int *vis, int *t_state, int *t_start, int *t_len, int *stack) {
    int sp = 0;
    stack[sp++] = st;
    while (sp > 0) {
        int s = stack[--sp];
        if (s < 0 || vis[s] == gen) continue;
        vis[s] = gen;
        int op = nfa->data[s * 4];
        if (op == OP_SPLIT) {
            int o2 = nfa->data[s * 4 + 3];
            int o1 = nfa->data[s * 4 + 2];
            if (o2 >= 0) stack[sp++] = o2;
            if (o1 >= 0) stack[sp++] = o1;
        } else {
            t_state[*t_len] = s;
            t_start[*t_len] = start_pos;
            (*t_len)++;
        }
    }
}

static int char_matches(const IntVec *nfa, int s, uint8_t ch) {
    int op = nfa->data[s * 4];
    int arg = nfa->data[s * 4 + 1];
    if (op == OP_LIT) return (int)ch == arg;
    if (op == OP_ANY) return ch != '\n';
    if (op == OP_RANGE) {
        int lo = (arg >> 8) & 255;
        int hi = arg & 255;
        return (int)ch >= lo && (int)ch <= hi;
    }
    return 0;
}

static int nfa_full_match(const IntVec *nfa, int start, const uint8_t *txt, int n) {
    int ns = nfa->len / 4;
    int *vis = (int *)calloc((size_t)ns, sizeof(int));
    int *cur_s = (int *)malloc((size_t)ns * sizeof(int));
    int *cur_p = (int *)malloc((size_t)ns * sizeof(int));
    int *nxt_s = (int *)malloc((size_t)ns * sizeof(int));
    int *nxt_p = (int *)malloc((size_t)ns * sizeof(int));
    int *stk = (int *)malloc((size_t)(ns * 2 + 4) * sizeof(int));

    int gen = 1, clen = 0;
    add_thread(nfa, start, 0, gen, vis, cur_s, cur_p, &clen, stk);
    for (int i = 0; i < n && clen > 0; i++) {
        gen++;
        int nlen = 0;
        uint8_t ch = txt[i];
        for (int j = 0; j < clen; j++) {
            int s = cur_s[j];
            if (char_matches(nfa, s, ch)) {
                add_thread(nfa, nfa->data[s * 4 + 2], 0, gen, vis, nxt_s, nxt_p, &nlen, stk);
            }
        }
        int *ts = cur_s; cur_s = nxt_s; nxt_s = ts;
        int *tp = cur_p; cur_p = nxt_p; nxt_p = tp;
        clen = nlen;
    }
    int matched = 0;
    for (int j = 0; j < clen; j++) {
        if (nfa->data[cur_s[j] * 4] == OP_MATCH) { matched = 1; break; }
    }
    free(vis); free(cur_s); free(cur_p); free(nxt_s); free(nxt_p); free(stk);
    return matched;
}

/* Single-pass PikeVM leftmost-longest match: returns 1 if matched, setting out_s/out_e. */
static int nfa_find_first(const IntVec *nfa, int start, const uint8_t *txt, int n, int *out_s, int *out_e) {
    int ns = nfa->len / 4;
    int *vis = (int *)calloc((size_t)ns, sizeof(int));
    int *cur_s = (int *)malloc((size_t)ns * sizeof(int));
    int *cur_p = (int *)malloc((size_t)ns * sizeof(int));
    int *nxt_s = (int *)malloc((size_t)ns * sizeof(int));
    int *nxt_p = (int *)malloc((size_t)ns * sizeof(int));
    int *stk = (int *)malloc((size_t)(ns * 2 + 4) * sizeof(int));

    int gen = 0, clen = 0;
    int best_s = -1, best_e = -1;
    for (int pos = 0; pos <= n; pos++) {
        gen++;
        int nlen = 0;
        if (best_s < 0) {
            add_thread(nfa, start, pos, gen, vis, cur_s, cur_p, &clen, stk);
        }
        for (int j = 0; j < clen; j++) {
            int s = cur_s[j];
            int sp0 = cur_p[j];
            if (nfa->data[s * 4] == OP_MATCH) {
                if (best_s < 0 || sp0 < best_s || (sp0 == best_s && pos > best_e)) {
                    best_s = sp0;
                    best_e = pos;
                }
            }
        }
        if (pos == n) break;
        gen++;
        uint8_t ch = txt[pos];
        for (int j = 0; j < clen; j++) {
            int s = cur_s[j];
            int sp0 = cur_p[j];
            if (best_s >= 0 && sp0 > best_s) continue;
            if (char_matches(nfa, s, ch)) {
                add_thread(nfa, nfa->data[s * 4 + 2], sp0, gen, vis, nxt_s, nxt_p, &nlen, stk);
            }
        }
        int *ts = cur_s; cur_s = nxt_s; nxt_s = ts;
        int *tp = cur_p; cur_p = nxt_p; nxt_p = tp;
        clen = nlen;
        if (clen == 0 && best_s >= 0) break;
    }
    free(vis); free(cur_s); free(cur_p); free(nxt_s); free(nxt_p); free(stk);
    if (best_s >= 0) { *out_s = best_s; *out_e = best_e; return 1; }
    return 0;
}

static int gen_log_line(int idx, int64_t *seed, uint8_t *out) {
    static const char *lvls[4] = {"INFO", "WARN", "ERROR", "DEBUG"};
    static const char *svcs[4] = {"auth", "billing", "search", "ingest"};
    static const char *users[4] = {"alice7", "bob42", "carol9", "dave0"};
    static const char *paths[4] = {"/api/users/", "/v2/orders/", "/api/items/", "/health/check/"};
    static const int codes[6] = {200, 200, 404, 429, 500, 503};

    int64_t s = *seed;
    s = (s * 1103515245LL + 12345LL) % 2147483647LL; int l = (int)(s % 4);
    s = (s * 1103515245LL + 12345LL) % 2147483647LL; int sv = (int)(s % 4);
    s = (s * 1103515245LL + 12345LL) % 2147483647LL; int u = (int)(s % 4);
    s = (s * 1103515245LL + 12345LL) % 2147483647LL; int cd = codes[s % 6];
    s = (s * 1103515245LL + 12345LL) % 2147483647LL; int pth = (int)(s % 4);
    s = (s * 1103515245LL + 12345LL) % 2147483647LL; int ms = (int)(s % 900 + 5);
    *seed = s;
    return snprintf((char *)out, 256,
                    "2026-12-24 %s [%d] svc=%s user=%s ip=10.%d.%d.%d code=%d ms=%d GET %s%d",
                    lvls[l], 1000 + idx, svcs[sv], users[u], (idx % 90) + 1, (idx % 40) + 1,
                    (idx % 200) + 1, cd, ms, paths[pth], 5000 + idx);
}

int main(int argc, char **argv) {
    int log_lines = LOG_LINES;
    if (argc > 1) { int v = atoi(argv[1]); if (v > 0) log_lines = v; }
    int64_t t0 = now_ns();
    int ns_arr[4] = {20, 24, 28, 32};
    int patho_pass = 0;
    for (int k = 0; k < 4; k++) {
        int n = ns_arr[k];
        char pat[256];
        int p = 0;
        for (int i = 0; i < n; i++) { pat[p++] = 'a'; pat[p++] = '?'; }
        for (int i = 0; i < n; i++) pat[p++] = 'a';
        pat[p] = '\0';
        IntVec nfa = {NULL, 0, 0};
        int st = compile_nfa(pat, &nfa);
        uint8_t txt[128];
        memset(txt, 'a', (size_t)(2 * n));
        int m1 = nfa_full_match(&nfa, st, txt, n);
        int m0 = nfa_full_match(&nfa, st, txt, n - 1);
        int m2 = nfa_full_match(&nfa, st, txt, 2 * n);
        if (m1 == 1 && m0 == 0 && m2 == 1) patho_pass++;
        free(nfa.data);
    }

    const char *pats[3] = {
        "(ERROR|WARN) \\[[0-9]+\\] svc=[a-z]+",
        "user=[a-z0-9]+ ip=[0-9]+\\.[0-9]+\\.[0-9]+\\.[0-9]+ code=(50[0-9]|429)",
        "GET /(api|v2)/(users|orders|items)/[0-9]+"
    };
    IntVec nfas[3] = {{NULL, 0, 0}, {NULL, 0, 0}, {NULL, 0, 0}};
    int starts[3];
    for (int p = 0; p < 3; p++) starts[p] = compile_nfa(pats[p], &nfas[p]);

    int64_t seed = 42424242LL;
    int total_matches = 0;
    int64_t start_sum = 0, end_sum = 0;
    uint32_t ck = 2166136261u;
    uint8_t line[256];
    for (int i = 0; i < log_lines; i++) {
        int llen = gen_log_line(i, &seed, line);
        for (int p = 0; p < 3; p++) {
            int ms = 0, me = 0;
            if (nfa_find_first(&nfas[p], starts[p], line, llen, &ms, &me)) {
                total_matches++;
                start_sum += ms;
                end_sum += me;
                ck = fnv1a_step(ck, (uint32_t)p);
                ck = fnv1a_step(ck, (uint32_t)i);
                ck = fnv1a_step(ck, (uint32_t)ms);
                ck = fnv1a_step(ck, (uint32_t)me);
            }
        }
    }
    int64_t t1 = now_ns();
    for (int p = 0; p < 3; p++) free(nfas[p].data);

    printf("bench=regex_nfa patho_pass=%d/4 log_lines=%d matches=%d start_sum=%lld end_sum=%lld checksum=%u\n",
           patho_pass, log_lines, total_matches, (long long)start_sum, (long long)end_sum, ck);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));
    return (patho_pass == 4) ? 0 : 1;
}
