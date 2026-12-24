/*
 * Thompson NFA Compiler & Linear-Time PikeVM Benchmark (C99 Reference).
 *
 * Compiles 8 realistic log/email/identifier regex patterns plus the pathological
 * (a?){28}a{28} backtracking-killer pattern into Thompson NFAs with 256-bit
 * character-class bitsets, and executes a generation-stamped O(N * M) PikeVM
 * simulator over a deterministic synthetic log corpus (1x = 512 lines, 8x = 4096).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    TOK_LIT = 1,
    TOK_ANY = 2,
    TOK_CLASS = 3,
    TOK_LPAREN = 4,
    TOK_RPAREN = 5,
    TOK_ALT = 6,
    TOK_CONCAT = 7,
    TOK_STAR = 8,
    TOK_PLUS = 9,
    TOK_QMARK = 10
};

enum {
    OP_LIT = 0,
    OP_ANY = 1,
    OP_CLASS = 2,
    OP_SPLIT = 3,
    OP_MATCH = 4
};

#define MAX_TOKS 1024
#define MAX_STATES 512
#define MAX_CLASSES 64
#define MAX_LINE_LEN 256
#define PATHO_N 28

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static inline uint64_t fnv64_step(uint64_t h, uint32_t v) {
    h ^= (uint64_t)v;
    h *= FNV64_PRIME;
    return h;
}

typedef struct {
    int op[MAX_STATES];
    int arg[MAX_STATES];
    int out1[MAX_STATES];
    int out2[MAX_STATES];
    uint32_t cls[MAX_CLASSES * 8];
    int n_states;
    int n_classes;
    int start;
} Nfa;

typedef struct {
    int cur_list[MAX_STATES];
    int nxt_list[MAX_STATES];
    int cur_gen[MAX_STATES];
    int nxt_gen[MAX_STATES];
    int cur_start[MAX_STATES];
    int nxt_start[MAX_STATES];
    int stk[MAX_STATES * 2];
    int gen;
} VmState;

typedef struct {
    int start;
    int end;
    int64_t visited;
} MatchRes;

static int is_prev_concat(int tk) {
    return tk == TOK_LIT || tk == TOK_ANY || tk == TOK_CLASS || tk == TOK_RPAREN ||
           tk == TOK_STAR || tk == TOK_PLUS || tk == TOK_QMARK;
}

static int is_next_concat(int tk) {
    return tk == TOK_LIT || tk == TOK_ANY || tk == TOK_CLASS || tk == TOK_LPAREN;
}

static void cls_set_bit(uint32_t *cls_words, int c) {
    int byte_v = c & 255;
    cls_words[byte_v >> 5] |= (1u << (byte_v & 31));
}

static int tokenize_regex(const char *pat, int pat_len, int *tok_k, int *tok_a, Nfa *nfa) {
    int rk[MAX_TOKS];
    int ra[MAX_TOKS];
    int rn = 0;
    int i = 0;
    while (i < pat_len) {
        int c = (unsigned char)pat[i];
        if (c == '\\' && i + 1 < pat_len) {
            rk[rn] = TOK_LIT;
            ra[rn] = (unsigned char)pat[i + 1];
            rn++;
            i += 2;
        } else if (c == '[') {
            int cid = nfa->n_classes++;
            uint32_t *w = &nfa->cls[cid * 8];
            for (int k = 0; k < 8; k++) {
                w[k] = 0u;
            }
            i++;
            while (i < pat_len && (unsigned char)pat[i] != ']') {
                int lo = (unsigned char)pat[i];
                if (i + 2 < pat_len && (unsigned char)pat[i + 1] == '-' &&
                    (unsigned char)pat[i + 2] != ']') {
                    int hi = (unsigned char)pat[i + 2];
                    for (int ch = lo; ch <= hi; ch++) {
                        cls_set_bit(w, ch);
                    }
                    i += 3;
                } else {
                    cls_set_bit(w, lo);
                    i += 1;
                }
            }
            if (i < pat_len && (unsigned char)pat[i] == ']') {
                i++;
            }
            rk[rn] = TOK_CLASS;
            ra[rn] = cid;
            rn++;
        } else {
            int tk = TOK_LIT;
            int ta = c;
            if (c == '.') {
                tk = TOK_ANY;
                ta = 0;
            } else if (c == '(') {
                tk = TOK_LPAREN;
                ta = 0;
            } else if (c == ')') {
                tk = TOK_RPAREN;
                ta = 0;
            } else if (c == '|') {
                tk = TOK_ALT;
                ta = 0;
            } else if (c == '*') {
                tk = TOK_STAR;
                ta = 0;
            } else if (c == '+') {
                tk = TOK_PLUS;
                ta = 0;
            } else if (c == '?') {
                tk = TOK_QMARK;
                ta = 0;
            }
            rk[rn] = tk;
            ra[rn] = ta;
            rn++;
            i++;
        }
    }

    int out_n = 0;
    for (int k = 0; k < rn; k++) {
        if (k > 0 && is_prev_concat(rk[k - 1]) && is_next_concat(rk[k])) {
            tok_k[out_n] = TOK_CONCAT;
            tok_a[out_n] = 0;
            out_n++;
        }
        tok_k[out_n] = rk[k];
        tok_a[out_n] = ra[k];
        out_n++;
    }
    return out_n;
}

static int op_prec(int tk) {
    if (tk == TOK_ALT) {
        return 1;
    }
    if (tk == TOK_CONCAT) {
        return 2;
    }
    return 0;
}

static int to_postfix(const int *in_k, const int *in_a, int n, int *out_k, int *out_a) {
    int op_stk[MAX_TOKS];
    int top = 0;
    int out_n = 0;
    for (int i = 0; i < n; i++) {
        int tk = in_k[i];
        int ta = in_a[i];
        if (tk == TOK_LIT || tk == TOK_ANY || tk == TOK_CLASS ||
            tk == TOK_STAR || tk == TOK_PLUS || tk == TOK_QMARK) {
            out_k[out_n] = tk;
            out_a[out_n] = ta;
            out_n++;
        } else if (tk == TOK_LPAREN) {
            op_stk[top++] = tk;
        } else if (tk == TOK_RPAREN) {
            while (top > 0 && op_stk[top - 1] != TOK_LPAREN) {
                out_k[out_n] = op_stk[--top];
                out_a[out_n] = 0;
                out_n++;
            }
            if (top > 0) {
                top--;
            }
        } else {
            int p = op_prec(tk);
            while (top > 0 && op_stk[top - 1] != TOK_LPAREN && op_prec(op_stk[top - 1]) >= p) {
                out_k[out_n] = op_stk[--top];
                out_a[out_n] = 0;
                out_n++;
            }
            op_stk[top++] = tk;
        }
    }
    while (top > 0) {
        out_k[out_n] = op_stk[--top];
        out_a[out_n] = 0;
        out_n++;
    }
    return out_n;
}

static int nfa_add_node(Nfa *nfa, int op, int arg, int o1, int o2) {
    int id = nfa->n_states++;
    nfa->op[id] = op;
    nfa->arg[id] = arg;
    nfa->out1[id] = o1;
    nfa->out2[id] = o2;
    return id;
}

static void compile_regex(const char *pat, int pat_len, Nfa *nfa) {
    nfa->n_states = 0;
    nfa->n_classes = 0;
    nfa->start = 0;

    int tk[MAX_TOKS];
    int ta[MAX_TOKS];
    int pk[MAX_TOKS];
    int pa[MAX_TOKS];
    int tn = tokenize_regex(pat, pat_len, tk, ta, nfa);
    int pn = to_postfix(tk, ta, tn, pk, pa);

    int fs[MAX_TOKS];
    int fe[MAX_TOKS];
    int top = 0;

    for (int i = 0; i < pn; i++) {
        int k = pk[i];
        int a = pa[i];
        if (k == TOK_LIT || k == TOK_ANY || k == TOK_CLASS) {
            int op = (k == TOK_LIT) ? OP_LIT : ((k == TOK_ANY) ? OP_ANY : OP_CLASS);
            int s = nfa_add_node(nfa, op, a, -1, -1);
            fs[top] = s;
            fe[top] = s;
            top++;
        } else if (k == TOK_CONCAT) {
            int s2 = fs[top - 1];
            int e2 = fe[top - 1];
            int s1 = fs[top - 2];
            int e1 = fe[top - 2];
            top -= 2;
            nfa->out1[e1] = s2;
            fs[top] = s1;
            fe[top] = e2;
            top++;
        } else if (k == TOK_ALT) {
            int s2 = fs[top - 1];
            int e2 = fe[top - 1];
            int s1 = fs[top - 2];
            int e1 = fe[top - 2];
            top -= 2;
            int sp = nfa_add_node(nfa, OP_SPLIT, 0, s1, s2);
            int jn = nfa_add_node(nfa, OP_SPLIT, 0, -1, -1);
            nfa->out1[e1] = jn;
            nfa->out1[e2] = jn;
            fs[top] = sp;
            fe[top] = jn;
            top++;
        } else if (k == TOK_QMARK) {
            int s1 = fs[top - 1];
            int e1 = fe[top - 1];
            top--;
            int jn = nfa_add_node(nfa, OP_SPLIT, 0, -1, -1);
            int sp = nfa_add_node(nfa, OP_SPLIT, 0, s1, jn);
            nfa->out1[e1] = jn;
            fs[top] = sp;
            fe[top] = jn;
            top++;
        } else if (k == TOK_STAR) {
            int s1 = fs[top - 1];
            int e1 = fe[top - 1];
            top--;
            int jn = nfa_add_node(nfa, OP_SPLIT, 0, -1, -1);
            int sp = nfa_add_node(nfa, OP_SPLIT, 0, s1, jn);
            nfa->out1[e1] = sp;
            fs[top] = sp;
            fe[top] = jn;
            top++;
        } else if (k == TOK_PLUS) {
            int s1 = fs[top - 1];
            int e1 = fe[top - 1];
            top--;
            int jn = nfa_add_node(nfa, OP_SPLIT, 0, -1, -1);
            int sp = nfa_add_node(nfa, OP_SPLIT, 0, s1, jn);
            nfa->out1[e1] = sp;
            fs[top] = s1;
            fe[top] = jn;
            top++;
        }
    }

    int ms = nfa_add_node(nfa, OP_MATCH, 0, -1, -1);
    if (top > 0) {
        nfa->out1[fe[top - 1]] = ms;
        nfa->start = fs[top - 1];
    } else {
        nfa->start = ms;
    }
}

static int add_state(const Nfa *nfa, int s0, int sp, int g, int *list, int list_len,
                     int *gen_arr, int *start_arr, int *stk, int64_t *visited) {
    int top = 0;
    stk[top++] = s0;
    while (top > 0) {
        int s = stk[--top];
        if (s < 0 || gen_arr[s] == g) {
            continue;
        }
        gen_arr[s] = g;
        start_arr[s] = sp;
        (*visited)++;
        if (nfa->op[s] == OP_SPLIT) {
            if (nfa->out2[s] >= 0) {
                stk[top++] = nfa->out2[s];
            }
            if (nfa->out1[s] >= 0) {
                stk[top++] = nfa->out1[s];
            }
        } else {
            list[list_len++] = s;
        }
    }
    return list_len;
}

static MatchRes nfa_search(const Nfa *nfa, const uint8_t *line, int n, VmState *vm) {
    int best_start = -1;
    int best_end = -1;
    int64_t visited = 0;
    int cur_len = 0;

    int *cur_list = vm->cur_list;
    int *nxt_list = vm->nxt_list;
    int *cur_gen = vm->cur_gen;
    int *nxt_gen = vm->nxt_gen;
    int *cur_start = vm->cur_start;
    int *nxt_start = vm->nxt_start;

    for (int pos = 0; pos <= n; pos++) {
        if (best_start == -1) {
            if (pos == 0) {
                vm->gen++;
            }
            cur_len = add_state(nfa, nfa->start, pos, vm->gen, cur_list, cur_len,
                                cur_gen, cur_start, vm->stk, &visited);
        }
        for (int k = 0; k < cur_len; k++) {
            int s = cur_list[k];
            if (nfa->op[s] == OP_MATCH) {
                int sp = cur_start[s];
                if (best_start == -1 || sp < best_start || (sp == best_start && pos > best_end)) {
                    best_start = sp;
                    best_end = pos;
                }
            }
        }
        if (pos == n) {
            break;
        }
        if (cur_len == 0 && best_start != -1) {
            break;
        }
        int c = (int)line[pos];
        vm->gen++;
        int nxt_len = 0;
        for (int k = 0; k < cur_len; k++) {
            int s = cur_list[k];
            int sp = cur_start[s];
            if (best_start != -1 && sp > best_start) {
                continue;
            }
            int op = nfa->op[s];
            int matched = 0;
            if (op == OP_LIT) {
                matched = (c == nfa->arg[s]);
            } else if (op == OP_ANY) {
                matched = 1;
            } else if (op == OP_CLASS) {
                uint32_t w = nfa->cls[nfa->arg[s] * 8 + (c >> 5)];
                matched = ((w >> (c & 31)) & 1u) != 0u;
            }
            if (matched) {
                nxt_len = add_state(nfa, nfa->out1[s], sp, vm->gen, nxt_list, nxt_len,
                                    nxt_gen, nxt_start, vm->stk, &visited);
            }
        }
        int *tl = cur_list; cur_list = nxt_list; nxt_list = tl;
        int *tg = cur_gen; cur_gen = nxt_gen; nxt_gen = tg;
        int *ts = cur_start; cur_start = nxt_start; nxt_start = ts;
        cur_len = nxt_len;
    }

    MatchRes r;
    r.start = best_start;
    r.end = best_end;
    r.visited = visited;
    return r;
}

static int push_cstr(uint8_t *buf, int len, const char *s) {
    while (*s) {
        buf[len++] = (uint8_t)(*s++);
    }
    return len;
}

static int push_dec(uint8_t *buf, int len, int v, int min_digits) {
    char tmp[16];
    int n = 0;
    int x = v;
    if (x == 0) {
        tmp[n++] = '0';
    } else {
        while (x > 0) {
            tmp[n++] = (char)('0' + (x % 10));
            x /= 10;
        }
    }
    while (n < min_digits) {
        tmp[n++] = '0';
    }
    while (n > 0) {
        buf[len++] = (uint8_t)tmp[--n];
    }
    return len;
}

static int push_hex4(uint8_t *buf, int len, int v) {
    static const char HEX[] = "0123456789abcdef";
    buf[len++] = (uint8_t)HEX[(v >> 12) & 15];
    buf[len++] = (uint8_t)HEX[(v >> 8) & 15];
    buf[len++] = (uint8_t)HEX[(v >> 4) & 15];
    buf[len++] = (uint8_t)HEX[v & 15];
    return len;
}

static int lcg_next(int s) {
    return (int)(((int64_t)s * 1103515245LL + 12345LL) & 2147483647LL);
}

static int gen_log_line(int idx, int *rng_io, uint8_t *buf) {
    static const char *LEVELS[5] = {"INFO", "WARN", "ERROR", "DEBUG", "TRACE"};
    static const char *MODS[5] = {"[auth_svc]", "[db_pool]", "[edge_gw]", "[billing]", "[cache_01]"};
    static const char *EMAILS[4] = {
        "alice.dev@corp-1.io", "ops_bot@mail.example.org", "user42@sub.net", "anon"
    };
    static const char *METHODS[5] = {"GET", "POST", "PUT", "DELETE", "HEAD"};
    static const char *PATHS[4] = {
        "/api/v2/users/profile", "/api/v1/orders/create", "/api/v3/sessions/id9", "/healthz"
    };
    static const char *OUTS[4] = {
        "timeout waiting code=504", "ok done code=200", "refused peer code=403", "idle"
    };

    int r = *rng_io;
    int len = 0;

    r = lcg_next(r);
    int yr = 2020 + (r % 7);
    r = lcg_next(r);
    int mo = 1 + (r % 12);
    r = lcg_next(r);
    int dy = 1 + (r % 28);
    r = lcg_next(r);
    int hh = r % 24;
    r = lcg_next(r);
    int mm = r % 60;
    r = lcg_next(r);
    int ss = r % 60;

    len = push_dec(buf, len, yr, 4);
    buf[len++] = '-';
    len = push_dec(buf, len, mo, 2);
    buf[len++] = '-';
    len = push_dec(buf, len, dy, 2);
    buf[len++] = 'T';
    len = push_dec(buf, len, hh, 2);
    buf[len++] = ':';
    len = push_dec(buf, len, mm, 2);
    buf[len++] = ':';
    len = push_dec(buf, len, ss, 2);
    buf[len++] = 'Z';
    buf[len++] = ' ';

    r = lcg_next(r);
    len = push_cstr(buf, len, LEVELS[r % 5]);
    buf[len++] = ' ';
    r = lcg_next(r);
    len = push_cstr(buf, len, MODS[r % 5]);
    buf[len++] = ' ';

    r = lcg_next(r);
    len = push_cstr(buf, len, EMAILS[r % 4]);
    buf[len++] = ' ';

    r = lcg_next(r);
    int ip_sel = r % 3;
    if (ip_sel == 0) {
        len = push_cstr(buf, len, "10.0.");
        len = push_dec(buf, len, idx % 250, 1);
        buf[len++] = '.';
        len = push_dec(buf, len, (r >> 4) % 250, 1);
        len = push_cstr(buf, len, ":8080 ");
    } else if (ip_sel == 1) {
        len = push_cstr(buf, len, "192.168.1.");
        len = push_dec(buf, len, 1 + (idx % 200), 1);
        buf[len++] = ' ';
    } else {
        len = push_cstr(buf, len, "local ");
    }

    r = lcg_next(r);
    len = push_cstr(buf, len, METHODS[r % 5]);
    buf[len++] = ' ';
    r = lcg_next(r);
    len = push_cstr(buf, len, PATHS[r % 4]);
    buf[len++] = ' ';

    r = lcg_next(r);
    int met_sel = r % 3;
    if (met_sel == 0) {
        len = push_cstr(buf, len, "status=");
        int st_code = (r % 2 == 0) ? 200 : ((r % 3 == 0) ? 404 : 503);
        len = push_dec(buf, len, st_code, 3);
        buf[len++] = ' ';
    } else if (met_sel == 1) {
        len = push_cstr(buf, len, "latency=");
        len = push_dec(buf, len, 1 + (r % 250), 1);
        buf[len++] = '.';
        len = push_dec(buf, len, (r >> 3) % 10, 1);
        len = push_cstr(buf, len, "ms ");
    } else {
        len = push_cstr(buf, len, "noop ");
    }

    r = lcg_next(r);
    int id_sel = r % 3;
    if (id_sel == 0) {
        len = push_cstr(buf, len, "req_");
        len = push_hex4(buf, len, (r >> 4) & 65535);
        buf[len++] = '-';
        len = push_hex4(buf, len, idx & 65535);
        buf[len++] = ' ';
    } else if (id_sel == 1) {
        len = push_cstr(buf, len, "trace_");
        len = push_hex4(buf, len, (r >> 3) & 65535);
        buf[len++] = '-';
        len = push_hex4(buf, len, (idx * 7) & 65535);
        buf[len++] = ' ';
    } else {
        len = push_cstr(buf, len, "no_id ");
    }

    r = lcg_next(r);
    len = push_cstr(buf, len, OUTS[r % 4]);

    *rng_io = r;
    return len;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int num_lines = 512 * scale;

    static const char *PATTERNS[8] = {
        "202[0-9]-[0-9][0-9]-[0-9][0-9]T[0-9][0-9]:[0-9][0-9]:[0-9][0-9]Z",
        "(ERROR|WARN|INFO|DEBUG) \\[[a-z0-9_]+\\]",
        "[a-z0-9_.-]+@[a-z0-9-]+(\\.[a-z0-9-]+)+",
        "[0-9]+\\.[0-9]+\\.[0-9]+\\.[0-9]+(:[0-9]+)?",
        "(GET|POST|PUT|DELETE) /api/v[0-9]+(/[a-z0-9_-]+)+",
        "(status=[245][0-9][0-9]|latency=[0-9]+(\\.[0-9]+)?ms)",
        "(req|trace)_[a-f0-9]+-[a-f0-9]+",
        "(timeout|refused|reset|ok).*code=[0-9]+"
    };

    Nfa nfas[8];
    for (int p = 0; p < 8; p++) {
        compile_regex(PATTERNS[p], (int)strlen(PATTERNS[p]), &nfas[p]);
    }

    char patho_pat[PATHO_N * 3 + 1];
    uint8_t patho_str[PATHO_N];
    int pp_len = 0;
    for (int i = 0; i < PATHO_N; i++) {
        patho_pat[pp_len++] = 'a';
        patho_pat[pp_len++] = '?';
    }
    for (int i = 0; i < PATHO_N; i++) {
        patho_pat[pp_len++] = 'a';
        patho_str[i] = (uint8_t)'a';
    }
    patho_pat[pp_len] = '\0';

    Nfa patho_nfa;
    compile_regex(patho_pat, pp_len, &patho_nfa);

    VmState vm;
    memset(&vm, 0, sizeof(vm));

    MatchRes pr = nfa_search(&patho_nfa, patho_str, PATHO_N, &vm);
    int patho_ok = (pr.start == 0 && pr.end == PATHO_N) ? 1 : 0;

    int64_t total_matches = 0;
    int64_t matched_bytes = 0;
    int64_t states_visited = pr.visited;
    uint64_t fnv = FNV64_OFFSET;
    int rng = 133742;
    uint8_t line[MAX_LINE_LEN];

    for (int li = 0; li < num_lines; li++) {
        int llen = gen_log_line(li, &rng, line);
        for (int pi = 0; pi < 8; pi++) {
            MatchRes mr = nfa_search(&nfas[pi], line, llen, &vm);
            states_visited += mr.visited;
            if (mr.start >= 0) {
                total_matches++;
                matched_bytes += (int64_t)(mr.end - mr.start);
                fnv = fnv64_step(fnv, (uint32_t)li);
                fnv = fnv64_step(fnv, (uint32_t)pi);
                fnv = fnv64_step(fnv, (uint32_t)mr.start);
                fnv = fnv64_step(fnv, (uint32_t)mr.end);
            }
        }
    }

    printf("regex_nfa scale=%d lines=%d patterns=8 patho_n=%d patho_ok=%d patho_states=%lld\n",
           scale, num_lines, PATHO_N, patho_ok, (long long)pr.visited);
    printf("total_matches=%lld matched_bytes=%lld states_visited=%lld fnv64=%016llx\n",
           (long long)total_matches, (long long)matched_bytes,
           (long long)states_visited, (unsigned long long)fnv);
    return patho_ok ? 0 : 1;
}
