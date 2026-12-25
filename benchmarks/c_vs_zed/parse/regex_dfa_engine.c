/*
 * Deterministic Thompson NFA -> Subset DFA -> Minimized DFA Regex Engine Benchmark (C99).
 *
 * Compiles 12 non-trivial regex patterns (AST -> Thompson NFA -> subset-constructed DFA ->
 * Moore partition-refinement minimized DFA) and scans a deterministic 256 KB structured log
 * buffer, reporting bit-exact state totals, match counts, span sums, and 64-bit FNV-1a digest.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define LOG_LEN 262144
#define BASE_PASSES 16
#define NUM_PATTERNS 12
#define ALPHA 128

#define AST_EMPTY 0
#define AST_LIT 1
#define AST_CLS 2
#define AST_CAT 3
#define AST_ALT 4
#define AST_STAR 5
#define AST_PLUS 6
#define AST_OPT 7
#define AST_REP 8

#define NFA_EPS 0
#define NFA_LIT 1
#define NFA_CLS 2
#define NFA_ACC 3

#define BIT_WORDS 6
#define MAX_NFA_STATES (BIT_WORDS * 32)
#define MAX_DFA_STATES 512
#define HT_CAP 1024
#define HT_MASK 1023

#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define SCALE_MASK 1048575LL

#define U32_MASK 4294967295ULL
#define U24_MASK 16777215ULL
#define FNV_HI_INIT 3421674724ULL
#define FNV_LO_INIT 2216829733ULL
#define FNV_PRIME_LO 435ULL

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t kind[512];
    int64_t a[512];
    int64_t b[512];
    int64_t n_nodes;
    uint32_t cls_bits[128 * 4];
    int64_t n_cls;
} AstArena;

typedef struct {
    const uint8_t *pat;
    int64_t len;
    int64_t pos;
    AstArena *ast;
} Parser;

typedef struct {
    int64_t kind[MAX_NFA_STATES];
    int64_t val[MAX_NFA_STATES];
    int64_t out1[MAX_NFA_STATES];
    int64_t out2[MAX_NFA_STATES];
    int64_t n_states;
    int64_t start;
    int64_t acc_state;
    uint32_t cls_bits[128 * 4];
    int64_t n_cls;
} Nfa;

typedef struct {
    int64_t start;
    int64_t end;
} Frag;

typedef struct {
    int64_t n_states;
    int64_t start;
    int64_t accept[MAX_DFA_STATES];
    int64_t trans[MAX_DFA_STATES * ALPHA];
} Dfa;

typedef struct {
    int64_t nfa_states;
    int64_t raw_dfa_states;
    int64_t min_dfa_states;
    Dfa dfa;
} CompiledRegex;

static inline int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static inline U64 fnv_u32(U64 h, uint64_t v) {
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    for (int k = 0; k < 4; ++k) {
        uint64_t x = lo ^ ((v >> (k * 8)) & 255ULL);
        uint64_t p = x * FNV_PRIME_LO;
        hi = (hi * FNV_PRIME_LO + (p >> 32) + (x & U24_MASK) * 256ULL) & U32_MASK;
        lo = p & U32_MASK;
    }
    U64 out = { hi, lo };
    return out;
}

static inline U64 fnv_i64(U64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    return fnv_u32(fnv_u32(h, u & U32_MASK), (u >> 32) & U32_MASK);
}

static void fnv_hex(U64 h, char out[17]) {
    static const char *HEX = "0123456789abcdef";
    for (int i = 0; i < 16; ++i) {
        uint64_t half = (i < 8) ? h.hi : h.lo;
        int d = (int)((half >> ((7 - (i & 7)) * 4)) & 15ULL);
        out[i] = HEX[d];
    }
    out[16] = '\0';
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (s == NULL || s[0] == '\0') return def_val;
    int64_t acc = 0;
    int saw = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        unsigned char b = (unsigned char)s[i];
        if (b >= '0' && b <= '9') {
            acc = acc * 10 + (int64_t)(b - '0');
            saw = 1;
        } else {
            break;
        }
    }
    return (saw && acc > 0) ? acc : def_val;
}

/* ---------- Deterministic 256 KB Structured Log Generator ---------- */

static int64_t append_bytes(uint8_t *buf, int64_t pos, const char *s) {
    for (int i = 0; s[i] != '\0' && pos < LOG_LEN; ++i) {
        buf[pos++] = (uint8_t)s[i];
    }
    return pos;
}

static int64_t append_byte(uint8_t *buf, int64_t pos, uint8_t b) {
    if (pos < LOG_LEN) buf[pos++] = b;
    return pos;
}

static int64_t append_dec_pad(uint8_t *buf, int64_t pos, int64_t v, int width) {
    uint8_t tmp[16];
    int n = 0;
    int64_t x = v;
    if (x == 0) {
        tmp[n++] = '0';
    } else {
        while (x > 0 && n < 16) {
            tmp[n++] = (uint8_t)('0' + (x % 10));
            x /= 10;
        }
    }
    while (n < width && n < 16) {
        tmp[n++] = '0';
    }
    for (int i = n - 1; i >= 0; --i) {
        pos = append_byte(buf, pos, tmp[i]);
    }
    return pos;
}

static void gen_log(uint8_t *buf) {
    static const char *SVC_PRE[8] = {
        "auth", "billing", "edge", "ingest", "search", "metric", "order", "stream"
    };
    static const char *SVC_SUF[8] = {
        "gw", "api", "db", "cache", "worker", "proxy", "sync", "node"
    };
    static const char *REQ_PRE[4] = { "req", "trc", "cid", "job" };
    static const char *USERS[8] = {
        "alice", "bob", "carol", "dave", "erin", "frank", "grace", "heidi"
    };
    static const char *USER_EXT[4] = { "", ".dev", ".ops", "_svc" };
    static const char *DOMS[4] = { "corp", "cloud", "acme", "infra" };
    static const char *TLDS[6] = { "io", "dev", "net", "org", "com", "internal" };
    static const char *SEG1[8] = {
        "users", "tokens", "orders", "events", "metrics", "jobs", "items", "sessions"
    };
    static const char *SEG2[8] = {
        "list", "verify", "create", "status", "batch_01", "v2-sync", "health", "export"
    };
    static const int64_t STATUSES[16] = {
        200, 200, 200, 201, 204, 304, 400, 401, 403, 404, 429, 500, 502, 503, 200, 200
    };
    static const char *ERRS[8] = {
        "RATE_LIMIT_EXCEEDED", "AUTH_TOKEN_EXPIRED", "UPSTREAM_TIMEOUT", "BAD_GATEWAY",
        "DB_CONN_RESET", "INTERNAL_FAULT", "FORBIDDEN_SCOPE", "NOT_FOUND"
    };
    static const char *META_K[6] = {
        "token_chk", "session-id", "timeout_cfg", "retry-cnt", "cache_hit", "pool_ok"
    };
    static const char *META_V[8] = {
        "ok", "fail", "expired", "429", "503", "warm", "miss", "queued"
    };
    static const char *HEX = "0123456789abcdef";
    static const int64_t IP_A[4] = { 10, 172, 192, 100 };

    int64_t s = 246813579;
    int64_t pos = 0;

    while (pos < LOG_LEN) {
        s = lcg_next(s);
        int64_t mon = (s >> 8) % 12 + 1;
        s = lcg_next(s);
        int64_t day = (s >> 8) % 28 + 1;
        s = lcg_next(s);
        int64_t hr = (s >> 8) % 24;
        s = lcg_next(s);
        int64_t mn = (s >> 8) % 60;
        s = lcg_next(s);
        int64_t sc = (s >> 8) % 60;
        s = lcg_next(s);
        int64_t ms = (s >> 8) % 1000;

        pos = append_bytes(buf, pos, "2026-");
        pos = append_dec_pad(buf, pos, mon, 2);
        pos = append_byte(buf, pos, '-');
        pos = append_dec_pad(buf, pos, day, 2);
        pos = append_byte(buf, pos, 'T');
        pos = append_dec_pad(buf, pos, hr, 2);
        pos = append_byte(buf, pos, ':');
        pos = append_dec_pad(buf, pos, mn, 2);
        pos = append_byte(buf, pos, ':');
        pos = append_dec_pad(buf, pos, sc, 2);
        pos = append_byte(buf, pos, '.');
        pos = append_dec_pad(buf, pos, ms, 3);
        pos = append_bytes(buf, pos, "Z ");

        s = lcg_next(s);
        int64_t lv = (s >> 8) & 15;
        if (lv < 8) pos = append_bytes(buf, pos, "[INFO] ");
        else if (lv < 11) pos = append_bytes(buf, pos, "[WARN] ");
        else if (lv < 13) pos = append_bytes(buf, pos, "[ERROR] ");
        else if (lv < 15) pos = append_bytes(buf, pos, "[DEBUG] ");
        else pos = append_bytes(buf, pos, "[FATAL] ");

        s = lcg_next(s);
        int64_t sp = (s >> 8) & 7;
        s = lcg_next(s);
        int64_t ss = (s >> 8) & 7;
        pos = append_bytes(buf, pos, "svc=");
        pos = append_bytes(buf, pos, SVC_PRE[sp]);
        pos = append_byte(buf, pos, '-');
        pos = append_bytes(buf, pos, SVC_SUF[ss]);

        s = lcg_next(s);
        int64_t ipa = IP_A[(s >> 8) & 3];
        s = lcg_next(s);
        int64_t ipb = (s >> 8) & 255;
        s = lcg_next(s);
        int64_t ipc = (s >> 8) & 255;
        s = lcg_next(s);
        int64_t ipd = ((s >> 8) % 254) + 1;
        pos = append_bytes(buf, pos, " host=");
        pos = append_dec_pad(buf, pos, ipa, 1);
        pos = append_byte(buf, pos, '.');
        pos = append_dec_pad(buf, pos, ipb, 1);
        pos = append_byte(buf, pos, '.');
        pos = append_dec_pad(buf, pos, ipc, 1);
        pos = append_byte(buf, pos, '.');
        pos = append_dec_pad(buf, pos, ipd, 1);

        s = lcg_next(s);
        int64_t rp = (s >> 8) & 3;
        s = lcg_next(s);
        int64_t hlen = 8 + ((s >> 8) % 5);
        pos = append_bytes(buf, pos, " req=");
        pos = append_bytes(buf, pos, REQ_PRE[rp]);
        pos = append_byte(buf, pos, '_');
        for (int64_t k = 0; k < hlen; ++k) {
            s = lcg_next(s);
            pos = append_byte(buf, pos, (uint8_t)HEX[(s >> 8) & 15]);
        }

        s = lcg_next(s);
        int64_t ui = (s >> 8) & 7;
        s = lcg_next(s);
        int64_t ue = (s >> 8) & 3;
        s = lcg_next(s);
        int64_t dm = (s >> 8) & 3;
        s = lcg_next(s);
        int64_t tl = (s >> 8) % 6;
        pos = append_bytes(buf, pos, " user=");
        pos = append_bytes(buf, pos, USERS[ui]);
        pos = append_bytes(buf, pos, USER_EXT[ue]);
        pos = append_byte(buf, pos, '@');
        pos = append_bytes(buf, pos, DOMS[dm]);
        pos = append_byte(buf, pos, '.');
        pos = append_bytes(buf, pos, TLDS[tl]);

        s = lcg_next(s);
        int64_t ver = ((s >> 8) & 3) + 1;
        s = lcg_next(s);
        int64_t p1 = (s >> 8) & 7;
        s = lcg_next(s);
        int64_t p2 = (s >> 8) & 7;
        s = lcg_next(s);
        int64_t p3 = (s >> 8) & 1;
        pos = append_bytes(buf, pos, " path=/api/v");
        pos = append_dec_pad(buf, pos, ver, 1);
        pos = append_byte(buf, pos, '/');
        pos = append_bytes(buf, pos, SEG1[p1]);
        pos = append_byte(buf, pos, '/');
        pos = append_bytes(buf, pos, SEG2[p2]);
        if (p3 == 1) pos = append_bytes(buf, pos, "/detail");

        s = lcg_next(s);
        int64_t st_code = STATUSES[(s >> 8) & 15];
        pos = append_bytes(buf, pos, " status=");
        pos = append_dec_pad(buf, pos, st_code, 1);

        s = lcg_next(s);
        int64_t lat_mode = (s >> 8) & 3;
        s = lcg_next(s);
        int64_t lat_int = (lat_mode == 0) ? (100 + ((s >> 8) % 1400)) : (1 + ((s >> 8) % 99));
        s = lcg_next(s);
        int64_t has_frac = (s >> 8) & 1;
        s = lcg_next(s);
        int64_t lat_frac = (s >> 8) % 10;
        pos = append_bytes(buf, pos, " lat=");
        pos = append_dec_pad(buf, pos, lat_int, 1);
        if (has_frac == 1) {
            pos = append_byte(buf, pos, '.');
            pos = append_dec_pad(buf, pos, lat_frac, 1);
        }
        pos = append_bytes(buf, pos, "ms");

        s = lcg_next(s);
        int64_t b_mode = (s >> 8) & 3;
        s = lcg_next(s);
        int64_t nbytes = (b_mode == 0) ? (10000 + ((s >> 4) % 240000)) : (64 + ((s >> 4) % 9900));
        pos = append_bytes(buf, pos, " bytes=");
        pos = append_dec_pad(buf, pos, nbytes, 1);

        if (st_code >= 400) {
            s = lcg_next(s);
            int64_t ei = (s >> 8) & 7;
            pos = append_bytes(buf, pos, " err=");
            pos = append_bytes(buf, pos, ERRS[ei]);
        } else {
            s = lcg_next(s);
            int64_t mk = (s >> 8) % 6;
            s = lcg_next(s);
            int64_t mv = (s >> 8) & 7;
            pos = append_byte(buf, pos, ' ');
            pos = append_bytes(buf, pos, META_K[mk]);
            pos = append_byte(buf, pos, '=');
            pos = append_bytes(buf, pos, META_V[mv]);
        }
        pos = append_byte(buf, pos, '\n');
    }
    buf[LOG_LEN - 1] = '\n';
}

/* ---------- Regex Parser -> AST ---------- */

static void cls_set(uint32_t bits[4], int64_t c) {
    if (c >= 0 && c < ALPHA) {
        bits[c >> 5] |= (1u << (c & 31));
    }
}

static void cls_set_range(uint32_t bits[4], int64_t lo, int64_t hi) {
    for (int64_t c = lo; c <= hi; ++c) {
        cls_set(bits, c);
    }
}

static void cls_add_escape(uint32_t bits[4], int64_t esc) {
    if (esc == 'd') {
        cls_set_range(bits, '0', '9');
    } else if (esc == 'D') {
        for (int64_t c = 0; c < ALPHA; ++c) {
            if (c < '0' || c > '9') cls_set(bits, c);
        }
    } else if (esc == 'w') {
        cls_set_range(bits, '0', '9');
        cls_set_range(bits, 'A', 'Z');
        cls_set_range(bits, 'a', 'z');
        cls_set(bits, '_');
    } else if (esc == 'W') {
        for (int64_t c = 0; c < ALPHA; ++c) {
            int is_w = (c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z') ||
                       (c >= 'a' && c <= 'z') || (c == '_');
            if (!is_w) cls_set(bits, c);
        }
    } else if (esc == 's') {
        cls_set(bits, ' ');
        cls_set(bits, '\t');
        cls_set(bits, '\r');
        cls_set(bits, '\n');
    } else if (esc == 'S') {
        for (int64_t c = 0; c < ALPHA; ++c) {
            int is_s = (c == ' ' || c == '\t' || c == '\r' || c == '\n');
            if (!is_s) cls_set(bits, c);
        }
    } else if (esc == 'n') {
        cls_set(bits, '\n');
    } else if (esc == 't') {
        cls_set(bits, '\t');
    } else {
        cls_set(bits, esc);
    }
}

static int64_t ast_new_cls(AstArena *ast, const uint32_t bits[4]) {
    int64_t cid = ast->n_cls++;
    for (int k = 0; k < 4; ++k) {
        ast->cls_bits[cid * 4 + k] = bits[k];
    }
    return cid;
}

static int64_t ast_new_node(AstArena *ast, int64_t kind, int64_t a, int64_t b) {
    int64_t id = ast->n_nodes++;
    ast->kind[id] = kind;
    ast->a[id] = a;
    ast->b[id] = b;
    return id;
}

static int64_t parse_expr(Parser *p);

static int64_t parse_class(Parser *p) {
    uint32_t bits[4] = { 0, 0, 0, 0 };
    int neg = 0;
    p->pos++; /* skip '[' */
    if (p->pos < p->len && p->pat[p->pos] == '^') {
        neg = 1;
        p->pos++;
    }
    while (p->pos < p->len && p->pat[p->pos] != ']') {
        int64_t ch = p->pat[p->pos++];
        if (ch == '\\' && p->pos < p->len) {
            int64_t esc = p->pat[p->pos++];
            if (esc == 'd' || esc == 'D' || esc == 'w' || esc == 'W' ||
                esc == 's' || esc == 'S') {
                cls_add_escape(bits, esc);
                continue;
            }
            if (esc == 'n') ch = '\n';
            else if (esc == 't') ch = '\t';
            else ch = esc;
        }
        if (p->pos + 1 < p->len && p->pat[p->pos] == '-' && p->pat[p->pos + 1] != ']') {
            p->pos++; /* skip '-' */
            int64_t hi = p->pat[p->pos++];
            if (hi == '\\' && p->pos < p->len) {
                int64_t esc = p->pat[p->pos++];
                if (esc == 'n') hi = '\n';
                else if (esc == 't') hi = '\t';
                else hi = esc;
            }
            cls_set_range(bits, ch, hi);
        } else {
            cls_set(bits, ch);
        }
    }
    if (p->pos < p->len && p->pat[p->pos] == ']') {
        p->pos++;
    }
    if (neg) {
        for (int k = 0; k < 4; ++k) {
            bits[k] = ~bits[k];
        }
    }
    int64_t cid = ast_new_cls(p->ast, bits);
    return ast_new_node(p->ast, AST_CLS, cid, 0);
}

static int64_t parse_atom(Parser *p) {
    int64_t ch = p->pat[p->pos];
    if (ch == '(') {
        p->pos++;
        int64_t inner = parse_expr(p);
        if (p->pos < p->len && p->pat[p->pos] == ')') p->pos++;
        return inner;
    }
    if (ch == '[') {
        return parse_class(p);
    }
    if (ch == '.') {
        p->pos++;
        uint32_t bits[4] = { 0xffffffffu, 0xffffffffu, 0xffffffffu, 0xffffffffu };
        bits[0] &= ~(1u << 10); /* exclude '\n' */
        int64_t cid = ast_new_cls(p->ast, bits);
        return ast_new_node(p->ast, AST_CLS, cid, 0);
    }
    if (ch == '\\' && p->pos + 1 < p->len) {
        p->pos++;
        int64_t esc = p->pat[p->pos++];
        if (esc == 'd' || esc == 'D' || esc == 'w' || esc == 'W' ||
            esc == 's' || esc == 'S') {
            uint32_t bits[4] = { 0, 0, 0, 0 };
            cls_add_escape(bits, esc);
            int64_t cid = ast_new_cls(p->ast, bits);
            return ast_new_node(p->ast, AST_CLS, cid, 0);
        }
        if (esc == 'n') esc = '\n';
        else if (esc == 't') esc = '\t';
        return ast_new_node(p->ast, AST_LIT, esc, 0);
    }
    p->pos++;
    return ast_new_node(p->ast, AST_LIT, ch, 0);
}

static int64_t parse_factor(Parser *p) {
    int64_t node = parse_atom(p);
    while (p->pos < p->len) {
        int64_t ch = p->pat[p->pos];
        if (ch == '*') {
            p->pos++;
            node = ast_new_node(p->ast, AST_STAR, node, 0);
        } else if (ch == '+') {
            p->pos++;
            node = ast_new_node(p->ast, AST_PLUS, node, 0);
        } else if (ch == '?') {
            p->pos++;
            node = ast_new_node(p->ast, AST_OPT, node, 0);
        } else if (ch == '{') {
            p->pos++;
            int64_t lo = 0;
            while (p->pos < p->len && p->pat[p->pos] >= '0' && p->pat[p->pos] <= '9') {
                lo = lo * 10 + (p->pat[p->pos++] - '0');
            }
            int64_t hi = lo;
            if (p->pos < p->len && p->pat[p->pos] == ',') {
                p->pos++;
                hi = 0;
                while (p->pos < p->len && p->pat[p->pos] >= '0' && p->pat[p->pos] <= '9') {
                    hi = hi * 10 + (p->pat[p->pos++] - '0');
                }
            }
            if (p->pos < p->len && p->pat[p->pos] == '}') p->pos++;
            node = ast_new_node(p->ast, AST_REP, node, lo * 256 + hi);
        } else {
            break;
        }
    }
    return node;
}

static int64_t parse_term(Parser *p) {
    int64_t node = -1;
    while (p->pos < p->len && p->pat[p->pos] != '|' && p->pat[p->pos] != ')') {
        int64_t f = parse_factor(p);
        if (node < 0) node = f;
        else node = ast_new_node(p->ast, AST_CAT, node, f);
    }
    if (node < 0) return ast_new_node(p->ast, AST_EMPTY, 0, 0);
    return node;
}

static int64_t parse_expr(Parser *p) {
    int64_t node = parse_term(p);
    while (p->pos < p->len && p->pat[p->pos] == '|') {
        p->pos++;
        int64_t rhs = parse_term(p);
        node = ast_new_node(p->ast, AST_ALT, node, rhs);
    }
    return node;
}

/* ---------- Thompson NFA Construction ---------- */

static int64_t nfa_add(Nfa *nfa, int64_t kind, int64_t val, int64_t o1, int64_t o2) {
    int64_t id = nfa->n_states++;
    nfa->kind[id] = kind;
    nfa->val[id] = val;
    nfa->out1[id] = o1;
    nfa->out2[id] = o2;
    return id;
}

static Frag build_nfa_node(const AstArena *ast, Nfa *nfa, int64_t id) {
    int64_t k = ast->kind[id];
    if (k == AST_EMPTY) {
        int64_t s = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        Frag f = { s, s };
        return f;
    }
    if (k == AST_LIT) {
        int64_t e = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        int64_t s = nfa_add(nfa, NFA_LIT, ast->a[id], e, -1);
        Frag f = { s, e };
        return f;
    }
    if (k == AST_CLS) {
        int64_t e = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        int64_t s = nfa_add(nfa, NFA_CLS, ast->a[id], e, -1);
        Frag f = { s, e };
        return f;
    }
    if (k == AST_CAT) {
        Frag l = build_nfa_node(ast, nfa, ast->a[id]);
        Frag r = build_nfa_node(ast, nfa, ast->b[id]);
        nfa->out1[l.end] = r.start;
        Frag f = { l.start, r.end };
        return f;
    }
    if (k == AST_ALT) {
        Frag l = build_nfa_node(ast, nfa, ast->a[id]);
        Frag r = build_nfa_node(ast, nfa, ast->b[id]);
        int64_t s = nfa_add(nfa, NFA_EPS, 0, l.start, r.start);
        int64_t e = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        nfa->out1[l.end] = e;
        nfa->out1[r.end] = e;
        Frag f = { s, e };
        return f;
    }
    if (k == AST_STAR) {
        Frag x = build_nfa_node(ast, nfa, ast->a[id]);
        int64_t e = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        int64_t s = nfa_add(nfa, NFA_EPS, 0, x.start, e);
        nfa->out1[x.end] = x.start;
        nfa->out2[x.end] = e;
        Frag f = { s, e };
        return f;
    }
    if (k == AST_PLUS) {
        Frag x = build_nfa_node(ast, nfa, ast->a[id]);
        int64_t e = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        nfa->out1[x.end] = x.start;
        nfa->out2[x.end] = e;
        Frag f = { x.start, e };
        return f;
    }
    if (k == AST_OPT) {
        Frag x = build_nfa_node(ast, nfa, ast->a[id]);
        int64_t e = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        int64_t s = nfa_add(nfa, NFA_EPS, 0, x.start, e);
        nfa->out1[x.end] = e;
        Frag f = { s, e };
        return f;
    }
    /* AST_REP */
    int64_t child = ast->a[id];
    int64_t lo = ast->b[id] / 256;
    int64_t hi = ast->b[id] % 256;
    int64_t cur_s = -1;
    int64_t cur_e = -1;
    for (int64_t i = 0; i < lo; ++i) {
        Frag x = build_nfa_node(ast, nfa, child);
        if (cur_s < 0) {
            cur_s = x.start;
            cur_e = x.end;
        } else {
            nfa->out1[cur_e] = x.start;
            cur_e = x.end;
        }
    }
    for (int64_t i = lo; i < hi; ++i) {
        Frag x = build_nfa_node(ast, nfa, child);
        int64_t e = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        int64_t s = nfa_add(nfa, NFA_EPS, 0, x.start, e);
        nfa->out1[x.end] = e;
        if (cur_s < 0) {
            cur_s = s;
            cur_e = e;
        } else {
            nfa->out1[cur_e] = s;
            cur_e = e;
        }
    }
    if (cur_s < 0) {
        int64_t s = nfa_add(nfa, NFA_EPS, 0, -1, -1);
        Frag f = { s, s };
        return f;
    }
    Frag f = { cur_s, cur_e };
    return f;
}

/* ---------- Subset Construction (NFA -> DFA) ---------- */

static void eps_closure(const Nfa *nfa, const uint32_t seed[BIT_WORDS], uint32_t out[BIT_WORDS]) {
    int64_t stk[MAX_NFA_STATES];
    int64_t sp = 0;
    for (int w = 0; w < BIT_WORDS; ++w) {
        out[w] = seed[w];
        uint32_t m = seed[w];
        for (int b = 0; b < 32; ++b) {
            if ((m >> b) & 1u) {
                stk[sp++] = (int64_t)(w * 32 + b);
            }
        }
    }
    while (sp > 0) {
        int64_t u = stk[--sp];
        if (nfa->kind[u] == NFA_EPS) {
            int64_t v1 = nfa->out1[u];
            if (v1 >= 0) {
                if (((out[v1 >> 5] >> (v1 & 31)) & 1u) == 0u) {
                    out[v1 >> 5] |= (1u << (v1 & 31));
                    stk[sp++] = v1;
                }
            }
            int64_t v2 = nfa->out2[u];
            if (v2 >= 0) {
                if (((out[v2 >> 5] >> (v2 & 31)) & 1u) == 0u) {
                    out[v2 >> 5] |= (1u << (v2 & 31));
                    stk[sp++] = v2;
                }
            }
        }
    }
}

static uint32_t hash_bitset(const uint32_t bits[BIT_WORDS]) {
    uint64_t h = 2166136261ULL;
    for (int w = 0; w < BIT_WORDS; ++w) {
        h = ((h ^ (uint64_t)bits[w]) * 16777619ULL) & U32_MASK;
    }
    return (uint32_t)h;
}

static int bitset_eq(const uint32_t *a, const uint32_t *b) {
    for (int w = 0; w < BIT_WORDS; ++w) {
        if (a[w] != b[w]) return 0;
    }
    return 1;
}

static void subset_construct(const Nfa *nfa, Dfa *dfa) {
    uint32_t sets[MAX_DFA_STATES * BIT_WORDS];
    int64_t ht[HT_CAP];
    memset(ht, 0, sizeof(ht));

    uint32_t seed[BIT_WORDS] = { 0, 0, 0, 0, 0, 0 };
    seed[nfa->start >> 5] |= (1u << (nfa->start & 31));
    uint32_t start_cl[BIT_WORDS];
    eps_closure(nfa, seed, start_cl);

    for (int w = 0; w < BIT_WORDS; ++w) sets[w] = start_cl[w];
    uint32_t sh = hash_bitset(start_cl) & HT_MASK;
    ht[sh] = 1; /* state 0 + 1 */

    dfa->n_states = 1;
    dfa->start = 0;
    dfa->accept[0] = (int64_t)((start_cl[nfa->acc_state >> 5] >> (nfa->acc_state & 31)) & 1u);

    int64_t head = 0;
    while (head < dfa->n_states) {
        const uint32_t *cur = &sets[head * BIT_WORDS];
        int64_t active[MAX_NFA_STATES];
        int64_t n_act = 0;
        for (int w = 0; w < BIT_WORDS; ++w) {
            uint32_t m = cur[w];
            if (m == 0u) continue;
            for (int b = 0; b < 32; ++b) {
                if ((m >> b) & 1u) {
                    int64_t u = (int64_t)(w * 32 + b);
                    if (nfa->kind[u] == NFA_LIT || nfa->kind[u] == NFA_CLS) {
                        active[n_act++] = u;
                    }
                }
            }
        }
        for (int64_t c = 0; c < ALPHA; ++c) {
            uint32_t mv[BIT_WORDS] = { 0, 0, 0, 0, 0, 0 };
            int any = 0;
            for (int64_t k = 0; k < n_act; ++k) {
                int64_t u = active[k];
                int hit = 0;
                if (nfa->kind[u] == NFA_LIT) {
                    hit = (nfa->val[u] == c);
                } else {
                    int64_t cid = nfa->val[u];
                    hit = (int)((nfa->cls_bits[cid * 4 + (c >> 5)] >> (c & 31)) & 1u);
                }
                if (hit) {
                    int64_t dst = nfa->out1[u];
                    if (dst >= 0) {
                        mv[dst >> 5] |= (1u << (dst & 31));
                        any = 1;
                    }
                }
            }
            if (!any) {
                dfa->trans[head * ALPHA + c] = -1;
            } else {
                uint32_t cl[BIT_WORDS];
                eps_closure(nfa, mv, cl);
                int64_t slot = (int64_t)(hash_bitset(cl) & HT_MASK);
                int64_t found = -1;
                while (1) {
                    int64_t ent = ht[slot];
                    if (ent == 0) {
                        int64_t ns = dfa->n_states++;
                        for (int w = 0; w < BIT_WORDS; ++w) {
                            sets[ns * BIT_WORDS + w] = cl[w];
                        }
                        dfa->accept[ns] = (int64_t)((cl[nfa->acc_state >> 5] >> (nfa->acc_state & 31)) & 1u);
                        ht[slot] = ns + 1;
                        found = ns;
                        break;
                    }
                    int64_t cand = ent - 1;
                    if (bitset_eq(&sets[cand * BIT_WORDS], cl)) {
                        found = cand;
                        break;
                    }
                    slot = (slot + 1) & HT_MASK;
                }
                dfa->trans[head * ALPHA + c] = found;
            }
        }
        head++;
    }
}

/* ---------- Moore Partition-Refinement DFA Minimization ---------- */

static void minimize_dfa(const Dfa *src, Dfa *dst) {
    int64_t n = src->n_states;
    int64_t part[MAX_DFA_STATES];
    int64_t new_part[MAX_DFA_STATES];
    int64_t rep[MAX_DFA_STATES];
    uint32_t sig[MAX_DFA_STATES];

    int has0 = 0;
    int has1 = 0;
    for (int64_t s = 0; s < n; ++s) {
        if (src->accept[s] == 0) has0 = 1;
        else has1 = 1;
    }
    int64_t num_parts = 0;
    if (has0 && has1) {
        for (int64_t s = 0; s < n; ++s) {
            part[s] = (src->accept[s] == src->accept[0]) ? 0 : 1;
        }
        num_parts = 2;
    } else {
        for (int64_t s = 0; s < n; ++s) part[s] = 0;
        num_parts = 1;
    }

    int64_t final_reps[MAX_DFA_STATES];
    for (int64_t p = 0; p < num_parts; ++p) final_reps[p] = 0;

    while (1) {
        for (int64_t s = 0; s < n; ++s) {
            uint64_t h = (2166136261ULL ^ (uint64_t)part[s]) * 16777619ULL;
            h &= U32_MASK;
            for (int64_t c = 0; c < ALPHA; ++c) {
                int64_t t = src->trans[s * ALPHA + c];
                uint64_t tp = (t < 0) ? 4095ULL : (uint64_t)part[t];
                h = ((h ^ tp) * 16777619ULL) & U32_MASK;
            }
            sig[s] = (uint32_t)h;
        }
        int64_t np = 0;
        for (int64_t s = 0; s < n; ++s) {
            int64_t found = -1;
            for (int64_t p = 0; p < np; ++p) {
                int64_t r = rep[p];
                if (part[s] == part[r] && sig[s] == sig[r]) {
                    int eq = 1;
                    for (int64_t c = 0; c < ALPHA; ++c) {
                        int64_t ts = src->trans[s * ALPHA + c];
                        int64_t tr = src->trans[r * ALPHA + c];
                        int64_t ps = (ts < 0) ? -1 : part[ts];
                        int64_t pr = (tr < 0) ? -1 : part[tr];
                        if (ps != pr) {
                            eq = 0;
                            break;
                        }
                    }
                    if (eq) {
                        found = p;
                        break;
                    }
                }
            }
            if (found >= 0) {
                new_part[s] = found;
            } else {
                new_part[s] = np;
                rep[np] = s;
                np++;
            }
        }
        for (int64_t p = 0; p < np; ++p) final_reps[p] = rep[p];
        if (np == num_parts) {
            for (int64_t s = 0; s < n; ++s) part[s] = new_part[s];
            break;
        }
        for (int64_t s = 0; s < n; ++s) part[s] = new_part[s];
        num_parts = np;
    }

    dst->n_states = num_parts;
    dst->start = part[src->start];
    for (int64_t p = 0; p < num_parts; ++p) {
        int64_t r = final_reps[p];
        dst->accept[p] = src->accept[r];
        for (int64_t c = 0; c < ALPHA; ++c) {
            int64_t t = src->trans[r * ALPHA + c];
            dst->trans[p * ALPHA + c] = (t < 0) ? -1 : part[t];
        }
    }
}

static void compile_regex(const char *pat_str, CompiledRegex *out) {
    AstArena ast;
    ast.n_nodes = 0;
    ast.n_cls = 0;
    Parser p;
    p.pat = (const uint8_t *)pat_str;
    p.len = (int64_t)strlen(pat_str);
    p.pos = 0;
    p.ast = &ast;
    int64_t root = parse_expr(&p);

    Nfa nfa;
    nfa.n_states = 0;
    nfa.n_cls = ast.n_cls;
    for (int64_t i = 0; i < ast.n_cls * 4; ++i) {
        nfa.cls_bits[i] = ast.cls_bits[i];
    }
    Frag f = build_nfa_node(&ast, &nfa, root);
    nfa.start = f.start;
    nfa.acc_state = f.end;
    nfa.kind[f.end] = NFA_ACC;

    Dfa raw;
    subset_construct(&nfa, &raw);
    minimize_dfa(&raw, &out->dfa);
    out->nfa_states = nfa.n_states;
    out->raw_dfa_states = raw.n_states;
    out->min_dfa_states = out->dfa.n_states;
}

typedef struct {
    int64_t matches;
    int64_t span_sum;
    U64 digest;
} ScanRes;

static ScanRes scan_dfa(const Dfa *dfa, const uint8_t *buf, int64_t start_off, int64_t len, U64 h) {
    int64_t matches = 0;
    int64_t span_sum = 0;
    int64_t start = dfa->start;
    const int64_t *trans = dfa->trans;
    const int64_t *accept = dfa->accept;
    int64_t pos = start_off;

    while (pos < len) {
        int64_t b0 = (int64_t)(buf[pos] & 127u);
        int64_t s1 = trans[start * ALPHA + b0];
        if (s1 < 0) {
            pos++;
            continue;
        }
        int64_t j = pos + 1;
        int64_t st = s1;
        int64_t last_end = (accept[st] != 0) ? j : -1;
        while (j < len) {
            int64_t b = (int64_t)(buf[j] & 127u);
            st = trans[st * ALPHA + b];
            if (st < 0) break;
            j++;
            if (accept[st] != 0) last_end = j;
        }
        if (last_end > pos) {
            int64_t span = last_end - pos;
            matches++;
            span_sum += span;
            h = fnv_u32(h, (uint64_t)pos);
            h = fnv_u32(h, (uint64_t)span);
            pos = last_end;
        } else {
            pos++;
        }
    }
    ScanRes res = { matches, span_sum, h };
    return res;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? (parse_pos_int(argv[1], 1) & SCALE_MASK) : 1;
    int64_t passes = BASE_PASSES * scale;

    static const char *PATTERNS[NUM_PATTERNS] = {
        "\\d{4}-\\d{2}-\\d{2}T\\d{2}:\\d{2}:\\d{2}\\.\\d{3}Z",
        "\\[(WARN|ERROR|FATAL)\\]",
        "\\d{1,3}\\.\\d{1,3}\\.\\d{1,3}\\.\\d{1,3}",
        "[a-z][a-z0-9._-]+@[a-z0-9-]+\\.(io|dev|net|org)",
        "(req|trc)_[0-9a-f]{8,12}",
        "/api/v[1-3]/[a-z]+(/[a-z0-9_-]+)+",
        "status=(4[0-9]{2}|5[0-9]{2})",
        "lat=[1-9]\\d{2,3}(\\.\\d)?ms",
        "svc=[a-z]+-(gw|api|db|cache|worker)",
        "err=[A-Z]+(_[A-Z]+)+",
        "bytes=[1-9]\\d{4,6}",
        "(token|session|timeout|retry)[^ =,\\n]*=(ok|fail|expired|429|503)"
    };

    uint8_t *log_buf = (uint8_t *)malloc((size_t)LOG_LEN);
    CompiledRegex *compiled = (CompiledRegex *)malloc((size_t)NUM_PATTERNS * sizeof(CompiledRegex));
    if (log_buf == NULL || compiled == NULL) {
        free(log_buf);
        free(compiled);
        return 1;
    }

    gen_log(log_buf);

    int64_t tot_nfa = 0;
    int64_t tot_raw = 0;
    int64_t tot_min = 0;
    int64_t verify_ok = 1;
    U64 h = { FNV_HI_INIT, FNV_LO_INIT };
    h = fnv_i64(h, scale);
    h = fnv_i64(h, LOG_LEN);

    for (int64_t p = 0; p < NUM_PATTERNS; ++p) {
        compile_regex(PATTERNS[p], &compiled[p]);
        tot_nfa += compiled[p].nfa_states;
        tot_raw += compiled[p].raw_dfa_states;
        tot_min += compiled[p].min_dfa_states;
        if (compiled[p].min_dfa_states <= 0 ||
            compiled[p].min_dfa_states > compiled[p].raw_dfa_states) {
            verify_ok = 0;
        }
        h = fnv_i64(h, compiled[p].nfa_states);
        h = fnv_i64(h, compiled[p].raw_dfa_states);
        h = fnv_i64(h, compiled[p].min_dfa_states);
    }

    int64_t tot_matches = 0;
    int64_t tot_spans = 0;
    for (int64_t r = 0; r < passes; ++r) {
        int64_t start_off = (r * 13) & 1023;
        for (int64_t p = 0; p < NUM_PATTERNS; ++p) {
            ScanRes sr = scan_dfa(&compiled[p].dfa, log_buf, start_off, LOG_LEN, h);
            tot_matches += sr.matches;
            tot_spans += sr.span_sum;
            h = sr.digest;
        }
    }

    h = fnv_i64(h, tot_matches);
    h = fnv_i64(h, tot_spans);
    if (tot_matches <= 0 || tot_spans <= tot_matches) verify_ok = 0;

    char hex[17];
    fnv_hex(h, hex);
    printf("regex_dfa_engine scale=%lld log_bytes=%d patterns=%d passes=%lld "
           "nfa_states=%lld raw_dfa_states=%lld min_dfa_states=%lld "
           "matches=%lld span_sum=%lld verify=%lld/1 fnv64=%s\n",
           (long long)scale, LOG_LEN, NUM_PATTERNS, (long long)passes,
           (long long)tot_nfa, (long long)tot_raw, (long long)tot_min,
           (long long)tot_matches, (long long)tot_spans,
           (long long)verify_ok, hex);

    free(log_buf);
    free(compiled);
    return 0;
}
