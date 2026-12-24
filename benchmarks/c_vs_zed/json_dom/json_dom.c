/*
 * RFC 8259 JSON Lexer, Recursive-Descent Parser, Flat-Arena DOM Builder,
 * and Tree Query/Aggregation Benchmark (C99 Reference).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum TokKind {
    TK_LBRACE = 1,
    TK_RBRACE = 2,
    TK_LBRACK = 3,
    TK_RBRACK = 4,
    TK_COLON = 5,
    TK_COMMA = 6,
    TK_NULL = 7,
    TK_FALSE = 8,
    TK_TRUE = 9,
    TK_INT = 10,
    TK_STR = 11,
    TK_EOF = 12
};

enum NodeKind {
    N_NULL = 0,
    N_FALSE = 1,
    N_TRUE = 2,
    N_INT = 3,
    N_STR = 4,
    N_ARR = 5,
    N_OBJ = 6
};

typedef struct {
    uint8_t *data;
    int len;
    int cap;
} ByteBuf;

typedef struct {
    int64_t *data;
    int len;
    int cap;
} IntVec;

typedef struct {
    IntVec kind;
    IntVec val;
    ByteBuf str_bytes;
    IntVec str_off;
    IntVec str_len;
    int ok;
} TokenStream;

typedef struct {
    IntVec kind;
    IntVec val;
    IntVec key_id;
    IntVec first_child;
    IntVec next_sib;
    IntVec depth;
    int pos;
    int ok;
} DomArena;

typedef struct {
    int64_t nodes;
    int64_t strings;
    int64_t int_sum;
    int64_t ok_events;
    int64_t ok_latency;
    uint64_t fnv;
} DocStats;

static void bb_init(ByteBuf *b, int cap) {
    b->data = (uint8_t *)malloc((size_t)cap);
    b->len = 0;
    b->cap = cap;
}

static void bb_free(ByteBuf *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
}

static void bb_push(ByteBuf *b, uint8_t v) {
    if (b->len >= b->cap) {
        b->cap = b->cap > 0 ? b->cap * 2 : 64;
        b->data = (uint8_t *)realloc(b->data, (size_t)b->cap);
    }
    b->data[b->len++] = v;
}

static void bb_push_str(ByteBuf *b, const char *s) {
    while (*s) {
        bb_push(b, (uint8_t)(*s));
        s++;
    }
}

static void bb_push_int(ByteBuf *b, int64_t v) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%lld", (long long)v);
    for (int i = 0; i < n; i++) {
        bb_push(b, (uint8_t)tmp[i]);
    }
}

static void iv_init(IntVec *v, int cap) {
    v->data = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    v->len = 0;
    v->cap = cap;
}

static void iv_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void iv_push(IntVec *v, int64_t x) {
    if (v->len >= v->cap) {
        v->cap = v->cap > 0 ? v->cap * 2 : 64;
        v->data = (int64_t *)realloc(v->data, (size_t)v->cap * sizeof(int64_t));
    }
    v->data[v->len++] = x;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static uint64_t fnv64_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * 0x100000001b3ULL;
}

static uint64_t fnv64_i32(uint64_t h, int64_t v) {
    uint32_t u = (uint32_t)(v & 0xFFFFFFFFLL);
    h = fnv64_byte(h, (uint8_t)(u & 0xFFu));
    h = fnv64_byte(h, (uint8_t)((u >> 8) & 0xFFu));
    h = fnv64_byte(h, (uint8_t)((u >> 16) & 0xFFu));
    h = fnv64_byte(h, (uint8_t)((u >> 24) & 0xFFu));
    return h;
}

static void generate_event(ByteBuf *b, int doc_id, int ev_idx, int64_t *seed) {
    static const char *kinds[4] = {"req", "gc", "io", "net"};
    int64_t s1 = lcg_next(*seed);
    int64_t s2 = lcg_next(s1);
    int64_t s3 = lcg_next(s2);
    int64_t s4 = lcg_next(s3);
    if (ev_idx > 0) bb_push(b, ',');
    bb_push_str(b, "{\"id\":");
    bb_push_int(b, (int64_t)(doc_id * 16 + ev_idx + 1));
    bb_push_str(b, ",\"kind\":\"");
    bb_push_str(b, kinds[s1 % 4]);
    bb_push_str(b, "\",\"ok\":");
    bb_push_str(b, (s2 % 3 != 0) ? "true" : "false");
    bb_push_str(b, ",\"latency_us\":");
    bb_push_int(b, (s3 % 2500) - 250);
    bb_push_str(b, ",\"msg\":\"op\\t\\\"ok\\\"\\n\\u0042\\u00e9\\u2605_");
    bb_push_int(b, ev_idx);
    bb_push_str(b, "\",\"attrs\":{\"code\":");
    bb_push_int(b, 200 + (s4 % 5) * 100);
    bb_push_str(b, ",\"note\":");
    if ((doc_id + ev_idx) % 3 == 0) {
        bb_push_str(b, "null");
    } else {
        bb_push_str(b, "\"edge\\\\path\\/v\\b\\f\\r\"");
    }
    bb_push_str(b, ",\"samples\":[");
    int64_t sd = s4;
    for (int m = 0; m < 4; m++) {
        sd = lcg_next(sd);
        if (m > 0) bb_push(b, ',');
        bb_push_int(b, (sd % 1000) - 300);
    }
    bb_push_str(b, "]}}");
    *seed = sd;
}

static void generate_doc(ByteBuf *b, int doc_id) {
    static const char *envs[3] = {"prod-us-west", "staging-eu", "canary-ap"};
    int64_t sd = 1337LL + (int64_t)doc_id * 7919LL;
    int64_t s1 = lcg_next(sd);
    int64_t s2 = lcg_next(s1);
    int64_t s3 = lcg_next(s2);
    bb_push_str(b, "{\"doc_id\":");
    bb_push_int(b, doc_id + 1);
    bb_push_str(b, ",\"service\":\"zed-telemetry\\t\\\"node_");
    bb_push_int(b, doc_id % 17);
    bb_push_str(b, "\\\"\\n\\/v1\",\"env\":\"");
    bb_push_str(b, envs[doc_id % 3]);
    bb_push_str(b, "\",\"active\":");
    bb_push_str(b, (s1 % 2 == 1) ? "true" : "false");
    bb_push_str(b, ",\"error\":");
    if (doc_id % 4 == 0) {
        bb_push_str(b, "null");
    } else {
        bb_push_str(b, "\"warn:\\\"retry\\\"\\\\io\\u0021\"");
    }
    bb_push_str(b, ",\"meta\":{\"host\":\"srv-");
    bb_push_int(b, s2 % 64);
    bb_push_str(b, "\",\"uptime_s\":");
    bb_push_int(b, 1000 + (s3 % 50000));
    bb_push_str(b, ",\"flags\":[true,false,null],\"tags\":[\"alpha\\u0041\",\"beta\\t\\n\"]},\"events\":[");
    sd = s3;
    for (int e = 0; e < 11; e++) {
        generate_event(b, doc_id, e, &sd);
    }
    bb_push_str(b, "]}");
}

static int hex_val(uint8_t c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return (int)(c - 'a' + 10);
    if (c >= 'A' && c <= 'F') return (int)(c - 'A' + 10);
    return -1;
}

static int lex_string(const ByteBuf *src, int *pos, TokenStream *ts) {
    int p = *pos + 1;
    int start_off = ts->str_bytes.len;
    while (p < src->len) {
        uint8_t c = src->data[p];
        if (c == '"') {
            int sid = ts->str_off.len;
            iv_push(&ts->str_off, start_off);
            iv_push(&ts->str_len, ts->str_bytes.len - start_off);
            iv_push(&ts->kind, TK_STR);
            iv_push(&ts->val, sid);
            *pos = p + 1;
            return 1;
        }
        if (c < 0x20) return 0;
        if (c != '\\') {
            bb_push(&ts->str_bytes, c);
            p++;
            continue;
        }
        p++;
        if (p >= src->len) return 0;
        uint8_t esc = src->data[p++];
        if (esc == '"' || esc == '\\' || esc == '/') {
            bb_push(&ts->str_bytes, esc);
        } else if (esc == 'b') {
            bb_push(&ts->str_bytes, 8);
        } else if (esc == 'f') {
            bb_push(&ts->str_bytes, 12);
        } else if (esc == 'n') {
            bb_push(&ts->str_bytes, 10);
        } else if (esc == 'r') {
            bb_push(&ts->str_bytes, 13);
        } else if (esc == 't') {
            bb_push(&ts->str_bytes, 9);
        } else if (esc == 'u') {
            if (p + 4 > src->len) return 0;
            int h0 = hex_val(src->data[p]);
            int h1 = hex_val(src->data[p + 1]);
            int h2 = hex_val(src->data[p + 2]);
            int h3 = hex_val(src->data[p + 3]);
            if (h0 < 0 || h1 < 0 || h2 < 0 || h3 < 0) return 0;
            int cp = (h0 << 12) | (h1 << 8) | (h2 << 4) | h3;
            p += 4;
            if (cp < 0x80) {
                bb_push(&ts->str_bytes, (uint8_t)cp);
            } else if (cp < 0x800) {
                bb_push(&ts->str_bytes, (uint8_t)(0xC0 | (cp >> 6)));
                bb_push(&ts->str_bytes, (uint8_t)(0x80 | (cp & 0x3F)));
            } else {
                bb_push(&ts->str_bytes, (uint8_t)(0xE0 | (cp >> 12)));
                bb_push(&ts->str_bytes, (uint8_t)(0x80 | ((cp >> 6) & 0x3F)));
                bb_push(&ts->str_bytes, (uint8_t)(0x80 | (cp & 0x3F)));
            }
        } else {
            return 0;
        }
    }
    return 0;
}

static int lex_number(const ByteBuf *src, int *pos, TokenStream *ts) {
    int p = *pos;
    int neg = 0;
    if (src->data[p] == '-') {
        neg = 1;
        p++;
        if (p >= src->len) return 0;
    }
    int64_t acc = 0;
    uint8_t c0 = src->data[p];
    if (c0 == '0') {
        p++;
    } else if (c0 >= '1' && c0 <= '9') {
        while (p < src->len && src->data[p] >= '0' && src->data[p] <= '9') {
            acc = acc * 10 + (int64_t)(src->data[p] - '0');
            p++;
        }
    } else {
        return 0;
    }
    if (p < src->len && src->data[p] == '.') {
        p++;
        if (p >= src->len || src->data[p] < '0' || src->data[p] > '9') return 0;
        while (p < src->len && src->data[p] >= '0' && src->data[p] <= '9') p++;
    }
    if (p < src->len && (src->data[p] == 'e' || src->data[p] == 'E')) {
        p++;
        if (p < src->len && (src->data[p] == '+' || src->data[p] == '-')) p++;
        if (p >= src->len || src->data[p] < '0' || src->data[p] > '9') return 0;
        while (p < src->len && src->data[p] >= '0' && src->data[p] <= '9') p++;
    }
    iv_push(&ts->kind, TK_INT);
    iv_push(&ts->val, neg ? -acc : acc);
    *pos = p;
    return 1;
}

static int match_kw(const ByteBuf *src, int p, const char *kw, int klen) {
    if (p + klen > src->len) return 0;
    for (int i = 0; i < klen; i++) {
        if (src->data[p + i] != (uint8_t)kw[i]) return 0;
    }
    return 1;
}

static void lex_json(const ByteBuf *src, TokenStream *ts) {
    iv_init(&ts->kind, 256);
    iv_init(&ts->val, 256);
    bb_init(&ts->str_bytes, 1024);
    iv_init(&ts->str_off, 128);
    iv_init(&ts->str_len, 128);
    ts->ok = 1;
    int p = 0;
    while (p < src->len && ts->ok) {
        uint8_t c = src->data[p];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') {
            p++;
        } else if (c == '{') {
            iv_push(&ts->kind, TK_LBRACE); iv_push(&ts->val, 0); p++;
        } else if (c == '}') {
            iv_push(&ts->kind, TK_RBRACE); iv_push(&ts->val, 0); p++;
        } else if (c == '[') {
            iv_push(&ts->kind, TK_LBRACK); iv_push(&ts->val, 0); p++;
        } else if (c == ']') {
            iv_push(&ts->kind, TK_RBRACK); iv_push(&ts->val, 0); p++;
        } else if (c == ':') {
            iv_push(&ts->kind, TK_COLON); iv_push(&ts->val, 0); p++;
        } else if (c == ',') {
            iv_push(&ts->kind, TK_COMMA); iv_push(&ts->val, 0); p++;
        } else if (c == '"') {
            if (!lex_string(src, &p, ts)) ts->ok = 0;
        } else if (c == '-' || (c >= '0' && c <= '9')) {
            if (!lex_number(src, &p, ts)) ts->ok = 0;
        } else if (c == 't' && match_kw(src, p, "true", 4)) {
            iv_push(&ts->kind, TK_TRUE); iv_push(&ts->val, 1); p += 4;
        } else if (c == 'f' && match_kw(src, p, "false", 5)) {
            iv_push(&ts->kind, TK_FALSE); iv_push(&ts->val, 0); p += 5;
        } else if (c == 'n' && match_kw(src, p, "null", 4)) {
            iv_push(&ts->kind, TK_NULL); iv_push(&ts->val, 0); p += 4;
        } else {
            ts->ok = 0;
        }
    }
    iv_push(&ts->kind, TK_EOF);
    iv_push(&ts->val, 0);
}

static void ts_free(TokenStream *ts) {
    iv_free(&ts->kind);
    iv_free(&ts->val);
    bb_free(&ts->str_bytes);
    iv_free(&ts->str_off);
    iv_free(&ts->str_len);
}

static int dom_alloc(DomArena *dom, int kind, int64_t val, int key_id, int depth) {
    int id = dom->kind.len;
    iv_push(&dom->kind, kind);
    iv_push(&dom->val, val);
    iv_push(&dom->key_id, key_id);
    iv_push(&dom->first_child, -1);
    iv_push(&dom->next_sib, -1);
    iv_push(&dom->depth, depth);
    return id;
}

static int parse_value(const TokenStream *ts, DomArena *dom, int key_id, int depth) {
    if (!dom->ok || depth > 64 || dom->pos >= ts->kind.len) {
        dom->ok = 0;
        return -1;
    }
    int tk = (int)ts->kind.data[dom->pos];
    int64_t tv = ts->val.data[dom->pos];
    if (tk == TK_NULL) { dom->pos++; return dom_alloc(dom, N_NULL, 0, key_id, depth); }
    if (tk == TK_FALSE) { dom->pos++; return dom_alloc(dom, N_FALSE, 0, key_id, depth); }
    if (tk == TK_TRUE) { dom->pos++; return dom_alloc(dom, N_TRUE, 1, key_id, depth); }
    if (tk == TK_INT) { dom->pos++; return dom_alloc(dom, N_INT, tv, key_id, depth); }
    if (tk == TK_STR) { dom->pos++; return dom_alloc(dom, N_STR, tv, key_id, depth); }
    if (tk == TK_LBRACK) {
        dom->pos++;
        int aid = dom_alloc(dom, N_ARR, 0, key_id, depth);
        if (dom->pos < ts->kind.len && ts->kind.data[dom->pos] == TK_RBRACK) {
            dom->pos++;
            return aid;
        }
        int prev = -1;
        int cnt = 0;
        while (dom->ok) {
            int cid = parse_value(ts, dom, -1, depth + 1);
            if (!dom->ok) return -1;
            if (prev < 0) dom->first_child.data[aid] = cid;
            else dom->next_sib.data[prev] = cid;
            prev = cid;
            cnt++;
            if (dom->pos < ts->kind.len && ts->kind.data[dom->pos] == TK_COMMA) {
                dom->pos++;
            } else if (dom->pos < ts->kind.len && ts->kind.data[dom->pos] == TK_RBRACK) {
                dom->pos++;
                break;
            } else {
                dom->ok = 0;
                return -1;
            }
        }
        dom->val.data[aid] = cnt;
        return aid;
    }
    if (tk == TK_LBRACE) {
        dom->pos++;
        int oid = dom_alloc(dom, N_OBJ, 0, key_id, depth);
        if (dom->pos < ts->kind.len && ts->kind.data[dom->pos] == TK_RBRACE) {
            dom->pos++;
            return oid;
        }
        int prev = -1;
        int cnt = 0;
        while (dom->ok) {
            if (dom->pos >= ts->kind.len || ts->kind.data[dom->pos] != TK_STR) {
                dom->ok = 0;
                return -1;
            }
            int kid = (int)ts->val.data[dom->pos++];
            if (dom->pos >= ts->kind.len || ts->kind.data[dom->pos] != TK_COLON) {
                dom->ok = 0;
                return -1;
            }
            dom->pos++;
            int cid = parse_value(ts, dom, kid, depth + 1);
            if (!dom->ok) return -1;
            if (prev < 0) dom->first_child.data[oid] = cid;
            else dom->next_sib.data[prev] = cid;
            prev = cid;
            cnt++;
            if (dom->pos < ts->kind.len && ts->kind.data[dom->pos] == TK_COMMA) {
                dom->pos++;
            } else if (dom->pos < ts->kind.len && ts->kind.data[dom->pos] == TK_RBRACE) {
                dom->pos++;
                break;
            } else {
                dom->ok = 0;
                return -1;
            }
        }
        dom->val.data[oid] = cnt;
        return oid;
    }
    dom->ok = 0;
    return -1;
}

static int parse_dom(const TokenStream *ts, DomArena *dom) {
    iv_init(&dom->kind, 256);
    iv_init(&dom->val, 256);
    iv_init(&dom->key_id, 256);
    iv_init(&dom->first_child, 256);
    iv_init(&dom->next_sib, 256);
    iv_init(&dom->depth, 256);
    dom->pos = 0;
    dom->ok = ts->ok;
    int root = parse_value(ts, dom, -1, 0);
    if (dom->ok && (dom->pos >= ts->kind.len || ts->kind.data[dom->pos] != TK_EOF)) {
        dom->ok = 0;
    }
    return root;
}

static void dom_free(DomArena *dom) {
    iv_free(&dom->kind);
    iv_free(&dom->val);
    iv_free(&dom->key_id);
    iv_free(&dom->first_child);
    iv_free(&dom->next_sib);
    iv_free(&dom->depth);
}

static int str_eq_lit(const TokenStream *ts, int sid, const char *lit) {
    int off = (int)ts->str_off.data[sid];
    int len = (int)ts->str_len.data[sid];
    int l2 = (int)strlen(lit);
    if (len != l2) return 0;
    for (int i = 0; i < len; i++) {
        if (ts->str_bytes.data[off + i] != (uint8_t)lit[i]) return 0;
    }
    return 1;
}

static int dom_find_key(const DomArena *dom, const TokenStream *ts, int obj_id, const char *key) {
    if (obj_id < 0 || dom->kind.data[obj_id] != N_OBJ) return -1;
    int c = (int)dom->first_child.data[obj_id];
    while (c >= 0) {
        int kid = (int)dom->key_id.data[c];
        if (kid >= 0 && str_eq_lit(ts, kid, key)) return c;
        c = (int)dom->next_sib.data[c];
    }
    return -1;
}

static uint64_t hash_pool_str(uint64_t h, const TokenStream *ts, int sid) {
    int off = (int)ts->str_off.data[sid];
    int len = (int)ts->str_len.data[sid];
    h = fnv64_i32(h, len);
    for (int i = 0; i < len; i++) {
        h = fnv64_byte(h, ts->str_bytes.data[off + i]);
    }
    return h;
}

static DocStats query_dom(const DomArena *dom, const TokenStream *ts, int root) {
    DocStats st = {0, 0, 0, 0, 0, 0xcbf29ce484222325ULL};
    IntVec stk;
    iv_init(&stk, 128);
    if (root >= 0) iv_push(&stk, root);
    while (stk.len > 0) {
        int u = (int)stk.data[--stk.len];
        int k = (int)dom->kind.data[u];
        int64_t v = dom->val.data[u];
        int kid = (int)dom->key_id.data[u];
        int d = (int)dom->depth.data[u];
        st.nodes++;
        st.fnv = fnv64_byte(st.fnv, (uint8_t)k);
        st.fnv = fnv64_byte(st.fnv, (uint8_t)d);
        if (kid >= 0) {
            st.fnv = hash_pool_str(st.fnv, ts, kid);
        }
        if (k == N_INT) {
            st.int_sum += v;
            st.fnv = fnv64_i32(st.fnv, v);
        } else if (k == N_STR) {
            st.strings++;
            st.fnv = hash_pool_str(st.fnv, ts, (int)v);
        } else if (k == N_ARR || k == N_OBJ) {
            st.fnv = fnv64_i32(st.fnv, v);
        }
        int ns = (int)dom->next_sib.data[u];
        int fc = (int)dom->first_child.data[u];
        if (ns >= 0) iv_push(&stk, ns);
        if (fc >= 0) iv_push(&stk, fc);
    }
    iv_free(&stk);
    int ev_arr = dom_find_key(dom, ts, root, "events");
    if (ev_arr >= 0 && dom->kind.data[ev_arr] == N_ARR) {
        int ev = (int)dom->first_child.data[ev_arr];
        while (ev >= 0) {
            int ok_n = dom_find_key(dom, ts, ev, "ok");
            int lat_n = dom_find_key(dom, ts, ev, "latency_us");
            if (ok_n >= 0 && dom->kind.data[ok_n] == N_TRUE &&
                lat_n >= 0 && dom->kind.data[lat_n] == N_INT) {
                st.ok_events++;
                st.ok_latency += dom->val.data[lat_n];
            }
            ev = (int)dom->next_sib.data[ev];
        }
    }
    st.fnv = fnv64_i32(st.fnv, st.ok_events);
    st.fnv = fnv64_i32(st.fnv, st.ok_latency);
    return st;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int num_docs = 64 * scale;
    int64_t docs_parsed = 0;
    int64_t total_bytes = 0;
    int64_t total_nodes = 0;
    int64_t total_strings = 0;
    int64_t int_sum = 0;
    int64_t ok_events = 0;
    int64_t ok_latency = 0;
    uint64_t agg_fnv = 0xcbf29ce484222325ULL;

    for (int d = 0; d < num_docs; d++) {
        ByteBuf buf;
        bb_init(&buf, 2048);
        generate_doc(&buf, d);
        total_bytes += buf.len;
        TokenStream ts;
        lex_json(&buf, &ts);
        DomArena dom;
        int root = parse_dom(&ts, &dom);
        if (ts.ok && dom.ok && root >= 0) {
            DocStats st = query_dom(&dom, &ts, root);
            docs_parsed++;
            total_nodes += st.nodes;
            total_strings += st.strings;
            int_sum += st.int_sum;
            ok_events += st.ok_events;
            ok_latency += st.ok_latency;
            agg_fnv = fnv64_i32(agg_fnv, (int64_t)(st.fnv & 0xFFFFFFFFULL));
            agg_fnv = fnv64_i32(agg_fnv, (int64_t)((st.fnv >> 32) & 0xFFFFFFFFULL));
        }
        dom_free(&dom);
        ts_free(&ts);
        bb_free(&buf);
    }

    printf("bench=json_dom scale=%d docs_parsed=%lld total_bytes=%lld\n",
           scale, (long long)docs_parsed, (long long)total_bytes);
    printf("dom total_nodes=%lld total_strings=%lld int_sum=%lld ok_events=%lld ok_latency=%lld\n",
           (long long)total_nodes, (long long)total_strings, (long long)int_sum,
           (long long)ok_events, (long long)ok_latency);
    printf("result fnv64=%016llx\n", (unsigned long long)agg_fnv);
    return (docs_parsed == num_docs) ? 0 : 1;
}
