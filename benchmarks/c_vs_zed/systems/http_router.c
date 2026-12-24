#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum {
    DEFAULT_REQS = 5000,
    MAX_NODES = 128,
    MAX_SEG_POOL = 2048,
    MAX_REQ_BUF = 512,
    KIND_STATIC = 0,
    KIND_PARAM = 1,
    KIND_WILD = 2,
    METH_GET = 0,
    METH_POST = 1,
    METH_PUT = 2,
    METH_DEL = 3,
    METH_UNK = -1
};

typedef struct {
    int kind[MAX_NODES];
    int seg_off[MAX_NODES];
    int seg_len[MAX_NODES];
    int first_child[MAX_NODES];
    int next_sib[MAX_NODES];
    int handler[MAX_NODES * 4];
    int node_count;
    uint8_t seg_pool[MAX_SEG_POOL];
    int seg_pool_len;
} RadixRouter;

typedef struct {
    int method;
    int path_start;
    int path_end;
    int query_start;
    int query_end;
    int hdr_count;
    int req_id;
} ParsedReq;

typedef struct {
    int status;
    int handler_id;
    int param_count;
    uint32_t param_hash;
} RouteMatch;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static inline uint32_t fnv_step(uint32_t h, uint32_t v) {
    h ^= v;
    h *= 16777619u;
    return h;
}

static void router_init(RadixRouter *r) {
    r->node_count = 1;
    r->seg_pool_len = 0;
    for (int i = 0; i < MAX_NODES; i++) {
        r->kind[i] = KIND_STATIC;
        r->seg_off[i] = 0;
        r->seg_len[i] = 0;
        r->first_child[i] = -1;
        r->next_sib[i] = -1;
        for (int m = 0; m < 4; m++) r->handler[i * 4 + m] = -1;
    }
}

static int seg_equals(const RadixRouter *r, int node, const uint8_t *buf, int off, int len) {
    if (r->seg_len[node] != len) return 0;
    int base = r->seg_off[node];
    for (int i = 0; i < len; i++) {
        if (r->seg_pool[base + i] != buf[off + i]) return 0;
    }
    return 1;
}

static int router_add_node(RadixRouter *r, int parent, int kind, const uint8_t *buf, int off, int len) {
    int id = r->node_count++;
    r->kind[id] = kind;
    r->seg_off[id] = r->seg_pool_len;
    r->seg_len[id] = len;
    for (int i = 0; i < len; i++) r->seg_pool[r->seg_pool_len++] = buf[off + i];
    r->first_child[id] = -1;
    r->next_sib[id] = r->first_child[parent];
    r->first_child[parent] = id;
    return id;
}

static void router_insert(RadixRouter *r, int method, const char *pattern, int handler_id) {
    const uint8_t *pat = (const uint8_t *)pattern;
    int plen = (int)strlen(pattern);
    int pos = 0;
    int cur = 0;
    while (pos < plen) {
        while (pos < plen && pat[pos] == (uint8_t)'/') pos++;
        if (pos >= plen) break;
        int start = pos;
        while (pos < plen && pat[pos] != (uint8_t)'/') pos++;
        int slen = pos - start;
        int kind = KIND_STATIC;
        int seg_start = start;
        int seg_len = slen;
        if (pat[start] == (uint8_t)':') {
            kind = KIND_PARAM;
            seg_start = start + 1;
            seg_len = slen - 1;
        } else if (pat[start] == (uint8_t)'*') {
            kind = KIND_WILD;
            seg_start = start + 1;
            seg_len = slen - 1;
        }
        int found = -1;
        int ch = r->first_child[cur];
        while (ch >= 0) {
            if (r->kind[ch] == kind) {
                if (kind != KIND_STATIC || seg_equals(r, ch, pat, seg_start, seg_len)) {
                    found = ch;
                    break;
                }
            }
            ch = r->next_sib[ch];
        }
        if (found < 0) found = router_add_node(r, cur, kind, pat, seg_start, seg_len);
        cur = found;
        if (kind == KIND_WILD) break;
    }
    if (method >= 0 && method < 4) r->handler[cur * 4 + method] = handler_id;
}

static void build_route_table(RadixRouter *r) {
    router_init(r);
    router_insert(r, METH_GET, "/health", 101);
    router_insert(r, METH_GET, "/api/v1/status", 102);
    router_insert(r, METH_GET, "/api/v1/users", 103);
    router_insert(r, METH_POST, "/api/v1/users", 104);
    router_insert(r, METH_GET, "/api/v1/metrics", 105);
    router_insert(r, METH_POST, "/api/v1/auth/login", 106);
    router_insert(r, METH_POST, "/api/v1/auth/logout", 107);
    router_insert(r, METH_GET, "/api/v1/config/defaults", 108);
    router_insert(r, METH_GET, "/api/v1/users/:id", 201);
    router_insert(r, METH_DEL, "/api/v1/users/:id", 202);
    router_insert(r, METH_GET, "/api/v1/users/:id/posts/:post_id", 203);
    router_insert(r, METH_PUT, "/api/v1/orgs/:org/repos/:repo/issues/:num", 204);
    router_insert(r, METH_GET, "/api/v1/orders/:order_id/items/:item_id", 205);
    router_insert(r, METH_GET, "/static/*filepath", 301);
    router_insert(r, METH_GET, "/api/v1/files/*path", 302);
    router_insert(r, METH_GET, "/legacy/*fallback", 303);
}

static int buf_append_str(uint8_t *buf, int len, const char *s) {
    size_t n = strlen(s);
    for (size_t i = 0; i < n; i++) buf[len++] = (uint8_t)s[i];
    return len;
}

static int buf_append_int(uint8_t *buf, int len, int v) {
    uint8_t tmp[16];
    int n = 0;
    if (v == 0) {
        buf[len++] = (uint8_t)'0';
        return len;
    }
    while (v > 0) {
        tmp[n++] = (uint8_t)('0' + (v % 10));
        v /= 10;
    }
    for (int i = n - 1; i >= 0; i--) buf[len++] = tmp[i];
    return len;
}

static int synthesize_request(uint8_t *buf, int64_t *seed_io, int req_idx) {
    int64_t s = (*seed_io * 1103515245LL + 12345LL) % 2147483647LL;
    int kind = (int)(s % 18);
    s = (s * 1103515245LL + 12345LL) % 2147483647LL;
    int id1 = 10 + (int)(s % 900);
    s = (s * 1103515245LL + 12345LL) % 2147483647LL;
    int id2 = 1 + (int)(s % 500);
    s = (s * 1103515245LL + 12345LL) % 2147483647LL;
    int page = 1 + (int)(s % 20);
    *seed_io = s;

    int len = 0;
    if (kind == 0) len = buf_append_str(buf, len, "GET /health");
    else if (kind == 1) len = buf_append_str(buf, len, "GET /api/v1/status");
    else if (kind == 2) len = buf_append_str(buf, len, "GET /api/v1/users");
    else if (kind == 3) len = buf_append_str(buf, len, "POST /api/v1/users");
    else if (kind == 4) len = buf_append_str(buf, len, "GET /api/v1/metrics");
    else if (kind == 5) len = buf_append_str(buf, len, "POST /api/v1/auth/login");
    else if (kind == 6) len = buf_append_str(buf, len, "POST /api/v1/auth/logout");
    else if (kind == 7) len = buf_append_str(buf, len, "GET /api/v1/config/defaults");
    else if (kind == 8) {
        len = buf_append_str(buf, len, "GET /api/v1/users/");
        len = buf_append_int(buf, len, id1);
    } else if (kind == 9) {
        len = buf_append_str(buf, len, "DELETE /api/v1/users/");
        len = buf_append_int(buf, len, id1);
    } else if (kind == 10) {
        len = buf_append_str(buf, len, "GET /api/v1/users/");
        len = buf_append_int(buf, len, id1);
        len = buf_append_str(buf, len, "/posts/");
        len = buf_append_int(buf, len, id2);
    } else if (kind == 11) {
        len = buf_append_str(buf, len, "PUT /api/v1/orgs/zed/repos/core/issues/");
        len = buf_append_int(buf, len, id1);
    } else if (kind == 12) {
        len = buf_append_str(buf, len, "GET /api/v1/orders/");
        len = buf_append_int(buf, len, id1);
        len = buf_append_str(buf, len, "/items/");
        len = buf_append_int(buf, len, id2);
    } else if (kind == 13) {
        len = buf_append_str(buf, len, "GET /static/assets/js/app_");
        len = buf_append_int(buf, len, id2);
        len = buf_append_str(buf, len, ".bundle");
    } else if (kind == 14) {
        len = buf_append_str(buf, len, "GET /api/v1/files/docs/2026/r");
        len = buf_append_int(buf, len, id1);
    } else if (kind == 15) {
        len = buf_append_str(buf, len, "GET /legacy/v0/item/");
        len = buf_append_int(buf, len, id1);
    } else if (kind == 16) {
        len = buf_append_str(buf, len, "DELETE /api/v1/status");
    } else {
        len = buf_append_str(buf, len, "POST /unknown/route/");
        len = buf_append_int(buf, len, id2);
    }

    if (kind % 3 != 0) {
        len = buf_append_str(buf, len, "?page=");
        len = buf_append_int(buf, len, page);
        len = buf_append_str(buf, len, "&limit=");
        len = buf_append_int(buf, len, 10 + (id2 % 40));
        len = buf_append_str(buf, len, "&sort=desc");
    }
    len = buf_append_str(buf, len, " HTTP/1.1\r\nHost: api.zedpl.dev\r\nX-Request-Id: ");
    len = buf_append_int(buf, len, req_idx + 1000);
    len = buf_append_str(buf, len, "\r\nAccept: application/json\r\n\r\n");
    return len;
}

static int parse_method(const uint8_t *buf, int len) {
    if (len == 3 && buf[0] == 'G' && buf[1] == 'E' && buf[2] == 'T') return METH_GET;
    if (len == 4 && buf[0] == 'P' && buf[1] == 'O' && buf[2] == 'S' && buf[3] == 'T') return METH_POST;
    if (len == 3 && buf[0] == 'P' && buf[1] == 'U' && buf[2] == 'T') return METH_PUT;
    if (len == 6 && buf[0] == 'D' && buf[1] == 'E' && buf[2] == 'L' && buf[3] == 'E'
        && buf[4] == 'T' && buf[5] == 'E') {
        return METH_DEL;
    }
    return METH_UNK;
}

static ParsedReq parse_http_request(const uint8_t *buf, int len) {
    ParsedReq pr = { METH_UNK, 0, 0, 0, 0, 0, 0 };
    int p = 0;
    while (p < len && buf[p] != (uint8_t)' ') p++;
    pr.method = parse_method(buf, p);
    if (p >= len) return pr;
    p++;

    int t_start = p;
    int q_pos = -1;
    while (p < len && buf[p] != (uint8_t)' ') {
        if (buf[p] == (uint8_t)'?' && q_pos < 0) q_pos = p;
        p++;
    }
    int t_end = p;
    pr.path_start = t_start;
    if (q_pos >= 0) {
        pr.path_end = q_pos;
        pr.query_start = q_pos + 1;
        pr.query_end = t_end;
    } else {
        pr.path_end = t_end;
        pr.query_start = t_end;
        pr.query_end = t_end;
    }

    while (p < len && buf[p] != (uint8_t)'\n') p++;
    if (p < len) p++;

    while (p < len) {
        if (buf[p] == (uint8_t)'\r' || buf[p] == (uint8_t)'\n') break;
        int h_start = p;
        int colon = -1;
        while (p < len && buf[p] != (uint8_t)'\n') {
            if (buf[p] == (uint8_t)':' && colon < 0) colon = p;
            p++;
        }
        int h_end = p;
        if (h_end > h_start && buf[h_end - 1] == (uint8_t)'\r') h_end--;
        if (colon > h_start) {
            pr.hdr_count++;
            if (colon - h_start == 12 && buf[h_start] == (uint8_t)'X' && buf[h_start + 2] == (uint8_t)'R') {
                int v = colon + 1;
                while (v < h_end && buf[v] == (uint8_t)' ') v++;
                int acc = 0;
                while (v < h_end && buf[v] >= (uint8_t)'0' && buf[v] <= (uint8_t)'9') {
                    acc = acc * 10 + (int)(buf[v] - (uint8_t)'0');
                    v++;
                }
                pr.req_id = acc;
            }
        }
        if (p < len) p++;
    }
    return pr;
}

static uint32_t hash_capture(const RadixRouter *r, int node, const uint8_t *buf, int vs, int ve, uint32_t h) {
    int nb = r->seg_off[node];
    int nl = r->seg_len[node];
    for (int i = 0; i < nl; i++) h = fnv_step(h, r->seg_pool[nb + i]);
    h = fnv_step(h, (uint32_t)'=');
    for (int i = vs; i < ve; i++) h = fnv_step(h, buf[i]);
    return h;
}

static RouteMatch router_match(const RadixRouter *r, int method, const uint8_t *buf, int pstart, int pend) {
    RouteMatch res = { 404, -1, 0, 2166136261u };
    int cur = 0, pos = pstart, wild_node = -1, wild_pos = pstart;

    while (pos < pend) {
        while (pos < pend && buf[pos] == (uint8_t)'/') pos++;
        if (pos >= pend) break;
        int s_start = pos;
        while (pos < pend && buf[pos] != (uint8_t)'/') pos++;
        int s_len = pos - s_start;

        int static_ch = -1, param_ch = -1, w_ch = -1;
        int ch = r->first_child[cur];
        while (ch >= 0) {
            if (r->kind[ch] == KIND_STATIC && seg_equals(r, ch, buf, s_start, s_len)) static_ch = ch;
            else if (r->kind[ch] == KIND_PARAM) param_ch = ch;
            else if (r->kind[ch] == KIND_WILD) w_ch = ch;
            ch = r->next_sib[ch];
        }
        if (w_ch >= 0) {
            wild_node = w_ch;
            wild_pos = s_start;
        }
        if (static_ch >= 0) {
            cur = static_ch;
        } else if (param_ch >= 0) {
            cur = param_ch;
            res.param_count++;
            res.param_hash = hash_capture(r, cur, buf, s_start, pos, res.param_hash);
        } else if (wild_node >= 0) {
            cur = wild_node;
            res.param_count++;
            res.param_hash = hash_capture(r, cur, buf, wild_pos, pend, res.param_hash);
            break;
        } else {
            return res;
        }
    }

    int any_h = 0;
    for (int m = 0; m < 4; m++) if (r->handler[cur * 4 + m] >= 0) any_h = 1;
    if (!any_h && wild_node >= 0 && cur != wild_node) {
        cur = wild_node;
        res.param_count++;
        res.param_hash = hash_capture(r, cur, buf, wild_pos, pend, res.param_hash);
        for (int m = 0; m < 4; m++) if (r->handler[cur * 4 + m] >= 0) any_h = 1;
    }
    if (!any_h) return res;
    if (method >= 0 && method < 4 && r->handler[cur * 4 + method] >= 0) {
        res.status = 200;
        res.handler_id = r->handler[cur * 4 + method];
    } else {
        res.status = 405;
    }
    return res;
}

static void parse_query_string(const uint8_t *buf, int qstart, int qend, int *pairs_out, uint32_t *hash_out) {
    uint32_t h = 2166136261u;
    int pairs = 0, p = qstart;
    while (p < qend) {
        int ks = p, eq = -1;
        while (p < qend && buf[p] != (uint8_t)'&') {
            if (buf[p] == (uint8_t)'=' && eq < 0) eq = p;
            p++;
        }
        if (p > ks) {
            pairs++;
            for (int i = ks; i < p; i++) h = fnv_step(h, buf[i]);
            if (eq >= 0) h = fnv_step(h, (uint32_t)(eq - ks));
        }
        if (p < qend && buf[p] == (uint8_t)'&') p++;
    }
    *pairs_out = pairs;
    *hash_out = h;
}

int main(int argc, char **argv) {
    int n_reqs = DEFAULT_REQS;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) n_reqs = v;
    }
    RadixRouter router;
    build_route_table(&router);
    uint8_t req_buf[MAX_REQ_BUF];
    int64_t seed = 987654321LL;
    int c200 = 0, c404 = 0, c405 = 0;
    int total_hdrs = 0, total_params = 0, total_qpairs = 0;
    uint32_t checksum = 2166136261u;

    int64_t t0 = now_ns();
    for (int i = 0; i < n_reqs; i++) {
        int rlen = synthesize_request(req_buf, &seed, i);
        ParsedReq pr = parse_http_request(req_buf, rlen);
        RouteMatch rm = router_match(&router, pr.method, req_buf, pr.path_start, pr.path_end);
        int qp = 0;
        uint32_t qh = 0;
        parse_query_string(req_buf, pr.query_start, pr.query_end, &qp, &qh);

        if (rm.status == 200) c200++;
        else if (rm.status == 405) c405++;
        else c404++;

        total_hdrs += pr.hdr_count;
        total_params += rm.param_count;
        total_qpairs += qp;

        checksum = fnv_step(checksum, (uint32_t)rm.status);
        checksum = fnv_step(checksum, (uint32_t)(rm.handler_id + 1));
        checksum = fnv_step(checksum, (uint32_t)pr.hdr_count);
        checksum = fnv_step(checksum, (uint32_t)pr.req_id);
        checksum = fnv_step(checksum, rm.param_hash);
        checksum = fnv_step(checksum, qh);
    }
    int64_t t1 = now_ns();

    printf("bench=http_router requests=%d status_200=%d status_404=%d status_405=%d\n",
           n_reqs, c200, c404, c405);
    printf("parsed headers=%d params=%d query_pairs=%d checksum=%u\n",
           total_hdrs, total_params, total_qpairs, checksum);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));
    return 0;
}
