/*
 * CleverNet "Every Answer Different" 8-Route HTTP/1.1 Keep-Alive Pipelined +
 * Chunked-Encoding Zero-Copy Parser/Router/Serializer Benchmark (C99 Reference).
 *
 * Processes N * 32768 rotating HTTP/1.1 requests (N * 2048 batches of 16 pipelined
 * requests across 8 routes /r0../r7), exercising keep-alive and Connection: close,
 * fixed Content-Length and multi-chunk Transfer-Encoding: chunked request bodies
 * (with hex sizes, chunk extensions, and trailers), chunked and fixed-length
 * responses, dynamic X-Route-Tag + X-Req-Id headers, and flat-buffer zero-alloc
 * inner-loop execution.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const uint32_t FNV32_OFFSET = 2166136261u;
static const uint32_t FNV32_PRIME = 16777619u;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;
static const char HEX[] = "0123456789abcdef";

typedef struct {
    uint8_t data[2048];
    int off[48];
    int len[48];
    int count;
} StrPool;

typedef struct {
    uint32_t route_fnv[9];
    uint64_t resp_fnv64;
    uint32_t body_fnv32;
    int64_t reqs_ok;
    int64_t chunked_in;
    int64_t chunked_out;
    int64_t keepalive;
    int64_t req_body_bytes;
    int64_t resp_bytes;
    int64_t req_id;
    int64_t errors;
} BenchState;

static void init_pool(StrPool *p) {
    static const char RAW[] =
        "HTTP/1.1 200 OK\r\n|"
        "HTTP/1.1 201 Created\r\n|"
        "HTTP/1.1 202 Accepted\r\n|"
        "HTTP/1.1 404 Not Found\r\n|"
        "text/plain|"
        "application/json|"
        "text/html|"
        "application/octet-stream|"
        "r0-plain-a|"
        "r1-plain-bb|"
        "r2-json-ccc|"
        "r3-created-dddd|"
        "r4-chunk-eeeee|"
        "r5-chunkin-ffffff|"
        "r6-bidi-ggggggg|"
        "r7-bin-hhhhhhhh|"
        "rX-miss|"
        "Hello, World!|"
        "CleverNet-r1|"
        "{\"route\":2,\"ok\":true}|"
        "{\"route\":3,\"created\":1}|"
        "<h1>clevernet-r4</h1>|"
        "{\"route\":5,\"chunked_in\":true}|"
        "bidi-r6-chunk1:|"
        "CleverNet-r7-bin!|"
        "not-found|"
        "Content-Type: |"
        "\r\nContent-Length: |"
        "\r\nTransfer-Encoding: chunked|"
        "\r\nConnection: keep-alive\r\nX-Route-Tag: |"
        "\r\nConnection: close\r\nX-Route-Tag: |"
        "\r\nX-Req-Id: |"
        "content-length|"
        "transfer-encoding|"
        "connection|"
        "chunked|"
        "keep-alive|"
        "close|"
        " HTTP/1.|"
        "host|";

    int dlen = 0;
    int st = 0;
    int idx = 0;
    for (int i = 0; RAW[i] != '\0'; i++) {
        uint8_t b = (uint8_t)RAW[i];
        if (b == '|') {
            p->off[idx] = st;
            p->len[idx] = dlen - st;
            idx++;
            st = dlen;
        } else {
            p->data[dlen++] = b;
        }
    }
    p->count = idx;
}

static int push_str(uint8_t *buf, int pos, const char *s) {
    while (*s) {
        buf[pos++] = (uint8_t)*s++;
    }
    return pos;
}

static int push_slot(uint8_t *buf, int pos, int slot) {
    if (slot >= 10) {
        buf[pos++] = (uint8_t)(48 + slot / 10);
        buf[pos++] = (uint8_t)(48 + slot % 10);
    } else {
        buf[pos++] = (uint8_t)(48 + slot);
    }
    return pos;
}

static int build_pipeline_batch(uint8_t *buf) {
    int pos = 0;
    for (int slot = 0; slot < 16; slot++) {
        int r = slot & 7;
        const char *m = (r == 3 || r == 5) ? "POST /r" : (r == 6 ? "PUT /r" : "GET /r");
        pos = push_str(buf, pos, m);
        buf[pos++] = (uint8_t)(48 + r);
        if ((slot & 1) != 0) {
            pos = push_str(buf, pos, "?q=");
            pos = push_slot(buf, pos, slot);
        }
        pos = push_str(buf, pos, " HTTP/1.1\r\nHost: clever.bench\r\n");
        if (slot < 15) {
            pos = push_str(buf, pos, "Connection: keep-alive\r\n");
        } else {
            pos = push_str(buf, pos, "Connection: close\r\n");
        }
        if (r == 3) {
            pos = push_str(buf, pos, "Content-Length: 12\r\nX-Slot: ");
            pos = push_slot(buf, pos, slot);
            pos = push_str(buf, pos, "\r\n\r\npayload=r3ok");
        } else if (r == 5) {
            pos = push_str(buf, pos, "Transfer-Encoding: chunked\r\nX-Slot: ");
            pos = push_slot(buf, pos, slot);
            pos = push_str(buf, pos, "\r\n\r\n7\r\nchunk1=\r\n5\r\nr5ok!\r\n0\r\n\r\n");
        } else if (r == 6) {
            pos = push_str(buf, pos, "Transfer-Encoding: chunked\r\nX-Slot: ");
            pos = push_slot(buf, pos, slot);
            pos = push_str(buf, pos,
                           "\r\n\r\n4;ext=1\r\nput:\r\na\r\nchunked-r6\r\n0\r\nX-Trailer: ok\r\n\r\n");
        } else {
            pos = push_str(buf, pos, "Accept: */*\r\nX-Slot: ");
            pos = push_slot(buf, pos, slot);
            pos = push_str(buf, pos, "\r\n\r\n");
        }
    }
    return pos;
}

static inline int eq_pool(const uint8_t *buf, int off, int len, const StrPool *p, int pid, int ci) {
    int plen = p->len[pid];
    if (len != plen) {
        return 0;
    }
    const uint8_t *pd = p->data + p->off[pid];
    for (int i = 0; i < len; i++) {
        uint8_t c = buf[off + i];
        if (ci && c >= 'A' && c <= 'Z') {
            c = (uint8_t)(c + 32);
        }
        if (c != pd[i]) {
            return 0;
        }
    }
    return 1;
}

static inline int classify_method(const uint8_t *buf, int o, int n) {
    uint32_t w = ((uint32_t)buf[o] << 16) | ((uint32_t)buf[o + 1] << 8) | (uint32_t)buf[o + 2];
    if (n == 3 && w == 4670804u) {
        return 0;
    }
    if (n == 4 && w == 5263187u && buf[o + 3] == 'T') {
        return 1;
    }
    if (n == 3 && w == 5264724u) {
        return 2;
    }
    if (n == 6 && w == 4474188u) {
        uint32_t w2 = ((uint32_t)buf[o + 3] << 16) | ((uint32_t)buf[o + 4] << 8) | (uint32_t)buf[o + 5];
        if (w2 == 4543557u) {
            return 3;
        }
    }
    return -1;
}

static inline int dispatch_route(const uint8_t *buf, int ps, int pe, int m) {
    if (pe - ps == 3 && buf[ps] == '/' && buf[ps + 1] == 'r') {
        int d = (int)buf[ps + 2] - 48;
        int em = (d == 3 || d == 5) ? 1 : (d == 6 ? 2 : 0);
        if (d >= 0 && d <= 7 && em == m) {
            return d;
        }
    }
    return 8;
}

static inline int parse_dec(const uint8_t *buf, int p, int ep) {
    int acc = 0;
    while (p < ep && buf[p] >= '0' && buf[p] <= '9') {
        acc = acc * 10 + (int)(buf[p] - '0');
        p++;
    }
    return acc;
}

static inline int hex_val(uint8_t c) {
    if (c >= '0' && c <= '9') {
        return (int)(c - '0');
    }
    if (c >= 'a' && c <= 'f') {
        return (int)(c - 'a' + 10);
    }
    if (c >= 'A' && c <= 'F') {
        return (int)(c - 'A' + 10);
    }
    return -1;
}

static inline uint32_t fold_body_slice(const uint8_t *buf, int p, int n, uint32_t h) {
    for (int i = 0; i < n; i++) {
        h = (h ^ (uint32_t)buf[p + i]) * FNV32_PRIME;
    }
    return h;
}

static int decode_chunked_body(const uint8_t *buf, int p, int lim, BenchState *st) {
    int total = 0;
    uint32_t bh = st->body_fnv32;
    for (;;) {
        if (p >= lim) {
            return -1;
        }
        int csize = 0;
        int digits = 0;
        while (p < lim) {
            int hv = hex_val(buf[p]);
            if (hv < 0) {
                break;
            }
            csize = (csize << 4) + hv;
            digits++;
            p++;
        }
        if (digits == 0) {
            return -1;
        }
        while (p < lim && buf[p] != '\r') {
            p++;
        }
        if (p + 1 >= lim || buf[p] != '\r' || buf[p + 1] != '\n') {
            return -1;
        }
        p += 2;
        if (csize == 0) {
            while (p + 1 < lim) {
                if (buf[p] == '\r' && buf[p + 1] == '\n') {
                    p += 2;
                    st->body_fnv32 = bh;
                    st->req_body_bytes += total;
                    return p;
                }
                while (p < lim && buf[p] != '\n') {
                    p++;
                }
                if (p < lim) {
                    p++;
                }
            }
            return -1;
        }
        if (p + csize + 2 > lim || buf[p + csize] != '\r' || buf[p + csize + 1] != '\n') {
            return -1;
        }
        bh = fold_body_slice(buf, p, csize, bh);
        total += csize;
        p += csize + 2;
    }
}

typedef struct {
    int ok;
    int route;
    int ka;
    int chunked_in;
    int next_pos;
} ParseRes;

static ParseRes parse_h1_req(const uint8_t *buf, int pos, int lim, const StrPool *pool, BenchState *st) {
    ParseRes fail = {0, 8, 0, 0, lim};
    int me = pos;
    while (me < lim && buf[me] != ' ' && buf[me] != '\r') {
        me++;
    }
    int p = me + 1;
    int qp = -1;
    while (p < lim && buf[p] != ' ' && buf[p] != '\r') {
        if (qp < 0 && buf[p] == '?') {
            qp = p;
        }
        p++;
    }
    if (me >= lim || buf[me] != ' ' || p + 11 > lim || buf[p + 9] != '\r' || buf[p + 10] != '\n') {
        return fail;
    }
    if (!eq_pool(buf, p, 8, pool, 38, 0)) {
        return fail;
    }
    int ka = (buf[p + 8] == '1') ? 1 : (buf[p + 8] == '0' ? 0 : -1);
    if (ka < 0) {
        return fail;
    }
    int hp = p + 11;
    int clen = 0;
    int chunked = 0;
    int has_host = 0;
    int done = 0;
    while (hp + 1 < lim && !done) {
        if (buf[hp] == '\r' && buf[hp + 1] == '\n') {
            hp += 2;
            done = 1;
        } else {
            int q = hp;
            int col = -1;
            while (q < lim && buf[q] != '\n') {
                if (col < 0 && buf[q] == ':') {
                    col = q;
                }
                q++;
            }
            int lend = (q > hp && buf[q - 1] == '\r') ? q - 1 : q;
            int nl = col - hp;
            if (col > hp) {
                int vs = col + 1;
                while (vs < lend && (buf[vs] == ' ' || buf[vs] == '\t')) {
                    vs++;
                }
                if (nl == 4 && eq_pool(buf, hp, 4, pool, 39, 1)) {
                    has_host = 1;
                } else if (nl == 14 && eq_pool(buf, hp, 14, pool, 32, 1)) {
                    clen = parse_dec(buf, vs, lend);
                } else if (nl == 17 && eq_pool(buf, hp, 17, pool, 33, 1)) {
                    if (eq_pool(buf, vs, lend - vs, pool, 35, 1)) {
                        chunked = 1;
                    }
                } else if (nl == 10 && eq_pool(buf, hp, 10, pool, 34, 1)) {
                    if (eq_pool(buf, vs, lend - vs, pool, 36, 1)) {
                        ka = 1;
                    } else if (eq_pool(buf, vs, lend - vs, pool, 37, 1)) {
                        ka = 0;
                    }
                }
            }
            hp = (q < lim) ? q + 1 : lim;
        }
    }
    if (!done || !has_host) {
        return fail;
    }
    int next_pos = hp;
    if (chunked) {
        next_pos = decode_chunked_body(buf, hp, lim, st);
        if (next_pos < 0) {
            return fail;
        }
    } else if (clen > 0) {
        if (hp + clen > lim) {
            return fail;
        }
        st->body_fnv32 = fold_body_slice(buf, hp, clen, st->body_fnv32);
        st->req_body_bytes += clen;
        next_pos = hp + clen;
    }
    int m = classify_method(buf, pos, me - pos);
    int rt = dispatch_route(buf, me + 1, qp >= 0 ? qp : p, m);
    ParseRes ok = {1, rt, ka, chunked, next_pos};
    return ok;
}

static inline int dec_len(int v) {
    if (v < 10) return 1;
    if (v < 100) return 2;
    if (v < 1000) return 3;
    if (v < 10000) return 4;
    if (v < 100000) return 5;
    if (v < 1000000) return 6;
    if (v < 10000000) return 7;
    if (v < 100000000) return 8;
    return 9;
}

static inline int put_dec(uint8_t *dst, int pos, int v, int n) {
    for (int k = 0; k < n; k++) {
        int q = v / 10;
        dst[pos + n - 1 - k] = (uint8_t)(48 + (v - q * 10));
        v = q;
    }
    return pos + n;
}

static inline int put_hex_min(uint8_t *dst, int pos, int v) {
    if (v < 16) {
        dst[pos] = (uint8_t)HEX[v];
        return pos + 1;
    }
    dst[pos] = (uint8_t)HEX[(v >> 4) & 15];
    dst[pos + 1] = (uint8_t)HEX[v & 15];
    return pos + 2;
}

static inline int put_hex8(uint8_t *dst, int pos, uint32_t v) {
    for (int k = 0; k < 8; k++) {
        dst[pos + k] = (uint8_t)HEX[(v >> ((7 - k) * 4)) & 15u];
    }
    return pos + 8;
}

static inline int copy_pool(uint8_t *dst, int pos, const StrPool *p, int pid) {
    int n = p->len[pid];
    memcpy(dst + pos, p->data + p->off[pid], (size_t)n);
    return pos + n;
}

static int serialize_h1_resp(uint8_t *dst, const StrPool *p, int r, int ka, int rid) {
    int sid = (r == 3) ? 1 : (r == 5 ? 2 : (r == 8 ? 3 : 0));
    int cid = (r == 2 || r == 3 || r == 5) ? 5 : (r == 4 ? 6 : (r == 7 ? 7 : 4));
    int is_chunked = (r == 4 || r == 6) ? 1 : 0;
    int kid = ka ? 29 : 30;
    int blen = p->len[17 + r];
    int pos = 0;
    pos = copy_pool(dst, pos, p, sid);
    pos = copy_pool(dst, pos, p, 26);
    pos = copy_pool(dst, pos, p, cid);
    if (is_chunked) {
        pos = copy_pool(dst, pos, p, 28);
    } else {
        pos = copy_pool(dst, pos, p, 27);
        pos = put_dec(dst, pos, blen, dec_len(blen));
    }
    pos = copy_pool(dst, pos, p, kid);
    pos = copy_pool(dst, pos, p, 8 + r);
    pos = copy_pool(dst, pos, p, 31);
    pos = put_dec(dst, pos, rid, dec_len(rid));
    dst[pos++] = '\r';
    dst[pos++] = '\n';
    dst[pos++] = '\r';
    dst[pos++] = '\n';
    if (is_chunked) {
        pos = put_hex_min(dst, pos, blen);
        dst[pos++] = '\r';
        dst[pos++] = '\n';
        pos = copy_pool(dst, pos, p, 17 + r);
        dst[pos++] = '\r';
        dst[pos++] = '\n';
        dst[pos++] = '8';
        dst[pos++] = '\r';
        dst[pos++] = '\n';
        pos = put_hex8(dst, pos, (uint32_t)rid);
        dst[pos++] = '\r';
        dst[pos++] = '\n';
        dst[pos++] = '0';
        dst[pos++] = '\r';
        dst[pos++] = '\n';
        dst[pos++] = '\r';
        dst[pos++] = '\n';
    } else {
        pos = copy_pool(dst, pos, p, 17 + r);
    }
    return pos;
}

static void fold_resp(BenchState *st, const uint8_t *buf, int rlen, int route) {
    uint32_t rh = st->route_fnv[route];
    uint64_t gh = st->resp_fnv64;
    for (int i = 0; i < rlen; i++) {
        uint32_t bv = (uint32_t)buf[i];
        rh = (rh ^ bv) * FNV32_PRIME;
        gh = (gh ^ (uint64_t)bv) * FNV64_PRIME;
    }
    st->route_fnv[route] = rh;
    st->resp_fnv64 = gh;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) {
            return def_val;
        }
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    StrPool pool;
    init_pool(&pool);

    uint8_t batch[4096];
    int blen = build_pipeline_batch(batch);
    uint8_t resp_buf[512];

    BenchState st;
    memset(&st, 0, sizeof(st));
    for (int i = 0; i < 9; i++) {
        st.route_fnv[i] = FNV32_OFFSET;
    }
    st.resp_fnv64 = FNV64_OFFSET;
    st.body_fnv32 = FNV32_OFFSET;

    int batches = scale * 2048;
    for (int b = 0; b < batches; b++) {
        int pos = 0;
        while (pos < blen) {
            ParseRes pr = parse_h1_req(batch, pos, blen, &pool, &st);
            if (!pr.ok) {
                st.errors++;
                break;
            }
            st.req_id++;
            int rlen = serialize_h1_resp(resp_buf, &pool, pr.route, pr.ka, (int)st.req_id);
            fold_resp(&st, resp_buf, rlen, pr.route);
            st.reqs_ok++;
            if (pr.chunked_in) {
                st.chunked_in++;
            }
            if (pr.route == 4 || pr.route == 6) {
                st.chunked_out++;
            }
            if (pr.ka) {
                st.keepalive++;
            }
            st.resp_bytes += rlen;
            pos = pr.next_pos;
        }
    }

    printf("clevernet_http1 scale=%d reqs=%lld chunked_in=%lld chunked_out=%lld "
           "keepalive=%lld req_body_bytes=%lld resp_bytes=%lld\n",
           scale,
           (long long)st.reqs_ok,
           (long long)st.chunked_in,
           (long long)st.chunked_out,
           (long long)st.keepalive,
           (long long)st.req_body_bytes,
           (long long)st.resp_bytes);
    printf("routes");
    for (int k = 0; k < 8; k++) {
        printf(" r%d=%08x", k, st.route_fnv[k]);
    }
    printf("\ndigest body_fnv32=%08x resp_fnv64=%016llx\n",
           st.body_fnv32,
           (unsigned long long)st.resp_fnv64);
    return st.errors == 0 ? 0 : 1;
}
