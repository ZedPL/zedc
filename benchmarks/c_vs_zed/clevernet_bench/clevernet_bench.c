/*
 * CleverNet "Every Answer Different" HTTP/1.1 + HTTP/2 Zero-Copy Frame & Router Benchmark (C99).
 *
 * Exercises both a pre-encoded 16-request pipelined HTTP/1.1 keep-alive batch and a multiplexed
 * 16-stream HTTP/2 binary frame batch (9-byte headers + RFC 7541 HPACK indexed/literal blocks +
 * interleaved DATA frames) cycling across 8 distinct routes (/r0../r7). Every response dynamically
 * formats a unique monotonic X-Req-Id and varying-length X-Route-Tag into a single reusable flat
 * response buffer with zero inner-loop allocations, verifying per-route 32-bit FNV-1a checksums
 * and a split-32 64-bit FNV-1a digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BATCH_REQS = 16,
    BATCHES_PER_SCALE = 1024,
    RESP_CAP = 512,
    MAX_POOL = 1024,
    MAX_BATCH = 4096,
    MAX_TBL = 96,
    METH_GET = 0,
    METH_POST = 1,
    METH_PUT = 2,
    METH_DEL = 3,
    METH_UNK = -1
};

static const uint32_t FNV32_OFFSET = 2166136261u;
static const uint32_t FNV32_PRIME = 16777619u;
static const uint32_t FNV64_OFF_HI = 3421674724u;
static const uint32_t FNV64_OFF_LO = 2216829733u;

typedef struct {
    uint8_t data[MAX_POOL];
    int len;
    int off[MAX_TBL];
    int slen[MAX_TBL];
    int count;
} StrPool;

typedef struct {
    uint8_t data[MAX_BATCH];
    int len;
} ByteBuf;

typedef struct {
    int ok;
    int route;
    int keep_alive;
    int hdr_count;
    int content_len;
    int next_pos;
} H1Parsed;

typedef struct {
    int ok;
    int route;
    int hdr_count;
} H2HdrParsed;

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c < '0' || c > '9') return def_val;
        acc = acc * 10 + (int64_t)(c - '0');
        if (acc > 1000000) return def_val;
    }
    return acc > 0 ? (int)acc : def_val;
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

static inline int write_dec(uint8_t *dst, int pos, int v) {
    int n = dec_len(v);
    for (int k = n - 1; k >= 0; k--) {
        int q = v / 10;
        dst[pos + k] = (uint8_t)(48 + (v - q * 10));
        v = q;
    }
    return pos + n;
}

static void bb_push_byte(ByteBuf *b, uint8_t v) {
    if (b->len < MAX_BATCH) b->data[b->len++] = v;
}

static void bb_push_str(ByteBuf *b, const char *s) {
    while (*s && b->len < MAX_BATCH) {
        b->data[b->len++] = (uint8_t)(*s++);
    }
}

static void bb_push_dec(ByteBuf *b, int v) {
    int n = dec_len(v);
    if (b->len + n <= MAX_BATCH) {
        b->len = write_dec(b->data, b->len, v);
    }
}

static void pool_add(StrPool *p, const char *s) {
    int id = p->count++;
    p->off[id] = p->len;
    int n = 0;
    while (s[n] != '\0') {
        p->data[p->len++] = (uint8_t)s[n++];
    }
    p->slen[id] = n;
}

static void init_pool(StrPool *p) {
    static const char *const STATUS_LINES[9] = {
        "HTTP/1.1 200 OK\r\n",
        "HTTP/1.1 200 OK\r\n",
        "HTTP/1.1 200 OK\r\n",
        "HTTP/1.1 201 Created\r\n",
        "HTTP/1.1 200 OK\r\n",
        "HTTP/1.1 202 Accepted\r\n",
        "HTTP/1.1 200 OK\r\n",
        "HTTP/1.1 200 OK\r\n",
        "HTTP/1.1 404 Not Found\r\n"
    };
    static const char *const CTYPES[9] = {
        "text/plain",
        "text/plain",
        "application/json",
        "application/json",
        "text/plain",
        "application/json",
        "text/plain",
        "application/octet-stream",
        "text/plain"
    };
    static const char *const TAGS[9] = {
        "r0-aaaa",
        "r1-bbbbbbbb",
        "r2-cccccccccccc",
        "r3-dddddddddddddddd",
        "r4-eeeeeeeeeeeeeeeeeeee",
        "r5-ffffffffffffffffffffffff",
        "r6-gggggggggggggggggggggggggggg",
        "r7-hhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhh",
        "rX-miss"
    };
    static const char *const BODIES[9] = {
        "Hello, World!",
        "CleverNet-r1",
        "{\"route\":2,\"ok\":true}",
        "{\"route\":3,\"created\":1}",
        "route-4-vary-ok",
        "{\"route\":5,\"queued\":true}",
        "updated-r6-ok",
        "CleverNet-r7-bin!",
        "not-found"
    };
    p->len = 0;
    p->count = 0;
    for (int i = 0; i < 9; i++) pool_add(p, STATUS_LINES[i]);
    for (int i = 0; i < 9; i++) pool_add(p, CTYPES[i]);
    for (int i = 0; i < 9; i++) pool_add(p, TAGS[i]);
    for (int i = 0; i < 9; i++) pool_add(p, BODIES[i]);
    pool_add(p, "Content-Type: ");
    pool_add(p, "\r\nContent-Length: ");
    pool_add(p, "\r\nConnection: keep-alive\r\nX-Route-Tag: ");
    pool_add(p, "\r\nConnection: close\r\nX-Route-Tag: ");
    pool_add(p, "\r\nX-Req-Id: ");
    pool_add(p, "\r\n\r\n");
    pool_add(p, "x-route-tag");
    pool_add(p, "x-req-id");
}

static inline int expected_method(int r) {
    if (r == 3 || r == 5) return METH_POST;
    if (r == 6) return METH_PUT;
    return METH_GET;
}

static void build_h1_batch(ByteBuf *b) {
    b->len = 0;
    for (int slot = 0; slot < BATCH_REQS; slot++) {
        int r = slot & 7;
        if (r == 3 || r == 5) {
            bb_push_str(b, "POST /r");
        } else if (r == 6) {
            bb_push_str(b, "PUT /r");
        } else {
            bb_push_str(b, "GET /r");
        }
        bb_push_byte(b, (uint8_t)(48 + r));
        if ((slot & 1) != 0) {
            bb_push_str(b, "?q=");
            bb_push_dec(b, slot);
        }
        bb_push_str(b, " HTTP/1.1\r\nHost: clever.bench\r\nConnection: keep-alive\r\n");
        if (r == 3 || r == 5) {
            bb_push_str(b, "Content-Length: 12\r\nX-Slot: ");
            bb_push_dec(b, slot);
            bb_push_str(b, "\r\n\r\npayload=r");
            bb_push_byte(b, (uint8_t)(48 + r));
            bb_push_str(b, "ok");
        } else if (r == 6) {
            bb_push_str(b, "Content-Length: 8\r\nX-Slot: ");
            bb_push_dec(b, slot);
            bb_push_str(b, "\r\n\r\ndata=r6!");
        } else {
            bb_push_str(b, "Accept: */*\r\nX-Slot: ");
            bb_push_dec(b, slot);
            bb_push_str(b, "\r\n\r\n");
        }
    }
}

static void put_h2_hdr(uint8_t *dst, int off, int flen, int ftype, int flags, int sid) {
    dst[off] = (uint8_t)((flen >> 16) & 0xFF);
    dst[off + 1] = (uint8_t)((flen >> 8) & 0xFF);
    dst[off + 2] = (uint8_t)(flen & 0xFF);
    dst[off + 3] = (uint8_t)(ftype & 0xFF);
    dst[off + 4] = (uint8_t)(flags & 0xFF);
    dst[off + 5] = (uint8_t)((sid >> 24) & 0x7F);
    dst[off + 6] = (uint8_t)((sid >> 16) & 0xFF);
    dst[off + 7] = (uint8_t)((sid >> 8) & 0xFF);
    dst[off + 8] = (uint8_t)(sid & 0xFF);
}

static void build_h2_batch(ByteBuf *b) {
    b->len = 0;
    for (int half = 0; half < 2; half++) {
        int base = half * 8;
        for (int k = 0; k < 8; k++) {
            int slot = base + k;
            int r = k;
            int sid = slot * 2 + 1;
            int has_body = (r == 3 || r == 5 || r == 6);
            int flags = has_body ? 4 : 5;
            int hdr_off = b->len;
            b->len += 9;
            int pay_start = b->len;

            if (r == 3 || r == 5) {
                bb_push_byte(b, 0x83);
            } else if (r == 6) {
                bb_push_byte(b, 0x02);
                bb_push_byte(b, 3);
                bb_push_str(b, "PUT");
            } else {
                bb_push_byte(b, 0x82);
            }
            bb_push_byte(b, 0x87);
            bb_push_byte(b, 0x01);
            bb_push_byte(b, 12);
            bb_push_str(b, "clever.bench");

            int plen = ((slot & 1) != 0) ? (6 + dec_len(slot)) : 3;
            bb_push_byte(b, 0x04);
            bb_push_byte(b, (uint8_t)plen);
            bb_push_str(b, "/r");
            bb_push_byte(b, (uint8_t)(48 + r));
            if ((slot & 1) != 0) {
                bb_push_str(b, "?q=");
                bb_push_dec(b, slot);
            }
            if ((slot & 3) == 0) {
                bb_push_byte(b, 0x90);
                bb_push_byte(b, 0x0F);
                bb_push_byte(b, 43);
                bb_push_byte(b, 12);
                bb_push_str(b, "clevernet/2.");
            }
            bb_push_byte(b, 0x00);
            bb_push_byte(b, 6);
            bb_push_str(b, "x-slot");
            bb_push_byte(b, (uint8_t)dec_len(slot));
            bb_push_dec(b, slot);

            put_h2_hdr(b->data, hdr_off, b->len - pay_start, 1, flags, sid);
        }
        static const int BODY_ROUTES[3] = {3, 5, 6};
        for (int m = 0; m < 3; m++) {
            int r = BODY_ROUTES[m];
            int sid = (base + r) * 2 + 1;
            int hdr_off = b->len;
            b->len += 9;
            int pay_start = b->len;
            if (r == 6) {
                bb_push_str(b, "data=r6!");
            } else {
                bb_push_str(b, "payload=r");
                bb_push_byte(b, (uint8_t)(48 + r));
                bb_push_str(b, "ok");
            }
            put_h2_hdr(b->data, hdr_off, b->len - pay_start, 0, 1, sid);
        }
    }
}

static inline int classify_method(const uint8_t *buf, int off, int mlen) {
    if (mlen == 3 && buf[off] == 'G' && buf[off + 1] == 'E' && buf[off + 2] == 'T') return METH_GET;
    if (mlen == 4 && buf[off] == 'P' && buf[off + 1] == 'O' && buf[off + 2] == 'S' && buf[off + 3] == 'T') {
        return METH_POST;
    }
    if (mlen == 3 && buf[off] == 'P' && buf[off + 1] == 'U' && buf[off + 2] == 'T') return METH_PUT;
    if (mlen == 6 && buf[off] == 'D' && buf[off + 1] == 'E' && buf[off + 2] == 'L' &&
        buf[off + 3] == 'E' && buf[off + 4] == 'T' && buf[off + 5] == 'E') {
        return METH_DEL;
    }
    return METH_UNK;
}

static inline int dispatch_route(const uint8_t *buf, int pstart, int pend, int method) {
    int plen = pend - pstart;
    if (plen == 3 && buf[pstart] == '/' && buf[pstart + 1] == 'r') {
        int d = (int)buf[pstart + 2] - 48;
        if (d >= 0 && d <= 7 && expected_method(d) == method) return d;
    }
    return 8;
}

static inline int eq_ci(const uint8_t *buf, int off, int len, const char *lit, int llen) {
    if (len != llen) return 0;
    for (int i = 0; i < llen; i++) {
        uint8_t c = buf[off + i];
        if (c >= 'A' && c <= 'Z') c = (uint8_t)(c + 32);
        if (c != (uint8_t)lit[i]) return 0;
    }
    return 1;
}

static inline int parse_dec_span(const uint8_t *buf, int p, int end) {
    int acc = 0;
    while (p < end && buf[p] >= '0' && buf[p] <= '9') {
        acc = acc * 10 + (int)(buf[p] - '0');
        p++;
    }
    return acc;
}

static H1Parsed parse_h1_req(const uint8_t *buf, int pos, int lim) {
    H1Parsed out = {0, 8, 1, 0, 0, lim};
    int m_end = pos;
    while (m_end < lim && buf[m_end] != ' ' && buf[m_end] != '\r') m_end++;
    if (m_end >= lim || buf[m_end] != ' ') return out;
    int method = classify_method(buf, pos, m_end - pos);

    int t_start = m_end + 1;
    int t_end = t_start;
    int q_pos = -1;
    while (t_end < lim && buf[t_end] != ' ' && buf[t_end] != '\r') {
        if (buf[t_end] == '?' && q_pos < 0) q_pos = t_end;
        t_end++;
    }
    if (t_end + 10 > lim || buf[t_end] != ' ') return out;
    int v0 = t_end + 1;
    if (buf[v0] != 'H' || buf[v0 + 1] != 'T' || buf[v0 + 2] != 'T' || buf[v0 + 3] != 'P' ||
        buf[v0 + 4] != '/' || buf[v0 + 5] != '1' || buf[v0 + 6] != '.' ||
        buf[v0 + 8] != '\r' || buf[v0 + 9] != '\n') {
        return out;
    }
    int ka = (buf[v0 + 7] == '1') ? 1 : ((buf[v0 + 7] == '0') ? 0 : -1);
    if (ka < 0) return out;

    int p = v0 + 10;
    int hdr_count = 0;
    int content_len = 0;
    int done = 0;
    while (p + 1 < lim && !done) {
        if (buf[p] == '\r' && buf[p + 1] == '\n') {
            p += 2;
            done = 1;
        } else {
            int q = p;
            int colon = -1;
            while (q < lim && buf[q] != '\n') {
                if (buf[q] == ':' && colon < 0) colon = q;
                q++;
            }
            int lend = (q > p && buf[q - 1] == '\r') ? (q - 1) : q;
            if (colon > p) {
                hdr_count++;
                int nlen = colon - p;
                int vs = colon + 1;
                while (vs < lend && (buf[vs] == ' ' || buf[vs] == '\t')) vs++;
                if (nlen == 14 && eq_ci(buf, p, nlen, "content-length", 14)) {
                    content_len = parse_dec_span(buf, vs, lend);
                } else if (nlen == 10 && eq_ci(buf, p, nlen, "connection", 10)) {
                    if (eq_ci(buf, vs, lend - vs, "keep-alive", 10)) {
                        ka = 1;
                    } else if (eq_ci(buf, vs, lend - vs, "close", 5)) {
                        ka = 0;
                    }
                }
            }
            p = (q < lim) ? (q + 1) : lim;
        }
    }
    if (!done || p + content_len > lim) return out;
    int path_end = (q_pos >= 0) ? q_pos : t_end;
    out.ok = 1;
    out.route = dispatch_route(buf, t_start, path_end, method);
    out.keep_alive = ka;
    out.hdr_count = hdr_count;
    out.content_len = content_len;
    out.next_pos = p + content_len;
    return out;
}

static inline int hpack_varint(const uint8_t *buf, int p, int end, int pbits, int *out_pos) {
    int mask = (1 << pbits) - 1;
    int v = (int)(buf[p] & mask);
    p++;
    if (v < mask) {
        *out_pos = p;
        return v;
    }
    int shift = 0;
    while (p < end) {
        uint8_t b = buf[p++];
        v += ((int)(b & 127)) << shift;
        if ((b & 128) == 0) break;
        shift += 7;
    }
    *out_pos = p;
    return v;
}

static H2HdrParsed decode_h2_headers(const uint8_t *buf, int p, int end) {
    H2HdrParsed out = {0, 8, 0};
    int method = METH_UNK;
    int path_s = 0;
    int path_e = 0;
    int scheme_ok = 0;
    int auth_ok = 0;
    int hdr_count = 0;

    while (p < end) {
        uint8_t b0 = buf[p];
        if ((b0 & 0x80) != 0) {
            int idx = hpack_varint(buf, p, end, 7, &p);
            hdr_count++;
            if (idx == 2) {
                method = METH_GET;
            } else if (idx == 3) {
                method = METH_POST;
            } else if (idx == 6 || idx == 7) {
                scheme_ok = 1;
            }
        } else if ((b0 & 0xE0) == 0x20) {
            (void)hpack_varint(buf, p, end, 5, &p);
        } else {
            int pbits = ((b0 & 0xC0) == 0x40) ? 6 : 4;
            int nidx = hpack_varint(buf, p, end, pbits, &p);
            if (nidx == 0) {
                if (p >= end) return out;
                int nlen = hpack_varint(buf, p, end, 7, &p);
                if (p + nlen > end) return out;
                p += nlen;
            }
            if (p >= end) return out;
            int vlen = hpack_varint(buf, p, end, 7, &p);
            if (p + vlen > end) return out;
            int vs = p;
            int ve = p + vlen;
            p = ve;
            hdr_count++;
            if (nidx == 2) {
                method = classify_method(buf, vs, vlen);
            } else if (nidx == 1) {
                if (vlen > 0) auth_ok = 1;
            } else if (nidx == 4) {
                path_s = vs;
                int q = vs;
                while (q < ve && buf[q] != '?') q++;
                path_e = q;
            }
        }
    }
    if (!scheme_ok || !auth_ok || path_e <= path_s) return out;
    out.ok = 1;
    out.route = dispatch_route(buf, path_s, path_e, method);
    out.hdr_count = hdr_count;
    return out;
}

static inline int copy_pool(uint8_t *dst, int pos, const StrPool *p, int id) {
    int n = p->slen[id];
    memcpy(dst + pos, p->data + p->off[id], (size_t)n);
    return pos + n;
}

static int serialize_h1_resp(uint8_t *dst, const StrPool *p, int route, int ka, int req_id) {
    int pos = 0;
    pos = copy_pool(dst, pos, p, route);
    pos = copy_pool(dst, pos, p, 36);
    pos = copy_pool(dst, pos, p, 9 + route);
    pos = copy_pool(dst, pos, p, 37);
    pos = write_dec(dst, pos, p->slen[27 + route]);
    pos = copy_pool(dst, pos, p, ka ? 38 : 39);
    pos = copy_pool(dst, pos, p, 18 + route);
    pos = copy_pool(dst, pos, p, 40);
    pos = write_dec(dst, pos, req_id);
    pos = copy_pool(dst, pos, p, 41);
    pos = copy_pool(dst, pos, p, 27 + route);
    return pos;
}

static int serialize_h2_resp(uint8_t *dst, const StrPool *p, int route, int sid, int req_id) {
    int pos = 9;
    if (route == 3) {
        dst[pos++] = 0x08;
        dst[pos++] = 3;
        dst[pos++] = '2';
        dst[pos++] = '0';
        dst[pos++] = '1';
    } else if (route == 5) {
        dst[pos++] = 0x08;
        dst[pos++] = 3;
        dst[pos++] = '2';
        dst[pos++] = '0';
        dst[pos++] = '2';
    } else if (route == 8) {
        dst[pos++] = 0x8D;
    } else {
        dst[pos++] = 0x88;
    }

    int ct_id = 9 + route;
    int ct_len = p->slen[ct_id];
    dst[pos++] = 0x0F;
    dst[pos++] = 16;
    dst[pos++] = (uint8_t)ct_len;
    pos = copy_pool(dst, pos, p, ct_id);

    int body_id = 27 + route;
    int body_len = p->slen[body_id];
    dst[pos++] = 0x0F;
    dst[pos++] = 13;
    dst[pos++] = (uint8_t)dec_len(body_len);
    pos = write_dec(dst, pos, body_len);

    int tag_id = 18 + route;
    dst[pos++] = 0x00;
    dst[pos++] = 11;
    pos = copy_pool(dst, pos, p, 42);
    dst[pos++] = (uint8_t)p->slen[tag_id];
    pos = copy_pool(dst, pos, p, tag_id);

    dst[pos++] = 0x00;
    dst[pos++] = 8;
    pos = copy_pool(dst, pos, p, 43);
    dst[pos++] = (uint8_t)dec_len(req_id);
    pos = write_dec(dst, pos, req_id);

    put_h2_hdr(dst, 0, pos - 9, 1, 4, sid);
    put_h2_hdr(dst, pos, body_len, 0, 1, sid);
    pos += 9;
    pos = copy_pool(dst, pos, p, body_id);
    return pos;
}

static inline void fold_resp_hashes(
    const uint8_t *buf, int len, uint32_t *rchk, uint32_t *hi_p, uint32_t *lo_p
) {
    uint32_t rh = *rchk;
    uint32_t hi = *hi_p;
    uint32_t lo = *lo_p;
    for (int i = 0; i < len; i++) {
        uint32_t b = buf[i];
        rh = (rh ^ b) * FNV32_PRIME;
        uint64_t xlo = (uint64_t)(lo ^ b);
        uint64_t prod = xlo * 435ULL;
        uint32_t carry = (uint32_t)(prod >> 32);
        uint32_t sh_hi = (uint32_t)((xlo & 0xFFFFFFULL) << 8);
        hi = (uint32_t)((uint64_t)hi * 435ULL + carry + sh_hi);
        lo = (uint32_t)prod;
    }
    *rchk = rh;
    *hi_p = hi;
    *lo_p = lo;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int batches = scale * BATCHES_PER_SCALE;

    StrPool pool;
    init_pool(&pool);
    ByteBuf h1_batch;
    build_h1_batch(&h1_batch);
    ByteBuf h2_batch;
    build_h2_batch(&h2_batch);

    uint8_t resp[RESP_CAP];
    uint32_t rchk[9];
    for (int i = 0; i < 9; i++) rchk[i] = FNV32_OFFSET;
    uint32_t fnv_hi = FNV64_OFF_HI;
    uint32_t fnv_lo = FNV64_OFF_LO;

    int64_t h1_reqs = 0;
    int64_t h2_reqs = 0;
    int64_t h2_frames = 0;
    int64_t resp_bytes = 0;
    int req_id = 0;
    int errs = 0;

    for (int b = 0; b < batches; b++) {
        int pos = 0;
        while (pos < h1_batch.len) {
            H1Parsed pr = parse_h1_req(h1_batch.data, pos, h1_batch.len);
            if (!pr.ok) {
                errs++;
                break;
            }
            req_id++;
            int rlen = serialize_h1_resp(resp, &pool, pr.route, pr.keep_alive, req_id);
            fold_resp_hashes(resp, rlen, &rchk[pr.route], &fnv_hi, &fnv_lo);
            resp_bytes += (int64_t)rlen;
            h1_reqs++;
            pos = pr.next_pos;
        }
    }

    int st_route[32];
    for (int i = 0; i < 32; i++) st_route[i] = 8;

    for (int b = 0; b < batches; b++) {
        int pos = 0;
        while (pos + 9 <= h2_batch.len) {
            int flen = ((int)h2_batch.data[pos] << 16) |
                       ((int)h2_batch.data[pos + 1] << 8) |
                       (int)h2_batch.data[pos + 2];
            int ftype = h2_batch.data[pos + 3];
            int fflags = h2_batch.data[pos + 4];
            int sid = (((int)h2_batch.data[pos + 5] & 0x7F) << 24) |
                      ((int)h2_batch.data[pos + 6] << 16) |
                      ((int)h2_batch.data[pos + 7] << 8) |
                      (int)h2_batch.data[pos + 8];
            int pay_s = pos + 9;
            int pay_e = pay_s + flen;
            if (pay_e > h2_batch.len) {
                errs++;
                break;
            }
            int sidx = (sid >> 1) & 31;
            if (ftype == 1) {
                H2HdrParsed hp = decode_h2_headers(h2_batch.data, pay_s, pay_e);
                if (!hp.ok) {
                    errs++;
                    break;
                }
                if ((fflags & 1) != 0) {
                    req_id++;
                    int rlen = serialize_h2_resp(resp, &pool, hp.route, sid, req_id);
                    fold_resp_hashes(resp, rlen, &rchk[hp.route], &fnv_hi, &fnv_lo);
                    resp_bytes += (int64_t)rlen;
                    h2_reqs++;
                    h2_frames += 2;
                } else {
                    st_route[sidx] = hp.route;
                }
            } else if (ftype == 0 && (fflags & 1) != 0) {
                int route = st_route[sidx];
                req_id++;
                int rlen = serialize_h2_resp(resp, &pool, route, sid, req_id);
                fold_resp_hashes(resp, rlen, &rchk[route], &fnv_hi, &fnv_lo);
                resp_bytes += (int64_t)rlen;
                h2_reqs++;
                h2_frames += 2;
            }
            pos = pay_e;
        }
    }

    printf("clevernet_bench scale=%d h1_reqs=%lld h2_reqs=%lld h2_frames=%lld resp_bytes=%lld\n",
           scale, (long long)h1_reqs, (long long)h2_reqs,
           (long long)h2_frames, (long long)resp_bytes);
    printf("routes r0=%08x r1=%08x r2=%08x r3=%08x r4=%08x r5=%08x r6=%08x r7=%08x\n",
           rchk[0], rchk[1], rchk[2], rchk[3], rchk[4], rchk[5], rchk[6], rchk[7]);
    printf("digest fnv64=%08x%08x\n", fnv_hi, fnv_lo);
    return errs == 0 ? 0 : 1;
}
