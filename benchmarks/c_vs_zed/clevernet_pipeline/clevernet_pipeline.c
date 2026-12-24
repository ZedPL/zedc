/* CleverNet Real HTTP/1.1 + HTTP/2 Zero-Copy Frame + Radix Router + Keep-Alive Connection State Machine &
 * Pipelined Socket-Buffer Benchmark (C99 Reference). */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define RING_SZ 4096U
#define RING_MASK 4095U
#define NUM_CONNS 8

typedef struct {
    uint8_t data[16384];
    int off[128];
    int len[128];
    int count;
    int dlen;
} Pool;

typedef struct {
    int is_wild;
    int edge_id;
    int first_child;
    int next_sib;
    int route_id;
    int method_id;
} RadixNode;

typedef struct {
    int state;
    int ka_rem;
    uint32_t rx_head;
    uint32_t rx_tail;
    uint32_t tx_head;
    uint32_t tx_tail;
    int32_t h2_win;
    uint8_t rx[RING_SZ];
    uint8_t tx[RING_SZ];
} Conn;

typedef struct {
    uint32_t route_fnv[9];
    uint64_t resp_fnv64;
    uint64_t h1_reqs;
    uint64_t h2_streams;
    uint64_t h2_frames;
    uint64_t keepalive;
    uint64_t resets;
    uint64_t gzip;
    uint64_t etag304;
    uint64_t params;
    uint64_t wraps;
    uint64_t rx_bytes;
    uint64_t tx_bytes;
    uint32_t body_fnv32;
    uint32_t param_fnv32;
    uint64_t errors;
} Stats;

static inline uint32_t fnv32_byte(uint32_t h, uint8_t b) {
    return (h ^ (uint32_t)b) * 16777619U;
}

static inline uint8_t rg(const uint8_t *rb, uint32_t p) {
    return rb[p & RING_MASK];
}

static inline uint32_t u32b(const uint8_t *rb, uint32_t p) {
    return ((uint32_t)rg(rb, p) << 24) | ((uint32_t)rg(rb, p + 1U) << 16) |
           ((uint32_t)rg(rb, p + 2U) << 8) | (uint32_t)rg(rb, p + 3U);
}

static inline void rpush(uint8_t *rb, uint32_t *tail, uint8_t v) {
    rb[(*tail) & RING_MASK] = v;
    (*tail)++;
}

static inline void rcp(uint8_t *rb, uint32_t *tail, const uint8_t *src, int len) {
    uint32_t t = *tail;
    for (int i = 0; i < len; i++) {
        rb[(t + (uint32_t)i) & RING_MASK] = src[i];
    }
    *tail = t + (uint32_t)len;
}

static inline void rwp(uint8_t *rb, uint32_t *tail, const Pool *p, int id) {
    rcp(rb, tail, p->data + p->off[id], p->len[id]);
}

static inline void rw_hex8(uint8_t *rb, uint32_t *tail, uint32_t v) {
    uint32_t t = *tail;
    for (int k = 0; k < 8; k++) {
        uint32_t d = (v >> ((7 - k) * 4)) & 15U;
        rb[(t + (uint32_t)k) & RING_MASK] = (uint8_t)(d < 10U ? 48U + d : 87U + d);
    }
    *tail = t + 8U;
}

static inline void rw_u32(uint8_t *rb, uint32_t *tail, uint32_t v) {
    uint32_t t = *tail;
    for (int k = 0; k < 4; k++) {
        rb[(t + (uint32_t)k) & RING_MASK] = (uint8_t)((v >> (k * 8)) & 255U);
    }
    *tail = t + 4U;
}

static inline void rw_etag(uint8_t *rb, uint32_t *tail, uint32_t ev) {
    rw_u32(rb, tail, 762209058U);
    rw_hex8(rb, tail, ev);
    rpush(rb, tail, 34U);
}

static inline void rput_h2(uint8_t *rb, uint32_t p, uint32_t fl, uint8_t ft, uint8_t fg, uint32_t sid) {
    rb[p & RING_MASK] = (uint8_t)((fl >> 16) & 255U);
    rb[(p + 1U) & RING_MASK] = (uint8_t)((fl >> 8) & 255U);
    rb[(p + 2U) & RING_MASK] = (uint8_t)(fl & 255U);
    rb[(p + 3U) & RING_MASK] = ft;
    rb[(p + 4U) & RING_MASK] = fg;
    rb[(p + 5U) & RING_MASK] = (uint8_t)((sid >> 24) & 127U);
    rb[(p + 6U) & RING_MASK] = (uint8_t)((sid >> 16) & 255U);
    rb[(p + 7U) & RING_MASK] = (uint8_t)((sid >> 8) & 255U);
    rb[(p + 8U) & RING_MASK] = (uint8_t)(sid & 255U);
}

static void split_pool(Pool *p, const char *raw) {
    p->count = 0;
    p->dlen = 0;
    int st = 0;
    for (size_t i = 0; raw[i] != '\0'; i++) {
        uint8_t b = (uint8_t)raw[i];
        if (b == '|') {
            p->off[p->count] = st;
            p->len[p->count] = p->dlen - st;
            p->count++;
            st = p->dlen;
        } else {
            p->data[p->dlen++] = b;
        }
    }
}

static void init_pool(Pool *p, RadixNode rx[15]) {
    const char *raw =
        "HTTP/1.1 200 OK\r\n|HTTP/1.1 201 Created\r\n|HTTP/1.1 204 No Content\r\n|"
        "HTTP/1.1 304 Not Modified\r\n|HTTP/1.1 404 Not Found\r\n|Content-Type: application/json\r\n|"
        "Content-Type: text/plain\r\n|Content-Type: application/javascript\r\n|Content-Length: |"
        "\r\nContent-Encoding: gzip\r\nVary: Accept-Encoding|\r\nETag: |"
        "\r\nConnection: keep-alive\r\nX-Param-Hash: |\r\nConnection: close\r\nX-Param-Hash: |"
        "host|content-length|connection|accept-encoding|if-none-match|keep-alive|close| HTTP/1.|"
        "/|api/v1/|health|users/|/posts|items/|/stock|sessions/|static/assets/|"
        "{\"ok\":true,\"svc\":\"clevernet\"}|{\"user\":\"profile\",\"active\":true,\"tier\":\"pro\"}|"
        "{\"post\":\"article\",\"views\":1024,\"cached\":true}|{\"created\":true,\"status\":\"queued\"}|"
        "{\"item\":\"widget\",\"price\":4999,\"in_stock\":true}|{\"updated\":true,\"stock\":42}|"
        "export const app={ver:12,cdn:\"clevernet\"};||{\"error\":\"not_found\"}|";
    split_pool(p, raw);
    const char *rs =
        "$9%###$:&1##$;#'$$$<(+##%#)#%$$=*#'%$90###$>,.##%#-#($$?##)&$@/###%###+'%###&$$A2###%###*$";
    for (int i = 0; i < 15; i++) {
        rx[i].is_wild = (int)(uint8_t)rs[i * 6 + 0] - 36;
        rx[i].edge_id = (int)(uint8_t)rs[i * 6 + 1] - 36;
        rx[i].first_child = (int)(uint8_t)rs[i * 6 + 2] - 36;
        rx[i].next_sib = (int)(uint8_t)rs[i * 6 + 3] - 36;
        rx[i].route_id = (int)(uint8_t)rs[i * 6 + 4] - 36;
        rx[i].method_id = (int)(uint8_t)rs[i * 6 + 5] - 36;
    }
}

static void init_h1(Pool *p) {
    const char *k = " HTTP/1.1\r\nHost: clever.net\r\nConnection: keep-alive\r\n";
    const char *c = " HTTP/1.1\r\nHost: clever.net\r\nConnection: close\r\n";
    const char *g = "Accept-Encoding: gzip, br\r\n";
    const char *n = "Accept-Encoding: identity\r\n";
    const char *b = "Content-Length: 14\r\n\r\nbody=clever123";
    char buf[4096];
    snprintf(buf, sizeof(buf),
             "GET /api/v1/health%s%s\r\n"
             "GET /api/v1/users/u101%s%sIf-None-Match: \"cn-0b8c4dd4\"\r\n\r\n"
             "GET /api/v1/users/u202/posts/p17%s%s\r\n"
             "POST /api/v1/users/u303/posts%s%s|"
             "GET /api/v1/items/k404%s%sIf-None-Match: \"cn-ee34aefb\"\r\n\r\n"
             "PUT /api/v1/items/k505/stock%s%s"
             "GET /static/assets/a606.js%s%s\r\n"
             "DELETE /api/v1/sessions/s707%s\r\n|"
             "GET /api/v1/users/u808%s%s\r\n"
             "GET /api/v1/users/u909/posts/p29%s%sIf-None-Match: \"cn-00000000\"\r\n\r\n"
             "GET /api/v1/items/k111%s%s\r\n"
             "GET /static/assets/a222.js%s%sIf-None-Match: \"cn-1556b6ca\"\r\n\r\n|"
             "GET /api/v1/health%s%s\r\n"
             "POST /api/v1/users/u333/posts%s%s"
             "PUT /api/v1/items/k444/stock%s%s"
             "GET /api/v1/unknown%s\r\n|",
             k, g, k, g, k, g, k, b, k, g, k, b, k, g, c, k, g, k, n, k, g, k, g, k, n, k, b, k, b, c);
    split_pool(p, buf);
}

static void push_h2(uint8_t *dst, int *len, uint8_t ft, uint8_t fg, uint8_t sid, const uint8_t *pay, int fl) {
    dst[(*len)++] = 0;
    dst[(*len)++] = (uint8_t)((fl >> 8) & 255);
    dst[(*len)++] = (uint8_t)(fl & 255);
    dst[(*len)++] = ft;
    dst[(*len)++] = fg;
    dst[(*len)++] = 0;
    dst[(*len)++] = 0;
    dst[(*len)++] = 0;
    dst[(*len)++] = sid;
    memcpy(dst + *len, pay, (size_t)fl);
    *len += fl;
}

static void init_h2(Pool *p) {
    Pool sp;
    split_pool(&sp,
               "/api/v1/users/u512|\"cn-284396c4\"|/api/v1/users/u613/posts/p41||/api/v1/users/u714/posts||"
               "/api/v1/items/k815||/api/v1/items/k916/stock||/static/assets/a777.js|\"cn-05880f03\"|"
               "/api/v1/sessions/s318||/api/v1/health||h2payload!|PINGH2!!|");
    const char *meta = "253251340251440253550250";
    const uint8_t wu[4] = {0, 0, 16, 0};
    p->dlen = 0;
    p->count = 2;
    push_h2(p->data, &p->dlen, 8, 0, 0, wu, 4);
    int o1 = 0;
    for (int k = 0; k < 8; k++) {
        if (k == 4) {
            o1 = p->dlen;
            push_h2(p->data, &p->dlen, 6, 0, 0, sp.data + sp.off[17], 8);
        }
        int po = sp.off[k * 2];
        int pl = sp.len[k * 2];
        int io = sp.off[k * 2 + 1];
        int il = sp.len[k * 2 + 1];
        uint8_t hb[128];
        int hl = 0;
        hb[hl++] = (uint8_t)(128 + meta[k * 3] - '0');
        hb[hl++] = (uint8_t)pl;
        memcpy(hb + hl, sp.data + po, (size_t)pl);
        hl += pl;
        hb[hl++] = (uint8_t)(meta[k * 3 + 2] - '0');
        if (il > 0) {
            memcpy(hb + hl, sp.data + io, (size_t)il);
            hl += il;
        }
        uint8_t fg = (uint8_t)(meta[k * 3 + 1] - '0');
        push_h2(p->data, &p->dlen, 1, fg, (uint8_t)(k * 2 + 1), hb, hl);
        if (fg == 4) {
            push_h2(p->data, &p->dlen, 0, 1, (uint8_t)(k * 2 + 1), sp.data + sp.off[16], 10);
        }
    }
    p->off[0] = 0;
    p->len[0] = o1;
    p->off[1] = o1;
    p->len[1] = p->dlen - o1;
}

static int rmatch(const uint8_t *rb, uint32_t pos, const Pool *p, int id, int ci) {
    const uint8_t *s = p->data + p->off[id];
    int n = p->len[id];
    for (int i = 0; i < n; i++) {
        uint8_t c = rg(rb, pos + (uint32_t)i);
        if (ci && c >= 'A' && c <= 'Z') c = (uint8_t)(c + 32);
        if (c != s[i]) return 0;
    }
    return 1;
}

static uint32_t fold_fnv(const uint8_t *rb, uint32_t s, uint32_t e, uint32_t h) {
    for (uint32_t i = s; i < e; i++) h = fnv32_byte(h, rg(rb, i));
    return h;
}

static uint32_t scan_sp(const uint8_t *rb, uint32_t p, uint32_t lim) {
    while (p < lim && rg(rb, p) != ' ' && rg(rb, p) != '\r') p++;
    return p;
}

static uint64_t radix_match(const uint8_t *rb, uint32_t ps, uint32_t pe, int m, const Pool *p,
                            const RadixNode *rx) {
    if (ps >= pe || rg(rb, ps) != '/') return ((uint64_t)8U << 40) | 2166136261U;
    int cur = 0;
    int ch = rx[0].first_child;
    uint32_t pos = ps + 1U;
    uint32_t pc = 0;
    uint32_t ph = 2166136261U;
    while (pos < pe && ch >= 0) {
        if (rx[ch].is_wild == 0) {
            int eid = rx[ch].edge_id;
            uint32_t el = (uint32_t)p->len[eid];
            if (pos + el <= pe && rmatch(rb, pos, p, eid, 0)) {
                cur = ch;
                ch = rx[ch].first_child;
                pos += el;
            } else {
                ch = rx[ch].next_sib;
            }
        } else {
            uint32_t e = pos;
            uint32_t h = ph;
            while (e < pe && rg(rb, e) != '/') {
                h = fnv32_byte(h, rg(rb, e));
                e++;
            }
            if (e > pos) {
                cur = ch;
                ch = rx[ch].first_child;
                pos = e;
                ph = h;
                pc++;
            } else {
                ch = rx[ch].next_sib;
            }
        }
    }
    uint64_t rid = (pos == pe && rx[cur].route_id >= 0 && rx[cur].method_id == m)
                       ? (uint64_t)rx[cur].route_id
                       : 8U;
    return (rid << 40) | ((uint64_t)pc << 32) | (uint64_t)ph;
}

static int64_t parse_etag(const uint8_t *rb, uint32_t vs, uint32_t ve) {
    if (ve - vs != 13U || u32b(rb, vs) != 576941613U || rg(rb, vs + 12U) != '"') return -1;
    uint32_t a = 0;
    for (uint32_t k = 0; k < 8U; k++) {
        uint8_t c = rg(rb, vs + 4U + k);
        int d = (c >= '0' && c <= '9') ? (int)(c - '0')
                                       : ((c >= 'a' && c <= 'f') ? (int)(c - 'a' + 10) : -1);
        if (d < 0) return -1;
        a = (a << 4) | (uint32_t)d;
    }
    return (int64_t)a;
}

static void rw_gzip(uint8_t *rb, uint32_t *tail, const Pool *p, int id) {
    int bl = p->len[id];
    rw_u32(rb, tail, 559903U);
    rw_u32(rb, tail, 0U);
    rpush(rb, tail, 0U);
    rpush(rb, tail, 3U);
    rpush(rb, tail, 1U);
    rw_u32(rb, tail, (uint32_t)bl | ((uint32_t)(65535 - bl) << 16));
    uint32_t bs = *tail;
    rcp(rb, tail, p->data + p->off[id], bl);
    uint32_t crc = fold_fnv(rb, bs, *tail, 2166136261U);
    rw_u32(rb, tail, crc);
    rw_u32(rb, tail, (uint32_t)bl);
}

static void flush_tx(const uint8_t *tx, uint32_t h, uint32_t tail, int rt, Stats *st) {
    uint32_t n = tail - h;
    uint32_t rh = st->route_fnv[rt];
    uint64_t g = st->resp_fnv64;
    for (uint32_t i = 0; i < n; i++) {
        uint8_t bv = rg(tx, h + i);
        rh = fnv32_byte(rh, bv);
        g = (g ^ (uint64_t)bv) * 1099511628211ULL;
    }
    st->route_fnv[rt] = rh;
    st->resp_fnv64 = g;
    st->wraps += (uint64_t)((tail >> 12) - (h >> 12));
    st->tx_bytes += (uint64_t)n;
}

static void eval_rt(Stats *st, uint64_t rm, int gz_ok, int64_t inm, int is_h2, int *out_rt, int *out_gz,
                    int *out_304, uint32_t *out_ev, uint32_t *out_ph) {
    int rt = (int)((rm >> 40) & 15U);
    uint32_t ph = (uint32_t)(rm & 0xffffffffU);
    int cach = (rt == 1 || rt == 2 || rt == 4 || rt == 6);
    uint32_t ev = (ph ^ (uint32_t)(rt + 131)) * 16777619U;
    int i304 = (cach && inm >= 0 && (uint32_t)inm == ev) ? 1 : 0;
    int gz = (cach && gz_ok && !i304) ? 1 : 0;
    if (is_h2) st->h2_streams++;
    else st->h1_reqs++;
    st->gzip += (uint64_t)gz;
    st->etag304 += (uint64_t)i304;
    st->params += (rm >> 32) & 255U;
    st->param_fnv32 = fnv32_byte(fnv32_byte(st->param_fnv32, (uint8_t)(ph & 255U)), (uint8_t)((ph >> 8) & 255U));
    *out_rt = rt;
    *out_gz = gz;
    *out_304 = i304;
    *out_ev = ev;
    *out_ph = ph;
}

static void ser_h1(uint8_t *tx, uint32_t *tail, const Pool *p, int rt, int gz, int i304, uint32_t ev, int ka,
                   uint32_t ph) {
    int sc = i304 ? 3 : (rt == 3 ? 1 : (rt == 7 ? 2 : (rt == 8 ? 4 : 0)));
    rwp(tx, tail, p, sc);
    int hb = (!i304 && rt != 7);
    if (hb) {
        int bl = p->len[30 + rt];
        int ct = (rt == 6) ? 7 : (rt == 0 ? 6 : 5);
        int v = gz ? (bl + 23) : bl;
        rwp(tx, tail, p, ct);
        rwp(tx, tail, p, 8);
        rpush(tx, tail, (uint8_t)(48 + v / 10));
        rpush(tx, tail, (uint8_t)(48 + v % 10));
        if (gz) rwp(tx, tail, p, 9);
    }
    if (rt == 1 || rt == 2 || rt == 4 || rt == 6) {
        rwp(tx, tail, p, 10);
        rw_etag(tx, tail, ev);
    }
    rwp(tx, tail, p, ka ? 11 : 12);
    rw_hex8(tx, tail, ph);
    rw_u32(tx, tail, 168626701U);
    if (hb) {
        if (gz) rw_gzip(tx, tail, p, 30 + rt);
        else rwp(tx, tail, p, 30 + rt);
    }
}

static void proc_h1(Conn *cn, Stats *st, const Pool *p, const RadixNode *rx) {
    uint32_t lim = cn->rx_tail;
    while (cn->rx_head < lim) {
        uint32_t pos = cn->rx_head;
        uint32_t me = scan_sp(cn->rx, pos, lim);
        uint32_t pe = scan_sp(cn->rx, me + 1U, lim);
        int vok = (me < lim && rg(cn->rx, me) == ' ' && pe + 11U <= lim && rg(cn->rx, pe + 9U) == '\r' &&
                   rg(cn->rx, pe + 10U) == '\n' && rmatch(cn->rx, pe, p, 20, 0));
        if (!vok) {
            cn->rx_head = lim;
            st->errors++;
            break;
        }
        uint32_t hp = pe + 11U;
        int clen = 0;
        int fl = (rg(cn->rx, pe + 8U) == '1') ? 1 : 0;
        int64_t inm = -1;
        int done = 0;
        while (hp + 1U < lim && !done) {
            if (rg(cn->rx, hp) == '\r' && rg(cn->rx, hp + 1U) == '\n') {
                hp += 2U;
                done = 1;
            } else {
                uint32_t q = hp;
                int64_t col = -1;
                while (q < lim && rg(cn->rx, q) != '\n') {
                    if (col < 0 && rg(cn->rx, q) == ':') col = (int64_t)q;
                    q++;
                }
                uint32_t le = (q > hp && rg(cn->rx, q - 1U) == '\r') ? (q - 1U) : q;
                int64_t nl = col - (int64_t)hp;
                uint32_t vs = (uint32_t)col + ((uint32_t)col + 1U < le && rg(cn->rx, (uint32_t)col + 1U) == ' ' ? 2U : 1U);
                if (nl == 4 && rmatch(cn->rx, hp, p, 13, 1)) fl |= 2;
                if (nl == 14 && rmatch(cn->rx, hp, p, 14, 1)) {
                    int a = 0;
                    for (uint32_t k = vs; k < le && rg(cn->rx, k) >= '0' && rg(cn->rx, k) <= '9'; k++)
                        a = a * 10 + (int)(rg(cn->rx, k) - '0');
                    clen = a;
                }
                if (nl == 10 && rmatch(cn->rx, hp, p, 15, 1)) {
                    if (le - vs == 10U && rmatch(cn->rx, vs, p, 18, 1)) fl |= 1;
                    if (le - vs == 5U && rmatch(cn->rx, vs, p, 19, 1)) fl &= 6;
                }
                if (nl == 15 && vs + 4U <= le && rmatch(cn->rx, hp, p, 16, 1) &&
                    (u32b(cn->rx, vs) | 538976288U) == 1736075632U) {
                    fl |= 4;
                }
                if (nl == 13 && rmatch(cn->rx, hp, p, 17, 1)) inm = parse_etag(cn->rx, vs, le);
                hp = (q < lim) ? (q + 1U) : lim;
            }
        }
        if (!done || !(fl & 2) || hp + (uint32_t)clen > lim) {
            cn->rx_head = lim;
            st->errors++;
            break;
        }
        uint32_t np = hp + (uint32_t)clen;
        uint32_t ml = me - pos;
        uint32_t mw = ((uint32_t)rg(cn->rx, pos) << 16) | ((uint32_t)rg(cn->rx, pos + 1U) << 8) |
                      (uint32_t)rg(cn->rx, pos + 2U);
        int m = (ml == 3U && mw == 4670804U) ? 0
                : ((ml == 4U && mw == 5263187U) ? 1
                   : ((ml == 3U && mw == 5264724U) ? 2 : ((ml == 6U && mw == 4474188U) ? 3 : -1)));
        uint64_t rm = radix_match(cn->rx, me + 1U, pe, m, p, rx);
        int rt, gz, i304;
        uint32_t ev, ph;
        eval_rt(st, rm, (fl >> 2) & 1, inm, 0, &rt, &gz, &i304, &ev, &ph);
        int kr = cn->ka_rem - 1;
        int eka = ((fl & 1) && kr > 0) ? 1 : 0;
        uint32_t otx = cn->tx_tail;
        ser_h1(cn->tx, &cn->tx_tail, p, rt, gz, i304, ev, eka, ph);
        uint32_t ntx = cn->tx_tail;
        st->keepalive += (uint64_t)eka;
        st->resets += (uint64_t)(1 - eka);
        st->wraps += (uint64_t)((np >> 12) - (pos >> 12) + (ntx >> 12) - (otx >> 12));
        st->body_fnv32 = fold_fnv(cn->rx, hp, np, st->body_fnv32);
        flush_tx(cn->tx, cn->tx_head, ntx, rt, st);
        cn->state = eka;
        cn->ka_rem = eka ? kr : 16;
        cn->rx_head = np;
        cn->tx_head = ntx;
    }
}

static void proc_h2(Conn *cn, Stats *st, const Pool *p, const RadixNode *rx) {
    uint32_t nt = cn->rx_tail;
    while (cn->rx_head + 9U <= nt) {
        uint32_t pos = cn->rx_head;
        uint32_t fl = ((uint32_t)rg(cn->rx, pos) << 16) | ((uint32_t)rg(cn->rx, pos + 1U) << 8) |
                      (uint32_t)rg(cn->rx, pos + 2U);
        uint8_t ft = rg(cn->rx, pos + 3U);
        uint32_t sid = u32b(cn->rx, pos + 5U) & 0x7fffffffU;
        uint32_t pay = pos + 9U;
        if (pay + fl > nt) {
            st->errors++;
            cn->rx_head = nt;
            break;
        }
        st->h2_frames++;
        if (ft == 8 && fl == 4U) {
            cn->h2_win += (int32_t)(u32b(cn->rx, pay) & 0x7fffffffU);
        } else if (ft == 6 && fl == 8U) {
            uint32_t otx = cn->tx_tail;
            rput_h2(cn->tx, otx, 8U, 6, 1, 0U);
            cn->tx_tail = otx + 9U;
            for (uint32_t j = 0; j < 8U; j++) rpush(cn->tx, &cn->tx_tail, rg(cn->rx, pay + j));
            uint32_t ntx = cn->tx_tail;
            st->wraps += (uint64_t)((ntx >> 12) - (otx >> 12));
            flush_tx(cn->tx, cn->tx_head, ntx, 0, st);
            cn->tx_head = ntx;
        } else if (ft == 0) {
            cn->h2_win -= (int32_t)fl;
            st->body_fnv32 = fold_fnv(cn->rx, pay, pay + fl, st->body_fnv32);
        } else if (ft == 1) {
            uint32_t pl = rg(cn->rx, pay + 1U);
            uint32_t ps = pay + 2U;
            uint64_t rm = radix_match(cn->rx, ps, ps + pl, (int)rg(cn->rx, pay) - 130, p, rx);
            uint8_t hf = rg(cn->rx, ps + pl);
            int64_t inm = (hf & 2U) ? parse_etag(cn->rx, ps + pl + 1U, pay + fl) : -1;
            int rt, gz, i304;
            uint32_t ev, ph;
            eval_rt(st, rm, (hf & 1U) != 0U, inm, 1, &rt, &gz, &i304, &ev, &ph);
            uint32_t otx = cn->tx_tail;
            int hb = (!i304 && rt != 7);
            uint8_t sc = (uint8_t)(i304 ? 139 : (rt == 3 ? 137 : (rt == 7 ? 138 : (rt == 8 ? 141 : 136))));
            cn->tx_tail = otx + 9U;
            rpush(cn->tx, &cn->tx_tail, sc);
            if (rt == 1 || rt == 2 || rt == 4 || rt == 6) rw_etag(cn->tx, &cn->tx_tail, ev);
            rw_hex8(cn->tx, &cn->tx_tail, ph);
            rput_h2(cn->tx, otx, cn->tx_tail - otx - 9U, 1, (uint8_t)(hb ? 4 : 5), sid);
            int dl = 0;
            if (hb) {
                int bl = p->len[30 + rt];
                dl = gz ? (bl + 23) : bl;
                uint32_t dt = cn->tx_tail;
                rput_h2(cn->tx, dt, (uint32_t)dl, 0, 1, sid);
                cn->tx_tail = dt + 9U;
                if (gz) rw_gzip(cn->tx, &cn->tx_tail, p, 30 + rt);
                else rwp(cn->tx, &cn->tx_tail, p, 30 + rt);
            }
            uint32_t ntx = cn->tx_tail;
            st->wraps += (uint64_t)((ntx >> 12) - (otx >> 12));
            flush_tx(cn->tx, cn->tx_head, ntx, rt, st);
            cn->tx_head = ntx;
            cn->h2_win -= dl;
        }
        cn->rx_head = pay + fl;
        st->wraps += (uint64_t)(((pay + fl) >> 12) - (pos >> 12));
    }
}

static int parse_pos_int(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return 1;
        a = a * 10 + (s[i] - '0');
        if (a > 1000000) return 1;
    }
    return (a > 0) ? (int)a : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1]) : 1;
    int total_cycles = scale * 256;
    Pool pool, h1, h2;
    RadixNode rx[15];
    init_pool(&pool, rx);
    init_h1(&h1);
    init_h2(&h2);

    Conn conns[NUM_CONNS];
    memset(conns, 0, sizeof(conns));
    for (int c = 0; c < NUM_CONNS; c++) {
        conns[c].state = (c < 6) ? 1 : 3;
        conns[c].ka_rem = 16;
        conns[c].h2_win = 65535;
    }

    Stats st;
    memset(&st, 0, sizeof(st));
    for (int i = 0; i < 9; i++) st.route_fnv[i] = 2166136261U;
    st.resp_fnv64 = 14695981039346656037ULL;
    st.body_fnv32 = 2166136261U;
    st.param_fnv32 = 2166136261U;

    for (int cyc = 0; cyc < total_cycles; cyc++) {
        for (int c = 0; c < NUM_CONNS; c++) {
            uint32_t ot = conns[c].rx_tail;
            int bi = (cyc + c) & (c < 6 ? 3 : 1);
            const Pool *src = (c < 6) ? &h1 : &h2;
            rwp(conns[c].rx, &conns[c].rx_tail, src, bi);
            uint32_t nt = conns[c].rx_tail;
            st.wraps += (uint64_t)((nt >> 12) - (ot >> 12));
            st.rx_bytes += (uint64_t)(nt - ot);
            if (c < 6) proc_h1(&conns[c], &st, &pool, rx);
            else proc_h2(&conns[c], &st, &pool, rx);
        }
    }

    printf("clevernet_pipeline scale=%d cycles=%d h1_reqs=%" PRIu64 " h2_streams=%" PRIu64
           " h2_frames=%" PRIu64 " keepalive=%" PRIu64 " resets=%" PRIu64 " gzip=%" PRIu64
           " etag304=%" PRIu64 " params=%" PRIu64 " wraps=%" PRIu64 " rx_bytes=%" PRIu64
           " tx_bytes=%" PRIu64 "\n",
           scale, total_cycles, st.h1_reqs, st.h2_streams, st.h2_frames, st.keepalive, st.resets,
           st.gzip, st.etag304, st.params, st.wraps, st.rx_bytes, st.tx_bytes);
    printf("routes");
    for (int k = 0; k < 9; k++) printf(" r%d=%08x", k, st.route_fnv[k]);
    printf("\ndigest body_fnv32=%08x param_fnv32=%08x resp_fnv64=%016" PRIx64 "\n",
           st.body_fnv32, st.param_fnv32, st.resp_fnv64);
    return (st.errors == 0) ? 0 : 1;
}
