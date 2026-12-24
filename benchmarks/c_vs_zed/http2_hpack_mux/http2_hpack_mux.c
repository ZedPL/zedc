#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MAX_STREAMS = 64,
    ST_STRIDE = 6,
    DYN_CAP = 128,
    DYN_MASK = 127,
    DYN_STRIDE = 4,
    STATIC_N = 61,
    INIT_WIN = 1024,
    HPACK_MAX = 4096,
    SESS_FRAMES = 256,
    SESS_PER_SCALE = 64
};

static const int64_t U32_MASK = 4294967295LL;
static const int64_t FNV_HI = 3421674724LL;
static const int64_t FNV_LO = 2216829733LL;
static const int64_t LCG_MASK = 2147483647LL;

typedef struct {
    uint8_t *data;
    int len;
    int cap;
} ByteBuf;

typedef struct {
    int64_t dyn[DYN_CAP * DYN_STRIDE];
    int64_t streams[MAX_STREAMS * ST_STRIDE];
    ByteBuf hbuf;
    int64_t st[25];
} H2Conn;

static void bb_init(ByteBuf *b, int cap) {
    b->data = (uint8_t *)malloc((size_t)(cap > 0 ? cap : 64));
    b->len = 0;
    b->cap = cap > 0 ? cap : 64;
}

static void bb_free(ByteBuf *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
}

static void bb_push(ByteBuf *b, int64_t v) {
    if (b->len >= b->cap) {
        int ncap = b->cap * 2;
        uint8_t *nd = (uint8_t *)realloc(b->data, (size_t)ncap);
        if (!nd) {
            abort();
        }
        b->data = nd;
        b->cap = ncap;
    }
    b->data[b->len++] = (uint8_t)(v & 255);
}

static int64_t bb_get(const ByteBuf *b, int i) {
    return (i >= 0 && i < b->len) ? (int64_t)b->data[i] : 0;
}

static int64_t lcg(int64_t s) {
    return (s * 1103515245LL + 12345LL) & LCG_MASK;
}

static void fnv_b(int64_t *hi, int64_t *lo, int64_t b) {
    int64_t x = (*lo) ^ (b & 255LL);
    int64_t p = x * 435LL;
    *hi = ((*hi) * 435LL + (p >> 32) + (x & 16777215LL) * 256LL) & U32_MASK;
    *lo = p & U32_MASK;
}

static void fnv_u32(int64_t *hi, int64_t *lo, int64_t v) {
    fnv_b(hi, lo, v);
    fnv_b(hi, lo, v >> 8);
    fnv_b(hi, lo, v >> 16);
    fnv_b(hi, lo, v >> 24);
}

static void st_fold(int64_t *st, int64_t v) {
    fnv_u32(&st[14], &st[15], v);
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b >= 48 && b <= 57 && acc <= 100000) {
            acc = acc * 10 + (int64_t)(b - 48);
        } else {
            return def_val;
        }
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static void put_u32(ByteBuf *b, int64_t v) {
    for (int k = 0; k < 4; k++) {
        bb_push(b, (v >> (24 - k * 8)) & 255);
    }
}

static void put_hdr(ByteBuf *b, int64_t plen, int64_t ft, int64_t fl, int64_t sid) {
    bb_push(b, (plen >> 16) & 255);
    bb_push(b, (plen >> 8) & 255);
    bb_push(b, plen & 255);
    bb_push(b, ft);
    bb_push(b, fl);
    put_u32(b, sid & LCG_MASK);
}

static int64_t read_u32(const ByteBuf *b, int p) {
    return (bb_get(b, p) << 24) + (bb_get(b, p + 1) << 16) + (bb_get(b, p + 2) << 8) + bb_get(b, p + 3);
}

static void copy_sl(ByteBuf *dst, const ByteBuf *src, int off, int n) {
    for (int i = 0; i < n; i++) {
        bb_push(dst, bb_get(src, off + i));
    }
}

static void put_prio(ByteBuf *w, int64_t sid, int64_t r2, int64_t ex_m, int w_sh) {
    int64_t ds = ((r2 >> 4) % 64) * 2 + 1;
    int64_t dep = (ds == sid) ? 0 : ds;
    int64_t ex = ((r2 & ex_m) != 0) ? 2147483648LL : 0;
    put_u32(w, ex | dep);
    bb_push(w, (r2 >> w_sh) & 255);
}

static void hp_put_int(ByteBuf *b, int pb, int64_t pm, int64_t val) {
    int64_t mp = (1LL << pb) - 1;
    if (val < mp) {
        bb_push(b, pm | val);
    } else {
        bb_push(b, pm | mp);
        int64_t rem = val - mp;
        while (rem >= 128) {
            bb_push(b, (rem & 127) | 128);
            rem >>= 7;
        }
        bb_push(b, rem);
    }
}

static int64_t hp_put_str(ByteBuf *b, int64_t slen, int64_t s) {
    hp_put_int(b, 7, 0, slen);
    for (int64_t i = 0; i < slen; i++) {
        s = lcg(s);
        bb_push(b, 33 + ((s >> 4) % 90));
    }
    return s;
}

static int64_t gen_hpack(ByteBuf *b, int step, int64_t s0) {
    int64_t sa = lcg(s0);
    if (step % 37 == 0) {
        hp_put_int(b, 5, 32, 1024 + ((sa >> 4) % 3072));
    }
    int64_t nf = 3 + ((sa >> 8) % 4);
    int64_t s = sa;
    for (int64_t k = 0; k < nf; k++) {
        int64_t s1 = lcg(s);
        int64_t s2 = lcg(s1);
        int64_t m = (s1 >> 4) % 10;
        if (m < 4) {
            hp_put_int(b, 7, 128, 1 + ((s2 >> 4) % 88));
            s = s2;
        } else if (m < 8) {
            int64_t s3 = s2;
            if (((s1 >> 8) & 1) == 1) {
                hp_put_int(b, 6, 64, 1 + ((s2 >> 4) % STATIC_N));
            } else {
                hp_put_int(b, 6, 64, 0);
                s3 = hp_put_str(b, 5 + ((s2 >> 4) % 8), s2);
            }
            s = hp_put_str(b, 6 + ((s3 >> 4) % 12), s3);
        } else {
            hp_put_int(b, 4, 0, 1 + ((s2 >> 4) % STATIC_N));
            s = hp_put_str(b, 4 + ((s2 >> 8) % 10), s2);
        }
    }
    return s;
}

static int64_t gen_hdr_frame(ByteBuf *w, int step, int64_t sid, int64_t r2, int64_t s0) {
    ByteBuf hb;
    bb_init(&hb, 128);
    int64_t s1 = gen_hpack(&hb, step, s0);
    int hp = (r2 & 1) == 1;
    int sp = (r2 & 7) == 0 && hb.len > 10;
    int fn = sp ? hb.len / 2 : hb.len;
    int64_t fl = ((r2 & 15) == 0 ? 1 : 0) + (sp ? 0 : 4) + (hp ? 32 : 0);
    put_hdr(w, (hp ? 5 : 0) + fn, 1, fl, sid);
    if (hp) {
        put_prio(w, sid, r2, 8, 6);
    }
    copy_sl(w, &hb, 0, fn);
    if (sp) {
        put_hdr(w, hb.len - fn, 9, 4, sid);
        copy_sl(w, &hb, fn, hb.len - fn);
    }
    bb_free(&hb);
    return s1;
}

static void gen_wire(ByteBuf *w, int sess) {
    put_hdr(w, 12, 4, 0, 0);
    bb_push(w, 0);
    bb_push(w, 1);
    put_u32(w, HPACK_MAX);
    bb_push(w, 0);
    bb_push(w, 4);
    put_u32(w, INIT_WIN);
    int64_t s = (135792468LL + (int64_t)sess * 2654435761LL) & LCG_MASK;
    for (int step = 0; step < SESS_FRAMES; step++) {
        int64_t s1 = lcg(s);
        int64_t s2 = lcg(s1);
        int64_t r1 = s1 >> 4;
        int64_t r2 = s2 >> 4;
        int64_t sid = (r1 % MAX_STREAMS) * 2 + 1;
        int64_t kind = (r1 >> 6) % 16;
        if (kind < 4) {
            s = gen_hdr_frame(w, step, sid, r2, s2);
        } else if (kind < 10) {
            int64_t dl = 24 + ((r2 >> 4) % 97);
            int pad = (r2 & 3) == 0;
            int64_t pl = pad ? 1 + ((r2 >> 2) % 4) : 0;
            int64_t fl = (pad ? 8 : 0) + ((r2 & 7) == 0 ? 1 : 0);
            put_hdr(w, (pad ? 1 : 0) + dl + pl, 0, fl, sid);
            if (pad) {
                bb_push(w, pl);
            }
            int64_t cs = s2;
            for (int64_t i = 0; i < dl + pl; i++) {
                if (i < dl) {
                    cs = lcg(cs);
                    bb_push(w, (cs >> 4) & 255);
                } else {
                    bb_push(w, 0);
                }
            }
            s = cs;
        } else if (kind <= 11) {
            int64_t tgt = ((r2 & 1) == 0) ? 0 : sid;
            put_hdr(w, 4, 8, 0, tgt);
            put_u32(w, 128 + ((r2 >> 2) % 896));
            s = s2;
        } else if (kind == 12) {
            put_hdr(w, 5, 2, 0, sid);
            put_prio(w, sid, r2, 2, 0);
            s = s2;
        } else if (kind == 13) {
            int64_t pid = ((r2 & 2) == 0) ? 1 : 4;
            int64_t pv = (pid == 1) ? (1024 + ((r2 >> 4) % 3072)) : (512 + ((r2 >> 4) % 1536));
            if ((r2 & 1) == 0) {
                put_hdr(w, 0, 4, 1, 0);
            } else {
                put_hdr(w, 6, 4, 0, 0);
                bb_push(w, 0);
                bb_push(w, pid);
                put_u32(w, pv);
            }
            s = s2;
        } else if (kind == 14) {
            put_hdr(w, 8, 6, r2 & 1, 0);
            put_u32(w, r2);
            put_u32(w, (int64_t)step * 1009 + 7);
            s = s2;
        } else if (step == 248) {
            put_hdr(w, 8, 7, 0, 0);
            put_u32(w, 121);
            put_u32(w, 0);
            s = s2;
        } else {
            put_hdr(w, 4, 3, 0, sid);
            put_u32(w, (r2 >> 4) % 14);
            s = s2;
        }
    }
}

static void dyn_evict(H2Conn *c, int64_t target, int64_t max_c) {
    int64_t hd = c->st[16];
    int64_t cnt = c->st[17];
    int64_t sz = c->st[18];
    int64_t ev = 0;
    while (cnt > 0 && (sz > target || cnt > max_c)) {
        cnt--;
        sz -= c->dyn[((hd + cnt) & DYN_MASK) * DYN_STRIDE + 3];
        ev++;
    }
    c->st[7] += ev;
    c->st[17] = cnt;
    c->st[18] = sz;
}

static void dyn_insert(H2Conn *c, int64_t nh, int64_t vh, int64_t nl, int64_t esz) {
    int64_t dmax = c->st[19];
    if (esz > dmax) {
        c->st[7] += c->st[17];
        c->st[16] = 0;
        c->st[17] = 0;
        c->st[18] = 0;
        return;
    }
    dyn_evict(c, dmax - esz, 127);
    int64_t nhd = (c->st[16] + 127) & DYN_MASK;
    int64_t b = nhd * DYN_STRIDE;
    c->dyn[b] = nh;
    c->dyn[b + 1] = vh;
    c->dyn[b + 2] = nl;
    c->dyn[b + 3] = esz;
    c->st[6] += 1;
    c->st[16] = nhd;
    c->st[17] += 1;
    c->st[18] += esz;
}

static int64_t hp_get_int(const ByteBuf *buf, int pos, int pb, int *out_pos) {
    int64_t mp = (1LL << pb) - 1;
    int64_t v0 = bb_get(buf, pos) & mp;
    if (v0 < mp) {
        *out_pos = pos + 1;
        return v0;
    }
    int p = pos + 1;
    int64_t acc = v0;
    for (int k = 0; p < buf->len && k < 4; k++) {
        int64_t b = bb_get(buf, p++);
        acc += (b & 127LL) << (k * 7);
        if ((b & 128LL) == 0) {
            break;
        }
    }
    *out_pos = p;
    return acc;
}

static void hp_get_str(const ByteBuf *buf, int pos, int64_t *out_h, int64_t *out_len, int *out_pos) {
    int p1 = 0;
    int64_t slen = hp_get_int(buf, pos, 7, &p1);
    int lim = (p1 + (int)slen <= buf->len) ? (p1 + (int)slen) : buf->len;
    int64_t hi = FNV_HI;
    int64_t lo = FNV_LO;
    for (int i = 0; i < lim - p1; i++) {
        fnv_b(&hi, &lo, bb_get(buf, p1 + i));
    }
    *out_h = hi ^ lo;
    *out_len = (int64_t)(lim - p1);
    *out_pos = lim;
}

static void lookup_hdr(const H2Conn *c, int64_t idx, int64_t *nh, int64_t *vh, int64_t *nl) {
    if (idx >= 1 && idx <= STATIC_N) {
        int64_t nlen = 4 + ((idx * 7 + 3) % 15);
        int64_t vlen = (idx <= 15) ? ((idx % 5) * 3) : (idx == 16 ? 13 : 0);
        int64_t h1 = FNV_HI, l1 = FNV_LO;
        fnv_u32(&h1, &l1, idx * 257 + nlen);
        int64_t h2 = h1, l2 = l1;
        fnv_u32(&h2, &l2, idx * 65537 + vlen);
        *nh = h1 ^ l1;
        *vh = h2 ^ l2;
        *nl = nlen;
    } else if (idx > STATIC_N && idx - 62 < c->st[17]) {
        int64_t b = ((c->st[16] + idx - 62) & DYN_MASK) * DYN_STRIDE;
        *nh = c->dyn[b];
        *vh = c->dyn[b + 1];
        *nl = c->dyn[b + 2];
    } else {
        *nh = 0;
        *vh = 0;
        *nl = 0;
    }
}

static void decode_hp(H2Conn *c, const ByteBuf *buf, int64_t sid) {
    int sb = (int)((sid - 1) / 2) * ST_STRIDE;
    int p = 0;
    while (p < buf->len) {
        int64_t b0 = bb_get(buf, p);
        int pn = p + 1;
        if ((b0 & 128) != 0) {
            int64_t idx = hp_get_int(buf, p, 7, &pn);
            int64_t nh = 0, vh = 0, nl = 0;
            lookup_hdr(c, idx, &nh, &vh, &nl);
            c->streams[sb + 5] += 1;
            c->st[5] += 1;
            st_fold(c->st, nh);
            st_fold(c->st, vh);
        } else if ((b0 & 224) == 32) {
            int64_t nsz = hp_get_int(buf, p, 5, &pn);
            int64_t cl = (nsz <= c->st[20]) ? nsz : c->st[20];
            dyn_evict(c, cl, 128);
            c->st[19] = cl;
            st_fold(c->st, cl);
        } else {
            int inc = (b0 & 64) != 0;
            int p1 = 0, p2 = 0;
            int64_t ni = hp_get_int(buf, p, inc ? 6 : 4, &p1);
            int64_t nh = 0, nl = 0, vh = 0, vl = 0;
            if (ni > 0) {
                int64_t lvh = 0;
                lookup_hdr(c, ni, &nh, &lvh, &nl);
                p2 = p1;
            } else {
                hp_get_str(buf, p1, &nh, &nl, &p2);
            }
            hp_get_str(buf, p2, &vh, &vl, &pn);
            if (inc) {
                dyn_insert(c, nh, vh, nl, nl + vl + 32);
            }
            c->streams[sb + 5] += 1;
            c->st[5] += 1;
            st_fold(c->st, nh);
            st_fold(c->st, vh);
        }
        p = (pn > p) ? pn : (p + 1);
    }
}

static void apply_prio(H2Conn *c, int64_t sid, int64_t rdep, int64_t wb) {
    int64_t excl = ((rdep & 2147483648LL) != 0) ? 1 : 0;
    int64_t dep = rdep & LCG_MASK;
    int64_t slot = (sid - 1) / 2;
    if (sid <= 0 || slot >= MAX_STREAMS || dep == sid) {
        return;
    }
    int is_d = 0;
    int64_t cur = dep;
    for (int hops = 0; cur > 0 && !is_d && hops < MAX_STREAMS; hops++) {
        int64_t cs = (cur - 1) / 2;
        if (cur == sid) {
            is_d = 1;
        }
        cur = (cs >= 0 && cs < MAX_STREAMS) ? c->streams[cs * ST_STRIDE + 2] : 0;
    }
    int64_t old_p = c->streams[slot * ST_STRIDE + 2];
    int64_t rep = 0;
    if (is_d && dep > 0) {
        c->streams[((dep - 1) / 2) * ST_STRIDE + 2] = old_p;
        rep = 1;
    }
    if (excl == 1) {
        for (int k = 0; k < MAX_STREAMS; k++) {
            int kb = k * ST_STRIDE;
            if (k != slot && c->streams[kb + 2] == dep && c->streams[kb] != 0) {
                c->streams[kb + 2] = sid;
                rep++;
            }
        }
    }
    int sb = (int)slot * ST_STRIDE;
    c->streams[sb + 2] = dep;
    c->streams[sb + 3] = wb + 1;
    c->st[8] += 1;
    c->st[9] += rep;
    st_fold(c->st, (sid * 257 + dep) ^ ((wb + 1) * 17 + excl));
}

static void handle_data(H2Conn *c, const ByteBuf *wire, int pos, int plen, int64_t fl, int64_t sid) {
    int64_t slot = (sid - 1) / 2;
    if (sid <= 0 || slot >= MAX_STREAMS || sid > c->st[23]) {
        return;
    }
    int off = ((fl & 8) != 0) ? 1 : 0;
    int pl = (off == 1 && plen > 0) ? (int)bb_get(wire, pos) : 0;
    int dl = (plen >= off + pl) ? (plen - off - pl) : 0;
    int sb = (int)slot * ST_STRIDE;
    int64_t sw = c->streams[sb + 1];
    int64_t cw = c->st[21];
    int ok = (sw >= dl && cw >= dl);
    int acc = ok ? dl : 0;
    for (int i = 0; i < acc; i++) {
        fnv_b(&c->st[14], &c->st[15], bb_get(wire, pos + off + i));
    }
    int64_t ns = ((fl & 1) != 0) ? 2 : (c->streams[sb] == 0 ? 1 : c->streams[sb]);
    c->streams[sb] = ns;
    c->streams[sb + 1] = sw - acc;
    c->streams[sb + 4] += acc;
    c->st[1] += 1;
    c->st[2] += acc;
    c->st[21] = cw - acc;
    if (!ok) {
        c->st[11] += 1;
    }
}

static void handle_headers(H2Conn *c, const ByteBuf *wire, int pos, int plen, int64_t fl, int64_t sid) {
    int64_t slot = (sid - 1) / 2;
    if (sid <= 0 || slot >= MAX_STREAMS || sid > c->st[23]) {
        return;
    }
    int ho = ((fl & 32) != 0) ? 5 : 0;
    if (ho == 5 && plen >= 5) {
        apply_prio(c, sid, read_u32(wire, pos), bb_get(wire, pos + 4));
    }
    int blen = (plen >= ho) ? (plen - ho) : 0;
    ByteBuf blk;
    bb_init(&blk, blen > 0 ? blen : 16);
    copy_sl(&blk, wire, pos + ho, blen);
    c->streams[slot * ST_STRIDE] = ((fl & 1) != 0) ? 2 : 1;
    int eh = (fl & 4) != 0;
    c->st[3] += 1;
    c->st[24] = eh ? 0 : sid;
    c->hbuf.len = 0;
    if (!eh) {
        copy_sl(&c->hbuf, &blk, 0, blk.len);
    } else {
        decode_hp(c, &blk, sid);
    }
    bb_free(&blk);
}

static void handle_settings(H2Conn *c, const ByteBuf *wire, int pos, int plen, int64_t fl) {
    int n_ent = ((fl & 1) != 0) ? 0 : (plen / 6);
    c->st[13] += 1;
    int64_t cap = c->st[20];
    int64_t iwin = c->st[22];
    for (int k = 0; k < n_ent; k++) {
        int p = pos + k * 6;
        int64_t pid = (bb_get(wire, p) << 8) + bb_get(wire, p + 1);
        int64_t pv = read_u32(wire, p + 2);
        if (pid == 1 && pv <= HPACK_MAX) {
            cap = pv;
        }
        int64_t d = (pid == 4) ? (pv - iwin) : 0;
        if (pid == 4) {
            iwin = pv;
            if (d != 0) {
                for (int s = 0; s < MAX_STREAMS; s++) {
                    c->streams[s * ST_STRIDE + 1] += d;
                }
            }
        }
        st_fold(c->st, (pid * 65537) ^ pv);
    }
    int64_t dm = (c->st[19] > cap) ? cap : c->st[19];
    c->st[19] = dm;
    c->st[20] = cap;
    c->st[22] = iwin;
    dyn_evict(c, dm, 128);
}

static void dispatch(H2Conn *c, const ByteBuf *wire, int pos, int plen, int64_t ft, int64_t fl, int64_t sid) {
    c->st[0] += 1;
    st_fold(c->st, (ft << 24) + (fl << 16) + plen + sid);
    int64_t slot = (sid - 1) / 2;
    if (ft == 0) {
        handle_data(c, wire, pos, plen, fl, sid);
    } else if (ft == 1) {
        handle_headers(c, wire, pos, plen, fl, sid);
    } else if (ft == 9) {
        copy_sl(&c->hbuf, wire, pos, plen);
        int eh = (fl & 4) != 0;
        int64_t hs = c->st[24];
        c->st[4] += 1;
        c->st[24] = eh ? 0 : hs;
        if (eh && hs > 0) {
            ByteBuf nb;
            bb_init(&nb, c->hbuf.len > 0 ? c->hbuf.len : 16);
            copy_sl(&nb, &c->hbuf, 0, c->hbuf.len);
            c->hbuf.len = 0;
            decode_hp(c, &nb, hs);
            bb_free(&nb);
        } else if (eh) {
            c->hbuf.len = 0;
        }
    } else if (ft == 2 && plen >= 5) {
        apply_prio(c, sid, read_u32(wire, pos), bb_get(wire, pos + 4));
    } else if (ft == 8 && plen >= 4) {
        int64_t inc = read_u32(wire, pos) & LCG_MASK;
        if (sid == 0) {
            c->st[21] += inc;
        } else if (sid > 0 && slot < MAX_STREAMS) {
            c->streams[slot * ST_STRIDE + 1] += inc;
        }
        c->st[10] += 1;
        st_fold(c->st, inc);
    } else if (ft == 4) {
        handle_settings(c, wire, pos, plen, fl);
    } else if (ft == 3) {
        if (sid > 0 && slot < MAX_STREAMS) {
            c->streams[slot * ST_STRIDE] = 3;
        }
        c->st[12] += 1;
    } else {
        int64_t v = (plen >= 4) ? read_u32(wire, pos) : 0;
        int64_t lv = (ft == 7) ? (v & LCG_MASK) : v;
        if (ft == 7 && plen >= 8) {
            c->st[23] = lv;
        }
        c->st[13] += 1;
        st_fold(c->st, lv);
    }
}

static void run_scheduler(H2Conn *c) {
    int64_t cw = c->st[21];
    for (int tick = 0; tick < 16 && cw > 0; tick++) {
        int bs = -1;
        int64_t bsc = -1;
        for (int s = 0; s < MAX_STREAMS; s++) {
            int sb = s * ST_STRIDE;
            int64_t sw = c->streams[sb + 1];
            int64_t par = c->streams[sb + 2];
            int64_t pw = (par > 0 && (par - 1) / 2 < MAX_STREAMS) ? c->streams[((par - 1) / 2) * ST_STRIDE + 3] : 16;
            int ok = (c->streams[sb] == 1 || c->streams[sb] == 2) && sw > 0;
            int64_t sc = ok ? (c->streams[sb + 3] * 256 / (pw + 16) + (sw >> 8)) : -1;
            if (sc > bsc) {
                bs = s;
                bsc = sc;
            }
        }
        int64_t g0 = (bs >= 0) ? c->streams[bs * ST_STRIDE + 1] : 0;
        int64_t gr = (g0 < cw && g0 < 1024) ? g0 : (cw < 1024 ? cw : 1024);
        if (gr > 0) {
            int sb = bs * ST_STRIDE;
            c->streams[sb + 1] -= gr;
            c->streams[sb + 4] += gr;
            cw -= gr;
            st_fold(c->st, ((int64_t)bs << 16) + gr + bsc);
        }
    }
    st_fold(c->st, cw);
    st_fold(c->st, c->st[18]);
}

static void run_session(int sess, int64_t *tot) {
    ByteBuf wire;
    bb_init(&wire, 16384);
    gen_wire(&wire, sess);
    H2Conn c;
    memset(&c, 0, sizeof(c));
    bb_init(&c.hbuf, 256);
    c.st[14] = tot[14];
    c.st[15] = tot[15];
    c.st[19] = HPACK_MAX;
    c.st[20] = HPACK_MAX;
    c.st[21] = INIT_WIN;
    c.st[22] = INIT_WIN;
    c.st[23] = LCG_MASK;
    for (int s = 0; s < MAX_STREAMS; s++) {
        c.streams[s * ST_STRIDE + 1] = INIT_WIN;
        c.streams[s * ST_STRIDE + 3] = 16;
    }
    int p = 0;
    while (p + 9 <= wire.len) {
        int plen = (int)((bb_get(&wire, p) << 16) + (bb_get(&wire, p + 1) << 8) + bb_get(&wire, p + 2));
        if (p + 9 + plen > wire.len) {
            break;
        }
        int64_t ft = bb_get(&wire, p + 3);
        int64_t fl = bb_get(&wire, p + 4);
        int64_t sid = read_u32(&wire, p + 5) & LCG_MASK;
        dispatch(&c, &wire, p + 9, plen, ft, fl, sid);
        p += 9 + plen;
    }
    run_scheduler(&c);
    for (int i = 0; i < 14; i++) {
        tot[i] += c.st[i];
    }
    tot[14] = c.st[14];
    tot[15] = c.st[15];
    bb_free(&c.hbuf);
    bb_free(&wire);
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t sessions = scale * SESS_PER_SCALE;
    int64_t tot[16];
    memset(tot, 0, sizeof(tot));
    tot[14] = FNV_HI;
    tot[15] = FNV_LO;
    for (int s = 0; s < (int)sessions; s++) {
        run_session(s, tot);
    }
    printf(
        "http2_hpack_mux scale=%" PRId64 " sessions=%" PRId64 " max_streams=%d hpack_max=%d\n"
        "frames total=%" PRId64 " data=%" PRId64 " data_bytes=%" PRId64 " headers=%" PRId64
        " cont=%" PRId64 "\n"
        "hpack fields=%" PRId64 " dyn_inserts=%" PRId64 " dyn_evicts=%" PRId64 " prio_upd=%" PRId64
        " prio_rep=%" PRId64 "\n"
        "mux win_upd=%" PRId64 " flow_stalls=%" PRId64 " rst=%" PRId64 " ctrl=%" PRId64
        " fnv64=%08" PRIx64 "%08" PRIx64 "\n",
        scale, sessions, MAX_STREAMS, HPACK_MAX, tot[0], tot[1], tot[2], tot[3], tot[4], tot[5], tot[6],
        tot[7], tot[8], tot[9], tot[10], tot[11], tot[12], tot[13], (uint64_t)tot[14], (uint64_t)tot[15]);
    return 0;
}
