/*
 * CleverNet HTTP/2 Binary Frame Codec + HPACK Static/Dynamic Table + 64-Stream Multiplexer (C99).
 *
 * Exercises high-throughput RFC 7540 HTTP/2 binary frame serialization/parsing (9-byte wire
 * header + payload), RFC 7541 HPACK static/dynamic header table compression/decompression with
 * prefix-integer varints, 7-bit packed Huffman-mode string literals, FIFO size-bounded eviction,
 * dynamic table size updates, HEADERS+CONTINUATION fragmentation/reassembly, and a CleverNet
 * 64-stream weighted-deficit priority & flow-control multiplexer (~8,192 frames per scale unit).
 *
 * Bit-exact parity with Pure Zed (`net_clevernet_http2_hpack_mux.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_STREAMS 64
#define FRAMES_PER_SCALE 8192
#define INIT_WIN 65535
#define WIN_REFILL_THRESH 24576
#define WIN_REFILL_INC 32768
#define STATIC_COUNT 61
#define DYN_CAP 128
#define DYN_MASK 127
#define DYN_MAX_INIT 4096
#define ENTRY_OVERHEAD 32
#define SLOT_NAME_MAX 16
#define SLOT_VAL_MAX 32
#define SLOT_STRIDE 48
#define HDR_FRAG_LIMIT 36
#define MAX_WIRE 256
#define MAX_HDR_BLOCK 192
#define MAX_HDRS_PER_REQ 5

#define FT_DATA 0
#define FT_HEADERS 1
#define FT_PRIORITY 2
#define FT_RST_STREAM 3
#define FT_SETTINGS 4
#define FT_PING 6
#define FT_WINDOW_UPDATE 8
#define FT_CONTINUATION 9

#define FL_END_STREAM 1
#define FL_ACK 1
#define FL_END_HEADERS 4
#define FL_PRIORITY 32

#define ST_IDLE 0
#define ST_OPEN 1
#define ST_CLOSED 2

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t nlen;
    int64_t vlen;
    uint8_t name[SLOT_NAME_MAX];
    uint8_t val[SLOT_VAL_MAX];
} HeaderField;

typedef struct {
    int64_t head;
    int64_t count;
    int64_t size_bytes;
    int64_t max_bytes;
    int64_t evictions;
    int64_t nlen[DYN_CAP];
    int64_t vlen[DYN_CAP];
    uint8_t data[DYN_CAP * SLOT_STRIDE];
} HpackTable;

typedef struct {
    int64_t plen;
    int64_t ftype;
    int64_t flags;
    int64_t sid;
    int64_t ok;
} ParsedFrame;

typedef struct {
    int64_t state[N_STREAMS];
    int64_t send_win[N_STREAMS];
    int64_t recv_win[N_STREAMS];
    int64_t weight[N_STREAMS];
    int64_t dep[N_STREAMS];
    int64_t deficit[N_STREAMS];
    int64_t pending[N_STREAMS];
    int64_t sent[N_STREAMS];
    int64_t conn_send_win;
    int64_t conn_recv_win;
} MuxState;

static const char *STATIC_NAMES[16] = {
    ":method",
    ":path",
    ":scheme",
    ":authority",
    ":status",
    "accept",
    "accept-encoding",
    "authorization",
    "cache-control",
    "content-type",
    "cookie",
    "etag",
    "host",
    "user-agent",
    "x-cnet-route",
    "x-cnet-trace"
};

static const char *STATIC_VALS[16] = {
    "GET",
    "POST",
    "/",
    "/api/v2/mux",
    "https",
    "200",
    "204",
    "gzip, br",
    "no-cache",
    "application/bin",
    "edge-us-west",
    "clevernet/2.4",
    "cnet-edge-01",
    "keep-alive",
    "route-alpha",
    "trace-0000"
};

static const uint8_t HEX_CHARS[16] = {
    '0', '1', '2', '3', '4', '5', '6', '7',
    '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'
};

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(c - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t scale = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            scale = parse_pos_int(argv[i], 1);
            break;
        }
    }
    return scale < 1 ? 1 : scale;
}

static HeaderField static_entry(int64_t idx1) {
    HeaderField hf;
    int64_t k = idx1 - 1;
    int64_t ni = k & 15;
    int64_t vi = (k + (k >> 4) * 3) & 15;
    const char *ns = STATIC_NAMES[ni];
    const char *vs = STATIC_VALS[vi];
    size_t nl = strlen(ns);
    size_t vl = strlen(vs);
    if (nl > SLOT_NAME_MAX) {
        nl = SLOT_NAME_MAX;
    }
    if (vl > SLOT_VAL_MAX) {
        vl = SLOT_VAL_MAX;
    }
    hf.nlen = (int64_t)nl;
    hf.vlen = (int64_t)vl;
    memset(hf.name, 0, SLOT_NAME_MAX);
    memset(hf.val, 0, SLOT_VAL_MAX);
    memcpy(hf.name, ns, nl);
    memcpy(hf.val, vs, vl);
    return hf;
}

static int64_t bytes_eq(const uint8_t *a, int64_t alen, const uint8_t *b, int64_t blen) {
    if (alen != blen) {
        return 0;
    }
    for (int64_t i = 0; i < alen; ++i) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static void hpack_init(HpackTable *t) {
    memset(t, 0, sizeof(*t));
    t->max_bytes = DYN_MAX_INIT;
}

static void hpack_evict_to(HpackTable *t, int64_t target) {
    while (t->count > 0 && t->size_bytes > target) {
        int64_t oldest = (t->head + t->count - 1) & DYN_MASK;
        int64_t esz = t->nlen[oldest] + t->vlen[oldest] + ENTRY_OVERHEAD;
        t->size_bytes -= esz;
        t->count -= 1;
        t->evictions += 1;
    }
}

static void hpack_set_max(HpackTable *t, int64_t new_max) {
    t->max_bytes = new_max;
    hpack_evict_to(t, new_max);
}

static void hpack_insert(HpackTable *t, const HeaderField *hf) {
    int64_t esz = hf->nlen + hf->vlen + ENTRY_OVERHEAD;
    if (esz > t->max_bytes) {
        hpack_evict_to(t, 0);
        return;
    }
    hpack_evict_to(t, t->max_bytes - esz);
    if (t->count == DYN_CAP) {
        int64_t oldest = (t->head + t->count - 1) & DYN_MASK;
        t->size_bytes -= (t->nlen[oldest] + t->vlen[oldest] + ENTRY_OVERHEAD);
        t->count -= 1;
        t->evictions += 1;
    }
    int64_t nh = (t->head - 1) & DYN_MASK;
    t->head = nh;
    t->nlen[nh] = hf->nlen;
    t->vlen[nh] = hf->vlen;
    uint8_t *slot = &t->data[nh * SLOT_STRIDE];
    memset(slot, 0, SLOT_STRIDE);
    memcpy(slot, hf->name, (size_t)hf->nlen);
    memcpy(slot + SLOT_NAME_MAX, hf->val, (size_t)hf->vlen);
    t->size_bytes += esz;
    t->count += 1;
}

static HeaderField hpack_get(const HpackTable *t, int64_t idx1) {
    if (idx1 >= 1 && idx1 <= STATIC_COUNT) {
        return static_entry(idx1);
    }
    int64_t di = idx1 - STATIC_COUNT - 1;
    HeaderField hf;
    memset(&hf, 0, sizeof(hf));
    if (di >= 0 && di < t->count) {
        int64_t slot_idx = (t->head + di) & DYN_MASK;
        hf.nlen = t->nlen[slot_idx];
        hf.vlen = t->vlen[slot_idx];
        const uint8_t *slot = &t->data[slot_idx * SLOT_STRIDE];
        memcpy(hf.name, slot, (size_t)hf.nlen);
        memcpy(hf.val, slot + SLOT_NAME_MAX, (size_t)hf.vlen);
    }
    return hf;
}

static void hpack_find(const HpackTable *t, const HeaderField *hf, int64_t *exact_idx, int64_t *name_idx) {
    *exact_idx = 0;
    *name_idx = 0;
    for (int64_t i = 1; i <= STATIC_COUNT; ++i) {
        HeaderField se = static_entry(i);
        if (bytes_eq(se.name, se.nlen, hf->name, hf->nlen)) {
            if (*name_idx == 0) {
                *name_idx = i;
            }
            if (bytes_eq(se.val, se.vlen, hf->val, hf->vlen)) {
                *exact_idx = i;
                return;
            }
        }
    }
    for (int64_t d = 0; d < t->count; ++d) {
        int64_t slot_idx = (t->head + d) & DYN_MASK;
        const uint8_t *slot = &t->data[slot_idx * SLOT_STRIDE];
        if (bytes_eq(slot, t->nlen[slot_idx], hf->name, hf->nlen)) {
            int64_t idx1 = STATIC_COUNT + 1 + d;
            if (*name_idx == 0) {
                *name_idx = idx1;
            }
            if (bytes_eq(slot + SLOT_NAME_MAX, t->vlen[slot_idx], hf->val, hf->vlen)) {
                *exact_idx = idx1;
                return;
            }
        }
    }
}

static int64_t enc_prefix_int(uint8_t *buf, int64_t pos, int64_t mask_hi, int64_t pbits, int64_t val) {
    int64_t max_p = (1LL << pbits) - 1;
    if (val < max_p) {
        buf[pos++] = (uint8_t)(mask_hi | val);
        return pos;
    }
    buf[pos++] = (uint8_t)(mask_hi | max_p);
    int64_t rem = val - max_p;
    while (rem >= 128) {
        buf[pos++] = (uint8_t)((rem & 127) | 128);
        rem >>= 7;
    }
    buf[pos++] = (uint8_t)(rem & 127);
    return pos;
}

static int64_t dec_prefix_int(const uint8_t *buf, int64_t len, int64_t *pos, int64_t pbits) {
    if (*pos >= len) {
        return 0;
    }
    int64_t max_p = (1LL << pbits) - 1;
    int64_t val = (int64_t)(buf[*pos] & max_p);
    *pos += 1;
    if (val < max_p) {
        return val;
    }
    int64_t shift = 0;
    while (*pos < len) {
        int64_t b = (int64_t)buf[*pos];
        *pos += 1;
        val += (b & 127) << shift;
        if ((b & 128) == 0) {
            break;
        }
        shift += 7;
    }
    return val;
}

static int64_t enc_str_field(uint8_t *buf, int64_t pos, const uint8_t *src, int64_t slen, int64_t use_pack) {
    if (!use_pack || slen == 0) {
        pos = enc_prefix_int(buf, pos, 0, 7, slen);
        for (int64_t i = 0; i < slen; ++i) {
            buf[pos++] = src[i];
        }
        return pos;
    }
    uint8_t tmp[64];
    int64_t tlen = 0;
    uint64_t acc = 0;
    int64_t bits = 0;
    for (int64_t i = 0; i < slen; ++i) {
        uint64_t sym = (uint64_t)(src[i] & 127);
        acc = (acc << 7) | sym;
        bits += 7;
        while (bits >= 8) {
            bits -= 8;
            tmp[tlen++] = (uint8_t)((acc >> bits) & 255U);
        }
    }
    if (bits > 0) {
        int64_t pad = 8 - bits;
        uint64_t last = ((acc << pad) | ((1ULL << pad) - 1ULL)) & 255U;
        tmp[tlen++] = (uint8_t)last;
    }
    pos = enc_prefix_int(buf, pos, 128, 7, tlen);
    for (int64_t i = 0; i < tlen; ++i) {
        buf[pos++] = tmp[i];
    }
    return pos;
}

static int64_t dec_str_field(const uint8_t *buf, int64_t len, int64_t *pos, uint8_t *dst, int64_t max_dst) {
    if (*pos >= len) {
        return 0;
    }
    int64_t packed = (buf[*pos] & 128) != 0 ? 1 : 0;
    int64_t slen = dec_prefix_int(buf, len, pos, 7);
    if (!packed) {
        int64_t out = 0;
        for (int64_t i = 0; i < slen && *pos < len; ++i) {
            uint8_t b = buf[*pos];
            *pos += 1;
            if (out < max_dst) {
                dst[out++] = b;
            }
        }
        return out;
    }
    int64_t out = 0;
    uint64_t acc = 0;
    int64_t bits = 0;
    for (int64_t i = 0; i < slen && *pos < len; ++i) {
        acc = (acc << 8) | (uint64_t)buf[*pos];
        *pos += 1;
        bits += 8;
        while (bits >= 7) {
            bits -= 7;
            int64_t sym = (int64_t)((acc >> bits) & 127U);
            if (sym == 127) {
                bits = 0;
                break;
            }
            if (out < max_dst) {
                dst[out++] = (uint8_t)sym;
            }
        }
    }
    return out;
}

static int64_t hpack_encode_block(
    HpackTable *enc,
    const HeaderField *hdrs,
    int64_t nhdrs,
    int64_t size_upd,
    uint8_t *out
) {
    int64_t pos = 0;
    if (size_upd >= 0) {
        hpack_set_max(enc, size_upd);
        pos = enc_prefix_int(out, pos, 32, 5, size_upd);
    }
    for (int64_t i = 0; i < nhdrs; ++i) {
        int64_t eidx = 0;
        int64_t nidx = 0;
        hpack_find(enc, &hdrs[i], &eidx, &nidx);
        if (eidx > 0) {
            pos = enc_prefix_int(out, pos, 128, 7, eidx);
        } else {
            int64_t no_index = (i == nhdrs - 1) ? 1 : 0;
            int64_t use_pack = ((i & 1) == 0) ? 1 : 0;
            if (no_index) {
                pos = enc_prefix_int(out, pos, 0, 4, nidx);
                if (nidx == 0) {
                    pos = enc_str_field(out, pos, hdrs[i].name, hdrs[i].nlen, use_pack);
                }
                pos = enc_str_field(out, pos, hdrs[i].val, hdrs[i].vlen, use_pack);
            } else {
                pos = enc_prefix_int(out, pos, 64, 6, nidx);
                if (nidx == 0) {
                    pos = enc_str_field(out, pos, hdrs[i].name, hdrs[i].nlen, use_pack);
                }
                pos = enc_str_field(out, pos, hdrs[i].val, hdrs[i].vlen, use_pack);
                hpack_insert(enc, &hdrs[i]);
            }
        }
    }
    return pos;
}

static int64_t hpack_decode_block(
    HpackTable *dec,
    const uint8_t *buf,
    int64_t blen,
    HeaderField *out_hdrs,
    int64_t max_hdrs
) {
    int64_t pos = 0;
    int64_t cnt = 0;
    while (pos < blen) {
        uint8_t b0 = buf[pos];
        if ((b0 & 128) != 0) {
            int64_t idx = dec_prefix_int(buf, blen, &pos, 7);
            if (cnt < max_hdrs) {
                out_hdrs[cnt++] = hpack_get(dec, idx);
            }
        } else if ((b0 & 64) != 0) {
            int64_t nidx = dec_prefix_int(buf, blen, &pos, 6);
            HeaderField hf;
            memset(&hf, 0, sizeof(hf));
            if (nidx > 0) {
                HeaderField base = hpack_get(dec, nidx);
                hf.nlen = base.nlen;
                memcpy(hf.name, base.name, (size_t)base.nlen);
            } else {
                hf.nlen = dec_str_field(buf, blen, &pos, hf.name, SLOT_NAME_MAX);
            }
            hf.vlen = dec_str_field(buf, blen, &pos, hf.val, SLOT_VAL_MAX);
            hpack_insert(dec, &hf);
            if (cnt < max_hdrs) {
                out_hdrs[cnt++] = hf;
            }
        } else if ((b0 & 32) != 0) {
            int64_t nmax = dec_prefix_int(buf, blen, &pos, 5);
            hpack_set_max(dec, nmax);
        } else {
            int64_t nidx = dec_prefix_int(buf, blen, &pos, 4);
            HeaderField hf;
            memset(&hf, 0, sizeof(hf));
            if (nidx > 0) {
                HeaderField base = hpack_get(dec, nidx);
                hf.nlen = base.nlen;
                memcpy(hf.name, base.name, (size_t)base.nlen);
            } else {
                hf.nlen = dec_str_field(buf, blen, &pos, hf.name, SLOT_NAME_MAX);
            }
            hf.vlen = dec_str_field(buf, blen, &pos, hf.val, SLOT_VAL_MAX);
            if (cnt < max_hdrs) {
                out_hdrs[cnt++] = hf;
            }
        }
    }
    return cnt;
}

static int64_t serialize_frame(
    int64_t ftype,
    int64_t flags,
    int64_t sid,
    const uint8_t *payload,
    int64_t plen,
    uint8_t *wire
) {
    wire[0] = (uint8_t)((plen >> 16) & 255);
    wire[1] = (uint8_t)((plen >> 8) & 255);
    wire[2] = (uint8_t)(plen & 255);
    wire[3] = (uint8_t)(ftype & 255);
    wire[4] = (uint8_t)(flags & 255);
    int64_t s31 = sid & 2147483647LL;
    wire[5] = (uint8_t)((s31 >> 24) & 127);
    wire[6] = (uint8_t)((s31 >> 16) & 255);
    wire[7] = (uint8_t)((s31 >> 8) & 255);
    wire[8] = (uint8_t)(s31 & 255);
    for (int64_t i = 0; i < plen; ++i) {
        wire[9 + i] = payload[i];
    }
    return 9 + plen;
}

static ParsedFrame parse_frame(const uint8_t *wire, int64_t wlen) {
    ParsedFrame pf;
    pf.plen = 0;
    pf.ftype = 0;
    pf.flags = 0;
    pf.sid = 0;
    pf.ok = 0;
    if (wlen < 9) {
        return pf;
    }
    pf.plen = ((int64_t)wire[0] << 16) | ((int64_t)wire[1] << 8) | (int64_t)wire[2];
    pf.ftype = (int64_t)wire[3];
    pf.flags = (int64_t)wire[4];
    pf.sid = (((int64_t)(wire[5] & 127)) << 24) | ((int64_t)wire[6] << 16) |
             ((int64_t)wire[7] << 8) | (int64_t)wire[8];
    int64_t ok = (wlen == 9 + pf.plen) ? 1 : 0;
    if (pf.ftype == FT_WINDOW_UPDATE && pf.plen != 4) {
        ok = 0;
    }
    if (pf.ftype == FT_PRIORITY && (pf.plen != 5 || pf.sid == 0)) {
        ok = 0;
    }
    if (pf.ftype == FT_PING && (pf.plen != 8 || pf.sid != 0)) {
        ok = 0;
    }
    if (pf.ftype == FT_SETTINGS && ((pf.plen % 6) != 0 || pf.sid != 0)) {
        ok = 0;
    }
    if (pf.ftype == FT_RST_STREAM && (pf.plen != 4 || pf.sid == 0)) {
        ok = 0;
    }
    pf.ok = ok;
    return pf;
}

static Hash64 hash_wire(Hash64 h, const uint8_t *wire, int64_t wlen) {
    int64_t acc = 0;
    for (int64_t i = 0; i < wlen; ++i) {
        acc = ((acc << 8) | (int64_t)wire[i]) & 4294967295LL;
        if ((i & 3) == 3 || i == wlen - 1) {
            h = fnv_step(h, acc);
            acc = 0;
        }
    }
    return h;
}

static int64_t make_req_headers(int64_t slot, int64_t seq, int64_t rng, HeaderField *hdrs) {
    int64_t r1 = lcg_next(rng);
    int64_t r2 = lcg_next(r1);
    int64_t r3 = lcg_next(r2);
    hdrs[0] = static_entry(1 + (r1 & 1));
    hdrs[1] = static_entry(3 + (r2 & 1));
    HeaderField h2 = static_entry(15);
    h2.vlen = 14;
    h2.val[0] = '/';
    h2.val[1] = 's';
    h2.val[2] = HEX_CHARS[(slot >> 4) & 15];
    h2.val[3] = HEX_CHARS[slot & 15];
    h2.val[4] = '/';
    h2.val[5] = 'r';
    h2.val[6] = HEX_CHARS[(seq >> 8) & 15];
    h2.val[7] = HEX_CHARS[(seq >> 4) & 15];
    h2.val[8] = HEX_CHARS[seq & 15];
    h2.val[9] = '/';
    h2.val[10] = 'k';
    h2.val[11] = HEX_CHARS[(r3 >> 8) & 15];
    h2.val[12] = HEX_CHARS[(r3 >> 4) & 15];
    h2.val[13] = HEX_CHARS[r3 & 15];
    hdrs[2] = h2;

    HeaderField h3 = static_entry(12);
    h3.vlen = 10;
    h3.val[0] = 'e';
    h3.val[1] = '-';
    for (int64_t j = 0; j < 8; ++j) {
        h3.val[2 + j] = HEX_CHARS[((r2 + j * 13 + (seq & 3)) >> (j & 3)) & 15];
    }
    hdrs[3] = h3;

    HeaderField h4 = static_entry(16);
    h4.vlen = 12;
    h4.val[0] = 't';
    h4.val[1] = 'r';
    h4.val[2] = '-';
    for (int64_t j = 0; j < 9; ++j) {
        h4.val[3 + j] = HEX_CHARS[((r3 + j * 17 + seq) >> (j & 3)) & 15];
    }
    hdrs[4] = h4;
    return r3;
}

static int64_t verify_hdrs(const HeaderField *a, int64_t na, const HeaderField *b, int64_t nb) {
    if (na != nb) {
        return 0;
    }
    for (int64_t i = 0; i < na; ++i) {
        if (!bytes_eq(a[i].name, a[i].nlen, b[i].name, b[i].nlen)) {
            return 0;
        }
        if (!bytes_eq(a[i].val, a[i].vlen, b[i].val, b[i].vlen)) {
            return 0;
        }
    }
    return 1;
}

static void mux_init(MuxState *mx) {
    mx->conn_send_win = INIT_WIN;
    mx->conn_recv_win = INIT_WIN;
    for (int64_t s = 0; s < N_STREAMS; ++s) {
        mx->state[s] = ST_IDLE;
        mx->send_win[s] = INIT_WIN;
        mx->recv_win[s] = INIT_WIN;
        mx->weight[s] = s < 4 ? (256 - s * 48) : (16 + ((s * 37) % 241));
        mx->dep[s] = s < 4 ? -1 : ((s - 4) & 15);
        mx->deficit[s] = mx->weight[s];
        mx->pending[s] = 0;
        mx->sent[s] = 0;
    }
}

static int64_t pick_priority_stream(const MuxState *mx, int64_t *stalls) {
    int64_t best = -1;
    int64_t best_score = -1000000000LL;
    for (int64_t s = 0; s < N_STREAMS; ++s) {
        if (mx->state[s] == ST_OPEN && mx->pending[s] > 0) {
            if (mx->send_win[s] <= 0 || mx->conn_send_win <= 0) {
                *stalls += 1;
            } else {
                int64_t p = mx->dep[s];
                int64_t pw = (p >= 0 && p < N_STREAMS) ? (mx->weight[p] >> 2) : 64;
                int64_t score = mx->deficit[s] + mx->weight[s] + pw;
                if (score > best_score) {
                    best_score = score;
                    best = s;
                }
            }
        }
    }
    return best;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t total_frames = scale * FRAMES_PER_SCALE;

    HpackTable enc;
    HpackTable dec;
    MuxState mx;
    hpack_init(&enc);
    hpack_init(&dec);
    mux_init(&mx);

    int64_t rng = 987654321LL;
    int64_t emitted = 0;
    int64_t data_frames = 0;
    int64_t headers_frames = 0;
    int64_t cont_frames = 0;
    int64_t win_updates = 0;
    int64_t prio_frames = 0;
    int64_t ctrl_frames = 0;
    int64_t wire_bytes = 0;
    int64_t raw_hdr_bytes = 0;
    int64_t hpack_bytes = 0;
    int64_t flow_stalls = 0;
    int64_t verify_ok = 0;
    int64_t next_open = 0;
    Hash64 h = fnv_init();

    uint8_t wire[MAX_WIRE];
    uint8_t pay[MAX_HDR_BLOCK];
    uint8_t hblk[MAX_HDR_BLOCK];
    HeaderField req_hdrs[MAX_HDRS_PER_REQ];
    HeaderField dec_hdrs[MAX_HDRS_PER_REQ];

    while (emitted < total_frames) {
        rng = lcg_next(rng);
        int64_t rem = total_frames - emitted;

        /* 1. Connection-level WINDOW_UPDATE if low */
        if (mx.conn_send_win < WIN_REFILL_THRESH) {
            int64_t inc = WIN_REFILL_INC;
            pay[0] = (uint8_t)((inc >> 24) & 127);
            pay[1] = (uint8_t)((inc >> 16) & 255);
            pay[2] = (uint8_t)((inc >> 8) & 255);
            pay[3] = (uint8_t)(inc & 255);
            int64_t wl = serialize_frame(FT_WINDOW_UPDATE, 0, 0, pay, 4, wire);
            ParsedFrame pf = parse_frame(wire, wl);
            int64_t rx_inc = (((int64_t)(wire[9] & 127)) << 24) | ((int64_t)wire[10] << 16) |
                             ((int64_t)wire[11] << 8) | (int64_t)wire[12];
            mx.conn_send_win += rx_inc;
            mx.conn_recv_win += rx_inc;
            h = hash_wire(h, wire, wl);
            wire_bytes += wl;
            win_updates += 1;
            verify_ok += (pf.ok && rx_inc == inc) ? 1 : 0;
            emitted += 1;
            continue;
        }

        /* 2. Periodic SETTINGS / PING control frame */
        if ((emitted & 255) == 0) {
            int64_t new_tbl = ((emitted >> 8) & 1) == 0 ? 4096 : 2048;
            pay[0] = 0;
            pay[1] = 1;
            pay[2] = (uint8_t)((new_tbl >> 24) & 255);
            pay[3] = (uint8_t)((new_tbl >> 16) & 255);
            pay[4] = (uint8_t)((new_tbl >> 8) & 255);
            pay[5] = (uint8_t)(new_tbl & 255);
            int64_t wl = serialize_frame(FT_SETTINGS, 0, 0, pay, 6, wire);
            ParsedFrame pf = parse_frame(wire, wl);
            h = hash_wire(h, wire, wl);
            wire_bytes += wl;
            ctrl_frames += 1;
            verify_ok += pf.ok;
            emitted += 1;
            continue;
        }
        if ((emitted & 255) == 128) {
            for (int64_t j = 0; j < 8; ++j) {
                pay[j] = (uint8_t)((rng + j * 29 + emitted) & 255);
            }
            int64_t wl = serialize_frame(FT_PING, FL_ACK, 0, pay, 8, wire);
            ParsedFrame pf = parse_frame(wire, wl);
            h = hash_wire(h, wire, wl);
            wire_bytes += wl;
            ctrl_frames += 1;
            verify_ok += pf.ok;
            emitted += 1;
            continue;
        }

        /* 3. Open an idle/closed stream with HEADERS (+ optional CONTINUATION) */
        int64_t slot = next_open & 63;
        if (mx.state[slot] != ST_OPEN) {
            next_open += 1;
            int64_t sid = slot * 2 + 1;
            rng = make_req_headers(slot, emitted, rng, req_hdrs);
            for (int64_t j = 0; j < MAX_HDRS_PER_REQ; ++j) {
                raw_hdr_bytes += req_hdrs[j].nlen + req_hdrs[j].vlen;
            }
            int64_t sz_upd = (emitted % 512) < 64 ? (((emitted >> 8) & 1) == 0 ? 4096 : 2048) : -1;
            int64_t hlen = hpack_encode_block(&enc, req_hdrs, MAX_HDRS_PER_REQ, sz_upd, hblk);
            hpack_bytes += hlen;

            if (hlen > HDR_FRAG_LIMIT && rem >= 2) {
                int64_t w1 = serialize_frame(FT_HEADERS, 0, sid, hblk, HDR_FRAG_LIMIT, wire);
                ParsedFrame pf1 = parse_frame(wire, w1);
                h = hash_wire(h, wire, w1);
                wire_bytes += w1;
                headers_frames += 1;

                int64_t c_len = hlen - HDR_FRAG_LIMIT;
                uint8_t reasm[MAX_HDR_BLOCK];
                memcpy(reasm, wire + 9, (size_t)HDR_FRAG_LIMIT);

                int64_t w2 = serialize_frame(FT_CONTINUATION, FL_END_HEADERS, sid, hblk + HDR_FRAG_LIMIT, c_len, wire);
                ParsedFrame pf2 = parse_frame(wire, w2);
                h = hash_wire(h, wire, w2);
                wire_bytes += w2;
                cont_frames += 1;
                memcpy(reasm + HDR_FRAG_LIMIT, wire + 9, (size_t)c_len);

                int64_t dn = hpack_decode_block(&dec, reasm, hlen, dec_hdrs, MAX_HDRS_PER_REQ);
                int64_t h_ok = verify_hdrs(req_hdrs, MAX_HDRS_PER_REQ, dec_hdrs, dn);
                verify_ok += (pf1.ok && h_ok) ? 1 : 0;
                verify_ok += (pf2.ok && h_ok) ? 1 : 0;
                emitted += 2;
            } else {
                int64_t w1 = serialize_frame(FT_HEADERS, FL_END_HEADERS, sid, hblk, hlen, wire);
                ParsedFrame pf1 = parse_frame(wire, w1);
                h = hash_wire(h, wire, w1);
                wire_bytes += w1;
                headers_frames += 1;
                int64_t dn = hpack_decode_block(&dec, wire + 9, pf1.plen, dec_hdrs, MAX_HDRS_PER_REQ);
                int64_t h_ok = verify_hdrs(req_hdrs, MAX_HDRS_PER_REQ, dec_hdrs, dn);
                verify_ok += (pf1.ok && h_ok) ? 1 : 0;
                emitted += 1;
            }
            mx.state[slot] = ST_OPEN;
            mx.pending[slot] = 256 + (rng & 1023);
            mx.deficit[slot] += mx.weight[slot];
            continue;
        }

        /* 4. Periodic PRIORITY update frame */
        if ((emitted & 31) == 7) {
            int64_t ps = (rng & 63);
            int64_t psid = ps * 2 + 1;
            int64_t new_dep = (ps < 4) ? 0 : (((rng >> 6) & 15) * 2 + 1);
            int64_t new_w = 16 + ((rng >> 10) % 241);
            pay[0] = (uint8_t)((new_dep >> 24) & 127);
            pay[1] = (uint8_t)((new_dep >> 16) & 255);
            pay[2] = (uint8_t)((new_dep >> 8) & 255);
            pay[3] = (uint8_t)(new_dep & 255);
            pay[4] = (uint8_t)((new_w - 1) & 255);
            int64_t wl = serialize_frame(FT_PRIORITY, 0, psid, pay, 5, wire);
            ParsedFrame pf = parse_frame(wire, wl);
            mx.weight[ps] = ((int64_t)wire[13]) + 1;
            mx.dep[ps] = ps < 4 ? -1 : ((rng >> 6) & 15);
            h = hash_wire(h, wire, wl);
            wire_bytes += wl;
            prio_frames += 1;
            verify_ok += pf.ok;
            emitted += 1;
            continue;
        }

        /* 5. Pick highest-priority runnable stream for DATA or stream WINDOW_UPDATE */
        int64_t best = pick_priority_stream(&mx, &flow_stalls);
        if (best < 0) {
            int64_t ws = rng & 63;
            int64_t wsid = ws * 2 + 1;
            int64_t inc = WIN_REFILL_INC;
            pay[0] = (uint8_t)((inc >> 24) & 127);
            pay[1] = (uint8_t)((inc >> 16) & 255);
            pay[2] = (uint8_t)((inc >> 8) & 255);
            pay[3] = (uint8_t)(inc & 255);
            int64_t wl = serialize_frame(FT_WINDOW_UPDATE, 0, wsid, pay, 4, wire);
            ParsedFrame pf = parse_frame(wire, wl);
            mx.send_win[ws] += inc;
            mx.recv_win[ws] += inc;
            h = hash_wire(h, wire, wl);
            wire_bytes += wl;
            win_updates += 1;
            verify_ok += pf.ok;
            emitted += 1;
            continue;
        }

        if (mx.send_win[best] < WIN_REFILL_THRESH) {
            int64_t bsid = best * 2 + 1;
            int64_t inc = WIN_REFILL_INC;
            pay[0] = (uint8_t)((inc >> 24) & 127);
            pay[1] = (uint8_t)((inc >> 16) & 255);
            pay[2] = (uint8_t)((inc >> 8) & 255);
            pay[3] = (uint8_t)(inc & 255);
            int64_t wl = serialize_frame(FT_WINDOW_UPDATE, 0, bsid, pay, 4, wire);
            ParsedFrame pf = parse_frame(wire, wl);
            mx.send_win[best] += inc;
            mx.recv_win[best] += inc;
            h = hash_wire(h, wire, wl);
            wire_bytes += wl;
            win_updates += 1;
            verify_ok += pf.ok;
            emitted += 1;
            continue;
        }

        int64_t bsid = best * 2 + 1;
        int64_t chunk = mx.pending[best];
        if (chunk > 128) {
            chunk = 128;
        }
        if (chunk > mx.send_win[best]) {
            chunk = mx.send_win[best];
        }
        if (chunk > mx.conn_send_win) {
            chunk = mx.conn_send_win;
        }
        for (int64_t j = 0; j < chunk; ++j) {
            pay[j] = (uint8_t)((rng + best * 31 + j * 17 + emitted) & 255);
        }
        int64_t dflags = (chunk == mx.pending[best]) ? FL_END_STREAM : 0;
        int64_t wl = serialize_frame(FT_DATA, dflags, bsid, pay, chunk, wire);
        ParsedFrame pf = parse_frame(wire, wl);
        mx.pending[best] -= chunk;
        mx.sent[best] += chunk;
        mx.send_win[best] -= chunk;
        mx.recv_win[best] -= chunk;
        mx.conn_send_win -= chunk;
        mx.conn_recv_win -= chunk;
        mx.deficit[best] -= chunk;
        if (mx.pending[best] == 0) {
            mx.state[best] = ST_CLOSED;
        }
        h = hash_wire(h, wire, wl);
        wire_bytes += wl;
        data_frames += 1;
        verify_ok += (pf.ok && pf.plen == chunk) ? 1 : 0;
        emitted += 1;
    }

    for (int64_t s = 0; s < N_STREAMS; ++s) {
        h = fnv_step(h, mx.sent[s]);
        h = fnv_step(h, mx.send_win[s]);
        h = fnv_step(h, mx.weight[s]);
    }
    h = fnv_step(h, enc.size_bytes);
    h = fnv_step(h, dec.size_bytes);
    h = fnv_step(h, enc.evictions);

    printf(
        "net_clevernet_http2_hpack_mux scale=%" PRId64 " streams=%d frames=%" PRId64
        " data_frames=%" PRId64 " headers_frames=%" PRId64 " cont_frames=%" PRId64
        " win_updates=%" PRId64 " priority_frames=%" PRId64 " ctrl_frames=%" PRId64
        " wire_bytes=%" PRId64 " raw_hdr_bytes=%" PRId64 " hpack_bytes=%" PRId64
        " dyn_evictions=%" PRId64 " flow_stalls=%" PRId64 " verify_ok=%" PRId64 "/%" PRId64
        " fnv64=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        N_STREAMS,
        emitted,
        data_frames,
        headers_frames,
        cont_frames,
        win_updates,
        prio_frames,
        ctrl_frames,
        wire_bytes,
        raw_hdr_bytes,
        hpack_bytes,
        enc.evictions,
        flow_stalls,
        verify_ok,
        total_frames,
        h.hi,
        h.lo
    );
    return 0;
}
