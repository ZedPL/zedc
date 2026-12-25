/*
 * RFC 7541 HPACK Static+Dynamic Header Table with Canonical Huffman Encode/Decode
 * + RFC 7540 HTTP/2 Stream Frame Multiplexer/Demultiplexer Checksum Benchmark.
 *
 * Clean C99 reference implementation (bit-exact match with net_http2_hpack_mux.zed).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define HUFF_SYMS 256
#define HUFF_NODES 520
#define STATIC_COUNT 61
#define DYN_CAP 128
#define DYN_MASK 127
#define NAME_MAX 32
#define VAL_MAX 64
#define SLOT_STRIDE 96
#define N_STREAMS 16
#define MAX_HDR_FRAG 64
#define SESSIONS_PER_SCALE 50
#define ROUNDS_PER_SESSION 48

#define FRAME_DATA 0
#define FRAME_HEADERS 1
#define FRAME_PRIORITY 2
#define FRAME_SETTINGS 4
#define FRAME_PING 6
#define FRAME_WINDOW_UPDATE 8
#define FRAME_CONTINUATION 9

#define FLAG_END_STREAM 1
#define FLAG_END_HEADERS 4

static const uint8_t HUFF_LEN[HUFF_SYMS] = {
    13,23,28,28,28,28,28,28,28,24,30,28,28,30,28,28,
    28,28,28,28,28,28,30,28,28,28,28,28,28,28,28,28,
     6,10,10,12,13, 6, 8,11,10,10, 8,11, 8, 6, 6, 6,
     5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 8,15, 6,12,10,
    13, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
     7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 8,13,19,13,14, 6,
    15, 5, 6, 5, 6, 5, 6, 6, 6, 5, 7, 7, 6, 6, 6, 5,
     6, 7, 6, 5, 5, 6, 7, 7, 7, 7, 7,15,11,14,13,28,
    20,22,20,20,22,22,22,23,22,23,23,23,23,23,24,23,
    24,24,22,23,24,23,23,23,23,21,22,23,22,23,23,24,
    22,21,20,22,22,23,23,21,23,22,22,24,21,22,23,23,
    21,21,22,21,23,22,23,23,20,22,22,22,23,22,22,23,
    26,26,20,19,22,23,22,25,26,26,26,27,27,26,24,25,
    19,21,26,27,27,26,27,24,21,21,26,26,28,27,27,27,
    20,24,20,21,22,21,21,23,22,22,25,25,24,24,26,23,
    26,27,26,26,27,27,27,27,27,28,27,27,27,27,27,26
};

static const char *STATIC_NAMES[STATIC_COUNT] = {
    ":authority", ":method", ":method", ":path", ":path",
    ":scheme", ":scheme", ":status", ":status", ":status",
    ":status", ":status", ":status", ":status", "accept-charset",
    "accept-encoding", "accept-language", "accept-ranges", "accept",
    "access-control-allow-origin", "age", "allow", "authorization",
    "cache-control", "content-disposition", "content-encoding",
    "content-language", "content-length", "content-location",
    "content-range", "content-type", "cookie", "date", "etag",
    "expect", "expires", "from", "host", "if-match",
    "if-modified-since", "if-none-match", "if-range",
    "if-unmodified-since", "last-modified", "link", "location",
    "max-forwards", "proxy-authenticate", "proxy-authorization",
    "range", "referer", "refresh", "retry-after", "server",
    "set-cookie", "strict-transport-security", "transfer-encoding",
    "user-agent", "vary", "via", "www-authenticate"
};

static const char *STATIC_VALS[STATIC_COUNT] = {
    "", "GET", "POST", "/", "/index.html",
    "http", "https", "200", "204", "206",
    "304", "400", "404", "500", "",
    "gzip, deflate", "", "", "",
    "", "", "", "",
    "", "", "",
    "", "", "",
    "", "", "", "", "",
    "", "", "", "", "",
    "", "", "",
    "", "", "", "",
    "", "", "",
    "", "", "", "", "",
    "", "", "",
    "", "", "", ""
};

typedef struct {
    uint32_t code[HUFF_SYMS];
    uint8_t len[HUFF_SYMS];
    int16_t left[HUFF_NODES];
    int16_t right[HUFF_NODES];
    int16_t sym[HUFF_NODES];
    int n_nodes;
} HuffTables;

typedef struct {
    uint8_t buf[2048];
    int noff[STATIC_COUNT + 1];
    int nlen[STATIC_COUNT + 1];
    int voff[STATIC_COUNT + 1];
    int vlen[STATIC_COUNT + 1];
} StaticTable;

typedef struct {
    uint8_t buf[DYN_CAP * SLOT_STRIDE];
    int nlen[DYN_CAP];
    int vlen[DYN_CAP];
    int head;
    int count;
    int cur_size;
    int max_size;
    int64_t inserts;
    int64_t evictions;
} DynTable;

typedef struct {
    uint8_t *data;
    int len;
    int cap;
} ByteBuf;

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

static void bb_grow(ByteBuf *b) {
    size_t ncap = (b->cap > 0) ? ((size_t)b->cap * 2u) : 1024u;
    b->data = (uint8_t *)realloc(b->data, ncap);
    b->cap = (int)ncap;
}

static inline void bb_push(ByteBuf *b, uint8_t v) {
    if (b->len >= b->cap) bb_grow(b);
    b->data[b->len++] = v;
}

static inline uint64_t xorshift64(uint64_t x) {
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

static inline uint64_t fnv1a_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * 1099511628211ULL;
}

static inline uint64_t fnv1a_u32(uint64_t h, uint32_t v) {
    h = fnv1a_byte(h, (uint8_t)(v & 0xFFu));
    h = fnv1a_byte(h, (uint8_t)((v >> 8) & 0xFFu));
    h = fnv1a_byte(h, (uint8_t)((v >> 16) & 0xFFu));
    h = fnv1a_byte(h, (uint8_t)((v >> 24) & 0xFFu));
    return h;
}

static void huff_build(HuffTables *ht) {
    for (int i = 0; i < HUFF_NODES; ++i) {
        ht->left[i] = -1;
        ht->right[i] = -1;
        ht->sym[i] = -1;
    }
    ht->n_nodes = 1;
    uint32_t cur = 0;
    for (int bl = 5; bl <= 30; ++bl) {
        for (int s = 0; s < HUFF_SYMS; ++s) {
            if (HUFF_LEN[s] == bl) {
                ht->code[s] = cur;
                ht->len[s] = (uint8_t)bl;
                int node = 0;
                for (int k = bl - 1; k >= 0; --k) {
                    int bit = (int)((cur >> k) & 1u);
                    if (bit == 0) {
                        if (ht->left[node] < 0) {
                            ht->left[node] = (int16_t)(ht->n_nodes++);
                        }
                        node = ht->left[node];
                    } else {
                        if (ht->right[node] < 0) {
                            ht->right[node] = (int16_t)(ht->n_nodes++);
                        }
                        node = ht->right[node];
                    }
                }
                ht->sym[node] = (int16_t)s;
                cur += 1u;
            }
        }
        cur <<= 1;
    }
}

static int huff_encoded_len(const HuffTables *ht, const uint8_t *src, int len) {
    int bits = 0;
    for (int i = 0; i < len; ++i) {
        bits += ht->len[src[i]];
    }
    return (bits + 7) >> 3;
}

static void huff_encode(const HuffTables *ht, const uint8_t *src, int len, ByteBuf *out) {
    uint64_t acc = 0;
    int nbits = 0;
    for (int i = 0; i < len; ++i) {
        uint8_t s = src[i];
        int bl = ht->len[s];
        acc = (acc << bl) | (uint64_t)ht->code[s];
        nbits += bl;
        while (nbits >= 8) {
            nbits -= 8;
            bb_push(out, (uint8_t)((acc >> nbits) & 0xFFu));
            acc &= (nbits > 0) ? ((1ULL << nbits) - 1ULL) : 0ULL;
        }
    }
    if (nbits > 0) {
        int pad = 8 - nbits;
        uint8_t b = (uint8_t)(((acc << pad) | ((1ULL << pad) - 1ULL)) & 0xFFu);
        bb_push(out, b);
    }
}

static int huff_decode(const HuffTables *ht, const uint8_t *src, int slen,
                       uint8_t *dst, int dst_cap, int *out_len) {
    int node = 0;
    int pos = 0;
    int bits_since_sym = 0;
    int all_ones = 1;
    for (int i = 0; i < slen; ++i) {
        uint8_t byte = src[i];
        for (int b = 7; b >= 0; --b) {
            int bit = (byte >> b) & 1;
            bits_since_sym += 1;
            if (bit == 0) all_ones = 0;
            node = (bit == 0) ? ht->left[node] : ht->right[node];
            if (node < 0) return 0;
            if (ht->sym[node] >= 0) {
                if (pos >= dst_cap) return 0;
                dst[pos++] = (uint8_t)ht->sym[node];
                node = 0;
                bits_since_sym = 0;
                all_ones = 1;
            }
        }
    }
    if (bits_since_sym > 7 || !all_ones) return 0;
    *out_len = pos;
    return 1;
}

static void static_build(StaticTable *st) {
    int pos = 0;
    for (int i = 1; i <= STATIC_COUNT; ++i) {
        const char *nm = STATIC_NAMES[i - 1];
        const char *vl = STATIC_VALS[i - 1];
        int nl = (int)strlen(nm);
        int vl_len = (int)strlen(vl);
        st->noff[i] = pos;
        st->nlen[i] = nl;
        memcpy(st->buf + pos, nm, (size_t)nl);
        pos += nl;
        st->voff[i] = pos;
        st->vlen[i] = vl_len;
        if (vl_len > 0) {
            memcpy(st->buf + pos, vl, (size_t)vl_len);
            pos += vl_len;
        }
    }
}

static void dyn_init(DynTable *dt, int max_size) {
    dt->head = 0;
    dt->count = 0;
    dt->cur_size = 0;
    dt->max_size = max_size;
    dt->inserts = 0;
    dt->evictions = 0;
}

static void dyn_evict_to(DynTable *dt, int target) {
    while (dt->count > 0 && dt->cur_size > target) {
        int tail = (dt->head + dt->count - 1) & DYN_MASK;
        int esz = dt->nlen[tail] + dt->vlen[tail] + 32;
        dt->cur_size -= esz;
        dt->count -= 1;
        dt->evictions += 1;
    }
}

static void dyn_set_max(DynTable *dt, int new_max) {
    dt->max_size = new_max;
    dyn_evict_to(dt, new_max);
}

static void dyn_insert(DynTable *dt, const uint8_t *nm, int nl, const uint8_t *vl, int vl_len) {
    int cn = (nl > NAME_MAX) ? NAME_MAX : nl;
    int cv = (vl_len > VAL_MAX) ? VAL_MAX : vl_len;
    int esz = cn + cv + 32;
    if (esz > dt->max_size) {
        dyn_evict_to(dt, 0);
        return;
    }
    dyn_evict_to(dt, dt->max_size - esz);
    if (dt->count == DYN_CAP) {
        int tail = (dt->head + dt->count - 1) & DYN_MASK;
        dt->cur_size -= dt->nlen[tail] + dt->vlen[tail] + 32;
        dt->count -= 1;
        dt->evictions += 1;
    }
    dt->head = (dt->head - 1) & DYN_MASK;
    int base = dt->head * SLOT_STRIDE;
    memcpy(dt->buf + base, nm, (size_t)cn);
    if (cv > 0) memcpy(dt->buf + base + NAME_MAX, vl, (size_t)cv);
    dt->nlen[dt->head] = cn;
    dt->vlen[dt->head] = cv;
    dt->cur_size += esz;
    dt->count += 1;
    dt->inserts += 1;
}

static int bytes_eq(const uint8_t *a, int al, const uint8_t *b, int bl) {
    if (al != bl) return 0;
    for (int i = 0; i < al; ++i) {
        if (a[i] != b[i]) return 0;
    }
    return 1;
}

static void hpack_find(const StaticTable *st, const DynTable *dt,
                       const uint8_t *nm, int nl, const uint8_t *vl, int vl_len,
                       int *exact_idx, int *name_idx) {
    int ex = 0;
    int ni = 0;
    for (int i = 1; i <= STATIC_COUNT; ++i) {
        if (bytes_eq(st->buf + st->noff[i], st->nlen[i], nm, nl)) {
            if (ni == 0) ni = i;
            if (bytes_eq(st->buf + st->voff[i], st->vlen[i], vl, vl_len)) {
                ex = i;
                break;
            }
        }
    }
    if (ex == 0) {
        for (int k = 0; k < dt->count; ++k) {
            int slot = (dt->head + k) & DYN_MASK;
            int base = slot * SLOT_STRIDE;
            if (bytes_eq(dt->buf + base, dt->nlen[slot], nm, nl)) {
                int idx = STATIC_COUNT + 1 + k;
                if (ni == 0) ni = idx;
                if (bytes_eq(dt->buf + base + NAME_MAX, dt->vlen[slot], vl, vl_len)) {
                    ex = idx;
                    break;
                }
            }
        }
    }
    *exact_idx = ex;
    *name_idx = ni;
}

static void hpack_put_int(ByteBuf *out, uint8_t prefix_bits, int nbits, int val) {
    int mask = (1 << nbits) - 1;
    if (val < mask) {
        bb_push(out, (uint8_t)(prefix_bits | (uint8_t)val));
    } else {
        bb_push(out, (uint8_t)(prefix_bits | (uint8_t)mask));
        int rem = val - mask;
        while (rem >= 128) {
            bb_push(out, (uint8_t)((rem & 127) | 128));
            rem >>= 7;
        }
        bb_push(out, (uint8_t)rem);
    }
}

static int hpack_get_int(const uint8_t *src, int slen, int *pos, int nbits, int *out_val) {
    if (*pos >= slen) return 0;
    int mask = (1 << nbits) - 1;
    int v = src[(*pos)++] & mask;
    if (v < mask) {
        *out_val = v;
        return 1;
    }
    int shift = 0;
    while (*pos < slen) {
        uint8_t b = src[(*pos)++];
        v += (int)(b & 127u) << shift;
        if ((b & 128u) == 0) {
            *out_val = v;
            return 1;
        }
        shift += 7;
        if (shift > 28) return 0;
    }
    return 0;
}

static void hpack_put_str(const HuffTables *ht, ByteBuf *out, const uint8_t *s, int len,
                          int64_t *huff_strings) {
    int hlen = huff_encoded_len(ht, s, len);
    if (hlen < len) {
        hpack_put_int(out, 0x80u, 7, hlen);
        huff_encode(ht, s, len, out);
        *huff_strings += 1;
    } else {
        hpack_put_int(out, 0x00u, 7, len);
        for (int i = 0; i < len; ++i) bb_push(out, s[i]);
    }
}

static int hpack_get_str(const HuffTables *ht, const uint8_t *src, int slen, int *pos,
                         uint8_t *dst, int cap, int *out_len) {
    if (*pos >= slen) return 0;
    int is_huff = (src[*pos] & 0x80u) != 0;
    int raw_len = 0;
    if (!hpack_get_int(src, slen, pos, 7, &raw_len)) return 0;
    if (*pos + raw_len > slen) return 0;
    if (is_huff) {
        int ok = huff_decode(ht, src + *pos, raw_len, dst, cap, out_len);
        *pos += raw_len;
        return ok;
    }
    if (raw_len > cap) return 0;
    memcpy(dst, src + *pos, (size_t)raw_len);
    *pos += raw_len;
    *out_len = raw_len;
    return 1;
}

static void hpack_encode_field(const HuffTables *ht, const StaticTable *st, DynTable *dt,
                               ByteBuf *out, const uint8_t *nm, int nl,
                               const uint8_t *vl, int vl_len, int do_index,
                               int64_t *huff_strings) {
    int ex = 0, ni = 0;
    hpack_find(st, dt, nm, nl, vl, vl_len, &ex, &ni);
    if (ex > 0) {
        hpack_put_int(out, 0x80u, 7, ex);
        return;
    }
    if (do_index) {
        if (ni > 0) {
            hpack_put_int(out, 0x40u, 6, ni);
        } else {
            bb_push(out, 0x40u);
            hpack_put_str(ht, out, nm, nl, huff_strings);
        }
        hpack_put_str(ht, out, vl, vl_len, huff_strings);
        dyn_insert(dt, nm, nl, vl, vl_len);
    } else {
        if (ni > 0) {
            hpack_put_int(out, 0x00u, 4, ni);
        } else {
            bb_push(out, 0x00u);
            hpack_put_str(ht, out, nm, nl, huff_strings);
        }
        hpack_put_str(ht, out, vl, vl_len, huff_strings);
    }
}

static int lookup_entry(const StaticTable *st, const DynTable *dt, int idx,
                        uint8_t *nm, int *nl, uint8_t *vl, int *vl_len) {
    if (idx >= 1 && idx <= STATIC_COUNT) {
        *nl = st->nlen[idx];
        memcpy(nm, st->buf + st->noff[idx], (size_t)(*nl));
        *vl_len = st->vlen[idx];
        if (*vl_len > 0) memcpy(vl, st->buf + st->voff[idx], (size_t)(*vl_len));
        return 1;
    }
    int k = idx - STATIC_COUNT - 1;
    if (k >= 0 && k < dt->count) {
        int slot = (dt->head + k) & DYN_MASK;
        int base = slot * SLOT_STRIDE;
        *nl = dt->nlen[slot];
        memcpy(nm, dt->buf + base, (size_t)(*nl));
        *vl_len = dt->vlen[slot];
        if (*vl_len > 0) memcpy(vl, dt->buf + base + NAME_MAX, (size_t)(*vl_len));
        return 1;
    }
    return 0;
}

static int hpack_decode_block(const HuffTables *ht, const StaticTable *st, DynTable *dt,
                              const uint8_t *blk, int blen, uint32_t sid,
                              uint64_t *dec_hash, int64_t *dec_hdrs) {
    int pos = 0;
    uint8_t nm[NAME_MAX];
    uint8_t vl[VAL_MAX];
    uint8_t dummy[VAL_MAX];
    int nl = 0, vl_len = 0, dl = 0;
    while (pos < blen) {
        uint8_t b = blk[pos];
        if ((b & 0x80u) != 0) {
            int idx = 0;
            if (!hpack_get_int(blk, blen, &pos, 7, &idx)) return 0;
            if (!lookup_entry(st, dt, idx, nm, &nl, vl, &vl_len)) return 0;
        } else if ((b & 0xC0u) == 0x40u) {
            int idx = 0;
            if (!hpack_get_int(blk, blen, &pos, 6, &idx)) return 0;
            if (idx > 0) {
                if (!lookup_entry(st, dt, idx, nm, &nl, dummy, &dl)) return 0;
            } else {
                if (!hpack_get_str(ht, blk, blen, &pos, nm, NAME_MAX, &nl)) return 0;
            }
            if (!hpack_get_str(ht, blk, blen, &pos, vl, VAL_MAX, &vl_len)) return 0;
            dyn_insert(dt, nm, nl, vl, vl_len);
        } else if ((b & 0xE0u) == 0x20u) {
            int nmax = 0;
            if (!hpack_get_int(blk, blen, &pos, 5, &nmax)) return 0;
            dyn_set_max(dt, nmax);
            continue;
        } else {
            int idx = 0;
            if (!hpack_get_int(blk, blen, &pos, 4, &idx)) return 0;
            if (idx > 0) {
                if (!lookup_entry(st, dt, idx, nm, &nl, dummy, &dl)) return 0;
            } else {
                if (!hpack_get_str(ht, blk, blen, &pos, nm, NAME_MAX, &nl)) return 0;
            }
            if (!hpack_get_str(ht, blk, blen, &pos, vl, VAL_MAX, &vl_len)) return 0;
        }
        uint64_t h = fnv1a_u32(*dec_hash, sid);
        for (int i = 0; i < nl; ++i) h = fnv1a_byte(h, nm[i]);
        h = fnv1a_byte(h, 58u);
        for (int i = 0; i < vl_len; ++i) h = fnv1a_byte(h, vl[i]);
        *dec_hash = h;
        *dec_hdrs += 1;
    }
    return 1;
}

static void put_frame_hdr(ByteBuf *wire, int plen, uint8_t ftype, uint8_t flags, uint32_t sid) {
    bb_push(wire, (uint8_t)((plen >> 16) & 0xFF));
    bb_push(wire, (uint8_t)((plen >> 8) & 0xFF));
    bb_push(wire, (uint8_t)(plen & 0xFF));
    bb_push(wire, ftype);
    bb_push(wire, flags);
    uint32_t s = sid & 0x7FFFFFFFu;
    bb_push(wire, (uint8_t)((s >> 24) & 0xFFu));
    bb_push(wire, (uint8_t)((s >> 16) & 0xFFu));
    bb_push(wire, (uint8_t)((s >> 8) & 0xFFu));
    bb_push(wire, (uint8_t)(s & 0xFFu));
}

static void put_u32_be(ByteBuf *b, uint32_t v) {
    bb_push(b, (uint8_t)((v >> 24) & 0xFFu));
    bb_push(b, (uint8_t)((v >> 16) & 0xFFu));
    bb_push(b, (uint8_t)((v >> 8) & 0xFFu));
    bb_push(b, (uint8_t)(v & 0xFFu));
}

static int fmt_hex_slug(uint8_t *dst, const char *pfx, int pfx_len, uint64_t val, int nhex) {
    static const char HEX[16] = "0123456789abcdef";
    memcpy(dst, pfx, (size_t)pfx_len);
    for (int i = 0; i < nhex; ++i) {
        int nib = (int)((val >> ((nhex - 1 - i) * 4)) & 15u);
        dst[pfx_len + i] = (uint8_t)HEX[nib];
    }
    return pfx_len + nhex;
}

static void enc_cstr(const HuffTables *ht, const StaticTable *st, DynTable *dt, ByteBuf *hblk,
                     const char *nm, const char *vl, int do_index, int64_t *huff_strings) {
    hpack_encode_field(ht, st, dt, hblk, (const uint8_t *)nm, (int)strlen(nm),
                       (const uint8_t *)vl, (int)strlen(vl), do_index, huff_strings);
}

static int parse_pos_int(const char *s, int def) {
    if (!s || !s[0]) return def;
    int a = 0;
    for (int i = 0; s[i]; ++i) {
        if (s[i] < '0' || s[i] > '9' || a > 100000) return def;
        a = a * 10 + (s[i] - '0');
    }
    return (a > 0 && a <= 1000000) ? a : def;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int sessions = scale * SESSIONS_PER_SCALE;

    HuffTables ht;
    StaticTable st;
    huff_build(&ht);
    static_build(&st);

    static const char *METHODS[4] = { "GET", "POST", "PUT", "DELETE" };
    static const char *HOSTS[4] = {
        "api.zedpl.dev", "cdn.zedpl.dev", "edge-us.zedpl.dev", "auth.zedpl.dev"
    };
    static const char *HOT_PATHS[8] = {
        "/", "/index.html", "/v2/status", "/v2/items/featured",
        "/v2/users/me", "/v2/search?q=zed", "/assets/app.js", "/api/v2/health"
    };
    static const char *UAS[4] = {
        "zed-http2/2.1", "mozilla/5.0 (x11; linux x86_64)",
        "curl/8.7.1", "envoy-proxy/1.31"
    };
    static const char *CACHES[3] = {
        "no-cache", "max-age=3600, public", "private, must-revalidate"
    };
    static const char *CTYPES[3] = {
        "application/json", "application/octet-stream", "text/plain; charset=utf-8"
    };
    static const int TABLE_SIZES[3] = { 1024, 2048, 4096 };

    ByteBuf wire, hblk, reasm;
    bb_init(&wire, 32768);
    bb_init(&hblk, 1024);
    bb_init(&reasm, 1024);

    int64_t total_frames = 0;
    int64_t total_headers = 0;
    int64_t total_huff_strings = 0;
    int64_t total_dyn_evicts = 0;
    int64_t total_wire_bytes = 0;
    int64_t total_data_bytes = 0;
    uint64_t wire_fnv64 = 14695981039346656037ULL;
    uint64_t dec_fnv64 = 14695981039346656037ULL;
    int all_ok = 1;

    DynTable enc_dyn, dec_dyn;
    int swin[N_STREAMS];
    int sweight[N_STREAMS];
    int sdef[N_STREAMS];
    int dwin[N_STREAMS];

    for (int sess = 0; sess < sessions; ++sess) {
        uint32_t hi = (uint32_t)(0x9E3779B9u ^ ((uint32_t)(sess + 1) * 2654435761u));
        uint32_t lo = (uint32_t)((0x7F4A7C15u ^ ((uint32_t)(sess + 1) * 2246822519u)) | 1u);
        uint64_t rng = ((uint64_t)hi << 32) | (uint64_t)lo;

        dyn_init(&enc_dyn, 4096);
        dyn_init(&dec_dyn, 4096);
        wire.len = 0;

        int conn_swin = 65535;
        int conn_dwin = 65535;
        for (int k = 0; k < N_STREAMS; ++k) {
            swin[k] = 65535;
            dwin[k] = 65535;
            sweight[k] = 16 + k * 15;
            sdef[k] = 0;
        }

        int64_t enc_hdrs = 0;
        int64_t enc_data = 0;

        /* Initial SETTINGS frame */
        put_frame_hdr(&wire, 6, FRAME_SETTINGS, 0, 0);
        bb_push(&wire, 0);
        bb_push(&wire, 1);
        put_u32_be(&wire, 4096u);

        for (int rd = 0; rd < ROUNDS_PER_SESSION; ++rd) {
            /* Weighted deficit round-robin stream selection */
            int best = 0;
            for (int k = 0; k < N_STREAMS; ++k) {
                sdef[k] += sweight[k];
                if (sdef[k] > sdef[best]) best = k;
            }
            sdef[best] -= 256;
            uint32_t sid = (uint32_t)(best * 2 + 1);

            hblk.len = 0;
            if (rd > 0 && (rd & 15) == 0) {
                int ns = TABLE_SIZES[(sess + (rd >> 4)) % 3];
                hpack_put_int(&hblk, 0x20u, 5, ns);
                dyn_set_max(&enc_dyn, ns);
            }

            rng = xorshift64(rng);
            uint32_t r0 = (uint32_t)(rng & 0xFFFFFFFFu);
            uint32_t r1 = (uint32_t)(rng >> 32);

            enc_cstr(&ht, &st, &enc_dyn, &hblk, ":method", METHODS[r0 & 3u], 1, &total_huff_strings);
            enc_cstr(&ht, &st, &enc_dyn, &hblk, ":scheme", ((r0 >> 2) & 7u) == 0 ? "http" : "https",
                     1, &total_huff_strings);
            enc_cstr(&ht, &st, &enc_dyn, &hblk, ":authority", HOSTS[(r0 >> 5) & 3u], 1,
                     &total_huff_strings);

            uint8_t tmp_val[VAL_MAX];
            if (((r0 >> 7) & 3u) == 0) {
                enc_cstr(&ht, &st, &enc_dyn, &hblk, ":path", HOT_PATHS[(r0 >> 9) & 7u], 1,
                         &total_huff_strings);
            } else {
                int plen = fmt_hex_slug(tmp_val, "/v2/items/", 10, (uint64_t)r1, 8);
                hpack_encode_field(&ht, &st, &enc_dyn, &hblk, (const uint8_t *)":path", 5,
                                   tmp_val, plen, 1, &total_huff_strings);
            }

            enc_cstr(&ht, &st, &enc_dyn, &hblk, "accept-encoding",
                     ((r0 >> 12) & 1u) == 0 ? "gzip, deflate" : "gzip, br, zstd", 1,
                     &total_huff_strings);
            enc_cstr(&ht, &st, &enc_dyn, &hblk, "user-agent", UAS[(r0 >> 13) & 3u], 1,
                     &total_huff_strings);
            enc_cstr(&ht, &st, &enc_dyn, &hblk, "cache-control", CACHES[(r0 >> 15) % 3u], 1,
                     &total_huff_strings);

            rng = xorshift64(rng);
            int id_len = fmt_hex_slug(tmp_val, "req-", 4, rng, 12);
            hpack_encode_field(&ht, &st, &enc_dyn, &hblk, (const uint8_t *)"x-request-id", 12,
                               tmp_val, id_len, 0, &total_huff_strings);
            enc_hdrs += 8;

            if (((r0 >> 18) & 1u) != 0) {
                if (((r0 >> 19) & 1u) == 0) {
                    enc_cstr(&ht, &st, &enc_dyn, &hblk, "content-type", CTYPES[(r0 >> 20) % 3u],
                             1, &total_huff_strings);
                } else {
                    int elen = fmt_hex_slug(tmp_val, "W/\"", 3, (uint64_t)(r1 & 0xFFFFFFu), 6);
                    tmp_val[elen++] = '"';
                    hpack_encode_field(&ht, &st, &enc_dyn, &hblk, (const uint8_t *)"etag", 4,
                                       tmp_val, elen, 1, &total_huff_strings);
                }
                enc_hdrs += 1;
            }

            /* Fragment encoded HPACK block into HEADERS + CONTINUATION frames */
            int off = 0;
            while (off < hblk.len) {
                int chunk = hblk.len - off;
                if (chunk > MAX_HDR_FRAG) chunk = MAX_HDR_FRAG;
                uint8_t ftype = (off == 0) ? FRAME_HEADERS : FRAME_CONTINUATION;
                uint8_t flags = (off + chunk >= hblk.len) ? FLAG_END_HEADERS : 0;
                put_frame_hdr(&wire, chunk, ftype, flags, sid);
                for (int i = 0; i < chunk; ++i) bb_push(&wire, hblk.data[off + i]);
                off += chunk;
            }

            /* Emit DATA frame */
            int dlen = 24 + (int)((r0 >> 22) & 63u);
            uint8_t dflags = ((r0 >> 28) & 1u) ? FLAG_END_STREAM : 0;
            put_frame_hdr(&wire, dlen, FRAME_DATA, dflags, sid);
            uint64_t ds = rng;
            for (int i = 0; i < dlen; ++i) {
                if ((i & 7) == 0) ds = xorshift64(ds);
                bb_push(&wire, (uint8_t)((ds >> ((i & 7) * 8)) & 0xFFu));
            }
            swin[best] -= dlen;
            conn_swin -= dlen;
            enc_data += dlen;

            if (swin[best] < 32768) {
                put_frame_hdr(&wire, 4, FRAME_WINDOW_UPDATE, 0, sid);
                put_u32_be(&wire, 32768u);
                swin[best] += 32768;
            }
            if (conn_swin < 32768) {
                put_frame_hdr(&wire, 4, FRAME_WINDOW_UPDATE, 0, 0);
                put_u32_be(&wire, 32768u);
                conn_swin += 32768;
            }
            if ((rd & 7) == 7) {
                if ((rd & 8) == 0) {
                    put_frame_hdr(&wire, 8, FRAME_PING, 0, 0);
                    put_u32_be(&wire, r0);
                    put_u32_be(&wire, r1);
                } else {
                    put_frame_hdr(&wire, 5, FRAME_PRIORITY, 0, sid);
                    put_u32_be(&wire, (uint32_t)(((best + 1) % N_STREAMS) * 2 + 1));
                    bb_push(&wire, (uint8_t)(sweight[best] - 1));
                }
            }
        }

        /* Wire checksum + Demultiplexer & HPACK Decoder verification */
        for (int i = 0; i < wire.len; ++i) {
            wire_fnv64 = fnv1a_byte(wire_fnv64, wire.data[i]);
        }
        total_wire_bytes += wire.len;

        int pos = 0;
        int64_t dec_hdrs = 0;
        int64_t dec_data = 0;
        int in_hdrs = 0;
        uint32_t hdr_sid = 0;
        reasm.len = 0;

        while (pos + 9 <= wire.len) {
            int plen = ((int)wire.data[pos] << 16) | ((int)wire.data[pos + 1] << 8) |
                       (int)wire.data[pos + 2];
            uint8_t ftype = wire.data[pos + 3];
            uint8_t flags = wire.data[pos + 4];
            uint32_t sid = (((uint32_t)wire.data[pos + 5] << 24) |
                            ((uint32_t)wire.data[pos + 6] << 16) |
                            ((uint32_t)wire.data[pos + 7] << 8) |
                            (uint32_t)wire.data[pos + 8]) & 0x7FFFFFFFu;
            pos += 9;
            if (pos + plen > wire.len) {
                all_ok = 0;
                break;
            }
            total_frames += 1;

            if (ftype == FRAME_HEADERS) {
                reasm.len = 0;
                in_hdrs = 1;
                hdr_sid = sid;
                for (int i = 0; i < plen; ++i) bb_push(&reasm, wire.data[pos + i]);
                if ((flags & FLAG_END_HEADERS) != 0) {
                    if (!hpack_decode_block(&ht, &st, &dec_dyn, reasm.data, reasm.len,
                                            hdr_sid, &dec_fnv64, &dec_hdrs)) {
                        all_ok = 0;
                    }
                    in_hdrs = 0;
                }
            } else if (ftype == FRAME_CONTINUATION) {
                if (!in_hdrs || sid != hdr_sid) all_ok = 0;
                for (int i = 0; i < plen; ++i) bb_push(&reasm, wire.data[pos + i]);
                if ((flags & FLAG_END_HEADERS) != 0) {
                    if (!hpack_decode_block(&ht, &st, &dec_dyn, reasm.data, reasm.len,
                                            hdr_sid, &dec_fnv64, &dec_hdrs)) {
                        all_ok = 0;
                    }
                    in_hdrs = 0;
                }
            } else if (ftype == FRAME_DATA) {
                int sidx = (int)((sid - 1u) >> 1);
                if (sidx >= 0 && sidx < N_STREAMS) dwin[sidx] -= plen;
                conn_dwin -= plen;
                dec_fnv64 = fnv1a_u32(dec_fnv64, sid);
                for (int i = 0; i < plen; ++i) {
                    dec_fnv64 = fnv1a_byte(dec_fnv64, wire.data[pos + i]);
                }
                dec_data += plen;
            } else if (ftype == FRAME_WINDOW_UPDATE && plen == 4) {
                uint32_t inc = (((uint32_t)wire.data[pos] << 24) |
                                ((uint32_t)wire.data[pos + 1] << 16) |
                                ((uint32_t)wire.data[pos + 2] << 8) |
                                (uint32_t)wire.data[pos + 3]) & 0x7FFFFFFFu;
                if (sid == 0) {
                    conn_dwin += (int)inc;
                } else {
                    int sidx = (int)((sid - 1u) >> 1);
                    if (sidx >= 0 && sidx < N_STREAMS) dwin[sidx] += (int)inc;
                }
            } else if (ftype == FRAME_PING && plen == 8) {
                for (int i = 0; i < 8; ++i) dec_fnv64 = fnv1a_byte(dec_fnv64, wire.data[pos + i]);
            }
            pos += plen;
        }

        if (pos != wire.len || in_hdrs != 0) all_ok = 0;
        if (dec_hdrs != enc_hdrs || dec_data != enc_data) all_ok = 0;
        if (enc_dyn.count != dec_dyn.count || enc_dyn.cur_size != dec_dyn.cur_size) all_ok = 0;
        if (conn_swin != conn_dwin) all_ok = 0;

        total_headers += dec_hdrs;
        total_data_bytes += dec_data;
        total_dyn_evicts += dec_dyn.evictions;
    }

    printf("bench=net_http2_hpack_mux scale=%d sessions=%d frames=%lld headers=%lld"
           " huff_strings=%lld dyn_evicts=%lld wire_bytes=%lld data_bytes=%lld check=%s\n",
           scale, sessions, (long long)total_frames, (long long)total_headers,
           (long long)total_huff_strings, (long long)total_dyn_evicts,
           (long long)total_wire_bytes, (long long)total_data_bytes,
           all_ok ? "PASS" : "FAIL");
    printf("checksum wire_fnv64=%016llx decoded_fnv64=%016llx\n",
           (unsigned long long)wire_fnv64, (unsigned long long)dec_fnv64);

    bb_free(&reasm);
    bb_free(&hblk);
    bb_free(&wire);
    return all_ok ? 0 : 1;
}
