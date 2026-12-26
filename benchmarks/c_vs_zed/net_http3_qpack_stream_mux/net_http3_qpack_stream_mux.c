/*
 * HTTP/3 QPACK Dynamic-Table Encoder/Decoder + QUIC Stream Multiplexing
 * Frame Scheduler & Wire Reassembler over Synthetic Request Batches (C99).
 *
 * Bit-exact C99 counterpart to `net_http3_qpack_stream_mux.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BATCHES = 256,
    STREAMS_PER_BATCH = 16,
    MAX_HDRS_PER_STREAM = 10,
    STATIC_COUNT = 16,
    DYN_SLOTS = 128,
    DYN_MASK = 127,
    NAME_STRIDE = 24,
    VAL_STRIDE = 40,
    QPACK_CAP = 4096,
    ENTRY_OVERHEAD = 32,
    QUIC_MTU = 1200,
    INC_SLICE = 256,
    STREAM_INIT_WIN = 768,
    CONN_INIT_WIN = 4096,
    STREAM_BUF_CAP = 2048,
    ENC_BUF_CAP = 16384,
    WIRE_BUF_CAP = 65536,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 26544357
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t name_len[STATIC_COUNT];
    int64_t val_len[STATIC_COUNT];
    int64_t name_hash[STATIC_COUNT];
    int64_t val_hash[STATIC_COUNT];
    int64_t name_buf[STATIC_COUNT * NAME_STRIDE];
    int64_t val_buf[STATIC_COUNT * VAL_STRIDE];
} StaticTable;

typedef struct {
    int64_t cap;
    int64_t size;
    int64_t insert_count;
    int64_t dropped_count;
    int64_t known_rcvd;
    int64_t evictions;
    int64_t name_len[DYN_SLOTS];
    int64_t val_len[DYN_SLOTS];
    int64_t name_hash[DYN_SLOTS];
    int64_t val_hash[DYN_SLOTS];
    int64_t name_buf[DYN_SLOTS * NAME_STRIDE];
    int64_t val_buf[DYN_SLOTS * VAL_STRIDE];
} QpackTable;

typedef struct {
    int64_t n_hdrs[STREAMS_PER_BATCH];
    int64_t urgency[STREAMS_PER_BATCH];
    int64_t incremental[STREAMS_PER_BATCH];
    int64_t body_len[STREAMS_PER_BATCH];
    int64_t hdr_name_len[STREAMS_PER_BATCH * MAX_HDRS_PER_STREAM];
    int64_t hdr_val_len[STREAMS_PER_BATCH * MAX_HDRS_PER_STREAM];
    int64_t hdr_name_hash[STREAMS_PER_BATCH * MAX_HDRS_PER_STREAM];
    int64_t hdr_val_hash[STREAMS_PER_BATCH * MAX_HDRS_PER_STREAM];
    int64_t hdr_name_buf[STREAMS_PER_BATCH * MAX_HDRS_PER_STREAM * NAME_STRIDE];
    int64_t hdr_val_buf[STREAMS_PER_BATCH * MAX_HDRS_PER_STREAM * VAL_STRIDE];
} BatchReq;

typedef struct {
    int64_t total_streams;
    int64_t total_headers;
    int64_t static_hits;
    int64_t dynamic_hits;
    int64_t literal_hdrs;
    int64_t dyn_inserts;
    int64_t dyn_dups;
    int64_t dyn_evictions;
    int64_t total_packets;
    int64_t total_frames;
    int64_t wire_bytes;
    int64_t fc_refills;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static int64_t hash_bytes(const int64_t *buf, int64_t off, int64_t len) {
    int64_t h = 216613626;
    for (int64_t i = 0; i < len; ++i) {
        h = ((h ^ (buf[off + i] & 255)) * 16777619) & M31;
    }
    return h;
}

static int64_t bytes_eq(const int64_t *a, int64_t a_off, const int64_t *b, int64_t b_off, int64_t len) {
    for (int64_t i = 0; i < len; ++i) {
        if (a[a_off + i] != b[b_off + i]) {
            return 0;
        }
    }
    return 1;
}

static void set_str(int64_t *buf, int64_t off, const char *s, int64_t *out_len, int64_t *out_hash) {
    int64_t n = (int64_t)strlen(s);
    for (int64_t i = 0; i < n; ++i) {
        buf[off + i] = (int64_t)(unsigned char)s[i];
    }
    *out_len = n;
    *out_hash = hash_bytes(buf, off, n);
}

static StaticTable build_static_table(void) {
    static const char *const names[STATIC_COUNT] = {
        ":authority",     ":path",          ":method",       ":method",
        ":scheme",        ":status",        ":status",       "accept",
        "accept-encoding","cache-control",  "content-type",  "content-type",
        "user-agent",     "x-request-id",   "x-trace-token", "x-tenant-shard"
    };
    static const char *const vals[STATIC_COUNT] = {
        "",               "/",              "GET",           "POST",
        "https",          "200",            "404",           "*/*",
        "gzip, br",       "max-age=0",      "application/json", "text/html",
        "zed-h3/1.0",     "",               "",              ""
    };
    StaticTable st;
    memset(&st, 0, sizeof(st));
    for (int64_t i = 0; i < STATIC_COUNT; ++i) {
        set_str(st.name_buf, i * NAME_STRIDE, names[i], &st.name_len[i], &st.name_hash[i]);
        set_str(st.val_buf, i * VAL_STRIDE, vals[i], &st.val_len[i], &st.val_hash[i]);
    }
    return st;
}

static void qpack_table_init(QpackTable *t) {
    memset(t, 0, sizeof(*t));
    t->cap = QPACK_CAP;
}

static void qpack_table_insert(
    QpackTable *t,
    const int64_t *nbuf,
    int64_t noff,
    int64_t nlen,
    int64_t nhash,
    const int64_t *vbuf,
    int64_t voff,
    int64_t vlen,
    int64_t vhash
) {
    int64_t entry_sz = nlen + vlen + ENTRY_OVERHEAD;
    if (entry_sz > t->cap) {
        return;
    }
    while (t->size + entry_sz > t->cap && t->dropped_count < t->insert_count) {
        int64_t dslot = t->dropped_count & DYN_MASK;
        int64_t dsz = t->name_len[dslot] + t->val_len[dslot] + ENTRY_OVERHEAD;
        t->size -= dsz;
        t->dropped_count += 1;
        t->evictions += 1;
    }
    while (t->insert_count - t->dropped_count >= DYN_SLOTS) {
        int64_t dslot = t->dropped_count & DYN_MASK;
        int64_t dsz = t->name_len[dslot] + t->val_len[dslot] + ENTRY_OVERHEAD;
        t->size -= dsz;
        t->dropped_count += 1;
        t->evictions += 1;
    }
    int64_t slot = t->insert_count & DYN_MASK;
    t->name_len[slot] = nlen;
    t->val_len[slot] = vlen;
    t->name_hash[slot] = nhash;
    t->val_hash[slot] = vhash;
    for (int64_t i = 0; i < nlen; ++i) {
        t->name_buf[slot * NAME_STRIDE + i] = nbuf[noff + i];
    }
    for (int64_t i = 0; i < vlen; ++i) {
        t->val_buf[slot * VAL_STRIDE + i] = vbuf[voff + i];
    }
    t->size += entry_sz;
    t->insert_count += 1;
}

static int64_t qpack_find_static(
    const StaticTable *st,
    const int64_t *nbuf,
    int64_t noff,
    int64_t nlen,
    int64_t nhash,
    const int64_t *vbuf,
    int64_t voff,
    int64_t vlen,
    int64_t vhash,
    int64_t *out_name_idx
) {
    int64_t name_match = -1;
    for (int64_t i = 0; i < STATIC_COUNT; ++i) {
        if (st->name_len[i] == nlen && st->name_hash[i] == nhash &&
            bytes_eq(st->name_buf, i * NAME_STRIDE, nbuf, noff, nlen)) {
            if (name_match < 0) {
                name_match = i;
            }
            if (st->val_len[i] == vlen && st->val_hash[i] == vhash &&
                bytes_eq(st->val_buf, i * VAL_STRIDE, vbuf, voff, vlen)) {
                *out_name_idx = name_match;
                return i;
            }
        }
    }
    *out_name_idx = name_match;
    return -1;
}

static int64_t qpack_find_dyn(
    const QpackTable *t,
    const int64_t *nbuf,
    int64_t noff,
    int64_t nlen,
    int64_t nhash,
    const int64_t *vbuf,
    int64_t voff,
    int64_t vlen,
    int64_t vhash,
    int64_t *out_name_abs
) {
    int64_t name_abs = -1;
    for (int64_t abs_i = t->insert_count - 1; abs_i >= t->dropped_count; --abs_i) {
        int64_t slot = abs_i & DYN_MASK;
        if (t->name_len[slot] == nlen && t->name_hash[slot] == nhash &&
            bytes_eq(t->name_buf, slot * NAME_STRIDE, nbuf, noff, nlen)) {
            if (name_abs < 0) {
                name_abs = abs_i;
            }
            if (t->val_len[slot] == vlen && t->val_hash[slot] == vhash &&
                bytes_eq(t->val_buf, slot * VAL_STRIDE, vbuf, voff, vlen)) {
                *out_name_abs = name_abs;
                return abs_i;
            }
        }
    }
    *out_name_abs = name_abs;
    return -1;
}

/* QPACK Prefix Integer Codec (RFC 9204 Section 4.1.1) */
static int64_t enc_pref_int(int64_t *buf, int64_t pos, int64_t val, int64_t pbits, int64_t mask_hi) {
    int64_t max_p = (1LL << pbits) - 1;
    if (val < max_p) {
        buf[pos] = mask_hi | val;
        return pos + 1;
    }
    buf[pos] = mask_hi | max_p;
    pos += 1;
    int64_t rem = val - max_p;
    while (rem >= 128) {
        buf[pos] = (rem & 127) | 128;
        pos += 1;
        rem >>= 7;
    }
    buf[pos] = rem & 127;
    return pos + 1;
}

static int64_t dec_pref_int(const int64_t *buf, int64_t pos, int64_t lim, int64_t pbits, int64_t *out_pos) {
    int64_t max_p = (1LL << pbits) - 1;
    if (pos >= lim) {
        *out_pos = pos;
        return -1;
    }
    int64_t v = buf[pos] & max_p;
    pos += 1;
    if (v < max_p) {
        *out_pos = pos;
        return v;
    }
    int64_t shift = 0;
    while (pos < lim) {
        int64_t b = buf[pos];
        pos += 1;
        v += (b & 127) << shift;
        if ((b & 128) == 0) {
            *out_pos = pos;
            return v;
        }
        shift += 7;
    }
    *out_pos = pos;
    return -1;
}

/* QUIC Variable-Length Integer Codec (RFC 9000 Section 16) */
static int64_t enc_varint(int64_t *buf, int64_t pos, int64_t val) {
    if (val < 64) {
        buf[pos] = val & 63;
        return pos + 1;
    }
    if (val < 16384) {
        buf[pos] = 64 | ((val >> 8) & 63);
        buf[pos + 1] = val & 255;
        return pos + 2;
    }
    buf[pos] = 128 | ((val >> 24) & 63);
    buf[pos + 1] = (val >> 16) & 255;
    buf[pos + 2] = (val >> 8) & 255;
    buf[pos + 3] = val & 255;
    return pos + 4;
}

static int64_t dec_varint(const int64_t *buf, int64_t pos, int64_t lim, int64_t *out_pos) {
    if (pos >= lim) {
        *out_pos = pos;
        return -1;
    }
    int64_t b0 = buf[pos];
    int64_t tag = (b0 >> 6) & 3;
    if (tag == 0) {
        *out_pos = pos + 1;
        return b0 & 63;
    }
    if (tag == 1 && pos + 2 <= lim) {
        *out_pos = pos + 2;
        return ((b0 & 63) << 8) | (buf[pos + 1] & 255);
    }
    if (tag == 2 && pos + 4 <= lim) {
        *out_pos = pos + 4;
        return ((b0 & 63) << 24) | ((buf[pos + 1] & 255) << 16) |
               ((buf[pos + 2] & 255) << 8) | (buf[pos + 3] & 255);
    }
    *out_pos = lim;
    return -1;
}

static int64_t write_lit_bytes(int64_t *dst, int64_t pos, const int64_t *src, int64_t off, int64_t len) {
    for (int64_t i = 0; i < len; ++i) {
        dst[pos + i] = src[off + i];
    }
    return pos + len;
}

static int64_t write_ascii_2d(int64_t *buf, int64_t pos, int64_t v) {
    int64_t d = v % 100;
    buf[pos] = 48 + (d / 10);
    buf[pos + 1] = 48 + (d % 10);
    return pos + 2;
}

static int64_t write_ascii_hex4(int64_t *buf, int64_t pos, int64_t v) {
    for (int64_t i = 0; i < 4; ++i) {
        int64_t nib = (v >> ((3 - i) * 4)) & 15;
        buf[pos + i] = (nib < 10) ? (48 + nib) : (87 + nib);
    }
    return pos + 4;
}

static void set_hdr_raw(
    BatchReq *br,
    int64_t st_idx,
    int64_t hi,
    const int64_t *nbuf,
    int64_t nlen,
    const int64_t *vbuf,
    int64_t vlen
) {
    int64_t idx = st_idx * MAX_HDRS_PER_STREAM + hi;
    int64_t noff = idx * NAME_STRIDE;
    int64_t voff = idx * VAL_STRIDE;
    br->hdr_name_len[idx] = nlen;
    br->hdr_val_len[idx] = vlen;
    for (int64_t i = 0; i < nlen; ++i) {
        br->hdr_name_buf[noff + i] = nbuf[i];
    }
    for (int64_t i = 0; i < vlen; ++i) {
        br->hdr_val_buf[voff + i] = vbuf[i];
    }
    br->hdr_name_hash[idx] = hash_bytes(br->hdr_name_buf, noff, nlen);
    br->hdr_val_hash[idx] = hash_bytes(br->hdr_val_buf, voff, vlen);
}

static void gen_batch_requests(const StaticTable *st, int64_t batch_idx, BatchReq *br) {
    memset(br, 0, sizeof(*br));
    int64_t s = lcg_next((SEED_BASE + batch_idx * SEED_STRIDE) & M31);
    int64_t nb[NAME_STRIDE];
    int64_t vb[VAL_STRIDE];

    for (int64_t k = 0; k < STREAMS_PER_BATCH; ++k) {
        s = lcg_next(s);
        br->urgency[k] = (s >> 8) % 8;
        br->incremental[k] = (s >> 16) & 1;
        s = lcg_next(s);
        int64_t is_post = (s >> 12) & 1;
        int64_t n_hdrs = 6 + ((s >> 14) % 5);
        br->n_hdrs[k] = n_hdrs;
        s = lcg_next(s);
        br->body_len[k] = is_post ? (256 + ((s >> 8) % 512)) : (48 + ((s >> 8) % 144));

        /* H0: :method */
        int64_t m_idx = is_post ? 3 : 2;
        set_hdr_raw(br, k, 0, &st->name_buf[m_idx * NAME_STRIDE], st->name_len[m_idx],
                    &st->val_buf[m_idx * VAL_STRIDE], st->val_len[m_idx]);
        /* H1: :scheme */
        set_hdr_raw(br, k, 1, &st->name_buf[4 * NAME_STRIDE], st->name_len[4],
                    &st->val_buf[4 * VAL_STRIDE], st->val_len[4]);
        /* H2: :authority -> api-XX.edge.net (8 hot shards) */
        s = lcg_next(s);
        int64_t shard = (s >> 8) % 8;
        int64_t vp = 0;
        vb[vp++] = 'a'; vb[vp++] = 'p'; vb[vp++] = 'i'; vb[vp++] = '-';
        vp = write_ascii_2d(vb, vp, shard);
        vb[vp++] = '.'; vb[vp++] = 'e'; vb[vp++] = 'd'; vb[vp++] = 'g'; vb[vp++] = 'e';
        vb[vp++] = '.'; vb[vp++] = 'n'; vb[vp++] = 'e'; vb[vp++] = 't';
        set_hdr_raw(br, k, 2, &st->name_buf[0], st->name_len[0], vb, vp);

        /* H3: :path -> /v1/rXX/YYYY (hot/cold mix) */
        s = lcg_next(s);
        int64_t hot_path = ((s >> 8) % 10) < 7;
        int64_t bucket = (s >> 12) % 12;
        int64_t obj_id = hot_path ? ((s >> 16) % 16) : ((s >> 10) & 65535);
        vp = 0;
        vb[vp++] = '/'; vb[vp++] = 'v'; vb[vp++] = '1'; vb[vp++] = '/'; vb[vp++] = 'r';
        vp = write_ascii_2d(vb, vp, bucket);
        vb[vp++] = '/';
        vp = write_ascii_hex4(vb, vp, obj_id);
        set_hdr_raw(br, k, 3, &st->name_buf[1 * NAME_STRIDE], st->name_len[1], vb, vp);

        /* H4: content-type */
        s = lcg_next(s);
        int64_t ct_sel = (s >> 8) % 3;
        if (ct_sel < 2) {
            int64_t si = (ct_sel == 0) ? 10 : 11;
            set_hdr_raw(br, k, 4, &st->name_buf[si * NAME_STRIDE], st->name_len[si],
                        &st->val_buf[si * VAL_STRIDE], st->val_len[si]);
        } else {
            const char *oct = "application/octet-stream";
            int64_t ol = (int64_t)strlen(oct);
            for (int64_t j = 0; j < ol; ++j) vb[j] = (int64_t)(unsigned char)oct[j];
            set_hdr_raw(br, k, 4, &st->name_buf[10 * NAME_STRIDE], st->name_len[10], vb, ol);
        }

        /* H5: accept or accept-encoding or user-agent (static hit) */
        s = lcg_next(s);
        int64_t st_pick = (s >> 8) % 4;
        int64_t st_map[4] = {7, 8, 9, 12};
        int64_t sm = st_map[st_pick];
        set_hdr_raw(br, k, 5, &st->name_buf[sm * NAME_STRIDE], st->name_len[sm],
                    &st->val_buf[sm * VAL_STRIDE], st->val_len[sm]);

        /* H6..n_hdrs-1: mix of static-name dynamic-value & custom literal headers */
        for (int64_t hi = 6; hi < n_hdrs; ++hi) {
            s = lcg_next(s);
            int64_t mode = (s >> 8) % 3;
            if (mode == 0) {
                /* x-tenant-shard: t-XX (12 hot values) */
                int64_t tv = (s >> 12) % 12;
                vp = 0;
                vb[vp++] = 't'; vb[vp++] = '-';
                vp = write_ascii_2d(vb, vp, tv);
                set_hdr_raw(br, k, hi, &st->name_buf[15 * NAME_STRIDE], st->name_len[15], vb, vp);
            } else if (mode == 1) {
                /* x-trace-token: tr-XXXX (mostly unique -> literal or dynamic) */
                int64_t tok = (((s >> 10) % 10) < 4) ? ((s >> 14) % 24) : ((s >> 8) & 65535);
                vp = 0;
                vb[vp++] = 't'; vb[vp++] = 'r'; vb[vp++] = '-';
                vp = write_ascii_hex4(vb, vp, tok);
                set_hdr_raw(br, k, hi, &st->name_buf[14 * NAME_STRIDE], st->name_len[14], vb, vp);
            } else {
                /* custom x-hdr-XX: val-XXXX */
                int64_t cid = (s >> 10) % 10;
                int64_t np = 0;
                nb[np++] = 'x'; nb[np++] = '-'; nb[np++] = 'h'; nb[np++] = 'd'; nb[np++] = 'r'; nb[np++] = '-';
                np = write_ascii_2d(nb, np, cid);
                int64_t cv = (((s >> 14) % 10) < 6) ? ((s >> 16) % 20) : ((s >> 8) & 65535);
                vp = 0;
                vb[vp++] = 'v'; vb[vp++] = 'a'; vb[vp++] = 'l'; vb[vp++] = '-';
                vp = write_ascii_hex4(vb, vp, cv);
                set_hdr_raw(br, k, hi, nb, np, vb, vp);
            }
        }
    }
}

static int64_t body_byte_at(int64_t batch_idx, int64_t st_idx, int64_t pos) {
    return ((batch_idx * 37 + st_idx * 17 + pos * 13 + (pos >> 3)) ^ 90) & 255;
}

static void apply_encoder_stream(
    const StaticTable *st,
    QpackTable *dec_tbl,
    const int64_t *enc_buf,
    int64_t enc_len,
    int64_t *out_err
) {
    int64_t pos = 0;
    int64_t err = 0;
    int64_t nb[NAME_STRIDE];
    int64_t vb[VAL_STRIDE];
    while (pos < enc_len && err == 0) {
        int64_t b0 = enc_buf[pos];
        if ((b0 & 128) != 0) {
            /* Insert With Name Reference: 1 T NameIndex(6+) ValLen(7+) Val */
            int64_t is_static = (b0 >> 6) & 1;
            int64_t npos = pos;
            int64_t nidx = dec_pref_int(enc_buf, pos, enc_len, 6, &npos);
            int64_t vlen = dec_pref_int(enc_buf, npos, enc_len, 7, &pos);
            if (nidx < 0 || vlen < 0 || vlen > VAL_STRIDE || pos + vlen > enc_len) {
                err += 1;
                break;
            }
            for (int64_t i = 0; i < vlen; ++i) vb[i] = enc_buf[pos + i];
            pos += vlen;
            int64_t vh = hash_bytes(vb, 0, vlen);
            if (is_static) {
                if (nidx >= STATIC_COUNT) {
                    err += 1;
                    break;
                }
                qpack_table_insert(dec_tbl, st->name_buf, nidx * NAME_STRIDE, st->name_len[nidx],
                                   st->name_hash[nidx], vb, 0, vlen, vh);
            } else {
                int64_t abs_i = dec_tbl->insert_count - 1 - nidx;
                if (abs_i < dec_tbl->dropped_count || abs_i >= dec_tbl->insert_count) {
                    err += 1;
                    break;
                }
                int64_t slot = abs_i & DYN_MASK;
                int64_t nlen = dec_tbl->name_len[slot];
                for (int64_t i = 0; i < nlen; ++i) nb[i] = dec_tbl->name_buf[slot * NAME_STRIDE + i];
                qpack_table_insert(dec_tbl, nb, 0, nlen, dec_tbl->name_hash[slot], vb, 0, vlen, vh);
            }
        } else if ((b0 & 64) != 0) {
            /* Insert With Literal Name: 01 H=0 NameLen(5+) Name ValLen(7+) Val */
            int64_t npos = pos;
            int64_t nlen = dec_pref_int(enc_buf, pos, enc_len, 5, &npos);
            if (nlen < 0 || nlen > NAME_STRIDE || npos + nlen > enc_len) {
                err += 1;
                break;
            }
            for (int64_t i = 0; i < nlen; ++i) nb[i] = enc_buf[npos + i];
            npos += nlen;
            int64_t vlen = dec_pref_int(enc_buf, npos, enc_len, 7, &pos);
            if (vlen < 0 || vlen > VAL_STRIDE || pos + vlen > enc_len) {
                err += 1;
                break;
            }
            for (int64_t i = 0; i < vlen; ++i) vb[i] = enc_buf[pos + i];
            pos += vlen;
            qpack_table_insert(dec_tbl, nb, 0, nlen, hash_bytes(nb, 0, nlen),
                               vb, 0, vlen, hash_bytes(vb, 0, vlen));
        } else {
            /* Duplicate: 000 Index(5+) */
            int64_t npos = pos;
            int64_t ridx = dec_pref_int(enc_buf, pos, enc_len, 5, &npos);
            pos = npos;
            int64_t abs_i = dec_tbl->insert_count - 1 - ridx;
            if (ridx < 0 || abs_i < dec_tbl->dropped_count || abs_i >= dec_tbl->insert_count) {
                err += 1;
                break;
            }
            int64_t slot = abs_i & DYN_MASK;
            int64_t nlen = dec_tbl->name_len[slot];
            int64_t vlen = dec_tbl->val_len[slot];
            for (int64_t i = 0; i < nlen; ++i) nb[i] = dec_tbl->name_buf[slot * NAME_STRIDE + i];
            for (int64_t i = 0; i < vlen; ++i) vb[i] = dec_tbl->val_buf[slot * VAL_STRIDE + i];
            qpack_table_insert(dec_tbl, nb, 0, nlen, dec_tbl->name_hash[slot],
                               vb, 0, vlen, dec_tbl->val_hash[slot]);
        }
    }
    *out_err += err;
}

static int64_t verify_field_section(
    const StaticTable *st,
    const QpackTable *dec_tbl,
    const BatchReq *br,
    int64_t st_idx,
    const int64_t *buf,
    int64_t start,
    int64_t len,
    U64 *h_acc
) {
    int64_t pos = start;
    int64_t lim = start + len;
    int64_t err = 0;
    int64_t ric = dec_pref_int(buf, pos, lim, 8, &pos);
    int64_t dbase = dec_pref_int(buf, pos, lim, 7, &pos);
    if (ric < 0 || dbase != 0 || ric > dec_tbl->insert_count) {
        return 1;
    }
    int64_t base = ric;
    int64_t hi = 0;
    int64_t exp_hdrs = br->n_hdrs[st_idx];
    int64_t nb[NAME_STRIDE];
    int64_t vb[VAL_STRIDE];

    while (pos < lim && hi < exp_hdrs) {
        int64_t b0 = buf[pos];
        int64_t nlen = 0;
        int64_t vlen = 0;
        if ((b0 & 128) != 0) {
            /* Indexed Field Line: 1 T Index(6+) */
            int64_t is_static = (b0 >> 6) & 1;
            int64_t idx = dec_pref_int(buf, pos, lim, 6, &pos);
            if (idx < 0) {
                err += 1;
                break;
            }
            if (is_static) {
                if (idx >= STATIC_COUNT) { err += 1; break; }
                nlen = st->name_len[idx];
                vlen = st->val_len[idx];
                for (int64_t i = 0; i < nlen; ++i) nb[i] = st->name_buf[idx * NAME_STRIDE + i];
                for (int64_t i = 0; i < vlen; ++i) vb[i] = st->val_buf[idx * VAL_STRIDE + i];
            } else {
                int64_t abs_i = base - 1 - idx;
                if (abs_i < dec_tbl->dropped_count || abs_i >= dec_tbl->insert_count) { err += 1; break; }
                int64_t slot = abs_i & DYN_MASK;
                nlen = dec_tbl->name_len[slot];
                vlen = dec_tbl->val_len[slot];
                for (int64_t i = 0; i < nlen; ++i) nb[i] = dec_tbl->name_buf[slot * NAME_STRIDE + i];
                for (int64_t i = 0; i < vlen; ++i) vb[i] = dec_tbl->val_buf[slot * VAL_STRIDE + i];
            }
        } else if ((b0 & 64) != 0) {
            /* Literal With Name Reference: 01 N=0 T NameIdx(4+) ValLen(7+) Val */
            int64_t is_static = (b0 >> 4) & 1;
            int64_t nidx = dec_pref_int(buf, pos, lim, 4, &pos);
            vlen = dec_pref_int(buf, pos, lim, 7, &pos);
            if (nidx < 0 || vlen < 0 || vlen > VAL_STRIDE || pos + vlen > lim) { err += 1; break; }
            for (int64_t i = 0; i < vlen; ++i) vb[i] = buf[pos + i];
            pos += vlen;
            if (is_static) {
                if (nidx >= STATIC_COUNT) { err += 1; break; }
                nlen = st->name_len[nidx];
                for (int64_t i = 0; i < nlen; ++i) nb[i] = st->name_buf[nidx * NAME_STRIDE + i];
            } else {
                int64_t abs_i = base - 1 - nidx;
                if (abs_i < dec_tbl->dropped_count || abs_i >= dec_tbl->insert_count) { err += 1; break; }
                int64_t slot = abs_i & DYN_MASK;
                nlen = dec_tbl->name_len[slot];
                for (int64_t i = 0; i < nlen; ++i) nb[i] = dec_tbl->name_buf[slot * NAME_STRIDE + i];
            }
        } else {
            /* Literal With Literal Name: 001 N=0 H=0 NameLen(3+) Name ValLen(7+) Val */
            nlen = dec_pref_int(buf, pos, lim, 3, &pos);
            if (nlen < 0 || nlen > NAME_STRIDE || pos + nlen > lim) { err += 1; break; }
            for (int64_t i = 0; i < nlen; ++i) nb[i] = buf[pos + i];
            pos += nlen;
            vlen = dec_pref_int(buf, pos, lim, 7, &pos);
            if (vlen < 0 || vlen > VAL_STRIDE || pos + vlen > lim) { err += 1; break; }
            for (int64_t i = 0; i < vlen; ++i) vb[i] = buf[pos + i];
            pos += vlen;
        }

        int64_t exp_idx = st_idx * MAX_HDRS_PER_STREAM + hi;
        if (nlen != br->hdr_name_len[exp_idx] || vlen != br->hdr_val_len[exp_idx] ||
            !bytes_eq(nb, 0, br->hdr_name_buf, exp_idx * NAME_STRIDE, nlen) ||
            !bytes_eq(vb, 0, br->hdr_val_buf, exp_idx * VAL_STRIDE, vlen)) {
            err += 1;
        }
        *h_acc = fnv_i64(*h_acc, hash_bytes(nb, 0, nlen) ^ hash_bytes(vb, 0, vlen));
        hi += 1;
    }
    if (hi != exp_hdrs || pos != lim) {
        err += 1;
    }
    return err;
}

static void run_batch(
    const StaticTable *st,
    QpackTable *enc_tbl,
    QpackTable *dec_tbl,
    int64_t batch_idx,
    BenchSummary *sum,
    BatchReq *br,
    int64_t *send_buf,
    int64_t *recv_buf,
    int64_t *enc_stream_buf,
    int64_t *recv_enc_buf,
    int64_t *wire_buf,
    int64_t *dec_stream_buf
) {
    gen_batch_requests(st, batch_idx, br);

    int64_t send_len[STREAMS_PER_BATCH];
    int64_t enc_len = 0;
    int64_t field_buf[1024];

    /* Stage 1a: QPACK Encoder Stream pre-pass for all streams in the batch */
    for (int64_t k = 0; k < STREAMS_PER_BATCH; ++k) {
        int64_t nh = br->n_hdrs[k];
        sum->total_streams += 1;
        sum->total_headers += nh;
        for (int64_t hi = 0; hi < nh; ++hi) {
            int64_t idx = k * MAX_HDRS_PER_STREAM + hi;
            int64_t nlen = br->hdr_name_len[idx];
            int64_t vlen = br->hdr_val_len[idx];
            int64_t nhash = br->hdr_name_hash[idx];
            int64_t vhash = br->hdr_val_hash[idx];
            int64_t noff = idx * NAME_STRIDE;
            int64_t voff = idx * VAL_STRIDE;

            int64_t st_name = -1;
            int64_t st_exact = qpack_find_static(st, br->hdr_name_buf, noff, nlen, nhash,
                                                 br->hdr_val_buf, voff, vlen, vhash, &st_name);
            if (st_exact >= 0) {
                continue;
            }
            int64_t dyn_name = -1;
            int64_t dyn_exact = qpack_find_dyn(enc_tbl, br->hdr_name_buf, noff, nlen, nhash,
                                               br->hdr_val_buf, voff, vlen, vhash, &dyn_name);
            if (dyn_exact >= 0) {
                /* Duplicate if close to eviction window */
                if (dyn_exact - enc_tbl->dropped_count < 4 && enc_tbl->insert_count - enc_tbl->dropped_count > 12) {
                    int64_t ridx = enc_tbl->insert_count - 1 - dyn_exact;
                    enc_len = enc_pref_int(enc_stream_buf, enc_len, ridx, 5, 0);
                    int64_t slot = dyn_exact & DYN_MASK;
                    int64_t tmp_n[NAME_STRIDE];
                    int64_t tmp_v[VAL_STRIDE];
                    int64_t nl = enc_tbl->name_len[slot];
                    int64_t vl = enc_tbl->val_len[slot];
                    for (int64_t j = 0; j < nl; ++j) tmp_n[j] = enc_tbl->name_buf[slot * NAME_STRIDE + j];
                    for (int64_t j = 0; j < vl; ++j) tmp_v[j] = enc_tbl->val_buf[slot * VAL_STRIDE + j];
                    qpack_table_insert(enc_tbl, tmp_n, 0, nl, enc_tbl->name_hash[slot],
                                       tmp_v, 0, vl, enc_tbl->val_hash[slot]);
                    sum->dyn_dups += 1;
                }
                continue;
            }
            /* Insert into dynamic table if small enough & not a one-shot trace token */
            if (vlen <= 28 && (hi != nh - 1 || (k & 1) == 0)) {
                if (st_name >= 0) {
                    enc_len = enc_pref_int(enc_stream_buf, enc_len, st_name, 6, 192);
                    enc_len = enc_pref_int(enc_stream_buf, enc_len, vlen, 7, 0);
                    enc_len = write_lit_bytes(enc_stream_buf, enc_len, br->hdr_val_buf, voff, vlen);
                } else if (dyn_name >= 0) {
                    int64_t ridx = enc_tbl->insert_count - 1 - dyn_name;
                    enc_len = enc_pref_int(enc_stream_buf, enc_len, ridx, 6, 128);
                    enc_len = enc_pref_int(enc_stream_buf, enc_len, vlen, 7, 0);
                    enc_len = write_lit_bytes(enc_stream_buf, enc_len, br->hdr_val_buf, voff, vlen);
                } else {
                    enc_len = enc_pref_int(enc_stream_buf, enc_len, nlen, 5, 64);
                    enc_len = write_lit_bytes(enc_stream_buf, enc_len, br->hdr_name_buf, noff, nlen);
                    enc_len = enc_pref_int(enc_stream_buf, enc_len, vlen, 7, 0);
                    enc_len = write_lit_bytes(enc_stream_buf, enc_len, br->hdr_val_buf, voff, vlen);
                }
                qpack_table_insert(enc_tbl, br->hdr_name_buf, noff, nlen, nhash,
                                   br->hdr_val_buf, voff, vlen, vhash);
                sum->dyn_inserts += 1;
            }
        }

    }

    /* Stage 1b: Encode QPACK Field Sections + HTTP/3 HEADERS & DATA per stream */
    for (int64_t k = 0; k < STREAMS_PER_BATCH; ++k) {
        int64_t nh = br->n_hdrs[k];
        /* Encode QPACK Field Section with Base = RIC = enc_tbl->insert_count */
        int64_t ric = enc_tbl->insert_count;
        int64_t fp = 0;
        fp = enc_pref_int(field_buf, fp, ric, 8, 0);
        fp = enc_pref_int(field_buf, fp, 0, 7, 0);
        for (int64_t hi = 0; hi < nh; ++hi) {
            int64_t idx = k * MAX_HDRS_PER_STREAM + hi;
            int64_t nlen = br->hdr_name_len[idx];
            int64_t vlen = br->hdr_val_len[idx];
            int64_t nhash = br->hdr_name_hash[idx];
            int64_t vhash = br->hdr_val_hash[idx];
            int64_t noff = idx * NAME_STRIDE;
            int64_t voff = idx * VAL_STRIDE;

            int64_t st_name = -1;
            int64_t st_exact = qpack_find_static(st, br->hdr_name_buf, noff, nlen, nhash,
                                                 br->hdr_val_buf, voff, vlen, vhash, &st_name);
            if (st_exact >= 0) {
                fp = enc_pref_int(field_buf, fp, st_exact, 6, 192);
                sum->static_hits += 1;
            } else {
                int64_t dyn_name = -1;
                int64_t dyn_exact = qpack_find_dyn(enc_tbl, br->hdr_name_buf, noff, nlen, nhash,
                                                   br->hdr_val_buf, voff, vlen, vhash, &dyn_name);
                if (dyn_exact >= 0) {
                    int64_t ridx = ric - 1 - dyn_exact;
                    fp = enc_pref_int(field_buf, fp, ridx, 6, 128);
                    sum->dynamic_hits += 1;
                } else if (st_name >= 0) {
                    fp = enc_pref_int(field_buf, fp, st_name, 4, 80);
                    fp = enc_pref_int(field_buf, fp, vlen, 7, 0);
                    fp = write_lit_bytes(field_buf, fp, br->hdr_val_buf, voff, vlen);
                    sum->literal_hdrs += 1;
                } else if (dyn_name >= 0) {
                    int64_t ridx = ric - 1 - dyn_name;
                    fp = enc_pref_int(field_buf, fp, ridx, 4, 64);
                    fp = enc_pref_int(field_buf, fp, vlen, 7, 0);
                    fp = write_lit_bytes(field_buf, fp, br->hdr_val_buf, voff, vlen);
                    sum->literal_hdrs += 1;
                } else {
                    fp = enc_pref_int(field_buf, fp, nlen, 3, 32);
                    fp = write_lit_bytes(field_buf, fp, br->hdr_name_buf, noff, nlen);
                    fp = enc_pref_int(field_buf, fp, vlen, 7, 0);
                    fp = write_lit_bytes(field_buf, fp, br->hdr_val_buf, voff, vlen);
                    sum->literal_hdrs += 1;
                }
            }
        }

        /* Pack HTTP/3 HEADERS (0x01) + DATA (0x00) frames into stream k's send_buf */
        int64_t sb_off = k * STREAM_BUF_CAP;
        int64_t sp = 0;
        sp = enc_varint(send_buf, sb_off + sp, 1) - sb_off;
        sp = enc_varint(send_buf, sb_off + sp, fp) - sb_off;
        sp = write_lit_bytes(send_buf, sb_off + sp, field_buf, 0, fp) - sb_off;

        int64_t blen = br->body_len[k];
        sp = enc_varint(send_buf, sb_off + sp, 0) - sb_off;
        sp = enc_varint(send_buf, sb_off + sp, blen) - sb_off;
        for (int64_t j = 0; j < blen; ++j) {
            send_buf[sb_off + sp + j] = body_byte_at(batch_idx, k, j);
        }
        sp += blen;
        send_len[k] = sp;
    }

    /* Stage 2: QUIC Stream Multiplexing & RFC 9218 Priority Packet Scheduler */
    int64_t enc_sent = 0;
    int64_t st_sent[STREAMS_PER_BATCH];
    int64_t st_win[STREAMS_PER_BATCH];
    int64_t rr_cur[8];
    for (int64_t k = 0; k < STREAMS_PER_BATCH; ++k) {
        st_sent[k] = 0;
        st_win[k] = STREAM_INIT_WIN;
    }
    for (int64_t u = 0; u < 8; ++u) rr_cur[u] = 0;

    int64_t conn_win = CONN_INIT_WIN;
    int64_t wire_pos = 0;
    int64_t pkt_count = 0;
    int64_t frame_count = 0;

    for (;;) {
        int64_t remaining = (enc_len - enc_sent);
        for (int64_t k = 0; k < STREAMS_PER_BATCH; ++k) {
            remaining += (send_len[k] - st_sent[k]);
        }
        if (remaining <= 0) {
            break;
        }

        int64_t pkt_hdr_pos = wire_pos;
        wire_pos += 4; /* Reserve 4-byte packet length/seq header */
        int64_t pkt_rem = QUIC_MTU - 4;
        int64_t pkt_frames = 0;

        /* 1) Highest priority: QPACK Encoder Stream (stream_id = 2) */
        if (enc_sent < enc_len && pkt_rem > 16) {
            int64_t avail = enc_len - enc_sent;
            int64_t max_pay = pkt_rem - 12;
            int64_t take = (avail < max_pay) ? avail : max_pay;
            int64_t fin = (enc_sent + take == enc_len) ? 1 : 0;
            int64_t ftype = 14 | fin;
            int64_t f0 = wire_pos;
            wire_buf[wire_pos++] = ftype;
            wire_pos = enc_varint(wire_buf, wire_pos, 2);
            wire_pos = enc_varint(wire_buf, wire_pos, enc_sent);
            wire_pos = enc_varint(wire_buf, wire_pos, take);
            wire_pos = write_lit_bytes(wire_buf, wire_pos, enc_stream_buf, enc_sent, take);
            enc_sent += take;
            pkt_rem -= (wire_pos - f0);
            pkt_frames += 1;
        }

        /* 2) Request streams by urgency 0..7 (non-inc drain, inc round-robin) */
        for (int64_t u = 0; u < 8 && pkt_rem > 20 && conn_win > 0; ++u) {
            /* Non-incremental streams at urgency u */
            for (int64_t k = 0; k < STREAMS_PER_BATCH && pkt_rem > 20 && conn_win > 0; ++k) {
                if (br->urgency[k] == u && br->incremental[k] == 0 && st_sent[k] < send_len[k]) {
                    int64_t sw = st_win[k] - st_sent[k];
                    if (sw <= 0) continue;
                    int64_t avail = send_len[k] - st_sent[k];
                    int64_t max_pay = pkt_rem - 14;
                    int64_t take = avail;
                    if (take > max_pay) take = max_pay;
                    if (take > sw) take = sw;
                    if (take > conn_win) take = conn_win;
                    if (take <= 0) continue;

                    int64_t fin = (st_sent[k] + take == send_len[k]) ? 1 : 0;
                    int64_t f0 = wire_pos;
                    wire_buf[wire_pos++] = 14 | fin;
                    wire_pos = enc_varint(wire_buf, wire_pos, k * 4);
                    wire_pos = enc_varint(wire_buf, wire_pos, st_sent[k]);
                    wire_pos = enc_varint(wire_buf, wire_pos, take);
                    wire_pos = write_lit_bytes(wire_buf, wire_pos, send_buf, k * STREAM_BUF_CAP + st_sent[k], take);
                    st_sent[k] += take;
                    conn_win -= take;
                    pkt_rem -= (wire_pos - f0);
                    pkt_frames += 1;
                }
            }
            /* Incremental streams at urgency u: round-robin slices */
            for (int64_t step = 0; step < STREAMS_PER_BATCH && pkt_rem > 20 && conn_win > 0; ++step) {
                int64_t k = (rr_cur[u] + step) % STREAMS_PER_BATCH;
                if (br->urgency[k] == u && br->incremental[k] == 1 && st_sent[k] < send_len[k]) {
                    int64_t sw = st_win[k] - st_sent[k];
                    if (sw <= 0) continue;
                    int64_t avail = send_len[k] - st_sent[k];
                    int64_t max_pay = pkt_rem - 14;
                    int64_t take = avail;
                    if (take > INC_SLICE) take = INC_SLICE;
                    if (take > max_pay) take = max_pay;
                    if (take > sw) take = sw;
                    if (take > conn_win) take = conn_win;
                    if (take <= 0) continue;

                    int64_t fin = (st_sent[k] + take == send_len[k]) ? 1 : 0;
                    int64_t f0 = wire_pos;
                    wire_buf[wire_pos++] = 14 | fin;
                    wire_pos = enc_varint(wire_buf, wire_pos, k * 4);
                    wire_pos = enc_varint(wire_buf, wire_pos, st_sent[k]);
                    wire_pos = enc_varint(wire_buf, wire_pos, take);
                    wire_pos = write_lit_bytes(wire_buf, wire_pos, send_buf, k * STREAM_BUF_CAP + st_sent[k], take);
                    st_sent[k] += take;
                    conn_win -= take;
                    pkt_rem -= (wire_pos - f0);
                    pkt_frames += 1;
                    rr_cur[u] = (k + 1) % STREAMS_PER_BATCH;
                }
            }
        }

        if (pkt_frames == 0) {
            /* Flow-control stall: revert reserved packet header & grant credit refill */
            wire_pos = pkt_hdr_pos;
            conn_win += CONN_INIT_WIN;
            for (int64_t k = 0; k < STREAMS_PER_BATCH; ++k) {
                if (st_sent[k] < send_len[k] && st_win[k] <= st_sent[k]) {
                    st_win[k] += STREAM_INIT_WIN;
                }
            }
            sum->fc_refills += 1;
        } else {
            int64_t pkt_body_len = wire_pos - (pkt_hdr_pos + 4);
            wire_buf[pkt_hdr_pos] = (pkt_count >> 8) & 255;
            wire_buf[pkt_hdr_pos + 1] = pkt_count & 255;
            wire_buf[pkt_hdr_pos + 2] = (pkt_body_len >> 8) & 255;
            wire_buf[pkt_hdr_pos + 3] = pkt_body_len & 255;
            pkt_count += 1;
            frame_count += pkt_frames;
        }
    }

    sum->total_packets += pkt_count;
    sum->total_frames += frame_count;
    sum->wire_bytes += wire_pos;

    /* Stage 3: Receiver QUIC Demultiplexer & Stream Reassembly */
    int64_t recv_len[STREAMS_PER_BATCH];
    int64_t recv_fin[STREAMS_PER_BATCH];
    for (int64_t k = 0; k < STREAMS_PER_BATCH; ++k) {
        recv_len[k] = 0;
        recv_fin[k] = 0;
    }
    int64_t recv_enc_len = 0;
    int64_t rp = 0;
    int64_t parsed_pkts = 0;
    while (rp + 4 <= wire_pos) {
        int64_t plen = (wire_buf[rp + 2] << 8) | wire_buf[rp + 3];
        rp += 4;
        int64_t pend = rp + plen;
        if (pend > wire_pos) {
            sum->verify_err += 1;
            break;
        }
        parsed_pkts += 1;
        while (rp < pend) {
            int64_t ftype = wire_buf[rp++];
            int64_t fin = ftype & 1;
            int64_t sid = dec_varint(wire_buf, rp, pend, &rp);
            int64_t off = dec_varint(wire_buf, rp, pend, &rp);
            int64_t flen = dec_varint(wire_buf, rp, pend, &rp);
            if (sid < 0 || off < 0 || flen < 0 || rp + flen > pend) {
                sum->verify_err += 1;
                rp = pend;
                break;
            }
            if (sid == 2) {
                for (int64_t j = 0; j < flen; ++j) {
                    recv_enc_buf[off + j] = wire_buf[rp + j];
                }
                if (off + flen > recv_enc_len) recv_enc_len = off + flen;
            } else {
                int64_t k = sid >> 2;
                if (k < 0 || k >= STREAMS_PER_BATCH || off + flen > STREAM_BUF_CAP) {
                    sum->verify_err += 1;
                } else {
                    for (int64_t j = 0; j < flen; ++j) {
                        recv_buf[k * STREAM_BUF_CAP + off + j] = wire_buf[rp + j];
                    }
                    if (off + flen > recv_len[k]) recv_len[k] = off + flen;
                    if (fin) recv_fin[k] = 1;
                }
            }
            rp += flen;
        }
    }
    if (parsed_pkts != pkt_count || recv_enc_len != enc_len) {
        sum->verify_err += 1;
    }

    /* Stage 4: Apply QPACK Encoder Stream on Decoder & Verify Table Parity */
    apply_encoder_stream(st, dec_tbl, recv_enc_buf, recv_enc_len, &sum->verify_err);
    if (dec_tbl->insert_count != enc_tbl->insert_count ||
        dec_tbl->dropped_count != enc_tbl->dropped_count ||
        dec_tbl->size != enc_tbl->size) {
        sum->verify_err += 1;
    }

    /* Stage 5: Parse HTTP/3 HEADERS & DATA frames, QPACK decode, emit Decoder Stream ACKs */
    int64_t dec_stream_len = 0;
    for (int64_t k = 0; k < STREAMS_PER_BATCH; ++k) {
        if (recv_len[k] != send_len[k] || recv_fin[k] != 1) {
            sum->verify_err += 1;
            continue;
        }
        int64_t base_off = k * STREAM_BUF_CAP;
        int64_t lim = base_off + recv_len[k];
        int64_t p = base_off;

        int64_t ht = dec_varint(recv_buf, p, lim, &p);
        int64_t hl = dec_varint(recv_buf, p, lim, &p);
        if (ht != 1 || hl < 0 || p + hl > lim) {
            sum->verify_err += 1;
            continue;
        }
        sum->verify_err += verify_field_section(st, dec_tbl, br, k, recv_buf, p, hl, &sum->h);
        p += hl;

        /* Emit QPACK Decoder Stream Section Acknowledgment (1 + 7-bit stream_id) */
        dec_stream_len = enc_pref_int(dec_stream_buf, dec_stream_len, k * 4, 7, 128);

        int64_t dt = dec_varint(recv_buf, p, lim, &p);
        int64_t dl = dec_varint(recv_buf, p, lim, &p);
        if (dt != 0 || dl != br->body_len[k] || p + dl != lim) {
            sum->verify_err += 1;
            continue;
        }
        int64_t body_h = 0;
        for (int64_t j = 0; j < dl; ++j) {
            int64_t got = recv_buf[p + j];
            int64_t exp = body_byte_at(batch_idx, k, j);
            if (got != exp) sum->verify_err += 1;
            body_h = ((body_h * 33) ^ got) & M31;
        }
        sum->h = fnv_i64(sum->h, body_h);
    }

    /* Decode QPACK Decoder Stream ACKs on encoder side */
    int64_t dp = 0;
    int64_t ack_count = 0;
    while (dp < dec_stream_len) {
        int64_t sid = dec_pref_int(dec_stream_buf, dp, dec_stream_len, 7, &dp);
        if (sid < 0 || (sid & 3) != 0) {
            sum->verify_err += 1;
            break;
        }
        ack_count += 1;
    }
    if (ack_count != STREAMS_PER_BATCH) {
        sum->verify_err += 1;
    }
    enc_tbl->known_rcvd = enc_tbl->insert_count;

    sum->h = fnv_i64(sum->h, wire_pos);
    sum->h = fnv_i64(sum->h, pkt_count);
    sum->h = fnv_i64(sum->h, frame_count);
    sum->h = fnv_i64(sum->h, enc_tbl->insert_count);
    sum->h = fnv_i64(sum->h, enc_tbl->size);
    sum->h = fnv_i64(sum->h, hash_bytes(wire_buf, 0, wire_pos));
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) return 0;
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int64_t d = (int64_t)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) return 0;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) return v;
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_batches = (int64_t)BASE_BATCHES * scale;

    StaticTable st = build_static_table();
    QpackTable *enc_tbl = (QpackTable *)malloc(sizeof(QpackTable));
    QpackTable *dec_tbl = (QpackTable *)malloc(sizeof(QpackTable));
    BatchReq *br = (BatchReq *)malloc(sizeof(BatchReq));
    int64_t *send_buf = (int64_t *)malloc((size_t)(STREAMS_PER_BATCH * STREAM_BUF_CAP) * sizeof(int64_t));
    int64_t *recv_buf = (int64_t *)malloc((size_t)(STREAMS_PER_BATCH * STREAM_BUF_CAP) * sizeof(int64_t));
    int64_t *enc_stream_buf = (int64_t *)malloc((size_t)ENC_BUF_CAP * sizeof(int64_t));
    int64_t *recv_enc_buf = (int64_t *)malloc((size_t)ENC_BUF_CAP * sizeof(int64_t));
    int64_t *wire_buf = (int64_t *)malloc((size_t)WIRE_BUF_CAP * sizeof(int64_t));
    int64_t *dec_stream_buf = (int64_t *)malloc((size_t)256 * sizeof(int64_t));
    if (!enc_tbl || !dec_tbl || !br || !send_buf || !recv_buf || !enc_stream_buf ||
        !recv_enc_buf || !wire_buf || !dec_stream_buf) {
        fprintf(stderr, "oom\n");
        return 2;
    }

    qpack_table_init(enc_tbl);
    qpack_table_init(dec_tbl);

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t b = 0; b < total_batches; ++b) {
        run_batch(&st, enc_tbl, dec_tbl, b, &sum, br, send_buf, recv_buf,
                  enc_stream_buf, recv_enc_buf, wire_buf, dec_stream_buf);
    }
    sum.dyn_evictions = enc_tbl->evictions;

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_batches);
    hf = fnv_i64(hf, sum.total_streams);
    hf = fnv_i64(hf, sum.total_headers);
    hf = fnv_i64(hf, sum.static_hits);
    hf = fnv_i64(hf, sum.dynamic_hits);
    hf = fnv_i64(hf, sum.dyn_inserts);
    hf = fnv_i64(hf, sum.dyn_dups);
    hf = fnv_i64(hf, sum.dyn_evictions);
    hf = fnv_i64(hf, sum.total_packets);
    hf = fnv_i64(hf, sum.total_frames);
    hf = fnv_i64(hf, sum.wire_bytes);
    hf = fnv_i64(hf, sum.fc_refills);

    int64_t ok = (sum.verify_err == 0 && sum.total_streams == total_batches * STREAMS_PER_BATCH &&
                  sum.static_hits > 0 && sum.dynamic_hits > 0 && sum.dyn_inserts > 0 &&
                  sum.total_packets > 0 && enc_tbl->known_rcvd == enc_tbl->insert_count)
                     ? 1
                     : 0;

    printf(
        "net_http3_qpack_stream_mux scale=%" PRId64 " batches=%" PRId64
        " streams=%" PRId64 " headers=%" PRId64 " sh=%" PRId64 " dh=%" PRId64 " lit=%" PRId64
        " ins=%" PRId64 " dup=%" PRId64 " evict=%" PRId64
        " pkts=%" PRId64 " frames=%" PRId64 " wire=%" PRId64 " fc=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_batches,
        sum.total_streams,
        sum.total_headers,
        sum.static_hits,
        sum.dynamic_hits,
        sum.literal_hdrs,
        sum.dyn_inserts,
        sum.dyn_dups,
        sum.dyn_evictions,
        sum.total_packets,
        sum.total_frames,
        sum.wire_bytes,
        sum.fc_refills,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(dec_stream_buf);
    free(wire_buf);
    free(recv_enc_buf);
    free(enc_stream_buf);
    free(recv_buf);
    free(send_buf);
    free(br);
    free(dec_tbl);
    free(enc_tbl);

    return ok ? 0 : 1;
}
