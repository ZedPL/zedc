/*
 * CleverNet-Spec QUIC RFC 9000 + QPACK + HTTP/3 Packet & Stream Engine Benchmark (C99 Reference).
 *
 * Replicates cleverlang/clevernet/BENCHMARKS.md ("Every answer different": 8 rotating dynamic-header
 * routes over QUIC 1-RTT packets). Exercises RFC 9000 1/2/4/8-byte variable-length integers, QUIC
 * short-header packet framing, RFC 9001 ChaCha20 header protection & RFC 8439 ChaCha20-Poly1305 AEAD
 * packet encryption/decryption, RFC 9204 QPACK static-table & dynamic literal header coding, and
 * RFC 9114 HTTP/3 HEADERS/DATA frame dispatch over N * 4096 packets (1x: N=1, 8x: N=8).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;
static const char HEX[] = "0123456789abcdef";

static const uint8_t DCID[8] = {0x83, 0x94, 0xC8, 0xF0, 0x3E, 0x51, 0x57, 0x08};

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint32_t load_le32(const uint8_t *b, int off) {
    return ((uint32_t)b[off])
        | ((uint32_t)b[off + 1] << 8)
        | ((uint32_t)b[off + 2] << 16)
        | ((uint32_t)b[off + 3] << 24);
}

static inline void store_le32(uint8_t *b, int off, uint32_t v) {
    b[off] = (uint8_t)(v & 0xFFu);
    b[off + 1] = (uint8_t)((v >> 8) & 0xFFu);
    b[off + 2] = (uint8_t)((v >> 16) & 0xFFu);
    b[off + 3] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline uint32_t rotl32(uint32_t x, int n) {
    return (x << n) | (x >> (32 - n));
}

static inline void qr(uint32_t *x, int a, int b, int c, int d) {
    x[a] += x[b]; x[d] = rotl32(x[d] ^ x[a], 16);
    x[c] += x[d]; x[b] = rotl32(x[b] ^ x[c], 12);
    x[a] += x[b]; x[d] = rotl32(x[d] ^ x[a], 8);
    x[c] += x[d]; x[b] = rotl32(x[b] ^ x[c], 7);
}

static void chacha20_block(const uint32_t kw[8], uint32_t counter, const uint8_t nonce[12],
                           uint8_t out[64]) {
    uint32_t st[16];
    uint32_t x[16];
    st[0] = 0x61707865u; st[1] = 0x3320646Eu; st[2] = 0x79622D32u; st[3] = 0x6B206574u;
    for (int i = 0; i < 8; i++) {
        st[4 + i] = kw[i];
    }
    st[12] = counter;
    st[13] = load_le32(nonce, 0);
    st[14] = load_le32(nonce, 4);
    st[15] = load_le32(nonce, 8);
    for (int i = 0; i < 16; i++) {
        x[i] = st[i];
    }
    for (int r = 0; r < 10; r++) {
        qr(x, 0, 4, 8, 12); qr(x, 1, 5, 9, 13); qr(x, 2, 6, 10, 14); qr(x, 3, 7, 11, 15);
        qr(x, 0, 5, 10, 15); qr(x, 1, 6, 11, 12); qr(x, 2, 7, 8, 13); qr(x, 3, 4, 9, 14);
    }
    for (int i = 0; i < 16; i++) {
        store_le32(out, i * 4, x[i] + st[i]);
    }
}

typedef struct {
    int64_t r0, r1, r2, r3, r4;
    int64_t s1, s2, s3, s4;
    int64_t h0, h1, h2, h3, h4;
    int64_t pad0, pad1, pad2, pad3;
} PolyState;

static void poly_init(PolyState *p, const uint8_t otk[32]) {
    p->r0 = (int64_t)(load_le32(otk, 0) & 0x03FFFFFFu);
    p->r1 = (int64_t)((load_le32(otk, 3) >> 2) & 0x03FFFF03u);
    p->r2 = (int64_t)((load_le32(otk, 6) >> 4) & 0x03FFC0FFu);
    p->r3 = (int64_t)((load_le32(otk, 9) >> 6) & 0x03F03FFFu);
    p->r4 = (int64_t)((load_le32(otk, 12) >> 8) & 0x000FFFFFu);
    p->s1 = p->r1 * 5; p->s2 = p->r2 * 5; p->s3 = p->r3 * 5; p->s4 = p->r4 * 5;
    p->h0 = 0; p->h1 = 0; p->h2 = 0; p->h3 = 0; p->h4 = 0;
    p->pad0 = (int64_t)load_le32(otk, 16);
    p->pad1 = (int64_t)load_le32(otk, 20);
    p->pad2 = (int64_t)load_le32(otk, 24);
    p->pad3 = (int64_t)load_le32(otk, 28);
}

static void poly_block16(PolyState *p, const uint8_t blk[16]) {
    int64_t h0 = p->h0 + (int64_t)(load_le32(blk, 0) & 0x03FFFFFFu);
    int64_t h1 = p->h1 + (int64_t)((load_le32(blk, 3) >> 2) & 0x03FFFFFFu);
    int64_t h2 = p->h2 + (int64_t)((load_le32(blk, 6) >> 4) & 0x03FFFFFFu);
    int64_t h3 = p->h3 + (int64_t)((load_le32(blk, 9) >> 6) & 0x03FFFFFFu);
    int64_t h4 = p->h4 + (int64_t)((load_le32(blk, 12) >> 8) | 0x01000000u);

    int64_t d0 = h0 * p->r0 + h1 * p->s4 + h2 * p->s3 + h3 * p->s2 + h4 * p->s1;
    int64_t d1 = h0 * p->r1 + h1 * p->r0 + h2 * p->s4 + h3 * p->s3 + h4 * p->s2;
    int64_t d2 = h0 * p->r2 + h1 * p->r1 + h2 * p->r0 + h3 * p->s4 + h4 * p->s3;
    int64_t d3 = h0 * p->r3 + h1 * p->r2 + h2 * p->r1 + h3 * p->r0 + h4 * p->s4;
    int64_t d4 = h0 * p->r4 + h1 * p->r3 + h2 * p->r2 + h3 * p->r1 + h4 * p->r0;

    int64_t c = d0 >> 26; h0 = d0 & 0x03FFFFFF; d1 += c;
    c = d1 >> 26; h1 = d1 & 0x03FFFFFF; d2 += c;
    c = d2 >> 26; h2 = d2 & 0x03FFFFFF; d3 += c;
    c = d3 >> 26; h3 = d3 & 0x03FFFFFF; d4 += c;
    c = d4 >> 26; h4 = d4 & 0x03FFFFFF; h0 += c * 5;
    c = h0 >> 26; h0 = h0 & 0x03FFFFFF; h1 += c;

    p->h0 = h0; p->h1 = h1; p->h2 = h2; p->h3 = h3; p->h4 = h4;
}

static void poly_update_padded(PolyState *p, const uint8_t *data, int len) {
    uint8_t blk[16];
    int pos = 0;
    while (pos < len) {
        for (int i = 0; i < 16; i++) {
            blk[i] = (pos + i < len) ? data[pos + i] : 0;
        }
        poly_block16(p, blk);
        pos += 16;
    }
}

static void poly_finish(const PolyState *p, uint8_t tag[16]) {
    int64_t h0 = p->h0, h1 = p->h1, h2 = p->h2, h3 = p->h3, h4 = p->h4;
    int64_t c = h1 >> 26; h1 &= 0x03FFFFFF; h2 += c;
    c = h2 >> 26; h2 &= 0x03FFFFFF; h3 += c;
    c = h3 >> 26; h3 &= 0x03FFFFFF; h4 += c;
    c = h4 >> 26; h4 &= 0x03FFFFFF; h0 += c * 5;
    c = h0 >> 26; h0 &= 0x03FFFFFF; h1 += c;

    int64_t g0 = h0 + 5; c = g0 >> 26; g0 &= 0x03FFFFFF;
    int64_t g1 = h1 + c; c = g1 >> 26; g1 &= 0x03FFFFFF;
    int64_t g2 = h2 + c; c = g2 >> 26; g2 &= 0x03FFFFFF;
    int64_t g3 = h3 + c; c = g3 >> 26; g3 &= 0x03FFFFFF;
    int64_t g4 = h4 + c - 67108864;
    if (g4 >= 0) {
        h0 = g0; h1 = g1; h2 = g2; h3 = g3; h4 = g4;
    }

    int64_t f0 = ((h0) | (h1 << 26)) & 0xFFFFFFFFLL;
    int64_t f1 = ((h1 >> 6) | (h2 << 20)) & 0xFFFFFFFFLL;
    int64_t f2 = ((h2 >> 12) | (h3 << 14)) & 0xFFFFFFFFLL;
    int64_t f3 = ((h3 >> 18) | (h4 << 8)) & 0xFFFFFFFFLL;

    f0 += p->pad0; f1 += p->pad1 + (f0 >> 32);
    f2 += p->pad2 + (f1 >> 32); f3 += p->pad3 + (f2 >> 32);
    store_le32(tag, 0, (uint32_t)(f0 & 0xFFFFFFFFLL));
    store_le32(tag, 4, (uint32_t)(f1 & 0xFFFFFFFFLL));
    store_le32(tag, 8, (uint32_t)(f2 & 0xFFFFFFFFLL));
    store_le32(tag, 12, (uint32_t)(f3 & 0xFFFFFFFFLL));
}

static void poly_aead_tag(const uint8_t otk[32], const uint8_t *aad, int aad_len,
                          const uint8_t *ct, int ct_len, uint8_t tag[16]) {
    PolyState ps;
    poly_init(&ps, otk);
    poly_update_padded(&ps, aad, aad_len);
    poly_update_padded(&ps, ct, ct_len);
    uint8_t lens[16] = {0};
    store_le32(lens, 0, (uint32_t)aad_len);
    store_le32(lens, 8, (uint32_t)ct_len);
    poly_block16(&ps, lens);
    poly_finish(&ps, tag);
}

static void make_nonce(const uint8_t iv[12], uint64_t pn, uint8_t nonce[12]) {
    for (int i = 0; i < 12; i++) {
        nonce[i] = iv[i];
    }
    for (int i = 0; i < 8; i++) {
        nonce[11 - i] ^= (uint8_t)((pn >> (i * 8)) & 0xFFu);
    }
}

static void chacha20_xor(const uint32_t kw[8], const uint8_t nonce[12],
                         const uint8_t *in, uint8_t *out, int len) {
    uint8_t ks[64];
    int pos = 0;
    uint32_t ctr = 1;
    while (pos < len) {
        chacha20_block(kw, ctr, nonce, ks);
        int chunk = (len - pos < 64) ? (len - pos) : 64;
        for (int i = 0; i < chunk; i++) {
            out[pos + i] = (uint8_t)(in[pos + i] ^ ks[i]);
        }
        pos += chunk;
        ctr++;
    }
}

static int varint_encode(uint8_t *buf, int pos, uint64_t v) {
    if (v < 64ULL) {
        buf[pos] = (uint8_t)v;
        return pos + 1;
    } else if (v < 16384ULL) {
        buf[pos] = (uint8_t)(0x40u | ((v >> 8) & 0x3Fu));
        buf[pos + 1] = (uint8_t)(v & 0xFFu);
        return pos + 2;
    } else if (v < 1073741824ULL) {
        buf[pos] = (uint8_t)(0x80u | ((v >> 24) & 0x3Fu));
        buf[pos + 1] = (uint8_t)((v >> 16) & 0xFFu);
        buf[pos + 2] = (uint8_t)((v >> 8) & 0xFFu);
        buf[pos + 3] = (uint8_t)(v & 0xFFu);
        return pos + 4;
    } else {
        buf[pos] = (uint8_t)(0xC0u | ((v >> 56) & 0x3Fu));
        buf[pos + 1] = (uint8_t)((v >> 48) & 0xFFu);
        buf[pos + 2] = (uint8_t)((v >> 40) & 0xFFu);
        buf[pos + 3] = (uint8_t)((v >> 32) & 0xFFu);
        buf[pos + 4] = (uint8_t)((v >> 24) & 0xFFu);
        buf[pos + 5] = (uint8_t)((v >> 16) & 0xFFu);
        buf[pos + 6] = (uint8_t)((v >> 8) & 0xFFu);
        buf[pos + 7] = (uint8_t)(v & 0xFFu);
        return pos + 8;
    }
}

static int varint_decode(const uint8_t *buf, int pos, uint64_t *val_out) {
    uint8_t b0 = buf[pos];
    int tag = b0 >> 6;
    uint64_t v = (uint64_t)(b0 & 0x3Fu);
    if (tag == 0) {
        *val_out = v;
        return pos + 1;
    } else if (tag == 1) {
        *val_out = (v << 8) | (uint64_t)buf[pos + 1];
        return pos + 2;
    } else if (tag == 2) {
        *val_out = (v << 24) | ((uint64_t)buf[pos + 1] << 16)
            | ((uint64_t)buf[pos + 2] << 8) | (uint64_t)buf[pos + 3];
        return pos + 4;
    } else {
        *val_out = (v << 56) | ((uint64_t)buf[pos + 1] << 48)
            | ((uint64_t)buf[pos + 2] << 40) | ((uint64_t)buf[pos + 3] << 32)
            | ((uint64_t)buf[pos + 4] << 24) | ((uint64_t)buf[pos + 5] << 16)
            | ((uint64_t)buf[pos + 6] << 8) | (uint64_t)buf[pos + 7];
        return pos + 8;
    }
}

static int write_hex4(uint8_t *buf, int pos, uint32_t v) {
    buf[pos] = (uint8_t)HEX[(v >> 12) & 15u];
    buf[pos + 1] = (uint8_t)HEX[(v >> 8) & 15u];
    buf[pos + 2] = (uint8_t)HEX[(v >> 4) & 15u];
    buf[pos + 3] = (uint8_t)HEX[v & 15u];
    return pos + 4;
}

static int build_request_stream(uint8_t *pt, uint64_t stream_id, uint64_t stream_off,
                                int route, int pkt_idx) {
    int p = 0;
    uint64_t ftype = (stream_off > 0) ? 0x0FULL : 0x0BULL;
    p = varint_encode(pt, p, ftype);
    p = varint_encode(pt, p, stream_id);
    if (stream_off > 0) {
        p = varint_encode(pt, p, stream_off);
    }
    p = varint_encode(pt, p, 27ULL);
    /* HTTP/3 HEADERS frame (0x01, len 19) */
    p = varint_encode(pt, p, 1ULL);
    p = varint_encode(pt, p, 19ULL);
    pt[p++] = 0x00; pt[p++] = 0x00; /* QPACK RIC=0, DeltaBase=0 */
    pt[p++] = 0xD1; /* :method GET (static 17) */
    pt[p++] = 0xD7; /* :scheme https (static 23) */
    pt[p++] = 0x51; pt[p++] = 0x03; pt[p++] = '/'; pt[p++] = 'r'; pt[p++] = (uint8_t)('0' + route);
    pt[p++] = 0x24; pt[p++] = 'x'; pt[p++] = '-'; pt[p++] = 'i'; pt[p++] = 'd';
    pt[p++] = 0x04;
    p = write_hex4(pt, p, (uint32_t)(pkt_idx & 0xFFFF));
    /* HTTP/3 DATA frame (0x00, len 4) */
    p = varint_encode(pt, p, 0ULL);
    p = varint_encode(pt, p, 4ULL);
    pt[p++] = (uint8_t)(0x61 + route);
    pt[p++] = (uint8_t)(0x30 + (pkt_idx & 3));
    pt[p++] = (uint8_t)(pkt_idx & 0xFF);
    pt[p++] = (uint8_t)((pkt_idx >> 8) & 0xFF);
    return p;
}

static int seal_quic_1rtt(const uint32_t kw[8], const uint32_t hp_w[8], const uint8_t iv[12],
                          int key_phase, uint64_t pn, const uint8_t *pt, int pt_len,
                          uint8_t *pkt) {
    pkt[0] = (uint8_t)(0x40u | ((uint32_t)(key_phase & 1) << 2) | 1u);
    for (int i = 0; i < 8; i++) {
        pkt[1 + i] = DCID[i];
    }
    pkt[9] = (uint8_t)((pn >> 8) & 0xFFu);
    pkt[10] = (uint8_t)(pn & 0xFFu);
    int hdr_len = 11;

    uint8_t nonce[12];
    uint8_t ks0[64];
    make_nonce(iv, pn, nonce);
    chacha20_block(kw, 0u, nonce, ks0);
    chacha20_xor(kw, nonce, pt, pkt + hdr_len, pt_len);
    poly_aead_tag(ks0, pkt, hdr_len, pkt + hdr_len, pt_len, pkt + hdr_len + pt_len);

    /* ChaCha20 Header Protection (RFC 9001 Section 5.4.4), sample at pn_off + 4 = 13 */
    uint8_t hp_mask[64];
    uint32_t hp_ctr = load_le32(pkt, 13);
    chacha20_block(hp_w, hp_ctr, pkt + 17, hp_mask);
    pkt[0] ^= (uint8_t)(hp_mask[0] & 0x1Fu);
    pkt[9] ^= hp_mask[1];
    pkt[10] ^= hp_mask[2];
    return hdr_len + pt_len + 16;
}

static int open_quic_1rtt(const uint32_t kw[8], const uint32_t hp_w[8], const uint8_t iv[12],
                          uint8_t *pkt, int pkt_len, uint64_t pn_base, uint8_t *pt_out) {
    uint8_t hp_mask[64];
    uint32_t hp_ctr = load_le32(pkt, 13);
    chacha20_block(hp_w, hp_ctr, pkt + 17, hp_mask);
    pkt[0] ^= (uint8_t)(hp_mask[0] & 0x1Fu);
    int pn_len = (int)(pkt[0] & 3u) + 1;
    for (int i = 0; i < pn_len; i++) {
        pkt[9 + i] ^= hp_mask[1 + i];
    }
    uint64_t pn_low = 0;
    for (int i = 0; i < pn_len; i++) {
        pn_low = (pn_low << 8) | (uint64_t)pkt[9 + i];
    }
    uint64_t rx_pn = (pn_base & ~0xFFFFULL) | pn_low;
    int hdr_len = 9 + pn_len;
    int ct_len = pkt_len - hdr_len - 16;
    if (ct_len < 0) {
        return -1;
    }

    uint8_t nonce[12];
    uint8_t ks0[64];
    uint8_t exp_tag[16];
    make_nonce(iv, rx_pn, nonce);
    chacha20_block(kw, 0u, nonce, ks0);
    poly_aead_tag(ks0, pkt, hdr_len, pkt + hdr_len, ct_len, exp_tag);
    uint8_t diff = 0;
    for (int i = 0; i < 16; i++) {
        diff |= (uint8_t)(exp_tag[i] ^ pkt[hdr_len + ct_len + i]);
    }
    if (diff != 0) {
        return -1;
    }
    chacha20_xor(kw, nonce, pkt + hdr_len, pt_out, ct_len);
    return ct_len;
}

static int build_response_stream(uint8_t *pt, uint64_t stream_id, int route, int seq_val) {
    int even = ((route & 1) == 0);
    int body_len = even ? 4 : 7;
    int h3_len = 2 + 25 + 2 + body_len;
    int p = 0;
    p = varint_encode(pt, p, 0x0BULL);
    p = varint_encode(pt, p, stream_id);
    p = varint_encode(pt, p, (uint64_t)h3_len);
    /* HTTP/3 HEADERS frame (0x01, len 25) */
    p = varint_encode(pt, p, 1ULL);
    p = varint_encode(pt, p, 25ULL);
    pt[p++] = 0x00; pt[p++] = 0x00;
    pt[p++] = 0xD9; /* :status 200 (static 25) */
    pt[p++] = (uint8_t)(0xC0u | (even ? 53u : 46u));
    pt[p++] = 0x27;
    pt[p++] = 'x'; pt[p++] = '-'; pt[p++] = 'r'; pt[p++] = 'o';
    pt[p++] = 'u'; pt[p++] = 't'; pt[p++] = 'e';
    pt[p++] = 0x02; pt[p++] = 'r'; pt[p++] = (uint8_t)('0' + route);
    pt[p++] = 0x25;
    pt[p++] = 'x'; pt[p++] = '-'; pt[p++] = 's'; pt[p++] = 'e'; pt[p++] = 'q';
    pt[p++] = 0x04;
    p = write_hex4(pt, p, (uint32_t)(seq_val & 0xFFFF));
    /* HTTP/3 DATA frame (0x00, len body_len) */
    p = varint_encode(pt, p, 0ULL);
    p = varint_encode(pt, p, (uint64_t)body_len);
    if (even) {
        pt[p++] = 'o'; pt[p++] = 'k'; pt[p++] = ':'; pt[p++] = (uint8_t)('0' + route);
    } else {
        pt[p++] = '{'; pt[p++] = '"'; pt[p++] = 'r'; pt[p++] = '"';
        pt[p++] = ':'; pt[p++] = (uint8_t)('0' + route); pt[p++] = '}';
    }
    return p;
}

static int decode_qpack_req(const uint8_t *buf, int pos, int end, int *route_out, uint32_t *acc_out) {
    if (pos + 2 > end || buf[pos] != 0 || buf[pos + 1] != 0) {
        return 0;
    }
    int p = pos + 2;
    int got_get = 0;
    int got_https = 0;
    int route = -1;
    uint32_t acc = *acc_out;
    while (p < end) {
        uint8_t b = buf[p];
        if ((b & 0xC0u) == 0xC0u) {
            int idx = (int)(b & 0x3Fu);
            if (idx == 17) got_get = 1;
            if (idx == 23) got_https = 1;
            p++;
        } else if ((b & 0xF0u) == 0x50u) {
            int nidx = (int)(b & 0x0Fu);
            int vlen = (int)(buf[p + 1] & 0x7Fu);
            if (nidx == 1 && vlen == 3 && buf[p + 2] == '/' && buf[p + 3] == 'r') {
                route = (int)(buf[p + 4] - '0');
            }
            p += 2 + vlen;
        } else if ((b & 0xE0u) == 0x20u) {
            int nlen = (int)(b & 0x07u);
            int vlen = (int)(buf[p + 1 + nlen] & 0x7Fu);
            for (int i = 0; i < vlen; i++) {
                acc = (acc * 33u + (uint32_t)buf[p + 2 + nlen + i]) & 0xFFFFFFFFu;
            }
            p += 2 + nlen + vlen;
        } else {
            return 0;
        }
    }
    *route_out = route;
    *acc_out = acc;
    return (got_get && got_https && route >= 0 && route < 8);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int v = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        v = v * 10 + (s[i] - '0');
    }
    return (v > 0) ? v : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_packets = scale * 4096;

    uint8_t key_b[32], hp_b[32], iv[12];
    for (int i = 0; i < 32; i++) {
        key_b[i] = (uint8_t)((0xA5 + i * 17) & 0xFF);
        hp_b[i] = (uint8_t)((0x3C + i * 29) & 0xFF);
    }
    for (int i = 0; i < 12; i++) {
        iv[i] = (uint8_t)((0x19 + i * 13) & 0xFF);
    }
    uint32_t kw[8], hp_w[8];
    for (int i = 0; i < 8; i++) {
        kw[i] = load_le32(key_b, i * 4);
        hp_w[i] = load_le32(hp_b, i * 4);
    }

    uint8_t pt_buf[128], pkt_buf[160], dec_buf[128], resp_pt[128], resp_pkt[160];
    int64_t packets_decrypted = 0;
    int64_t streams_answered = 0;
    int64_t total_bytes = 0;
    uint64_t checksum = FNV64_OFFSET;

    for (int pkt_idx = 0; pkt_idx < total_packets; pkt_idx++) {
        int route = pkt_idx & 7;
        uint64_t stream_id = (uint64_t)pkt_idx * 4ULL;
        uint64_t pn = (uint64_t)pkt_idx + 1ULL;
        int key_phase = (pkt_idx >> 10) & 1;
        int off_mode = pkt_idx & 3;
        uint64_t stream_off = 0;
        if (off_mode == 1) {
            stream_off = 128ULL + (uint64_t)route;
        } else if (off_mode == 2) {
            stream_off = 65536ULL + (uint64_t)pkt_idx;
        } else if (off_mode == 3) {
            stream_off = 2147483648ULL + (uint64_t)pkt_idx * 16ULL;
        }

        int pt_len = build_request_stream(pt_buf, stream_id, stream_off, route, pkt_idx);
        int pkt_len = seal_quic_1rtt(kw, hp_w, iv, key_phase, pn, pt_buf, pt_len, pkt_buf);
        int dec_len = open_quic_1rtt(kw, hp_w, iv, pkt_buf, pkt_len, pn, dec_buf);
        if (dec_len > 0) {
            packets_decrypted++;
            int p = 0;
            uint64_t ftype = 0, rx_sid = 0, rx_off = 0, dlen = 0;
            p = varint_decode(dec_buf, p, &ftype);
            p = varint_decode(dec_buf, p, &rx_sid);
            if ((ftype & 4ULL) != 0) {
                p = varint_decode(dec_buf, p, &rx_off);
            }
            p = varint_decode(dec_buf, p, &dlen);
            int end = p + (int)dlen;
            int rx_route = -1;
            uint32_t req_acc = (uint32_t)(rx_off & 0xFFFFFFFFULL);
            int hdr_ok = 0;
            while (p < end) {
                uint64_t h3_type = 0, h3_len = 0;
                p = varint_decode(dec_buf, p, &h3_type);
                p = varint_decode(dec_buf, p, &h3_len);
                int fend = p + (int)h3_len;
                if (h3_type == 1ULL) {
                    hdr_ok = decode_qpack_req(dec_buf, p, fend, &rx_route, &req_acc);
                } else if (h3_type == 0ULL) {
                    for (int i = p; i < fend; i++) {
                        req_acc = (req_acc * 33u + (uint32_t)dec_buf[i]) & 0xFFFFFFFFu;
                    }
                }
                p = fend;
            }
            if (hdr_ok) {
                int seq_val = (pkt_idx * 7 + rx_route) & 0xFFFF;
                int rpt_len = build_response_stream(resp_pt, rx_sid, rx_route, seq_val);
                int rpkt_len = seal_quic_1rtt(kw, hp_w, iv, key_phase, pn + 1048576ULL,
                                              resp_pt, rpt_len, resp_pkt);
                streams_answered++;
                total_bytes += (int64_t)rpkt_len;
                checksum = fnv64_byte(checksum, req_acc & 0xFFu);
                checksum = fnv64_byte(checksum, (req_acc >> 8) & 0xFFu);
                for (int i = 0; i < rpkt_len; i++) {
                    checksum = fnv64_byte(checksum, resp_pkt[i]);
                }
            }
        }
    }

    printf("clevernet_h3_quic scale=%d packets=%d routes=8\n", scale, total_packets);
    printf("result packets_decrypted=%lld streams_answered=%lld total_bytes=%lld fnv64=%016llx\n",
           (long long)packets_decrypted,
           (long long)streams_answered,
           (long long)total_bytes,
           (unsigned long long)checksum);
    return 0;
}
