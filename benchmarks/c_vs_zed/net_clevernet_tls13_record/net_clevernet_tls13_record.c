/*
 * CleverNet ChaCha20-Poly1305 TLS 1.3 Record Framing & Multiplexed QUIC Stream
 * Varint Pipeline Benchmark (Strict C99 Reference).
 *
 * Implements:
 * - RFC 9000 QUIC variable-length integer (varint) encoding/decoding (1/2/4/8B)
 *   with RFC 9000 Appendix A.1 self-test.
 * - Multiplexed QUIC/TLS 1.3 frame packing (STREAM, CRYPTO, MAX_STREAM_DATA,
 *   PING) across 16 concurrent streams with per-stream offset verification.
 * - RFC 8446 TLS 1.3 TLSInnerPlaintext (content type + zero padding), 5-byte
 *   TLSCiphertext outer header AAD, sequence-number XOR nonce construction,
 *   and periodic KeyUpdate epoch rotation.
 * - RFC 8439 ChaCha20-Poly1305 AEAD (20-round ChaCha20 + portable 5x26-bit
 *   Poly1305 MAC with constant-time reduction mod 2^130 - 5 and constant-time
 *   tag verification) with RFC 8439 Section 2.8.2 self-test.
 *
 * Bit-exact parity with pure Zed (net_clevernet_tls13_record.zed).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    RECORDS_PER_SCALE = 2048,
    RECORDS_PER_EPOCH = 512,
    EPOCHS_PER_SCALE = 4,
    NUM_STREAMS = 16,
    MAX_PLAIN = 384,
    MAX_INNER = 416,
    MAX_WIRE = 448,
    HDR_LEN = 5,
    TAG_LEN = 16,
    TLS_CT_ALERT = 21,
    TLS_CT_HANDSHAKE = 22,
    TLS_CT_APPDATA = 23,
    TLS_LEGACY_MAJOR = 3,
    TLS_LEGACY_MINOR = 3,
    FRAME_PING = 1,
    FRAME_CRYPTO = 6,
    FRAME_STREAM = 14,
    FRAME_MAX_STREAM_DATA = 17
};

#define M32 0xFFFFFFFFULL
#define M26 0x03FFFFFFULL
#define M27 0x07FFFFFFULL
#define POLY_HIBIT (1ULL << 24)

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    uint64_t h0;
    uint64_t h1;
    uint64_t h2;
    uint64_t h3;
    uint64_t h4;
} PolyAcc;

typedef struct {
    uint64_t r0;
    uint64_t r1;
    uint64_t r2;
    uint64_t r3;
    uint64_t r4;
} PolyKey;

static inline uint32_t rotl32(uint32_t x, unsigned n) {
    return (x << n) | (x >> (32U - n));
}

static inline uint32_t le32(const uint8_t *b, int off) {
    return (uint32_t)b[off] | ((uint32_t)b[off + 1] << 8) |
           ((uint32_t)b[off + 2] << 16) | ((uint32_t)b[off + 3] << 24);
}

static inline void store_le32(uint8_t *b, int off, uint32_t v) {
    b[off] = (uint8_t)(v & 0xFFU);
    b[off + 1] = (uint8_t)((v >> 8) & 0xFFU);
    b[off + 2] = (uint8_t)((v >> 16) & 0xFFU);
    b[off + 3] = (uint8_t)((v >> 24) & 0xFFU);
}

static inline int64_t lcg_next(int64_t s) {
    return ((s & 0x7FFFFFFFLL) * 1103515245LL + 12345LL) & 0x7FFFFFFFLL;
}

static inline Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)h.lo ^ (uv & M32);
    uint64_t xhi = (uint64_t)h.hi ^ ((uv >> 32) & M32);
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & M32);
    out.lo = (uint32_t)(plo & M32);
    return out;
}

static int ct_range_eq(const uint8_t *a, int aoff, const uint8_t *b, int boff, int n) {
    uint32_t diff = 0U;
    for (int i = 0; i < n; i++) {
        diff |= (uint32_t)(a[aoff + i] ^ b[boff + i]);
    }
    return diff == 0U;
}

/* ---- RFC 9000 QUIC Variable-Length Integer (Varint) Codec ---- */

static int varint_encode(uint8_t *buf, int off, int64_t v) {
    uint64_t u = (uint64_t)v;
    if (u < 64ULL) {
        buf[off] = (uint8_t)(u & 0x3FULL);
        return off + 1;
    }
    if (u < 16384ULL) {
        buf[off] = (uint8_t)(0x40U | ((u >> 8) & 0x3FULL));
        buf[off + 1] = (uint8_t)(u & 0xFFULL);
        return off + 2;
    }
    if (u < 1073741824ULL) {
        buf[off] = (uint8_t)(0x80U | ((u >> 24) & 0x3FULL));
        buf[off + 1] = (uint8_t)((u >> 16) & 0xFFULL);
        buf[off + 2] = (uint8_t)((u >> 8) & 0xFFULL);
        buf[off + 3] = (uint8_t)(u & 0xFFULL);
        return off + 4;
    }
    buf[off] = (uint8_t)(0xC0U | ((u >> 56) & 0x3FULL));
    buf[off + 1] = (uint8_t)((u >> 48) & 0xFFULL);
    buf[off + 2] = (uint8_t)((u >> 40) & 0xFFULL);
    buf[off + 3] = (uint8_t)((u >> 32) & 0xFFULL);
    buf[off + 4] = (uint8_t)((u >> 24) & 0xFFULL);
    buf[off + 5] = (uint8_t)((u >> 16) & 0xFFULL);
    buf[off + 6] = (uint8_t)((u >> 8) & 0xFFULL);
    buf[off + 7] = (uint8_t)(u & 0xFFULL);
    return off + 8;
}

static int varint_decode(const uint8_t *buf, int off, int end, int64_t *val_out, int *next_out) {
    if (off < 0 || off >= end) {
        return 0;
    }
    uint8_t b0 = buf[off];
    int prefix = (int)(b0 >> 6);
    int width = 1 << prefix;
    if (off + width > end) {
        return 0;
    }
    uint64_t v = (uint64_t)(b0 & 0x3FU);
    for (int i = 1; i < width; i++) {
        v = (v << 8) | (uint64_t)buf[off + i];
    }
    *val_out = (int64_t)v;
    *next_out = off + width;
    return 1;
}

static int run_varint_selftest(void) {
    static const int64_t vals[4] = {
        37LL,
        15293LL,
        494878333LL,
        151288809941952652LL
    };
    static const uint8_t expected[15] = {
        0x25U,
        0x7BU, 0xBDU,
        0x9DU, 0x7FU, 0x3EU, 0x7DU,
        0xC2U, 0x19U, 0x7CU, 0x5EU, 0xFFU, 0x14U, 0xE8U, 0x8CU
    };
    uint8_t buf[16];
    int pos = 0;
    for (int i = 0; i < 4; i++) {
        pos = varint_encode(buf, pos, vals[i]);
    }
    if (pos != 15 || !ct_range_eq(buf, 0, expected, 0, 15)) {
        return 0;
    }
    int cur = 0;
    for (int i = 0; i < 4; i++) {
        int64_t dec_v = 0;
        int nxt = 0;
        if (!varint_decode(buf, cur, pos, &dec_v, &nxt) || dec_v != vals[i]) {
            return 0;
        }
        cur = nxt;
    }
    return cur == pos ? 1 : 0;
}

/* ---- RFC 8439 ChaCha20 ---- */

#define QR(a, b, c, d)          \
    do {                        \
        (a) += (b);             \
        (d) = rotl32((d) ^ (a), 16U); \
        (c) += (d);             \
        (b) = rotl32((b) ^ (c), 12U); \
        (a) += (b);             \
        (d) = rotl32((d) ^ (a), 8U);  \
        (c) += (d);             \
        (b) = rotl32((b) ^ (c), 7U);  \
    } while (0)

static void chacha20_block(
    const uint8_t key[32],
    const uint8_t nonce[12],
    uint32_t counter,
    uint8_t out[64]
) {
    uint32_t s0 = 0x61707865U, s1 = 0x3320646EU, s2 = 0x79622D32U, s3 = 0x6B206574U;
    uint32_t s4 = le32(key, 0), s5 = le32(key, 4), s6 = le32(key, 8), s7 = le32(key, 12);
    uint32_t s8 = le32(key, 16), s9 = le32(key, 20), s10 = le32(key, 24), s11 = le32(key, 28);
    uint32_t s12 = counter, s13 = le32(nonce, 0), s14 = le32(nonce, 4), s15 = le32(nonce, 8);

    uint32_t x0 = s0, x1 = s1, x2 = s2, x3 = s3;
    uint32_t x4 = s4, x5 = s5, x6 = s6, x7 = s7;
    uint32_t x8 = s8, x9 = s9, x10 = s10, x11 = s11;
    uint32_t x12 = s12, x13 = s13, x14 = s14, x15 = s15;

    for (int r = 0; r < 10; r++) {
        QR(x0, x4, x8, x12);
        QR(x1, x5, x9, x13);
        QR(x2, x6, x10, x14);
        QR(x3, x7, x11, x15);
        QR(x0, x5, x10, x15);
        QR(x1, x6, x11, x12);
        QR(x2, x7, x8, x13);
        QR(x3, x4, x9, x14);
    }

    store_le32(out, 0, x0 + s0);
    store_le32(out, 4, x1 + s1);
    store_le32(out, 8, x2 + s2);
    store_le32(out, 12, x3 + s3);
    store_le32(out, 16, x4 + s4);
    store_le32(out, 20, x5 + s5);
    store_le32(out, 24, x6 + s6);
    store_le32(out, 28, x7 + s7);
    store_le32(out, 32, x8 + s8);
    store_le32(out, 36, x9 + s9);
    store_le32(out, 40, x10 + s10);
    store_le32(out, 44, x11 + s11);
    store_le32(out, 48, x12 + s12);
    store_le32(out, 52, x13 + s13);
    store_le32(out, 56, x14 + s14);
    store_le32(out, 60, x15 + s15);
}

static void chacha20_xor(
    uint8_t *dst,
    int dst_off,
    const uint8_t *src,
    int src_off,
    int len,
    const uint8_t key[32],
    const uint8_t nonce[12],
    uint32_t counter0
) {
    uint8_t ks[64];
    int pos = 0;
    uint32_t ctr = counter0;
    while (pos < len) {
        chacha20_block(key, nonce, ctr, ks);
        int take = len - pos;
        if (take > 64) {
            take = 64;
        }
        for (int i = 0; i < take; i++) {
            dst[dst_off + pos + i] = (uint8_t)(src[src_off + pos + i] ^ ks[i]);
        }
        pos += take;
        ctr += 1U;
    }
}

/* ---- RFC 8439 Poly1305 (5x26-bit limbs) ---- */

static PolyKey poly_clamp_key(const uint8_t otk[32]) {
    uint64_t t0 = (uint64_t)le32(otk, 0);
    uint64_t t1 = (uint64_t)le32(otk, 4);
    uint64_t t2 = (uint64_t)le32(otk, 8);
    uint64_t t3 = (uint64_t)le32(otk, 12);
    PolyKey k;
    k.r0 = t0 & 0x03FFFFFFULL;
    k.r1 = ((t0 >> 26) | (t1 << 6)) & 0x03FFFF03ULL;
    k.r2 = ((t1 >> 20) | (t2 << 12)) & 0x03FFC0FFULL;
    k.r3 = ((t2 >> 14) | (t3 << 18)) & 0x03F03FFFULL;
    k.r4 = (t3 >> 8) & 0x000FFFFFULL;
    return k;
}

static PolyAcc poly_block(PolyAcc a, PolyKey k, const uint8_t *b, int off, uint64_t hibit) {
    uint64_t t0 = (uint64_t)le32(b, off);
    uint64_t t1 = (uint64_t)le32(b, off + 4);
    uint64_t t2 = (uint64_t)le32(b, off + 8);
    uint64_t t3 = (uint64_t)le32(b, off + 12);

    uint64_t h0 = a.h0 + (t0 & M26);
    uint64_t h1 = a.h1 + (((t0 >> 26) | (t1 << 6)) & M26);
    uint64_t h2 = a.h2 + (((t1 >> 20) | (t2 << 12)) & M26);
    uint64_t h3 = a.h3 + (((t2 >> 14) | (t3 << 18)) & M26);
    uint64_t h4 = a.h4 + ((t3 >> 8) | hibit);

    uint64_t s1 = k.r1 * 5ULL;
    uint64_t s2 = k.r2 * 5ULL;
    uint64_t s3 = k.r3 * 5ULL;
    uint64_t s4 = k.r4 * 5ULL;

    uint64_t d0 = h0 * k.r0 + h1 * s4 + h2 * s3 + h3 * s2 + h4 * s1;
    uint64_t d1 = h0 * k.r1 + h1 * k.r0 + h2 * s4 + h3 * s3 + h4 * s2;
    uint64_t d2 = h0 * k.r2 + h1 * k.r1 + h2 * k.r0 + h3 * s4 + h4 * s3;
    uint64_t d3 = h0 * k.r3 + h1 * k.r2 + h2 * k.r1 + h3 * k.r0 + h4 * s4;
    uint64_t d4 = h0 * k.r4 + h1 * k.r3 + h2 * k.r2 + h3 * k.r1 + h4 * k.r0;

    uint64_t c = d0 >> 26;
    h0 = d0 & M26;
    d1 += c;
    c = d1 >> 26;
    h1 = d1 & M26;
    d2 += c;
    c = d2 >> 26;
    h2 = d2 & M26;
    d3 += c;
    c = d3 >> 26;
    h3 = d3 & M26;
    d4 += c;
    c = d4 >> 26;
    h4 = d4 & M26;
    h0 += c * 5ULL;
    c = h0 >> 26;
    h0 &= M26;
    h1 += c;

    PolyAcc out = {h0, h1, h2, h3, h4};
    return out;
}

static PolyAcc poly_feed_padded(PolyAcc a, PolyKey k, const uint8_t *buf, int off, int len) {
    int pos = 0;
    while (pos + 16 <= len) {
        a = poly_block(a, k, buf, off + pos, POLY_HIBIT);
        pos += 16;
    }
    if (pos < len) {
        uint8_t tail[16];
        memset(tail, 0, sizeof(tail));
        for (int i = 0; i < len - pos; i++) {
            tail[i] = buf[off + pos + i];
        }
        a = poly_block(a, k, tail, 0, POLY_HIBIT);
    }
    return a;
}

static void poly_finish(PolyAcc a, const uint8_t otk[32], uint8_t *tag, int toff) {
    uint64_t c = a.h1 >> 26;
    uint64_t h1 = a.h1 & M26;
    uint64_t h2 = a.h2 + c;
    c = h2 >> 26;
    h2 &= M26;
    uint64_t h3 = a.h3 + c;
    c = h3 >> 26;
    h3 &= M26;
    uint64_t h4 = a.h4 + c;
    c = h4 >> 26;
    h4 &= M26;
    uint64_t h0 = a.h0 + c * 5ULL;
    c = h0 >> 26;
    h0 &= M26;
    h1 += c;

    uint64_t g0 = h0 + 5ULL;
    c = g0 >> 26;
    g0 &= M26;
    uint64_t g1 = h1 + c;
    c = g1 >> 26;
    g1 &= M26;
    uint64_t g2 = h2 + c;
    c = g2 >> 26;
    g2 &= M26;
    uint64_t g3 = h3 + c;
    c = g3 >> 26;
    g3 &= M26;
    uint64_t g4 = (h4 + c) - (1ULL << 26);

    uint64_t mask = ((g4 >> 63) - 1ULL) & M27;
    h0 = (h0 & ~mask) | (g0 & mask);
    h1 = (h1 & ~mask) | (g1 & mask);
    h2 = (h2 & ~mask) | (g2 & mask);
    h3 = (h3 & ~mask) | (g3 & mask);
    h4 = (h4 & ~mask) | (g4 & mask);

    uint64_t f0 = ((h0 | (h1 << 26)) & M32) + (uint64_t)le32(otk, 16);
    uint64_t f1 = (((h1 >> 6) | (h2 << 20)) & M32) + (uint64_t)le32(otk, 20) + (f0 >> 32);
    uint64_t f2 = (((h2 >> 12) | (h3 << 14)) & M32) + (uint64_t)le32(otk, 24) + (f1 >> 32);
    uint64_t f3 = (((h3 >> 18) | (h4 << 8)) & M32) + (uint64_t)le32(otk, 28) + (f2 >> 32);

    store_le32(tag, toff, (uint32_t)(f0 & M32));
    store_le32(tag, toff + 4, (uint32_t)(f1 & M32));
    store_le32(tag, toff + 8, (uint32_t)(f2 & M32));
    store_le32(tag, toff + 12, (uint32_t)(f3 & M32));
}

static void aead_poly1305_tag(
    const uint8_t key[32],
    const uint8_t nonce[12],
    const uint8_t *aad,
    int aad_off,
    int aad_len,
    const uint8_t *ct,
    int ct_off,
    int ct_len,
    uint8_t *tag,
    int toff
) {
    uint8_t ks[64];
    chacha20_block(key, nonce, 0U, ks);
    PolyKey pk = poly_clamp_key(ks);
    PolyAcc acc = {0, 0, 0, 0, 0};
    acc = poly_feed_padded(acc, pk, aad, aad_off, aad_len);
    acc = poly_feed_padded(acc, pk, ct, ct_off, ct_len);

    uint8_t lens[16];
    memset(lens, 0, sizeof(lens));
    store_le32(lens, 0, (uint32_t)aad_len);
    store_le32(lens, 8, (uint32_t)ct_len);
    acc = poly_block(acc, pk, lens, 0, POLY_HIBIT);
    poly_finish(acc, ks, tag, toff);
}

static int run_rfc8439_selftest(void) {
    static const uint8_t key[32] = {
        0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
        0x88, 0x89, 0x8A, 0x8B, 0x8C, 0x8D, 0x8E, 0x8F,
        0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97,
        0x98, 0x99, 0x9A, 0x9B, 0x9C, 0x9D, 0x9E, 0x9F
    };
    static const uint8_t nonce[12] = {
        0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47
    };
    static const uint8_t aad[12] = {
        0x50, 0x51, 0x52, 0x53, 0xC0, 0xC1, 0xC2, 0xC3, 0xC4, 0xC5, 0xC6, 0xC7
    };
    static const uint8_t pt[114] =
        "Ladies and Gentlemen of the class of '99: If I could offer you only one "
        "tip for the future, sunscreen would be it.";
    static const uint8_t exp_ct[114] = {
        0xD3, 0x1A, 0x8D, 0x34, 0x64, 0x8E, 0x60, 0xDB, 0x7B, 0x86, 0xAF, 0xBC, 0x53, 0xEF, 0x7E,
        0xC2, 0xA4, 0xAD, 0xED, 0x51, 0x29, 0x6E, 0x08, 0xFE, 0xA9, 0xE2, 0xB5, 0xA7, 0x36, 0xEE,
        0x62, 0xD6, 0x3D, 0xBE, 0xA4, 0x5E, 0x8C, 0xA9, 0x67, 0x12, 0x82, 0xFA, 0xFB, 0x69, 0xDA,
        0x92, 0x72, 0x8B, 0x1A, 0x71, 0xDE, 0x0A, 0x9E, 0x06, 0x0B, 0x29, 0x05, 0xD6, 0xA5, 0xB6,
        0x7E, 0xCD, 0x3B, 0x36, 0x92, 0xDD, 0xBD, 0x7F, 0x2D, 0x77, 0x8B, 0x8C, 0x98, 0x03, 0xAE,
        0xE3, 0x28, 0x09, 0x1B, 0x58, 0xFA, 0xB3, 0x24, 0xE4, 0xFA, 0xD6, 0x75, 0x94, 0x55, 0x85,
        0x80, 0x8B, 0x48, 0x31, 0xD7, 0xBC, 0x3F, 0xF4, 0xDE, 0xF0, 0x8E, 0x4B, 0x7A, 0x9D, 0xE5,
        0x76, 0xD2, 0x65, 0x86, 0xCE, 0xC6, 0x4B, 0x61, 0x16
    };
    static const uint8_t exp_tag[16] = {
        0x1A, 0xE1, 0x0B, 0x59, 0x4F, 0x09, 0xE2, 0x6A,
        0x7E, 0x90, 0x2E, 0xCB, 0xD0, 0x60, 0x06, 0x91
    };

    uint8_t ct[114];
    uint8_t tag[16];
    uint8_t dec[114];
    chacha20_xor(ct, 0, pt, 0, 114, key, nonce, 1U);
    aead_poly1305_tag(key, nonce, aad, 0, 12, ct, 0, 114, tag, 0);
    chacha20_xor(dec, 0, ct, 0, 114, key, nonce, 1U);

    return ct_range_eq(ct, 0, exp_ct, 0, 114) && ct_range_eq(tag, 0, exp_tag, 0, 16) &&
           ct_range_eq(dec, 0, pt, 0, 114);
}

/* ---- TLS 1.3 KeyUpdate & Nonce Derivation ---- */

static void init_keys(uint8_t key[32], uint8_t iv[12]) {
    for (int i = 0; i < 32; i++) {
        key[i] = (uint8_t)((0x42 + i * 19) & 0xFF);
    }
    for (int i = 0; i < 12; i++) {
        iv[i] = (uint8_t)((0xA5 + i * 29) & 0xFF);
    }
}

static void rotate_keys(uint8_t key[32], uint8_t iv[12], int64_t epoch) {
    uint8_t ks[64];
    chacha20_block(key, iv, (uint32_t)(epoch + 1), ks);
    for (int i = 0; i < 32; i++) {
        key[i] = (uint8_t)(key[i] ^ ks[i]);
    }
    for (int i = 0; i < 12; i++) {
        iv[i] = (uint8_t)(iv[i] ^ ks[32 + i]);
    }
}

static void build_tls13_nonce(const uint8_t iv[12], int64_t seq, uint8_t nonce[12]) {
    for (int i = 0; i < 12; i++) {
        nonce[i] = iv[i];
    }
    uint64_t u = (uint64_t)seq;
    for (int k = 0; k < 8; k++) {
        nonce[11 - k] = (uint8_t)(iv[11 - k] ^ ((u >> (k * 8)) & 0xFFULL));
    }
}

/* ---- CLI Scale Parser ---- */

static int64_t parse_pos_int(const char *s, int64_t defv) {
    if (s == NULL || s[0] == '\0') {
        return defv;
    }
    int64_t acc = 0;
    int any = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        char c = s[i];
        if (c >= '0' && c <= '9') {
            acc = acc * 10 + (int64_t)(c - '0');
            any = 1;
        } else if ((c == 'x' || c == 'X') && any && s[i + 1] == '\0') {
            break;
        } else {
            return defv;
        }
    }
    return (any && acc > 0) ? acc : defv;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_records = scale * RECORDS_PER_SCALE;
    int64_t n_epochs = scale * EPOCHS_PER_SCALE;

    int64_t rfc_ok = run_rfc8439_selftest();
    int64_t varint_ok = run_varint_selftest();

    uint8_t key[32];
    uint8_t iv[12];
    init_keys(key, iv);

    uint8_t plain[MAX_PLAIN];
    uint8_t inner[MAX_INNER];
    uint8_t wire[MAX_WIRE];
    uint8_t dec[MAX_INNER];
    uint8_t nonce[12];
    uint8_t rx_nonce[12];
    uint8_t rx_tag[TAG_LEN];
    uint8_t bad_tag[TAG_LEN];

    int64_t tx_stream_off[NUM_STREAMS];
    int64_t rx_stream_off[NUM_STREAMS];
    for (int s = 0; s < NUM_STREAMS; s++) {
        tx_stream_off[s] = 0;
        rx_stream_off[s] = 0;
    }
    int64_t tx_crypto_off = 0;
    int64_t rx_crypto_off = 0;

    int64_t ep = 0;
    int64_t seq = 0;
    int64_t rng = 135792468LL;

    int64_t total_frames = 0;
    int64_t total_varints = 0;
    int64_t plain_bytes = 0;
    int64_t wire_bytes = 0;
    int64_t tag_ok = 0;
    int64_t plain_ok = 0;
    int64_t mux_ok = 0;
    int64_t tamper_tested = 0;
    int64_t tamper_rej = 0;

    Hash64 h = {0xCBF29CE4U, 0x84222325U};

    for (int64_t rec = 0; rec < n_records; rec++) {
        if (rec > 0 && (rec % RECORDS_PER_EPOCH) == 0) {
            ep += 1;
            rotate_keys(key, iv, ep);
            seq = 0;
        }

        rng = lcg_next(rng);
        int n_frames = 2 + (int)((rng >> 16) % 3);
        int pos = 0;
        int tx_varints_rec = 0;

        for (int f = 0; f < n_frames; f++) {
            rng = lcg_next(rng);
            int kind = (int)((rng >> 16) & 7);
            if (kind <= 4) {
                /* STREAM frame */
                rng = lcg_next(rng);
                int sid = (int)((rng >> 16) & (NUM_STREAMS - 1));
                int64_t stream_id = (int64_t)sid * 4LL;
                int64_t off = tx_stream_off[sid];
                rng = lcg_next(rng);
                int plen = 16 + (int)((rng >> 16) & 63);
                pos = varint_encode(plain, pos, FRAME_STREAM);
                pos = varint_encode(plain, pos, stream_id);
                pos = varint_encode(plain, pos, off);
                pos = varint_encode(plain, pos, (int64_t)plen);
                tx_varints_rec += 4;
                for (int b = 0; b < plen; b++) {
                    rng = lcg_next(rng);
                    plain[pos + b] = (uint8_t)((rng >> 16) & 0xFF);
                }
                pos += plen;
                tx_stream_off[sid] = off + (int64_t)plen;
            } else if (kind == 5) {
                /* CRYPTO frame */
                rng = lcg_next(rng);
                int plen = 12 + (int)((rng >> 16) & 31);
                pos = varint_encode(plain, pos, FRAME_CRYPTO);
                pos = varint_encode(plain, pos, tx_crypto_off);
                pos = varint_encode(plain, pos, (int64_t)plen);
                tx_varints_rec += 3;
                for (int b = 0; b < plen; b++) {
                    rng = lcg_next(rng);
                    plain[pos + b] = (uint8_t)((rng >> 16) & 0xFF);
                }
                pos += plen;
                tx_crypto_off += (int64_t)plen;
            } else if (kind == 6) {
                /* MAX_STREAM_DATA control frame */
                rng = lcg_next(rng);
                int sid = (int)((rng >> 16) & (NUM_STREAMS - 1));
                int64_t stream_id = (int64_t)sid * 4LL;
                int64_t max_data = tx_stream_off[sid] + 65536LL + rec * 128LL;
                pos = varint_encode(plain, pos, FRAME_MAX_STREAM_DATA);
                pos = varint_encode(plain, pos, stream_id);
                pos = varint_encode(plain, pos, max_data);
                tx_varints_rec += 3;
            } else {
                /* PING frame */
                pos = varint_encode(plain, pos, FRAME_PING);
                tx_varints_rec += 1;
            }
        }

        int plain_len = pos;
        rng = lcg_next(rng);
        int ct_sel = (int)((rng >> 16) & 15);
        uint8_t inner_type = (ct_sel == 0) ? TLS_CT_ALERT
                                           : ((ct_sel <= 2) ? TLS_CT_HANDSHAKE : TLS_CT_APPDATA);
        int pad_len = (int)((rng >> 20) & 15);
        int inner_len = plain_len + 1 + pad_len;

        memcpy(inner, plain, (size_t)plain_len);
        inner[plain_len] = inner_type;
        for (int p = 0; p < pad_len; p++) {
            inner[plain_len + 1 + p] = 0U;
        }

        int enc_len = inner_len + TAG_LEN;
        wire[0] = (uint8_t)TLS_CT_APPDATA;
        wire[1] = (uint8_t)TLS_LEGACY_MAJOR;
        wire[2] = (uint8_t)TLS_LEGACY_MINOR;
        wire[3] = (uint8_t)((enc_len >> 8) & 0xFF);
        wire[4] = (uint8_t)(enc_len & 0xFF);

        build_tls13_nonce(iv, seq, nonce);
        chacha20_xor(wire, HDR_LEN, inner, 0, inner_len, key, nonce, 1U);
        aead_poly1305_tag(
            key, nonce, wire, 0, HDR_LEN, wire, HDR_LEN, inner_len, wire, HDR_LEN + inner_len
        );

        /* RX verify & decrypt */
        build_tls13_nonce(iv, seq, rx_nonce);
        aead_poly1305_tag(
            key, rx_nonce, wire, 0, HDR_LEN, wire, HDR_LEN, inner_len, rx_tag, 0
        );
        int t_ok = ct_range_eq(rx_tag, 0, wire, HDR_LEN + inner_len, TAG_LEN);
        if (t_ok) {
            tag_ok += 1;
        }

        chacha20_xor(dec, 0, wire, HDR_LEN, inner_len, key, rx_nonce, 1U);

        /* Strip TLS 1.3 trailing zero padding */
        int scan = inner_len - 1;
        while (scan > 0 && dec[scan] == 0U) {
            scan -= 1;
        }
        uint8_t rx_type = dec[scan];
        int rx_plain_len = scan;
        int p_ok = (rx_type == inner_type) && (rx_plain_len == plain_len) &&
                   ct_range_eq(dec, 0, plain, 0, plain_len);
        if (p_ok) {
            plain_ok += 1;
        }

        /* Parse varint-encoded multiplexed QUIC frames from decrypted payload */
        int rpos = 0;
        int rx_frames = 0;
        int rx_varints = 0;
        int frame_err = 0;
        while (rpos < rx_plain_len && !frame_err) {
            int64_t ftype = 0;
            int nxt = 0;
            if (!varint_decode(dec, rpos, rx_plain_len, &ftype, &nxt)) {
                frame_err = 1;
                break;
            }
            rpos = nxt;
            rx_varints += 1;
            if (ftype == FRAME_STREAM) {
                int64_t sid_raw = 0, off = 0, flen = 0;
                if (!varint_decode(dec, rpos, rx_plain_len, &sid_raw, &nxt)) {
                    frame_err = 1;
                    break;
                }
                rpos = nxt;
                if (!varint_decode(dec, rpos, rx_plain_len, &off, &nxt)) {
                    frame_err = 1;
                    break;
                }
                rpos = nxt;
                if (!varint_decode(dec, rpos, rx_plain_len, &flen, &nxt)) {
                    frame_err = 1;
                    break;
                }
                rpos = nxt;
                rx_varints += 3;
                int sid = (int)(sid_raw >> 2);
                if (sid < 0 || sid >= NUM_STREAMS || (sid_raw & 3LL) != 0 ||
                    off != rx_stream_off[sid] || flen < 0 || rpos + (int)flen > rx_plain_len) {
                    frame_err = 1;
                    break;
                }
                rx_stream_off[sid] += flen;
                rpos += (int)flen;
            } else if (ftype == FRAME_CRYPTO) {
                int64_t off = 0, flen = 0;
                if (!varint_decode(dec, rpos, rx_plain_len, &off, &nxt)) {
                    frame_err = 1;
                    break;
                }
                rpos = nxt;
                if (!varint_decode(dec, rpos, rx_plain_len, &flen, &nxt)) {
                    frame_err = 1;
                    break;
                }
                rpos = nxt;
                rx_varints += 2;
                if (off != rx_crypto_off || flen < 0 || rpos + (int)flen > rx_plain_len) {
                    frame_err = 1;
                    break;
                }
                rx_crypto_off += flen;
                rpos += (int)flen;
            } else if (ftype == FRAME_MAX_STREAM_DATA) {
                int64_t sid_raw = 0, max_d = 0;
                if (!varint_decode(dec, rpos, rx_plain_len, &sid_raw, &nxt)) {
                    frame_err = 1;
                    break;
                }
                rpos = nxt;
                if (!varint_decode(dec, rpos, rx_plain_len, &max_d, &nxt)) {
                    frame_err = 1;
                    break;
                }
                rpos = nxt;
                rx_varints += 2;
                int sid = (int)(sid_raw >> 2);
                if (sid < 0 || sid >= NUM_STREAMS || max_d < rx_stream_off[sid]) {
                    frame_err = 1;
                    break;
                }
            } else if (ftype == FRAME_PING) {
                /* 1-byte control frame, no body */
            } else {
                frame_err = 1;
                break;
            }
            rx_frames += 1;
        }
        if (!frame_err && rpos == rx_plain_len && rx_frames == n_frames &&
            rx_varints == tx_varints_rec) {
            mux_ok += 1;
        }

        /* Periodic tamper-detection check */
        if ((rec & 63LL) == 0LL) {
            tamper_tested += 1;
            int flip_pos = ((rec >> 6) & 1LL) == 0LL ? (HDR_LEN + (inner_len / 2)) : 3;
            wire[flip_pos] ^= 1U;
            aead_poly1305_tag(
                key, rx_nonce, wire, 0, HDR_LEN, wire, HDR_LEN, inner_len, bad_tag, 0
            );
            if (!ct_range_eq(bad_tag, 0, wire, HDR_LEN + inner_len, TAG_LEN)) {
                tamper_rej += 1;
            }
            wire[flip_pos] ^= 1U;
        }

        h = fnv_step(h, seq);
        h = fnv_step(h, (int64_t)inner_type);
        h = fnv_step(h, (int64_t)plain_len);
        h = fnv_step(h, (int64_t)enc_len);
        h = fnv_step(h, (int64_t)rx_frames);
        h = fnv_step(h, (int64_t)rx_varints);
        h = fnv_step(h, (int64_t)le32(wire, HDR_LEN + inner_len));
        h = fnv_step(h, (int64_t)le32(wire, HDR_LEN + inner_len + 12));
        h = fnv_step(h, (int64_t)dec[0]);
        h = fnv_step(h, (int64_t)dec[plain_len - 1]);

        total_frames += (int64_t)rx_frames;
        total_varints += (int64_t)rx_varints;
        plain_bytes += (int64_t)plain_len;
        wire_bytes += (int64_t)(HDR_LEN + enc_len);
        seq += 1;
    }

    for (int s = 0; s < NUM_STREAMS; s++) {
        h = fnv_step(h, rx_stream_off[s]);
    }
    h = fnv_step(h, rx_crypto_off);
    h = fnv_step(h, total_frames);
    h = fnv_step(h, total_varints);
    h = fnv_step(h, plain_bytes);
    h = fnv_step(h, wire_bytes);
    h = fnv_step(h, tag_ok);
    h = fnv_step(h, plain_ok);
    h = fnv_step(h, mux_ok);
    h = fnv_step(h, tamper_rej);

    int ok = (rfc_ok == 1) && (varint_ok == 1) && (tag_ok == n_records) &&
             (plain_ok == n_records) && (mux_ok == n_records) &&
             (tamper_rej == tamper_tested);

    printf(
        "net_clevernet_tls13_record scale=%" PRId64 " records=%" PRId64
        " epochs=%" PRId64 " streams=%d frames=%" PRId64 " varints=%" PRId64
        " plain_bytes=%" PRId64 " wire_bytes=%" PRId64
        " rfc_ok=%" PRId64 "/1 varint_ok=%" PRId64 "/1"
        " tag_ok=%" PRId64 "/%" PRId64 " plain_ok=%" PRId64 "/%" PRId64
        " mux_ok=%" PRId64 "/%" PRId64 " tamper_rej=%" PRId64 "/%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        n_records,
        n_epochs,
        NUM_STREAMS,
        total_frames,
        total_varints,
        plain_bytes,
        wire_bytes,
        rfc_ok,
        varint_ok,
        tag_ok,
        n_records,
        plain_ok,
        n_records,
        mux_ok,
        n_records,
        tamper_rej,
        tamper_tested,
        h.hi,
        h.lo
    );

    return ok ? 0 : 1;
}
