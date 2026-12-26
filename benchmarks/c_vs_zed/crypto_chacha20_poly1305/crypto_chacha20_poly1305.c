/*
 * RFC 8439 ChaCha20-Poly1305 AEAD Encrypt + Authenticate Benchmark (Strict C99)
 *
 * Verifies RFC 8439 known-answer tests (Sections 2.3.2, 2.5.2, 2.8.2 + tamper
 * rejection) and runs a deterministic seeded AEAD encrypt/authenticate/verify
 * workload across 128 variable-length frames (~2.14 MiB), outputting a bit-exact
 * authentication tag XOR rollup and ciphertext FNV-1a checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NUM_PACKETS 128
#define BASE_MSG_LEN 16384
#define MAX_MSG_LEN (BASE_MSG_LEN + 18 * 37)
#define MAX_AAD_LEN 24
#define LCG_MUL 1664525u
#define LCG_INC 1013904223u
#define FNV32_OFFSET 2166136261u
#define FNV32_PRIME 16777619u

static uint32_t load_le32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static void store_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xffu);
    p[1] = (uint8_t)((v >> 8) & 0xffu);
    p[2] = (uint8_t)((v >> 16) & 0xffu);
    p[3] = (uint8_t)((v >> 24) & 0xffu);
}

static uint32_t rotl32(uint32_t v, int n) {
    return (v << n) | (v >> (32 - n));
}

#define QR(a, b, c, d)          \
    do {                        \
        (a) += (b);             \
        (d) = rotl32((d) ^ (a), 16); \
        (c) += (d);             \
        (b) = rotl32((b) ^ (c), 12); \
        (a) += (b);             \
        (d) = rotl32((d) ^ (a), 8);  \
        (c) += (d);             \
        (b) = rotl32((b) ^ (c), 7);  \
    } while (0)

static void chacha20_block(const uint8_t key[32], uint32_t counter,
                           const uint8_t nonce[12], uint8_t out[64]) {
    uint32_t s[16];
    s[0] = 0x61707865u;
    s[1] = 0x3320646eu;
    s[2] = 0x79622d32u;
    s[3] = 0x6b206574u;
    for (int i = 0; i < 8; i++) {
        s[4 + i] = load_le32(key + i * 4);
    }
    s[12] = counter;
    s[13] = load_le32(nonce + 0);
    s[14] = load_le32(nonce + 4);
    s[15] = load_le32(nonce + 8);

    uint32_t x[16];
    for (int i = 0; i < 16; i++) {
        x[i] = s[i];
    }

    for (int r = 0; r < 10; r++) {
        QR(x[0], x[4], x[8], x[12]);
        QR(x[1], x[5], x[9], x[13]);
        QR(x[2], x[6], x[10], x[14]);
        QR(x[3], x[7], x[11], x[15]);
        QR(x[0], x[5], x[10], x[15]);
        QR(x[1], x[6], x[11], x[12]);
        QR(x[2], x[7], x[8], x[13]);
        QR(x[3], x[4], x[9], x[14]);
    }

    for (int i = 0; i < 16; i++) {
        store_le32(out + i * 4, x[i] + s[i]);
    }
}

static void chacha20_xor(const uint8_t key[32], uint32_t counter,
                         const uint8_t nonce[12], const uint8_t *src,
                         uint8_t *dst, size_t len) {
    uint8_t ks[64];
    size_t off = 0;
    uint32_t blk = counter;
    while (off < len) {
        chacha20_block(key, blk, nonce, ks);
        size_t take = len - off;
        if (take > 64) {
            take = 64;
        }
        for (size_t i = 0; i < take; i++) {
            dst[off + i] = (uint8_t)(src[off + i] ^ ks[i]);
        }
        off += take;
        blk += 1u;
    }
}

typedef struct {
    uint64_t r0, r1, r2, r3, r4;
    uint64_t s1, s2, s3, s4;
    uint64_t h0, h1, h2, h3, h4;
    uint64_t pad0, pad1, pad2, pad3;
} Poly1305;

static void poly1305_init(Poly1305 *st, const uint8_t otk[32]) {
    uint64_t t0 = load_le32(otk + 0);
    uint64_t t1 = load_le32(otk + 4);
    uint64_t t2 = load_le32(otk + 8);
    uint64_t t3 = load_le32(otk + 12);

    st->r0 = t0 & 0x3ffffffULL;
    st->r1 = ((t0 >> 26) | (t1 << 6)) & 0x3ffff03ULL;
    st->r2 = ((t1 >> 20) | (t2 << 12)) & 0x3ffc0ffULL;
    st->r3 = ((t2 >> 14) | (t3 << 18)) & 0x3f03fffULL;
    st->r4 = (t3 >> 8) & 0x00fffffULL;

    st->s1 = st->r1 * 5ULL;
    st->s2 = st->r2 * 5ULL;
    st->s3 = st->r3 * 5ULL;
    st->s4 = st->r4 * 5ULL;

    st->h0 = 0;
    st->h1 = 0;
    st->h2 = 0;
    st->h3 = 0;
    st->h4 = 0;

    st->pad0 = load_le32(otk + 16);
    st->pad1 = load_le32(otk + 20);
    st->pad2 = load_le32(otk + 24);
    st->pad3 = load_le32(otk + 28);
}

static void poly1305_block(Poly1305 *st, const uint8_t blk[16], uint64_t hibit) {
    uint64_t t0 = load_le32(blk + 0);
    uint64_t t1 = load_le32(blk + 4);
    uint64_t t2 = load_le32(blk + 8);
    uint64_t t3 = load_le32(blk + 12);

    uint64_t h0 = st->h0 + (t0 & 0x3ffffffULL);
    uint64_t h1 = st->h1 + (((t0 >> 26) | (t1 << 6)) & 0x3ffffffULL);
    uint64_t h2 = st->h2 + (((t1 >> 20) | (t2 << 12)) & 0x3ffffffULL);
    uint64_t h3 = st->h3 + (((t2 >> 14) | (t3 << 18)) & 0x3ffffffULL);
    uint64_t h4 = st->h4 + (t3 >> 8) + hibit;

    uint64_t r0 = st->r0, r1 = st->r1, r2 = st->r2, r3 = st->r3, r4 = st->r4;
    uint64_t s1 = st->s1, s2 = st->s2, s3 = st->s3, s4 = st->s4;

    uint64_t d0 = h0 * r0 + h1 * s4 + h2 * s3 + h3 * s2 + h4 * s1;
    uint64_t d1 = h0 * r1 + h1 * r0 + h2 * s4 + h3 * s3 + h4 * s2;
    uint64_t d2 = h0 * r2 + h1 * r1 + h2 * r0 + h3 * s4 + h4 * s3;
    uint64_t d3 = h0 * r3 + h1 * r2 + h2 * r1 + h3 * r0 + h4 * s4;
    uint64_t d4 = h0 * r4 + h1 * r3 + h2 * r2 + h3 * r1 + h4 * r0;

    uint64_t c = d0 >> 26;
    h0 = d0 & 0x3ffffffULL;
    d1 += c;
    c = d1 >> 26;
    h1 = d1 & 0x3ffffffULL;
    d2 += c;
    c = d2 >> 26;
    h2 = d2 & 0x3ffffffULL;
    d3 += c;
    c = d3 >> 26;
    h3 = d3 & 0x3ffffffULL;
    d4 += c;
    c = d4 >> 26;
    h4 = d4 & 0x3ffffffULL;
    h0 += c * 5ULL;
    c = h0 >> 26;
    h0 &= 0x3ffffffULL;
    h1 += c;

    st->h0 = h0;
    st->h1 = h1;
    st->h2 = h2;
    st->h3 = h3;
    st->h4 = h4;
}

static void poly1305_update_padded(Poly1305 *st, const uint8_t *data, size_t len) {
    size_t off = 0;
    while (off + 16 <= len) {
        poly1305_block(st, data + off, 1ULL << 24);
        off += 16;
    }
    if (off < len) {
        uint8_t rem[16];
        memset(rem, 0, sizeof(rem));
        memcpy(rem, data + off, len - off);
        poly1305_block(st, rem, 1ULL << 24);
    }
}

static void poly1305_finish(Poly1305 *st, uint8_t tag[16]) {
    uint64_t h0 = st->h0, h1 = st->h1, h2 = st->h2, h3 = st->h3, h4 = st->h4;
    uint64_t c = h1 >> 26;
    h1 &= 0x3ffffffULL;
    h2 += c;
    c = h2 >> 26;
    h2 &= 0x3ffffffULL;
    h3 += c;
    c = h3 >> 26;
    h3 &= 0x3ffffffULL;
    h4 += c;
    c = h4 >> 26;
    h4 &= 0x3ffffffULL;
    h0 += c * 5ULL;
    c = h0 >> 26;
    h0 &= 0x3ffffffULL;
    h1 += c;

    uint64_t g0 = h0 + 5ULL;
    c = g0 >> 26;
    g0 &= 0x3ffffffULL;
    uint64_t g1 = h1 + c;
    c = g1 >> 26;
    g1 &= 0x3ffffffULL;
    uint64_t g2 = h2 + c;
    c = g2 >> 26;
    g2 &= 0x3ffffffULL;
    uint64_t g3 = h3 + c;
    c = g3 >> 26;
    g3 &= 0x3ffffffULL;
    uint64_t g4 = h4 + c - (1ULL << 26);

    uint64_t mask = (g4 >> 63) - 1ULL;
    h0 = (h0 & ~mask) | (g0 & mask);
    h1 = (h1 & ~mask) | (g1 & mask);
    h2 = (h2 & ~mask) | (g2 & mask);
    h3 = (h3 & ~mask) | (g3 & mask);
    h4 = (h4 & ~mask) | (g4 & mask);

    uint64_t f0 = ((h0) | (h1 << 26)) & 0xffffffffULL;
    uint64_t f1 = ((h1 >> 6) | (h2 << 20)) & 0xffffffffULL;
    uint64_t f2 = ((h2 >> 12) | (h3 << 14)) & 0xffffffffULL;
    uint64_t f3 = ((h3 >> 18) | (h4 << 8)) & 0xffffffffULL;

    uint64_t s0 = f0 + st->pad0;
    uint64_t s1 = f1 + st->pad1 + (s0 >> 32);
    uint64_t s2 = f2 + st->pad2 + (s1 >> 32);
    uint64_t s3 = f3 + st->pad3 + (s2 >> 32);

    store_le32(tag + 0, (uint32_t)s0);
    store_le32(tag + 4, (uint32_t)s1);
    store_le32(tag + 8, (uint32_t)s2);
    store_le32(tag + 12, (uint32_t)s3);
}

static void poly1305_mac_raw(const uint8_t otk[32], const uint8_t *msg,
                             size_t len, uint8_t tag[16]) {
    Poly1305 st;
    poly1305_init(&st, otk);
    size_t off = 0;
    while (off + 16 <= len) {
        poly1305_block(&st, msg + off, 1ULL << 24);
        off += 16;
    }
    if (off < len) {
        uint8_t rem[16];
        memset(rem, 0, sizeof(rem));
        size_t n = len - off;
        memcpy(rem, msg + off, n);
        rem[n] = 1u;
        poly1305_block(&st, rem, 0ULL);
    }
    poly1305_finish(&st, tag);
}

static void aead_poly_tag(const uint8_t key[32], const uint8_t nonce[12],
                          const uint8_t *aad, size_t aad_len,
                          const uint8_t *ct, size_t ct_len, uint8_t tag[16]) {
    uint8_t otk_blk[64];
    chacha20_block(key, 0u, nonce, otk_blk);
    Poly1305 st;
    poly1305_init(&st, otk_blk);
    poly1305_update_padded(&st, aad, aad_len);
    poly1305_update_padded(&st, ct, ct_len);

    uint8_t len_blk[16];
    memset(len_blk, 0, sizeof(len_blk));
    store_le32(len_blk + 0, (uint32_t)aad_len);
    store_le32(len_blk + 8, (uint32_t)ct_len);
    poly1305_block(&st, len_blk, 1ULL << 24);
    poly1305_finish(&st, tag);
}

static void aead_seal(const uint8_t key[32], const uint8_t nonce[12],
                      const uint8_t *aad, size_t aad_len,
                      const uint8_t *pt, size_t pt_len,
                      uint8_t *ct, uint8_t tag[16]) {
    chacha20_xor(key, 1u, nonce, pt, ct, pt_len);
    aead_poly_tag(key, nonce, aad, aad_len, ct, pt_len, tag);
}

static int ct_tag_eq(const uint8_t a[16], const uint8_t b[16]) {
    uint32_t diff = 0;
    for (int i = 0; i < 16; i++) {
        diff |= (uint32_t)(a[i] ^ b[i]);
    }
    return diff == 0 ? 1 : 0;
}

static int aead_open(const uint8_t key[32], const uint8_t nonce[12],
                     const uint8_t *aad, size_t aad_len,
                     const uint8_t *ct, size_t ct_len,
                     const uint8_t tag[16], uint8_t *pt) {
    uint8_t expected[16];
    aead_poly_tag(key, nonce, aad, aad_len, ct, ct_len, expected);
    if (!ct_tag_eq(expected, tag)) {
        return 0;
    }
    chacha20_xor(key, 1u, nonce, ct, pt, ct_len);
    return 1;
}

static int verify_rfc8439_kats(void) {
    /* 1. Section 2.3.2 ChaCha20 block test vector */
    uint8_t blk_key[32];
    for (int i = 0; i < 32; i++) {
        blk_key[i] = (uint8_t)i;
    }
    const uint8_t blk_nonce[12] = {0, 0, 0, 9, 0, 0, 0, 0x4a, 0, 0, 0, 0};
    uint8_t blk_out[64];
    chacha20_block(blk_key, 1u, blk_nonce, blk_out);
    if (load_le32(blk_out + 0) != 0xe4e7f110u ||
        load_le32(blk_out + 60) != 0x4e3c50a2u) {
        return 0;
    }

    /* 2. Section 2.5.2 Poly1305 MAC test vector */
    const uint8_t poly_key[32] = {
        0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33,
        0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06, 0xa8,
        0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd,
        0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49, 0xf5, 0x1b};
    const uint8_t poly_msg[34] = "Cryptographic Forum Research Group";
    const uint8_t poly_exp[16] = {
        0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6,
        0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa9};
    uint8_t poly_tag[16];
    poly1305_mac_raw(poly_key, poly_msg, 34, poly_tag);
    if (!ct_tag_eq(poly_tag, poly_exp)) {
        return 0;
    }

    /* 3. Section 2.8.2 AEAD test vector + tamper rejection */
    uint8_t aead_key[32];
    for (int i = 0; i < 32; i++) {
        aead_key[i] = (uint8_t)(0x80 + i);
    }
    const uint8_t aead_nonce[12] = {
        0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47};
    const uint8_t aead_aad[12] = {
        0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7};
    const char *pt_str =
        "Ladies and Gentlemen of the class of '99: If I could offer you only "
        "one tip for the future, sunscreen would be it.";
    const uint8_t *aead_pt = (const uint8_t *)pt_str;
    const size_t pt_len = 114;
    const uint8_t exp_tag[16] = {
        0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a,
        0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91};

    uint8_t ct[114];
    uint8_t dec[114];
    uint8_t tag[16];
    aead_seal(aead_key, aead_nonce, aead_aad, 12, aead_pt, pt_len, ct, tag);
    if (!ct_tag_eq(tag, exp_tag)) {
        return 0;
    }
    if (ct[0] != 0xd3u || ct[1] != 0x1au || ct[112] != 0x61u || ct[113] != 0x16u) {
        return 0;
    }
    if (!aead_open(aead_key, aead_nonce, aead_aad, 12, ct, pt_len, tag, dec)) {
        return 0;
    }
    if (memcmp(dec, aead_pt, pt_len) != 0) {
        return 0;
    }

    /* Tamper rejection: flip 1 bit in ciphertext and in tag */
    ct[57] ^= 0x01u;
    if (aead_open(aead_key, aead_nonce, aead_aad, 12, ct, pt_len, tag, dec)) {
        return 0;
    }
    ct[57] ^= 0x01u;
    tag[8] ^= 0x80u;
    if (aead_open(aead_key, aead_nonce, aead_aad, 12, ct, pt_len, tag, dec)) {
        return 0;
    }
    return 1;
}

static uint32_t lcg_fill(uint32_t seed, uint8_t *buf, size_t len) {
    uint32_t s = seed;
    for (size_t i = 0; i < len; i++) {
        s = s * LCG_MUL + LCG_INC;
        buf[i] = (uint8_t)((s >> 16) & 0xffu);
    }
    return s;
}

static uint32_t fnv32_update(uint32_t h, const uint8_t *buf, size_t len) {
    for (size_t i = 0; i < len; i++) {
        h = (h ^ (uint32_t)buf[i]) * FNV32_PRIME;
    }
    return h;
}

int main(void) {
    int kat_ok = verify_rfc8439_kats();

    uint8_t *pt = (uint8_t *)malloc(MAX_MSG_LEN);
    uint8_t *ct = (uint8_t *)malloc(MAX_MSG_LEN);
    uint8_t *dec = (uint8_t *)malloc(MAX_MSG_LEN);
    if (!pt || !ct || !dec) {
        free(pt);
        free(ct);
        free(dec);
        return 1;
    }

    uint8_t key[32];
    uint8_t nonce[12];
    uint8_t aad[MAX_AAD_LEN];
    uint8_t tag[16];
    uint8_t tag_xor[16];
    memset(tag_xor, 0, sizeof(tag_xor));

    uint32_t seed = 0x5a3d8439u;
    uint32_t ct_hash = FNV32_OFFSET;
    int verified = 0;
    long long total_bytes = 0;

    for (int pkt = 0; pkt < NUM_PACKETS; pkt++) {
        size_t msg_len = (size_t)(BASE_MSG_LEN + (pkt % 19) * 37);
        size_t aad_len = (size_t)(13 + (pkt % 11));

        seed = lcg_fill(seed, key, 32);
        for (int k = 0; k < 16; k++) {
            key[k] ^= tag_xor[k];
        }
        seed = lcg_fill(seed, nonce, 12);
        seed = lcg_fill(seed, aad, aad_len);
        seed = lcg_fill(seed, pt, msg_len);

        aead_seal(key, nonce, aad, aad_len, pt, msg_len, ct, tag);
        int open_ok = aead_open(key, nonce, aad, aad_len, ct, msg_len, tag, dec);
        if (open_ok && memcmp(dec, pt, msg_len) == 0) {
            verified += 1;
        }
        for (int k = 0; k < 16; k++) {
            tag_xor[k] ^= tag[k];
        }
        ct_hash = fnv32_update(ct_hash, ct, msg_len);
        total_bytes += (long long)msg_len;
    }

    static const char HEX[] = "0123456789abcdef";
    char tag_hex[33];
    for (int k = 0; k < 16; k++) {
        tag_hex[k * 2] = HEX[(tag_xor[k] >> 4) & 15];
        tag_hex[k * 2 + 1] = HEX[tag_xor[k] & 15];
    }
    tag_hex[32] = '\0';

    char fnv_hex[9];
    for (int k = 0; k < 8; k++) {
        fnv_hex[k] = HEX[(ct_hash >> (28 - k * 4)) & 15u];
    }
    fnv_hex[8] = '\0';

    int ok = (kat_ok == 1 && verified == NUM_PACKETS) ? 1 : 0;
    printf("crypto_chacha20_poly1305 packets=%d bytes=%lld verified=%d "
           "kat_ok=%d ok=%d tag_xor=%s ct_fnv32=%s\n",
           NUM_PACKETS, total_bytes, verified, kat_ok, ok, tag_hex, fnv_hex);

    free(pt);
    free(ct);
    free(dec);
    return ok ? 0 : 1;
}
