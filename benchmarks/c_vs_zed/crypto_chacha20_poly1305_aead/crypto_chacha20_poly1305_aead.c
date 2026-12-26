/*
 * RFC 8439 ChaCha20-Poly1305 AEAD Benchmark (Strict C99)
 *
 * Encrypts, authenticates, verifies, and decrypts 1 MiB (1,048,576 bytes) of
 * deterministic synthetic messages across 64 frames per scale, plus the RFC 8439
 * Section 2.8.2 known-answer test (including tamper rejection), printing the
 * exact 16-byte authentication tag XOR rollup.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FRAMES_PER_SCALE 64
#define FRAME_BASE_LEN 16384
#define MAX_FRAME_LEN (FRAME_BASE_LEN + 14)
#define MAX_AAD_LEN 24
#define LCG_MUL 1664525u
#define LCG_INC 1013904223u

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

static uint32_t rotl32(uint32_t x, unsigned int n) {
    return (x << n) | (x >> (32u - n));
}

static void quarter_round(uint32_t *a, uint32_t *b, uint32_t *c, uint32_t *d) {
    *a += *b;
    *d = rotl32(*d ^ *a, 16u);
    *c += *d;
    *b = rotl32(*b ^ *c, 12u);
    *a += *b;
    *d = rotl32(*d ^ *a, 8u);
    *c += *d;
    *b = rotl32(*b ^ *c, 7u);
}

static void chacha20_block(const uint32_t st[16], uint32_t out[16]) {
    uint32_t x[16];
    for (int i = 0; i < 16; i++) {
        x[i] = st[i];
    }
    for (int r = 0; r < 10; r++) {
        quarter_round(&x[0], &x[4], &x[8], &x[12]);
        quarter_round(&x[1], &x[5], &x[9], &x[13]);
        quarter_round(&x[2], &x[6], &x[10], &x[14]);
        quarter_round(&x[3], &x[7], &x[11], &x[15]);
        quarter_round(&x[0], &x[5], &x[10], &x[15]);
        quarter_round(&x[1], &x[6], &x[11], &x[12]);
        quarter_round(&x[2], &x[7], &x[8], &x[13]);
        quarter_round(&x[3], &x[4], &x[9], &x[14]);
    }
    for (int i = 0; i < 16; i++) {
        out[i] = x[i] + st[i];
    }
}

static void chacha20_xor(const uint8_t key[32], uint32_t counter,
                         const uint8_t nonce[12], const uint8_t *src,
                         uint8_t *dst, size_t len) {
    uint32_t st[16];
    uint32_t ks[16];
    uint8_t kbytes[64];

    st[0] = 0x61707865u;
    st[1] = 0x3320646eu;
    st[2] = 0x79622d32u;
    st[3] = 0x6b206574u;
    for (int i = 0; i < 8; i++) {
        st[4 + i] = load_le32(key + i * 4);
    }
    st[12] = counter;
    st[13] = load_le32(nonce + 0);
    st[14] = load_le32(nonce + 4);
    st[15] = load_le32(nonce + 8);

    size_t off = 0;
    while (off < len) {
        chacha20_block(st, ks);
        st[12] += 1u;
        size_t rem = len - off;
        if (rem >= 64u) {
            for (int w = 0; w < 16; w++) {
                uint32_t v = ks[w];
                size_t p = off + (size_t)w * 4u;
                dst[p + 0] = (uint8_t)(src[p + 0] ^ (v & 0xffu));
                dst[p + 1] = (uint8_t)(src[p + 1] ^ ((v >> 8) & 0xffu));
                dst[p + 2] = (uint8_t)(src[p + 2] ^ ((v >> 16) & 0xffu));
                dst[p + 3] = (uint8_t)(src[p + 3] ^ ((v >> 24) & 0xffu));
            }
            off += 64u;
        } else {
            for (int w = 0; w < 16; w++) {
                store_le32(kbytes + w * 4, ks[w]);
            }
            for (size_t i = 0; i < rem; i++) {
                dst[off + i] = (uint8_t)(src[off + i] ^ kbytes[i]);
            }
            off = len;
        }
    }
}

typedef struct {
    uint64_t r[5];
    uint64_t s[4];
    uint64_t h[5];
    uint64_t pad[4];
} Poly1305State;

static void poly1305_init(Poly1305State *st, const uint8_t otk[32]) {
    uint64_t t0 = load_le32(otk + 0);
    uint64_t t1 = load_le32(otk + 4);
    uint64_t t2 = load_le32(otk + 8);
    uint64_t t3 = load_le32(otk + 12);

    st->r[0] = t0 & 0x3ffffffULL;
    st->r[1] = ((t0 >> 26) | (t1 << 6)) & 0x3ffff03ULL;
    st->r[2] = ((t1 >> 20) | (t2 << 12)) & 0x3ffc0ffULL;
    st->r[3] = ((t2 >> 14) | (t3 << 18)) & 0x3f03fffULL;
    st->r[4] = (t3 >> 8) & 0x00fffffULL;

    st->s[0] = st->r[1] * 5ULL;
    st->s[1] = st->r[2] * 5ULL;
    st->s[2] = st->r[3] * 5ULL;
    st->s[3] = st->r[4] * 5ULL;

    for (int i = 0; i < 5; i++) {
        st->h[i] = 0ULL;
    }
    st->pad[0] = load_le32(otk + 16);
    st->pad[1] = load_le32(otk + 20);
    st->pad[2] = load_le32(otk + 24);
    st->pad[3] = load_le32(otk + 28);
}

static void poly1305_block16(Poly1305State *st, const uint8_t blk[16]) {
    uint64_t b0 = load_le32(blk + 0);
    uint64_t b1 = load_le32(blk + 4);
    uint64_t b2 = load_le32(blk + 8);
    uint64_t b3 = load_le32(blk + 12);

    uint64_t a0 = st->h[0] + (b0 & 0x3ffffffULL);
    uint64_t a1 = st->h[1] + (((b0 >> 26) | (b1 << 6)) & 0x3ffffffULL);
    uint64_t a2 = st->h[2] + (((b1 >> 20) | (b2 << 12)) & 0x3ffffffULL);
    uint64_t a3 = st->h[3] + (((b2 >> 14) | (b3 << 18)) & 0x3ffffffULL);
    uint64_t a4 = st->h[4] + ((b3 >> 8) | (1ULL << 24));

    uint64_t r0 = st->r[0], r1 = st->r[1], r2 = st->r[2], r3 = st->r[3], r4 = st->r[4];
    uint64_t s1 = st->s[0], s2 = st->s[1], s3 = st->s[2], s4 = st->s[3];

    uint64_t d0 = a0 * r0 + a1 * s4 + a2 * s3 + a3 * s2 + a4 * s1;
    uint64_t d1 = a0 * r1 + a1 * r0 + a2 * s4 + a3 * s3 + a4 * s2 + (d0 >> 26);
    uint64_t d2 = a0 * r2 + a1 * r1 + a2 * r0 + a3 * s4 + a4 * s3 + (d1 >> 26);
    uint64_t d3 = a0 * r3 + a1 * r2 + a2 * r1 + a3 * r0 + a4 * s4 + (d2 >> 26);
    uint64_t d4 = a0 * r4 + a1 * r3 + a2 * r2 + a3 * r1 + a4 * r0 + (d3 >> 26);

    uint64_t o0 = (d0 & 0x3ffffffULL) + (d4 >> 26) * 5ULL;
    st->h[0] = o0 & 0x3ffffffULL;
    st->h[1] = (d1 & 0x3ffffffULL) + (o0 >> 26);
    st->h[2] = d2 & 0x3ffffffULL;
    st->h[3] = d3 & 0x3ffffffULL;
    st->h[4] = d4 & 0x3ffffffULL;
}

static void poly1305_feed_padded16(Poly1305State *st, const uint8_t *data, size_t len) {
    size_t off = 0;
    while (off + 16u <= len) {
        poly1305_block16(st, data + off);
        off += 16u;
    }
    size_t rem = len - off;
    if (rem > 0u) {
        uint8_t tail[16];
        memset(tail, 0, sizeof(tail));
        memcpy(tail, data + off, rem);
        poly1305_block16(st, tail);
    }
}

static void poly1305_finish(Poly1305State *st, uint8_t tag[16]) {
    uint64_t t2 = st->h[2] + (st->h[1] >> 26);
    uint64_t t3 = st->h[3] + (t2 >> 26);
    uint64_t t4 = st->h[4] + (t3 >> 26);
    uint64_t t0 = st->h[0] + (t4 >> 26) * 5ULL;
    uint64_t h0 = t0 & 0x3ffffffULL;
    uint64_t h1 = (st->h[1] & 0x3ffffffULL) + (t0 >> 26);
    uint64_t h2 = t2 & 0x3ffffffULL;
    uint64_t h3 = t3 & 0x3ffffffULL;
    uint64_t h4 = t4 & 0x3ffffffULL;

    uint64_t g0 = h0 + 5ULL;
    uint64_t g1 = h1 + (g0 >> 26);
    uint64_t g2 = h2 + (g1 >> 26);
    uint64_t g3 = h3 + (g2 >> 26);
    uint64_t g4 = h4 + (g3 >> 26);

    uint64_t m = (g4 >> 26) * 0x3ffffffULL;
    uint64_t k0 = h0 ^ (m & (h0 ^ (g0 & 0x3ffffffULL)));
    uint64_t k1 = h1 ^ (m & (h1 ^ (g1 & 0x3ffffffULL)));
    uint64_t k2 = h2 ^ (m & (h2 ^ (g2 & 0x3ffffffULL)));
    uint64_t k3 = h3 ^ (m & (h3 ^ (g3 & 0x3ffffffULL)));
    uint64_t k4 = h4 ^ (m & (h4 ^ (g4 & 0x3ffffffULL)));

    uint64_t f0 = ((k0 | (k1 << 26)) & 0xffffffffULL) + st->pad[0];
    uint64_t f1 = (f0 >> 32) + (((k1 >> 6) | (k2 << 20)) & 0xffffffffULL) + st->pad[1];
    uint64_t f2 = (f1 >> 32) + (((k2 >> 12) | (k3 << 14)) & 0xffffffffULL) + st->pad[2];
    uint64_t f3 = (f2 >> 32) + (((k3 >> 18) | (k4 << 8)) & 0xffffffffULL) + st->pad[3];

    store_le32(tag + 0, (uint32_t)(f0 & 0xffffffffULL));
    store_le32(tag + 4, (uint32_t)(f1 & 0xffffffffULL));
    store_le32(tag + 8, (uint32_t)(f2 & 0xffffffffULL));
    store_le32(tag + 12, (uint32_t)(f3 & 0xffffffffULL));
}

static void aead_poly_tag(const uint8_t key[32], const uint8_t nonce[12],
                          const uint8_t *aad, size_t aad_len,
                          const uint8_t *ct, size_t ct_len, uint8_t tag[16]) {
    uint8_t zero32[32];
    uint8_t otk[32];
    memset(zero32, 0, sizeof(zero32));
    chacha20_xor(key, 0u, nonce, zero32, otk, 32u);

    Poly1305State pst;
    poly1305_init(&pst, otk);
    poly1305_feed_padded16(&pst, aad, aad_len);
    poly1305_feed_padded16(&pst, ct, ct_len);

    uint8_t lens[16];
    memset(lens, 0, sizeof(lens));
    store_le32(lens + 0, (uint32_t)aad_len);
    store_le32(lens + 8, (uint32_t)ct_len);
    poly1305_block16(&pst, lens);
    poly1305_finish(&pst, tag);
}

static void aead_seal(const uint8_t key[32], const uint8_t nonce[12],
                      const uint8_t *aad, size_t aad_len,
                      const uint8_t *pt, size_t pt_len,
                      uint8_t *ct, uint8_t tag[16]) {
    chacha20_xor(key, 1u, nonce, pt, ct, pt_len);
    aead_poly_tag(key, nonce, aad, aad_len, ct, pt_len, tag);
}

static int ct_tag_eq(const uint8_t a[16], const uint8_t b[16]) {
    uint32_t diff = 0u;
    for (int i = 0; i < 16; i++) {
        diff |= (uint32_t)(a[i] ^ b[i]);
    }
    return diff == 0u ? 1 : 0;
}

static int aead_open(const uint8_t key[32], const uint8_t nonce[12],
                     const uint8_t *aad, size_t aad_len,
                     const uint8_t *ct, size_t ct_len,
                     const uint8_t tag[16], uint8_t *pt_out) {
    uint8_t calc[16];
    aead_poly_tag(key, nonce, aad, aad_len, ct, ct_len, calc);
    if (!ct_tag_eq(calc, tag)) {
        return 0;
    }
    chacha20_xor(key, 1u, nonce, ct, pt_out, ct_len);
    return 1;
}

static int run_rfc8439_kat(void) {
    static const uint8_t key[32] = {
        0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
        0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f,
        0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97,
        0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f
    };
    static const uint8_t nonce[12] = {
        0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47
    };
    static const uint8_t aad[12] = {
        0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7
    };
    static const char pt_str[] =
        "Ladies and Gentlemen of the class of '99: "
        "If I could offer you only one tip for the future, sunscreen would be it.";
    static const uint8_t exp_tag[16] = {
        0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a,
        0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91
    };

    size_t pt_len = strlen(pt_str);
    uint8_t ct[128];
    uint8_t dec[128];
    uint8_t tag[16];
    uint8_t bad_tag[16];

    aead_seal(key, nonce, aad, sizeof(aad), (const uint8_t *)pt_str, pt_len, ct, tag);
    if (!ct_tag_eq(tag, exp_tag)) {
        return 0;
    }
    if (!aead_open(key, nonce, aad, sizeof(aad), ct, pt_len, tag, dec)) {
        return 0;
    }
    if (memcmp(dec, pt_str, pt_len) != 0) {
        return 0;
    }
    memcpy(bad_tag, tag, 16u);
    bad_tag[15] ^= 0x01u;
    if (aead_open(key, nonce, aad, sizeof(aad), ct, pt_len, bad_tag, dec)) {
        return 0;
    }
    return 1;
}

static uint32_t lcg_fill(uint32_t s, uint8_t *buf, size_t n) {
    for (size_t i = 0; i < n; i++) {
        s = s * LCG_MUL + LCG_INC;
        buf[i] = (uint8_t)(s >> 24);
    }
    return s;
}

static int parse_cli_scale(int argc, char **argv) {
    const char *s = NULL;
    if (argc <= 1) {
        return 1;
    }
    if ((strcmp(argv[1], "--scale") == 0 || strcmp(argv[1], "-s") == 0) && argc > 2) {
        s = argv[2];
    } else {
        s = argv[1];
    }
    long v = strtol(s, NULL, 10);
    return (v >= 1 && v <= 10000) ? (int)v : 1;
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int total_frames = scale * FRAMES_PER_SCALE;
    int kat_ok = run_rfc8439_kat();

    uint8_t *pt = (uint8_t *)malloc(MAX_FRAME_LEN);
    uint8_t *ct = (uint8_t *)malloc(MAX_FRAME_LEN);
    uint8_t *dec = (uint8_t *)malloc(MAX_FRAME_LEN);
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

    long long total_bytes = 0;
    int verified = 0;

    for (int f = 0; f < total_frames; f++) {
        int delta = (f / 2) % 15;
        size_t msg_len = (size_t)((f % 2 == 0) ? (FRAME_BASE_LEN - delta)
                                               : (FRAME_BASE_LEN + delta));
        size_t aad_len = (size_t)(12 + (f % 13));

        uint32_t s = 2654435769u + (uint32_t)f * 40503u;
        s = lcg_fill(s, key, 32u);
        s = lcg_fill(s, nonce, 12u);
        s = lcg_fill(s, aad, aad_len);
        (void)lcg_fill(s, pt, msg_len);

        aead_seal(key, nonce, aad, aad_len, pt, msg_len, ct, tag);
        int open_ok = aead_open(key, nonce, aad, aad_len, ct, msg_len, tag, dec);
        if (open_ok && memcmp(dec, pt, msg_len) == 0) {
            verified += 1;
        }
        for (int k = 0; k < 16; k++) {
            tag_xor[k] ^= tag[k];
        }
        total_bytes += (long long)msg_len;
    }

    char hex[33];
    static const char hd[16] = "0123456789abcdef";
    for (int k = 0; k < 16; k++) {
        hex[k * 2] = hd[(tag_xor[k] >> 4) & 15];
        hex[k * 2 + 1] = hd[tag_xor[k] & 15];
    }
    hex[32] = '\0';

    int ok = (kat_ok == 1 && verified == total_frames) ? 1 : 0;
    printf("crypto_chacha20_poly1305_aead scale=%d frames=%d bytes=%lld "
           "verified=%d kat_ok=%d ok=%d tag_xor=%s\n",
           scale, total_frames, total_bytes, verified, kat_ok, ok, hex);

    free(pt);
    free(ct);
    free(dec);
    return ok ? 0 : 1;
}
