/*
 * RFC 8439 ChaCha20-Poly1305 Streaming AEAD Benchmark (Pure C99).
 *
 * Implements RFC 8439 ChaCha20 (20-round quarter-round XOR stream, 32-bit
 * arithmetic) and portable 5x26-bit Poly1305 130-bit MAC (no 128-bit types),
 * validates against the RFC 8439 Section 2.8.2 AEAD test vector, and runs a
 * deterministic streaming AEAD encrypt + authenticate + decrypt + verify
 * workload over 262,144 bytes across 64 frames per round with exact 128-bit
 * tag XOR checksum and full round-trip plaintext verification.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    NUM_ROUNDS = 64,
    NUM_FRAMES = 64,
    FRAME_BYTES = 4096,
    STREAM_BYTES = NUM_FRAMES * FRAME_BYTES,
    AAD_BYTES = 16
};

static uint32_t le32(const uint8_t *b, size_t off) {
    return ((uint32_t)b[off]) |
           ((uint32_t)b[off + 1] << 8) |
           ((uint32_t)b[off + 2] << 16) |
           ((uint32_t)b[off + 3] << 24);
}

static void store_le32(uint8_t *b, size_t off, uint32_t v) {
    b[off] = (uint8_t)(v & 0xffu);
    b[off + 1] = (uint8_t)((v >> 8) & 0xffu);
    b[off + 2] = (uint8_t)((v >> 16) & 0xffu);
    b[off + 3] = (uint8_t)((v >> 24) & 0xffu);
}

static uint32_t rotl32(uint32_t x, unsigned int n) {
    return (x << n) | (x >> (32u - n));
}

static void chacha20_qr(uint32_t *a, uint32_t *b, uint32_t *c, uint32_t *d) {
    *a += *b;
    *d = rotl32(*d ^ *a, 16u);
    *c += *d;
    *b = rotl32(*b ^ *c, 12u);
    *a += *b;
    *d = rotl32(*d ^ *a, 8u);
    *c += *d;
    *b = rotl32(*b ^ *c, 7u);
}

static void chacha20_xor(const uint8_t key[32], uint32_t counter,
                         const uint8_t nonce[12], const uint8_t *src,
                         uint8_t *dst, size_t len) {
    const uint32_t s0 = 0x61707865u;
    const uint32_t s1 = 0x3320646eu;
    const uint32_t s2 = 0x79622d32u;
    const uint32_t s3 = 0x6b206574u;
    const uint32_t s4 = le32(key, 0);
    const uint32_t s5 = le32(key, 4);
    const uint32_t s6 = le32(key, 8);
    const uint32_t s7 = le32(key, 12);
    const uint32_t s8 = le32(key, 16);
    const uint32_t s9 = le32(key, 20);
    const uint32_t s10 = le32(key, 24);
    const uint32_t s11 = le32(key, 28);
    const uint32_t s13 = le32(nonce, 0);
    const uint32_t s14 = le32(nonce, 4);
    const uint32_t s15 = le32(nonce, 8);

    uint32_t blk = counter;
    size_t off = 0;
    while (off < len) {
        uint32_t x0 = s0, x1 = s1, x2 = s2, x3 = s3;
        uint32_t x4 = s4, x5 = s5, x6 = s6, x7 = s7;
        uint32_t x8 = s8, x9 = s9, x10 = s10, x11 = s11;
        uint32_t x12 = blk, x13 = s13, x14 = s14, x15 = s15;

        for (int r = 0; r < 10; r++) {
            chacha20_qr(&x0, &x4, &x8, &x12);
            chacha20_qr(&x1, &x5, &x9, &x13);
            chacha20_qr(&x2, &x6, &x10, &x14);
            chacha20_qr(&x3, &x7, &x11, &x15);
            chacha20_qr(&x0, &x5, &x10, &x15);
            chacha20_qr(&x1, &x6, &x11, &x12);
            chacha20_qr(&x2, &x7, &x8, &x13);
            chacha20_qr(&x3, &x4, &x9, &x14);
        }

        uint32_t out_w[16] = {
            x0 + s0, x1 + s1, x2 + s2, x3 + s3,
            x4 + s4, x5 + s5, x6 + s6, x7 + s7,
            x8 + s8, x9 + s9, x10 + s10, x11 + s11,
            x12 + blk, x13 + s13, x14 + s14, x15 + s15
        };

        size_t rem = len - off;
        if (rem >= 64u) {
            for (size_t i = 0; i < 16u; i++) {
                uint32_t w = out_w[i];
                size_t p = off + i * 4u;
                dst[p] = (uint8_t)(src[p] ^ (uint8_t)(w & 0xffu));
                dst[p + 1] = (uint8_t)(src[p + 1] ^ (uint8_t)((w >> 8) & 0xffu));
                dst[p + 2] = (uint8_t)(src[p + 2] ^ (uint8_t)((w >> 16) & 0xffu));
                dst[p + 3] = (uint8_t)(src[p + 3] ^ (uint8_t)((w >> 24) & 0xffu));
            }
            off += 64u;
        } else {
            uint8_t ks[64];
            for (size_t i = 0; i < 16u; i++) {
                store_le32(ks, i * 4u, out_w[i]);
            }
            for (size_t i = 0; i < rem; i++) {
                dst[off + i] = (uint8_t)(src[off + i] ^ ks[i]);
            }
            off = len;
        }
        blk += 1u;
    }
}

typedef struct {
    int64_t r0, r1, r2, r3, r4;
    int64_t s1, s2, s3, s4;
    int64_t h0, h1, h2, h3, h4;
    uint32_t pad0, pad1, pad2, pad3;
} Poly1305State;

static void poly1305_init(Poly1305State *st, const uint8_t otk[32]) {
    uint32_t t0 = le32(otk, 0);
    uint32_t t1 = le32(otk, 4);
    uint32_t t2 = le32(otk, 8);
    uint32_t t3 = le32(otk, 12);

    st->r0 = (int64_t)(t0 & 0x03ffffffu);
    st->r1 = (int64_t)(((t0 >> 26) | (t1 << 6)) & 0x03ffff03u);
    st->r2 = (int64_t)(((t1 >> 20) | (t2 << 12)) & 0x03ffc0ffu);
    st->r3 = (int64_t)(((t2 >> 14) | (t3 << 18)) & 0x03f03fffu);
    st->r4 = (int64_t)((t3 >> 8) & 0x000fffffu);

    st->s1 = st->r1 * 5;
    st->s2 = st->r2 * 5;
    st->s3 = st->r3 * 5;
    st->s4 = st->r4 * 5;

    st->h0 = 0;
    st->h1 = 0;
    st->h2 = 0;
    st->h3 = 0;
    st->h4 = 0;

    st->pad0 = le32(otk, 16);
    st->pad1 = le32(otk, 20);
    st->pad2 = le32(otk, 24);
    st->pad3 = le32(otk, 28);
}

static void poly1305_blocks(Poly1305State *st, const uint8_t *data, size_t len,
                            int64_t hibit) {
    const int64_t r0 = st->r0, r1 = st->r1, r2 = st->r2, r3 = st->r3, r4 = st->r4;
    const int64_t s1 = st->s1, s2 = st->s2, s3 = st->s3, s4 = st->s4;
    int64_t h0 = st->h0, h1 = st->h1, h2 = st->h2, h3 = st->h3, h4 = st->h4;

    for (size_t off = 0; off + 16u <= len; off += 16u) {
        uint32_t b0 = le32(data, off);
        uint32_t b1 = le32(data, off + 4u);
        uint32_t b2 = le32(data, off + 8u);
        uint32_t b3 = le32(data, off + 12u);

        h0 += (int64_t)(b0 & 0x03ffffffu);
        h1 += (int64_t)(((b0 >> 26) | (b1 << 6)) & 0x03ffffffu);
        h2 += (int64_t)(((b1 >> 20) | (b2 << 12)) & 0x03ffffffu);
        h3 += (int64_t)(((b2 >> 14) | (b3 << 18)) & 0x03ffffffu);
        h4 += (int64_t)(b3 >> 8) | hibit;

        int64_t d0 = h0 * r0 + h1 * s4 + h2 * s3 + h3 * s2 + h4 * s1;
        int64_t d1 = h0 * r1 + h1 * r0 + h2 * s4 + h3 * s3 + h4 * s2 + (d0 >> 26);
        int64_t d2 = h0 * r2 + h1 * r1 + h2 * r0 + h3 * s4 + h4 * s3 + (d1 >> 26);
        int64_t d3 = h0 * r3 + h1 * r2 + h2 * r1 + h3 * r0 + h4 * s4 + (d2 >> 26);
        int64_t d4 = h0 * r4 + h1 * r3 + h2 * r2 + h3 * r1 + h4 * r0 + (d3 >> 26);

        int64_t o0 = (d0 & 0x03ffffff) + (d4 >> 26) * 5;
        h0 = o0 & 0x03ffffff;
        h1 = (d1 & 0x03ffffff) + (o0 >> 26);
        h2 = d2 & 0x03ffffff;
        h3 = d3 & 0x03ffffff;
        h4 = d4 & 0x03ffffff;
    }

    st->h0 = h0;
    st->h1 = h1;
    st->h2 = h2;
    st->h3 = h3;
    st->h4 = h4;
}

static void poly1305_update_padded16(Poly1305State *st, const uint8_t *data, size_t len) {
    size_t full = len & ~(size_t)15u;
    if (full > 0u) {
        poly1305_blocks(st, data, full, (int64_t)1 << 24);
    }
    size_t rem = len - full;
    if (rem > 0u) {
        uint8_t tail[16];
        memset(tail, 0, sizeof(tail));
        memcpy(tail, data + full, rem);
        poly1305_blocks(st, tail, 16u, (int64_t)1 << 24);
    }
}

static void poly1305_finish(Poly1305State *st, uint8_t tag[16]) {
    int64_t h0 = st->h0, h1 = st->h1, h2 = st->h2, h3 = st->h3, h4 = st->h4;

    int64_t c = h1 >> 26;
    h1 &= 0x03ffffff;
    h2 += c;
    c = h2 >> 26;
    h2 &= 0x03ffffff;
    h3 += c;
    c = h3 >> 26;
    h3 &= 0x03ffffff;
    h4 += c;
    c = h4 >> 26;
    h4 &= 0x03ffffff;
    h0 += c * 5;
    c = h0 >> 26;
    h0 &= 0x03ffffff;
    h1 += c;

    int64_t g0 = h0 + 5;
    c = g0 >> 26;
    g0 &= 0x03ffffff;
    int64_t g1 = h1 + c;
    c = g1 >> 26;
    g1 &= 0x03ffffff;
    int64_t g2 = h2 + c;
    c = g2 >> 26;
    g2 &= 0x03ffffff;
    int64_t g3 = h3 + c;
    c = g3 >> 26;
    g3 &= 0x03ffffff;
    int64_t g4 = h4 + c - ((int64_t)1 << 26);

    int64_t mask = (g4 >> 63);
    h0 = (h0 & mask) | (g0 & ~mask);
    h1 = (h1 & mask) | (g1 & ~mask);
    h2 = (h2 & mask) | (g2 & ~mask);
    h3 = (h3 & mask) | (g3 & ~mask);
    h4 = (h4 & mask) | (g4 & ~mask);

    uint64_t f0 = (uint64_t)((h0 | (h1 << 26)) & 0xffffffff);
    uint64_t f1 = (uint64_t)(((h1 >> 6) | (h2 << 20)) & 0xffffffff);
    uint64_t f2 = (uint64_t)(((h2 >> 12) | (h3 << 14)) & 0xffffffff);
    uint64_t f3 = (uint64_t)(((h3 >> 18) | (h4 << 8)) & 0xffffffff);

    f0 += (uint64_t)st->pad0;
    f1 += (uint64_t)st->pad1 + (f0 >> 32);
    f2 += (uint64_t)st->pad2 + (f1 >> 32);
    f3 += (uint64_t)st->pad3 + (f2 >> 32);

    store_le32(tag, 0, (uint32_t)(f0 & 0xffffffffu));
    store_le32(tag, 4, (uint32_t)(f1 & 0xffffffffu));
    store_le32(tag, 8, (uint32_t)(f2 & 0xffffffffu));
    store_le32(tag, 12, (uint32_t)(f3 & 0xffffffffu));
}

static void aead_poly1305_tag(const uint8_t key[32], const uint8_t nonce[12],
                              const uint8_t *aad, size_t aad_len,
                              const uint8_t *ct, size_t ct_len,
                              uint8_t tag[16]) {
    uint8_t z32[32];
    uint8_t otk[32];
    memset(z32, 0, sizeof(z32));
    chacha20_xor(key, 0u, nonce, z32, otk, 32u);

    Poly1305State st;
    poly1305_init(&st, otk);
    poly1305_update_padded16(&st, aad, aad_len);
    poly1305_update_padded16(&st, ct, ct_len);

    uint8_t len_blk[16];
    memset(len_blk, 0, sizeof(len_blk));
    store_le32(len_blk, 0, (uint32_t)(aad_len & 0xffffffffu));
    store_le32(len_blk, 4, (uint32_t)((uint64_t)aad_len >> 32));
    store_le32(len_blk, 8, (uint32_t)(ct_len & 0xffffffffu));
    store_le32(len_blk, 12, (uint32_t)((uint64_t)ct_len >> 32));
    poly1305_blocks(&st, len_blk, 16u, (int64_t)1 << 24);
    poly1305_finish(&st, tag);
}

static int ct_bytes_eq(const uint8_t *a, const uint8_t *b, size_t n) {
    uint8_t diff = 0u;
    for (size_t i = 0; i < n; i++) {
        diff |= (uint8_t)(a[i] ^ b[i]);
    }
    return diff == 0u ? 1 : 0;
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return 0;
}

static void from_hex(const char *s, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) {
        out[i] = (uint8_t)((hex_val(s[i * 2u]) << 4) | hex_val(s[i * 2u + 1u]));
    }
}

static int verify_rfc8439_vector(void) {
    static const char *const k_hex =
        "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f";
    static const char *const n_hex = "070000004041424344454647";
    static const char *const a_hex = "50515253c0c1c2c3c4c5c6c7";
    static const char *const pt_str =
        "Ladies and Gentlemen of the class of '99: If I could offer you only "
        "one tip for the future, sunscreen would be it.";
    static const char *const exp_ct_hex =
        "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6"
        "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36"
        "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc"
        "3ff4def08e4b7a9de576d26586cec64b6116";
    static const char *const exp_tag_hex = "1ae10b594f09e26a7e902ecbd0600691";

    uint8_t key[32], nonce[12], aad[12], pt[114], ct[114], dec[114];
    uint8_t exp_ct[114], tag[16], exp_tag[16];
    from_hex(k_hex, key, 32u);
    from_hex(n_hex, nonce, 12u);
    from_hex(a_hex, aad, 12u);
    memcpy(pt, pt_str, 114u);
    from_hex(exp_ct_hex, exp_ct, 114u);
    from_hex(exp_tag_hex, exp_tag, 16u);

    chacha20_xor(key, 1u, nonce, pt, ct, 114u);
    aead_poly1305_tag(key, nonce, aad, 12u, ct, 114u, tag);
    chacha20_xor(key, 1u, nonce, ct, dec, 114u);

    return ct_bytes_eq(ct, exp_ct, 114u) &&
           ct_bytes_eq(tag, exp_tag, 16u) &&
           ct_bytes_eq(pt, dec, 114u);
}

int main(void) {
    int rfc_ok = verify_rfc8439_vector();

    uint8_t key[32];
    uint8_t base_nonce[12];
    uint8_t prev_tag[16];
    uint8_t tag_xor[16];
    for (int i = 0; i < 32; i++) {
        key[i] = (uint8_t)((64 + i * 9) & 0xff);
    }
    for (int i = 0; i < 12; i++) {
        base_nonce[i] = (uint8_t)((16 + i * 13) & 0xff);
    }
    memset(prev_tag, 0, sizeof(prev_tag));
    memset(tag_xor, 0, sizeof(tag_xor));

    uint8_t pt[FRAME_BYTES];
    uint8_t ct[FRAME_BYTES];
    uint8_t dec[FRAME_BYTES];
    uint8_t nonce[12];
    uint8_t aad[AAD_BYTES];
    uint8_t tag[16];
    uint8_t vtag[16];

    int64_t verified_frames = 0;
    int64_t rt_match_bytes = 0;

    for (int round = 0; round < NUM_ROUNDS; round++) {
        for (int frame = 0; frame < NUM_FRAMES; frame++) {
            uint32_t seq = (uint32_t)(round * NUM_FRAMES + frame + 1);

            store_le32(nonce, 0, seq);
            for (int i = 4; i < 12; i++) {
                nonce[i] = (uint8_t)(base_nonce[i] ^ prev_tag[i - 4]);
            }

            store_le32(aad, 0, (uint32_t)round);
            store_le32(aad, 4, (uint32_t)frame);
            store_le32(aad, 8, (uint32_t)FRAME_BYTES);
            for (int i = 0; i < 4; i++) {
                aad[12 + i] = (uint8_t)(prev_tag[i] ^ prev_tag[12 + i]);
            }

            uint32_t s = 0x9e3779b9u ^ (seq * 2654435761u) ^ le32(prev_tag, 0);
            for (int w = 0; w < FRAME_BYTES / 4; w++) {
                s = s * 1664525u + 1013904223u;
                store_le32(pt, (size_t)w * 4u, s);
            }

            chacha20_xor(key, 1u, nonce, pt, ct, FRAME_BYTES);
            aead_poly1305_tag(key, nonce, aad, AAD_BYTES, ct, FRAME_BYTES, tag);
            aead_poly1305_tag(key, nonce, aad, AAD_BYTES, ct, FRAME_BYTES, vtag);
            int tag_ok = ct_bytes_eq(tag, vtag, 16u);
            chacha20_xor(key, 1u, nonce, ct, dec, FRAME_BYTES);
            int rt_ok = ct_bytes_eq(pt, dec, FRAME_BYTES);

            if (tag_ok && rt_ok) {
                verified_frames += 1;
                rt_match_bytes += FRAME_BYTES;
            }

            for (int i = 0; i < 16; i++) {
                tag_xor[i] = (uint8_t)(tag_xor[i] ^ tag[i]);
                prev_tag[i] = tag[i];
                key[i] = (uint8_t)(key[i] ^ tag[i]);
            }
        }
    }

    int64_t total_frames = (int64_t)NUM_ROUNDS * (int64_t)NUM_FRAMES;
    int64_t total_bytes = total_frames * (int64_t)FRAME_BYTES;

    printf("chacha20_poly1305_stream rounds=%d frames=%d frame_bytes=%d "
           "stream_bytes=%d rfc_ok=%d verified_frames=%" PRId64 "/%" PRId64
           " rt_match=%" PRId64 "/%" PRId64 " tag_xor=",
           NUM_ROUNDS, NUM_FRAMES, FRAME_BYTES, STREAM_BYTES, rfc_ok,
           verified_frames, total_frames, rt_match_bytes, total_bytes);
    for (int i = 0; i < 16; i++) {
        printf("%02x", (unsigned int)tag_xor[i]);
    }
    printf("\n");

    return (rfc_ok == 1 && verified_frames == total_frames &&
            rt_match_bytes == total_bytes) ? 0 : 1;
}
