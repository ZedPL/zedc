/*
 * Authenticated Multi-Primitive Cryptographic Pipeline Benchmark (C99)
 * BLAKE3 Merkle Tree + RFC 8439 ChaCha20-Poly1305 AEAD + NIST FIPS 202 SHA3-256 Transcript
 *
 * Pure deterministic computation, zero UB, -O3 -Wall -Wextra -Werror clean.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_EPOCHS 240
#define CHUNKS_PER_EPOCH 32
#define CHUNK_BYTES 1024
#define PAYLOAD_BYTES (CHUNKS_PER_EPOCH * CHUNK_BYTES)
#define AUDIT_SLICE_BYTES 1024

/* ---------- Utilities & Split-32 FNV-1a ---------- */

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static Fnv64 fnv64_init(void) {
    Fnv64 h;
    h.hi = 0xcbf29ce4u;
    h.lo = 0x84222325u;
    return h;
}

static Fnv64 fnv64_byte(Fnv64 h, uint8_t b) {
    uint32_t xlo = h.lo ^ (uint32_t)b;
    uint64_t p = (uint64_t)xlo * 435u;
    uint64_t nhi = (uint64_t)h.hi * 435u + (p >> 32) + ((uint64_t)(xlo & 0x00ffffffu) * 256u);
    h.hi = (uint32_t)(nhi & 0xffffffffu);
    h.lo = (uint32_t)(p & 0xffffffffu);
    return h;
}

static Fnv64 fnv64_bytes(Fnv64 h, const uint8_t *buf, size_t len) {
    for (size_t i = 0; i < len; i++) {
        h = fnv64_byte(h, buf[i]);
    }
    return h;
}

static uint32_t load_le32(const uint8_t *p) {
    return ((uint32_t)p[0]) | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static void store_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xffu);
    p[1] = (uint8_t)((v >> 8) & 0xffu);
    p[2] = (uint8_t)((v >> 16) & 0xffu);
    p[3] = (uint8_t)((v >> 24) & 0xffu);
}

static uint32_t rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

static uint32_t rotl32(uint32_t x, unsigned n) {
    return (x << n) | (x >> (32u - n));
}

static uint32_t xorshift32(uint32_t x) {
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return x;
}

static void print_hex(const uint8_t *b, size_t n) {
    static const char hx[17] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        putchar(hx[(b[i] >> 4) & 0xfu]);
        putchar(hx[b[i] & 0xfu]);
    }
}

/* ---------- BLAKE3 Merkle Tree (Exact Spec) ---------- */

static const uint32_t B3_IV[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

static const uint8_t B3_PERM[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

enum {
    B3_CHUNK_START = 1u,
    B3_CHUNK_END = 2u,
    B3_PARENT = 4u,
    B3_ROOT = 8u
};

static void b3_g(uint32_t v[16], size_t a, size_t b, size_t c, size_t d,
                 uint32_t mx, uint32_t my) {
    v[a] = v[a] + v[b] + mx;
    v[d] = rotr32(v[d] ^ v[a], 16);
    v[c] = v[c] + v[d];
    v[b] = rotr32(v[b] ^ v[c], 12);
    v[a] = v[a] + v[b] + my;
    v[d] = rotr32(v[d] ^ v[a], 8);
    v[c] = v[c] + v[d];
    v[b] = rotr32(v[b] ^ v[c], 7);
}

static void b3_compress(const uint32_t cv[8], const uint32_t block[16],
                        uint32_t counter_lo, uint32_t block_len, uint32_t flags,
                        uint32_t out[8]) {
    uint32_t v[16];
    uint32_t m[16];
    for (size_t i = 0; i < 8; i++) v[i] = cv[i];
    v[8] = B3_IV[0];
    v[9] = B3_IV[1];
    v[10] = B3_IV[2];
    v[11] = B3_IV[3];
    v[12] = counter_lo;
    v[13] = 0u;
    v[14] = block_len;
    v[15] = flags;
    for (size_t i = 0; i < 16; i++) m[i] = block[i];

    for (size_t r = 0; r < 7; r++) {
        b3_g(v, 0, 4, 8, 12, m[0], m[1]);
        b3_g(v, 1, 5, 9, 13, m[2], m[3]);
        b3_g(v, 2, 6, 10, 14, m[4], m[5]);
        b3_g(v, 3, 7, 11, 15, m[6], m[7]);
        b3_g(v, 0, 5, 10, 15, m[8], m[9]);
        b3_g(v, 1, 6, 11, 12, m[10], m[11]);
        b3_g(v, 2, 7, 8, 13, m[12], m[13]);
        b3_g(v, 3, 4, 9, 14, m[14], m[15]);
        if (r < 6) {
            uint32_t tmp[16];
            for (size_t i = 0; i < 16; i++) tmp[i] = m[B3_PERM[i]];
            for (size_t i = 0; i < 16; i++) m[i] = tmp[i];
        }
    }
    for (size_t i = 0; i < 8; i++) {
        out[i] = v[i] ^ v[i + 8];
    }
}

static void b3_hash_chunk(const uint8_t *chunk, uint32_t chunk_idx, uint32_t cv[8]) {
    uint32_t block[16];
    for (size_t i = 0; i < 8; i++) cv[i] = B3_IV[i];
    for (size_t b = 0; b < 16; b++) {
        for (size_t w = 0; w < 16; w++) {
            block[w] = load_le32(chunk + b * 64 + w * 4);
        }
        uint32_t fl = 0u;
        if (b == 0) fl |= B3_CHUNK_START;
        if (b == 15) fl |= B3_CHUNK_END;
        uint32_t next_cv[8];
        b3_compress(cv, block, chunk_idx, 64u, fl, next_cv);
        for (size_t i = 0; i < 8; i++) cv[i] = next_cv[i];
    }
}

static void b3_merkle_root(const uint8_t *data, size_t n_chunks, uint8_t out_root[32]) {
    uint32_t nodes[CHUNKS_PER_EPOCH * 8];
    for (size_t c = 0; c < n_chunks; c++) {
        b3_hash_chunk(data + c * CHUNK_BYTES, (uint32_t)c, nodes + c * 8);
    }
    size_t count = n_chunks;
    while (count > 1) {
        size_t pairs = count / 2;
        uint32_t fl = B3_PARENT | (pairs == 1 ? B3_ROOT : 0u);
        for (size_t p = 0; p < pairs; p++) {
            uint32_t block[16];
            for (size_t i = 0; i < 8; i++) {
                block[i] = nodes[(2 * p) * 8 + i];
                block[8 + i] = nodes[(2 * p + 1) * 8 + i];
            }
            uint32_t parent[8];
            b3_compress(B3_IV, block, 0u, 64u, fl, parent);
            for (size_t i = 0; i < 8; i++) nodes[p * 8 + i] = parent[i];
        }
        count = pairs;
    }
    for (size_t i = 0; i < 8; i++) {
        store_le32(out_root + i * 4, nodes[i]);
    }
}

static void b3_hash_empty(uint8_t out[32]) {
    uint32_t block[16];
    uint32_t res[8];
    memset(block, 0, sizeof(block));
    b3_compress(B3_IV, block, 0u, 0u, B3_CHUNK_START | B3_CHUNK_END | B3_ROOT, res);
    for (size_t i = 0; i < 8; i++) store_le32(out + i * 4, res[i]);
}

/* ---------- RFC 8439 ChaCha20-Poly1305 AEAD (5x26-bit Poly1305) ---------- */

static void chacha_qr(uint32_t *a, uint32_t *b, uint32_t *c, uint32_t *d) {
    *a += *b; *d ^= *a; *d = rotl32(*d, 16);
    *c += *d; *b ^= *c; *b = rotl32(*b, 12);
    *a += *b; *d ^= *a; *d = rotl32(*d, 8);
    *c += *d; *b ^= *c; *b = rotl32(*b, 7);
}

static void chacha20_xor(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12],
                         const uint8_t *src, uint8_t *dst, size_t len) {
    uint32_t st[16];
    st[0] = 0x61707865u;
    st[1] = 0x3320646eu;
    st[2] = 0x79622d32u;
    st[3] = 0x6b206574u;
    for (size_t i = 0; i < 8; i++) st[4 + i] = load_le32(key + i * 4);
    st[12] = counter;
    st[13] = load_le32(nonce + 0);
    st[14] = load_le32(nonce + 4);
    st[15] = load_le32(nonce + 8);

    size_t off = 0;
    while (off < len) {
        uint32_t x[16];
        for (size_t i = 0; i < 16; i++) x[i] = st[i];
        for (size_t r = 0; r < 10; r++) {
            chacha_qr(&x[0], &x[4], &x[8], &x[12]);
            chacha_qr(&x[1], &x[5], &x[9], &x[13]);
            chacha_qr(&x[2], &x[6], &x[10], &x[14]);
            chacha_qr(&x[3], &x[7], &x[11], &x[15]);
            chacha_qr(&x[0], &x[5], &x[10], &x[15]);
            chacha_qr(&x[1], &x[6], &x[11], &x[12]);
            chacha_qr(&x[2], &x[7], &x[8], &x[13]);
            chacha_qr(&x[3], &x[4], &x[9], &x[14]);
        }
        uint8_t ks[64];
        for (size_t i = 0; i < 16; i++) store_le32(ks + i * 4, x[i] + st[i]);
        size_t take = (len - off < 64) ? (len - off) : 64;
        for (size_t i = 0; i < take; i++) dst[off + i] = src[off + i] ^ ks[i];
        off += take;
        st[12] += 1u;
    }
}

static void poly_blocks(const uint32_t rk[5], uint32_t h[5],
                        const uint8_t *data, size_t len, uint32_t hibit) {
    uint64_t r0 = rk[0], r1 = rk[1], r2 = rk[2], r3 = rk[3], r4 = rk[4];
    uint64_t s1 = r1 * 5u, s2 = r2 * 5u, s3 = r3 * 5u, s4 = r4 * 5u;
    uint64_t h0 = h[0], h1 = h[1], h2 = h[2], h3 = h[3], h4 = h[4];
    size_t off = 0;
    while (off + 16 <= len) {
        uint32_t b0 = load_le32(data + off);
        uint32_t b1 = load_le32(data + off + 4);
        uint32_t b2 = load_le32(data + off + 8);
        uint32_t b3 = load_le32(data + off + 12);
        uint64_t a0 = h0 + (b0 & 0x3ffffffu);
        uint64_t a1 = h1 + (((b0 >> 26) | (b1 << 6)) & 0x3ffffffu);
        uint64_t a2 = h2 + (((b1 >> 20) | (b2 << 12)) & 0x3ffffffu);
        uint64_t a3 = h3 + (((b2 >> 14) | (b3 << 18)) & 0x3ffffffu);
        uint64_t a4 = h4 + ((b3 >> 8) | hibit);

        uint64_t d0 = a0 * r0 + a1 * s4 + a2 * s3 + a3 * s2 + a4 * s1;
        uint64_t d1 = a0 * r1 + a1 * r0 + a2 * s4 + a3 * s3 + a4 * s2 + (d0 >> 26);
        uint64_t d2 = a0 * r2 + a1 * r1 + a2 * r0 + a3 * s4 + a4 * s3 + (d1 >> 26);
        uint64_t d3 = a0 * r3 + a1 * r2 + a2 * r1 + a3 * r0 + a4 * s4 + (d2 >> 26);
        uint64_t d4 = a0 * r4 + a1 * r3 + a2 * r2 + a3 * r1 + a4 * r0 + (d3 >> 26);

        uint64_t o0 = (d0 & 0x3ffffffu) + (d4 >> 26) * 5u;
        h0 = o0 & 0x3ffffffu;
        h1 = (d1 & 0x3ffffffu) + (o0 >> 26);
        h2 = d2 & 0x3ffffffu;
        h3 = d3 & 0x3ffffffu;
        h4 = d4 & 0x3ffffffu;
        off += 16;
    }
    h[0] = (uint32_t)h0;
    h[1] = (uint32_t)h1;
    h[2] = (uint32_t)h2;
    h[3] = (uint32_t)h3;
    h[4] = (uint32_t)h4;
}

static void poly_feed_pad16(const uint32_t rk[5], uint32_t h[5],
                            const uint8_t *data, size_t len) {
    size_t full = len & ~(size_t)15u;
    if (full > 0) poly_blocks(rk, h, data, full, 1u << 24);
    size_t rem = len - full;
    if (rem > 0) {
        uint8_t tail[16];
        memset(tail, 0, sizeof(tail));
        memcpy(tail, data + full, rem);
        poly_blocks(rk, h, tail, 16, 1u << 24);
    }
}

static void poly1305_aead_tag(const uint8_t key[32], const uint8_t nonce[12],
                              const uint8_t *aad, size_t aad_len,
                              const uint8_t *ct, size_t ct_len,
                              uint8_t tag[16]) {
    uint8_t z32[32];
    uint8_t otk[32];
    memset(z32, 0, sizeof(z32));
    chacha20_xor(key, 0u, nonce, z32, otk, 32);

    uint32_t t0 = load_le32(otk + 0);
    uint32_t t1 = load_le32(otk + 4);
    uint32_t t2 = load_le32(otk + 8);
    uint32_t t3 = load_le32(otk + 12);
    uint32_t rk[5];
    rk[0] = t0 & 0x03ffffffu;
    rk[1] = ((t0 >> 26) | (t1 << 6)) & 0x03ffff03u;
    rk[2] = ((t1 >> 20) | (t2 << 12)) & 0x03ffc0ffu;
    rk[3] = ((t2 >> 14) | (t3 << 18)) & 0x03f03fffu;
    rk[4] = (t3 >> 8) & 0x000fffffu;

    uint32_t h[5] = {0, 0, 0, 0, 0};
    poly_feed_pad16(rk, h, aad, aad_len);
    poly_feed_pad16(rk, h, ct, ct_len);
    uint8_t lens[16];
    memset(lens, 0, sizeof(lens));
    store_le32(lens + 0, (uint32_t)aad_len);
    store_le32(lens + 8, (uint32_t)ct_len);
    poly_blocks(rk, h, lens, 16, 1u << 24);

    uint64_t a0 = h[0], a1 = h[1], a2 = h[2], a3 = h[3], a4 = h[4];
    uint64_t c2 = a2 + (a1 >> 26);
    uint64_t c3 = a3 + (c2 >> 26);
    uint64_t c4 = a4 + (c3 >> 26);
    uint64_t c0 = a0 + (c4 >> 26) * 5u;
    uint64_t h0 = c0 & 0x3ffffffu;
    uint64_t h1 = (a1 & 0x3ffffffu) + (c0 >> 26);
    uint64_t h2 = c2 & 0x3ffffffu;
    uint64_t h3 = c3 & 0x3ffffffu;
    uint64_t h4 = c4 & 0x3ffffffu;

    uint64_t g0 = h0 + 5u;
    uint64_t g1 = h1 + (g0 >> 26);
    uint64_t g2 = h2 + (g1 >> 26);
    uint64_t g3 = h3 + (g2 >> 26);
    uint64_t g4 = h4 + (g3 >> 26);
    uint64_t m = (g4 >> 26) * 0x3ffffffu;
    uint64_t k0 = h0 ^ (m & (h0 ^ (g0 & 0x3ffffffu)));
    uint64_t k1 = h1 ^ (m & (h1 ^ (g1 & 0x3ffffffu)));
    uint64_t k2 = h2 ^ (m & (h2 ^ (g2 & 0x3ffffffu)));
    uint64_t k3 = h3 ^ (m & (h3 ^ (g3 & 0x3ffffffu)));
    uint64_t k4 = h4 ^ (m & (h4 ^ (g4 & 0x3ffffffu)));

    uint64_t f0 = ((k0 | (k1 << 26)) & 0xffffffffu) + load_le32(otk + 16);
    uint64_t f1 = (f0 >> 32) + (((k1 >> 6) | (k2 << 20)) & 0xffffffffu) + load_le32(otk + 20);
    uint64_t f2 = (f1 >> 32) + (((k2 >> 12) | (k3 << 14)) & 0xffffffffu) + load_le32(otk + 24);
    uint64_t f3 = (f2 >> 32) + (((k3 >> 18) | (k4 << 8)) & 0xffffffffu) + load_le32(otk + 28);
    store_le32(tag + 0, (uint32_t)f0);
    store_le32(tag + 4, (uint32_t)f1);
    store_le32(tag + 8, (uint32_t)f2);
    store_le32(tag + 12, (uint32_t)f3);
}

static int ct_eq(const uint8_t *a, const uint8_t *b, size_t n) {
    uint32_t diff = 0;
    for (size_t i = 0; i < n; i++) diff |= (uint32_t)(a[i] ^ b[i]);
    return diff == 0 ? 1 : 0;
}

static void aead_seal(const uint8_t key[32], const uint8_t nonce[12],
                      const uint8_t *aad, size_t aad_len,
                      const uint8_t *pt, size_t len,
                      uint8_t *ct, uint8_t tag[16]) {
    chacha20_xor(key, 1u, nonce, pt, ct, len);
    poly1305_aead_tag(key, nonce, aad, aad_len, ct, len, tag);
}

static int aead_open(const uint8_t key[32], const uint8_t nonce[12],
                     const uint8_t *aad, size_t aad_len,
                     const uint8_t *ct, size_t len,
                     const uint8_t tag[16], uint8_t *pt_out) {
    uint8_t calc[16];
    poly1305_aead_tag(key, nonce, aad, aad_len, ct, len, calc);
    if (!ct_eq(calc, tag, 16)) return 0;
    chacha20_xor(key, 1u, nonce, ct, pt_out, len);
    return 1;
}

/* ---------- NIST FIPS 202 SHA3-256 (Split-32 Keccak-f[1600]) ---------- */

static uint32_t KECCAK_RC[48];

static void init_keccak_rc(void) {
    uint32_t lfsr = 1u;
    for (size_t ir = 0; ir < 24; ir++) {
        uint32_t lo = 0u, hi = 0u;
        for (size_t j = 0; j < 7; j++) {
            unsigned bp = (1u << j) - 1u;
            if (lfsr & 1u) {
                if (bp < 32u) lo |= (1u << bp);
                else hi |= (1u << (bp - 32u));
            }
            lfsr = ((lfsr << 1) ^ ((lfsr & 0x80u) ? 0x71u : 0u)) & 0xffu;
        }
        KECCAK_RC[2 * ir] = lo;
        KECCAK_RC[2 * ir + 1] = hi;
    }
}

static uint32_t rotl64_lo(uint32_t lo, uint32_t hi, unsigned r) {
    if (r == 0) return lo;
    if (r == 32) return hi;
    if (r < 32) return (lo << r) | (hi >> (32u - r));
    return (hi << (r - 32u)) | (lo >> (64u - r));
}

static uint32_t rotl64_hi(uint32_t lo, uint32_t hi, unsigned r) {
    if (r == 0) return hi;
    if (r == 32) return lo;
    if (r < 32) return (hi << r) | (lo >> (32u - r));
    return (lo << (r - 32u)) | (hi >> (64u - r));
}

static void keccak_f1600(uint32_t st[50]) {
    uint32_t c[10];
    uint32_t b[10];
    for (size_t ir = 0; ir < 24; ir++) {
        for (size_t x = 0; x < 5; x++) {
            c[2 * x] = st[2 * x] ^ st[2 * (x + 5)] ^ st[2 * (x + 10)] ^
                       st[2 * (x + 15)] ^ st[2 * (x + 20)];
            c[2 * x + 1] = st[2 * x + 1] ^ st[2 * (x + 5) + 1] ^ st[2 * (x + 10) + 1] ^
                           st[2 * (x + 15) + 1] ^ st[2 * (x + 20) + 1];
        }
        for (size_t x = 0; x < 5; x++) {
            size_t xm1 = (x + 4) % 5;
            size_t xp1 = (x + 1) % 5;
            uint32_t dl = c[2 * xm1] ^ rotl64_lo(c[2 * xp1], c[2 * xp1 + 1], 1);
            uint32_t dh = c[2 * xm1 + 1] ^ rotl64_hi(c[2 * xp1], c[2 * xp1 + 1], 1);
            for (size_t y = 0; y < 5; y++) {
                size_t idx = 2 * (x + 5 * y);
                st[idx] ^= dl;
                st[idx + 1] ^= dh;
            }
        }
        uint32_t clo = st[2], chi = st[3];
        size_t px = 1, py = 0;
        for (size_t t = 0; t < 24; t++) {
            unsigned rot = (unsigned)(((t + 1) * (t + 2) / 2) % 64);
            size_t nx = py;
            size_t ny = (2 * px + 3 * py) % 5;
            size_t j = nx + 5 * ny;
            uint32_t tlo = st[2 * j], thi = st[2 * j + 1];
            st[2 * j] = rotl64_lo(clo, chi, rot);
            st[2 * j + 1] = rotl64_hi(clo, chi, rot);
            clo = tlo;
            chi = thi;
            px = nx;
            py = ny;
        }
        for (size_t y = 0; y < 5; y++) {
            size_t base = 5 * y;
            for (size_t x = 0; x < 5; x++) {
                b[2 * x] = st[2 * (base + x)];
                b[2 * x + 1] = st[2 * (base + x) + 1];
            }
            for (size_t x = 0; x < 5; x++) {
                size_t x1 = (x + 1) % 5;
                size_t x2 = (x + 2) % 5;
                st[2 * (base + x)] = b[2 * x] ^ ((~b[2 * x1]) & b[2 * x2]);
                st[2 * (base + x) + 1] = b[2 * x + 1] ^ ((~b[2 * x1 + 1]) & b[2 * x2 + 1]);
            }
        }
        st[0] ^= KECCAK_RC[2 * ir];
        st[1] ^= KECCAK_RC[2 * ir + 1];
    }
}

static void sha3_256(const uint8_t *data, size_t len, uint8_t out[32]) {
    uint32_t st[50];
    memset(st, 0, sizeof(st));
    size_t off = 0;
    while (off + 136 <= len) {
        for (size_t w = 0; w < 34; w++) {
            st[w] ^= load_le32(data + off + w * 4);
        }
        keccak_f1600(st);
        off += 136;
    }
    uint8_t blk[136];
    memset(blk, 0, sizeof(blk));
    size_t rem = len - off;
    if (rem > 0) memcpy(blk, data + off, rem);
    blk[rem] ^= 0x06u;
    blk[135] ^= 0x80u;
    for (size_t w = 0; w < 34; w++) {
        st[w] ^= load_le32(blk + w * 4);
    }
    keccak_f1600(st);
    for (size_t w = 0; w < 8; w++) {
        store_le32(out + w * 4, st[w]);
    }
}

/* ---------- Known-Answer Self-Tests ---------- */

static int run_kats(void) {
    int pass = 0;

    /* KAT 1: BLAKE3("") */
    static const uint8_t exp_b3[32] = {
        0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6,
        0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
        0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
        0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62
    };
    uint8_t b3_got[32];
    b3_hash_empty(b3_got);
    if (ct_eq(b3_got, exp_b3, 32)) pass++;

    /* KAT 2: SHA3-256("abc") */
    static const uint8_t exp_sha3[32] = {
        0x3a, 0x98, 0x5d, 0xa7, 0x4f, 0xe2, 0x25, 0xb2,
        0x04, 0x5c, 0x17, 0x2d, 0x6b, 0xd3, 0x90, 0xbd,
        0x85, 0x5f, 0x08, 0x6e, 0x3e, 0x9d, 0x52, 0x5b,
        0x46, 0xbf, 0xe2, 0x45, 0x11, 0x43, 0x15, 0x32
    };
    uint8_t abc[3] = {0x61, 0x62, 0x63};
    uint8_t sha3_got[32];
    sha3_256(abc, 3, sha3_got);
    if (ct_eq(sha3_got, exp_sha3, 32)) pass++;

    /* KAT 3: RFC 8439 Section 2.8.2 ChaCha20-Poly1305 AEAD */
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
    static const uint8_t pt[115] =
        "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    static const uint8_t exp_tag[16] = {
        0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a,
        0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91
    };
    uint8_t ct[114], dec[114], tag[16];
    aead_seal(key, nonce, aad, 12, pt, 114, ct, tag);
    int ok_open = aead_open(key, nonce, aad, 12, ct, 114, tag, dec);
    ct[57] ^= 0x01u;
    int bad_open = aead_open(key, nonce, aad, 12, ct, 114, tag, dec);
    if (ct_eq(tag, exp_tag, 16) && ok_open == 1 && ct_eq(dec, pt, 114) && bad_open == 0) {
        pass++;
    }
    return pass;
}

/* ---------- Main Authenticated Pipeline ---------- */

int main(void) {
    init_keccak_rc();
    int kat_pass = run_kats();

    uint8_t *pt = (uint8_t *)malloc(PAYLOAD_BYTES);
    uint8_t *ct = (uint8_t *)malloc(PAYLOAD_BYTES);
    uint8_t *dec = (uint8_t *)malloc(PAYLOAD_BYTES);
    if (!pt || !ct || !dec) return 1;

    uint8_t transcript[32];
    static const uint8_t init_domain[16] = "ZED-CRYPTO-MIX1";
    sha3_256(init_domain, 15, transcript);

    uint8_t b3_root[32];
    uint8_t tag[16];
    memset(b3_root, 0, sizeof(b3_root));
    memset(tag, 0, sizeof(tag));

    uint32_t rng = 0x2468ace1u;
    Fnv64 fnv = fnv64_init();
    int sealed_ok = 0;
    int tamper_rej = 0;

    uint8_t kdf_in[36];
    uint8_t key[32];
    uint8_t nonce_full[32];
    uint8_t nonce[12];
    uint8_t aad[44];
    uint8_t tx_in[32 + 32 + 16 + AUDIT_SLICE_BYTES + 4];

    for (int ep = 0; ep < N_EPOCHS; ep++) {
        /* 1. Generate deterministic payload */
        for (size_t off = 0; off < PAYLOAD_BYTES; off += 4) {
            rng = xorshift32(rng);
            store_le32(pt + off, rng);
        }

        /* 2. Derive epoch ChaCha20-Poly1305 key & nonce via SHA3-256 */
        memcpy(kdf_in, transcript, 32);
        store_le32(kdf_in + 32, (uint32_t)ep);
        sha3_256(kdf_in, 36, key);
        store_le32(kdf_in + 32, (uint32_t)ep ^ 0xa5a55a5au);
        sha3_256(kdf_in, 36, nonce_full);
        memcpy(nonce, nonce_full, 12);

        /* 3. Compute BLAKE3 Merkle tree root over 32 chunks */
        b3_merkle_root(pt, CHUNKS_PER_EPOCH, b3_root);

        /* 4. Build AAD: epoch(4) || b3_root(32) || payload_bytes(4) || transcript[0..4] */
        store_le32(aad + 0, (uint32_t)ep);
        memcpy(aad + 4, b3_root, 32);
        store_le32(aad + 36, (uint32_t)PAYLOAD_BYTES);
        memcpy(aad + 40, transcript, 4);

        /* 5. ChaCha20-Poly1305 AEAD Seal & Open verification */
        aead_seal(key, nonce, aad, 44, pt, PAYLOAD_BYTES, ct, tag);
        if (aead_open(key, nonce, aad, 44, ct, PAYLOAD_BYTES, tag, dec) &&
            ct_eq(dec, pt, PAYLOAD_BYTES)) {
            sealed_ok++;
        }

        /* 6. Tamper rejection probe (flip 1 bit in ciphertext) */
        size_t flip_pos = ((size_t)ep * 997u + 13u) % PAYLOAD_BYTES;
        ct[flip_pos] ^= 0x80u;
        if (!aead_open(key, nonce, aad, 44, ct, PAYLOAD_BYTES, tag, dec)) {
            tamper_rej++;
        }
        ct[flip_pos] ^= 0x80u;

        /* 7. SHA3-256 transcript digest update */
        size_t slice_off = ((size_t)ep * 257u) % (PAYLOAD_BYTES - AUDIT_SLICE_BYTES);
        memcpy(tx_in + 0, transcript, 32);
        memcpy(tx_in + 32, b3_root, 32);
        memcpy(tx_in + 64, tag, 16);
        memcpy(tx_in + 80, ct + slice_off, AUDIT_SLICE_BYTES);
        store_le32(tx_in + 80 + AUDIT_SLICE_BYTES, (uint32_t)ep);
        sha3_256(tx_in, sizeof(tx_in), transcript);

        /* 8. Fold epoch outputs into FNV-1a checksum */
        fnv = fnv64_bytes(fnv, b3_root, 32);
        fnv = fnv64_bytes(fnv, tag, 16);
        fnv = fnv64_bytes(fnv, transcript, 32);
    }

    size_t total_bytes = (size_t)N_EPOCHS * (size_t)PAYLOAD_BYTES;
    printf("crypto_sha3_blake3_chacha_mix epochs=%d chunks=%d payload_bytes=%d total_bytes=%zu\n",
           N_EPOCHS, CHUNKS_PER_EPOCH, PAYLOAD_BYTES, total_bytes);
    printf("result kat=%d/3 sealed_ok=%d/%d tamper_rej=%d b3_root=",
           kat_pass, sealed_ok, N_EPOCHS, tamper_rej);
    print_hex(b3_root, 32);
    printf(" aead_tag=");
    print_hex(tag, 16);
    printf(" sha3_tx=");
    print_hex(transcript, 32);
    printf(" fnv64=%08x%08x\n", fnv.hi, fnv.lo);

    free(pt);
    free(ct);
    free(dec);
    return (kat_pass == 3 && sealed_ok == N_EPOCHS && tamper_rej == N_EPOCHS) ? 0 : 1;
}
