#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum {
    BASE_BUF_BYTES = 32768,
    MAX_SCALE_MULT = 64,
    AES256_RK_WORDS = 60,
    AES_ROUNDS = 14,
    BLOCK_BYTES = 16,
    TAG_BYTES = 16,
    AAD_BYTES = 32
};

static const uint32_t GF_POLY = 0x1bu;
static const uint32_t SBOX_AFFINE = 0x63u;
static const uint32_t GHASH_R = 0xe1000000u;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static inline uint32_t xtime(uint32_t a) {
    return ((a << 1) ^ ((a >> 7) * GF_POLY)) & 0xffu;
}

static inline uint32_t gf256_mul(uint32_t a, uint32_t b) {
    uint32_t p = 0u;
    for (int i = 0; i < 8; i++) {
        p ^= (b & 1u) * a;
        a = xtime(a);
        b >>= 1;
    }
    return p;
}

static inline uint32_t gf256_inv(uint32_t x) {
    uint32_t x2 = gf256_mul(x, x);
    uint32_t x3 = gf256_mul(x2, x);
    uint32_t x6 = gf256_mul(x3, x3);
    uint32_t x12 = gf256_mul(x6, x6);
    uint32_t x15 = gf256_mul(x12, x3);
    uint32_t x30 = gf256_mul(x15, x15);
    uint32_t x60 = gf256_mul(x30, x30);
    uint32_t x120 = gf256_mul(x60, x60);
    uint32_t x126 = gf256_mul(x120, x6);
    uint32_t x127 = gf256_mul(x126, x);
    return gf256_mul(x127, x127);
}

static inline uint32_t rotl8(uint32_t v, unsigned n) {
    return ((v << n) | (v >> (8u - n))) & 0xffu;
}

static inline uint32_t sbox_byte(uint32_t x) {
    uint32_t inv = gf256_inv(x);
    return inv ^ rotl8(inv, 1u) ^ rotl8(inv, 2u) ^ rotl8(inv, 3u) ^ rotl8(inv, 4u) ^ SBOX_AFFINE;
}

static inline uint32_t sub_word(uint32_t w) {
    return (sbox_byte((w >> 24) & 0xffu) << 24) | (sbox_byte((w >> 16) & 0xffu) << 16) |
           (sbox_byte((w >> 8) & 0xffu) << 8) | sbox_byte(w & 0xffu);
}

static inline uint32_t rot_word(uint32_t w) {
    return (w << 8) | (w >> 24);
}

static inline uint32_t pack4(uint32_t b0, uint32_t b1, uint32_t b2, uint32_t b3) {
    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;
}

static inline uint32_t mix_col(uint32_t r0, uint32_t r1, uint32_t r2, uint32_t r3) {
    uint32_t t = r0 ^ r1 ^ r2 ^ r3;
    uint32_t o0 = r0 ^ t ^ xtime(r0 ^ r1);
    uint32_t o1 = r1 ^ t ^ xtime(r1 ^ r2);
    uint32_t o2 = r2 ^ t ^ xtime(r2 ^ r3);
    uint32_t o3 = r3 ^ t ^ xtime(r3 ^ r0);
    return pack4(o0, o1, o2, o3);
}

static void aes256_expand_key(const uint8_t key[32], uint32_t rk[AES256_RK_WORDS]) {
    for (int i = 0; i < 8; i++) {
        int o = i * 4;
        rk[i] = pack4(key[o], key[o + 1], key[o + 2], key[o + 3]);
    }
    uint32_t rcon = 1u;
    for (int i = 8; i < AES256_RK_WORDS; i++) {
        uint32_t t = rk[i - 1];
        if ((i & 7) == 0) {
            t = sub_word(rot_word(t)) ^ (rcon << 24);
            rcon = xtime(rcon);
        } else if ((i & 7) == 4) {
            t = sub_word(t);
        }
        rk[i] = rk[i - 8] ^ t;
    }
}

static void aes256_encrypt_block(const uint32_t rk[AES256_RK_WORDS], uint32_t s[4]) {
    uint32_t s0 = s[0] ^ rk[0];
    uint32_t s1 = s[1] ^ rk[1];
    uint32_t s2 = s[2] ^ rk[2];
    uint32_t s3 = s[3] ^ rk[3];

    for (int r = 1; r <= AES_ROUNDS; r++) {
        uint32_t a0 = sbox_byte((s0 >> 24) & 0xffu);
        uint32_t a1 = sbox_byte((s0 >> 16) & 0xffu);
        uint32_t a2 = sbox_byte((s0 >> 8) & 0xffu);
        uint32_t a3 = sbox_byte(s0 & 0xffu);
        uint32_t b0 = sbox_byte((s1 >> 24) & 0xffu);
        uint32_t b1 = sbox_byte((s1 >> 16) & 0xffu);
        uint32_t b2 = sbox_byte((s1 >> 8) & 0xffu);
        uint32_t b3 = sbox_byte(s1 & 0xffu);
        uint32_t c0 = sbox_byte((s2 >> 24) & 0xffu);
        uint32_t c1 = sbox_byte((s2 >> 16) & 0xffu);
        uint32_t c2 = sbox_byte((s2 >> 8) & 0xffu);
        uint32_t c3 = sbox_byte(s2 & 0xffu);
        uint32_t d0 = sbox_byte((s3 >> 24) & 0xffu);
        uint32_t d1 = sbox_byte((s3 >> 16) & 0xffu);
        uint32_t d2 = sbox_byte((s3 >> 8) & 0xffu);
        uint32_t d3 = sbox_byte(s3 & 0xffu);

        int k = r * 4;
        if (r < AES_ROUNDS) {
            s0 = mix_col(a0, b1, c2, d3) ^ rk[k];
            s1 = mix_col(b0, c1, d2, a3) ^ rk[k + 1];
            s2 = mix_col(c0, d1, a2, b3) ^ rk[k + 2];
            s3 = mix_col(d0, a1, b2, c3) ^ rk[k + 3];
        } else {
            s0 = pack4(a0, b1, c2, d3) ^ rk[k];
            s1 = pack4(b0, c1, d2, a3) ^ rk[k + 1];
            s2 = pack4(c0, d1, a2, b3) ^ rk[k + 2];
            s3 = pack4(d0, a1, b2, c3) ^ rk[k + 3];
        }
    }
    s[0] = s0;
    s[1] = s1;
    s[2] = s2;
    s[3] = s3;
}

static void gf128_mul(uint32_t x[4], const uint32_t h[4]) {
    uint32_t z0 = 0u, z1 = 0u, z2 = 0u, z3 = 0u;
    uint32_t v0 = h[0], v1 = h[1], v2 = h[2], v3 = h[3];
    for (int wi = 0; wi < 4; wi++) {
        uint32_t xw = x[wi];
        for (int b = 0; b < 32; b++) {
            uint32_t bit = (xw >> (31 - b)) & 1u;
            z0 ^= bit * v0;
            z1 ^= bit * v1;
            z2 ^= bit * v2;
            z3 ^= bit * v3;
            uint32_t lsb = v3 & 1u;
            uint32_t nv3 = (v3 >> 1) | ((v2 & 1u) << 31);
            uint32_t nv2 = (v2 >> 1) | ((v1 & 1u) << 31);
            uint32_t nv1 = (v1 >> 1) | ((v0 & 1u) << 31);
            uint32_t nv0 = (v0 >> 1) ^ (lsb * GHASH_R);
            v0 = nv0;
            v1 = nv1;
            v2 = nv2;
            v3 = nv3;
        }
    }
    x[0] = z0;
    x[1] = z1;
    x[2] = z2;
    x[3] = z3;
}

static void ghash_update_bytes(uint32_t y[4], const uint32_t h[4], const uint8_t *data, size_t len) {
    size_t pos = 0;
    while (pos < len) {
        uint8_t blk[16];
        memset(blk, 0, sizeof(blk));
        size_t take = (len - pos < 16) ? (len - pos) : 16;
        memcpy(blk, data + pos, take);
        y[0] ^= pack4(blk[0], blk[1], blk[2], blk[3]);
        y[1] ^= pack4(blk[4], blk[5], blk[6], blk[7]);
        y[2] ^= pack4(blk[8], blk[9], blk[10], blk[11]);
        y[3] ^= pack4(blk[12], blk[13], blk[14], blk[15]);
        gf128_mul(y, h);
        pos += 16;
    }
}

static void store_block(uint8_t out[16], const uint32_t w[4]) {
    for (int i = 0; i < 4; i++) {
        out[i * 4] = (uint8_t)((w[i] >> 24) & 0xffu);
        out[i * 4 + 1] = (uint8_t)((w[i] >> 16) & 0xffu);
        out[i * 4 + 2] = (uint8_t)((w[i] >> 8) & 0xffu);
        out[i * 4 + 3] = (uint8_t)(w[i] & 0xffu);
    }
}

static void aes256_gcm_crypt(const uint8_t key[32], const uint8_t iv[12], const uint8_t *aad,
                             size_t aad_len, const uint8_t *in, uint8_t *out, size_t len,
                             int encrypt, uint8_t tag[16]) {
    uint32_t rk[AES256_RK_WORDS];
    aes256_expand_key(key, rk);

    uint32_t h[4] = {0u, 0u, 0u, 0u};
    aes256_encrypt_block(rk, h);

    uint32_t j0[4] = {
        pack4(iv[0], iv[1], iv[2], iv[3]),
        pack4(iv[4], iv[5], iv[6], iv[7]),
        pack4(iv[8], iv[9], iv[10], iv[11]),
        1u
    };
    uint32_t ej0[4] = {j0[0], j0[1], j0[2], j0[3]};
    aes256_encrypt_block(rk, ej0);

    uint32_t y[4] = {0u, 0u, 0u, 0u};
    ghash_update_bytes(y, h, aad, aad_len);

    uint32_t ctr = 2u;
    size_t pos = 0;
    while (pos < len) {
        uint32_t ks[4] = {j0[0], j0[1], j0[2], ctr};
        ctr++;
        aes256_encrypt_block(rk, ks);
        uint8_t kbytes[16];
        store_block(kbytes, ks);
        size_t take = (len - pos < 16) ? (len - pos) : 16;
        uint8_t cblk[16];
        memset(cblk, 0, sizeof(cblk));
        for (size_t i = 0; i < take; i++) {
            uint8_t ob = in[pos + i] ^ kbytes[i];
            out[pos + i] = ob;
            cblk[i] = encrypt ? ob : in[pos + i];
        }
        y[0] ^= pack4(cblk[0], cblk[1], cblk[2], cblk[3]);
        y[1] ^= pack4(cblk[4], cblk[5], cblk[6], cblk[7]);
        y[2] ^= pack4(cblk[8], cblk[9], cblk[10], cblk[11]);
        y[3] ^= pack4(cblk[12], cblk[13], cblk[14], cblk[15]);
        gf128_mul(y, h);
        pos += 16;
    }

    uint64_t aad_bits = (uint64_t)aad_len * 8ULL;
    uint64_t msg_bits = (uint64_t)len * 8ULL;
    y[0] ^= (uint32_t)(aad_bits >> 32);
    y[1] ^= (uint32_t)(aad_bits & 0xffffffffu);
    y[2] ^= (uint32_t)(msg_bits >> 32);
    y[3] ^= (uint32_t)(msg_bits & 0xffffffffu);
    gf128_mul(y, h);

    uint32_t tw[4] = {y[0] ^ ej0[0], y[1] ^ ej0[1], y[2] ^ ej0[2], y[3] ^ ej0[3]};
    store_block(tag, tw);
}

static uint64_t fnv1a_64_update(uint64_t h, const uint8_t *buf, size_t len) {
    for (size_t i = 0; i < len; i++) {
        h ^= (uint64_t)buf[i];
        h *= FNV64_PRIME;
    }
    return h;
}

static void bytes_to_hex(const uint8_t *buf, size_t len, char *out) {
    static const char hx[] = "0123456789abcdef";
    for (size_t i = 0; i < len; i++) {
        out[i * 2] = hx[(buf[i] >> 4) & 0xfu];
        out[i * 2 + 1] = hx[buf[i] & 0xfu];
    }
    out[len * 2] = '\0';
}

static int ct_bytes_eq(const uint8_t *a, const uint8_t *b, size_t n) {
    uint32_t diff = 0;
    for (size_t i = 0; i < n; i++) {
        diff |= (uint32_t)(a[i] ^ b[i]);
    }
    return diff == 0;
}

static int verify_nist_tc16(void) {
    static const uint8_t key[32] = {
        0xfe, 0xff, 0xe9, 0x92, 0x86, 0x65, 0x73, 0x1c,
        0x6d, 0x6a, 0x8f, 0x94, 0x67, 0x30, 0x83, 0x08,
        0xfe, 0xff, 0xe9, 0x92, 0x86, 0x65, 0x73, 0x1c,
        0x6d, 0x6a, 0x8f, 0x94, 0x67, 0x30, 0x83, 0x08
    };
    static const uint8_t iv[12] = {
        0xca, 0xfe, 0xba, 0xbe, 0xfa, 0xce, 0xdb, 0xad, 0xde, 0xca, 0xf8, 0x88
    };
    static const uint8_t aad[20] = {
        0xfe, 0xed, 0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef, 0xfe, 0xed,
        0xfa, 0xce, 0xde, 0xad, 0xbe, 0xef, 0xab, 0xad, 0xda, 0xd2
    };
    static const uint8_t pt[60] = {
        0xd9, 0x31, 0x32, 0x25, 0xf8, 0x84, 0x06, 0xe5, 0xa5, 0x59, 0x09, 0xc5, 0xaf, 0xf5, 0x26, 0x9a,
        0x86, 0xa7, 0xa9, 0x53, 0x15, 0x34, 0xf7, 0xda, 0x2e, 0x4c, 0x30, 0x3d, 0x8a, 0x31, 0x8a, 0x72,
        0x1c, 0x3c, 0x0c, 0x95, 0x95, 0x68, 0x09, 0x53, 0x2f, 0xcf, 0x0e, 0x24, 0x49, 0xa6, 0xb5, 0x25,
        0xb1, 0x6a, 0xed, 0xf5, 0xaa, 0x0d, 0xe6, 0x57, 0xba, 0x63, 0x7b, 0x39
    };
    static const char *exp_ct =
        "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa"
        "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662";
    static const char *exp_tag = "76fc6ece0f4e1768cddf8853bb2d551b";

    uint8_t ct[60], rt[60], tag[16], rtag[16];
    aes256_gcm_crypt(key, iv, aad, sizeof(aad), pt, ct, sizeof(pt), 1, tag);
    aes256_gcm_crypt(key, iv, aad, sizeof(aad), ct, rt, sizeof(pt), 0, rtag);

    char ct_hex[121], tag_hex[33];
    bytes_to_hex(ct, sizeof(ct), ct_hex);
    bytes_to_hex(tag, sizeof(tag), tag_hex);
    return strcmp(ct_hex, exp_ct) == 0 && strcmp(tag_hex, exp_tag) == 0 &&
           ct_bytes_eq(rt, pt, sizeof(pt)) && ct_bytes_eq(rtag, tag, sizeof(tag));
}

int main(int argc, char **argv) {
    size_t buf_bytes = BASE_BUF_BYTES;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) {
            buf_bytes = (v <= MAX_SCALE_MULT) ? (size_t)v * BASE_BUF_BYTES : (size_t)v;
        }
    }

    int64_t t0 = now_ns();
    int nist_ok = verify_nist_tc16();

    uint8_t key[32], iv[12], aad[AAD_BYTES];
    uint32_t st = 0x243f6a88u;
    for (int i = 0; i < 32; i++) {
        st = st * 1664525u + 1013904223u;
        key[i] = (uint8_t)((st >> 16) & 0xffu);
    }
    for (int i = 0; i < 12; i++) {
        st = st * 1664525u + 1013904223u;
        iv[i] = (uint8_t)((st >> 16) & 0xffu);
    }
    for (int i = 0; i < AAD_BYTES; i++) {
        st = st * 1664525u + 1013904223u;
        aad[i] = (uint8_t)((st >> 16) & 0xffu);
    }

    uint8_t *pt = (uint8_t *)malloc(buf_bytes);
    uint8_t *ct = (uint8_t *)malloc(buf_bytes);
    uint8_t *dec = (uint8_t *)malloc(buf_bytes);
    if (!pt || !ct || !dec) return 1;

    for (size_t i = 0; i < buf_bytes; i++) {
        st = st * 1664525u + 1013904223u;
        pt[i] = (uint8_t)((st >> 16) & 0xffu);
    }

    uint8_t tag[TAG_BYTES], dtag[TAG_BYTES];
    aes256_gcm_crypt(key, iv, aad, AAD_BYTES, pt, ct, buf_bytes, 1, tag);
    aes256_gcm_crypt(key, iv, aad, AAD_BYTES, ct, dec, buf_bytes, 0, dtag);

    int rt_ok = (ct_bytes_eq(pt, dec, buf_bytes) && ct_bytes_eq(tag, dtag, TAG_BYTES)) ? 1 : 0;
    uint64_t fnv = fnv1a_64_update(FNV64_OFFSET, ct, buf_bytes);
    fnv = fnv1a_64_update(fnv, tag, TAG_BYTES);

    char tag_hex[33];
    bytes_to_hex(tag, TAG_BYTES, tag_hex);
    int64_t t1 = now_ns();

    free(pt);
    free(ct);
    free(dec);

    printf("bench=aes_gcm buf_bytes=%zu nist_tc16=%s roundtrip=%s\n",
           buf_bytes, nist_ok ? "PASS" : "FAIL", rt_ok ? "PASS" : "FAIL");
    printf("tag=%s fnv1a64=%016llx\n", tag_hex, (unsigned long long)fnv);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));
    return (nist_ok && rt_ok) ? 0 : 1;
}
