#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum {
    BUF_WORDS = 524288, /* 524,288 * 4 = 2,097,152 bytes (2 MiB) */
    BUF_BYTES = 2097152
};

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static inline uint32_t rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

static inline uint32_t rotl32(uint32_t x, unsigned n) {
    return (x << n) | (x >> (32u - n));
}

static inline uint32_t bswap32(uint32_t x) {
    return ((x & 0xFFu) << 24) | ((x & 0xFF00u) << 8) | ((x >> 8) & 0xFF00u) | ((x >> 24) & 0xFFu);
}

static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static void sha256_init(uint32_t h[8]) {
    h[0] = 0x6a09e667u; h[1] = 0xbb67ae85u; h[2] = 0x3c6ef372u; h[3] = 0xa54ff53au;
    h[4] = 0x510e527fu; h[5] = 0x9b05688cu; h[6] = 0x1f83d9abu; h[7] = 0x5be0cd19u;
}

static void sha256_compress(uint32_t h[8], const uint32_t w0[16]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) w[i] = w0[i];
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
    uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = hh + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        hh = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d;
    h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

static void sha256_bytes(const uint8_t *msg, size_t len, uint32_t h[8]) {
    sha256_init(h);
    size_t pos = 0;
    uint32_t blk[16];
    while (pos + 64 <= len) {
        for (int i = 0; i < 16; i++) {
            size_t o = pos + (size_t)i * 4;
            blk[i] = ((uint32_t)msg[o] << 24) | ((uint32_t)msg[o + 1] << 16) |
                     ((uint32_t)msg[o + 2] << 8) | (uint32_t)msg[o + 3];
        }
        sha256_compress(h, blk);
        pos += 64;
    }
    uint8_t tail[128];
    memset(tail, 0, sizeof(tail));
    size_t rem = len - pos;
    if (rem > 0) memcpy(tail, msg + pos, rem);
    tail[rem] = 0x80u;
    size_t total_tail = (rem < 56) ? 64 : 128;
    uint64_t bit_len = (uint64_t)len * 8ULL;
    for (int i = 0; i < 8; i++) {
        tail[total_tail - 8 + (size_t)i] = (uint8_t)((bit_len >> (56 - i * 8)) & 0xFFu);
    }
    for (size_t off = 0; off < total_tail; off += 64) {
        for (int i = 0; i < 16; i++) {
            size_t o = off + (size_t)i * 4;
            blk[i] = ((uint32_t)tail[o] << 24) | ((uint32_t)tail[o + 1] << 16) |
                     ((uint32_t)tail[o + 2] << 8) | (uint32_t)tail[o + 3];
        }
        sha256_compress(h, blk);
    }
}

/* Hash little-endian 32-bit word buffer (length multiple of 16 words = 64 bytes). */
static void sha256_le_words(const uint32_t *words, size_t nwords, uint32_t h[8]) {
    sha256_init(h);
    uint32_t blk[16];
    for (size_t pos = 0; pos < nwords; pos += 16) {
        for (int i = 0; i < 16; i++) blk[i] = bswap32(words[pos + (size_t)i]);
        sha256_compress(h, blk);
    }
    memset(blk, 0, sizeof(blk));
    blk[0] = 0x80000000u;
    uint64_t bit_len = (uint64_t)nwords * 32ULL;
    blk[14] = (uint32_t)(bit_len >> 32);
    blk[15] = (uint32_t)(bit_len & 0xFFFFFFFFu);
    sha256_compress(h, blk);
}

static void digest_to_hex(const uint32_t h[8], char out[65]) {
    static const char hx[] = "0123456789abcdef";
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            out[i * 8 + j] = hx[(h[i] >> (28 - j * 4)) & 15u];
        }
    }
    out[64] = '\0';
}

static inline void chacha_qr(uint32_t s[16], int a, int b, int c, int d) {
    s[a] += s[b]; s[d] = rotl32(s[d] ^ s[a], 16);
    s[c] += s[d]; s[b] = rotl32(s[b] ^ s[c], 12);
    s[a] += s[b]; s[d] = rotl32(s[d] ^ s[a], 8);
    s[c] += s[d]; s[b] = rotl32(s[b] ^ s[c], 7);
}

static void chacha20_block(const uint32_t key[8], uint32_t ctr, const uint32_t nonce[3], uint32_t out[16]) {
    uint32_t st[16] = {
        0x61707865u, 0x3320646eu, 0x79622d32u, 0x6b206574u,
        key[0], key[1], key[2], key[3],
        key[4], key[5], key[6], key[7],
        ctr, nonce[0], nonce[1], nonce[2]
    };
    uint32_t x[16];
    memcpy(x, st, sizeof(x));
    for (int r = 0; r < 10; r++) {
        chacha_qr(x, 0, 4, 8, 12);
        chacha_qr(x, 1, 5, 9, 13);
        chacha_qr(x, 2, 6, 10, 14);
        chacha_qr(x, 3, 7, 11, 15);
        chacha_qr(x, 0, 5, 10, 15);
        chacha_qr(x, 1, 6, 11, 12);
        chacha_qr(x, 2, 7, 8, 13);
        chacha_qr(x, 3, 4, 9, 14);
    }
    for (int i = 0; i < 16; i++) out[i] = x[i] + st[i];
}

static void chacha20_xor_bytes(const uint32_t key[8], uint32_t ctr, const uint32_t nonce[3],
                               const uint8_t *in, uint8_t *out, size_t len) {
    uint32_t ks[16];
    size_t pos = 0;
    while (pos < len) {
        chacha20_block(key, ctr++, nonce, ks);
        for (int i = 0; i < 64 && pos < len; i++, pos++) {
            uint8_t kb = (uint8_t)((ks[i >> 2] >> ((i & 3) * 8)) & 0xFFu);
            out[pos] = in[pos] ^ kb;
        }
    }
}

static void chacha20_xor_words(const uint32_t key[8], uint32_t ctr, const uint32_t nonce[3],
                               uint32_t *words, size_t nwords) {
    uint32_t ks[16];
    for (size_t pos = 0; pos < nwords; pos += 16) {
        chacha20_block(key, ctr++, nonce, ks);
        for (int i = 0; i < 16; i++) words[pos + (size_t)i] ^= ks[i];
    }
}

int main(int argc, char **argv) {
    int buf_words = BUF_WORDS;
    if (argc > 1) { int v = atoi(argv[1]); if (v > 0) buf_words = v; }
    int buf_bytes = buf_words * 4;
    int64_t t0 = now_ns();
    uint32_t h[8];
    char hex[65];

    /* 1. FIPS 180-4 SHA-256 test vectors */
    int sha_ok = 1;
    sha256_bytes((const uint8_t *)"", 0, h);
    digest_to_hex(h, hex);
    if (strcmp(hex, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855") != 0) sha_ok = 0;

    sha256_bytes((const uint8_t *)"abc", 3, h);
    digest_to_hex(h, hex);
    if (strcmp(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") != 0) sha_ok = 0;

    const char *tv3 = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    sha256_bytes((const uint8_t *)tv3, strlen(tv3), h);
    digest_to_hex(h, hex);
    if (strcmp(hex, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1") != 0) sha_ok = 0;

    /* 2. RFC 8439 Section 2.4.2 ChaCha20 test vector */
    const uint32_t tv_key[8] = {
        0x03020100u, 0x07060504u, 0x0b0a0908u, 0x0f0e0d0cu,
        0x13121110u, 0x17161514u, 0x1b1a1918u, 0x1f1e1d1cu
    };
    const uint32_t tv_nonce[3] = {0x00000000u, 0x4a000000u, 0x00000000u};
    const char *pt =
        "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    size_t pt_len = strlen(pt);
    uint8_t ct[128], rt[128];
    chacha20_xor_bytes(tv_key, 1u, tv_nonce, (const uint8_t *)pt, ct, pt_len);
    chacha20_xor_bytes(tv_key, 1u, tv_nonce, ct, rt, pt_len);
    const char *exp_ct_hex =
        "6e2e359a2568f98041ba0728dd0d6981e97e7aec1d4360c20a27afccfd9fae0b"
        "f91b65c5524733ab8f593dabcd62b3571639d624e65152ab8f530c359f0861d8"
        "07ca0dbf500d6a6156a38e088a22b65e52bc514d16ccf806818ce91ab7793736"
        "5af90bbf74a35be6b40b8eedf2785e42874d";
    static const char hx[] = "0123456789abcdef";
    char ct_hex[256];
    for (size_t i = 0; i < pt_len; i++) {
        ct_hex[i * 2] = hx[(ct[i] >> 4) & 15u];
        ct_hex[i * 2 + 1] = hx[ct[i] & 15u];
    }
    ct_hex[pt_len * 2] = '\0';
    int cc_ok = (strcmp(ct_hex, exp_ct_hex) == 0 && memcmp(rt, pt, pt_len) == 0) ? 1 : 0;

    /* 3. Multi-megabyte (2 MiB) deterministic buffer encrypt + SHA-256 + decrypt + SHA-256 */
    uint32_t *buf = (uint32_t *)malloc((size_t)buf_words * sizeof(uint32_t));
    if (!buf) return 1;
    uint32_t st = 0x13579bdfu;
    for (int i = 0; i < buf_words; i++) {
        st = st * 1664525u + 1013904223u;
        buf[i] = st;
    }

    uint32_t h_orig[8], h_enc[8], h_dec[8];
    char hex_orig[65], hex_enc[65], hex_dec[65];
    sha256_le_words(buf, buf_words, h_orig);
    chacha20_xor_words(tv_key, 1u, tv_nonce, buf, buf_words);
    sha256_le_words(buf, buf_words, h_enc);
    chacha20_xor_words(tv_key, 1u, tv_nonce, buf, buf_words);
    sha256_le_words(buf, buf_words, h_dec);

    digest_to_hex(h_orig, hex_orig);
    digest_to_hex(h_enc, hex_enc);
    digest_to_hex(h_dec, hex_dec);
    int rt_ok = (strcmp(hex_orig, hex_dec) == 0) ? 1 : 0;
    int64_t t1 = now_ns();
    free(buf);

    printf("bench=crypto_hash buf_bytes=%d sha256_tv=%s chacha20_tv=%s roundtrip=%s\n",
           buf_bytes, sha_ok ? "PASS" : "FAIL", cc_ok ? "PASS" : "FAIL", rt_ok ? "PASS" : "FAIL");
    printf("sha256_orig=%s\n", hex_orig);
    printf("sha256_enc=%s\n", hex_enc);
    printf("sha256_dec=%s\n", hex_dec);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));
    return (sha_ok && cc_ok && rt_ok) ? 0 : 1;
}
