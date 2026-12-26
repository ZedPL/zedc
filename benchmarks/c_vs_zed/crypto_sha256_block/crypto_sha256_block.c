/*
 * Deterministic FIPS 180-4 SHA-256 Iterative 64-Round Compression Benchmark (C99).
 *
 * Hashes an 8 MiB (per scale unit) deterministic message buffer generated via a fixed-seed
 * xorshift32 stream packed in big-endian byte order, applies exact FIPS 180-4 padding
 * (0x80 || 0x00... || 64-bit big-endian bit length), executes the full 64-round compression
 * function across all 131,073 blocks (for scale=1), and prints the exact 64-hex digest.
 *
 * Bit-exact parity with pure Zed (`crypto_sha256_block.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BASE_BYTES ((int64_t)(8 * 1024 * 1024))
#define MAX_SCALE 8
#define INIT_SEED 0x9E3779B9u

static const uint32_t SHA256_IV[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static inline uint32_t xorshift32(uint32_t x) {
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return x;
}

static void sha256_compress_words(uint32_t state[8], const uint32_t blk[16]) {
    uint32_t w[64];
    for (int t = 0; t < 16; ++t) {
        w[t] = blk[t];
    }
    for (int t = 16; t < 64; ++t) {
        uint32_t x0 = w[t - 15];
        uint32_t x1 = w[t - 2];
        uint32_t s0 = rotr32(x0, 7u) ^ rotr32(x0, 18u) ^ (x0 >> 3u);
        uint32_t s1 = rotr32(x1, 17u) ^ rotr32(x1, 19u) ^ (x1 >> 10u);
        w[t] = w[t - 16] + s0 + w[t - 7] + s1;
    }

    uint32_t a = state[0];
    uint32_t b = state[1];
    uint32_t c = state[2];
    uint32_t d = state[3];
    uint32_t e = state[4];
    uint32_t f = state[5];
    uint32_t g = state[6];
    uint32_t h = state[7];

    for (int t = 0; t < 64; ++t) {
        uint32_t big_s1 = rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + big_s1 + ch + SHA256_K[t] + w[t];
        uint32_t big_s0 = rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = big_s0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
    }

    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
    state[4] += e;
    state[5] += f;
    state[6] += g;
    state[7] += h;
}

static int64_t parse_pos_int(const char *s, int64_t fallback) {
    if (!s || !*s) {
        return fallback;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; ++p) {
        if (*p < '0' || *p > '9') {
            return fallback;
        }
        acc = acc * 10 + (int64_t)(*p - '0');
        if (acc > MAX_SCALE) {
            return MAX_SCALE;
        }
    }
    return acc > 0 ? acc : fallback;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t scale = 1;
    for (int i = 1; i < argc; ++i) {
        const char *a = argv[i];
        if (a[0] == '-' && a[1] == '-' && a[2] == 's' && a[3] == 'c' &&
            a[4] == 'a' && a[5] == 'l' && a[6] == 'e' && a[7] == '\0' &&
            i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (a[0] != '-') {
            scale = parse_pos_int(a, 1);
            break;
        }
    }
    if (scale < 1) {
        scale = 1;
    }
    if (scale > MAX_SCALE) {
        scale = MAX_SCALE;
    }
    return scale;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t total_bytes = scale * BASE_BYTES;
    int64_t total_words = total_bytes / 4;
    int64_t full_blocks = total_bytes / 64;
    int64_t total_blocks = full_blocks + 1;

    uint8_t *buf = (uint8_t *)malloc((size_t)total_bytes);
    if (!buf) {
        return 1;
    }

    uint32_t rng = INIT_SEED;
    for (int64_t i = 0; i < total_words; ++i) {
        rng = xorshift32(rng);
        int64_t off = i * 4;
        buf[off]     = (uint8_t)((rng >> 24u) & 0xffu);
        buf[off + 1] = (uint8_t)((rng >> 16u) & 0xffu);
        buf[off + 2] = (uint8_t)((rng >> 8u) & 0xffu);
        buf[off + 3] = (uint8_t)(rng & 0xffu);
    }

    uint32_t state[8];
    for (int i = 0; i < 8; ++i) {
        state[i] = SHA256_IV[i];
    }

    uint32_t blk[16];
    for (int64_t b = 0; b < full_blocks; ++b) {
        const uint8_t *p = buf + b * 64;
        for (int t = 0; t < 16; ++t) {
            const uint8_t *q = p + t * 4;
            blk[t] = ((uint32_t)q[0] << 24u) |
                     ((uint32_t)q[1] << 16u) |
                     ((uint32_t)q[2] << 8u) |
                     ((uint32_t)q[3]);
        }
        sha256_compress_words(state, blk);
    }

    /* FIPS 180-4 final padding block (total_bytes is a multiple of 64). */
    for (int t = 0; t < 16; ++t) {
        blk[t] = 0u;
    }
    uint64_t total_bits = (uint64_t)total_bytes * 8u;
    blk[0] = 0x80000000u;
    blk[14] = (uint32_t)(total_bits >> 32u);
    blk[15] = (uint32_t)(total_bits & 0xffffffffu);
    sha256_compress_words(state, blk);

    printf(
        "crypto_sha256_block scale=%" PRId64 " bytes=%" PRId64 " blocks=%" PRId64
        " digest=%08x%08x%08x%08x%08x%08x%08x%08x\n",
        scale,
        total_bytes,
        total_blocks,
        state[0],
        state[1],
        state[2],
        state[3],
        state[4],
        state[5],
        state[6],
        state[7]
    );

    free(buf);
    return 0;
}
