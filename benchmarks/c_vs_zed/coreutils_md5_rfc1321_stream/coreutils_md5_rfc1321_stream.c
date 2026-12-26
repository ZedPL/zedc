/*
 * Streaming RFC 1321 MD5 Digest over 1 MiB Deterministic Synthetic Byte Buffers
 * Across Multiple Chunk Sizes with RFC 1321 Section A.5 Known-Answer Tests (C99).
 *
 * Bit-exact counterpart to `coreutils_md5_rfc1321_stream.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BUF_SIZE 1048576
#define BUFFERS_PER_SCALE 4
#define NUM_CHUNKS 8
#define LCG_MUL 1664525u
#define LCG_INC 1013904223u

static const uint32_t MD5_IV[4] = {
    0x67452301u, 0xefcdab89u, 0x98badcfeu, 0x10325476u
};

static const uint32_t MD5_K[64] = {
    0xd76aa478u, 0xe8c7b756u, 0x242070dbu, 0xc1bdceeeu,
    0xf57c0fafu, 0x4787c62au, 0xa8304613u, 0xfd469501u,
    0x698098d8u, 0x8b44f7afu, 0xffff5bb1u, 0x895cd7beu,
    0x6b901122u, 0xfd987193u, 0xa679438eu, 0x49b40821u,
    0xf61e2562u, 0xc040b340u, 0x265e5a51u, 0xe9b6c7aau,
    0xd62f105du, 0x02441453u, 0xd8a1e681u, 0xe7d3fbc8u,
    0x21e1cde6u, 0xc33707d6u, 0xf4d50d87u, 0x455a14edu,
    0xa9e3e905u, 0xfcefa3f8u, 0x676f02d9u, 0x8d2a4c8au,
    0xfffa3942u, 0x8771f681u, 0x6d9d6122u, 0xfde5380cu,
    0xa4beea44u, 0x4bdecfa9u, 0xf6bb4b60u, 0xbebfbc70u,
    0x289b7ec6u, 0xeaa127fau, 0xd4ef3085u, 0x04881d05u,
    0xd9d4d039u, 0xe6db99e5u, 0x1fa27cf8u, 0xc4ac5665u,
    0xf4292244u, 0x432aff97u, 0xab9423a7u, 0xfc93a039u,
    0x655b59c3u, 0x8f0ccc92u, 0xffeff47du, 0x85845dd1u,
    0x6fa87e4fu, 0xfe2ce6e0u, 0xa3014314u, 0x4e0811a1u,
    0xf7537e82u, 0xbd3af235u, 0x2ad7d2bbu, 0xeb86d391u
};

static const uint32_t MD5_S[64] = {
    7u, 12u, 17u, 22u, 7u, 12u, 17u, 22u, 7u, 12u, 17u, 22u, 7u, 12u, 17u, 22u,
    5u,  9u, 14u, 20u, 5u,  9u, 14u, 20u, 5u,  9u, 14u, 20u, 5u,  9u, 14u, 20u,
    4u, 11u, 16u, 23u, 4u, 11u, 16u, 23u, 4u, 11u, 16u, 23u, 4u, 11u, 16u, 23u,
    6u, 10u, 15u, 21u, 6u, 10u, 15u, 21u, 6u, 10u, 15u, 21u, 6u, 10u, 15u, 21u
};

static const int CHUNK_SIZES[NUM_CHUNKS] = {
    17, 63, 64, 65, 127, 257, 1021, 4096
};

typedef struct {
    uint32_t state[4];
    uint8_t buf[64];
    int buf_len;
    int64_t total_bytes;
    int64_t blocks;
} Md5Ctx;

static inline uint32_t rotl32(uint32_t x, uint32_t n) {
    return (x << n) | (x >> (32u - n));
}

static void md5_init(Md5Ctx *ctx) {
    ctx->state[0] = MD5_IV[0];
    ctx->state[1] = MD5_IV[1];
    ctx->state[2] = MD5_IV[2];
    ctx->state[3] = MD5_IV[3];
    ctx->buf_len = 0;
    ctx->total_bytes = 0;
    ctx->blocks = 0;
}

static void md5_compress(uint32_t state[4], const uint8_t block[64]) {
    uint32_t m[16];
    for (int i = 0; i < 16; i++) {
        int off = i * 4;
        m[i] = ((uint32_t)block[off]) |
               ((uint32_t)block[off + 1] << 8) |
               ((uint32_t)block[off + 2] << 16) |
               ((uint32_t)block[off + 3] << 24);
    }

    uint32_t a = state[0];
    uint32_t b = state[1];
    uint32_t c = state[2];
    uint32_t d = state[3];

    for (int i = 0; i < 64; i++) {
        uint32_t f;
        int g;
        if (i < 16) {
            f = (b & c) | ((~b) & d);
            g = i;
        } else if (i < 32) {
            f = (d & b) | ((~d) & c);
            g = (5 * i + 1) & 15;
        } else if (i < 48) {
            f = b ^ c ^ d;
            g = (3 * i + 5) & 15;
        } else {
            f = c ^ (b | (~d));
            g = (7 * i) & 15;
        }
        uint32_t tmp = d;
        d = c;
        c = b;
        b = b + rotl32(a + f + MD5_K[i] + m[g], MD5_S[i]);
        a = tmp;
    }

    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
}

static void md5_update(Md5Ctx *ctx, const uint8_t *data, int dlen) {
    ctx->total_bytes += dlen;
    int pos = 0;

    if (ctx->buf_len > 0) {
        int need = 64 - ctx->buf_len;
        int take = dlen < need ? dlen : need;
        memcpy(ctx->buf + ctx->buf_len, data, (size_t)take);
        ctx->buf_len += take;
        pos = take;
        if (ctx->buf_len == 64) {
            md5_compress(ctx->state, ctx->buf);
            ctx->blocks += 1;
            ctx->buf_len = 0;
        }
    }

    while (pos + 64 <= dlen) {
        md5_compress(ctx->state, data + pos);
        ctx->blocks += 1;
        pos += 64;
    }

    if (pos < dlen) {
        int rem = dlen - pos;
        memcpy(ctx->buf, data + pos, (size_t)rem);
        ctx->buf_len = rem;
    }
}

static void md5_final(Md5Ctx *ctx) {
    uint64_t bit_len = (uint64_t)ctx->total_bytes * 8ULL;
    ctx->buf[ctx->buf_len++] = 0x80u;

    if (ctx->buf_len > 56) {
        memset(ctx->buf + ctx->buf_len, 0, (size_t)(64 - ctx->buf_len));
        md5_compress(ctx->state, ctx->buf);
        ctx->blocks += 1;
        ctx->buf_len = 0;
    }

    memset(ctx->buf + ctx->buf_len, 0, (size_t)(56 - ctx->buf_len));
    for (int i = 0; i < 8; i++) {
        ctx->buf[56 + i] = (uint8_t)((bit_len >> (i * 8)) & 0xffULL);
    }
    md5_compress(ctx->state, ctx->buf);
    ctx->blocks += 1;
    ctx->buf_len = 0;
}

static void digest_to_bytes(const uint32_t st[4], uint8_t out[16]) {
    for (int i = 0; i < 4; i++) {
        uint32_t w = st[i];
        out[i * 4]     = (uint8_t)(w & 0xffu);
        out[i * 4 + 1] = (uint8_t)((w >> 8) & 0xffu);
        out[i * 4 + 2] = (uint8_t)((w >> 16) & 0xffu);
        out[i * 4 + 3] = (uint8_t)((w >> 24) & 0xffu);
    }
}

static void digest_to_hex(const uint32_t st[4], char hex[33]) {
    static const char HEX_CH[16] = "0123456789abcdef";
    uint8_t bytes[16];
    digest_to_bytes(st, bytes);
    for (int i = 0; i < 16; i++) {
        hex[i * 2]     = HEX_CH[(bytes[i] >> 4) & 0xfu];
        hex[i * 2 + 1] = HEX_CH[bytes[i] & 0xfu];
    }
    hex[32] = '\0';
}

static int hash_chunked(Md5Ctx *ctx, const uint8_t *data, int len, int chunk_size) {
    md5_init(ctx);
    int pos = 0;
    while (pos < len) {
        int rem = len - pos;
        int take = rem < chunk_size ? rem : chunk_size;
        md5_update(ctx, data + pos, take);
        pos += take;
    }
    md5_final(ctx);
    return (int)ctx->blocks;
}

static int run_kats(int64_t *blocks_out) {
    static const char *KAT_MSG[7] = {
        "",
        "a",
        "abc",
        "message digest",
        "abcdefghijklmnopqrstuvwxyz",
        "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789",
        "12345678901234567890123456789012345678901234567890123456789012345678901234567890"
    };
    static const char *KAT_HEX[7] = {
        "d41d8cd98f00b204e9800998ecf8427e",
        "0cc175b9c0f1b6a831c399e269772661",
        "900150983cd24fb0d6963f7d28e17f72",
        "f96b697d7cb7938d525a2f31aaf161d0",
        "c3fcd3d76192e4007dfb496cca67e13b",
        "d174ab98d277d9f5a5611c2c9f419d9f",
        "57edf4a22be3c955ac49da2e2107b67a"
    };

    Md5Ctx ctx;
    int ok_cnt = 0;
    int64_t blks = 0;
    char hex[33];
    for (int i = 0; i < 7; i++) {
        int mlen = (int)strlen(KAT_MSG[i]);
        blks += hash_chunked(&ctx, (const uint8_t *)KAT_MSG[i], mlen, 7);
        digest_to_hex(ctx.state, hex);
        if (strcmp(hex, KAT_HEX[i]) == 0) {
            ok_cnt += 1;
        }
    }
    *blocks_out = blks;
    return ok_cnt;
}

static void fill_synthetic_buf(uint8_t *buf, int len, int bid) {
    uint32_t s = 0x9e3779b9u + (uint32_t)bid * 0x85ebca6bu;
    for (int i = 0; i < len; i++) {
        s = s * LCG_MUL + LCG_INC;
        buf[i] = (uint8_t)((s >> 24) & 0xffu);
    }
}

static int parse_pos_int(const char *s, int fallback) {
    if (!s || !*s) return fallback;
    int a = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) return fallback;
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? a : fallback;
}

static int parse_cli_scale(int argc, char **argv) {
    if (argc <= 1) return 1;
    if ((strcmp(argv[1], "--scale") == 0 || strcmp(argv[1], "-s") == 0) && argc > 2) {
        return parse_pos_int(argv[2], 1);
    }
    return parse_pos_int(argv[1], 1);
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int n_buffers = scale * BUFFERS_PER_SCALE;

    uint8_t *buf = (uint8_t *)malloc((size_t)BUF_SIZE);
    if (!buf) return 2;

    int64_t total_blocks = 0;
    int kat_ok = run_kats(&total_blocks);

    Md5Ctx ctx;
    Md5Ctx chain;
    md5_init(&chain);

    uint32_t buf0_st[4] = { 0, 0, 0, 0 };
    int64_t total_bytes = 0;
    int chunk_matches = 0;

    for (int bid = 0; bid < n_buffers; bid++) {
        fill_synthetic_buf(buf, BUF_SIZE, bid);
        uint32_t ref_st[4] = { 0, 0, 0, 0 };
        for (int ci = 0; ci < NUM_CHUNKS; ci++) {
            total_blocks += hash_chunked(&ctx, buf, BUF_SIZE, CHUNK_SIZES[ci]);
            total_bytes += BUF_SIZE;
            if (ci == 0) {
                for (int k = 0; k < 4; k++) ref_st[k] = ctx.state[k];
                if (bid == 0) {
                    for (int k = 0; k < 4; k++) buf0_st[k] = ctx.state[k];
                }
                uint8_t dbytes[16];
                digest_to_bytes(ref_st, dbytes);
                md5_update(&chain, dbytes, 16);
            } else {
                if (ctx.state[0] == ref_st[0] &&
                    ctx.state[1] == ref_st[1] &&
                    ctx.state[2] == ref_st[2] &&
                    ctx.state[3] == ref_st[3]) {
                    chunk_matches += 1;
                }
            }
        }
    }

    md5_final(&chain);
    total_blocks += chain.blocks;

    char buf0_hex[33];
    char chain_hex[33];
    digest_to_hex(buf0_st, buf0_hex);
    digest_to_hex(chain.state, chain_hex);

    int expected_matches = n_buffers * (NUM_CHUNKS - 1);
    int ok = (kat_ok == 7 && chunk_matches == expected_matches) ? 1 : 0;

    printf("coreutils_md5_rfc1321_stream scale=%d buffers=%d bytes=%lld blocks=%lld "
           "chunk_matches=%d kat_ok=%d ok=%d buf0_md5=%s chain_md5=%s\n",
           scale, n_buffers, (long long)total_bytes, (long long)total_blocks,
           chunk_matches, kat_ok, ok, buf0_hex, chain_hex);

    free(buf);
    return ok ? 0 : 1;
}
