/*
 * Streaming RFC 7693 BLAKE2b-512 (`b2sum`) over 1 MiB Deterministic Synthetic
 * Byte Buffers with Known-Answer Tests and Chunk-Invariance Verification (C99).
 *
 * Bit-exact counterpart to `coreutils_b2sum_blake2b_stream.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MIB_BYTES 1048576
#define BUFFERS_PER_SCALE 24
#define MAX_CHUNK_SIZE 16384
#define LCG_MUL 1664525u
#define LCG_INC 1013904223u

static const uint64_t BLAKE2B_IV[8] = {
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL,
    0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
    0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL,
    0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};

static const uint8_t BLAKE2B_SIGMA[12][16] = {
    {  0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15 },
    { 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3 },
    { 11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4 },
    {  7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8 },
    {  9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13 },
    {  2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9 },
    { 12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11 },
    { 13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10 },
    {  6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5 },
    { 10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0 },
    {  0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15 },
    { 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3 }
};

/* RFC 7693 BLAKE2b-512 Known-Answer Test digests (little-endian 64-bit words) */
static const uint64_t KAT_EMPTY[8] = {
    0x03590142f7026a78ULL, 0x72d2522585fdc6c6ULL,
    0x614758e140472f91ULL, 0x19541ff717e2868aULL,
    0x5358eeaf31105ed2ULL, 0x4bb04e9344648913ULL,
    0x55b748145b683a90ULL, 0xcee29bfe1a706fd5ULL
};

static const uint64_t KAT_ABC[8] = {
    0x0d4d1c983fa580baULL, 0xe9f6129fb697276aULL,
    0xb7c45a68142f214cULL, 0xd1a2ffdb6fbb124bULL,
    0x2d79ab2a39c5877dULL, 0x95cc3345ded552c2ULL,
    0x5a92f1dba88ad318ULL, 0x239900d4ed8623b9ULL
};

static const uint64_t KAT_B128[8] = {
    0x4450f69619b7c9d6ULL, 0xc240941c128e1c4bULL,
    0x0dc7fca5d809d663ULL, 0x8f107ceaa85fff4dULL,
    0xfe3e4cc03dc7503eULL, 0x92daeda41638f0b6ULL,
    0x6fd97d76cdea0703ULL, 0xc153a20412ea465cULL
};

static const uint64_t KAT_B129[8] = {
    0x65f35a7418b66887ULL, 0x0e7630fef1d0279bULL,
    0x41bf6ad5424ad102ULL, 0xacd5c1c07c905c6cULL,
    0xfeb96a502d2e1416ULL, 0x3dc09a598d3457f5ULL,
    0x0835f62279876601ULL, 0xa7be7c242ffd61aaULL
};

static const int CHUNK_SCHEDULE[8] = { 137, 1024, 4096, 3331, 8192, 509, 2048, 16384 };

typedef struct {
    uint64_t h[8];
    uint8_t buf[128];
    int buf_len;
    uint64_t t_lo;
    uint64_t t_hi;
    int64_t blocks;
} Blake2bCtx;

static inline uint64_t rotr64(uint64_t x, uint32_t n) {
    return (x >> n) | (x << (64u - n));
}

static inline uint32_t lcg_next(uint32_t s) {
    return s * LCG_MUL + LCG_INC;
}

static inline uint64_t load_le64(const uint8_t *p) {
    return ((uint64_t)p[0]) |
           ((uint64_t)p[1] << 8) |
           ((uint64_t)p[2] << 16) |
           ((uint64_t)p[3] << 24) |
           ((uint64_t)p[4] << 32) |
           ((uint64_t)p[5] << 40) |
           ((uint64_t)p[6] << 48) |
           ((uint64_t)p[7] << 56);
}

static inline void blake2b_g(uint64_t v[16], int a, int b, int c, int d,
                             uint64_t x, uint64_t y) {
    v[a] = v[a] + v[b] + x;
    v[d] = rotr64(v[d] ^ v[a], 32);
    v[c] = v[c] + v[d];
    v[b] = rotr64(v[b] ^ v[c], 24);
    v[a] = v[a] + v[b] + y;
    v[d] = rotr64(v[d] ^ v[a], 16);
    v[c] = v[c] + v[d];
    v[b] = rotr64(v[b] ^ v[c], 63);
}

static void blake2b_compress(Blake2bCtx *ctx, const uint8_t block[128], int is_last) {
    uint64_t m[16];
    uint64_t v[16];

    for (int i = 0; i < 16; i++) {
        m[i] = load_le64(block + i * 8);
    }
    for (int i = 0; i < 8; i++) {
        v[i] = ctx->h[i];
        v[i + 8] = BLAKE2B_IV[i];
    }
    v[12] ^= ctx->t_lo;
    v[13] ^= ctx->t_hi;
    if (is_last) {
        v[14] = ~v[14];
    }

    for (int r = 0; r < 12; r++) {
        const uint8_t *s = BLAKE2B_SIGMA[r];
        blake2b_g(v, 0, 4,  8, 12, m[s[0]],  m[s[1]]);
        blake2b_g(v, 1, 5,  9, 13, m[s[2]],  m[s[3]]);
        blake2b_g(v, 2, 6, 10, 14, m[s[4]],  m[s[5]]);
        blake2b_g(v, 3, 7, 11, 15, m[s[6]],  m[s[7]]);
        blake2b_g(v, 0, 5, 10, 15, m[s[8]],  m[s[9]]);
        blake2b_g(v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
        blake2b_g(v, 2, 7,  8, 13, m[s[12]], m[s[13]]);
        blake2b_g(v, 3, 4,  9, 14, m[s[14]], m[s[15]]);
    }

    for (int i = 0; i < 8; i++) {
        ctx->h[i] ^= v[i] ^ v[i + 8];
    }
    ctx->blocks++;
}

static void blake2b_init(Blake2bCtx *ctx) {
    memcpy(ctx->h, BLAKE2B_IV, 8 * sizeof(uint64_t));
    ctx->h[0] ^= 0x01010040ULL; /* fanout=1, depth=1, keylen=0, outlen=64 */
    ctx->buf_len = 0;
    ctx->t_lo = 0;
    ctx->t_hi = 0;
    ctx->blocks = 0;
}

static void blake2b_add_counter(Blake2bCtx *ctx, uint64_t inc) {
    ctx->t_lo += inc;
    if (ctx->t_lo < inc) {
        ctx->t_hi++;
    }
}

static void blake2b_update(Blake2bCtx *ctx, const uint8_t *data, int len) {
    if (len <= 0) {
        return;
    }
    int pos = 0;
    if (ctx->buf_len + len > 128) {
        if (ctx->buf_len > 0) {
            int fill = 128 - ctx->buf_len;
            if (fill > 0) {
                memcpy(ctx->buf + ctx->buf_len, data, (size_t)fill);
                pos += fill;
            }
            blake2b_add_counter(ctx, 128ULL);
            blake2b_compress(ctx, ctx->buf, 0);
            ctx->buf_len = 0;
        }
        while (len - pos > 128) {
            blake2b_add_counter(ctx, 128ULL);
            blake2b_compress(ctx, data + pos, 0);
            pos += 128;
        }
    }
    int rem = len - pos;
    if (rem > 0) {
        memcpy(ctx->buf + ctx->buf_len, data + pos, (size_t)rem);
        ctx->buf_len += rem;
    }
}

static void blake2b_final(Blake2bCtx *ctx, uint64_t out[8]) {
    blake2b_add_counter(ctx, (uint64_t)ctx->buf_len);
    for (int i = ctx->buf_len; i < 128; i++) {
        ctx->buf[i] = 0u;
    }
    blake2b_compress(ctx, ctx->buf, 1);
    memcpy(out, ctx->h, 8 * sizeof(uint64_t));
}

static int digest_eq(const uint64_t a[8], const uint64_t b[8]) {
    for (int i = 0; i < 8; i++) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static void digest_to_le_bytes(const uint64_t d[8], uint8_t out[64]) {
    for (int i = 0; i < 8; i++) {
        uint64_t w = d[i];
        out[i * 8 + 0] = (uint8_t)((w >> 0) & 0xffULL);
        out[i * 8 + 1] = (uint8_t)((w >> 8) & 0xffULL);
        out[i * 8 + 2] = (uint8_t)((w >> 16) & 0xffULL);
        out[i * 8 + 3] = (uint8_t)((w >> 24) & 0xffULL);
        out[i * 8 + 4] = (uint8_t)((w >> 32) & 0xffULL);
        out[i * 8 + 5] = (uint8_t)((w >> 40) & 0xffULL);
        out[i * 8 + 6] = (uint8_t)((w >> 48) & 0xffULL);
        out[i * 8 + 7] = (uint8_t)((w >> 56) & 0xffULL);
    }
}

static void digest_to_hex(const uint64_t d[8], char hex[129]) {
    static const char HEX[] = "0123456789abcdef";
    uint8_t bytes[64];
    digest_to_le_bytes(d, bytes);
    for (int i = 0; i < 64; i++) {
        hex[i * 2] = HEX[(bytes[i] >> 4) & 0x0fu];
        hex[i * 2 + 1] = HEX[bytes[i] & 0x0fu];
    }
    hex[128] = '\0';
}

static int run_kats(int64_t *blocks_out) {
    Blake2bCtx ctx;
    uint64_t d[8];
    int ok = 0;

    blake2b_init(&ctx);
    blake2b_final(&ctx, d);
    *blocks_out += ctx.blocks;
    if (digest_eq(d, KAT_EMPTY)) {
        ok++;
    }

    blake2b_init(&ctx);
    blake2b_update(&ctx, (const uint8_t *)"abc", 3);
    blake2b_final(&ctx, d);
    *blocks_out += ctx.blocks;
    if (digest_eq(d, KAT_ABC)) {
        ok++;
    }

    uint8_t pat[129];
    for (int i = 0; i < 129; i++) {
        pat[i] = (uint8_t)((i * 37 + 11) & 0xff);
    }

    blake2b_init(&ctx);
    blake2b_update(&ctx, pat, 128);
    blake2b_final(&ctx, d);
    *blocks_out += ctx.blocks;
    if (digest_eq(d, KAT_B128)) {
        ok++;
    }

    blake2b_init(&ctx);
    blake2b_update(&ctx, pat, 129);
    blake2b_final(&ctx, d);
    *blocks_out += ctx.blocks;
    if (digest_eq(d, KAT_B129)) {
        ok++;
    }

    blake2b_init(&ctx);
    int pos = 0;
    while (pos < 129) {
        int step = (129 - pos < 19) ? (129 - pos) : 19;
        blake2b_update(&ctx, pat + pos, step);
        pos += step;
    }
    blake2b_final(&ctx, d);
    *blocks_out += ctx.blocks;
    if (digest_eq(d, KAT_B129)) {
        ok++;
    }

    return ok;
}

static uint32_t buffer_seed_for(int bid) {
    return (uint32_t)(bid + 1) * 2654435761u + 0x9e3779b9u;
}

static uint32_t fill_chunk_bytes(uint32_t seed, uint8_t *buf, int len) {
    uint32_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        buf[i] = (uint8_t)((s >> 16) & 0xffu);
    }
    return s;
}

static int64_t hash_mib_buffer(int bid, int fixed_chunk, uint8_t *chunk_buf, uint64_t out[8]) {
    Blake2bCtx ctx;
    blake2b_init(&ctx);
    uint32_t s = buffer_seed_for(bid);
    int pos = 0;
    int cidx = 0;
    while (pos < MIB_BYTES) {
        int want = (fixed_chunk > 0) ? fixed_chunk : CHUNK_SCHEDULE[(bid + cidx) % 8];
        int rem = MIB_BYTES - pos;
        int take = (rem < want) ? rem : want;
        s = fill_chunk_bytes(s, chunk_buf, take);
        blake2b_update(&ctx, chunk_buf, take);
        pos += take;
        cidx++;
    }
    blake2b_final(&ctx, out);
    return ctx.blocks;
}

static int parse_pos_int(const char *s, int fallback) {
    if (!s || s[0] == '\0') {
        return fallback;
    }
    int64_t v = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return fallback;
        }
        v = v * 10 + (s[i] - '0');
        if (v > 1000000) {
            return fallback;
        }
    }
    return (v > 0) ? (int)v : fallback;
}

static int parse_cli_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    if ((strcmp(argv[1], "--scale") == 0 || strcmp(argv[1], "-s") == 0) && argc > 2) {
        return parse_pos_int(argv[2], 1);
    }
    return parse_pos_int(argv[1], 1);
}

int main(int argc, char **argv) {
    int scale = parse_cli_scale(argc, argv);
    int n_buffers = scale * BUFFERS_PER_SCALE;

    uint8_t *chunk_buf = (uint8_t *)malloc(MAX_CHUNK_SIZE);
    if (!chunk_buf) {
        return 1;
    }

    int64_t total_blocks = 0;
    int kat_ok = run_kats(&total_blocks);

    Blake2bCtx chain_ctx;
    blake2b_init(&chain_ctx);
    uint64_t buf0_digest[8];
    uint8_t dbytes[64];

    for (int bid = 0; bid < n_buffers; bid++) {
        uint64_t d[8];
        total_blocks += hash_mib_buffer(bid, 0, chunk_buf, d);
        if (bid == 0) {
            memcpy(buf0_digest, d, sizeof(buf0_digest));
        }
        digest_to_le_bytes(d, dbytes);
        blake2b_update(&chain_ctx, dbytes, 64);
    }

    uint64_t ref0[8];
    total_blocks += hash_mib_buffer(0, 773, chunk_buf, ref0);
    int chunk_ok = digest_eq(buf0_digest, ref0) ? 1 : 0;

    uint64_t final_digest[8];
    blake2b_final(&chain_ctx, final_digest);
    total_blocks += chain_ctx.blocks;

    int64_t total_bytes = (int64_t)n_buffers * (int64_t)MIB_BYTES;
    int ok = (kat_ok == 5 && chunk_ok == 1) ? 1 : 0;

    char hex[129];
    digest_to_hex(final_digest, hex);

    printf("coreutils_b2sum_blake2b_stream scale=%d buffers=%d bytes=%lld blocks=%lld"
           " chunk_ok=%d kat_ok=%d ok=%d digest=%s\n",
           scale, n_buffers, (long long)total_bytes, (long long)total_blocks,
           chunk_ok, kat_ok, ok, hex);

    free(chunk_buf);
    return ok ? 0 : 1;
}
