/*
 * Streaming FIPS 180-4 SHA-512 (`sha512sum`) over Deterministic Multi-Block
 * Streams with NIST Known-Answer Tests and Chunk-Invariance Verification (C99).
 *
 * Bit-exact counterpart to `coreutils_sha512_stream.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define STREAMS_PER_SCALE 256
#define MAX_CHUNK_SIZE 384
#define TAMPERS_PER_SCALE 4
#define LCG_MUL 1664525u
#define LCG_INC 1013904223u

static const uint64_t SHA512_IV[8] = {
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL,
    0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
    0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL,
    0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};

static const uint64_t SHA512_K[80] = {
    0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL, 0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
    0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL, 0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
    0xd807aa98a3030242ULL, 0x12835b0145706fbeULL, 0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
    0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL, 0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
    0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL, 0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
    0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL, 0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
    0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL, 0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
    0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL, 0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
    0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL, 0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
    0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL, 0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
    0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL, 0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
    0xd192e819d6ef5218ULL, 0xd69906245565a910ULL, 0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
    0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL, 0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
    0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL, 0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
    0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL, 0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
    0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL, 0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
    0xca273eceea26619cULL, 0xd186b8c721c0c207ULL, 0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
    0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL, 0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
    0x28db77f523047d84ULL, 0x32caab7b40c72493ULL, 0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
    0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL, 0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

/* FIPS 180-4 SHA-512 Known-Answer Test expected digests */
static const uint64_t KAT_EMPTY[8] = {
    0xcf83e1357eefb8bdULL, 0xf1542850d66d8007ULL,
    0xd620e4050b5715dcULL, 0x83f4a921d36ce9ceULL,
    0x47d0d13c5d85f2b0ULL, 0xff8318d2877eec2fULL,
    0x63b931bd47417a81ULL, 0xa538327af927da3eULL
};

static const uint64_t KAT_ABC[8] = {
    0xddaf35a193617abaULL, 0xcc417349ae204131ULL,
    0x12e6fa4e89a97ea2ULL, 0x0a9eeee64b55d39aULL,
    0x2192992a274fc1a8ULL, 0x36ba3c23a3feebbdULL,
    0x454d4423643ce80eULL, 0x2a9ac94fa54ca49fULL
};

static const uint64_t KAT_112[8] = {
    0x8e959b75dae313daULL, 0x8cf4f72814fc143fULL,
    0x8f7779c6eb9f7fa1ULL, 0x7299aeadb6889018ULL,
    0x501d289e4900f7e4ULL, 0x331b99dec4b5433aULL,
    0xc7d329eeb6dd2654ULL, 0x5e96e55b874be909ULL
};

static const int CHUNK_SCHEDULE[8] = { 17, 64, 128, 193, 257, 37, 113, 384 };

typedef struct {
    uint64_t state[8];
    uint8_t buf[128];
    int buf_len;
    int64_t total_bytes;
    int64_t blocks;
} Sha512Ctx;

static inline uint64_t rotr64(uint64_t x, uint32_t n) {
    return (x >> n) | (x << (64u - n));
}

static inline uint32_t lcg_next(uint32_t s) {
    return s * LCG_MUL + LCG_INC;
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t b = (uint64_t)((v >> (k * 8)) & 0xffu);
        h ^= b;
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv64_u64(uint64_t h, uint64_t v) {
    h = fnv64_u32(h, (uint32_t)(v >> 32));
    h = fnv64_u32(h, (uint32_t)(v & 0xffffffffULL));
    return h;
}

static void sha512_compress(uint64_t state[8], const uint8_t block[128]) {
    uint64_t w[80];
    for (int t = 0; t < 16; t++) {
        int off = t * 8;
        w[t] = ((uint64_t)block[off] << 56) |
               ((uint64_t)block[off + 1] << 48) |
               ((uint64_t)block[off + 2] << 40) |
               ((uint64_t)block[off + 3] << 32) |
               ((uint64_t)block[off + 4] << 24) |
               ((uint64_t)block[off + 5] << 16) |
               ((uint64_t)block[off + 6] << 8) |
               ((uint64_t)block[off + 7]);
    }
    for (int t = 16; t < 80; t++) {
        uint64_t x0 = w[t - 15];
        uint64_t x1 = w[t - 2];
        uint64_t s0 = rotr64(x0, 1) ^ rotr64(x0, 8) ^ (x0 >> 7);
        uint64_t s1 = rotr64(x1, 19) ^ rotr64(x1, 61) ^ (x1 >> 6);
        w[t] = w[t - 16] + s0 + w[t - 7] + s1;
    }

    uint64_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint64_t e = state[4], f = state[5], g = state[6], h = state[7];

    for (int t = 0; t < 80; t++) {
        uint64_t S1 = rotr64(e, 14) ^ rotr64(e, 18) ^ rotr64(e, 41);
        uint64_t ch = (e & f) ^ ((~e) & g);
        uint64_t temp1 = h + S1 + ch + SHA512_K[t] + w[t];
        uint64_t S0 = rotr64(a, 28) ^ rotr64(a, 34) ^ rotr64(a, 39);
        uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint64_t temp2 = S0 + maj;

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

static void sha512_init(Sha512Ctx *ctx) {
    memcpy(ctx->state, SHA512_IV, 8 * sizeof(uint64_t));
    ctx->buf_len = 0;
    ctx->total_bytes = 0;
    ctx->blocks = 0;
}

static void sha512_update(Sha512Ctx *ctx, const uint8_t *data, int len) {
    int pos = 0;
    ctx->total_bytes += len;

    if (ctx->buf_len > 0) {
        int need = 128 - ctx->buf_len;
        int take = (len < need) ? len : need;
        memcpy(ctx->buf + ctx->buf_len, data, (size_t)take);
        ctx->buf_len += take;
        pos += take;
        if (ctx->buf_len == 128) {
            sha512_compress(ctx->state, ctx->buf);
            ctx->blocks++;
            ctx->buf_len = 0;
        }
    }

    while (pos + 128 <= len) {
        sha512_compress(ctx->state, data + pos);
        ctx->blocks++;
        pos += 128;
    }

    if (pos < len) {
        int rem = len - pos;
        memcpy(ctx->buf, data + pos, (size_t)rem);
        ctx->buf_len = rem;
    }
}

static void sha512_final(Sha512Ctx *ctx, uint64_t out[8]) {
    uint64_t bit_len = (uint64_t)ctx->total_bytes * 8ULL;
    ctx->buf[ctx->buf_len++] = 0x80u;
    if (ctx->buf_len > 112) {
        while (ctx->buf_len < 128) {
            ctx->buf[ctx->buf_len++] = 0u;
        }
        sha512_compress(ctx->state, ctx->buf);
        ctx->blocks++;
        ctx->buf_len = 0;
    }
    while (ctx->buf_len < 112) {
        ctx->buf[ctx->buf_len++] = 0u;
    }
    /* High 64 bits of 128-bit bit length are zero for streams < 2^61 bytes */
    for (int i = 112; i < 120; i++) {
        ctx->buf[i] = 0u;
    }
    for (int i = 0; i < 8; i++) {
        ctx->buf[120 + i] = (uint8_t)((bit_len >> (56 - i * 8)) & 0xffULL);
    }
    sha512_compress(ctx->state, ctx->buf);
    ctx->blocks++;
    memcpy(out, ctx->state, 8 * sizeof(uint64_t));
}

static int digest_eq(const uint64_t a[8], const uint64_t b[8]) {
    for (int i = 0; i < 8; i++) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static int run_kats(int64_t *blocks_out) {
    Sha512Ctx ctx;
    uint64_t d[8];
    int ok = 0;

    sha512_init(&ctx);
    sha512_final(&ctx, d);
    *blocks_out += ctx.blocks;
    if (digest_eq(d, KAT_EMPTY)) {
        ok++;
    }

    sha512_init(&ctx);
    sha512_update(&ctx, (const uint8_t *)"abc", 3);
    sha512_final(&ctx, d);
    *blocks_out += ctx.blocks;
    if (digest_eq(d, KAT_ABC)) {
        ok++;
    }

    const char *m112 =
        "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
        "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
    sha512_init(&ctx);
    sha512_update(&ctx, (const uint8_t *)m112, 112);
    sha512_final(&ctx, d);
    *blocks_out += ctx.blocks;
    if (digest_eq(d, KAT_112)) {
        ok++;
    }

    /* Streaming chunked check on the 112-byte NIST vector (17-byte chunks) */
    sha512_init(&ctx);
    int pos = 0;
    while (pos < 112) {
        int step = (112 - pos < 17) ? (112 - pos) : 17;
        sha512_update(&ctx, (const uint8_t *)(m112 + pos), step);
        pos += step;
    }
    sha512_final(&ctx, d);
    *blocks_out += ctx.blocks;
    if (digest_eq(d, KAT_112)) {
        ok++;
    }

    return ok;
}

static int stream_length_for(int sid) {
    int r = sid % 16;
    if (r == 0) {
        return 0;
    } else if (r == 1) {
        return 111;
    } else if (r == 2) {
        return 112;
    } else if (r == 3) {
        return 127;
    } else if (r == 4) {
        return 128;
    } else if (r == 5) {
        return 129;
    } else if (r == 6) {
        return 239;
    } else if (r == 7) {
        return 240;
    }
    int blocks_part = ((sid * 197 + 37) % 96) * 128;
    int tail_part = (sid * 53 + 11) % 128;
    return 256 + blocks_part + tail_part;
}

static uint32_t stream_seed_for(int sid) {
    return (uint32_t)(sid + 1) * 2654435761u + 0x9e3779b9u;
}

static uint32_t fill_chunk_bytes(uint32_t seed, uint8_t *buf, int len,
                                 int base_pos, int tamper_pos) {
    uint32_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        uint8_t bv = (uint8_t)((s >> 16) & 0xffu);
        if (base_pos + i == tamper_pos) {
            bv ^= 1u;
        }
        buf[i] = bv;
    }
    return s;
}

static int64_t hash_stream(int sid, int fixed_chunk, int tamper_pos, uint64_t out[8]) {
    int total_len = stream_length_for(sid);
    uint32_t s = stream_seed_for(sid);
    Sha512Ctx ctx;
    uint8_t chunk[MAX_CHUNK_SIZE];
    sha512_init(&ctx);

    int pos = 0;
    int cidx = 0;
    while (pos < total_len) {
        int want = (fixed_chunk > 0) ? fixed_chunk : CHUNK_SCHEDULE[(sid + cidx) % 8];
        int rem = total_len - pos;
        int take = (rem < want) ? rem : want;
        s = fill_chunk_bytes(s, chunk, take, pos, tamper_pos);
        sha512_update(&ctx, chunk, take);
        pos += take;
        cidx++;
    }
    sha512_final(&ctx, out);
    return ctx.blocks;
}

static void digest_to_bytes(const uint64_t d[8], uint8_t out[64]) {
    for (int i = 0; i < 8; i++) {
        uint64_t w = d[i];
        out[i * 8 + 0] = (uint8_t)((w >> 56) & 0xffULL);
        out[i * 8 + 1] = (uint8_t)((w >> 48) & 0xffULL);
        out[i * 8 + 2] = (uint8_t)((w >> 40) & 0xffULL);
        out[i * 8 + 3] = (uint8_t)((w >> 32) & 0xffULL);
        out[i * 8 + 4] = (uint8_t)((w >> 24) & 0xffULL);
        out[i * 8 + 5] = (uint8_t)((w >> 16) & 0xffULL);
        out[i * 8 + 6] = (uint8_t)((w >> 8) & 0xffULL);
        out[i * 8 + 7] = (uint8_t)(w & 0xffULL);
    }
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
    int n_streams = scale * STREAMS_PER_SCALE;

    int64_t total_bytes = 0;
    int64_t total_blocks = 0;
    int kat_ok = run_kats(&total_blocks);

    uint64_t *digests = (uint64_t *)malloc((size_t)n_streams * 8 * sizeof(uint64_t));
    if (!digests) {
        return 1;
    }

    Sha512Ctx chain_ctx;
    sha512_init(&chain_ctx);
    uint8_t dbytes[64];

    int64_t chunk_checks = 0;
    int64_t chunk_matches = 0;

    for (int sid = 0; sid < n_streams; sid++) {
        int slen = stream_length_for(sid);
        uint64_t *dst = &digests[(size_t)sid * 8];
        total_blocks += hash_stream(sid, 0, -1, dst);
        total_bytes += slen;

        digest_to_bytes(dst, dbytes);
        sha512_update(&chain_ctx, dbytes, 64);

        if ((sid % 8) == 0) {
            uint64_t ref[8];
            total_blocks += hash_stream(sid, 53, -1, ref);
            chunk_checks++;
            if (digest_eq(dst, ref)) {
                chunk_matches++;
            }
        }
    }

    uint64_t chain_digest[8];
    sha512_final(&chain_ctx, chain_digest);
    total_blocks += chain_ctx.blocks;

    int n_tampers = scale * TAMPERS_PER_SCALE;
    int64_t tamper_rejected = 0;
    for (int k = 0; k < n_tampers; k++) {
        /* Pick a non-empty stream (r != 0) */
        int sid = (k * 17 + 1) % n_streams;
        if ((sid % 16) == 0) {
            sid = (sid + 1) % n_streams;
        }
        int slen = stream_length_for(sid);
        int tpos = (k * 31 + 7) % slen;
        uint64_t td[8];
        total_blocks += hash_stream(sid, 0, tpos, td);
        if (!digest_eq(td, &digests[(size_t)sid * 8])) {
            tamper_rejected++;
        }
    }

    uint64_t checksum = 14695981039346656037ULL;
    for (int i = 0; i < 8; i++) {
        checksum = fnv64_u64(checksum, chain_digest[i]);
    }
    for (int sid = 0; sid < n_streams; sid++) {
        checksum = fnv64_u64(checksum, digests[(size_t)sid * 8]);
        checksum = fnv64_u64(checksum, digests[(size_t)sid * 8 + 7]);
    }
    checksum = fnv64_u32(checksum, (uint32_t)n_streams);
    checksum = fnv64_u32(checksum, (uint32_t)(total_bytes & 0xffffffffLL));
    checksum = fnv64_u32(checksum, (uint32_t)(total_blocks & 0xffffffffLL));
    checksum = fnv64_u32(checksum, (uint32_t)chunk_matches);
    checksum = fnv64_u32(checksum, (uint32_t)tamper_rejected);
    checksum = fnv64_u32(checksum, (uint32_t)kat_ok);

    int ok = (kat_ok == 4 &&
              chunk_matches == chunk_checks &&
              tamper_rejected == n_tampers) ? 1 : 0;

    printf("coreutils_sha512_stream scale=%d streams=%d bytes=%lld blocks=%lld"
           " chunk_matches=%lld tamper_rejected=%lld kat_ok=%d ok=%d"
           " chain_prefix=%08x%08x checksum=%016llx\n",
           scale, n_streams, (long long)total_bytes, (long long)total_blocks,
           (long long)chunk_matches, (long long)tamper_rejected,
           kat_ok, ok,
           (unsigned int)(chain_digest[0] >> 32),
           (unsigned int)(chain_digest[0] & 0xffffffffULL),
           (unsigned long long)checksum);

    free(digests);
    return ok ? 0 : 1;
}
