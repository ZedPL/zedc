/*
 * RFC 7693 BLAKE2b-512 Compression + 64-Leaf Merkle Tree Hash Benchmark (Strict C99)
 *
 * Hashes a deterministic 256 KiB (262,144-byte) payload partitioned into 64 independent
 * 4,096-byte leaves using BLAKE2b-512 tree mode (fanout=2, max_depth=7, leaf_len=4096,
 * inner_len=64, last_node flag on rightmost node per level), plus RFC 7693 BLAKE2b-512
 * known-answer tests ("", "abc"), printing the exact 64-byte root hash XOR rollup.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PAYLOAD_BYTES 262144
#define NUM_LEAVES 64
#define LEAF_BYTES 4096
#define LEAF_BLOCKS 32
#define PASSES_PER_SCALE 32
#define COMPRESSIONS_PER_PASS 2111
#define LCG_MUL 1664525u
#define LCG_INC 1013904223u
#define INIT_SEED 2654435769u

static const uint64_t B2B_IV[8] = {
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL,
    0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
    0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL,
    0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};

static const uint8_t B2B_SIGMA[10][16] = {
    {  0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15 },
    { 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3 },
    { 11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4 },
    {  7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8 },
    {  9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13 },
    {  2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9 },
    { 12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11 },
    { 13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10 },
    {  6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5 },
    { 10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0 }
};

static uint64_t load_le64(const uint8_t *p) {
    return (uint64_t)p[0] | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16) |
           ((uint64_t)p[3] << 24) | ((uint64_t)p[4] << 32) |
           ((uint64_t)p[5] << 40) | ((uint64_t)p[6] << 48) |
           ((uint64_t)p[7] << 56);
}

static void store_le64(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v & 0xffu);
    p[1] = (uint8_t)((v >> 8) & 0xffu);
    p[2] = (uint8_t)((v >> 16) & 0xffu);
    p[3] = (uint8_t)((v >> 24) & 0xffu);
    p[4] = (uint8_t)((v >> 32) & 0xffu);
    p[5] = (uint8_t)((v >> 40) & 0xffu);
    p[6] = (uint8_t)((v >> 48) & 0xffu);
    p[7] = (uint8_t)((v >> 56) & 0xffu);
}

static uint64_t rotr64(uint64_t x, unsigned int n) {
    return (x >> n) | (x << (64u - n));
}

static void b2b_g(uint64_t v[16], int a, int b, int c, int d,
                  uint64_t x, uint64_t y) {
    v[a] = v[a] + v[b] + x;
    v[d] = rotr64(v[d] ^ v[a], 32u);
    v[c] = v[c] + v[d];
    v[b] = rotr64(v[b] ^ v[c], 24u);
    v[a] = v[a] + v[b] + y;
    v[d] = rotr64(v[d] ^ v[a], 16u);
    v[c] = v[c] + v[d];
    v[b] = rotr64(v[b] ^ v[c], 63u);
}

static void b2b_compress_words(uint64_t h[8], const uint64_t m[16],
                               uint64_t t, int last_block, int last_node) {
    uint64_t v[16];
    for (int i = 0; i < 8; i++) {
        v[i] = h[i];
        v[i + 8] = B2B_IV[i];
    }
    v[12] ^= t;
    if (last_block) {
        v[14] ^= 0xffffffffffffffffULL;
    }
    if (last_node) {
        v[15] ^= 0xffffffffffffffffULL;
    }
    for (int r = 0; r < 12; r++) {
        const uint8_t *s = B2B_SIGMA[r % 10];
        b2b_g(v, 0, 4,  8, 12, m[s[0]],  m[s[1]]);
        b2b_g(v, 1, 5,  9, 13, m[s[2]],  m[s[3]]);
        b2b_g(v, 2, 6, 10, 14, m[s[4]],  m[s[5]]);
        b2b_g(v, 3, 7, 11, 15, m[s[6]],  m[s[7]]);
        b2b_g(v, 0, 5, 10, 15, m[s[8]],  m[s[9]]);
        b2b_g(v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
        b2b_g(v, 2, 7,  8, 13, m[s[12]], m[s[13]]);
        b2b_g(v, 3, 4,  9, 14, m[s[14]], m[s[15]]);
    }
    for (int i = 0; i < 8; i++) {
        h[i] ^= v[i] ^ v[i + 8];
    }
}

static void b2b_compress_bytes(uint64_t h[8], const uint8_t blk[128],
                               uint64_t t, int last_block, int last_node) {
    uint64_t m[16];
    for (int i = 0; i < 16; i++) {
        m[i] = load_le64(blk + i * 8);
    }
    b2b_compress_words(h, m, t, last_block, last_node);
}

static void blake2b_512_seq(const uint8_t *inp, size_t inlen, uint8_t out[64]) {
    uint64_t h[8];
    for (int i = 0; i < 8; i++) {
        h[i] = B2B_IV[i];
    }
    h[0] ^= 0x01010040ULL;

    size_t pos = 0;
    while (inlen - pos > 128u) {
        b2b_compress_bytes(h, inp + pos, (uint64_t)(pos + 128u), 0, 0);
        pos += 128u;
    }
    uint8_t tail[128];
    memset(tail, 0, sizeof(tail));
    size_t rem = inlen - pos;
    if (rem > 0u) {
        memcpy(tail, inp + pos, rem);
    }
    b2b_compress_bytes(h, tail, (uint64_t)inlen, 1, 0);

    for (int i = 0; i < 8; i++) {
        store_le64(out + i * 8, h[i]);
    }
}

static void b2b_tree_init(uint64_t h[8], uint32_t node_depth, uint32_t node_offset) {
    for (int i = 0; i < 8; i++) {
        h[i] = B2B_IV[i];
    }
    /* digest_len=64, key_len=0, fanout=2, max_depth=7, leaf_len=4096 */
    h[0] ^= 0x07020040ULL | ((uint64_t)LEAF_BYTES << 32);
    /* node_offset (64-bit LE) */
    h[1] ^= (uint64_t)node_offset;
    /* node_depth (byte 16) | inner_len=64 (byte 17) */
    h[2] ^= (uint64_t)(node_depth | (64u << 8));
}

static void blake2b_tree_hash_64(const uint8_t *payload, uint64_t nodes[NUM_LEAVES * 8],
                                 uint8_t root_out[64]) {
    /* Level 0: 64 independent 4096-byte leaves */
    for (uint32_t idx = 0; idx < (uint32_t)NUM_LEAVES; idx++) {
        uint64_t *h = &nodes[idx * 8u];
        const uint8_t *leaf = payload + (size_t)idx * LEAF_BYTES;
        b2b_tree_init(h, 0u, idx);
        for (int b = 0; b < LEAF_BLOCKS; b++) {
            int is_last_blk = (b == LEAF_BLOCKS - 1) ? 1 : 0;
            int is_last_node = (is_last_blk && idx == (uint32_t)(NUM_LEAVES - 1)) ? 1 : 0;
            b2b_compress_bytes(h, leaf + (size_t)b * 128u,
                               (uint64_t)((b + 1) * 128), is_last_blk, is_last_node);
        }
    }

    /* Levels 1..6: binary Merkle reduction 64 -> 32 -> 16 -> 8 -> 4 -> 2 -> 1 */
    uint32_t count = NUM_LEAVES;
    uint32_t depth = 1u;
    while (count > 1u) {
        uint32_t next_count = count >> 1;
        for (uint32_t j = 0; j < next_count; j++) {
            uint64_t m[16];
            const uint64_t *left = &nodes[(2u * j) * 8u];
            const uint64_t *right = &nodes[(2u * j + 1u) * 8u];
            for (int k = 0; k < 8; k++) {
                m[k] = left[k];
                m[k + 8] = right[k];
            }
            uint64_t h[8];
            b2b_tree_init(h, depth, j);
            int is_last_node = (j == next_count - 1u) ? 1 : 0;
            b2b_compress_words(h, m, 128ULL, 1, is_last_node);
            uint64_t *dst = &nodes[j * 8u];
            for (int k = 0; k < 8; k++) {
                dst[k] = h[k];
            }
        }
        count = next_count;
        depth += 1u;
    }

    for (int i = 0; i < 8; i++) {
        store_le64(root_out + i * 8, nodes[i]);
    }
}

static void bytes_to_hex(const uint8_t *bs, size_t n, char *out) {
    static const char hd[16] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        out[i * 2] = hd[(bs[i] >> 4) & 15];
        out[i * 2 + 1] = hd[bs[i] & 15];
    }
    out[n * 2] = '\0';
}

static int run_rfc7693_kats(void) {
    static const char exp_empty[] =
        "786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419"
        "d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce";
    static const char exp_abc[] =
        "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1"
        "7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923";
    static const uint8_t abc[3] = { 'a', 'b', 'c' };

    uint8_t digest[64];
    char hex[129];

    blake2b_512_seq(abc, 0u, digest);
    bytes_to_hex(digest, 64u, hex);
    if (strcmp(hex, exp_empty) != 0) {
        return 0;
    }

    blake2b_512_seq(abc, 3u, digest);
    bytes_to_hex(digest, 64u, hex);
    if (strcmp(hex, exp_abc) != 0) {
        return 0;
    }
    return 1;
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
    int total_passes = scale * PASSES_PER_SCALE;
    int kat_ok = run_rfc7693_kats();

    uint8_t *payload = (uint8_t *)malloc(PAYLOAD_BYTES);
    uint64_t *nodes = (uint64_t *)malloc((size_t)(NUM_LEAVES * 8) * sizeof(uint64_t));
    if (!payload || !nodes) {
        free(payload);
        free(nodes);
        return 1;
    }

    uint32_t s = INIT_SEED;
    for (int i = 0; i < PAYLOAD_BYTES; i++) {
        s = s * LCG_MUL + LCG_INC;
        payload[i] = (uint8_t)(s >> 24);
    }

    uint8_t root[64];
    uint8_t root_xor[64];
    memset(root_xor, 0, sizeof(root_xor));

    for (int p = 0; p < total_passes; p++) {
        blake2b_tree_hash_64(payload, nodes, root);
        for (int k = 0; k < 64; k++) {
            root_xor[k] ^= root[k];
        }
        int off = p % 64;
        for (int idx = 0; idx < NUM_LEAVES; idx++) {
            payload[idx * LEAF_BYTES + off] ^= root[idx];
        }
    }

    char hex[129];
    bytes_to_hex(root_xor, 64u, hex);
    long long total_bytes = (long long)total_passes * (long long)PAYLOAD_BYTES;
    long long total_compressions = (long long)total_passes * (long long)COMPRESSIONS_PER_PASS;
    int ok = (kat_ok == 1) ? 1 : 0;

    printf("crypto_blake2b_tree_hash scale=%d passes=%d bytes=%lld leaves=%d "
           "compressions=%lld kat_ok=%d ok=%d root_xor=%s\n",
           scale, total_passes, total_bytes, NUM_LEAVES,
           total_compressions, kat_ok, ok, hex);

    free(payload);
    free(nodes);
    return ok ? 0 : 1;
}
