/*
 * Deterministic RFC 7693 BLAKE2b + RFC 9106 Argon2d / Argon2i Memory-Hard Benchmark.
 * Implements full 12-round BLAKE2b-512/256, H' variable-length hash, Argon2 G(X, Y)
 * Blake2b-round block-mixing compression (fBlaMka), quadratic reference-index mapping,
 * data-dependent Argon2d and data-independent Argon2i multi-pass filling, RFC 7693 KATs,
 * and 64-bit FNV-1a verification digest.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define ARGON2_QWORDS 128
#define ARGON2_BLOCK_BYTES 1024
#define ARGON2_SYNC_POINTS 4
#define ARGON2_VERSION 0x13U
#define ARGON2_PASSES 3
#define ARGON2_TAG_LEN 32

static const uint64_t B2B_IV[8] = {
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL,
    0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
    0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL,
    0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};

static const uint8_t B2B_SIGMA[10][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15},
    {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
    {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4},
    {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
    {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13},
    {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
    {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11},
    {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
    {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5},
    {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}
};

static inline uint64_t rotr64(uint64_t x, unsigned int n) {
    return (x >> n) | (x << (64U - n));
}

static inline uint64_t load64_le(const uint8_t *p) {
    return ((uint64_t)p[0]) |
           ((uint64_t)p[1] << 8) |
           ((uint64_t)p[2] << 16) |
           ((uint64_t)p[3] << 24) |
           ((uint64_t)p[4] << 32) |
           ((uint64_t)p[5] << 40) |
           ((uint64_t)p[6] << 48) |
           ((uint64_t)p[7] << 56);
}

static inline void store64_le(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 8; i++) {
        p[i] = (uint8_t)((v >> (8 * i)) & 0xFFU);
    }
}

static inline void store32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
    p[2] = (uint8_t)((v >> 16) & 0xFFU);
    p[3] = (uint8_t)((v >> 24) & 0xFFU);
}

static inline void b2b_g(uint64_t v[16], int a, int b, int c, int d, uint64_t x, uint64_t y) {
    v[a] = v[a] + v[b] + x;
    v[d] = rotr64(v[d] ^ v[a], 32);
    v[c] = v[c] + v[d];
    v[b] = rotr64(v[b] ^ v[c], 24);
    v[a] = v[a] + v[b] + y;
    v[d] = rotr64(v[d] ^ v[a], 16);
    v[c] = v[c] + v[d];
    v[b] = rotr64(v[b] ^ v[c], 63);
}

static void b2b_compress(uint64_t h[8], const uint8_t block[128], uint64_t t, int last) {
    uint64_t m[16];
    uint64_t v[16];
    for (int i = 0; i < 16; i++) {
        m[i] = load64_le(block + i * 8);
    }
    for (int i = 0; i < 8; i++) {
        v[i] = h[i];
        v[i + 8] = B2B_IV[i];
    }
    v[12] ^= t;
    if (last) {
        v[14] = ~v[14];
    }
    for (int r = 0; r < 12; r++) {
        const uint8_t *s = B2B_SIGMA[r % 10];
        b2b_g(v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
        b2b_g(v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
        b2b_g(v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
        b2b_g(v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
        b2b_g(v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
        b2b_g(v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
        b2b_g(v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
        b2b_g(v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
    }
    for (int i = 0; i < 8; i++) {
        h[i] ^= v[i] ^ v[i + 8];
    }
}

static void blake2b_hash(uint8_t *out, int outlen, const uint8_t *in, int inlen) {
    uint64_t h[8];
    uint8_t buf[128];
    for (int i = 0; i < 8; i++) {
        h[i] = B2B_IV[i];
    }
    h[0] ^= 0x01010000ULL ^ (uint64_t)outlen;

    int pos = 0;
    while (inlen - pos > 128) {
        b2b_compress(h, in + pos, (uint64_t)(pos + 128), 0);
        pos += 128;
    }
    memset(buf, 0, sizeof(buf));
    int rem = inlen - pos;
    if (rem > 0) {
        memcpy(buf, in + pos, (size_t)rem);
    }
    b2b_compress(h, buf, (uint64_t)inlen, 1);

    uint8_t full[64];
    for (int i = 0; i < 8; i++) {
        store64_le(full + i * 8, h[i]);
    }
    memcpy(out, full, (size_t)outlen);
}

static void blake2b_long_block(uint64_t out_words[ARGON2_QWORDS], const uint8_t *in, int inlen) {
    uint8_t tmp[128];
    uint8_t v[64];
    uint8_t next_v[64];
    uint8_t out_bytes[ARGON2_BLOCK_BYTES];

    store32_le(tmp, (uint32_t)ARGON2_BLOCK_BYTES);
    memcpy(tmp + 4, in, (size_t)inlen);
    blake2b_hash(v, 64, tmp, inlen + 4);
    memcpy(out_bytes, v, 32);

    for (int i = 1; i < 30; i++) {
        blake2b_hash(next_v, 64, v, 64);
        memcpy(v, next_v, 64);
        memcpy(out_bytes + i * 32, v, 32);
    }
    blake2b_hash(next_v, 64, v, 64);
    memcpy(out_bytes + 30 * 32, next_v, 64);

    for (int i = 0; i < ARGON2_QWORDS; i++) {
        out_words[i] = load64_le(out_bytes + i * 8);
    }
}

static inline uint64_t fblamka(uint64_t x, uint64_t y) {
    uint64_t m = (uint64_t)(uint32_t)x * (uint64_t)(uint32_t)y;
    return x + y + 2ULL * m;
}

static inline void gb_round(uint64_t *a, uint64_t *b, uint64_t *c, uint64_t *d) {
    *a = fblamka(*a, *b);
    *d = rotr64(*d ^ *a, 32);
    *c = fblamka(*c, *d);
    *b = rotr64(*b ^ *c, 24);
    *a = fblamka(*a, *b);
    *d = rotr64(*d ^ *a, 16);
    *c = fblamka(*c, *d);
    *b = rotr64(*b ^ *c, 63);
}

static inline void blake2_perm16(
    uint64_t *v0, uint64_t *v1, uint64_t *v2, uint64_t *v3,
    uint64_t *v4, uint64_t *v5, uint64_t *v6, uint64_t *v7,
    uint64_t *v8, uint64_t *v9, uint64_t *v10, uint64_t *v11,
    uint64_t *v12, uint64_t *v13, uint64_t *v14, uint64_t *v15
) {
    gb_round(v0, v4, v8, v12);
    gb_round(v1, v5, v9, v13);
    gb_round(v2, v6, v10, v14);
    gb_round(v3, v7, v11, v15);
    gb_round(v0, v5, v10, v15);
    gb_round(v1, v6, v11, v12);
    gb_round(v2, v7, v8, v13);
    gb_round(v3, v4, v9, v14);
}

static void argon2_compress(
    uint64_t *dst,
    const uint64_t *x,
    const uint64_t *y,
    int xor_old
) {
    uint64_t r[ARGON2_QWORDS];
    uint64_t z[ARGON2_QWORDS];
    for (int i = 0; i < ARGON2_QWORDS; i++) {
        r[i] = x[i] ^ y[i];
        z[i] = r[i];
    }
    for (int i = 0; i < 8; i++) {
        int b = i * 16;
        blake2_perm16(
            &z[b + 0], &z[b + 1], &z[b + 2], &z[b + 3],
            &z[b + 4], &z[b + 5], &z[b + 6], &z[b + 7],
            &z[b + 8], &z[b + 9], &z[b + 10], &z[b + 11],
            &z[b + 12], &z[b + 13], &z[b + 14], &z[b + 15]
        );
    }
    for (int i = 0; i < 8; i++) {
        int b = i * 2;
        blake2_perm16(
            &z[b + 0], &z[b + 1], &z[b + 16], &z[b + 17],
            &z[b + 32], &z[b + 33], &z[b + 48], &z[b + 49],
            &z[b + 64], &z[b + 65], &z[b + 80], &z[b + 81],
            &z[b + 96], &z[b + 97], &z[b + 112], &z[b + 113]
        );
    }
    if (xor_old) {
        for (int i = 0; i < ARGON2_QWORDS; i++) {
            dst[i] ^= z[i] ^ r[i];
        }
    } else {
        for (int i = 0; i < ARGON2_QWORDS; i++) {
            dst[i] = z[i] ^ r[i];
        }
    }
}

static void argon2_init_h0(uint8_t h0[64], uint32_t m_cost, uint32_t t_cost, uint32_t type) {
    static const char PASS[] = "argon2_zed_bench_pass";
    static const char SALT[] = "argon2_zed_salt!";
    uint8_t msg[128];
    int p = 0;
    store32_le(msg + p, 1U); p += 4;
    store32_le(msg + p, (uint32_t)ARGON2_TAG_LEN); p += 4;
    store32_le(msg + p, m_cost); p += 4;
    store32_le(msg + p, t_cost); p += 4;
    store32_le(msg + p, ARGON2_VERSION); p += 4;
    store32_le(msg + p, type); p += 4;
    store32_le(msg + p, 21U); p += 4;
    memcpy(msg + p, PASS, 21); p += 21;
    store32_le(msg + p, 16U); p += 4;
    memcpy(msg + p, SALT, 16); p += 16;
    store32_le(msg + p, 0U); p += 4;
    store32_le(msg + p, 0U); p += 4;
    blake2b_hash(h0, 64, msg, p);
}

static void argon2_run(
    uint64_t *mem,
    int m_cost,
    int t_cost,
    uint32_t type,
    uint8_t tag_out[ARGON2_TAG_LEN],
    uint64_t final_head[8],
    long long *compressions
) {
    uint8_t h0[64];
    uint8_t seed[72];
    argon2_init_h0(h0, (uint32_t)m_cost, (uint32_t)t_cost, type);
    memcpy(seed, h0, 64);

    store32_le(seed + 64, 0U);
    store32_le(seed + 68, 0U);
    blake2b_long_block(mem, seed, 72);

    store32_le(seed + 64, 1U);
    store32_le(seed + 68, 0U);
    blake2b_long_block(mem + ARGON2_QWORDS, seed, 72);

    uint64_t zero_blk[ARGON2_QWORDS];
    uint64_t in_blk[ARGON2_QWORDS];
    uint64_t tmp_blk[ARGON2_QWORDS];
    uint64_t addr_blk[ARGON2_QWORDS];
    memset(zero_blk, 0, sizeof(zero_blk));

    int seg_len = m_cost / ARGON2_SYNC_POINTS;
    for (int pass = 0; pass < t_cost; pass++) {
        for (int slice = 0; slice < ARGON2_SYNC_POINTS; slice++) {
            uint64_t addr_ctr = 0;
            int addr_idx = ARGON2_QWORDS;
            int start_idx = (pass == 0 && slice == 0) ? 2 : 0;
            for (int idx = start_idx; idx < seg_len; idx++) {
                int curr_off = slice * seg_len + idx;
                int prev_off = (curr_off == 0) ? (m_cost - 1) : (curr_off - 1);
                uint32_t j1 = 0;
                if (type == 0U) {
                    j1 = (uint32_t)(mem[prev_off * ARGON2_QWORDS] & 0xFFFFFFFFULL);
                } else {
                    if (addr_idx == ARGON2_QWORDS) {
                        addr_ctr += 1ULL;
                        memset(in_blk, 0, sizeof(in_blk));
                        in_blk[0] = (uint64_t)pass;
                        in_blk[1] = 0ULL;
                        in_blk[2] = (uint64_t)slice;
                        in_blk[3] = (uint64_t)m_cost;
                        in_blk[4] = (uint64_t)t_cost;
                        in_blk[5] = (uint64_t)type;
                        in_blk[6] = addr_ctr;
                        argon2_compress(tmp_blk, zero_blk, in_blk, 0);
                        argon2_compress(addr_blk, zero_blk, tmp_blk, 0);
                        *compressions += 2;
                        addr_idx = 0;
                    }
                    j1 = (uint32_t)(addr_blk[addr_idx] & 0xFFFFFFFFULL);
                    addr_idx += 1;
                }
                uint32_t ref_area = (pass == 0)
                    ? (uint32_t)(slice * seg_len + idx - 1)
                    : (uint32_t)(m_cost - seg_len + idx - 1);
                uint64_t x = ((uint64_t)j1 * (uint64_t)j1) >> 32;
                uint64_t y = ((uint64_t)ref_area * x) >> 32;
                uint32_t rel_pos = ref_area - 1U - (uint32_t)y;
                int start_pos = (pass == 0 || slice == 3) ? 0 : ((slice + 1) * seg_len);
                int ref_off = (start_pos + (int)rel_pos) % m_cost;

                argon2_compress(
                    mem + curr_off * ARGON2_QWORDS,
                    mem + prev_off * ARGON2_QWORDS,
                    mem + ref_off * ARGON2_QWORDS,
                    pass > 0
                );
                *compressions += 1;
            }
        }
    }

    const uint64_t *last_blk = mem + (m_cost - 1) * ARGON2_QWORDS;
    for (int i = 0; i < 8; i++) {
        final_head[i] = last_blk[i];
    }
    uint8_t final_in[4 + ARGON2_BLOCK_BYTES];
    store32_le(final_in, (uint32_t)ARGON2_TAG_LEN);
    for (int i = 0; i < ARGON2_QWORDS; i++) {
        store64_le(final_in + 4 + i * 8, last_blk[i]);
    }
    blake2b_hash(tag_out, ARGON2_TAG_LEN, final_in, 4 + ARGON2_BLOCK_BYTES);
}

static int run_blake2b_kats(void) {
    static const uint8_t EXP_EMPTY[8] = {0x78, 0x6a, 0x02, 0xf7, 0x42, 0x01, 0x59, 0x03};
    static const uint8_t EXP_ABC_512[8] = {0xba, 0x80, 0xa5, 0x3f, 0x98, 0x1c, 0x4d, 0x0d};
    static const uint8_t EXP_ABC_256[8] = {0xbd, 0xdd, 0x81, 0x3c, 0x63, 0x42, 0x39, 0x72};
    static const uint8_t ABC[3] = {'a', 'b', 'c'};
    uint8_t out64[64];
    uint8_t out32[32];

    blake2b_hash(out64, 64, ABC, 0);
    if (memcmp(out64, EXP_EMPTY, 8) != 0) return 0;
    blake2b_hash(out64, 64, ABC, 3);
    if (memcmp(out64, EXP_ABC_512, 8) != 0) return 0;
    blake2b_hash(out32, 32, ABC, 3);
    if (memcmp(out32, EXP_ABC_256, 8) != 0) return 0;
    return 1;
}

static uint64_t fnv64_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * 0x00000100000001b3ULL;
}

static uint64_t fnv64_u64(uint64_t h, uint64_t v) {
    for (int i = 0; i < 8; i++) {
        h = fnv64_byte(h, (uint8_t)((v >> (8 * i)) & 0xFFU));
    }
    return h;
}

static void print_hex(const uint8_t *buf, int len) {
    for (int i = 0; i < len; i++) {
        printf("%02x", (unsigned int)buf[i]);
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        char *end = NULL;
        long v = strtol(argv[1], &end, 10);
        if (end != argv[1] && *end == '\0' && v > 0 && v <= 10000) {
            scale = (int)v;
        }
    }
    int m_cost = 128 * scale;
    int t_cost = ARGON2_PASSES;
    int kat_pass = run_blake2b_kats();

    uint64_t *mem = (uint64_t *)calloc((size_t)m_cost * ARGON2_QWORDS, sizeof(uint64_t));
    if (!mem) return 1;

    uint8_t tag_d[ARGON2_TAG_LEN];
    uint8_t tag_i[ARGON2_TAG_LEN];
    uint64_t head_d[8];
    uint64_t head_i[8];
    long long compressions = 0;

    argon2_run(mem, m_cost, t_cost, 0U, tag_d, head_d, &compressions);
    argon2_run(mem, m_cost, t_cost, 1U, tag_i, head_i, &compressions);

    uint64_t fnv = 0xcbf29ce484222325ULL;
    for (int i = 0; i < ARGON2_TAG_LEN; i++) fnv = fnv64_byte(fnv, tag_d[i]);
    for (int i = 0; i < ARGON2_TAG_LEN; i++) fnv = fnv64_byte(fnv, tag_i[i]);
    for (int i = 0; i < 8; i++) fnv = fnv64_u64(fnv, head_d[i]);
    for (int i = 0; i < 8; i++) fnv = fnv64_u64(fnv, head_i[i]);

    printf("crypto_argon2_blake2b scale=%d blocks=%d passes=%d compressions=%lld kat_pass=%d\n",
           scale, m_cost, t_cost, compressions, kat_pass);
    printf("result argon2d=");
    print_hex(tag_d, ARGON2_TAG_LEN);
    printf(" argon2i=");
    print_hex(tag_i, ARGON2_TAG_LEN);
    printf(" fnv64=%016llx\n", (unsigned long long)fnv);

    free(mem);
    return kat_pass ? 0 : 1;
}
