#include <stdint.h>
#include <stdio.h>

enum {
    N_MSGS = 131072,
    MIN_LEN = 8,
    LEN_SPAN = 57,
    POOL_MASK = 4095,
    POOL_LEN = 4160,
    LCG_SEED0 = 0x12345678,
    LCG_A = 1664525,
    LCG_C = 1013904223
};

static const uint64_t SIP_IV0 = 0x736f6d6570736575ULL;
static const uint64_t SIP_IV1 = 0x646f72616e646f6dULL;
static const uint64_t SIP_IV2 = 0x6c7967656e657261ULL;
static const uint64_t SIP_IV3 = 0x7465646279746573ULL;

static const uint64_t SIP_K0 = 0x0706050403020100ULL;
static const uint64_t SIP_K1 = 0x0f0e0d0c0b0a0908ULL;

static inline uint64_t rotl64(uint64_t x, unsigned int b) {
    return (x << b) | (x >> (64u - b));
}

#define SIPROUND(v0, v1, v2, v3)             \
    do {                                     \
        (v0) += (v1);                        \
        (v1) = rotl64((v1), 13u);            \
        (v1) ^= (v0);                        \
        (v0) = rotl64((v0), 32u);            \
        (v2) += (v3);                        \
        (v3) = rotl64((v3), 16u);            \
        (v3) ^= (v2);                        \
        (v0) += (v3);                        \
        (v3) = rotl64((v3), 21u);            \
        (v3) ^= (v0);                        \
        (v2) += (v1);                        \
        (v1) = rotl64((v1), 17u);            \
        (v1) ^= (v2);                        \
        (v2) = rotl64((v2), 32u);            \
    } while (0)

static inline uint64_t load_le64(const uint8_t *p) {
    return ((uint64_t)p[0])
        | ((uint64_t)p[1] << 8)
        | ((uint64_t)p[2] << 16)
        | ((uint64_t)p[3] << 24)
        | ((uint64_t)p[4] << 32)
        | ((uint64_t)p[5] << 40)
        | ((uint64_t)p[6] << 48)
        | ((uint64_t)p[7] << 56);
}

static uint64_t siphash24(const uint8_t *data, size_t len, uint64_t k0, uint64_t k1) {
    uint64_t v0 = SIP_IV0 ^ k0;
    uint64_t v1 = SIP_IV1 ^ k1;
    uint64_t v2 = SIP_IV2 ^ k0;
    uint64_t v3 = SIP_IV3 ^ k1;

    size_t full_words = len >> 3;
    for (size_t w = 0; w < full_words; ++w) {
        uint64_t m = load_le64(data + w * 8u);
        v3 ^= m;
        SIPROUND(v0, v1, v2, v3);
        SIPROUND(v0, v1, v2, v3);
        v0 ^= m;
    }

    uint64_t b = ((uint64_t)(len & 0xffu)) << 56;
    const uint8_t *tail = data + full_words * 8u;
    size_t rem = len & 7u;
    for (size_t r = 0; r < rem; ++r) {
        b |= ((uint64_t)tail[r]) << (r * 8u);
    }

    v3 ^= b;
    SIPROUND(v0, v1, v2, v3);
    SIPROUND(v0, v1, v2, v3);
    v0 ^= b;

    v2 ^= 0xffULL;
    SIPROUND(v0, v1, v2, v3);
    SIPROUND(v0, v1, v2, v3);
    SIPROUND(v0, v1, v2, v3);
    SIPROUND(v0, v1, v2, v3);

    return v0 ^ v1 ^ v2 ^ v3;
}

int main(void) {
    uint8_t pool[POOL_LEN];
    uint32_t seed = (uint32_t)LCG_SEED0;
    for (int i = 0; i < POOL_LEN; ++i) {
        seed = seed * (uint32_t)LCG_A + (uint32_t)LCG_C;
        pool[i] = (uint8_t)((seed >> 16) & 0xffu);
    }

    uint64_t xor_digest = 0ULL;
    uint64_t total_bytes = 0ULL;
    for (int i = 0; i < N_MSGS; ++i) {
        size_t len = (size_t)(MIN_LEN + (i % LEN_SPAN));
        size_t off = (size_t)((i * 37) & POOL_MASK);
        xor_digest ^= siphash24(pool + off, len, SIP_K0, SIP_K1);
        total_bytes += (uint64_t)len;
    }

    printf(
        "w97_siphash24_batch msgs=%d bytes=%llu xor_digest=%016llx\n",
        N_MSGS,
        (unsigned long long)total_bytes,
        (unsigned long long)xor_digest
    );
    return 0;
}
