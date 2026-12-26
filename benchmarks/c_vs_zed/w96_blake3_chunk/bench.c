#include <stdint.h>
#include <stdio.h>

enum {
    N_BLOCKS = 4096,
    BLOCK_LEN = 64,
    FLAG_CHUNK_START = 1,
    FLAG_CHUNK_END = 2,
    FLAG_ROOT = 8
};

static const uint32_t IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static inline void g_mix(
    uint32_t v[16],
    int a,
    int b,
    int c,
    int d,
    uint32_t mx,
    uint32_t my
) {
    v[a] = v[a] + v[b] + mx;
    v[d] = rotr32(v[d] ^ v[a], 16u);
    v[c] = v[c] + v[d];
    v[b] = rotr32(v[b] ^ v[c], 12u);
    v[a] = v[a] + v[b] + my;
    v[d] = rotr32(v[d] ^ v[a], 8u);
    v[c] = v[c] + v[d];
    v[b] = rotr32(v[b] ^ v[c], 7u);
}

static void b3_round(uint32_t v[16], const uint32_t m[16]) {
    g_mix(v, 0, 4, 8, 12, m[0], m[1]);
    g_mix(v, 1, 5, 9, 13, m[2], m[3]);
    g_mix(v, 2, 6, 10, 14, m[4], m[5]);
    g_mix(v, 3, 7, 11, 15, m[6], m[7]);
    g_mix(v, 0, 5, 10, 15, m[8], m[9]);
    g_mix(v, 1, 6, 11, 12, m[10], m[11]);
    g_mix(v, 2, 7, 8, 13, m[12], m[13]);
    g_mix(v, 3, 4, 9, 14, m[14], m[15]);
}

static void permute_msg(uint32_t m[16]) {
    uint32_t t[16];
    t[0] = m[2];
    t[1] = m[6];
    t[2] = m[3];
    t[3] = m[10];
    t[4] = m[7];
    t[5] = m[0];
    t[6] = m[4];
    t[7] = m[13];
    t[8] = m[1];
    t[9] = m[11];
    t[10] = m[12];
    t[11] = m[5];
    t[12] = m[9];
    t[13] = m[14];
    t[14] = m[15];
    t[15] = m[8];
    for (int i = 0; i < 16; ++i) {
        m[i] = t[i];
    }
}

static void b3_compress(
    uint32_t cv[8],
    const uint32_t block_words[16],
    uint64_t counter,
    uint32_t block_len,
    uint32_t flags
) {
    uint32_t v[16];
    uint32_t m[16];

    for (int i = 0; i < 8; ++i) {
        v[i] = cv[i];
    }
    v[8] = IV[0];
    v[9] = IV[1];
    v[10] = IV[2];
    v[11] = IV[3];
    v[12] = (uint32_t)(counter & 0xFFFFFFFFull);
    v[13] = (uint32_t)(counter >> 32);
    v[14] = block_len;
    v[15] = flags;

    for (int i = 0; i < 16; ++i) {
        m[i] = block_words[i];
    }

    b3_round(v, m);
    permute_msg(m);
    b3_round(v, m);
    permute_msg(m);
    b3_round(v, m);
    permute_msg(m);
    b3_round(v, m);
    permute_msg(m);
    b3_round(v, m);
    permute_msg(m);
    b3_round(v, m);
    permute_msg(m);
    b3_round(v, m);

    for (int i = 0; i < 8; ++i) {
        cv[i] = v[i] ^ v[i + 8];
    }
}

static uint32_t pack_word(uint32_t base_off) {
    uint32_t b0 = (base_off + 0u) % 251u;
    uint32_t b1 = (base_off + 1u) % 251u;
    uint32_t b2 = (base_off + 2u) % 251u;
    uint32_t b3 = (base_off + 3u) % 251u;
    return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
}

int main(void) {
    uint32_t cv[8];
    uint32_t m[16];

    for (int i = 0; i < 8; ++i) {
        cv[i] = IV[i];
    }

    for (uint32_t blk = 0u; blk < (uint32_t)N_BLOCKS; ++blk) {
        uint32_t blk_off = blk * (uint32_t)BLOCK_LEN;
        for (uint32_t w = 0u; w < 16u; ++w) {
            m[w] = pack_word(blk_off + w * 4u);
        }
        uint64_t counter = (uint64_t)(blk >> 4);
        uint32_t flags = 0u;
        if ((blk & 15u) == 0u) {
            flags |= (uint32_t)FLAG_CHUNK_START;
        }
        if ((blk & 15u) == 15u) {
            flags |= (uint32_t)FLAG_CHUNK_END;
        }
        if (blk == (uint32_t)(N_BLOCKS - 1)) {
            flags |= (uint32_t)FLAG_ROOT;
        }
        b3_compress(cv, m, counter, (uint32_t)BLOCK_LEN, flags);
    }

    printf(
        "w96_blake3_chunk blocks=%d cv=%08x %08x %08x %08x %08x %08x %08x %08x\n",
        N_BLOCKS,
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7]
    );
    return 0;
}
