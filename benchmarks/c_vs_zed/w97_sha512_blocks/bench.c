#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

enum {
    N_BLOCKS = 2048,
    DATA_BLOCKS = 2047,
    BLOCK_LEN = 128,
    WORDS_PER_BLOCK = 16,
    ROUNDS = 80
};

static const uint64_t SHA512_IV[8] = {
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL,
    0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
    0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL,
    0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};

static const uint64_t SHA512_K[ROUNDS] = {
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

static inline uint64_t rotr64(uint64_t x, unsigned n) {
    return (x >> n) | (x << (64u - n));
}

static void sha512_compress(uint64_t h[8], const uint64_t block_words[WORDS_PER_BLOCK]) {
    uint64_t w[ROUNDS];
    for (int i = 0; i < WORDS_PER_BLOCK; ++i) {
        w[i] = block_words[i];
    }
    for (int t = WORDS_PER_BLOCK; t < ROUNDS; ++t) {
        uint64_t x0 = w[t - 15];
        uint64_t s0 = rotr64(x0, 1u) ^ rotr64(x0, 8u) ^ (x0 >> 7);
        uint64_t x1 = w[t - 2];
        uint64_t s1 = rotr64(x1, 19u) ^ rotr64(x1, 61u) ^ (x1 >> 6);
        w[t] = w[t - 16] + s0 + w[t - 7] + s1;
    }

    uint64_t a = h[0];
    uint64_t b = h[1];
    uint64_t c = h[2];
    uint64_t d = h[3];
    uint64_t e = h[4];
    uint64_t f = h[5];
    uint64_t g = h[6];
    uint64_t hh = h[7];

    for (int t = 0; t < ROUNDS; ++t) {
        uint64_t s1 = rotr64(e, 14u) ^ rotr64(e, 18u) ^ rotr64(e, 41u);
        uint64_t ch = (e & f) ^ ((~e) & g);
        uint64_t t1 = hh + s1 + ch + SHA512_K[t] + w[t];
        uint64_t s0 = rotr64(a, 28u) ^ rotr64(a, 34u) ^ rotr64(a, 39u);
        uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint64_t t2 = s0 + maj;

        hh = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }

    h[0] += a;
    h[1] += b;
    h[2] += c;
    h[3] += d;
    h[4] += e;
    h[5] += f;
    h[6] += g;
    h[7] += hh;
}

static inline uint64_t pack_be64(uint32_t base_off) {
    uint64_t b0 = (uint64_t)((base_off + 0u) % 251u);
    uint64_t b1 = (uint64_t)((base_off + 1u) % 251u);
    uint64_t b2 = (uint64_t)((base_off + 2u) % 251u);
    uint64_t b3 = (uint64_t)((base_off + 3u) % 251u);
    uint64_t b4 = (uint64_t)((base_off + 4u) % 251u);
    uint64_t b5 = (uint64_t)((base_off + 5u) % 251u);
    uint64_t b6 = (uint64_t)((base_off + 6u) % 251u);
    uint64_t b7 = (uint64_t)((base_off + 7u) % 251u);
    return (b0 << 56) | (b1 << 48) | (b2 << 40) | (b3 << 32)
         | (b4 << 24) | (b5 << 16) | (b6 << 8)  | b7;
}

int main(void) {
    uint64_t h[8];
    uint64_t block[WORDS_PER_BLOCK];

    for (int i = 0; i < 8; ++i) {
        h[i] = SHA512_IV[i];
    }

    for (uint32_t blk = 0u; blk < (uint32_t)DATA_BLOCKS; ++blk) {
        uint32_t blk_off = blk * (uint32_t)BLOCK_LEN;
        for (uint32_t w = 0u; w < (uint32_t)WORDS_PER_BLOCK; ++w) {
            block[w] = pack_be64(blk_off + w * 8u);
        }
        sha512_compress(h, block);
    }

    block[0] = 0x8000000000000000ULL;
    for (int w = 1; w < WORDS_PER_BLOCK - 1; ++w) {
        block[w] = 0ULL;
    }
    block[WORDS_PER_BLOCK - 1] = (uint64_t)DATA_BLOCKS * (uint64_t)BLOCK_LEN * 8ULL;
    sha512_compress(h, block);

    printf(
        "w97_sha512_blocks blocks=%d digest=%016" PRIx64 "%016" PRIx64 "%016" PRIx64 "%016" PRIx64
        "%016" PRIx64 "%016" PRIx64 "%016" PRIx64 "%016" PRIx64 "\n",
        N_BLOCKS,
        h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]
    );
    return 0;
}
