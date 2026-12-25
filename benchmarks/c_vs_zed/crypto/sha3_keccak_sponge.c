/*
 * NIST FIPS 202 SHA3-256 + SHAKE256 Keccak-f[1600] Sponge Benchmark (Pure C99).
 *
 * Implements the full 24-round Keccak-f[1600] permutation (theta, rho, pi, chi,
 * iota), validates against NIST FIPS 202 SHA3-256 and SHAKE256 test vectors,
 * and absorbs 256 KB per round across 32 deterministic 8,192-byte messages
 * through both SHA3-256 (32-byte digest) and SHAKE256 (64-byte XOF),
 * accumulating XOR digests and a 64-bit FNV-1a checksum.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum {
    NUM_ROUNDS = 32,
    NUM_MSGS = 32,
    MSG_BYTES = 8192,
    ROUND_BYTES = NUM_MSGS * MSG_BYTES,
    RATE_BYTES = 136,
    RATE_LANES = 17,
    SHA3_OUT_BYTES = 32,
    SHAKE_OUT_BYTES = 64,
    DOMAIN_SHA3 = 0x06,
    DOMAIN_SHAKE = 0x1f
};

static const uint64_t KECCAK_RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL,
    0x8000000080008000ULL, 0x000000000000808bULL, 0x0000000080000001ULL,
    0x8000000080008081ULL, 0x8000000000008009ULL, 0x000000000000008aULL,
    0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL,
    0x8000000000008003ULL, 0x8000000000008002ULL, 0x8000000000000080ULL,
    0x000000000000800aULL, 0x800000008000000aULL, 0x8000000080008081ULL,
    0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
};

static const unsigned int KECCAK_PI[24] = {
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
    15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
};

static const unsigned int KECCAK_RHO[24] = {
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
    27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
};

static uint64_t rotl64(uint64_t x, unsigned int n) {
    return (x << n) | (x >> (64u - n));
}

static uint32_t le32(const uint8_t *b, size_t off) {
    return ((uint32_t)b[off]) |
           ((uint32_t)b[off + 1] << 8) |
           ((uint32_t)b[off + 2] << 16) |
           ((uint32_t)b[off + 3] << 24);
}

static uint64_t le64(const uint8_t *b, size_t off) {
    return ((uint64_t)le32(b, off)) |
           (((uint64_t)le32(b, off + 4)) << 32);
}

static void store_le32(uint8_t *b, size_t off, uint32_t v) {
    b[off] = (uint8_t)(v & 0xffu);
    b[off + 1] = (uint8_t)((v >> 8) & 0xffu);
    b[off + 2] = (uint8_t)((v >> 16) & 0xffu);
    b[off + 3] = (uint8_t)((v >> 24) & 0xffu);
}

static void store_le64(uint8_t *b, size_t off, uint64_t v) {
    store_le32(b, off, (uint32_t)(v & 0xffffffffULL));
    store_le32(b, off + 4, (uint32_t)(v >> 32));
}

static void keccak_f1600(uint64_t a[25]) {
    for (int ir = 0; ir < 24; ir++) {
        uint64_t c[5];
        for (int x = 0; x < 5; x++) {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        for (int x = 0; x < 5; x++) {
            uint64_t d = c[(x + 4) % 5] ^ rotl64(c[(x + 1) % 5], 1u);
            for (int y = 0; y < 25; y += 5) {
                a[y + x] ^= d;
            }
        }
        uint64_t cur = a[1];
        for (int t = 0; t < 24; t++) {
            unsigned int j = KECCAK_PI[t];
            uint64_t tmp = a[j];
            a[j] = rotl64(cur, KECCAK_RHO[t]);
            cur = tmp;
        }
        for (int y = 0; y < 25; y += 5) {
            uint64_t b0 = a[y];
            uint64_t b1 = a[y + 1];
            uint64_t b2 = a[y + 2];
            uint64_t b3 = a[y + 3];
            uint64_t b4 = a[y + 4];
            a[y] = b0 ^ ((~b1) & b2);
            a[y + 1] = b1 ^ ((~b2) & b3);
            a[y + 2] = b2 ^ ((~b3) & b4);
            a[y + 3] = b3 ^ ((~b4) & b0);
            a[y + 4] = b4 ^ ((~b0) & b1);
        }
        a[0] ^= KECCAK_RC[ir];
    }
}

static void keccak_sponge(const uint8_t *msg, size_t msg_len,
                          uint8_t domain_sep, uint8_t *out, size_t out_len) {
    uint64_t st[25];
    memset(st, 0, sizeof(st));

    size_t off = 0;
    while (off + RATE_BYTES <= msg_len) {
        for (int i = 0; i < RATE_LANES; i++) {
            st[i] ^= le64(msg, off + (size_t)i * 8u);
        }
        keccak_f1600(st);
        off += RATE_BYTES;
    }

    uint8_t pad[RATE_BYTES];
    memset(pad, 0, sizeof(pad));
    size_t rem = msg_len - off;
    for (size_t i = 0; i < rem; i++) {
        pad[i] = msg[off + i];
    }
    pad[rem] ^= domain_sep;
    pad[RATE_BYTES - 1] ^= 0x80u;
    for (int i = 0; i < RATE_LANES; i++) {
        st[i] ^= le64(pad, (size_t)i * 8u);
    }
    keccak_f1600(st);

    size_t out_off = 0;
    while (out_off < out_len) {
        size_t chunk = out_len - out_off;
        if (chunk > RATE_BYTES) {
            chunk = RATE_BYTES;
        }
        uint8_t blk[RATE_BYTES];
        for (int i = 0; i < RATE_LANES; i++) {
            store_le64(blk, (size_t)i * 8u, st[i]);
        }
        for (size_t i = 0; i < chunk; i++) {
            out[out_off + i] = blk[i];
        }
        out_off += chunk;
        if (out_off < out_len) {
            keccak_f1600(st);
        }
    }
}

static uint64_t fnv1a_bytes(uint64_t h, const uint8_t *b, size_t len) {
    for (size_t i = 0; i < len; i++) {
        h ^= (uint64_t)b[i];
        h *= 0x00000100000001b3ULL;
    }
    return h;
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') {
        return c - '0';
    }
    return c - 'a' + 10;
}

static int matches_hex(const uint8_t *buf, size_t len, const char *hex) {
    for (size_t i = 0; i < len; i++) {
        uint8_t want = (uint8_t)((hex_val(hex[i * 2]) << 4) | hex_val(hex[i * 2 + 1]));
        if (buf[i] != want) {
            return 0;
        }
    }
    return 1;
}

static int verify_fips202_vectors(void) {
    static const char *EXP_SHA3_EMPTY =
        "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a";
    static const char *EXP_SHA3_ABC =
        "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532";
    static const char *EXP_SHAKE_EMPTY =
        "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
        "d75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be";
    static const char *EXP_SHAKE_ABC =
        "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
        "d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4";

    const uint8_t abc[3] = {'a', 'b', 'c'};
    uint8_t d32[SHA3_OUT_BYTES];
    uint8_t d64[SHAKE_OUT_BYTES];

    keccak_sponge(abc, 0u, DOMAIN_SHA3, d32, SHA3_OUT_BYTES);
    if (!matches_hex(d32, SHA3_OUT_BYTES, EXP_SHA3_EMPTY)) {
        return 0;
    }
    keccak_sponge(abc, 3u, DOMAIN_SHA3, d32, SHA3_OUT_BYTES);
    if (!matches_hex(d32, SHA3_OUT_BYTES, EXP_SHA3_ABC)) {
        return 0;
    }
    keccak_sponge(abc, 0u, DOMAIN_SHAKE, d64, SHAKE_OUT_BYTES);
    if (!matches_hex(d64, SHAKE_OUT_BYTES, EXP_SHAKE_EMPTY)) {
        return 0;
    }
    keccak_sponge(abc, 3u, DOMAIN_SHAKE, d64, SHAKE_OUT_BYTES);
    if (!matches_hex(d64, SHAKE_OUT_BYTES, EXP_SHAKE_ABC)) {
        return 0;
    }
    return 1;
}

int main(void) {
    int fips_ok = verify_fips202_vectors();

    uint8_t msg[MSG_BYTES];
    uint8_t prev_digest[SHA3_OUT_BYTES];
    uint8_t xor_sha3[SHA3_OUT_BYTES];
    uint8_t xor_shake[SHAKE_OUT_BYTES];
    uint8_t sha3_out[SHA3_OUT_BYTES];
    uint8_t shake_out[SHAKE_OUT_BYTES];
    memset(prev_digest, 0, sizeof(prev_digest));
    memset(xor_sha3, 0, sizeof(xor_sha3));
    memset(xor_shake, 0, sizeof(xor_shake));

    uint64_t fnv = 0xcbf29ce484222325ULL;

    for (int round = 0; round < NUM_ROUNDS; round++) {
        for (int m = 0; m < NUM_MSGS; m++) {
            uint32_t seq = (uint32_t)(round * NUM_MSGS + m + 1);
            uint32_t s = 0x9e3779b9u ^ (seq * 2654435761u) ^ le32(prev_digest, 0);
            for (int w = 0; w < MSG_BYTES / 4; w++) {
                s = s * 1664525u + 1013904223u;
                store_le32(msg, (size_t)w * 4u, s);
            }

            keccak_sponge(msg, MSG_BYTES, DOMAIN_SHA3, sha3_out, SHA3_OUT_BYTES);
            keccak_sponge(msg, MSG_BYTES, DOMAIN_SHAKE, shake_out, SHAKE_OUT_BYTES);

            for (int i = 0; i < SHA3_OUT_BYTES; i++) {
                xor_sha3[i] = (uint8_t)(xor_sha3[i] ^ sha3_out[i]);
                prev_digest[i] = sha3_out[i];
            }
            for (int i = 0; i < SHAKE_OUT_BYTES; i++) {
                xor_shake[i] = (uint8_t)(xor_shake[i] ^ shake_out[i]);
            }
            fnv = fnv1a_bytes(fnv, sha3_out, SHA3_OUT_BYTES);
            fnv = fnv1a_bytes(fnv, shake_out, SHAKE_OUT_BYTES);
        }
    }

    int64_t total_bytes = (int64_t)NUM_ROUNDS * (int64_t)ROUND_BYTES;
    printf("sha3_keccak_sponge rounds=%d msgs=%d msg_bytes=%d round_bytes=%d "
           "total_bytes=%" PRId64 " fips_ok=%d sha3_xor=",
           NUM_ROUNDS, NUM_MSGS, MSG_BYTES, ROUND_BYTES, total_bytes, fips_ok);
    for (int i = 0; i < SHA3_OUT_BYTES; i++) {
        printf("%02x", (unsigned int)xor_sha3[i]);
    }
    printf(" shake_xor_head=");
    for (int i = 0; i < 16; i++) {
        printf("%02x", (unsigned int)xor_shake[i]);
    }
    printf(" fnv64=%016" PRIx64 "\n", fnv);

    return (fips_ok == 1) ? 0 : 1;
}
