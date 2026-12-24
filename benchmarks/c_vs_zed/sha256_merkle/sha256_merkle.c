/*
 * Deterministic FIPS 180-4 SHA-256 + Binary Merkle Tree + Inclusion-Proof Verifier
 * Benchmark (C99 Reference).
 *
 * Builds N binary Merkle trees of 256 leaves each (1x: N=1 -> 256 leaf blocks,
 * 8x: N=8 -> 2048 leaf blocks; exact O(N) scaling), where each leaf block is 256 bytes
 * (4 full 64-byte SHA-256 blocks + FIPS 180-4 padding block). Every internal node
 * hashes the 64-byte concatenation (left_digest || right_digest) with exact FIPS 180-4
 * padding. Verifies all N * 256 leaf inclusion proofs against their tree root, chains
 * tree roots into a final 256-bit Merkle root, and computes a 64-bit FNV-1a digest.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int LEAVES_PER_TREE = 256;
static const int TREE_HEIGHT = 8;
static const int LEAF_WORDS = 64;
static const uint32_t U32_MASK = 0xFFFFFFFFu;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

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

static inline uint32_t rotr32(uint32_t x, int n) {
    return ((x >> n) | (x << (32 - n))) & U32_MASK;
}

static inline uint32_t sha_ch(uint32_t x, uint32_t y, uint32_t z) {
    return ((x & y) ^ ((x ^ U32_MASK) & z)) & U32_MASK;
}

static inline uint32_t sha_maj(uint32_t x, uint32_t y, uint32_t z) {
    return ((x & y) ^ (x & z) ^ (y & z)) & U32_MASK;
}

static inline uint32_t sha_bsig0(uint32_t x) {
    return (rotr32(x, 2) ^ rotr32(x, 13) ^ rotr32(x, 22)) & U32_MASK;
}

static inline uint32_t sha_bsig1(uint32_t x) {
    return (rotr32(x, 6) ^ rotr32(x, 11) ^ rotr32(x, 25)) & U32_MASK;
}

static inline uint32_t sha_ssig0(uint32_t x) {
    return (rotr32(x, 7) ^ rotr32(x, 18) ^ (x >> 3)) & U32_MASK;
}

static inline uint32_t sha_ssig1(uint32_t x) {
    return (rotr32(x, 17) ^ rotr32(x, 19) ^ (x >> 10)) & U32_MASK;
}

static void sha256_compress(uint32_t st[8], const uint32_t blk[16], uint32_t w[64]) {
    for (int t = 0; t < 16; t++) {
        w[t] = blk[t] & U32_MASK;
    }
    for (int t = 16; t < 64; t++) {
        uint32_t s1 = sha_ssig1(w[t - 2]);
        uint32_t s0 = sha_ssig0(w[t - 15]);
        w[t] = (s1 + w[t - 7] + s0 + w[t - 16]) & U32_MASK;
    }

    uint32_t a = st[0];
    uint32_t b = st[1];
    uint32_t c = st[2];
    uint32_t d = st[3];
    uint32_t e = st[4];
    uint32_t f = st[5];
    uint32_t g = st[6];
    uint32_t h = st[7];

    for (int t = 0; t < 64; t++) {
        uint32_t t1 = (h + sha_bsig1(e) + sha_ch(e, f, g) + SHA256_K[t] + w[t]) & U32_MASK;
        uint32_t t2 = (sha_bsig0(a) + sha_maj(a, b, c)) & U32_MASK;
        h = g;
        g = f;
        f = e;
        e = (d + t1) & U32_MASK;
        d = c;
        c = b;
        b = a;
        a = (t1 + t2) & U32_MASK;
    }

    st[0] = (st[0] + a) & U32_MASK;
    st[1] = (st[1] + b) & U32_MASK;
    st[2] = (st[2] + c) & U32_MASK;
    st[3] = (st[3] + d) & U32_MASK;
    st[4] = (st[4] + e) & U32_MASK;
    st[5] = (st[5] + f) & U32_MASK;
    st[6] = (st[6] + g) & U32_MASK;
    st[7] = (st[7] + h) & U32_MASK;
}

static void sha256_init(uint32_t st[8]) {
    for (int i = 0; i < 8; i++) {
        st[i] = SHA256_IV[i];
    }
}

static void sha256_pad_block(uint32_t blk[16], uint32_t bit_len) {
    blk[0] = 0x80000000u;
    for (int i = 1; i < 15; i++) {
        blk[i] = 0u;
    }
    blk[15] = bit_len & U32_MASK;
}

static void sha256_pair(
    uint32_t out[8],
    const uint32_t left[8],
    const uint32_t right[8],
    uint32_t blk[16],
    uint32_t w[64]
) {
    sha256_init(out);
    for (int i = 0; i < 8; i++) {
        blk[i] = left[i];
        blk[8 + i] = right[i];
    }
    sha256_compress(out, blk, w);
    sha256_pad_block(blk, 512u);
    sha256_compress(out, blk, w);
}

static inline uint32_t leaf_word(int tree_idx, int leaf_idx, int word_idx) {
    uint32_t x = (uint32_t)(tree_idx * 16384 + leaf_idx * 64 + word_idx + 1);
    x = ((x * 2654435761u) ^ 0x9e3779b9u) & U32_MASK;
    x = (x ^ (x >> 13)) & U32_MASK;
    x = (x * 2246822519u) & U32_MASK;
    x = (x ^ (x >> 16)) & U32_MASK;
    return x;
}

static void hash_leaf(
    uint32_t out[8],
    int tree_idx,
    int leaf_idx,
    uint32_t blk[16],
    uint32_t w[64]
) {
    sha256_init(out);
    for (int b = 0; b < LEAF_WORDS; b += 16) {
        for (int i = 0; i < 16; i++) {
            blk[i] = leaf_word(tree_idx, leaf_idx, b + i);
        }
        sha256_compress(out, blk, w);
    }
    sha256_pad_block(blk, (uint32_t)(LEAF_WORDS * 32));
    sha256_compress(out, blk, w);
}

static inline uint64_t fnv64_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv64_u32(uint64_t h, uint32_t u) {
    h = fnv64_byte(h, u & 0xFFu);
    h = fnv64_byte(h, (u >> 8) & 0xFFu);
    h = fnv64_byte(h, (u >> 16) & 0xFFu);
    h = fnv64_byte(h, (u >> 24) & 0xFFu);
    return h;
}

static uint64_t fnv64_digest(uint64_t h, const uint32_t d[8]) {
    for (int i = 0; i < 8; i++) {
        h = fnv64_u32(h, d[i]);
    }
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        int next = acc * 10 + (s[i] - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return (acc > 0) ? acc : def_val;
}

static void format_digest_hex(const uint32_t d[8], char out[65]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 8; i++) {
        uint32_t v = d[i];
        for (int k = 0; k < 8; k++) {
            out[i * 8 + k] = HEX[(v >> ((7 - k) * 4)) & 15u];
        }
    }
    out[64] = '\0';
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    uint32_t *tree = (uint32_t *)calloc((size_t)(LEAVES_PER_TREE * 2 * 8), sizeof(uint32_t));
    if (!tree) {
        return 1;
    }

    uint32_t blk[16];
    uint32_t w[64];
    uint32_t cur[8];
    uint32_t next_d[8];
    uint32_t acc_root[8];
    for (int i = 0; i < 8; i++) {
        acc_root[i] = 0u;
    }

    int64_t verified_proofs = 0;
    uint64_t digest_fnv = FNV64_OFFSET;

    for (int t = 0; t < scale; t++) {
        for (int leaf = 0; leaf < LEAVES_PER_TREE; leaf++) {
            int node = LEAVES_PER_TREE + leaf;
            hash_leaf(&tree[node * 8], t, leaf, blk, w);
        }
        for (int node = LEAVES_PER_TREE - 1; node >= 1; node--) {
            sha256_pair(&tree[node * 8], &tree[(node * 2) * 8], &tree[(node * 2 + 1) * 8], blk, w);
        }

        const uint32_t *root = &tree[8];
        if (t == 0) {
            for (int i = 0; i < 8; i++) {
                acc_root[i] = root[i];
            }
        } else {
            sha256_pair(next_d, acc_root, root, blk, w);
            for (int i = 0; i < 8; i++) {
                acc_root[i] = next_d[i];
            }
        }
        digest_fnv = fnv64_digest(digest_fnv, root);

        for (int leaf = 0; leaf < LEAVES_PER_TREE; leaf++) {
            int node = LEAVES_PER_TREE + leaf;
            for (int i = 0; i < 8; i++) {
                cur[i] = tree[node * 8 + i];
            }
            int idx = node;
            for (int lvl = 0; lvl < TREE_HEIGHT; lvl++) {
                int sib = idx ^ 1;
                if ((idx & 1) == 0) {
                    sha256_pair(next_d, cur, &tree[sib * 8], blk, w);
                } else {
                    sha256_pair(next_d, &tree[sib * 8], cur, blk, w);
                }
                for (int i = 0; i < 8; i++) {
                    cur[i] = next_d[i];
                }
                idx >>= 1;
            }
            int ok = 1;
            for (int i = 0; i < 8; i++) {
                if (cur[i] != root[i]) {
                    ok = 0;
                }
            }
            if (ok) {
                verified_proofs++;
            }
            digest_fnv = fnv64_u32(digest_fnv, cur[0]);
        }
    }

    digest_fnv = fnv64_digest(digest_fnv, acc_root);
    char root_hex[65];
    format_digest_hex(acc_root, root_hex);

    printf("sha256_merkle scale=%d trees=%d leaves=%d height=%d\n",
           scale, scale, scale * LEAVES_PER_TREE, TREE_HEIGHT);
    printf("result root=%s verified_proofs=%lld fnv64=%016llx\n",
           root_hex,
           (long long)verified_proofs,
           (unsigned long long)digest_fnv);

    free(tree);
    return 0;
}
