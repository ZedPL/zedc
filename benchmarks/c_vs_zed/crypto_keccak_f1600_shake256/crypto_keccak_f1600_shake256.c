/*
 * FIPS 202 Keccak-f[1600] SHA3-256 / SHAKE256 Sponge Permutation +
 * 1024-Leaf Merkle Authentication Tree Benchmark (C99 Reference).
 *
 * Deterministic zero-external-input workload:
 *   - Startup NIST FIPS 202 Known-Answer Tests (SHA3-256 & SHAKE256 for "" and "abc")
 *   - Multi-epoch (`scale` epochs) 1024-leaf (depth-10) Merkle authentication tree:
 *       1) SHAKE256 expansion of 1024 x 192-byte multi-block leaf payloads +
 *          SHA3-256 domain-separated leaf hashing (197-byte multi-block absorb)
 *       2) Bottom-up 1023-node binary Merkle tree construction (SHA3-256)
 *       3) Full authentication path verification for all 1024 leaves (depth 10)
 *       4) 64 tampered-sibling proof rejection checks per epoch
 *       5) 256-byte SHAKE256 epoch transcript squeeze + 64-bit FNV-1a checksum folding
 *
 * Bit-exact C99 counterpart to `crypto_keccak_f1600_shake256.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    KECCAK_RATE = 136,
    DS_SHA3 = 0x06,
    DS_SHAKE = 0x1F,
    MERKLE_DEPTH = 10,
    NUM_LEAVES = 1024,
    TREE_NODES = 2048,
    LEAF_PAYLOAD_BYTES = 192,
    LEAF_RECORD_BYTES = 197,
    TAMPER_CHECKS = 64,
    TRANSCRIPT_BYTES = 256
};

static const uint32_t LCG_SEED0 = 1397244211u;
static const uint32_t LCG_A = 1664525u;
static const uint32_t LCG_C = 1013904223u;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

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

static const int KECCAK_PI[24] = {
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
    15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
};

static const int KECCAK_RHO[24] = {
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
    27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
};

static inline uint64_t rotl64(uint64_t x, int r) {
    return (x << r) | (x >> (64 - r));
}

static inline uint32_t load_le32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static inline void store_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xffu);
    p[1] = (uint8_t)((v >> 8) & 0xffu);
    p[2] = (uint8_t)((v >> 16) & 0xffu);
    p[3] = (uint8_t)((v >> 24) & 0xffu);
}

static inline uint64_t load_le64(const uint8_t *p) {
    return (uint64_t)p[0] | ((uint64_t)p[1] << 8) |
           ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24) |
           ((uint64_t)p[4] << 32) | ((uint64_t)p[5] << 40) |
           ((uint64_t)p[6] << 48) | ((uint64_t)p[7] << 56);
}

static inline void store_le64(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 8; i++) {
        p[i] = (uint8_t)((v >> (i * 8)) & 0xffu);
    }
}

static void keccak_f1600(uint64_t st[25], int64_t *perms) {
    uint64_t bc[5];
    for (int round = 0; round < 24; round++) {
        for (int i = 0; i < 5; i++) {
            bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
        }
        for (int i = 0; i < 5; i++) {
            uint64_t t = bc[(i + 4) % 5] ^ rotl64(bc[(i + 1) % 5], 1);
            for (int j = 0; j < 25; j += 5) {
                st[j + i] ^= t;
            }
        }
        uint64_t cur = st[1];
        for (int i = 0; i < 24; i++) {
            int j = KECCAK_PI[i];
            uint64_t tmp = st[j];
            st[j] = rotl64(cur, KECCAK_RHO[i]);
            cur = tmp;
        }
        for (int j = 0; j < 25; j += 5) {
            for (int i = 0; i < 5; i++) {
                bc[i] = st[j + i];
            }
            for (int i = 0; i < 5; i++) {
                st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
            }
        }
        st[0] ^= KECCAK_RC[round];
    }
    (*perms)++;
}

static void keccak_sponge(const uint8_t *in, size_t in_len, uint8_t ds,
                          uint8_t *out, size_t out_len, int64_t *perms) {
    uint64_t st[25];
    uint8_t block[KECCAK_RATE];
    memset(st, 0, sizeof(st));

    size_t off = 0;
    while (off + KECCAK_RATE <= in_len) {
        for (int i = 0; i < KECCAK_RATE / 8; i++) {
            st[i] ^= load_le64(in + off + (size_t)i * 8);
        }
        keccak_f1600(st, perms);
        off += KECCAK_RATE;
    }

    size_t rem = in_len - off;
    memset(block, 0, KECCAK_RATE);
    if (rem > 0) {
        memcpy(block, in + off, rem);
    }
    block[rem] ^= ds;
    block[KECCAK_RATE - 1] ^= 0x80u;
    for (int i = 0; i < KECCAK_RATE / 8; i++) {
        st[i] ^= load_le64(block + (size_t)i * 8);
    }
    keccak_f1600(st, perms);

    size_t out_off = 0;
    while (out_off < out_len) {
        size_t take = out_len - out_off;
        if (take > KECCAK_RATE) take = KECCAK_RATE;
        for (int i = 0; i < KECCAK_RATE / 8; i++) {
            store_le64(block + (size_t)i * 8, st[i]);
        }
        memcpy(out + out_off, block, take);
        out_off += take;
        if (out_off < out_len) {
            keccak_f1600(st, perms);
        }
    }
}

static inline uint64_t fnv64_bytes(uint64_t h, const uint8_t *buf, size_t n) {
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)buf[i];
        h *= FNV64_PRIME;
    }
    return h;
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return 0;
}

static int match_hex(const uint8_t *buf, size_t n, const char *hex) {
    for (size_t i = 0; i < n; i++) {
        uint8_t exp = (uint8_t)((hex_val(hex[2 * i]) << 4) | hex_val(hex[2 * i + 1]));
        if (buf[i] != exp) return 0;
    }
    return 1;
}

static int run_kats(uint64_t *fnv, int64_t *perms) {
    const uint8_t abc[3] = { 'a', 'b', 'c' };
    uint8_t out64[64];
    int pass = 0;

    keccak_sponge(abc, 0, DS_SHA3, out64, 32, perms);
    *fnv = fnv64_bytes(*fnv, out64, 32);
    if (match_hex(out64, 32, "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a")) {
        pass++;
    }

    keccak_sponge(abc, 3, DS_SHA3, out64, 32, perms);
    *fnv = fnv64_bytes(*fnv, out64, 32);
    if (match_hex(out64, 32, "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532")) {
        pass++;
    }

    keccak_sponge(abc, 0, DS_SHAKE, out64, 32, perms);
    *fnv = fnv64_bytes(*fnv, out64, 32);
    if (match_hex(out64, 32, "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f")) {
        pass++;
    }

    keccak_sponge(abc, 3, DS_SHAKE, out64, 64, perms);
    *fnv = fnv64_bytes(*fnv, out64, 64);
    if (match_hex(out64, 64,
                  "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
                  "d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4")) {
        pass++;
    }

    return pass;
}

static int verify_path(const uint8_t *tree, const uint8_t root[32], int leaf_idx,
                       int tamper_lvl, int tamper_byte, uint8_t tamper_mask,
                       int64_t *perms) {
    uint8_t cur[32];
    uint8_t node_in[65];
    int idx = NUM_LEAVES + leaf_idx;
    memcpy(cur, tree + (size_t)idx * 32, 32);

    for (int lvl = 0; lvl < MERKLE_DEPTH; lvl++) {
        int sib = idx ^ 1;
        node_in[0] = 0x01u;
        if ((idx & 1) == 0) {
            memcpy(node_in + 1, cur, 32);
            memcpy(node_in + 33, tree + (size_t)sib * 32, 32);
            if (lvl == tamper_lvl) {
                node_in[33 + tamper_byte] ^= tamper_mask;
            }
        } else {
            memcpy(node_in + 1, tree + (size_t)sib * 32, 32);
            memcpy(node_in + 33, cur, 32);
            if (lvl == tamper_lvl) {
                node_in[1 + tamper_byte] ^= tamper_mask;
            }
        }
        keccak_sponge(node_in, 65, DS_SHA3, cur, 32, perms);
        idx >>= 1;
    }
    return memcmp(cur, root, 32) == 0;
}

static void print_hex8(const uint8_t *buf) {
    for (int i = 0; i < 8; i++) {
        printf("%02x", (unsigned)buf[i]);
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) scale = (int)v;
    }
    int epochs = scale;

    uint8_t *tree = (uint8_t *)calloc((size_t)TREE_NODES * 32, 1);
    if (!tree) return 1;

    uint8_t prev_root[32];
    uint8_t seed_msg[40];
    uint8_t leaf_rec[LEAF_RECORD_BYTES];
    uint8_t node_in[65];
    uint8_t tr_in[128];
    uint8_t transcript[TRANSCRIPT_BYTES];
    memset(prev_root, 0, sizeof(prev_root));
    memset(transcript, 0, sizeof(transcript));

    uint64_t fnv = FNV64_OFFSET;
    int64_t total_perms = 0;
    int64_t verified_proofs = 0;
    int64_t rejected_tampers = 0;

    int kat_pass = run_kats(&fnv, &total_perms);
    uint32_t seed = LCG_SEED0;

    for (int ep = 0; ep < epochs; ep++) {
        /* Stage 1: SHAKE256 leaf expansion + SHA3-256 leaf hashing */
        for (int i = 0; i < NUM_LEAVES; i++) {
            seed = seed * LCG_A + LCG_C;
            store_le32(seed_msg, (uint32_t)ep);
            store_le32(seed_msg + 4, (uint32_t)i);
            for (int k = 0; k < 32; k++) {
                uint8_t sb = (uint8_t)((seed >> ((k & 3) * 8)) & 0xffu);
                seed_msg[8 + k] = (uint8_t)(prev_root[k] ^ sb ^ (uint8_t)((k * 17 + i) & 0xff));
            }
            leaf_rec[0] = 0x00u;
            store_le32(leaf_rec + 1, (uint32_t)i);
            keccak_sponge(seed_msg, 40, DS_SHAKE, leaf_rec + 5, LEAF_PAYLOAD_BYTES, &total_perms);
            keccak_sponge(leaf_rec, LEAF_RECORD_BYTES, DS_SHA3,
                          tree + (size_t)(NUM_LEAVES + i) * 32, 32, &total_perms);
        }

        /* Stage 2: Bottom-up 1024-leaf Merkle tree construction */
        for (int node = NUM_LEAVES - 1; node >= 1; node--) {
            node_in[0] = 0x01u;
            memcpy(node_in + 1, tree + (size_t)(2 * node) * 32, 32);
            memcpy(node_in + 33, tree + (size_t)(2 * node + 1) * 32, 32);
            keccak_sponge(node_in, 65, DS_SHA3, tree + (size_t)node * 32, 32, &total_perms);
        }
        memcpy(prev_root, tree + 32, 32);

        /* Stage 3: Verify all 1024 Merkle authentication paths */
        for (int i = 0; i < NUM_LEAVES; i++) {
            if (verify_path(tree, prev_root, i, -1, 0, 0, &total_perms)) {
                verified_proofs++;
            }
        }

        /* Stage 4: Verify 64 tampered paths are rejected */
        for (int t = 0; t < TAMPER_CHECKS; t++) {
            int li = (t * 17 + ep * 13) & (NUM_LEAVES - 1);
            int tlvl = t % MERKLE_DEPTH;
            int tbyte = (t * 5) & 31;
            uint8_t tmask = (uint8_t)(1u << (t & 7));
            if (!verify_path(tree, prev_root, li, tlvl, tbyte, tmask, &total_perms)) {
                rejected_tampers++;
            }
        }

        /* Stage 5: SHAKE256 epoch transcript squeeze + FNV-1a folding */
        memcpy(tr_in, prev_root, 32);
        memcpy(tr_in + 32, tree + (size_t)NUM_LEAVES * 32, 32);
        memcpy(tr_in + 64, tree + (size_t)(NUM_LEAVES + 512) * 32, 32);
        memcpy(tr_in + 96, tree + (size_t)(NUM_LEAVES + 1023) * 32, 32);
        keccak_sponge(tr_in, 128, DS_SHAKE, transcript, TRANSCRIPT_BYTES, &total_perms);

        fnv = fnv64_bytes(fnv, prev_root, 32);
        fnv = fnv64_bytes(fnv, transcript, TRANSCRIPT_BYTES);
        seed ^= load_le32(prev_root) ^ load_le32(transcript + TRANSCRIPT_BYTES - 4);
    }

    printf("crypto_keccak_f1600_shake256 scale=%d epochs=%d leaves=%d depth=%d perms=%lld\n",
           scale, epochs, NUM_LEAVES, MERKLE_DEPTH, (long long)total_perms);
    printf("stats kat_pass=%d/4 verified_proofs=%lld/%lld rejected_tampers=%lld/%lld\n",
           kat_pass, (long long)verified_proofs, (long long)epochs * NUM_LEAVES,
           (long long)rejected_tampers, (long long)epochs * TAMPER_CHECKS);
    printf("result root_head=");
    print_hex8(prev_root);
    printf(" shake_head=");
    print_hex8(transcript);
    printf(" fnv64=%016llx\n", (unsigned long long)fnv);

    free(tree);
    return 0;
}
