/*
 * Multi-buffer FIPS 180-4 SHA-256 (`sha256sum`) with Full Merkle Digest Aggregation
 * over Varied Block Lengths (C99 Reference).
 *
 * Bit-exact counterpart to `coreutils_sha256sum_multi.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FILES_PER_SCALE 256
#define BATCH_LANES 4
#define PROOFS_PER_SCALE 8
#define TAMPERS_PER_SCALE 2
#define LCG_MUL 1664525u
#define LCG_INC 1013904223u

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

/* FIPS 180-4 KAT expected digests */
static const uint32_t KAT_EMPTY[8] = {
    0xe3b0c442u, 0x98fc1c14u, 0x9afbf4c8u, 0x996fb924u,
    0x27ae41e4u, 0x649b934cu, 0xa495991bu, 0x7852b855u
};

static const uint32_t KAT_ABC[8] = {
    0xba7816bfu, 0x8f01cfeau, 0x414140deu, 0x5dae2223u,
    0xb00361a3u, 0x96177a9cu, 0xb410ff61u, 0xf20015adu
};

static const uint32_t KAT_56[8] = {
    0x248d6a61u, 0xd20638b8u, 0xe5c02693u, 0x0c3e6039u,
    0xa33ce459u, 0x64ff2167u, 0xf6ecedd4u, 0x19db06c1u
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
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

static void sha256_compress(uint32_t state[8], const uint32_t block[16]) {
    uint32_t w[64];
    for (int t = 0; t < 16; t++) {
        w[t] = block[t];
    }
    for (int t = 16; t < 64; t++) {
        uint32_t x0 = w[t - 15];
        uint32_t x1 = w[t - 2];
        uint32_t s0 = rotr32(x0, 7) ^ rotr32(x0, 18) ^ (x0 >> 3);
        uint32_t s1 = rotr32(x1, 17) ^ rotr32(x1, 19) ^ (x1 >> 10);
        w[t] = w[t - 16] + s0 + w[t - 7] + s1;
    }

    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];

    for (int t = 0; t < 64; t++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[t] + w[t];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;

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

static void sha256_bytes(const uint8_t *msg, int len, uint32_t out[8]) {
    memcpy(out, SHA256_IV, 8 * sizeof(uint32_t));
    int total_blocks = (len + 72) / 64;
    uint32_t blk[16];
    for (int bi = 0; bi < total_blocks; bi++) {
        int base = bi * 64;
        for (int wi = 0; wi < 16; wi++) {
            uint32_t word = 0;
            for (int k = 0; k < 4; k++) {
                int pos = base + wi * 4 + k;
                uint32_t bv = 0;
                if (pos < len) {
                    bv = (uint32_t)msg[pos];
                } else if (pos == len) {
                    bv = 0x80u;
                }
                word = (word << 8) | bv;
            }
            blk[wi] = word;
        }
        if (bi == total_blocks - 1) {
            uint64_t bit_len = (uint64_t)len * 8ULL;
            blk[14] = (uint32_t)(bit_len >> 32);
            blk[15] = (uint32_t)(bit_len & 0xffffffffULL);
        }
        sha256_compress(out, blk);
    }
}

static int digest_eq(const uint32_t a[8], const uint32_t b[8]) {
    for (int i = 0; i < 8; i++) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static int run_kats(void) {
    uint32_t d[8];
    int ok = 0;

    sha256_bytes((const uint8_t *)"", 0, d);
    if (digest_eq(d, KAT_EMPTY)) {
        ok++;
    }

    sha256_bytes((const uint8_t *)"abc", 3, d);
    if (digest_eq(d, KAT_ABC)) {
        ok++;
    }

    const char *m56 = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    sha256_bytes((const uint8_t *)m56, 56, d);
    if (digest_eq(d, KAT_56)) {
        ok++;
    }

    return ok;
}

static int file_length_for(int fid) {
    int r = fid % 16;
    if (r == 0) {
        return 0;
    } else if (r == 1) {
        return 55;
    } else if (r == 2) {
        return 56;
    } else if (r == 3) {
        return 64;
    }
    int blocks_part = ((fid * 197 + 37) % 128) * 64;
    int tail_part = (fid * 53 + 11) % 64;
    return 128 + blocks_part + tail_part;
}

static uint32_t file_seed_for(int fid) {
    return (uint32_t)(fid + 1) * 2654435761u + 0x9e3779b9u;
}

static uint32_t fill_prng_block(uint32_t seed, int file_len, int bi, int total_blocks,
                                uint32_t blk[16]) {
    int base = bi * 64;
    uint32_t s = seed;
    if (base + 64 <= file_len) {
        for (int wi = 0; wi < 16; wi++) {
            s = lcg_next(s);
            blk[wi] = s;
        }
        return s;
    }

    for (int wi = 0; wi < 16; wi++) {
        int wpos = base + wi * 4;
        if (wpos + 4 <= file_len) {
            s = lcg_next(s);
            blk[wi] = s;
        } else if (wpos < file_len) {
            s = lcg_next(s);
            uint32_t word = 0;
            for (int k = 0; k < 4; k++) {
                int pos = wpos + k;
                uint32_t bv = 0;
                if (pos < file_len) {
                    bv = (s >> (24 - k * 8)) & 0xffu;
                } else if (pos == file_len) {
                    bv = 0x80u;
                }
                word = (word << 8) | bv;
            }
            blk[wi] = word;
        } else if (wpos == file_len) {
            blk[wi] = 0x80000000u;
        } else {
            blk[wi] = 0u;
        }
    }

    if (bi == total_blocks - 1) {
        uint64_t bit_len = (uint64_t)file_len * 8ULL;
        blk[14] = (uint32_t)(bit_len >> 32);
        blk[15] = (uint32_t)(bit_len & 0xffffffffULL);
    }
    return s;
}

static int64_t hash_single_file(int fid, uint32_t out[8]) {
    int flen = file_length_for(fid);
    int total_blocks = (flen + 72) / 64;
    uint32_t s = file_seed_for(fid);
    uint32_t blk[16];
    memcpy(out, SHA256_IV, 8 * sizeof(uint32_t));
    for (int bi = 0; bi < total_blocks; bi++) {
        s = fill_prng_block(s, flen, bi, total_blocks, blk);
        sha256_compress(out, blk);
    }
    return (int64_t)total_blocks;
}

static void hash_merkle_pair(const uint32_t left[8], const uint32_t right[8], uint32_t out[8]) {
    uint32_t blk[16];
    memcpy(out, SHA256_IV, 8 * sizeof(uint32_t));
    for (int i = 0; i < 8; i++) {
        blk[i] = left[i];
        blk[8 + i] = right[i];
    }
    sha256_compress(out, blk);
    memset(blk, 0, sizeof(blk));
    blk[0] = 0x80000000u;
    blk[15] = 512u;
    sha256_compress(out, blk);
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
    int n_files = scale * FILES_PER_SCALE;
    int n_batches = n_files / BATCH_LANES;

    int kat_ok = run_kats();

    /* Allocate leaf digests and Merkle level buffers */
    uint32_t *leaf_digests = (uint32_t *)malloc((size_t)n_files * 8 * sizeof(uint32_t));
    if (!leaf_digests) {
        return 1;
    }

    int64_t total_bytes = 0;
    int64_t total_blocks = 0;
    int64_t single_matches = 0;
    int64_t single_checks = 0;

    /* 4-way multi-buffer SHA-256 batch hashing */
    for (int b = 0; b < n_batches; b++) {
        int flen[BATCH_LANES];
        int tblocks[BATCH_LANES];
        uint32_t seeds[BATCH_LANES];
        uint32_t states[BATCH_LANES][8];
        int max_blocks = 0;

        for (int lane = 0; lane < BATCH_LANES; lane++) {
            int fid = b * BATCH_LANES + lane;
            flen[lane] = file_length_for(fid);
            tblocks[lane] = (flen[lane] + 72) / 64;
            seeds[lane] = file_seed_for(fid);
            memcpy(states[lane], SHA256_IV, 8 * sizeof(uint32_t));
            total_bytes += flen[lane];
            total_blocks += tblocks[lane];
            if (tblocks[lane] > max_blocks) {
                max_blocks = tblocks[lane];
            }
        }

        uint32_t blk[16];
        for (int bi = 0; bi < max_blocks; bi++) {
            for (int lane = 0; lane < BATCH_LANES; lane++) {
                if (bi < tblocks[lane]) {
                    seeds[lane] = fill_prng_block(seeds[lane], flen[lane], bi, tblocks[lane], blk);
                    sha256_compress(states[lane], blk);
                }
            }
        }

        for (int lane = 0; lane < BATCH_LANES; lane++) {
            int fid = b * BATCH_LANES + lane;
            memcpy(&leaf_digests[(size_t)fid * 8], states[lane], 8 * sizeof(uint32_t));
        }

        /* Cross-check lane 0 every 4th batch against single-buffer path */
        if ((b % 4) == 0) {
            uint32_t ref[8];
            int fid = b * BATCH_LANES;
            total_blocks += hash_single_file(fid, ref);
            single_checks++;
            if (digest_eq(ref, states[0])) {
                single_matches++;
            }
        }
    }

    /* Full Merkle tree aggregation storing all levels for inclusion proofs */
    int level_offsets[32];
    int level_counts[32];
    int n_levels = 0;
    int total_tree_nodes = 0;
    {
        int cnt = n_files;
        while (1) {
            level_offsets[n_levels] = total_tree_nodes;
            level_counts[n_levels] = cnt;
            total_tree_nodes += cnt;
            n_levels++;
            if (cnt == 1) {
                break;
            }
            cnt = (cnt + 1) / 2;
        }
    }

    uint32_t *tree = (uint32_t *)malloc((size_t)total_tree_nodes * 8 * sizeof(uint32_t));
    if (!tree) {
        free(leaf_digests);
        return 1;
    }
    memcpy(tree, leaf_digests, (size_t)n_files * 8 * sizeof(uint32_t));

    int64_t merkle_nodes = 0;
    for (int lv = 0; lv < n_levels - 1; lv++) {
        int src_off = level_offsets[lv];
        int src_cnt = level_counts[lv];
        int dst_off = level_offsets[lv + 1];
        int dst_cnt = level_counts[lv + 1];
        for (int i = 0; i < dst_cnt; i++) {
            int li = i * 2;
            int ri = (li + 1 < src_cnt) ? (li + 1) : li;
            hash_merkle_pair(&tree[(size_t)(src_off + li) * 8],
                             &tree[(size_t)(src_off + ri) * 8],
                             &tree[(size_t)(dst_off + i) * 8]);
            merkle_nodes++;
            total_blocks += 2;
        }
    }

    uint32_t root[8];
    memcpy(root, &tree[(size_t)level_offsets[n_levels - 1] * 8], 8 * sizeof(uint32_t));

    /* Inclusion proof verification */
    int n_proofs = scale * PROOFS_PER_SCALE;
    int64_t proofs_ok = 0;
    for (int k = 0; k < n_proofs; k++) {
        int qidx = 0;
        if (k == 0) {
            qidx = 0;
        } else if (k == 1) {
            qidx = n_files - 1;
        } else if (k == 2) {
            qidx = n_files / 2;
        } else {
            qidx = (k * 37 + 13) % n_files;
        }
        uint32_t cur[8];
        memcpy(cur, &leaf_digests[(size_t)qidx * 8], 8 * sizeof(uint32_t));
        int idx = qidx;
        for (int lv = 0; lv < n_levels - 1; lv++) {
            int cnt = level_counts[lv];
            int off = level_offsets[lv];
            int is_right = idx & 1;
            int sib = is_right ? (idx - 1) : ((idx + 1 < cnt) ? (idx + 1) : idx);
            uint32_t next[8];
            if (is_right) {
                hash_merkle_pair(&tree[(size_t)(off + sib) * 8], cur, next);
            } else {
                hash_merkle_pair(cur, &tree[(size_t)(off + sib) * 8], next);
            }
            memcpy(cur, next, 8 * sizeof(uint32_t));
            total_blocks += 2;
            idx >>= 1;
        }
        if (digest_eq(cur, root)) {
            proofs_ok++;
        }
    }

    /* Negative tamper checks */
    int n_tampers = scale * TAMPERS_PER_SCALE;
    int64_t tamper_rejected = 0;
    for (int k = 0; k < n_tampers; k++) {
        int qidx = (k * 29 + 5) % n_files;
        uint32_t cur[8];
        memcpy(cur, &leaf_digests[(size_t)qidx * 8], 8 * sizeof(uint32_t));
        cur[k % 8] ^= 1u;
        int idx = qidx;
        for (int lv = 0; lv < n_levels - 1; lv++) {
            int cnt = level_counts[lv];
            int off = level_offsets[lv];
            int is_right = idx & 1;
            int sib = is_right ? (idx - 1) : ((idx + 1 < cnt) ? (idx + 1) : idx);
            uint32_t next[8];
            if (is_right) {
                hash_merkle_pair(&tree[(size_t)(off + sib) * 8], cur, next);
            } else {
                hash_merkle_pair(cur, &tree[(size_t)(off + sib) * 8], next);
            }
            memcpy(cur, next, 8 * sizeof(uint32_t));
            total_blocks += 2;
            idx >>= 1;
        }
        if (!digest_eq(cur, root)) {
            tamper_rejected++;
        }
    }

    /* Deterministic 64-bit FNV-1a checksum over root, leaf digests, and metrics */
    uint64_t checksum = 14695981039346656037ULL;
    for (int i = 0; i < 8; i++) {
        checksum = fnv64_u32(checksum, root[i]);
    }
    for (int f = 0; f < n_files; f++) {
        checksum = fnv64_u32(checksum, leaf_digests[(size_t)f * 8]);
        checksum = fnv64_u32(checksum, leaf_digests[(size_t)f * 8 + 7]);
    }
    checksum = fnv64_u32(checksum, (uint32_t)n_files);
    checksum = fnv64_u32(checksum, (uint32_t)(total_bytes & 0xffffffffLL));
    checksum = fnv64_u32(checksum, (uint32_t)(total_blocks & 0xffffffffLL));
    checksum = fnv64_u32(checksum, (uint32_t)merkle_nodes);
    checksum = fnv64_u32(checksum, (uint32_t)single_matches);
    checksum = fnv64_u32(checksum, (uint32_t)proofs_ok);
    checksum = fnv64_u32(checksum, (uint32_t)tamper_rejected);
    checksum = fnv64_u32(checksum, (uint32_t)kat_ok);

    int ok = (kat_ok == 3 &&
              single_matches == single_checks &&
              proofs_ok == n_proofs &&
              tamper_rejected == n_tampers) ? 1 : 0;

    printf("coreutils_sha256sum_multi scale=%d files=%d bytes=%lld blocks=%lld"
           " merkle_nodes=%lld single_matches=%lld proofs_ok=%lld"
           " tamper_rejected=%lld kat_ok=%d ok=%d checksum=%016llx\n",
           scale, n_files, (long long)total_bytes, (long long)total_blocks,
           (long long)merkle_nodes, (long long)single_matches,
           (long long)proofs_ok, (long long)tamper_rejected,
           kat_ok, ok, (unsigned long long)checksum);

    free(tree);
    free(leaf_digests);
    return ok ? 0 : 1;
}
