#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * Deterministic Post-Quantum WOTS+ Hash-Chain One-Time Signature +
 * XMSS Merkle Authentication Path Verification Benchmark (C99).
 *
 * Implements FIPS 180-4 SHA-256 (with "abc" KAT), FIPS 205-style domain-separated
 * tweakable hashes (PRF, F, H, T_35), WOTS+ (n=16 bytes, w=16, len=35 chains),
 * and height-3 XMSS Merkle tree keygen, signing, authentication path verification,
 * and tamper rejection with 64-bit FNV-1a verification checksum.
 */

enum {
    N_WORDS = 4,
    WOTS_W = 16,
    WOTS_MAX = 15,
    WOTS_LEN1 = 32,
    WOTS_LEN2 = 3,
    WOTS_LEN = 35,
    WOTS_SIG_WORDS = 140,
    TREE_H = 3,
    TREE_LEAVES = 8,
    TREE_NODE_SLOTS = 16,
    AUTH_WORDS = 12,
    ADRS_TYPE_WOTS_HASH = 0,
    ADRS_TYPE_WOTS_PK = 1,
    ADRS_TYPE_TREE = 2,
    ADRS_TYPE_WOTS_PRF = 6,
    ADRS_TYPE_MSG = 7
};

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

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_compress(uint32_t state[8], const uint32_t blk[16]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = blk[i];
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i - 15], 7u) ^ rotr32(w[i - 15], 18u) ^ (w[i - 15] >> 3u);
        uint32_t s1 = rotr32(w[i - 2], 17u) ^ rotr32(w[i - 2], 19u) ^ (w[i - 2] >> 10u);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }

    uint32_t a = state[0];
    uint32_t b = state[1];
    uint32_t c = state[2];
    uint32_t d = state[3];
    uint32_t e = state[4];
    uint32_t f = state[5];
    uint32_t g = state[6];
    uint32_t h = state[7];

    for (int i = 0; i < 64; i++) {
        uint32_t s1 = rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + s1 + ch + SHA256_K[i] + w[i];
        uint32_t s0 = rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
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

static int sha256_kat_abc(void) {
    uint32_t st[8];
    uint32_t blk[16];
    for (int i = 0; i < 8; i++) {
        st[i] = SHA256_IV[i];
    }
    for (int i = 0; i < 16; i++) {
        blk[i] = 0u;
    }
    blk[0] = 0x61626380u;
    blk[15] = 24u;
    sha256_compress(st, blk);

    static const uint32_t expected[8] = {
        0xba7816bfu, 0x8f01cfeau, 0x414140deu, 0x5dae2223u,
        0xb00361a3u, 0x96177a9cu, 0xb410ff61u, 0xf20015adu
    };
    for (int i = 0; i < 8; i++) {
        if (st[i] != expected[i]) {
            return 0;
        }
    }
    return 1;
}

static void make_adrs(uint32_t adrs[8], uint32_t layer, uint32_t tree_id, uint32_t type,
                      uint32_t keypair, uint32_t a5, uint32_t a6) {
    adrs[0] = layer;
    adrs[1] = 0u;
    adrs[2] = tree_id;
    adrs[3] = type;
    adrs[4] = keypair;
    adrs[5] = a5;
    adrs[6] = a6;
    adrs[7] = 0u;
}

static void thash_prefix(uint32_t st[8], const uint32_t pk_seed[4], const uint32_t adrs[8]) {
    uint32_t blk[16];
    for (int i = 0; i < 8; i++) {
        st[i] = SHA256_IV[i];
    }
    for (int i = 0; i < 4; i++) {
        blk[i] = pk_seed[i];
        blk[4 + i] = 0u;
    }
    for (int i = 0; i < 8; i++) {
        blk[8 + i] = adrs[i];
    }
    sha256_compress(st, blk);
}

static void thash_1(uint32_t out[4], const uint32_t pk_seed[4], const uint32_t adrs[8],
                    const uint32_t in4[4]) {
    uint32_t st[8];
    uint32_t blk[16];
    thash_prefix(st, pk_seed, adrs);
    for (int i = 0; i < 4; i++) {
        blk[i] = in4[i];
    }
    blk[4] = 0x80000000u;
    for (int i = 5; i < 15; i++) {
        blk[i] = 0u;
    }
    blk[15] = 640u;
    sha256_compress(st, blk);
    for (int i = 0; i < 4; i++) {
        out[i] = st[i];
    }
}

static void thash_2(uint32_t out[4], const uint32_t pk_seed[4], const uint32_t adrs[8],
                    const uint32_t left4[4], const uint32_t right4[4]) {
    uint32_t st[8];
    uint32_t blk[16];
    thash_prefix(st, pk_seed, adrs);
    for (int i = 0; i < 4; i++) {
        blk[i] = left4[i];
        blk[4 + i] = right4[i];
    }
    blk[8] = 0x80000000u;
    for (int i = 9; i < 15; i++) {
        blk[i] = 0u;
    }
    blk[15] = 768u;
    sha256_compress(st, blk);
    for (int i = 0; i < 4; i++) {
        out[i] = st[i];
    }
}

static void thash_wots_pk(uint32_t out[4], const uint32_t pk_seed[4], const uint32_t adrs[8],
                          const uint32_t chains[WOTS_SIG_WORDS]) {
    uint32_t st[8];
    uint32_t blk[16];
    thash_prefix(st, pk_seed, adrs);
    for (int b = 0; b < 8; b++) {
        for (int i = 0; i < 16; i++) {
            blk[i] = chains[b * 16 + i];
        }
        sha256_compress(st, blk);
    }
    for (int i = 0; i < 12; i++) {
        blk[i] = chains[128 + i];
    }
    blk[12] = 0x80000000u;
    blk[13] = 0u;
    blk[14] = 0u;
    blk[15] = 4992u;
    sha256_compress(st, blk);
    for (int i = 0; i < 4; i++) {
        out[i] = st[i];
    }
}

static void wots_digits(int digits[WOTS_LEN], const uint32_t msg[4]) {
    int csum = 0;
    for (int i = 0; i < 4; i++) {
        uint32_t w = msg[i];
        for (int j = 0; j < 8; j++) {
            int d = (int)((w >> (uint32_t)((7 - j) * 4)) & 15u);
            digits[i * 8 + j] = d;
            csum += WOTS_MAX - d;
        }
    }
    digits[32] = (csum >> 8) & 15;
    digits[33] = (csum >> 4) & 15;
    digits[34] = csum & 15;
}

static void wots_chain(uint32_t out[4], const uint32_t in4[4], int start, int steps,
                       const uint32_t pk_seed[4], uint32_t tree_id, uint32_t leaf,
                       uint32_t chain_idx) {
    uint32_t cur[4];
    uint32_t nxt[4];
    uint32_t adrs[8];
    for (int i = 0; i < 4; i++) {
        cur[i] = in4[i];
    }
    for (int s = 0; s < steps; s++) {
        make_adrs(adrs, 0u, tree_id, ADRS_TYPE_WOTS_HASH, leaf, chain_idx, (uint32_t)(start + s));
        thash_1(nxt, pk_seed, adrs, cur);
        for (int i = 0; i < 4; i++) {
            cur[i] = nxt[i];
        }
    }
    for (int i = 0; i < 4; i++) {
        out[i] = cur[i];
    }
}

static void wots_pk_gen(uint32_t pk_out[4], const uint32_t sk_seed[4], const uint32_t pk_seed[4],
                        uint32_t tree_id, uint32_t leaf) {
    uint32_t chains[WOTS_SIG_WORDS];
    uint32_t adrs[8];
    uint32_t sk_i[4];
    uint32_t end_i[4];
    for (uint32_t c = 0; c < WOTS_LEN; c++) {
        make_adrs(adrs, 0u, tree_id, ADRS_TYPE_WOTS_PRF, leaf, c, 0u);
        thash_1(sk_i, pk_seed, adrs, sk_seed);
        wots_chain(end_i, sk_i, 0, WOTS_MAX, pk_seed, tree_id, leaf, c);
        for (int k = 0; k < 4; k++) {
            chains[c * 4u + (uint32_t)k] = end_i[k];
        }
    }
    make_adrs(adrs, 0u, tree_id, ADRS_TYPE_WOTS_PK, leaf, 0u, 0u);
    thash_wots_pk(pk_out, pk_seed, adrs, chains);
}

static void wots_sign(uint32_t sig_out[WOTS_SIG_WORDS], const uint32_t msg[4],
                      const uint32_t sk_seed[4], const uint32_t pk_seed[4],
                      uint32_t tree_id, uint32_t leaf) {
    int digits[WOTS_LEN];
    uint32_t adrs[8];
    uint32_t sk_i[4];
    uint32_t sig_i[4];
    wots_digits(digits, msg);
    for (uint32_t c = 0; c < WOTS_LEN; c++) {
        make_adrs(adrs, 0u, tree_id, ADRS_TYPE_WOTS_PRF, leaf, c, 0u);
        thash_1(sk_i, pk_seed, adrs, sk_seed);
        wots_chain(sig_i, sk_i, 0, digits[c], pk_seed, tree_id, leaf, c);
        for (int k = 0; k < 4; k++) {
            sig_out[c * 4u + (uint32_t)k] = sig_i[k];
        }
    }
}

static void wots_pk_from_sig(uint32_t pk_out[4], const uint32_t sig[WOTS_SIG_WORDS],
                             const uint32_t msg[4], const uint32_t pk_seed[4],
                             uint32_t tree_id, uint32_t leaf) {
    int digits[WOTS_LEN];
    uint32_t chains[WOTS_SIG_WORDS];
    uint32_t adrs[8];
    uint32_t seg[4];
    uint32_t end_i[4];
    wots_digits(digits, msg);
    for (uint32_t c = 0; c < WOTS_LEN; c++) {
        for (int k = 0; k < 4; k++) {
            seg[k] = sig[c * 4u + (uint32_t)k];
        }
        wots_chain(end_i, seg, digits[c], WOTS_MAX - digits[c], pk_seed, tree_id, leaf, c);
        for (int k = 0; k < 4; k++) {
            chains[c * 4u + (uint32_t)k] = end_i[k];
        }
    }
    make_adrs(adrs, 0u, tree_id, ADRS_TYPE_WOTS_PK, leaf, 0u, 0u);
    thash_wots_pk(pk_out, pk_seed, adrs, chains);
}

static void merkle_build(uint32_t nodes[TREE_NODE_SLOTS * N_WORDS], const uint32_t sk_seed[4],
                         const uint32_t pk_seed[4], uint32_t tree_id) {
    for (int i = 0; i < TREE_NODE_SLOTS * N_WORDS; i++) {
        nodes[i] = 0u;
    }
    for (uint32_t leaf = 0; leaf < TREE_LEAVES; leaf++) {
        uint32_t pk[4];
        wots_pk_gen(pk, sk_seed, pk_seed, tree_id, leaf);
        uint32_t slot = (TREE_LEAVES + leaf) * 4u;
        for (int k = 0; k < 4; k++) {
            nodes[slot + (uint32_t)k] = pk[k];
        }
    }
    for (uint32_t h = 1; h <= TREE_H; h++) {
        uint32_t level_start = 1u << (TREE_H - h);
        uint32_t level_count = level_start;
        for (uint32_t pos = 0; pos < level_count; pos++) {
            uint32_t idx = level_start + pos;
            uint32_t adrs[8];
            uint32_t parent[4];
            make_adrs(adrs, 0u, tree_id, ADRS_TYPE_TREE, 0u, h, pos);
            thash_2(parent, pk_seed, adrs, &nodes[(idx * 2u) * 4u], &nodes[(idx * 2u + 1u) * 4u]);
            for (int k = 0; k < 4; k++) {
                nodes[idx * 4u + (uint32_t)k] = parent[k];
            }
        }
    }
}

static void merkle_auth_path(uint32_t auth[AUTH_WORDS],
                             const uint32_t nodes[TREE_NODE_SLOTS * N_WORDS], uint32_t leaf) {
    uint32_t idx = TREE_LEAVES + leaf;
    for (uint32_t h = 0; h < TREE_H; h++) {
        uint32_t sib = idx ^ 1u;
        for (int k = 0; k < 4; k++) {
            auth[h * 4u + (uint32_t)k] = nodes[sib * 4u + (uint32_t)k];
        }
        idx >>= 1u;
    }
}

static void wots_merkle_verify(uint32_t root_out[4], const uint32_t sig[WOTS_SIG_WORDS],
                               const uint32_t auth[AUTH_WORDS], const uint32_t msg[4],
                               const uint32_t pk_seed[4], uint32_t tree_id, uint32_t leaf) {
    uint32_t cur[4];
    uint32_t nxt[4];
    uint32_t adrs[8];
    wots_pk_from_sig(cur, sig, msg, pk_seed, tree_id, leaf);
    uint32_t idx = leaf;
    for (uint32_t h = 0; h < TREE_H; h++) {
        uint32_t parent_pos = idx >> 1u;
        make_adrs(adrs, 0u, tree_id, ADRS_TYPE_TREE, 0u, h + 1u, parent_pos);
        if ((idx & 1u) == 0u) {
            thash_2(nxt, pk_seed, adrs, cur, &auth[h * 4u]);
        } else {
            thash_2(nxt, pk_seed, adrs, &auth[h * 4u], cur);
        }
        for (int k = 0; k < 4; k++) {
            cur[k] = nxt[k];
        }
        idx = parent_pos;
    }
    for (int k = 0; k < 4; k++) {
        root_out[k] = cur[k];
    }
}

static int eq4(const uint32_t a[4], const uint32_t b[4]) {
    return a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3];
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int b = 0; b < 4; b++) {
        uint64_t byte = (uint64_t)((v >> (uint32_t)(b * 8)) & 0xffu);
        h ^= byte;
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv64_words4(uint64_t h, const uint32_t w[4]) {
    for (int i = 0; i < 4; i++) {
        h = fnv64_u32(h, w[i]);
    }
    return h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    int sc = 1;
    for (int i = 1; i < argc; ) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            sc = parse_pos_int(argv[i + 1], 1);
            i += 2;
        } else if (i == 1) {
            sc = parse_pos_int(argv[i], 1);
            i += 1;
        } else {
            i += 1;
        }
    }
    return sc;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int epochs = 2 * scale;
    int kat_ok = sha256_kat_abc();

    uint32_t chain_root[4] = { 0x243f6a88u, 0x85a308d3u, 0x13198a2eu, 0x03707344u };
    uint64_t fnv = 14695981039346656037ULL;
    int verified_ok = 0;
    int tamper_rejected = 0;
    int total_sigs = 0;

    for (int e = 0; e < epochs; e++) {
        uint32_t sk_seed[4];
        uint32_t pk_seed[4];
        for (int k = 0; k < 4; k++) {
            sk_seed[k] = chain_root[k] ^ (0x9e3779b9u * (uint32_t)(e * 4 + k + 1));
            pk_seed[k] = chain_root[(k + 1) & 3] ^ (0x85ebca6bu * (uint32_t)(e * 4 + k + 5));
        }

        uint32_t nodes[TREE_NODE_SLOTS * N_WORDS];
        merkle_build(nodes, sk_seed, pk_seed, (uint32_t)e);
        uint32_t pk_root[4];
        for (int k = 0; k < 4; k++) {
            pk_root[k] = nodes[4 + k];
        }
        fnv = fnv64_words4(fnv, pk_root);

        for (uint32_t leaf = 0; leaf < TREE_LEAVES; leaf++) {
            uint32_t adrs[8];
            uint32_t msg[4];
            make_adrs(adrs, 0u, (uint32_t)e, ADRS_TYPE_MSG, leaf, (uint32_t)e, leaf);
            thash_1(msg, pk_seed, adrs, pk_root);

            uint32_t sig[WOTS_SIG_WORDS];
            uint32_t auth[AUTH_WORDS];
            uint32_t rec_root[4];
            wots_sign(sig, msg, sk_seed, pk_seed, (uint32_t)e, leaf);
            merkle_auth_path(auth, nodes, leaf);
            wots_merkle_verify(rec_root, sig, auth, msg, pk_seed, (uint32_t)e, leaf);

            total_sigs++;
            if (eq4(rec_root, pk_root)) {
                verified_ok++;
            }
            fnv = fnv64_words4(fnv, rec_root);

            if (leaf == 0u || leaf == 5u) {
                uint32_t bad_sig[WOTS_SIG_WORDS];
                uint32_t bad_auth[AUTH_WORDS];
                uint32_t bad_msg[4];
                uint32_t r1[4], r2[4], r3[4];

                memcpy(bad_sig, sig, sizeof(sig));
                bad_sig[0] ^= 1u;
                wots_merkle_verify(r1, bad_sig, auth, msg, pk_seed, (uint32_t)e, leaf);
                if (!eq4(r1, pk_root)) {
                    tamper_rejected++;
                }
                fnv = fnv64_words4(fnv, r1);

                memcpy(bad_auth, auth, sizeof(auth));
                bad_auth[0] ^= 1u;
                wots_merkle_verify(r2, sig, bad_auth, msg, pk_seed, (uint32_t)e, leaf);
                if (!eq4(r2, pk_root)) {
                    tamper_rejected++;
                }
                fnv = fnv64_words4(fnv, r2);

                for (int k = 0; k < 4; k++) {
                    bad_msg[k] = msg[k];
                }
                bad_msg[0] ^= 1u;
                wots_merkle_verify(r3, sig, auth, bad_msg, pk_seed, (uint32_t)e, leaf);
                if (!eq4(r3, pk_root)) {
                    tamper_rejected++;
                }
                fnv = fnv64_words4(fnv, r3);
            }
        }

        for (int k = 0; k < 4; k++) {
            chain_root[k] = pk_root[k];
        }
    }

    fnv = fnv64_words4(fnv, chain_root);
    printf("crypto_sphincs_wots_merkle scale=%d epochs=%d wots_w=%d wots_len=%d tree_h=%d "
           "leaves=%d kat_pass=%d\n",
           scale, epochs, WOTS_W, WOTS_LEN, TREE_H, TREE_LEAVES, kat_ok);
    printf("result root=%08x%08x%08x%08x sigs=%d verified=%d tamper_rejected=%d fnv64=%016llx\n",
           chain_root[0], chain_root[1], chain_root[2], chain_root[3],
           total_sigs, verified_ok, tamper_rejected, (unsigned long long)fnv);
    return (kat_ok == 1 && verified_ok == total_sigs && tamper_rejected == epochs * 6) ? 0 : 1;
}
