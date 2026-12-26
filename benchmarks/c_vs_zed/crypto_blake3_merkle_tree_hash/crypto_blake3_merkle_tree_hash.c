/*
 * Deterministic BLAKE3 Chunked CV Chaining, Left-Balanced Binary Merkle Tree
 * Root Hash, and Inclusion Proof Verification Benchmark (C99 Reference).
 *
 * Compiles with: gcc -std=c99 -O3 -ffp-contract=off -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define B3_CHUNK_LEN 1024
#define B3_BLOCK_LEN 64
#define B3_MAX_CHUNKS 128
#define B3_MAX_NODES 256
#define B3_MAX_DEPTH 16
#define B3_STACK_CAP 32

#define FLAG_CHUNK_START 1u
#define FLAG_CHUNK_END 2u
#define FLAG_PARENT 4u
#define FLAG_ROOT 8u

#define PAYLOADS_PER_SCALE 12
#define PROOFS_PER_PAYLOAD 8

static const uint32_t B3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};

static const int B3_PERM[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

/* Official BLAKE3("") 32-byte digest as 8 little-endian u32 words:
 * af1349b9 f5f9a1a6 a0404dea 36dcc949 9bcb25c9 adc112b7 cc9a93ca e41f3262 */
static const uint32_t KAT_EMPTY_WORDS[8] = {
    0xB94913AFu, 0xA6A1F9F5u, 0xEA4D40A0u, 0x49C9DC36u,
    0xC925CB9Bu, 0xB712C1ADu, 0xCA939ACCu, 0x62321FE4u
};

/* Official BLAKE3(0..2048 mod 251) 32-byte digest as 8 little-endian u32 words:
 * 5f4d72f4 0d7a5f82 b15ca2b2 e44b1de3 c2ef86c4 26c95c1a f0b68795 22563030 */
static const uint32_t KAT_2049_WORDS[8] = {
    0xF4724D5Fu, 0x825F7A0Du, 0xB2A25CB1u, 0xE31D4BE4u,
    0xC486EFC2u, 0x1A5CC926u, 0x9587B6F0u, 0x30305622u
};

static uint32_t g_sched[7][16];

static uint32_t rotr32(uint32_t x, unsigned int n) {
    return (x >> n) | (x << (32u - n));
}

static void init_sched(void) {
    for (int i = 0; i < 16; i++) {
        g_sched[0][i] = (uint32_t)i;
    }
    for (int r = 0; r < 6; r++) {
        for (int i = 0; i < 16; i++) {
            g_sched[r + 1][i] = g_sched[r][B3_PERM[i]];
        }
    }
}

static void g_round(uint32_t v[16], int a, int b, int c, int d,
                    uint32_t mx, uint32_t my) {
    v[a] = v[a] + v[b] + mx;
    v[d] = rotr32(v[d] ^ v[a], 16u);
    v[c] = v[c] + v[d];
    v[b] = rotr32(v[b] ^ v[c], 12u);
    v[a] = v[a] + v[b] + my;
    v[d] = rotr32(v[d] ^ v[a], 8u);
    v[c] = v[c] + v[d];
    v[b] = rotr32(v[b] ^ v[c], 7u);
}

static void b3_compress(const uint32_t cv[8], const uint32_t m[16],
                        uint64_t ctr, uint32_t blen, uint32_t flags,
                        uint32_t out[8]) {
    uint32_t v[16];
    for (int i = 0; i < 8; i++) {
        v[i] = cv[i];
    }
    v[8] = B3_IV[0];
    v[9] = B3_IV[1];
    v[10] = B3_IV[2];
    v[11] = B3_IV[3];
    v[12] = (uint32_t)(ctr & 0xFFFFFFFFu);
    v[13] = (uint32_t)(ctr >> 32);
    v[14] = blen;
    v[15] = flags;

    for (int r = 0; r < 7; r++) {
        const uint32_t *s = g_sched[r];
        g_round(v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
        g_round(v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
        g_round(v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
        g_round(v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
        g_round(v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
        g_round(v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
        g_round(v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
        g_round(v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
    }

    for (int i = 0; i < 8; i++) {
        out[i] = v[i] ^ v[i + 8];
    }
}

static void parent_cv(const uint32_t left[8], const uint32_t right[8],
                      uint32_t extra_flags, uint32_t out[8]) {
    uint32_t blk[16];
    for (int i = 0; i < 8; i++) {
        blk[i] = left[i];
        blk[i + 8] = right[i];
    }
    b3_compress(B3_IV, blk, 0u, B3_BLOCK_LEN, FLAG_PARENT | extra_flags, out);
}

static uint32_t synth_byte(int mode, int payload_id, int byte_off) {
    if (mode == 1) {
        return (uint32_t)(byte_off % 251);
    }
    int v = payload_id * 137 + byte_off * 7 + (byte_off >> 6) * 19 + 11;
    return (uint32_t)(v & 255);
}

static void fill_block(uint32_t blk[16], int mode, int payload_id,
                       int byte_off, int blen, int tamper_off, uint32_t tamper_mask) {
    for (int w = 0; w < 16; w++) {
        int off = w * 4;
        uint32_t b0 = (off < blen) ? synth_byte(mode, payload_id, byte_off + off) : 0u;
        uint32_t b1 = (off + 1 < blen) ? synth_byte(mode, payload_id, byte_off + off + 1) : 0u;
        uint32_t b2 = (off + 2 < blen) ? synth_byte(mode, payload_id, byte_off + off + 2) : 0u;
        uint32_t b3 = (off + 3 < blen) ? synth_byte(mode, payload_id, byte_off + off + 3) : 0u;
        if (tamper_mask != 0u) {
            if (byte_off + off == tamper_off && off < blen) b0 ^= tamper_mask;
            if (byte_off + off + 1 == tamper_off && off + 1 < blen) b1 ^= tamper_mask;
            if (byte_off + off + 2 == tamper_off && off + 2 < blen) b2 ^= tamper_mask;
            if (byte_off + off + 3 == tamper_off && off + 3 < blen) b3 ^= tamper_mask;
        }
        blk[w] = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
    }
}

static int hash_chunk_cv(int mode, int payload_id, int chunk_idx, int msg_len,
                         int is_single_chunk, int tamper_off, uint32_t tamper_mask,
                         uint32_t out_cv[8]) {
    int chunk_off = chunk_idx * B3_CHUNK_LEN;
    int rem = msg_len - chunk_off;
    int chunk_len = (rem > B3_CHUNK_LEN) ? B3_CHUNK_LEN : (rem < 0 ? 0 : rem);
    int n_blks = (chunk_len == 0) ? 1 : (chunk_len + B3_BLOCK_LEN - 1) / B3_BLOCK_LEN;
    uint32_t cv[8];
    uint32_t next_cv[8];
    uint32_t blk[16];
    for (int i = 0; i < 8; i++) {
        cv[i] = B3_IV[i];
    }
    for (int b = 0; b < n_blks; b++) {
        int boff = b * B3_BLOCK_LEN;
        int brem = chunk_len - boff;
        int blen = (brem > B3_BLOCK_LEN) ? B3_BLOCK_LEN : (brem < 0 ? 0 : brem);
        uint32_t flags = 0u;
        if (b == 0) flags |= FLAG_CHUNK_START;
        if (b == n_blks - 1) {
            flags |= FLAG_CHUNK_END;
            if (is_single_chunk) flags |= FLAG_ROOT;
        }
        fill_block(blk, mode, payload_id, chunk_off + boff, blen, tamper_off, tamper_mask);
        b3_compress(cv, blk, (uint64_t)chunk_idx, (uint32_t)blen, flags, next_cv);
        for (int i = 0; i < 8; i++) {
            cv[i] = next_cv[i];
        }
    }
    for (int i = 0; i < 8; i++) {
        out_cv[i] = cv[i];
    }
    return n_blks;
}

static int largest_pow2_lt(int n) {
    int p = 1;
    while (p * 2 < n) {
        p *= 2;
    }
    return p;
}

static int cv_eq(const uint32_t a[8], const uint32_t b[8]) {
    for (int i = 0; i < 8; i++) {
        if (a[i] != b[i]) return 0;
    }
    return 1;
}

typedef struct {
    int total_nodes;
    int start[B3_MAX_NODES];
    int count[B3_MAX_NODES];
    int left_child[B3_MAX_NODES];
    int right_child[B3_MAX_NODES];
    int parent[B3_MAX_NODES];
    int is_right[B3_MAX_NODES];
    int leaf_node[B3_MAX_CHUNKS];
    uint32_t node_cv[B3_MAX_NODES][8];
} MerkleTree;

static int build_merkle_tree(MerkleTree *t, const uint32_t leaf_cvs[B3_MAX_CHUNKS][8],
                             int n_chunks) {
    t->start[0] = 0;
    t->count[0] = n_chunks;
    t->left_child[0] = -1;
    t->right_child[0] = -1;
    t->parent[0] = -1;
    t->is_right[0] = 0;
    int next_id = 1;

    for (int u = 0; u < next_id; u++) {
        int c = t->count[u];
        if (c > 1) {
            int lc = largest_pow2_lt(c);
            int l = next_id;
            int r = next_id + 1;
            next_id += 2;

            t->left_child[u] = l;
            t->right_child[u] = r;

            t->start[l] = t->start[u];
            t->count[l] = lc;
            t->left_child[l] = -1;
            t->right_child[l] = -1;
            t->parent[l] = u;
            t->is_right[l] = 0;

            t->start[r] = t->start[u] + lc;
            t->count[r] = c - lc;
            t->left_child[r] = -1;
            t->right_child[r] = -1;
            t->parent[r] = u;
            t->is_right[r] = 1;
        }
    }
    t->total_nodes = next_id;

    int merges = 0;
    for (int u = next_id - 1; u >= 0; u--) {
        if (t->count[u] == 1) {
            int ci = t->start[u];
            t->leaf_node[ci] = u;
            for (int i = 0; i < 8; i++) {
                t->node_cv[u][i] = leaf_cvs[ci][i];
            }
        } else {
            int l = t->left_child[u];
            int r = t->right_child[u];
            uint32_t extra = (u == 0) ? FLAG_ROOT : 0u;
            parent_cv(t->node_cv[l], t->node_cv[r], extra, t->node_cv[u]);
            merges++;
        }
    }
    return merges;
}

typedef struct {
    int depth;
    int sib_is_left[B3_MAX_DEPTH];
    uint32_t sib_cv[B3_MAX_DEPTH][8];
} InclusionProof;

static void extract_proof(const MerkleTree *t, int chunk_idx, InclusionProof *pf) {
    int u = t->leaf_node[chunk_idx];
    int d = 0;
    while (u != 0) {
        int p = t->parent[u];
        int sib = (t->is_right[u] == 1) ? t->left_child[p] : t->right_child[p];
        pf->sib_is_left[d] = t->is_right[u];
        for (int i = 0; i < 8; i++) {
            pf->sib_cv[d][i] = t->node_cv[sib][i];
        }
        u = p;
        d++;
    }
    pf->depth = d;
}

static int verify_proof(const uint32_t leaf_cv[8], const InclusionProof *pf,
                        const uint32_t expected_root[8]) {
    uint32_t cur[8];
    uint32_t next[8];
    for (int i = 0; i < 8; i++) {
        cur[i] = leaf_cv[i];
    }
    for (int d = 0; d < pf->depth; d++) {
        uint32_t extra = (d == pf->depth - 1) ? FLAG_ROOT : 0u;
        if (pf->sib_is_left[d] == 1) {
            parent_cv(pf->sib_cv[d], cur, extra, next);
        } else {
            parent_cv(cur, pf->sib_cv[d], extra, next);
        }
        for (int i = 0; i < 8; i++) {
            cur[i] = next[i];
        }
    }
    return cv_eq(cur, expected_root);
}

static int stream_hash_payload(int mode, int payload_id, int msg_len, int n_chunks,
                               uint32_t leaf_cvs[B3_MAX_CHUNKS][8],
                               uint32_t out_root[8], int64_t *blocks_out,
                               int64_t *merges_out) {
    uint32_t stack[B3_STACK_CAP][8];
    int sp = 0;
    uint32_t cur[8];
    uint32_t next[8];
    int single = (n_chunks == 1) ? 1 : 0;

    for (int ci = 0; ci < n_chunks; ci++) {
        int blks = hash_chunk_cv(mode, payload_id, ci, msg_len, single, -1, 0u, cur);
        *blocks_out += blks;
        for (int i = 0; i < 8; i++) {
            leaf_cvs[ci][i] = cur[i];
        }
        if (single) {
            for (int i = 0; i < 8; i++) {
                out_root[i] = cur[i];
            }
            return 1;
        }
        int total = ci + 1;
        if (total < n_chunks) {
            while ((total & 1) == 0) {
                sp--;
                parent_cv(stack[sp], cur, 0u, next);
                *merges_out += 1;
                for (int i = 0; i < 8; i++) {
                    cur[i] = next[i];
                }
                total >>= 1;
            }
        }
        for (int i = 0; i < 8; i++) {
            stack[sp][i] = cur[i];
        }
        sp++;
    }

    for (int i = 0; i < 8; i++) {
        cur[i] = stack[sp - 1][i];
    }
    sp--;
    while (sp > 0) {
        sp--;
        uint32_t extra = (sp == 0) ? FLAG_ROOT : 0u;
        parent_cv(stack[sp], cur, extra, next);
        *merges_out += 1;
        for (int i = 0; i < 8; i++) {
            cur[i] = next[i];
        }
    }
    for (int i = 0; i < 8; i++) {
        out_root[i] = cur[i];
    }
    return 1;
}

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t b = (uint64_t)((v >> (k * 8)) & 0xFFu);
        h ^= b;
        h *= 1099511628211ULL;
    }
    return h;
}

static int run_kats(void) {
    uint32_t leaf_cvs[B3_MAX_CHUNKS][8];
    uint32_t root[8];
    int64_t blks = 0;
    int64_t merges = 0;
    int passed = 0;

    /* KAT 1: Empty input ("") */
    stream_hash_payload(1, 0, 0, 1, leaf_cvs, root, &blks, &merges);
    if (cv_eq(root, KAT_EMPTY_WORDS)) {
        passed++;
    }

    /* KAT 2: 2049-byte BLAKE3 spec test vector (3 chunks, stream == tree + proof) */
    uint32_t root2[8];
    stream_hash_payload(1, 0, 2049, 3, leaf_cvs, root2, &blks, &merges);
    MerkleTree mt;
    build_merkle_tree(&mt, leaf_cvs, 3);
    InclusionProof pf;
    extract_proof(&mt, 2, &pf);
    uint32_t leaf2[8];
    hash_chunk_cv(1, 0, 2, 2049, 0, -1, 0u, leaf2);
    if (cv_eq(root2, KAT_2049_WORDS) && cv_eq(root2, mt.node_cv[0]) &&
        verify_proof(leaf2, &pf, root2)) {
        passed++;
    }
    return passed;
}

static int parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if ((strcmp(argv[i], "--scale") == 0 || strcmp(argv[i], "-s") == 0) &&
            i + 1 < argc) {
            int v = atoi(argv[i + 1]);
            return (v > 0 && v <= 1000000) ? v : 1;
        }
        if (argv[i][0] != '-') {
            int v = atoi(argv[i]);
            return (v > 0 && v <= 1000000) ? v : 1;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    init_sched();
    int scale = parse_cli_scale(argc, argv);
    int n_payloads = scale * PAYLOADS_PER_SCALE;

    int kat_ok = run_kats();
    int64_t total_chunks = 0;
    int64_t total_blocks = 0;
    int64_t total_merges = 0;
    int64_t root_matches = 0;
    int64_t proofs_ok = 0;
    int64_t proof_steps = 0;
    int64_t tamper_rejected = 0;
    uint64_t checksum = 14695981039346656037ULL;

    uint32_t leaf_cvs[B3_MAX_CHUNKS][8];
    uint32_t stream_root[8];
    MerkleTree mt;
    InclusionProof pf;

    for (int p = 0; p < n_payloads; p++) {
        int n_chunks = 17 + (p * 29) % 96;
        int tail_raw = (p * 197 + 37) % B3_CHUNK_LEN;
        int tail = (tail_raw == 0) ? B3_CHUNK_LEN : tail_raw;
        int msg_len = (n_chunks - 1) * B3_CHUNK_LEN + tail;

        stream_hash_payload(0, p, msg_len, n_chunks, leaf_cvs, stream_root,
                            &total_blocks, &total_merges);
        total_chunks += n_chunks;
        total_merges += build_merkle_tree(&mt, leaf_cvs, n_chunks);

        if (cv_eq(stream_root, mt.node_cv[0])) {
            root_matches++;
        }

        for (int i = 0; i < 8; i++) {
            checksum = fnv64_u32(checksum, stream_root[i]);
        }

        for (int k = 0; k < PROOFS_PER_PAYLOAD; k++) {
            int qidx = 0;
            if (k == 0) {
                qidx = 0;
            } else if (k == 1) {
                qidx = n_chunks - 1;
            } else if (k == 2) {
                qidx = n_chunks / 2;
            } else {
                qidx = (p * 13 + k * 17) % n_chunks;
            }
            extract_proof(&mt, qidx, &pf);
            uint32_t qleaf[8];
            total_blocks += hash_chunk_cv(0, p, qidx, msg_len, 0, -1, 0u, qleaf);
            if (verify_proof(qleaf, &pf, stream_root)) {
                proofs_ok++;
            }
            proof_steps += pf.depth;
        }

        /* Negative test 1: 1-bit payload byte tamper */
        int tidx = (p * 7) % n_chunks;
        extract_proof(&mt, tidx, &pf);
        int toff = tidx * B3_CHUNK_LEN + ((p * 53) % 64);
        if (toff >= msg_len) {
            toff = msg_len - 1;
        }
        uint32_t tleaf[8];
        total_blocks += hash_chunk_cv(0, p, tidx, msg_len, 0, toff, 1u, tleaf);
        if (!verify_proof(tleaf, &pf, stream_root)) {
            tamper_rejected++;
        }

        /* Negative test 2: 1-bit sibling proof tamper */
        pf.sib_cv[0][0] ^= 1u;
        uint32_t clean_leaf[8];
        total_blocks += hash_chunk_cv(0, p, tidx, msg_len, 0, -1, 0u, clean_leaf);
        if (!verify_proof(clean_leaf, &pf, stream_root)) {
            tamper_rejected++;
        }
    }

    checksum = fnv64_u32(checksum, (uint32_t)total_chunks);
    checksum = fnv64_u32(checksum, (uint32_t)total_blocks);
    checksum = fnv64_u32(checksum, (uint32_t)total_merges);
    checksum = fnv64_u32(checksum, (uint32_t)root_matches);
    checksum = fnv64_u32(checksum, (uint32_t)proofs_ok);
    checksum = fnv64_u32(checksum, (uint32_t)proof_steps);
    checksum = fnv64_u32(checksum, (uint32_t)tamper_rejected);
    checksum = fnv64_u32(checksum, (uint32_t)kat_ok);

    int ok = (kat_ok == 2 &&
              root_matches == n_payloads &&
              proofs_ok == (int64_t)n_payloads * PROOFS_PER_PAYLOAD &&
              tamper_rejected == (int64_t)n_payloads * 2) ? 1 : 0;

    printf("crypto_blake3_merkle_tree_hash scale=%d payloads=%d chunks=%lld"
           " blocks=%lld merges=%lld root_matches=%lld proofs_ok=%lld"
           " proof_steps=%lld tamper_rejected=%lld kat_ok=%d ok=%d"
           " checksum=%016llx\n",
           scale, n_payloads, (long long)total_chunks, (long long)total_blocks,
           (long long)total_merges, (long long)root_matches,
           (long long)proofs_ok, (long long)proof_steps,
           (long long)tamper_rejected, kat_ok, ok,
           (unsigned long long)checksum);
    return ok ? 0 : 1;
}
