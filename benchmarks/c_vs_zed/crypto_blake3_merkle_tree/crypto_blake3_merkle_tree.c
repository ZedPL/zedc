#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const uint32_t B3_IV[8] = {
    0x6A09E667U, 0xBB67AE85U, 0x3C6EF372U, 0xA54FF53AU,
    0x510E527FU, 0x9B05688CU, 0x1F83D9ABU, 0x5BE0CD19U
};

static const int B3_SCHED[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15},
    {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1},
    {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4},
    {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}
};

enum {
    FLAG_CHUNK_START = 1U,
    FLAG_CHUNK_END = 2U,
    FLAG_PARENT = 4U,
    FLAG_ROOT = 8U
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

static inline void g_round(
    uint32_t v[16], int a, int b, int c, int d, uint32_t mx, uint32_t my
) {
    v[a] = v[a] + v[b] + mx;
    v[d] = rotr32(v[d] ^ v[a], 16U);
    v[c] = v[c] + v[d];
    v[b] = rotr32(v[b] ^ v[c], 12U);
    v[a] = v[a] + v[b] + my;
    v[d] = rotr32(v[d] ^ v[a], 8U);
    v[c] = v[c] + v[d];
    v[b] = rotr32(v[b] ^ v[c], 7U);
}

static void b3_compress(
    const uint32_t cv[8],
    const uint32_t m[16],
    uint64_t counter,
    uint32_t block_len,
    uint32_t flags,
    uint32_t out[16]
) {
    uint32_t v[16];
    for (int i = 0; i < 8; i++) {
        v[i] = cv[i];
    }
    v[8] = B3_IV[0];
    v[9] = B3_IV[1];
    v[10] = B3_IV[2];
    v[11] = B3_IV[3];
    v[12] = (uint32_t)(counter & 0xFFFFFFFFULL);
    v[13] = (uint32_t)(counter >> 32U);
    v[14] = block_len;
    v[15] = flags;

    for (int r = 0; r < 7; r++) {
        const int *s = B3_SCHED[r];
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
        out[i + 8] = v[i + 8] ^ cv[i];
    }
}

static Hash64 fnv64_u32(Hash64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint32_t b = (v >> (uint32_t)(k * 8)) & 0xFFU;
        uint32_t x = h.lo ^ b;
        uint64_t p = (uint64_t)x * 435ULL;
        uint32_t lo = (uint32_t)(p & 0xFFFFFFFFULL);
        uint32_t hi = (uint32_t)((p >> 32U) + (uint64_t)x * 256ULL + (uint64_t)h.hi * 435ULL);
        h.lo = lo;
        h.hi = hi;
    }
    return h;
}

static void fill_synth_block(uint32_t m[16], int payload_id, int byte_off, int block_len) {
    int base = payload_id * 131;
    for (int w = 0; w < 16; w++) {
        int off = w * 4;
        uint32_t b0 = (off < block_len) ? (uint32_t)((base + byte_off + off) % 251) : 0U;
        uint32_t b1 = (off + 1 < block_len) ? (uint32_t)((base + byte_off + off + 1) % 251) : 0U;
        uint32_t b2 = (off + 2 < block_len) ? (uint32_t)((base + byte_off + off + 2) % 251) : 0U;
        uint32_t b3 = (off + 3 < block_len) ? (uint32_t)((base + byte_off + off + 3) % 251) : 0U;
        m[w] = b0 | (b1 << 8U) | (b2 << 16U) | (b3 << 24U);
    }
}

typedef struct {
    int64_t leaf_blocks;
    int64_t chunks_hashed;
    int64_t parent_merges;
    int64_t bytes_hashed;
} Metrics;

static void hash_payload(
    int payload_id,
    int msg_len,
    uint32_t root_cv_out[8],
    uint32_t xof_blk1_out[8],
    Metrics *met
) {
    uint32_t stack[54][8];
    int sp = 0;
    int total_chunks = (msg_len == 0) ? 1 : (msg_len + 1023) / 1024;
    uint32_t root_in_cv[8];
    uint32_t root_in_blk[16];
    uint32_t root_in_len = 64U;
    uint32_t root_in_flags = FLAG_PARENT;

    for (int ci = 0; ci < total_chunks; ci++) {
        int chunk_off = ci * 1024;
        int rem = msg_len - chunk_off;
        int chunk_len = (rem > 1024) ? 1024 : ((rem < 0) ? 0 : rem);
        int n_blks = (chunk_len == 0) ? 1 : (chunk_len + 63) / 64;
        uint32_t cv[8];
        for (int i = 0; i < 8; i++) {
            cv[i] = B3_IV[i];
        }
        for (int bi = 0; bi < n_blks; bi++) {
            int boff = bi * 64;
            int brem = chunk_len - boff;
            int blen = (brem > 64) ? 64 : ((brem < 0) ? 0 : brem);
            uint32_t m[16];
            fill_synth_block(m, payload_id, chunk_off + boff, blen);
            uint32_t flags = 0U;
            if (bi == 0) {
                flags |= FLAG_CHUNK_START;
            }
            if (bi == n_blks - 1) {
                flags |= FLAG_CHUNK_END;
            }
            if (total_chunks == 1 && bi == n_blks - 1) {
                for (int i = 0; i < 8; i++) {
                    root_in_cv[i] = cv[i];
                }
                for (int i = 0; i < 16; i++) {
                    root_in_blk[i] = m[i];
                }
                root_in_len = (uint32_t)blen;
                root_in_flags = flags;
            } else {
                uint32_t out[16];
                b3_compress(cv, m, (uint64_t)ci, (uint32_t)blen, flags, out);
                for (int i = 0; i < 8; i++) {
                    cv[i] = out[i];
                }
                met->leaf_blocks += 1;
            }
        }
        met->chunks_hashed += 1;
        met->bytes_hashed += chunk_len;

        if (total_chunks > 1) {
            uint32_t cur_cv[8];
            for (int i = 0; i < 8; i++) {
                cur_cv[i] = cv[i];
            }
            int cnum = ci + 1;
            while ((cnum & 1) == 0 && (ci < total_chunks - 1 || sp > 1)) {
                sp -= 1;
                uint32_t pblk[16];
                for (int i = 0; i < 8; i++) {
                    pblk[i] = stack[sp][i];
                    pblk[i + 8] = cur_cv[i];
                }
                uint32_t out[16];
                b3_compress(B3_IV, pblk, 0ULL, 64U, FLAG_PARENT, out);
                for (int i = 0; i < 8; i++) {
                    cur_cv[i] = out[i];
                }
                met->parent_merges += 1;
                cnum >>= 1;
            }
            for (int i = 0; i < 8; i++) {
                stack[sp][i] = cur_cv[i];
            }
            sp += 1;
        }
    }

    if (total_chunks > 1) {
        while (sp > 2) {
            uint32_t pblk[16];
            for (int i = 0; i < 8; i++) {
                pblk[i] = stack[sp - 2][i];
                pblk[i + 8] = stack[sp - 1][i];
            }
            uint32_t out[16];
            b3_compress(B3_IV, pblk, 0ULL, 64U, FLAG_PARENT, out);
            for (int i = 0; i < 8; i++) {
                stack[sp - 2][i] = out[i];
            }
            sp -= 1;
            met->parent_merges += 1;
        }
        for (int i = 0; i < 8; i++) {
            root_in_cv[i] = B3_IV[i];
            root_in_blk[i] = stack[0][i];
            root_in_blk[i + 8] = stack[1][i];
        }
        root_in_len = 64U;
        root_in_flags = FLAG_PARENT;
        met->parent_merges += 1;
    }

    uint32_t out0[16];
    uint32_t out1[16];
    b3_compress(root_in_cv, root_in_blk, 0ULL, root_in_len, root_in_flags | FLAG_ROOT, out0);
    b3_compress(root_in_cv, root_in_blk, 1ULL, root_in_len, root_in_flags | FLAG_ROOT, out1);
    for (int i = 0; i < 8; i++) {
        root_cv_out[i] = out0[i];
        xof_blk1_out[i] = out1[i];
    }
}

static void print_digest_hex(const uint32_t d[8]) {
    for (int i = 0; i < 8; i++) {
        uint32_t w = d[i];
        printf("%02x%02x%02x%02x",
               w & 0xFFU, (w >> 8U) & 0xFFU, (w >> 16U) & 0xFFU, (w >> 24U) & 0xFFU);
    }
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) {
        return 1;
    }
    int a = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || a > 1000000) {
            return 1;
        }
        a = a * 10 + (s[i] - '0');
    }
    return (a > 0 && a <= 1000000) ? a : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int n_msgs = 8 * scale;
    Metrics met = {0, 0, 0, 0};
    Hash64 h = {3421674724U, 2216829733U};

    uint32_t super_stack[32][8];
    int super_sp = 0;
    uint32_t first_root[8];

    for (int p = 0; p < n_msgs; p++) {
        int base_chunks = 64 + ((p * 37) % 193);
        int tail_bytes = (p * 173) % 1024;
        int msg_len = base_chunks * 1024 + tail_bytes;
        uint32_t rcv[8];
        uint32_t xof1[8];
        hash_payload(p, msg_len, rcv, xof1, &met);
        if (p == 0) {
            for (int i = 0; i < 8; i++) {
                first_root[i] = rcv[i];
            }
        }
        for (int i = 0; i < 8; i++) {
            h = fnv64_u32(h, rcv[i]);
            h = fnv64_u32(h, xof1[i]);
        }

        uint32_t cur[8];
        for (int i = 0; i < 8; i++) {
            cur[i] = rcv[i];
        }
        int cnum = p + 1;
        while ((cnum & 1) == 0 && (p < n_msgs - 1 || super_sp > 1)) {
            super_sp -= 1;
            uint32_t pblk[16];
            for (int i = 0; i < 8; i++) {
                pblk[i] = super_stack[super_sp][i];
                pblk[i + 8] = cur[i];
            }
            uint32_t out[16];
            b3_compress(B3_IV, pblk, 0ULL, 64U, FLAG_PARENT, out);
            for (int i = 0; i < 8; i++) {
                cur[i] = out[i];
            }
            met.parent_merges += 1;
            cnum >>= 1;
        }
        for (int i = 0; i < 8; i++) {
            super_stack[super_sp][i] = cur[i];
        }
        super_sp += 1;
    }

    while (super_sp > 2) {
        uint32_t pblk[16];
        for (int i = 0; i < 8; i++) {
            pblk[i] = super_stack[super_sp - 2][i];
            pblk[i + 8] = super_stack[super_sp - 1][i];
        }
        uint32_t out[16];
        b3_compress(B3_IV, pblk, 0ULL, 64U, FLAG_PARENT, out);
        for (int i = 0; i < 8; i++) {
            super_stack[super_sp - 2][i] = out[i];
        }
        super_sp -= 1;
        met.parent_merges += 1;
    }

    uint32_t super_blk[16];
    for (int i = 0; i < 8; i++) {
        super_blk[i] = super_stack[0][i];
        super_blk[i + 8] = super_stack[1][i];
    }
    uint32_t super_out[16];
    b3_compress(B3_IV, super_blk, 0ULL, 64U, FLAG_PARENT | FLAG_ROOT, super_out);
    met.parent_merges += 1;

    for (int i = 0; i < 8; i++) {
        h = fnv64_u32(h, super_out[i]);
    }

    printf("crypto_blake3_merkle_tree scale=%d payloads=%d chunks=%lld leaf_blocks=%lld parent_merges=%lld bytes=%lld\n",
           scale,
           n_msgs,
           (long long)met.chunks_hashed,
           (long long)met.leaf_blocks,
           (long long)met.parent_merges,
           (long long)met.bytes_hashed);
    printf("result payload0_b3=");
    print_digest_hex(first_root);
    printf(" super_root=");
    print_digest_hex(super_out);
    printf(" fnv64=%08x%08x\n", h.hi, h.lo);
    return 0;
}
