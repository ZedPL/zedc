#include <stdint.h>
#include <stdio.h>

static const uint32_t B3_IV[8] = {
    0x6A09E667U, 0xBB67AE85U, 0x3C6EF372U, 0xA54FF53AU,
    0x510E527FU, 0x9B05688CU, 0x1F83D9ABU, 0x5BE0CD19U
};

static const int B3_PERM[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

enum {
    FLAG_CHUNK_START = 1U,
    FLAG_CHUNK_END = 2U,
    FLAG_PARENT = 4U,
    FLAG_ROOT = 8U,
    NUM_MSGS = 64
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t chunks;
    int64_t leaf_blocks;
    int64_t parent_merges;
    int64_t bytes_hashed;
} BenchMetrics;

static void build_sched(int sched[7][16]) {
    for (int i = 0; i < 16; i++) {
        sched[0][i] = i;
    }
    for (int r = 0; r < 6; r++) {
        for (int i = 0; i < 16; i++) {
            sched[r + 1][i] = sched[r][B3_PERM[i]];
        }
    }
}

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
    const int sched[7][16],
    uint64_t ctr,
    uint32_t blen,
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
    v[12] = (uint32_t)(ctr & 0xFFFFFFFFULL);
    v[13] = (uint32_t)(ctr >> 32U);
    v[14] = blen;
    v[15] = flags;

    for (int r = 0; r < 7; r++) {
        const int *s = sched[r];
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

static void fill_block(uint32_t m[16], int mode, int seed, int byte_off, int blen) {
    for (int w = 0; w < 16; w++) {
        int off = w * 4;
        uint32_t word = 0U;
        for (int k = 0; k < 4; k++) {
            int pos = off + k;
            uint32_t b = 0U;
            if (pos < blen) {
                int idx = byte_off + pos;
                if (mode == 0) {
                    b = (uint32_t)(idx % 251);
                } else {
                    b = (uint32_t)(((seed + idx) * 73 + 17) & 0xFF);
                }
            }
            word |= b << (uint32_t)(k * 8);
        }
        m[w] = word;
    }
}

static void b3_hash_stream(
    const int sched[7][16],
    int mode,
    int seed,
    int msg_len,
    uint32_t xof_out[16],
    BenchMetrics *met
) {
    uint32_t stack[54][8];
    int sp = 0;
    uint32_t root_cv[8];
    uint32_t root_blk[16];
    uint64_t root_ctr = 0ULL;
    uint32_t root_blen = 0U;
    uint32_t root_flags = 0U;

    if (msg_len == 0) {
        uint32_t m[16];
        for (int i = 0; i < 16; i++) {
            m[i] = 0U;
        }
        for (int i = 0; i < 8; i++) {
            root_cv[i] = B3_IV[i];
        }
        for (int i = 0; i < 16; i++) {
            root_blk[i] = m[i];
        }
        root_ctr = 0ULL;
        root_blen = 0U;
        root_flags = FLAG_CHUNK_START | FLAG_CHUNK_END | FLAG_ROOT;
        if (met != NULL) {
            met->chunks += 1;
            met->leaf_blocks += 1;
        }
    } else {
        int n_chunks = (msg_len + 1023) / 1024;
        for (int c = 0; c < n_chunks; c++) {
            int c_off = c * 1024;
            int c_rem = msg_len - c_off;
            int c_len = (c_rem < 1024) ? c_rem : 1024;
            int n_blks = (c_len + 63) / 64;
            uint32_t cv[8];
            for (int i = 0; i < 8; i++) {
                cv[i] = B3_IV[i];
            }
            for (int b = 0; b < n_blks; b++) {
                int b_off = c_off + b * 64;
                int b_rem = c_len - b * 64;
                int blen = (b_rem < 64) ? b_rem : 64;
                uint32_t m[16];
                fill_block(m, mode, seed, b_off, blen);
                uint32_t fl = ((b == 0) ? FLAG_CHUNK_START : 0U)
                            | ((b == n_blks - 1) ? FLAG_CHUNK_END : 0U);
                if (n_chunks == 1 && b == n_blks - 1) {
                    for (int i = 0; i < 8; i++) {
                        root_cv[i] = cv[i];
                    }
                    for (int i = 0; i < 16; i++) {
                        root_blk[i] = m[i];
                    }
                    root_ctr = (uint64_t)c;
                    root_blen = (uint32_t)blen;
                    root_flags = fl | FLAG_ROOT;
                } else {
                    uint32_t out[16];
                    b3_compress(cv, m, sched, (uint64_t)c, (uint32_t)blen, fl, out);
                    for (int i = 0; i < 8; i++) {
                        cv[i] = out[i];
                    }
                }
                if (met != NULL) {
                    met->leaf_blocks += 1;
                }
            }
            if (met != NULL) {
                met->chunks += 1;
            }
            if (n_chunks == 1) {
                break;
            }
            int total = c + 1;
            int is_last_chunk = (c == n_chunks - 1);
            while ((total & 1) == 0) {
                sp -= 1;
                uint32_t pblk[16];
                for (int i = 0; i < 8; i++) {
                    pblk[i] = stack[sp][i];
                    pblk[i + 8] = cv[i];
                }
                if (is_last_chunk && sp == 0) {
                    for (int i = 0; i < 8; i++) {
                        root_cv[i] = B3_IV[i];
                    }
                    for (int i = 0; i < 16; i++) {
                        root_blk[i] = pblk[i];
                    }
                    root_ctr = 0ULL;
                    root_blen = 64U;
                    root_flags = FLAG_PARENT | FLAG_ROOT;
                    if (met != NULL) {
                        met->parent_merges += 1;
                    }
                    sp = -1;
                    break;
                }
                uint32_t out[16];
                b3_compress(B3_IV, pblk, sched, 0ULL, 64U, FLAG_PARENT, out);
                for (int i = 0; i < 8; i++) {
                    cv[i] = out[i];
                }
                if (met != NULL) {
                    met->parent_merges += 1;
                }
                total >>= 1;
            }
            if (sp >= 0) {
                for (int i = 0; i < 8; i++) {
                    stack[sp][i] = cv[i];
                }
                sp += 1;
            }
        }
        while (sp > 1) {
            uint32_t pblk[16];
            for (int i = 0; i < 8; i++) {
                pblk[i] = stack[sp - 2][i];
                pblk[i + 8] = stack[sp - 1][i];
            }
            sp -= 2;
            if (sp == 0) {
                for (int i = 0; i < 8; i++) {
                    root_cv[i] = B3_IV[i];
                }
                for (int i = 0; i < 16; i++) {
                    root_blk[i] = pblk[i];
                }
                root_ctr = 0ULL;
                root_blen = 64U;
                root_flags = FLAG_PARENT | FLAG_ROOT;
                if (met != NULL) {
                    met->parent_merges += 1;
                }
                break;
            }
            uint32_t out[16];
            b3_compress(B3_IV, pblk, sched, 0ULL, 64U, FLAG_PARENT, out);
            for (int i = 0; i < 8; i++) {
                stack[sp][i] = out[i];
            }
            sp += 1;
            if (met != NULL) {
                met->parent_merges += 1;
            }
        }
    }

    if (met != NULL) {
        met->bytes_hashed += msg_len;
    }
    b3_compress(root_cv, root_blk, sched, root_ctr, root_blen, root_flags, xof_out);
}

static int digest_eq_le(const uint32_t d[8], const uint32_t exp_w[8]) {
    for (int i = 0; i < 8; i++) {
        if (d[i] != exp_w[i]) {
            return 0;
        }
    }
    return 1;
}

static int run_kats(const int sched[7][16]) {
    static const uint32_t KAT0[8] = {
        0xb94913afU, 0xa6a1f9f5U, 0xea4d40a0U, 0x49c9dc36U,
        0xc925cb9bU, 0xb712c1adU, 0xca939accU, 0x62321fe4U
    };
    static const uint32_t KAT1024[8] = {
        0x39472142U, 0x06a495f0U, 0xde83fcf3U, 0x4a7489b8U,
        0x31f80dc0U, 0x55aa0dc1U, 0x125d9b18U, 0xf75a851cU
    };
    static const uint32_t KAT2049[8] = {
        0xf4724d5fU, 0x825f7a0dU, 0xb2a25cb1U, 0xe31d4be4U,
        0xc486efc2U, 0x1a5cc926U, 0x9587b6f0U, 0x30305622U
    };

    uint32_t out[16];
    int ok = 0;
    b3_hash_stream(sched, 0, 0, 0, out, NULL);
    ok += digest_eq_le(out, KAT0);
    b3_hash_stream(sched, 0, 0, 1024, out, NULL);
    ok += digest_eq_le(out, KAT1024);
    b3_hash_stream(sched, 0, 0, 2049, out, NULL);
    ok += digest_eq_le(out, KAT2049);
    return ok;
}

static void print_digest_hex(const uint32_t d[8]) {
    for (int i = 0; i < 8; i++) {
        uint32_t w = d[i];
        printf("%02x%02x%02x%02x",
               w & 0xFFU,
               (w >> 8U) & 0xFFU,
               (w >> 16U) & 0xFFU,
               (w >> 24U) & 0xFFU);
    }
}

int main(void) {
    int sched[7][16];
    build_sched(sched);

    int kat_ok = run_kats(sched);

    BenchMetrics met = {0, 0, 0, 0};
    Hash64 h = {0xCBF29CE4U, 0x84222325U};
    uint32_t first_root[8] = {0};
    uint32_t super_stack[32][8];
    int super_sp = 0;

    for (int p = 0; p < NUM_MSGS; p++) {
        int base_chunks = 32 + ((p * 29 + 11) % 97);
        int tail_bytes = (p * 197 + 13) % 1024;
        int msg_len = base_chunks * 1024 + tail_bytes;
        int seed = p * 997 + 23100;
        uint32_t xof[16];
        b3_hash_stream(sched, 1, seed, msg_len, xof, &met);
        if (p == 0) {
            for (int i = 0; i < 8; i++) {
                first_root[i] = xof[i];
            }
        }
        for (int i = 0; i < 16; i++) {
            h = fnv64_u32(h, xof[i]);
        }

        uint32_t cur[8];
        for (int i = 0; i < 8; i++) {
            cur[i] = xof[i];
        }
        int total = p + 1;
        while ((total & 1) == 0 && !(p == NUM_MSGS - 1 && super_sp == 1)) {
            super_sp -= 1;
            uint32_t pblk[16];
            for (int i = 0; i < 8; i++) {
                pblk[i] = super_stack[super_sp][i];
                pblk[i + 8] = cur[i];
            }
            uint32_t out[16];
            b3_compress(B3_IV, pblk, sched, 0ULL, 64U, FLAG_PARENT, out);
            for (int i = 0; i < 8; i++) {
                cur[i] = out[i];
            }
            met.parent_merges += 1;
            total >>= 1;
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
        b3_compress(B3_IV, pblk, sched, 0ULL, 64U, FLAG_PARENT, out);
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
    b3_compress(B3_IV, super_blk, sched, 0ULL, 64U, FLAG_PARENT | FLAG_ROOT, super_out);
    met.parent_merges += 1;

    for (int i = 0; i < 8; i++) {
        h = fnv64_u32(h, super_out[i]);
    }
    h = fnv64_u32(h, (uint32_t)kat_ok);

    int ok = (kat_ok == 3) ? 1 : 0;
    printf("crypto_blake3_merkle msgs=%d chunks=%lld leaf_blocks=%lld "
           "parent_merges=%lld bytes=%lld kat_ok=%d ok=%d\n",
           NUM_MSGS,
           (long long)met.chunks,
           (long long)met.leaf_blocks,
           (long long)met.parent_merges,
           (long long)met.bytes_hashed,
           kat_ok,
           ok);
    printf("result msg0_b3=");
    print_digest_hex(first_root);
    printf(" super_root=");
    print_digest_hex(super_out);
    printf(" fnv64=%08x%08x\n", h.hi, h.lo);
    return ok ? 0 : 1;
}
