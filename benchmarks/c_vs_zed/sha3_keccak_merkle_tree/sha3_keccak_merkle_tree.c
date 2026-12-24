/*
 * Deterministic NIST FIPS 202 SHA3-256 (Keccak-f[1600]) + Sparse Binary Merkle Tree
 * Root Computation, Inclusion/Non-Inclusion Proof Generation, and Batch Verification.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SMT_DEPTH 16
#define LEAVES_PER_TREE 64
#define NONINC_PER_TREE 16
#define MAX_NODES (1 + LEAVES_PER_TREE * SMT_DEPTH + 4)

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64Pair;

typedef struct {
    uint32_t root[8];
    int kat_pass;
    int verified_inc;
    int verified_noninc;
    int rejected_tamper;
    U64Pair fnv;
} BenchResult;

static void gen_keccak_rc(uint32_t rc[48]) {
    uint32_t lfsr = 1u;
    for (int ir = 0; ir < 24; ir++) {
        uint32_t lo = 0u;
        uint32_t hi = 0u;
        for (int j = 0; j < 7; j++) {
            int bp = (1 << j) - 1;
            if ((lfsr & 1u) != 0u) {
                if (bp < 32) {
                    lo |= (1u << bp);
                } else {
                    hi |= (1u << (bp - 32));
                }
            }
            lfsr = ((lfsr << 1) ^ ((lfsr & 0x80u) != 0u ? 0x71u : 0u)) & 0xFFu;
        }
        rc[2 * ir] = lo;
        rc[2 * ir + 1] = hi;
    }
}

static void rotl64_pair(uint32_t lo, uint32_t hi, int r, uint32_t *out_lo, uint32_t *out_hi) {
    if (r == 0) {
        *out_lo = lo;
        *out_hi = hi;
    } else if (r == 32) {
        *out_lo = hi;
        *out_hi = lo;
    } else if (r < 32) {
        int s = r;
        *out_lo = (lo << s) | (hi >> (32 - s));
        *out_hi = (hi << s) | (lo >> (32 - s));
    } else {
        int s = r - 32;
        *out_lo = (hi << s) | (lo >> (32 - s));
        *out_hi = (lo << s) | (hi >> (32 - s));
    }
}

static void keccak_f1600(uint32_t st[50], const uint32_t rc[48]) {
    uint32_t c_lo[5], c_hi[5];
    uint32_t t_lo[5], t_hi[5];
    for (int ir = 0; ir < 24; ir++) {
        /* Theta */
        for (int x = 0; x < 5; x++) {
            c_lo[x] = st[2 * x] ^ st[2 * (x + 5)] ^ st[2 * (x + 10)] ^ st[2 * (x + 15)] ^
                      st[2 * (x + 20)];
            c_hi[x] = st[2 * x + 1] ^ st[2 * (x + 5) + 1] ^ st[2 * (x + 10) + 1] ^
                      st[2 * (x + 15) + 1] ^ st[2 * (x + 20) + 1];
        }
        for (int x = 0; x < 5; x++) {
            int xm1 = (x + 4) % 5;
            int xp1 = (x + 1) % 5;
            uint32_t rlo, rhi;
            rotl64_pair(c_lo[xp1], c_hi[xp1], 1, &rlo, &rhi);
            uint32_t dlo = c_lo[xm1] ^ rlo;
            uint32_t dhi = c_hi[xm1] ^ rhi;
            for (int y = 0; y < 5; y++) {
                int idx = 2 * (x + 5 * y);
                st[idx] ^= dlo;
                st[idx + 1] ^= dhi;
            }
        }
        /* Rho and Pi */
        uint32_t cur_lo = st[2];
        uint32_t cur_hi = st[3];
        int px = 1;
        int py = 0;
        for (int t = 0; t < 24; t++) {
            int rot = (((t + 1) * (t + 2)) / 2) % 64;
            int nx = py;
            int ny = (2 * px + 3 * py) % 5;
            int j = nx + 5 * ny;
            uint32_t tmp_lo = st[2 * j];
            uint32_t tmp_hi = st[2 * j + 1];
            uint32_t rlo, rhi;
            rotl64_pair(cur_lo, cur_hi, rot, &rlo, &rhi);
            st[2 * j] = rlo;
            st[2 * j + 1] = rhi;
            cur_lo = tmp_lo;
            cur_hi = tmp_hi;
            px = nx;
            py = ny;
        }
        /* Chi */
        for (int y = 0; y < 5; y++) {
            int base = 5 * y;
            for (int x = 0; x < 5; x++) {
                t_lo[x] = st[2 * (base + x)];
                t_hi[x] = st[2 * (base + x) + 1];
            }
            for (int x = 0; x < 5; x++) {
                int x1 = (x + 1) % 5;
                int x2 = (x + 2) % 5;
                st[2 * (base + x)] = t_lo[x] ^ ((~t_lo[x1]) & t_lo[x2]);
                st[2 * (base + x) + 1] = t_hi[x] ^ ((~t_hi[x1]) & t_hi[x2]);
            }
        }
        /* Iota */
        st[0] ^= rc[2 * ir];
        st[1] ^= rc[2 * ir + 1];
    }
}

static void sha3_pair(uint32_t out[8], const uint32_t *left, const uint32_t *right,
                      const uint32_t rc[48]) {
    uint32_t st[50];
    memset(st, 0, sizeof(st));
    st[0] = 1u;
    for (int i = 0; i < 8; i++) {
        st[1 + i] = left[i];
        st[9 + i] = right[i];
    }
    st[17] = 0x00000006u;
    st[33] = 0x80000000u;
    keccak_f1600(st, rc);
    memcpy(out, st, 8 * sizeof(uint32_t));
}

static uint32_t payload_word(int tree_idx, int key, int w) {
    uint32_t x = (uint32_t)((tree_idx * 1009 + key * 37 + w * 131 + 17) & 0xFFFFFF);
    uint32_t a = (x * 2654435761u) ^ 0x9E3779B9u;
    uint32_t b = ((a >> 16) ^ a) * 0x45D9F3Bu;
    return b ^ (b >> 16);
}

static void sha3_leaf(uint32_t out[8], int tree_idx, int key, const uint32_t rc[48]) {
    uint32_t st[50];
    memset(st, 0, sizeof(st));
    /* Block 0: domain=0, key, payload[0..31] */
    st[0] = 0u;
    st[1] = (uint32_t)key;
    for (int w = 0; w < 32; w++) {
        st[2 + w] = payload_word(tree_idx, key, w);
    }
    keccak_f1600(st, rc);
    /* Block 1: payload[32..39], pad 0x06 at word 8, 0x80 at byte 135 (word 33) */
    for (int w = 0; w < 8; w++) {
        st[w] ^= payload_word(tree_idx, key, 32 + w);
    }
    st[8] ^= 0x00000006u;
    st[33] ^= 0x80000000u;
    keccak_f1600(st, rc);
    memcpy(out, st, 8 * sizeof(uint32_t));
}

static int digest_eq(const uint32_t *a, const uint32_t *b) {
    for (int i = 0; i < 8; i++) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static int run_kat(const uint32_t rc[48]) {
    static const uint32_t exp_empty[8] = {
        0xf8c6ffa7u, 0x66d71ebfu, 0x5647c151u, 0x62d661a0u,
        0x4dff80f5u, 0xfa493be4u, 0x4b0ad882u, 0x4a43f880u,
    };
    static const uint32_t exp_abc[8] = {
        0xa75d983au, 0xb225e24fu, 0x2d175c04u, 0xbd90d36bu,
        0x6e085f85u, 0x5b529d3eu, 0x45e2bf46u, 0x32154311u,
    };
    uint32_t st[50];
    memset(st, 0, sizeof(st));
    st[0] = 0x00000006u;
    st[33] = 0x80000000u;
    keccak_f1600(st, rc);
    if (!digest_eq(st, exp_empty)) {
        return 0;
    }
    memset(st, 0, sizeof(st));
    st[0] = 0x06636261u;
    st[33] = 0x80000000u;
    keccak_f1600(st, rc);
    return digest_eq(st, exp_abc) ? 1 : 0;
}

static U64Pair fnv_byte(U64Pair h, uint32_t b) {
    uint64_t v = (((uint64_t)h.hi << 32) | (uint64_t)h.lo) ^ (uint64_t)(b & 0xFFu);
    v *= 1099511628211ULL;
    U64Pair out = {(uint32_t)(v >> 32), (uint32_t)(v & 0xFFFFFFFFu)};
    return out;
}

static U64Pair fnv_u32(U64Pair h, uint32_t w) {
    h = fnv_byte(h, w & 0xFFu);
    h = fnv_byte(h, (w >> 8) & 0xFFu);
    h = fnv_byte(h, (w >> 16) & 0xFFu);
    h = fnv_byte(h, (w >> 24) & 0xFFu);
    return h;
}

static U64Pair fnv_digest(U64Pair h, const uint32_t d[8]) {
    for (int i = 0; i < 8; i++) {
        h = fnv_u32(h, d[i]);
    }
    return h;
}

static int smt_key(int tree_idx, int idx) {
    return (idx * 40503 + 12345 + tree_idx * 13107) & 0xFFFF;
}

static int verify_proof(int key, const uint32_t leaf[8], const uint32_t proof[SMT_DEPTH * 8],
                        const uint32_t root[8], const uint32_t rc[48], uint32_t *out_w0) {
    uint32_t cur[8];
    uint32_t nxt[8];
    memcpy(cur, leaf, 8 * sizeof(uint32_t));
    for (int lvl = 0; lvl < SMT_DEPTH; lvl++) {
        int bit = (key >> lvl) & 1;
        const uint32_t *sib = &proof[lvl * 8];
        if (bit == 0) {
            sha3_pair(nxt, cur, sib, rc);
        } else {
            sha3_pair(nxt, sib, cur, rc);
        }
        memcpy(cur, nxt, 8 * sizeof(uint32_t));
    }
    *out_w0 = cur[0];
    return digest_eq(cur, root);
}

static void extract_proof(int key, const int left_c[MAX_NODES], const int right_c[MAX_NODES],
                          const uint32_t hashes[MAX_NODES * 8],
                          const uint32_t empty_h[(SMT_DEPTH + 1) * 8],
                          uint32_t proof[SMT_DEPTH * 8]) {
    int cur = 1;
    for (int lvl = SMT_DEPTH; lvl >= 1; lvl--) {
        if (cur == 0) {
            memcpy(&proof[(lvl - 1) * 8], &empty_h[(lvl - 1) * 8], 8 * sizeof(uint32_t));
        } else {
            int bit = (key >> (lvl - 1)) & 1;
            int sib = (bit == 0) ? right_c[cur] : left_c[cur];
            const uint32_t *sh = (sib == 0) ? &empty_h[(lvl - 1) * 8] : &hashes[sib * 8];
            memcpy(&proof[(lvl - 1) * 8], sh, 8 * sizeof(uint32_t));
            cur = (bit == 0) ? left_c[cur] : right_c[cur];
        }
    }
}

static BenchResult run_benchmark(int scale) {
    uint32_t rc[48];
    gen_keccak_rc(rc);

    BenchResult res;
    memset(&res, 0, sizeof(res));
    res.kat_pass = run_kat(rc);
    res.fnv.hi = 0xCBF29CE4u;
    res.fnv.lo = 0x84222325u;

    uint32_t empty_h[(SMT_DEPTH + 1) * 8];
    memset(empty_h, 0, 8 * sizeof(uint32_t));
    for (int lvl = 1; lvl <= SMT_DEPTH; lvl++) {
        sha3_pair(&empty_h[lvl * 8], &empty_h[(lvl - 1) * 8], &empty_h[(lvl - 1) * 8], rc);
    }

    int left_c[MAX_NODES];
    int right_c[MAX_NODES];
    uint32_t hashes[MAX_NODES * 8];
    uint32_t leaf_hashes[LEAVES_PER_TREE * 8];
    uint32_t proof[SMT_DEPTH * 8];
    int path[SMT_DEPTH + 1];

    for (int t = 0; t < scale; t++) {
        memset(left_c, 0, sizeof(left_c));
        memset(right_c, 0, sizeof(right_c));
        int node_cnt = 1;

        for (int i = 0; i < LEAVES_PER_TREE; i++) {
            int key = smt_key(t, i);
            sha3_leaf(&leaf_hashes[i * 8], t, key, rc);
            int cur = 1;
            for (int lvl = SMT_DEPTH; lvl >= 1; lvl--) {
                path[lvl] = cur;
                int bit = (key >> (lvl - 1)) & 1;
                int nxt = (bit == 0) ? left_c[cur] : right_c[cur];
                if (nxt == 0) {
                    node_cnt++;
                    nxt = node_cnt;
                    if (bit == 0) {
                        left_c[cur] = nxt;
                    } else {
                        right_c[cur] = nxt;
                    }
                }
                cur = nxt;
            }
            memcpy(&hashes[cur * 8], &leaf_hashes[i * 8], 8 * sizeof(uint32_t));
            for (int lvl = 1; lvl <= SMT_DEPTH; lvl++) {
                int nd = path[lvl];
                int lc = left_c[nd];
                int rci = right_c[nd];
                const uint32_t *lh = (lc == 0) ? &empty_h[(lvl - 1) * 8] : &hashes[lc * 8];
                const uint32_t *rh = (rci == 0) ? &empty_h[(lvl - 1) * 8] : &hashes[rci * 8];
                sha3_pair(&hashes[nd * 8], lh, rh, rc);
            }
        }

        const uint32_t *tree_root = &hashes[8];
        if (t == 0) {
            memcpy(res.root, tree_root, 8 * sizeof(uint32_t));
        } else {
            uint32_t chained[8];
            sha3_pair(chained, res.root, tree_root, rc);
            memcpy(res.root, chained, 8 * sizeof(uint32_t));
        }
        res.fnv = fnv_digest(res.fnv, tree_root);

        for (int i = 0; i < LEAVES_PER_TREE; i++) {
            int key = smt_key(t, i);
            extract_proof(key, left_c, right_c, hashes, empty_h, proof);
            uint32_t w0 = 0u;
            if (verify_proof(key, &leaf_hashes[i * 8], proof, tree_root, rc, &w0)) {
                res.verified_inc++;
            }
            res.fnv = fnv_u32(res.fnv, w0);
            if ((i & 3) == 3) {
                proof[0] ^= 1u;
                uint32_t tw0 = 0u;
                if (!verify_proof(key, &leaf_hashes[i * 8], proof, tree_root, rc, &tw0)) {
                    res.rejected_tamper++;
                }
                res.fnv = fnv_u32(res.fnv, tw0);
            }
        }

        for (int j = 0; j < NONINC_PER_TREE; j++) {
            int key = smt_key(t, LEAVES_PER_TREE + j);
            extract_proof(key, left_c, right_c, hashes, empty_h, proof);
            uint32_t w0 = 0u;
            if (verify_proof(key, &empty_h[0], proof, tree_root, rc, &w0)) {
                res.verified_noninc++;
            }
            res.fnv = fnv_u32(res.fnv, w0);
        }
    }

    res.fnv = fnv_digest(res.fnv, res.root);
    return res;
}

static void print_digest_hex(const uint32_t d[8]) {
    for (int i = 0; i < 8; i++) {
        uint32_t w = d[i];
        printf("%02x%02x%02x%02x", w & 0xFFu, (w >> 8) & 0xFFu, (w >> 16) & 0xFFu,
               (w >> 24) & 0xFFu);
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    BenchResult st = run_benchmark(scale);
    printf("sha3_keccak_merkle_tree scale=%d trees=%d leaves=%d depth=%d kat_pass=%d\n", scale,
           scale, scale * LEAVES_PER_TREE, SMT_DEPTH, st.kat_pass);
    printf("result root=");
    print_digest_hex(st.root);
    printf(" verified_inc=%d verified_noninc=%d rejected_tamper=%d fnv64=%08x%08x\n",
           st.verified_inc, st.verified_noninc, st.rejected_tamper, st.fnv.hi, st.fnv.lo);
    int ok = (st.kat_pass == 1 && st.verified_inc == scale * LEAVES_PER_TREE &&
              st.verified_noninc == scale * NONINC_PER_TREE &&
              st.rejected_tamper == scale * (LEAVES_PER_TREE / 4));
    return ok ? 0 : 1;
}
