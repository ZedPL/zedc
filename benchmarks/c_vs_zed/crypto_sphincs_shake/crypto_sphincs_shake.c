/*
 * Deterministic Post-Quantum SPHINCS+ (SLH-DSA-SHAKE-128) Benchmark (C99).
 *
 * Implements NIST FIPS 202 SHAKE256 (split-32 Keccak-f[1600]), FIPS 205 tweakable
 * hashes (PRF, F, H, T_l, H_msg), WOTS+ (w=16, len=35), FORS (k=8, a=4), and a
 * 2-layer XMSS hypertree (h'=2, d=2). Verifies SHAKE256 KATs, runs keygen, signing,
 * verification, and FORS/WOTS+ tamper rejection across `scale` chained epochs, and
 * folds a 64-bit FNV-1a verification checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum {
    N_WORDS = 4,
    ADRS_WORDS = 8,
    WOTS_LEN1 = 32,
    WOTS_LEN2 = 3,
    WOTS_LEN = 35,
    FORS_K = 8,
    FORS_A = 4,
    FORS_T = 16,
    XMSS_H = 2,
    XMSS_L = 4,
    HT_D = 2,
    ADRS_WOTS_HASH = 0,
    ADRS_WOTS_PK = 1,
    ADRS_TREE = 2,
    ADRS_FORS_TREE = 3,
    ADRS_FORS_ROOTS = 4,
    ADRS_WOTS_PRF = 5,
    ADRS_FORS_PRF = 6
};

typedef struct {
    uint32_t root[4];
    int kat_pass;
    int sig_verified;
    int tamper_rejected;
    uint64_t fnv;
} BenchResult;

typedef struct {
    uint32_t r_rand[4];
    uint32_t fors_sk[FORS_K * 4];
    uint32_t fors_auth[FORS_K * FORS_A * 4];
    uint32_t l0_sig[WOTS_LEN * 4];
    uint32_t l0_auth[XMSS_H * 4];
    uint32_t l1_sig[WOTS_LEN * 4];
    uint32_t l1_auth[XMSS_H * 4];
} SphincsSig;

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
            lfsr = ((lfsr << 1) ^ ((lfsr & 128u) ? 113u : 0u)) & 255u;
        }
        rc[2 * ir] = lo;
        rc[2 * ir + 1] = hi;
    }
}

static inline uint32_t rotl_half(uint32_t a, uint32_t b, int s) {
    return ((a & (0xFFFFFFFFu >> s)) << s) | (b >> (32 - s));
}

static inline uint32_t rotl_lo(uint32_t lo, uint32_t hi, int r) {
    if (r == 0) return lo;
    if (r == 32) return hi;
    return (r < 32) ? rotl_half(lo, hi, r) : rotl_half(hi, lo, r - 32);
}

static inline uint32_t rotl_hi(uint32_t lo, uint32_t hi, int r) {
    if (r == 0) return hi;
    if (r == 32) return lo;
    return (r < 32) ? rotl_half(hi, lo, r) : rotl_half(lo, hi, r - 32);
}

static void keccak_f1600(uint32_t w[50], const uint32_t rc[48]) {
    uint32_t c[10];
    uint32_t b[10];
    for (int ir = 0; ir < 24; ir++) {
        for (int x = 0; x < 5; x++) {
            c[2 * x] = w[2 * x] ^ w[2 * (x + 5)] ^ w[2 * (x + 10)] ^ w[2 * (x + 15)] ^
                       w[2 * (x + 20)];
            c[2 * x + 1] = w[2 * x + 1] ^ w[2 * (x + 5) + 1] ^ w[2 * (x + 10) + 1] ^
                           w[2 * (x + 15) + 1] ^ w[2 * (x + 20) + 1];
        }
        for (int x = 0; x < 5; x++) {
            int xm1 = (x + 4) % 5;
            int xp1 = (x + 1) % 5;
            uint32_t pl = c[2 * xp1];
            uint32_t ph = c[2 * xp1 + 1];
            uint32_t dl = c[2 * xm1] ^ rotl_lo(pl, ph, 1);
            uint32_t dh = c[2 * xm1 + 1] ^ rotl_hi(pl, ph, 1);
            for (int y = 0; y < 5; y++) {
                int idx = 2 * (x + 5 * y);
                w[idx] ^= dl;
                w[idx + 1] ^= dh;
            }
        }
        uint32_t clo = w[2];
        uint32_t chi = w[3];
        int px = 1;
        int py = 0;
        for (int t = 0; t < 24; t++) {
            int rot = ((t + 1) * (t + 2) / 2) % 64;
            int nx = py;
            int ny = (2 * px + 3 * py) % 5;
            int j = nx + 5 * ny;
            uint32_t tlo = w[2 * j];
            uint32_t thi = w[2 * j + 1];
            w[2 * j] = rotl_lo(clo, chi, rot);
            w[2 * j + 1] = rotl_hi(clo, chi, rot);
            clo = tlo;
            chi = thi;
            px = nx;
            py = ny;
        }
        for (int y = 0; y < 5; y++) {
            int base = 5 * y;
            for (int x = 0; x < 5; x++) {
                b[2 * x] = w[2 * (base + x)];
                b[2 * x + 1] = w[2 * (base + x) + 1];
            }
            for (int x = 0; x < 5; x++) {
                int x1 = (x + 1) % 5;
                int x2 = (x + 2) % 5;
                w[2 * (base + x)] = b[2 * x] ^ ((~b[2 * x1]) & b[2 * x2]);
                w[2 * (base + x) + 1] = b[2 * x + 1] ^ ((~b[2 * x1 + 1]) & b[2 * x2 + 1]);
            }
        }
        w[0] ^= rc[2 * ir];
        w[1] ^= rc[2 * ir + 1];
    }
}

static void shake256_thash(uint32_t out[4], const uint32_t pk_seed[4], const uint32_t adrs[8],
                           const uint32_t *msg, int m_words, const uint32_t rc[48]) {
    uint32_t w[50];
    memset(w, 0, sizeof(w));
    for (int i = 0; i < 4; i++) w[i] = pk_seed[i];
    for (int i = 0; i < 8; i++) w[4 + i] = adrs[i];
    int pos = 12;
    for (int i = 0; i < m_words; i++) {
        w[pos] ^= msg[i];
        pos++;
        if (pos == 34) {
            keccak_f1600(w, rc);
            pos = 0;
        }
    }
    w[pos] ^= 31u;
    w[33] ^= 2147483648u;
    keccak_f1600(w, rc);
    for (int i = 0; i < 4; i++) out[i] = w[i];
}

static void shake256_h(uint32_t out[4], const uint32_t pk_seed[4], const uint32_t adrs[8],
                       const uint32_t left[4], const uint32_t right[4], const uint32_t rc[48]) {
    uint32_t w[50];
    memset(w, 0, sizeof(w));
    for (int i = 0; i < 4; i++) w[i] = pk_seed[i];
    for (int i = 0; i < 8; i++) w[4 + i] = adrs[i];
    for (int i = 0; i < 4; i++) w[12 + i] = left[i];
    for (int i = 0; i < 4; i++) w[16 + i] = right[i];
    w[20] = 31u;
    w[33] = 2147483648u;
    keccak_f1600(w, rc);
    for (int i = 0; i < 4; i++) out[i] = w[i];
}

static void shake256_hmsg(uint32_t out[8], const uint32_t r_rand[4], const uint32_t pk_seed[4],
                          const uint32_t pk_root[4], const uint32_t msg[16],
                          const uint32_t rc[48]) {
    uint32_t w[50];
    memset(w, 0, sizeof(w));
    for (int i = 0; i < 4; i++) w[i] = r_rand[i];
    for (int i = 0; i < 4; i++) w[4 + i] = pk_seed[i];
    for (int i = 0; i < 4; i++) w[8 + i] = pk_root[i];
    for (int i = 0; i < 16; i++) w[12 + i] = msg[i];
    w[28] = 31u;
    w[33] = 2147483648u;
    keccak_f1600(w, rc);
    for (int i = 0; i < 8; i++) out[i] = w[i];
}

static int eq_words(const uint32_t *a, const uint32_t *b, int n) {
    for (int i = 0; i < n; i++) {
        if (a[i] != b[i]) return 0;
    }
    return 1;
}

static int run_kat(const uint32_t rc[48]) {
    static const uint32_t exp_e[8] = {
        735951174u, 328050699u, 3946789667u, 619396724u,
        3931295039u, 2182854754u, 1680280757u, 796317038u
    };
    static const uint32_t exp_a[8] = {
        1617310536u, 2007523347u, 140732444u, 1293009932u,
        809874573u, 4007784952u, 938120271u, 962038759u
    };
    uint32_t w[50];
    memset(w, 0, sizeof(w));
    w[0] = 31u;
    w[33] = 2147483648u;
    keccak_f1600(w, rc);
    int ok1 = eq_words(w, exp_e, 8);
    memset(w, 0, sizeof(w));
    w[0] = 526606945u;
    w[33] = 2147483648u;
    keccak_f1600(w, rc);
    return (ok1 && eq_words(w, exp_a, 8)) ? 1 : 0;
}

static void wots_digits(const uint32_t msg[4], int digits[WOTS_LEN]) {
    int csum = 0;
    for (int i = 0; i < WOTS_LEN1; i++) {
        int d = (int)((msg[i / 8] >> ((i % 8) * 4)) & 15u);
        digits[i] = d;
        csum += 15 - d;
    }
    digits[32] = (csum >> 8) & 15;
    digits[33] = (csum >> 4) & 15;
    digits[34] = csum & 15;
}

static void wots_chain(uint32_t cur[4], int start, int steps, const uint32_t pk_seed[4],
                       uint32_t adrs[8], const uint32_t rc[48]) {
    for (int s = 0; s < steps; s++) {
        adrs[6] = (uint32_t)(start + s);
        uint32_t nxt[4];
        shake256_thash(nxt, pk_seed, adrs, cur, 4, rc);
        memcpy(cur, nxt, 16);
    }
}

static void wots_pk_gen(uint32_t pk[4], const uint32_t sk_seed[4], const uint32_t pk_seed[4],
                        uint32_t layer, uint32_t tree, uint32_t kp, const uint32_t rc[48]) {
    uint32_t tmp[WOTS_LEN * 4];
    for (int c = 0; c < WOTS_LEN; c++) {
        uint32_t adrs[8] = {layer, tree, 0u, ADRS_WOTS_PRF, kp, (uint32_t)c, 0u, 0u};
        uint32_t cur[4];
        shake256_thash(cur, pk_seed, adrs, sk_seed, 4, rc);
        adrs[3] = ADRS_WOTS_HASH;
        wots_chain(cur, 0, 15, pk_seed, adrs, rc);
        memcpy(&tmp[c * 4], cur, 16);
    }
    uint32_t adrs_pk[8] = {layer, tree, 0u, ADRS_WOTS_PK, kp, 0u, 0u, 0u};
    shake256_thash(pk, pk_seed, adrs_pk, tmp, WOTS_LEN * 4, rc);
}

static void wots_sign(uint32_t sig[WOTS_LEN * 4], const uint32_t msg[4],
                      const uint32_t sk_seed[4], const uint32_t pk_seed[4], uint32_t layer,
                      uint32_t tree, uint32_t kp, const uint32_t rc[48]) {
    int digits[WOTS_LEN];
    wots_digits(msg, digits);
    for (int c = 0; c < WOTS_LEN; c++) {
        uint32_t adrs[8] = {layer, tree, 0u, ADRS_WOTS_PRF, kp, (uint32_t)c, 0u, 0u};
        uint32_t cur[4];
        shake256_thash(cur, pk_seed, adrs, sk_seed, 4, rc);
        adrs[3] = ADRS_WOTS_HASH;
        wots_chain(cur, 0, digits[c], pk_seed, adrs, rc);
        memcpy(&sig[c * 4], cur, 16);
    }
}

static void wots_pk_from_sig(uint32_t pk[4], const uint32_t sig[WOTS_LEN * 4],
                             const uint32_t msg[4], const uint32_t pk_seed[4], uint32_t layer,
                             uint32_t tree, uint32_t kp, const uint32_t rc[48]) {
    int digits[WOTS_LEN];
    uint32_t tmp[WOTS_LEN * 4];
    wots_digits(msg, digits);
    for (int c = 0; c < WOTS_LEN; c++) {
        uint32_t adrs[8] = {layer, tree, 0u, ADRS_WOTS_HASH, kp, (uint32_t)c, 0u, 0u};
        uint32_t cur[4];
        memcpy(cur, &sig[c * 4], 16);
        wots_chain(cur, digits[c], 15 - digits[c], pk_seed, adrs, rc);
        memcpy(&tmp[c * 4], cur, 16);
    }
    uint32_t adrs_pk[8] = {layer, tree, 0u, ADRS_WOTS_PK, kp, 0u, 0u, 0u};
    shake256_thash(pk, pk_seed, adrs_pk, tmp, WOTS_LEN * 4, rc);
}

static void xmss_build_tree(uint32_t nodes[28], const uint32_t sk_seed[4],
                            const uint32_t pk_seed[4], uint32_t layer, uint32_t tree,
                            const uint32_t rc[48]) {
    for (uint32_t kp = 0; kp < XMSS_L; kp++) {
        wots_pk_gen(&nodes[kp * 4], sk_seed, pk_seed, layer, tree, kp, rc);
    }
    for (uint32_t i = 0; i < 2; i++) {
        uint32_t adrs[8] = {layer, tree, 0u, ADRS_TREE, 0u, 1u, i, 0u};
        shake256_h(&nodes[(4 + i) * 4], pk_seed, adrs, &nodes[(2 * i) * 4],
                   &nodes[(2 * i + 1) * 4], rc);
    }
    uint32_t adrs_r[8] = {layer, tree, 0u, ADRS_TREE, 0u, 2u, 0u, 0u};
    shake256_h(&nodes[24], pk_seed, adrs_r, &nodes[16], &nodes[20], rc);
}

static void xmss_extract_auth(uint32_t auth[8], const uint32_t nodes[28], uint32_t leaf_idx) {
    uint32_t s0 = leaf_idx ^ 1u;
    uint32_t s1 = 4u + ((leaf_idx >> 1) ^ 1u);
    memcpy(&auth[0], &nodes[s0 * 4], 16);
    memcpy(&auth[4], &nodes[s1 * 4], 16);
}

static void xmss_root_from_auth(uint32_t root[4], const uint32_t leaf[4], uint32_t leaf_idx,
                                const uint32_t auth[8], const uint32_t pk_seed[4],
                                uint32_t layer, uint32_t tree, const uint32_t rc[48]) {
    uint32_t cur[4];
    uint32_t nxt[4];
    memcpy(cur, leaf, 16);
    for (uint32_t h = 0; h < XMSS_H; h++) {
        uint32_t bit = (leaf_idx >> h) & 1u;
        uint32_t idx = leaf_idx >> (h + 1);
        uint32_t adrs[8] = {layer, tree, 0u, ADRS_TREE, 0u, h + 1, idx, 0u};
        if (bit == 0u) {
            shake256_h(nxt, pk_seed, adrs, cur, &auth[h * 4], rc);
        } else {
            shake256_h(nxt, pk_seed, adrs, &auth[h * 4], cur, rc);
        }
        memcpy(cur, nxt, 16);
    }
    memcpy(root, cur, 16);
}

static void fors_sign(uint32_t fors_pk[4], uint32_t fors_sk[FORS_K * 4],
                      uint32_t fors_auth[FORS_K * FORS_A * 4], uint32_t d0,
                      const uint32_t sk_seed[4], const uint32_t pk_seed[4], uint32_t tree_idx,
                      uint32_t leaf_idx, const uint32_t rc[48]) {
    uint32_t roots[FORS_K * 4];
    uint32_t lvl[FORS_T * 4];
    for (uint32_t ti = 0; ti < FORS_K; ti++) {
        uint32_t idx = (d0 >> (ti * 4)) & 15u;
        uint32_t base = ti * FORS_T;
        for (uint32_t j = 0; j < FORS_T; j++) {
            uint32_t adrs[8] = {0u, tree_idx, 0u, ADRS_FORS_PRF, leaf_idx, 0u, base + j, 0u};
            uint32_t sk[4];
            shake256_thash(sk, pk_seed, adrs, sk_seed, 4, rc);
            if (j == idx) {
                memcpy(&fors_sk[ti * 4], sk, 16);
            }
            adrs[3] = ADRS_FORS_TREE;
            shake256_thash(&lvl[j * 4], pk_seed, adrs, sk, 4, rc);
        }
        uint32_t cur_idx = idx;
        uint32_t width = FORS_T;
        for (uint32_t h = 0; h < FORS_A; h++) {
            uint32_t sib = cur_idx ^ 1u;
            memcpy(&fors_auth[(ti * FORS_A + h) * 4], &lvl[sib * 4], 16);
            uint32_t half = width >> 1;
            uint32_t base_h = base >> (h + 1);
            for (uint32_t j = 0; j < half; j++) {
                uint32_t adrs[8] = {0u, tree_idx, 0u, ADRS_FORS_TREE, leaf_idx, h + 1,
                                    base_h + j, 0u};
                uint32_t par[4];
                shake256_h(par, pk_seed, adrs, &lvl[(2 * j) * 4], &lvl[(2 * j + 1) * 4], rc);
                memcpy(&lvl[j * 4], par, 16);
            }
            cur_idx >>= 1;
            width = half;
        }
        memcpy(&roots[ti * 4], &lvl[0], 16);
    }
    uint32_t adrs_r[8] = {0u, tree_idx, 0u, ADRS_FORS_ROOTS, leaf_idx, 0u, 0u, 0u};
    shake256_thash(fors_pk, pk_seed, adrs_r, roots, FORS_K * 4, rc);
}

static void fors_pk_from_sig(uint32_t fors_pk[4], uint32_t d0,
                             const uint32_t fors_sk[FORS_K * 4],
                             const uint32_t fors_auth[FORS_K * FORS_A * 4],
                             const uint32_t pk_seed[4], uint32_t tree_idx, uint32_t leaf_idx,
                             const uint32_t rc[48]) {
    uint32_t roots[FORS_K * 4];
    for (uint32_t ti = 0; ti < FORS_K; ti++) {
        uint32_t idx = (d0 >> (ti * 4)) & 15u;
        uint32_t base = ti * FORS_T;
        uint32_t adrs0[8] = {0u, tree_idx, 0u, ADRS_FORS_TREE, leaf_idx, 0u, base + idx, 0u};
        uint32_t node[4];
        shake256_thash(node, pk_seed, adrs0, &fors_sk[ti * 4], 4, rc);
        for (uint32_t h = 0; h < FORS_A; h++) {
            uint32_t bit = (idx >> h) & 1u;
            uint32_t pidx = (base + idx) >> (h + 1);
            uint32_t adrs[8] = {0u, tree_idx, 0u, ADRS_FORS_TREE, leaf_idx, h + 1, pidx, 0u};
            const uint32_t *a_node = &fors_auth[(ti * FORS_A + h) * 4];
            uint32_t nxt[4];
            if (bit == 0u) {
                shake256_h(nxt, pk_seed, adrs, node, a_node, rc);
            } else {
                shake256_h(nxt, pk_seed, adrs, a_node, node, rc);
            }
            memcpy(node, nxt, 16);
        }
        memcpy(&roots[ti * 4], node, 16);
    }
    uint32_t adrs_r[8] = {0u, tree_idx, 0u, ADRS_FORS_ROOTS, leaf_idx, 0u, 0u, 0u};
    shake256_thash(fors_pk, pk_seed, adrs_r, roots, FORS_K * 4, rc);
}

static void sphincs_verify(uint32_t rec_root[4], const SphincsSig *sig, const uint32_t msg[16],
                           const uint32_t pk_seed[4], const uint32_t pk_root[4],
                           const uint32_t rc[48]) {
    uint32_t digest[8];
    shake256_hmsg(digest, sig->r_rand, pk_seed, pk_root, msg, rc);
    uint32_t d0 = digest[0];
    uint32_t tree_idx = digest[1] & 3u;
    uint32_t leaf_idx = (digest[1] >> 2) & 3u;
    uint32_t fors_pk[4];
    fors_pk_from_sig(fors_pk, d0, sig->fors_sk, sig->fors_auth, pk_seed, tree_idx, leaf_idx, rc);
    uint32_t w0_pk[4];
    wots_pk_from_sig(w0_pk, sig->l0_sig, fors_pk, pk_seed, 0u, tree_idx, leaf_idx, rc);
    uint32_t l0_root[4];
    xmss_root_from_auth(l0_root, w0_pk, leaf_idx, sig->l0_auth, pk_seed, 0u, tree_idx, rc);
    uint32_t w1_pk[4];
    wots_pk_from_sig(w1_pk, sig->l1_sig, l0_root, pk_seed, 1u, 0u, tree_idx, rc);
    xmss_root_from_auth(rec_root, w1_pk, tree_idx, sig->l1_auth, pk_seed, 1u, 0u, rc);
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xFFu);
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv_words(uint64_t h, const uint32_t *a, int n) {
    for (int i = 0; i < n; i++) {
        h = fnv_u32(h, a[i]);
    }
    return h;
}

static uint32_t det_word(uint32_t epoch, uint32_t tag, uint32_t idx) {
    uint32_t x = (epoch * 1009u + tag * 131u + idx * 37u + 17u) & 0xFFFFFFu;
    uint32_t a = (x * 2654435761u) ^ 2654435769u;
    uint32_t b = ((a >> 16) ^ a) * 73244475u;
    return b ^ (b >> 16);
}

static BenchResult run_benchmark(int scale) {
    uint32_t rc[48];
    gen_keccak_rc(rc);
    BenchResult res;
    memset(&res, 0, sizeof(res));
    res.kat_pass = run_kat(rc);
    res.fnv = 14695981039346656037ULL;

    for (int e = 0; e < scale; e++) {
        uint32_t sk_seed[4], sk_prf[4], pk_seed[4], msg[16];
        for (int i = 0; i < 4; i++) {
            sk_seed[i] = det_word((uint32_t)e, 1u, (uint32_t)i) ^ res.root[i];
            sk_prf[i] = det_word((uint32_t)e, 2u, (uint32_t)i);
            pk_seed[i] = det_word((uint32_t)e, 3u, (uint32_t)i);
        }
        for (int i = 0; i < 16; i++) {
            msg[i] = det_word((uint32_t)e, 4u, (uint32_t)i);
        }

        uint32_t top_nodes[28];
        xmss_build_tree(top_nodes, sk_seed, pk_seed, 1u, 0u, rc);
        uint32_t pk_root[4];
        memcpy(pk_root, &top_nodes[24], 16);

        SphincsSig sig;
        uint32_t adrs_m[8] = {0u, (uint32_t)e, 0u, 7u, 0u, 0u, 0u, 0u};
        shake256_thash(sig.r_rand, sk_prf, adrs_m, msg, 16, rc);

        uint32_t digest[8];
        shake256_hmsg(digest, sig.r_rand, pk_seed, pk_root, msg, rc);
        uint32_t d0 = digest[0];
        uint32_t tree_idx = digest[1] & 3u;
        uint32_t leaf_idx = (digest[1] >> 2) & 3u;

        uint32_t fors_pk[4];
        fors_sign(fors_pk, sig.fors_sk, sig.fors_auth, d0, sk_seed, pk_seed, tree_idx, leaf_idx,
                  rc);

        uint32_t l0_nodes[28];
        xmss_build_tree(l0_nodes, sk_seed, pk_seed, 0u, tree_idx, rc);
        xmss_extract_auth(sig.l0_auth, l0_nodes, leaf_idx);
        wots_sign(sig.l0_sig, fors_pk, sk_seed, pk_seed, 0u, tree_idx, leaf_idx, rc);

        xmss_extract_auth(sig.l1_auth, top_nodes, tree_idx);
        wots_sign(sig.l1_sig, &l0_nodes[24], sk_seed, pk_seed, 1u, 0u, tree_idx, rc);

        uint32_t rec_ok[4], rec_t1[4], rec_t2[4];
        sphincs_verify(rec_ok, &sig, msg, pk_seed, pk_root, rc);
        if (eq_words(rec_ok, pk_root, 4)) res.sig_verified++;

        sig.fors_sk[0] ^= 1u;
        sphincs_verify(rec_t1, &sig, msg, pk_seed, pk_root, rc);
        if (!eq_words(rec_t1, pk_root, 4)) res.tamper_rejected++;
        sig.fors_sk[0] ^= 1u;

        sig.l0_sig[0] ^= 1u;
        sphincs_verify(rec_t2, &sig, msg, pk_seed, pk_root, rc);
        if (!eq_words(rec_t2, pk_root, 4)) res.tamper_rejected++;
        sig.l0_sig[0] ^= 1u;

        if (e == 0) {
            memcpy(res.root, pk_root, 16);
        } else {
            uint32_t ch[4];
            uint32_t adrs_c[8] = {0u, (uint32_t)e, 0u, 8u, 0u, 0u, 0u, 0u};
            shake256_h(ch, pk_seed, adrs_c, res.root, pk_root, rc);
            memcpy(res.root, ch, 16);
        }
        res.fnv = fnv_words(res.fnv, pk_root, 4);
        res.fnv = fnv_words(res.fnv, sig.r_rand, 4);
        res.fnv = fnv_words(res.fnv, fors_pk, 4);
        res.fnv = fnv_words(res.fnv, rec_t1, 4);
        res.fnv = fnv_words(res.fnv, rec_t2, 4);
    }

    res.fnv = fnv_words(res.fnv, res.root, 4);
    return res;
}

static void print_hex4(const uint32_t d[4]) {
    for (int i = 0; i < 4; i++) {
        uint32_t w = d[i];
        printf("%02x%02x%02x%02x", w & 0xFFu, (w >> 8) & 0xFFu, (w >> 16) & 0xFFu,
               (w >> 24) & 0xFFu);
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') return def_val;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    BenchResult st = run_benchmark(scale);
    printf("crypto_sphincs_shake scale=%d epochs=%d wots_len=%d fors_k=%d fors_a=%d "
           "xmss_h=%d ht_d=%d kat_pass=%d\n",
           scale, scale, WOTS_LEN, FORS_K, FORS_A, XMSS_H, HT_D, st.kat_pass);
    printf("result root=");
    print_hex4(st.root);
    printf(" sig_verified=%d tamper_rejected=%d fnv64=%016llx\n", st.sig_verified,
           st.tamper_rejected, (unsigned long long)st.fnv);
    int ok = (st.kat_pass == 1 && st.sig_verified == scale && st.tamper_rejected == scale * 2);
    return ok ? 0 : 1;
}
