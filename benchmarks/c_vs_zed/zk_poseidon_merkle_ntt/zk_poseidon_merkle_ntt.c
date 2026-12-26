/*
 * Goldilocks Prime Field (p = 2^64 - 2^32 + 1) Radix-2 Cooley-Tukey NTT
 * + Poseidon2 Sponge (t=12, r=8, c=4, x^7) + Merkle Authentication Path Benchmark.
 *
 * Deterministic C99 reference paired bit-for-bit with zk_poseidon_merkle_ntt.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GOLDILOCKS_P UINT64_C(0xFFFFFFFF00000001)
#define GOLDILOCKS_EPS UINT64_C(0xFFFFFFFF)
#define W32_ROOT UINT64_C(1753635133440165772)

#define NTT_LOG2 11
#define NTT_N (1 << NTT_LOG2)
#define POLY_HALF (NTT_N / 2)

#define P2_T 12
#define P2_RATE 8
#define P2_RF_HALF 4
#define P2_RP 22
#define P2_RC_COUNT (2 * P2_RF_HALF * P2_T + P2_RP)

#define LEAF_ELEMS 16
#define N_LEAVES (NTT_N / LEAF_ELEMS)
#define TREE_HEIGHT 7
#define DIGEST_LEN 4
#define MERKLE_QUERIES 16
#define BATCHES_PER_SCALE 4

#define LCG_SEED UINT32_C(0x9E3779B9)
#define PARAM_SEED UINT32_C(0x243F6A88)
#define LCG_MUL UINT32_C(1664525)
#define LCG_INC UINT32_C(1013904223)

static inline uint32_t lcg_next(uint32_t s) {
    return s * LCG_MUL + LCG_INC;
}

static inline uint64_t fp_canon(uint32_t hi, uint32_t lo) {
    if (hi == 0xFFFFFFFFU && lo >= 1U) {
        return (uint64_t)(lo - 1U);
    }
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static inline uint64_t lcg_fe(uint32_t *st) {
    uint32_t hi = lcg_next(*st);
    uint32_t lo = lcg_next(hi);
    *st = lo;
    return fp_canon(hi, lo);
}

static inline uint64_t fp_add(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    uint64_t c = (s < a) ? GOLDILOCKS_EPS : 0U;
    uint64_t r = s + c;
    if (r < s) {
        r += GOLDILOCKS_EPS;
    }
    if (r >= GOLDILOCKS_P) {
        r -= GOLDILOCKS_P;
    }
    return r;
}

static inline uint64_t fp_sub(uint64_t a, uint64_t b) {
    if (a >= b) {
        return a - b;
    }
    return a + (GOLDILOCKS_P - b);
}

static inline uint64_t fp_mul(uint64_t a, uint64_t b) {
    uint64_t a0 = a & 0xFFFFFFFFULL;
    uint64_t a1 = a >> 32;
    uint64_t b0 = b & 0xFFFFFFFFULL;
    uint64_t b1 = b >> 32;

    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;

    uint64_t w0 = p00 & 0xFFFFFFFFULL;
    uint64_t s1 = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    uint64_t w1 = s1 & 0xFFFFFFFFULL;
    uint64_t s2 = (s1 >> 32) + (p01 >> 32) + (p10 >> 32) + (p11 & 0xFFFFFFFFULL);
    uint64_t w2 = s2 & 0xFFFFFFFFULL;
    uint64_t w3 = (s2 >> 32) + (p11 >> 32);

    int64_t lo1 = (int64_t)w0 - (int64_t)w2 - (int64_t)w3 + INT64_C(8589934592);
    int64_t hi1 = (int64_t)w1 + (int64_t)w2 - 2 + (lo1 >> 32);
    uint64_t lo2 = (uint64_t)lo1 & 0xFFFFFFFFULL;

    uint64_t hi4, lo4;
    if (hi1 < 0) {
        uint64_t lo3 = lo2 + 1ULL;
        hi4 = (uint64_t)(hi1 + INT64_C(4294967295)) + (lo3 >> 32);
        lo4 = lo3 & 0xFFFFFFFFULL;
    } else if (hi1 >= INT64_C(4294967296)) {
        uint64_t hi_rem = (uint64_t)hi1 & 0xFFFFFFFFULL;
        if (lo2 == 0ULL) {
            lo4 = 0xFFFFFFFFULL;
            hi4 = hi_rem;
        } else {
            lo4 = lo2 - 1ULL;
            hi4 = hi_rem + 1ULL;
        }
    } else {
        hi4 = (uint64_t)hi1;
        lo4 = lo2;
    }
    if (hi4 == 0xFFFFFFFFULL && lo4 >= 1ULL) {
        hi4 = 0ULL;
        lo4 -= 1ULL;
    }
    return (hi4 << 32) | lo4;
}

static uint64_t fp_pow(uint64_t base, uint64_t exp) {
    uint64_t res = 1ULL;
    uint64_t b = base;
    while (exp > 0ULL) {
        if (exp & 1ULL) {
            res = fp_mul(res, b);
        }
        b = fp_mul(b, b);
        exp >>= 1;
    }
    return res;
}

static inline uint64_t fp_sbox7(uint64_t x) {
    uint64_t x2 = fp_mul(x, x);
    uint64_t x3 = fp_mul(x2, x);
    uint64_t x4 = fp_mul(x2, x2);
    return fp_mul(x4, x3);
}

static uint64_t fnv64_u64(uint64_t h, uint64_t v) {
    for (int k = 0; k < 8; k++) {
        h ^= (v >> (k * 8)) & 0xFFULL;
        h *= UINT64_C(1099511628211);
    }
    return h;
}

typedef struct {
    int bitrev[NTT_N];
    uint64_t tw_fwd[NTT_N / 2];
    uint64_t tw_inv[NTT_N / 2];
    uint64_t n_inv;
    uint64_t p2_rc[P2_RC_COUNT];
    uint64_t p2_diag[P2_T];
} Params;

static void init_params(Params *pr) {
    for (int i = 0; i < NTT_N; i++) {
        int r = 0;
        int x = i;
        for (int b = 0; b < NTT_LOG2; b++) {
            r = (r << 1) | (x & 1);
            x >>= 1;
        }
        pr->bitrev[i] = r;
    }

    uint64_t wn = W32_ROOT;
    for (int i = 0; i < 32 - NTT_LOG2; i++) {
        wn = fp_mul(wn, wn);
    }
    uint64_t wn_inv = fp_pow(wn, (uint64_t)(NTT_N - 1));
    pr->n_inv = GOLDILOCKS_P - ((GOLDILOCKS_P - 1ULL) >> NTT_LOG2);

    uint64_t wf = 1ULL;
    uint64_t wi = 1ULL;
    for (int i = 0; i < NTT_N / 2; i++) {
        pr->tw_fwd[i] = wf;
        pr->tw_inv[i] = wi;
        wf = fp_mul(wf, wn);
        wi = fp_mul(wi, wn_inv);
    }

    uint32_t rng = PARAM_SEED;
    for (int i = 0; i < P2_RC_COUNT; i++) {
        pr->p2_rc[i] = lcg_fe(&rng);
    }
    for (int i = 0; i < P2_T; i++) {
        uint64_t d = lcg_fe(&rng);
        pr->p2_diag[i] = (d == 0ULL) ? (uint64_t)(i + 3) : d;
    }
}

static void ntt_transform(uint64_t *a, const int *bitrev, const uint64_t *tw, int inv, uint64_t n_inv) {
    for (int i = 0; i < NTT_N; i++) {
        int j = bitrev[i];
        if (i < j) {
            uint64_t tmp = a[i];
            a[i] = a[j];
            a[j] = tmp;
        }
    }
    for (int len = 2; len <= NTT_N; len <<= 1) {
        int half = len >> 1;
        int step = NTT_N / len;
        for (int i = 0; i < NTT_N; i += len) {
            for (int j = 0; j < half; j++) {
                uint64_t u = a[i + j];
                uint64_t v = fp_mul(a[i + j + half], tw[j * step]);
                a[i + j] = fp_add(u, v);
                a[i + j + half] = fp_sub(u, v);
            }
        }
    }
    if (inv) {
        for (int i = 0; i < NTT_N; i++) {
            a[i] = fp_mul(a[i], n_inv);
        }
    }
}

static uint64_t poly_eval_horner(const uint64_t *c, int len, uint64_t x) {
    uint64_t acc = 0ULL;
    for (int i = len - 1; i >= 0; i--) {
        acc = fp_add(fp_mul(acc, x), c[i]);
    }
    return acc;
}

static void p2_m4(uint64_t *s, int off) {
    uint64_t x0 = s[off + 0];
    uint64_t x1 = s[off + 1];
    uint64_t x2 = s[off + 2];
    uint64_t x3 = s[off + 3];
    uint64_t t0 = fp_add(x0, x1);
    uint64_t t1 = fp_add(x2, x3);
    uint64_t t2 = fp_add(fp_add(x1, x1), t1);
    uint64_t t3 = fp_add(fp_add(x3, x3), t0);
    uint64_t t1_2 = fp_add(t1, t1);
    uint64_t t1_4 = fp_add(t1_2, t1_2);
    uint64_t t0_2 = fp_add(t0, t0);
    uint64_t t0_4 = fp_add(t0_2, t0_2);
    uint64_t t4 = fp_add(t1_4, t3);
    uint64_t t5 = fp_add(t0_4, t2);
    uint64_t t6 = fp_add(t3, t5);
    uint64_t t7 = fp_add(t2, t4);
    s[off + 0] = t6;
    s[off + 1] = t5;
    s[off + 2] = t7;
    s[off + 3] = t4;
}

static void p2_apply_me(uint64_t *s) {
    p2_m4(s, 0);
    p2_m4(s, 4);
    p2_m4(s, 8);
    for (int j = 0; j < 4; j++) {
        uint64_t sum = fp_add(fp_add(s[j], s[4 + j]), s[8 + j]);
        s[j] = fp_add(s[j], sum);
        s[4 + j] = fp_add(s[4 + j], sum);
        s[8 + j] = fp_add(s[8 + j], sum);
    }
}

static void p2_apply_mi(uint64_t *s, const uint64_t *diag) {
    uint64_t sum = 0ULL;
    for (int i = 0; i < P2_T; i++) {
        sum = fp_add(sum, s[i]);
    }
    for (int i = 0; i < P2_T; i++) {
        s[i] = fp_add(sum, fp_mul(diag[i], s[i]));
    }
}

static void p2_permute(uint64_t *s, const Params *pr) {
    p2_apply_me(s);
    int rc_idx = 0;
    for (int r = 0; r < P2_RF_HALF; r++) {
        for (int i = 0; i < P2_T; i++) {
            s[i] = fp_sbox7(fp_add(s[i], pr->p2_rc[rc_idx++]));
        }
        p2_apply_me(s);
    }
    for (int r = 0; r < P2_RP; r++) {
        s[0] = fp_sbox7(fp_add(s[0], pr->p2_rc[rc_idx++]));
        p2_apply_mi(s, pr->p2_diag);
    }
    for (int r = 0; r < P2_RF_HALF; r++) {
        for (int i = 0; i < P2_T; i++) {
            s[i] = fp_sbox7(fp_add(s[i], pr->p2_rc[rc_idx++]));
        }
        p2_apply_me(s);
    }
}

static void p2_hash_leaf(const uint64_t *poly, int leaf_idx, const Params *pr, uint64_t *out) {
    uint64_t st[P2_T];
    for (int i = 0; i < P2_T; i++) {
        st[i] = 0ULL;
    }
    st[8] = 1ULL;
    st[9] = (uint64_t)leaf_idx;

    int base = leaf_idx * LEAF_ELEMS;
    for (int i = 0; i < P2_RATE; i++) {
        st[i] = fp_add(st[i], poly[base + i]);
    }
    p2_permute(st, pr);
    for (int i = 0; i < P2_RATE; i++) {
        st[i] = fp_add(st[i], poly[base + P2_RATE + i]);
    }
    p2_permute(st, pr);

    for (int i = 0; i < DIGEST_LEN; i++) {
        out[i] = st[i];
    }
}

static void p2_compress(const uint64_t *left, const uint64_t *right, const Params *pr, uint64_t *out) {
    uint64_t st[P2_T];
    for (int i = 0; i < DIGEST_LEN; i++) {
        st[i] = left[i];
        st[DIGEST_LEN + i] = right[i];
    }
    st[8] = 2ULL;
    st[9] = 0ULL;
    st[10] = 0ULL;
    st[11] = 0ULL;
    p2_permute(st, pr);
    for (int i = 0; i < DIGEST_LEN; i++) {
        out[i] = st[i];
    }
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0 && v <= 1000000) {
            scale = (int)v;
        }
    }

    Params *pr = (Params *)calloc(1, sizeof(Params));
    uint64_t *a_orig = (uint64_t *)calloc(NTT_N, sizeof(uint64_t));
    uint64_t *b_orig = (uint64_t *)calloc(NTT_N, sizeof(uint64_t));
    uint64_t *a_buf = (uint64_t *)calloc(NTT_N, sizeof(uint64_t));
    uint64_t *b_buf = (uint64_t *)calloc(NTT_N, sizeof(uint64_t));
    uint64_t *tree = (uint64_t *)calloc(2 * N_LEAVES * DIGEST_LEN, sizeof(uint64_t));
    uint64_t sib[TREE_HEIGHT * DIGEST_LEN];

    init_params(pr);

    int batches = BATCHES_PER_SCALE * scale;
    uint32_t rng = LCG_SEED;
    uint64_t fnv = UINT64_C(14695981039346656037);
    int64_t ntt_ok = 0;
    int64_t merkle_ok = 0;
    int64_t p2_perms = 0;

    for (int b = 0; b < batches; b++) {
        for (int i = 0; i < POLY_HALF; i++) {
            uint64_t av = lcg_fe(&rng);
            uint64_t bv = lcg_fe(&rng);
            a_orig[i] = av;
            b_orig[i] = bv;
            a_buf[i] = av;
            b_buf[i] = bv;
        }
        for (int i = POLY_HALF; i < NTT_N; i++) {
            a_orig[i] = 0ULL;
            b_orig[i] = 0ULL;
            a_buf[i] = 0ULL;
            b_buf[i] = 0ULL;
        }

        ntt_transform(a_buf, pr->bitrev, pr->tw_fwd, 0, pr->n_inv);
        ntt_transform(b_buf, pr->bitrev, pr->tw_fwd, 0, pr->n_inv);
        for (int i = 0; i < NTT_N; i++) {
            a_buf[i] = fp_mul(a_buf[i], b_buf[i]);
        }
        ntt_transform(a_buf, pr->bitrev, pr->tw_inv, 1, pr->n_inv);

        int sz_pass = 1;
        for (int c = 0; c < 2; c++) {
            uint64_t r = lcg_fe(&rng);
            uint64_t ea = poly_eval_horner(a_orig, POLY_HALF, r);
            uint64_t eb = poly_eval_horner(b_orig, POLY_HALF, r);
            uint64_t ec = poly_eval_horner(a_buf, NTT_N, r);
            if (fp_mul(ea, eb) != ec) {
                sz_pass = 0;
            }
        }
        if (sz_pass && a_buf[NTT_N - 1] == 0ULL) {
            ntt_ok++;
        }

        for (int k = 0; k < N_LEAVES; k++) {
            p2_hash_leaf(a_buf, k, pr, &tree[(N_LEAVES + k) * DIGEST_LEN]);
            p2_perms += 2;
        }
        for (int idx = N_LEAVES - 1; idx >= 1; idx--) {
            p2_compress(&tree[(2 * idx) * DIGEST_LEN],
                        &tree[(2 * idx + 1) * DIGEST_LEN],
                        pr,
                        &tree[idx * DIGEST_LEN]);
            p2_perms += 1;
        }

        const uint64_t *root = &tree[1 * DIGEST_LEN];
        for (int d = 0; d < DIGEST_LEN; d++) {
            fnv = fnv64_u64(fnv, root[d]);
        }
        fnv = fnv64_u64(fnv, a_buf[0]);
        fnv = fnv64_u64(fnv, a_buf[POLY_HALF - 1]);
        fnv = fnv64_u64(fnv, a_buf[NTT_N - 2]);

        uint32_t root_lo = (uint32_t)(root[0] & 0xFFFFFFFFULL);
        for (int q = 0; q < MERKLE_QUERIES; q++) {
            int leaf = (int)(((root_lo ^ ((uint32_t)q * UINT32_C(2654435761))) + (uint32_t)(b * 17)) & (N_LEAVES - 1));
            int pos = N_LEAVES + leaf;
            for (int lv = 0; lv < TREE_HEIGHT; lv++) {
                int sib_pos = pos ^ 1;
                for (int d = 0; d < DIGEST_LEN; d++) {
                    sib[lv * DIGEST_LEN + d] = tree[sib_pos * DIGEST_LEN + d];
                }
                pos >>= 1;
            }

            uint64_t cur[DIGEST_LEN];
            uint64_t nxt[DIGEST_LEN];
            for (int d = 0; d < DIGEST_LEN; d++) {
                cur[d] = tree[(N_LEAVES + leaf) * DIGEST_LEN + d];
            }
            int dir = leaf;
            for (int lv = 0; lv < TREE_HEIGHT; lv++) {
                if ((dir & 1) == 0) {
                    p2_compress(cur, &sib[lv * DIGEST_LEN], pr, nxt);
                } else {
                    p2_compress(&sib[lv * DIGEST_LEN], cur, pr, nxt);
                }
                for (int d = 0; d < DIGEST_LEN; d++) {
                    cur[d] = nxt[d];
                }
                dir >>= 1;
                p2_perms += 1;
            }

            int match = 1;
            for (int d = 0; d < DIGEST_LEN; d++) {
                if (cur[d] != root[d]) {
                    match = 0;
                }
            }
            if (match) {
                merkle_ok++;
            }
        }
    }

    printf("zk_poseidon_merkle_ntt scale=%d batches=%d ntt_n=%d leaves=%d height=%d queries=%d\n",
           scale, batches, NTT_N, N_LEAVES, TREE_HEIGHT, MERKLE_QUERIES);
    printf("stats ntt_ok=%lld merkle_ok=%lld p2_perms=%lld\n",
           (long long)ntt_ok, (long long)merkle_ok, (long long)p2_perms);
    printf("result fnv64=%016llx\n", (unsigned long long)fnv);

    free(pr);
    free(a_orig);
    free(b_orig);
    free(a_buf);
    free(b_buf);
    free(tree);
    return 0;
}
