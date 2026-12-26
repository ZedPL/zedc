/*
 * ML-DSA (CRYSTALS-Dilithium, FIPS 204) q=8380417 256-Point Forward/Inverse NTT
 * Polynomial Multiplication + Matrix-Vector NTT + Power2Round / Decompose / MakeHint / UseHint (C99).
 *
 * Bit-exact C99 counterpart to `crypto_dilithium_ntt_poly.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N = 256,
    Q = 8380417,
    ZETA_ROOT = 1753,
    INV_N = 8347681,
    BARRETT_MU = 8396807,
    D_BITS = 13,
    TWO_D = 8192,
    HALF_TWO_D = 4096,
    GAMMA2 = 261888,
    TWO_GAMMA2 = 523776,
    HINT_M = 16,
    MAT_K = 4,
    MAT_L = 4,
    BASE_ROUNDS = 960,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 271828183,
    SEED_STRIDE = 31415926
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t r1;
    int64_t r0;
} SplitPair;

typedef struct {
    int64_t p2r_ok;
    int64_t decomp_ok;
    int64_t hint_ok;
    int64_t hint_ones;
    int64_t ntt_selfcheck_ok;
    int64_t coeff_acc;
    U64 h;
} BenchState;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static int64_t add_mod(int64_t a, int64_t b) {
    int64_t s = a + b;
    return s >= Q ? s - Q : s;
}

static int64_t sub_mod(int64_t a, int64_t b) {
    int64_t d = a - b;
    return d < 0 ? d + Q : d;
}

static int64_t barrett_reduce(int64_t x) {
    int64_t q_hat = ((x >> 22) * (int64_t)BARRETT_MU) >> 24;
    int64_t r = x - q_hat * (int64_t)Q;
    if (r >= Q) {
        r -= Q;
    }
    if (r >= Q) {
        r -= Q;
    }
    return r;
}

static int64_t mul_mod(int64_t a, int64_t b) {
    return barrett_reduce(a * b);
}

static int64_t pow_mod(int64_t base, int64_t exp) {
    int64_t res = 1;
    int64_t b = base;
    int64_t e = exp;
    while (e > 0) {
        if ((e & 1) != 0) {
            res = mul_mod(res, b);
        }
        b = mul_mod(b, b);
        e >>= 1;
    }
    return res;
}

static int64_t bitrev8(int64_t x) {
    int64_t r = 0;
    for (int i = 0; i < 8; ++i) {
        r = (r * 2) + ((x >> i) & 1);
    }
    return r;
}

static void init_zetas(int64_t *zetas) {
    for (int64_t i = 0; i < N; ++i) {
        zetas[i] = pow_mod(ZETA_ROOT, bitrev8(i));
    }
}

static void ntt_forward(int64_t *a, const int64_t *zetas) {
    int64_t k = 0;
    int64_t len = 128;
    while (len >= 1) {
        int64_t start = 0;
        while (start < N) {
            k += 1;
            int64_t zeta = zetas[k];
            for (int64_t j = start; j < start + len; ++j) {
                int64_t t = mul_mod(zeta, a[j + len]);
                int64_t aj = a[j];
                a[j + len] = sub_mod(aj, t);
                a[j] = add_mod(aj, t);
            }
            start += len * 2;
        }
        len >>= 1;
    }
}

static void ntt_inverse(int64_t *a, const int64_t *zetas) {
    int64_t k = N;
    int64_t len = 1;
    while (len < N) {
        int64_t start = 0;
        while (start < N) {
            k -= 1;
            int64_t zeta = sub_mod(0, zetas[k]);
            for (int64_t j = start; j < start + len; ++j) {
                int64_t t = a[j];
                int64_t u = a[j + len];
                a[j] = add_mod(t, u);
                a[j + len] = mul_mod(zeta, sub_mod(t, u));
            }
            start += len * 2;
        }
        len *= 2;
    }
    for (int64_t j = 0; j < N; ++j) {
        a[j] = mul_mod(a[j], INV_N);
    }
}

static void poly_pointwise_mul_acc(int64_t *acc, const int64_t *a, const int64_t *b) {
    for (int64_t i = 0; i < N; ++i) {
        acc[i] = add_mod(acc[i], mul_mod(a[i], b[i]));
    }
}

static void poly_schoolbook_negacyclic(int64_t *out, const int64_t *a, const int64_t *b) {
    for (int64_t i = 0; i < N; ++i) {
        out[i] = 0;
    }
    for (int64_t i = 0; i < N; ++i) {
        int64_t ai = a[i];
        for (int64_t j = 0; j < N; ++j) {
            int64_t prod = mul_mod(ai, b[j]);
            int64_t idx = i + j;
            if (idx < N) {
                out[idx] = add_mod(out[idx], prod);
            } else {
                out[idx - N] = sub_mod(out[idx - N], prod);
            }
        }
    }
}

static SplitPair power2round(int64_t r) {
    int64_t rem = r & (TWO_D - 1);
    int64_t r0 = rem > HALF_TWO_D ? rem - TWO_D : rem;
    int64_t r1 = (r - r0) >> D_BITS;
    SplitPair p;
    p.r1 = r1;
    p.r0 = r0;
    return p;
}

static SplitPair decompose(int64_t r) {
    int64_t rem = r % TWO_GAMMA2;
    int64_t r0 = rem > GAMMA2 ? rem - TWO_GAMMA2 : rem;
    int64_t diff = r - r0;
    SplitPair p;
    if (diff == Q - 1) {
        p.r1 = 0;
        p.r0 = r0 - 1;
    } else {
        p.r1 = diff / TWO_GAMMA2;
        p.r0 = r0;
    }
    return p;
}

static int64_t high_bits(int64_t r) {
    return decompose(r).r1;
}

static int64_t make_hint(int64_t z_centered, int64_t r) {
    int64_t r1 = high_bits(r);
    int64_t rz = r + z_centered;
    int64_t rz_mod = rz < 0 ? rz + Q : (rz >= Q ? rz - Q : rz);
    int64_t v1 = high_bits(rz_mod);
    return r1 != v1 ? 1 : 0;
}

static int64_t use_hint(int64_t hint, int64_t r) {
    SplitPair d = decompose(r);
    if (hint == 0) {
        return d.r1;
    }
    if (d.r0 > 0) {
        return d.r1 == HINT_M - 1 ? 0 : d.r1 + 1;
    }
    return d.r1 == 0 ? HINT_M - 1 : d.r1 - 1;
}

static int64_t gen_poly_uniform(int64_t *dst, int64_t seed) {
    int64_t s = seed;
    for (int64_t i = 0; i < N; ++i) {
        s = lcg_next(s);
        int64_t v = s % Q;
        dst[i] = v;
    }
    return s;
}

static int64_t gen_poly_small(int64_t *dst, int64_t seed, int64_t eta) {
    int64_t s = seed;
    int64_t span = eta * 2 + 1;
    for (int64_t i = 0; i < N; ++i) {
        s = lcg_next(s);
        int64_t v = ((s >> 8) % span) - eta;
        dst[i] = v < 0 ? v + Q : v;
    }
    return s;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9' || acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(c - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_rounds = (int64_t)BASE_ROUNDS * scale;

    int64_t zetas[N];
    init_zetas(zetas);

    int64_t *mat_a = (int64_t *)calloc((size_t)(MAT_K * MAT_L * N), sizeof(int64_t));
    int64_t *s1 = (int64_t *)calloc((size_t)(MAT_L * N), sizeof(int64_t));
    int64_t *s1_hat = (int64_t *)calloc((size_t)(MAT_L * N), sizeof(int64_t));
    int64_t *s2 = (int64_t *)calloc((size_t)(MAT_K * N), sizeof(int64_t));
    int64_t *t_vec = (int64_t *)calloc((size_t)(MAT_K * N), sizeof(int64_t));
    int64_t *chk_a = (int64_t *)calloc((size_t)N, sizeof(int64_t));
    int64_t *chk_b = (int64_t *)calloc((size_t)N, sizeof(int64_t));
    int64_t *chk_ntt = (int64_t *)calloc((size_t)N, sizeof(int64_t));
    int64_t *chk_ref = (int64_t *)calloc((size_t)N, sizeof(int64_t));
    if (!mat_a || !s1 || !s1_hat || !s2 || !t_vec || !chk_a || !chk_b || !chk_ntt || !chk_ref) {
        return 2;
    }

    BenchState st;
    memset(&st, 0, sizeof(st));
    st.h = fnv_init();
    st.ntt_selfcheck_ok = 1;

    for (int64_t r = 0; r < total_rounds; ++r) {
        int64_t seed = lcg_next((SEED_BASE + r * SEED_STRIDE) & M31);

        for (int64_t i = 0; i < MAT_K * MAT_L; ++i) {
            seed = gen_poly_uniform(mat_a + i * N, seed);
        }
        for (int64_t j = 0; j < MAT_L; ++j) {
            seed = gen_poly_small(s1 + j * N, seed, 4);
            memcpy(s1_hat + j * N, s1 + j * N, (size_t)N * sizeof(int64_t));
            ntt_forward(s1_hat + j * N, zetas);
        }
        for (int64_t i = 0; i < MAT_K; ++i) {
            seed = gen_poly_small(s2 + i * N, seed, 4);
        }

        if (r == 0) {
            for (int64_t idx = 0; idx < N; ++idx) {
                chk_a[idx] = mat_a[idx];
                chk_b[idx] = s1[idx];
            }
            poly_schoolbook_negacyclic(chk_ref, chk_a, chk_b);
            ntt_forward(chk_a, zetas);
            for (int64_t idx = 0; idx < N; ++idx) {
                chk_ntt[idx] = mul_mod(chk_a[idx], s1_hat[idx]);
            }
            ntt_inverse(chk_ntt, zetas);
            for (int64_t idx = 0; idx < N; ++idx) {
                if (chk_ntt[idx] != chk_ref[idx]) {
                    st.ntt_selfcheck_ok = 0;
                }
            }
        }

        for (int64_t i = 0; i < MAT_K; ++i) {
            int64_t *ti = t_vec + i * N;
            for (int64_t idx = 0; idx < N; ++idx) {
                ti[idx] = 0;
            }
            for (int64_t j = 0; j < MAT_L; ++j) {
                poly_pointwise_mul_acc(ti, mat_a + (i * MAT_L + j) * N, s1_hat + j * N);
            }
            ntt_inverse(ti, zetas);
            const int64_t *s2i = s2 + i * N;
            for (int64_t idx = 0; idx < N; ++idx) {
                int64_t val = add_mod(ti[idx], s2i[idx]);
                ti[idx] = val;

                SplitPair p2r = power2round(val);
                int64_t recon_p2r = p2r.r1 * TWO_D + p2r.r0;
                if (recon_p2r == val) {
                    st.p2r_ok += 1;
                }

                SplitPair dec = decompose(val);
                int64_t recon_dec = dec.r1 * TWO_GAMMA2 + dec.r0;
                int64_t recon_mod =
                    recon_dec < 0 ? recon_dec + Q : (recon_dec >= Q ? recon_dec - Q : recon_dec);
                if (recon_mod == val) {
                    st.decomp_ok += 1;
                }

                seed = lcg_next(seed);
                int64_t zc = ((seed >> 4) % (GAMMA2 * 2 - 1)) - (GAMMA2 - 1);
                int64_t hint = make_hint(zc, val);
                int64_t rec_hi = use_hint(hint, val);
                int64_t rz = val + zc;
                int64_t rz_mod = rz < 0 ? rz + Q : (rz >= Q ? rz - Q : rz);
                int64_t exp_hi = high_bits(rz_mod);
                if (rec_hi == exp_hi) {
                    st.hint_ok += 1;
                }
                st.hint_ones += hint;

                int64_t mix = add_mod(
                    add_mod(val, p2r.r1 * 17 + dec.r1 * 31),
                    add_mod(hint * 97, rec_hi * 131)
                );
                st.coeff_acc = add_mod(st.coeff_acc, mix);
            }
        }

        st.h = fnv_i64(st.h, t_vec[0]);
        st.h = fnv_i64(st.h, t_vec[N + 127]);
        st.h = fnv_i64(st.h, t_vec[2 * N + 255]);
        st.h = fnv_i64(st.h, st.coeff_acc);
        st.h = fnv_i64(st.h, st.hint_ones);
    }

    int64_t total_coeffs = total_rounds * (int64_t)MAT_K * (int64_t)N;
    int64_t ok = (st.ntt_selfcheck_ok == 1 && st.p2r_ok == total_coeffs &&
                  st.decomp_ok == total_coeffs && st.hint_ok == total_coeffs &&
                  st.hint_ones > 0)
                     ? 1
                     : 0;

    U64 hf = st.h;
    hf = fnv_i64(hf, total_rounds);
    hf = fnv_i64(hf, total_coeffs);
    hf = fnv_i64(hf, st.p2r_ok);
    hf = fnv_i64(hf, st.decomp_ok);
    hf = fnv_i64(hf, st.hint_ok);
    hf = fnv_i64(hf, st.hint_ones);
    hf = fnv_i64(hf, st.coeff_acc);

    printf(
        "crypto_dilithium_ntt_poly scale=%" PRId64 " rounds=%" PRId64 " coeffs=%" PRId64
        " p2r_ok=%" PRId64 " decomp_ok=%" PRId64 " hint_ok=%" PRId64 " hint_ones=%" PRId64
        " ntt_chk=%" PRId64 " acc=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_rounds,
        total_coeffs,
        st.p2r_ok,
        st.decomp_ok,
        st.hint_ok,
        st.hint_ones,
        st.ntt_selfcheck_ok,
        st.coeff_acc,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(mat_a);
    free(s1);
    free(s1_hat);
    free(s2);
    free(t_vec);
    free(chk_a);
    free(chk_b);
    free(chk_ntt);
    free(chk_ref);
    return ok ? 0 : 1;
}
