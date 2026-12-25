/*
 * Deterministic FIPS 204 ML-DSA-44 (Dilithium) Benchmark (C99 Reference).
 *
 * Ring R_q = Z_8380417[X]/(X^256 + 1) with unsigned Montgomery Cooley-Tukey NTT,
 * Gentleman-Sande INTT, Power2Round, Decompose, MakeHint, UseHint, SampleInBall,
 * KeyGen, Fiat-Shamir-with-Aborts Sign, Verify, tampered rejection, and FNV-1a 64.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MLDSA_N 256
#define MLDSA_Q 8380417LL
#define MLDSA_ZETA 1753LL
#define MLDSA_QPRIME 4236238847ULL
#define MLDSA_F_INV_R2 41978LL
#define MLDSA_K 4
#define MLDSA_L 4
#define MLDSA_D 13
#define MLDSA_GAMMA1 131072LL
#define MLDSA_GAMMA2 95232LL
#define MLDSA_ALPHA 190464LL
#define MLDSA_M_HIGH 44LL
#define MLDSA_TAU 39
#define MLDSA_BETA 78LL
#define MLDSA_OMEGA 80

static inline int64_t add_q(int64_t a, int64_t b) {
    int64_t s = a + b;
    return s >= MLDSA_Q ? s - MLDSA_Q : s;
}

static inline int64_t sub_q(int64_t a, int64_t b) {
    int64_t d = a - b;
    return d < 0 ? d + MLDSA_Q : d;
}

static inline int64_t mont_mul(int64_t a, int64_t b) {
    uint64_t p = (uint64_t)a * (uint64_t)b;
    uint64_t t = (p * MLDSA_QPRIME) & 0xFFFFFFFFULL;
    uint64_t r = (p + t * (uint64_t)MLDSA_Q) >> 32;
    return r >= (uint64_t)MLDSA_Q ? (int64_t)(r - (uint64_t)MLDSA_Q) : (int64_t)r;
}

static inline uint32_t xs32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int i = 0; i < 4; i++) {
        uint64_t b = (uint64_t)((v >> (i * 8)) & 0xFFU);
        h = (h ^ b) * 0x00000100000001B3ULL;
    }
    return h;
}

static void build_zetas(int64_t zetas[MLDSA_N]) {
    int64_t pows[MLDSA_N];
    int64_t cur = 1;
    for (int i = 0; i < MLDSA_N; i++) {
        pows[i] = (int64_t)(((uint64_t)cur << 32) % (uint64_t)MLDSA_Q);
        cur = (cur * MLDSA_ZETA) % MLDSA_Q;
    }
    for (int k = 0; k < MLDSA_N; k++) {
        int br = 0;
        for (int b = 0; b < 8; b++) {
            br = (br << 1) | ((k >> b) & 1);
        }
        zetas[k] = pows[br];
    }
}

static void poly_ntt(int64_t *a, const int64_t *zetas) {
    int k = 0;
    for (int len = 128; len >= 1; len >>= 1) {
        for (int start = 0; start < MLDSA_N; start += 2 * len) {
            k++;
            int64_t z = zetas[k];
            for (int j = start; j < start + len; j++) {
                int64_t t = mont_mul(z, a[j + len]);
                a[j + len] = sub_q(a[j], t);
                a[j] = add_q(a[j], t);
            }
        }
    }
}

static void poly_inv_ntt_mont(int64_t *a, const int64_t *zetas) {
    int k = 256;
    for (int len = 1; len < MLDSA_N; len <<= 1) {
        for (int start = 0; start < MLDSA_N; start += 2 * len) {
            k--;
            int64_t nz = MLDSA_Q - zetas[k];
            for (int j = start; j < start + len; j++) {
                int64_t t = a[j];
                a[j] = add_q(t, a[j + len]);
                a[j + len] = mont_mul(nz, sub_q(t, a[j + len]));
            }
        }
    }
    for (int j = 0; j < MLDSA_N; j++) {
        a[j] = mont_mul(a[j], MLDSA_F_INV_R2);
    }
}

static inline void power2round(int64_t r, int64_t *r1, int64_t *r0) {
    int64_t hi = (r + (1LL << (MLDSA_D - 1)) - 1) >> MLDSA_D;
    int64_t lo = r - (hi << MLDSA_D);
    *r1 = hi;
    *r0 = lo < 0 ? lo + MLDSA_Q : lo;
}

static inline void decompose(int64_t r, int64_t *r1, int64_t *r0) {
    int64_t lo = r % MLDSA_ALPHA;
    if (lo > MLDSA_GAMMA2) {
        lo -= MLDSA_ALPHA;
    }
    if (r - lo == MLDSA_Q - 1) {
        *r1 = 0;
        *r0 = lo - 1;
    } else {
        *r1 = (r - lo) / MLDSA_ALPHA;
        *r0 = lo;
    }
}

static inline int64_t make_hint(int64_t z, int64_t r) {
    int64_t r1 = 0, r0 = 0, v1 = 0, v0 = 0;
    decompose(r, &r1, &r0);
    decompose(add_q(r, z), &v1, &v0);
    return r1 != v1 ? 1 : 0;
}

static inline int64_t use_hint(int64_t h, int64_t r) {
    int64_t r1 = 0, r0 = 0;
    decompose(r, &r1, &r0);
    if (h == 0) {
        return r1;
    }
    if (r0 > 0) {
        return r1 == MLDSA_M_HIGH - 1 ? 0 : r1 + 1;
    }
    return r1 == 0 ? MLDSA_M_HIGH - 1 : r1 - 1;
}

static inline int64_t centered_abs(int64_t r) {
    return r > (MLDSA_Q / 2) ? MLDSA_Q - r : r;
}

static uint32_t expand_matrix_a(int64_t *mat_a, uint32_t rng) {
    int total = MLDSA_K * MLDSA_L * MLDSA_N;
    for (int i = 0; i < total; i++) {
        for (;;) {
            rng = xs32(rng);
            int64_t v = (int64_t)(rng & 0x7FFFFFU);
            if (v < MLDSA_Q) {
                mat_a[i] = v;
                break;
            }
        }
    }
    return rng;
}

static uint32_t sample_eta_vec(int64_t *vec, int count, uint32_t rng) {
    int total = count * MLDSA_N;
    for (int i = 0; i < total; i++) {
        rng = xs32(rng);
        int64_t v = (int64_t)(rng % 5U) - 2;
        vec[i] = v < 0 ? v + MLDSA_Q : v;
    }
    return rng;
}

static uint32_t sample_y_vec(int64_t *vec, uint32_t rng) {
    int total = MLDSA_L * MLDSA_N;
    for (int i = 0; i < total; i++) {
        rng = xs32(rng);
        int64_t v = MLDSA_GAMMA1 - (int64_t)(rng & 0x3FFFFU);
        vec[i] = v < 0 ? v + MLDSA_Q : v;
    }
    return rng;
}

static uint32_t hash_challenge_seed(const int64_t *w1, uint32_t msg_tag) {
    uint32_t h = 0x811C9DC5U ^ msg_tag;
    h *= 0x01000193U;
    for (int i = 0; i < MLDSA_K * MLDSA_N; i++) {
        h ^= (uint32_t)w1[i];
        h *= 0x01000193U;
    }
    return h == 0 ? 1U : h;
}

static void sample_in_ball(int64_t *c, uint32_t seed) {
    for (int i = 0; i < MLDSA_N; i++) {
        c[i] = 0;
    }
    uint32_t sr = seed;
    for (int i = MLDSA_N - MLDSA_TAU; i < MLDSA_N; i++) {
        sr = xs32(sr);
        int j = (int)(sr % (uint32_t)(i + 1));
        c[i] = c[j];
        c[j] = ((sr & 0x80000000U) == 0U) ? 1 : (MLDSA_Q - 1);
    }
}

static void mat_vec_mul_intt(
    int64_t *out,
    const int64_t *mat_a,
    const int64_t *v_hat,
    const int64_t *zetas,
    int64_t *ntt_calls
) {
    for (int i = 0; i < MLDSA_K; i++) {
        int64_t *oi = out + i * MLDSA_N;
        for (int n = 0; n < MLDSA_N; n++) {
            oi[n] = 0;
        }
        for (int j = 0; j < MLDSA_L; j++) {
            const int64_t *aij = mat_a + (i * MLDSA_L + j) * MLDSA_N;
            const int64_t *vj = v_hat + j * MLDSA_N;
            for (int n = 0; n < MLDSA_N; n++) {
                oi[n] = add_q(oi[n], mont_mul(aij[n], vj[n]));
            }
        }
        poly_inv_ntt_mont(oi, zetas);
        (*ntt_calls)++;
    }
}

static int verify_sig(
    const int64_t *mat_a,
    const int64_t *t1d_hat,
    const int64_t *z,
    const int64_t *h,
    uint32_t cseed,
    uint32_t msg_tag,
    const int64_t *zetas,
    int64_t *w1_out,
    int64_t *ntt_calls
) {
    for (int i = 0; i < MLDSA_L * MLDSA_N; i++) {
        if (centered_abs(z[i]) >= MLDSA_GAMMA1 - MLDSA_BETA) {
            return 0;
        }
    }
    int64_t hw = 0;
    for (int i = 0; i < MLDSA_K * MLDSA_N; i++) {
        hw += h[i];
    }
    if (hw > MLDSA_OMEGA) {
        return 0;
    }
    int64_t c_hat[MLDSA_N];
    sample_in_ball(c_hat, cseed);
    poly_ntt(c_hat, zetas);
    (*ntt_calls)++;

    int64_t z_hat[MLDSA_L * MLDSA_N];
    for (int i = 0; i < MLDSA_L * MLDSA_N; i++) {
        z_hat[i] = z[i];
    }
    for (int j = 0; j < MLDSA_L; j++) {
        poly_ntt(z_hat + j * MLDSA_N, zetas);
        (*ntt_calls)++;
    }

    int64_t acc[MLDSA_N];
    for (int i = 0; i < MLDSA_K; i++) {
        for (int n = 0; n < MLDSA_N; n++) {
            acc[n] = 0;
        }
        for (int j = 0; j < MLDSA_L; j++) {
            const int64_t *aij = mat_a + (i * MLDSA_L + j) * MLDSA_N;
            const int64_t *zj = z_hat + j * MLDSA_N;
            for (int n = 0; n < MLDSA_N; n++) {
                acc[n] = add_q(acc[n], mont_mul(aij[n], zj[n]));
            }
        }
        const int64_t *ti = t1d_hat + i * MLDSA_N;
        for (int n = 0; n < MLDSA_N; n++) {
            acc[n] = sub_q(acc[n], mont_mul(c_hat[n], ti[n]));
        }
        poly_inv_ntt_mont(acc, zetas);
        (*ntt_calls)++;
        const int64_t *hi = h + i * MLDSA_N;
        int64_t *wi = w1_out + i * MLDSA_N;
        for (int n = 0; n < MLDSA_N; n++) {
            wi[n] = use_hint(hi[n], acc[n]);
        }
    }
    return hash_challenge_seed(w1_out, msg_tag) == cseed ? 1 : 0;
}

static int parse_scale(const char *s) {
    if (!s || !*s) {
        return 1;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') {
            return 1;
        }
        acc = acc * 10 + (*p - '0');
        if (acc > 1000000) {
            return 1;
        }
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int trials = 64 * scale;
    int64_t zetas[MLDSA_N];
    build_zetas(zetas);

    int64_t mat_a[MLDSA_K * MLDSA_L * MLDSA_N];
    int64_t s1[MLDSA_L * MLDSA_N], s2[MLDSA_K * MLDSA_N];
    int64_t s1_hat[MLDSA_L * MLDSA_N], s2_hat[MLDSA_K * MLDSA_N];
    int64_t t_vec[MLDSA_K * MLDSA_N], t1[MLDSA_K * MLDSA_N], t0[MLDSA_K * MLDSA_N];
    int64_t t0_hat[MLDSA_K * MLDSA_N], t1d_hat[MLDSA_K * MLDSA_N];
    int64_t y[MLDSA_L * MLDSA_N], y_hat[MLDSA_L * MLDSA_N];
    int64_t w[MLDSA_K * MLDSA_N], w1[MLDSA_K * MLDSA_N];
    int64_t c_hat[MLDSA_N], z[MLDSA_L * MLDSA_N], wmcs2[MLDSA_K * MLDSA_N];
    int64_t h[MLDSA_K * MLDSA_N], tmp[MLDSA_N], w1_v[MLDSA_K * MLDSA_N];

    uint32_t rng = 0x204D4C44U;
    uint64_t fnv = 0xCBF29CE484222325ULL;
    int64_t ok_valid = 0;
    int64_t ok_reject = 0;
    int64_t sign_iters = 0;
    int64_t hint_sum = 0;
    int64_t ntt_calls = 0;

    for (int tr = 0; tr < trials; tr++) {
        rng = expand_matrix_a(mat_a, rng);
        rng = sample_eta_vec(s1, MLDSA_L, rng);
        rng = sample_eta_vec(s2, MLDSA_K, rng);
        for (int i = 0; i < MLDSA_L * MLDSA_N; i++) s1_hat[i] = s1[i];
        for (int i = 0; i < MLDSA_K * MLDSA_N; i++) s2_hat[i] = s2[i];
        for (int j = 0; j < MLDSA_L; j++) {
            poly_ntt(s1_hat + j * MLDSA_N, zetas);
            ntt_calls++;
        }
        for (int i = 0; i < MLDSA_K; i++) {
            poly_ntt(s2_hat + i * MLDSA_N, zetas);
            ntt_calls++;
        }
        mat_vec_mul_intt(t_vec, mat_a, s1_hat, zetas, &ntt_calls);
        for (int i = 0; i < MLDSA_K * MLDSA_N; i++) {
            int64_t tv = add_q(t_vec[i], s2[i]);
            power2round(tv, &t1[i], &t0[i]);
            t0_hat[i] = t0[i];
            t1d_hat[i] = (t1[i] << MLDSA_D) % MLDSA_Q;
        }
        for (int i = 0; i < MLDSA_K; i++) {
            poly_ntt(t0_hat + i * MLDSA_N, zetas);
            poly_ntt(t1d_hat + i * MLDSA_N, zetas);
            ntt_calls += 2;
        }

        rng = xs32(rng);
        uint32_t msg_tag = rng ^ (uint32_t)(tr * 2654435761U);
        uint32_t cseed = 1U;
        int64_t hw = 0;

        for (;;) {
            sign_iters++;
            rng = sample_y_vec(y, rng);
            for (int i = 0; i < MLDSA_L * MLDSA_N; i++) y_hat[i] = y[i];
            for (int j = 0; j < MLDSA_L; j++) {
                poly_ntt(y_hat + j * MLDSA_N, zetas);
                ntt_calls++;
            }
            mat_vec_mul_intt(w, mat_a, y_hat, zetas, &ntt_calls);
            for (int i = 0; i < MLDSA_K * MLDSA_N; i++) {
                int64_t r1 = 0, r0 = 0;
                decompose(w[i], &r1, &r0);
                w1[i] = r1;
            }
            cseed = hash_challenge_seed(w1, msg_tag);
            sample_in_ball(c_hat, cseed);
            poly_ntt(c_hat, zetas);
            ntt_calls++;

            int ok = 1;
            for (int j = 0; j < MLDSA_L && ok; j++) {
                const int64_t *sj = s1_hat + j * MLDSA_N;
                for (int n = 0; n < MLDSA_N; n++) {
                    tmp[n] = mont_mul(c_hat[n], sj[n]);
                }
                poly_inv_ntt_mont(tmp, zetas);
                ntt_calls++;
                int64_t *zj = z + j * MLDSA_N;
                const int64_t *yj = y + j * MLDSA_N;
                for (int n = 0; n < MLDSA_N; n++) {
                    zj[n] = add_q(yj[n], tmp[n]);
                    if (centered_abs(zj[n]) >= MLDSA_GAMMA1 - MLDSA_BETA) {
                        ok = 0;
                    }
                }
            }
            if (!ok) continue;

            for (int i = 0; i < MLDSA_K && ok; i++) {
                const int64_t *si = s2_hat + i * MLDSA_N;
                for (int n = 0; n < MLDSA_N; n++) {
                    tmp[n] = mont_mul(c_hat[n], si[n]);
                }
                poly_inv_ntt_mont(tmp, zetas);
                ntt_calls++;
                int64_t *wi = wmcs2 + i * MLDSA_N;
                const int64_t *wsrc = w + i * MLDSA_N;
                for (int n = 0; n < MLDSA_N; n++) {
                    wi[n] = sub_q(wsrc[n], tmp[n]);
                    int64_t r1 = 0, r0 = 0;
                    decompose(wi[n], &r1, &r0);
                    int64_t ar0 = r0 < 0 ? -r0 : r0;
                    if (ar0 >= MLDSA_GAMMA2 - MLDSA_BETA) {
                        ok = 0;
                    }
                }
            }
            if (!ok) continue;

            hw = 0;
            for (int i = 0; i < MLDSA_K && ok; i++) {
                const int64_t *ti = t0_hat + i * MLDSA_N;
                for (int n = 0; n < MLDSA_N; n++) {
                    tmp[n] = mont_mul(c_hat[n], ti[n]);
                }
                poly_inv_ntt_mont(tmp, zetas);
                ntt_calls++;
                int64_t *hi = h + i * MLDSA_N;
                const int64_t *wi = wmcs2 + i * MLDSA_N;
                for (int n = 0; n < MLDSA_N; n++) {
                    if (centered_abs(tmp[n]) >= MLDSA_GAMMA2) {
                        ok = 0;
                    }
                    int64_t neg = tmp[n] == 0 ? 0 : MLDSA_Q - tmp[n];
                    hi[n] = make_hint(neg, add_q(wi[n], tmp[n]));
                    hw += hi[n];
                }
            }
            if (ok && hw <= MLDSA_OMEGA) {
                break;
            }
        }

        hint_sum += hw;
        ok_valid += verify_sig(mat_a, t1d_hat, z, h, cseed, msg_tag, zetas, w1_v, &ntt_calls);
        int bad_idx = (tr * 73) % (MLDSA_L * MLDSA_N);
        z[bad_idx] = add_q(z[bad_idx], 1);
        int bad_ok = verify_sig(mat_a, t1d_hat, z, h, cseed, msg_tag, zetas, w1_v, &ntt_calls);
        ok_reject += (bad_ok == 0 ? 1 : 0);
        z[bad_idx] = sub_q(z[bad_idx], 1);

        fnv = fnv_u32(fnv, cseed);
        for (int i = 0; i < MLDSA_K * MLDSA_N; i += 16) {
            fnv = fnv_u32(fnv, (uint32_t)t1[i]);
            fnv = fnv_u32(fnv, (uint32_t)z[i]);
            fnv = fnv_u32(fnv, (uint32_t)h[i]);
            fnv = fnv_u32(fnv, (uint32_t)w1[i]);
        }
    }

    printf(
        "crypto_ml_dsa_dilithium_ntt scale=%d trials=%d n=%d q=%lld k=%d l=%d\n",
        scale, trials, MLDSA_N, (long long)MLDSA_Q, MLDSA_K, MLDSA_L
    );
    printf(
        "result ok_valid=%lld/%d ok_reject=%lld/%d sign_iters=%lld hint_sum=%lld ntt_calls=%lld fnv64=%016llx\n",
        (long long)ok_valid, trials, (long long)ok_reject, trials,
        (long long)sign_iters, (long long)hint_sum, (long long)ntt_calls,
        (unsigned long long)fnv
    );
    return 0;
}
