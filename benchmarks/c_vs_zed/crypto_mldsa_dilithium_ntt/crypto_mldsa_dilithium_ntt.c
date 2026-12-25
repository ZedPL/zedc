/*
 * Deterministic FIPS 204 ML-DSA-65 (Dilithium3) NTT/INTT, Matrix-Vector Expansion,
 * Fiat-Shamir-with-Aborts Rejection Sampling & Signature Verify Hot Loop Benchmark.
 *
 * Ring: R_q = Z_q[X]/(X^256 + 1), q = 8380417, K = 6, L = 5, d = 13,
 * tau = 49, eta = 4, gamma1 = 2^19, gamma2 = 261888, beta = 196, omega = 55.
 * Overflow-free signed 64-bit Montgomery arithmetic; bit-exact parity with Pure Zed.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N = 256,
    Q = 8380417,
    K = 6,
    L = 5,
    TAU = 49,
    ETA = 4,
    GAMMA1 = 524288,
    GAMMA2 = 261888,
    ALPHA = 523776,
    BETA = 196,
    OMEGA = 55,
    Z_BOUND = GAMMA1 - BETA,
    R0_BOUND = GAMMA2 - BETA,
    F_STD = 16382,
    F_MONT = 41978,
    BASE_TRIALS = 96,
    VERIFY_REPS = 12
};

static const int64_t M32 = 4294967295LL;
static const int64_t QINV = 58728449LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Fnv64;

static inline Fnv64 fnv_init(void) {
    Fnv64 h = {3421674724LL, 2216829733LL};
    return h;
}

static inline Fnv64 fnv_u32(Fnv64 h, int64_t v) {
    for (int i = 0; i < 4; i++) {
        int64_t xlo = (h.lo & M32) ^ ((v >> (i * 8)) & 255LL);
        int64_t p = xlo * 435LL;
        int64_t nhi = ((h.hi & M32) * 435LL + (p >> 32) + (xlo & 16777215LL) * 256LL) & M32;
        h.hi = nhi;
        h.lo = p & M32;
    }
    return h;
}

static inline int64_t xs32(int64_t s) {
    int64_t s1 = (s ^ (s << 13)) & M32;
    int64_t s2 = (s1 ^ (s1 >> 17)) & M32;
    return (s2 ^ (s2 << 5)) & M32;
}

static inline int64_t add_q(int64_t a, int64_t b) {
    int64_t s = a + b;
    return s >= Q ? s - Q : s;
}

static inline int64_t sub_q(int64_t a, int64_t b) {
    int64_t d = a - b;
    return d < 0 ? d + Q : d;
}

static inline int64_t mont_mul(int64_t a, int64_t b) {
    int64_t p = a * b;
    int64_t t = ((p & M32) * QINV) & M32;
    int64_t u = ((M32 + 1LL) - t) & M32;
    int64_t r = (p + u * (int64_t)Q) >> 32;
    return r >= Q ? r - Q : r;
}

static inline int64_t center_abs(int64_t c) {
    int64_t v = c > (Q >> 1) ? c - Q : c;
    return v < 0 ? -v : v;
}

static void build_zetas(int64_t zetas[N]) {
    int64_t pows[N];
    int64_t cur = 1;
    for (int i = 0; i < N; i++) {
        pows[i] = (cur << 32) % Q;
        cur = (cur * 1753LL) % Q;
    }
    for (int k = 0; k < N; k++) {
        int b0 = ((k & 1) << 7) | ((k & 2) << 5);
        int b1 = ((k & 4) << 3) | ((k & 8) << 1);
        int b2 = ((k & 16) >> 1) | ((k & 32) >> 3);
        int b3 = ((k & 64) >> 5) | ((k & 128) >> 7);
        zetas[k] = pows[b0 | b1 | b2 | b3];
    }
}

static void poly_ntt(int64_t *a, const int64_t zetas[N]) {
    int k = 0;
    for (int len = 128; len >= 1; len >>= 1) {
        for (int start = 0; start < N; start += 2 * len) {
            int64_t z = zetas[++k];
            for (int j = start; j < start + len; j++) {
                int64_t t = mont_mul(z, a[j + len]);
                a[j + len] = sub_q(a[j], t);
                a[j] = add_q(a[j], t);
            }
        }
    }
}

static void poly_inv_ntt(int64_t *a, const int64_t zetas[N], int64_t scale_f) {
    int k = N;
    for (int len = 1; len < N; len <<= 1) {
        for (int start = 0; start < N; start += 2 * len) {
            int64_t nz = Q - zetas[--k];
            for (int j = start; j < start + len; j++) {
                int64_t t = a[j];
                int64_t v = a[j + len];
                a[j] = add_q(t, v);
                a[j + len] = mont_mul(nz, sub_q(t, v));
            }
        }
    }
    for (int j = 0; j < N; j++) {
        a[j] = mont_mul(a[j], scale_f);
    }
}

static void power2round(int64_t r, int64_t *hi_out, int64_t *lo_mod_q) {
    int64_t hi = (r + 4095LL) >> 13;
    int64_t lo = r - (hi << 13);
    *hi_out = hi;
    *lo_mod_q = lo < 0 ? lo + Q : lo;
}

static void decompose(int64_t r, int64_t *r1_out, int64_t *r0_out) {
    int64_t rem = r % ALPHA;
    int64_t r0 = rem > GAMMA2 ? rem - ALPHA : rem;
    if (r - r0 == Q - 1) {
        *r1_out = 0;
        *r0_out = r0 - 1;
    } else {
        *r1_out = (r - r0) / ALPHA;
        *r0_out = r0;
    }
}

static inline int64_t high_bits(int64_t r) {
    int64_t r1 = 0, r0 = 0;
    decompose(r, &r1, &r0);
    return r1;
}

static inline int64_t make_hint(int64_t z0, int64_t r) {
    return high_bits(r) != high_bits(add_q(r, z0)) ? 1 : 0;
}

static inline int64_t use_hint(int64_t h, int64_t r) {
    int64_t r1 = 0, r0 = 0;
    decompose(r, &r1, &r0);
    if (h == 0) {
        return r1;
    }
    return r0 > 0 ? ((r1 + 1) & 15) : ((r1 + 15) & 15);
}

static int64_t expand_a(int64_t mat_a[K * L * N], int64_t rng, int64_t *draws_out) {
    int64_t draws = 0;
    for (int idx = 0; idx < K * L * N; idx++) {
        int64_t cand = Q;
        while (cand >= Q) {
            rng = xs32(rng);
            cand = rng & 8388607LL;
            draws++;
        }
        mat_a[idx] = cand;
    }
    *draws_out = draws;
    return rng;
}

static int64_t sample_eta_vec(int64_t *dst, int polys, int64_t rng) {
    for (int idx = 0; idx < polys * N; idx++) {
        int64_t nib = 9;
        while (nib >= 9) {
            rng = xs32(rng);
            nib = rng & 15LL;
        }
        int64_t c = ETA - nib;
        dst[idx] = c < 0 ? c + Q : c;
    }
    return rng;
}

static int64_t expand_mask(int64_t y[L * N], int64_t rng) {
    for (int idx = 0; idx < L * N; idx++) {
        rng = xs32(rng);
        int64_t v = GAMMA1 - (rng & 1048575LL);
        y[idx] = v < 0 ? v + Q : v;
    }
    return rng;
}

static void sample_in_ball(int64_t c[N], int64_t seed) {
    for (int i = 0; i < N; i++) {
        c[i] = 0;
    }
    int64_t s = seed == 0 ? 1 : seed;
    for (int i = N - TAU; i < N; i++) {
        int64_t j = N;
        while (j > i) {
            s = xs32(s);
            j = s & 255LL;
        }
        s = xs32(s);
        int64_t sign = (s & 1LL) == 0 ? 1 : Q - 1;
        c[i] = c[j];
        c[j] = sign;
    }
}

static void mat_vec_mul(
    int64_t out[K * N], const int64_t mat_a[K * L * N],
    const int64_t v_hat[L * N], const int64_t zetas[N], int64_t *ntt_ops
) {
    for (int r = 0; r < K; r++) {
        int64_t *dst = out + r * N;
        for (int j = 0; j < N; j++) {
            dst[j] = 0;
        }
        for (int col = 0; col < L; col++) {
            const int64_t *a_rc = mat_a + (r * L + col) * N;
            const int64_t *vc = v_hat + col * N;
            for (int j = 0; j < N; j++) {
                dst[j] = add_q(dst[j], mont_mul(a_rc[j], vc[j]));
            }
        }
        poly_inv_ntt(dst, zetas, F_MONT);
        (*ntt_ops)++;
    }
}

static void poly_vec_mul_c(
    int64_t *out, const int64_t c_hat[N], const int64_t *v_hat,
    int polys, const int64_t zetas[N], int64_t *ntt_ops
) {
    for (int p = 0; p < polys; p++) {
        int64_t *dst = out + p * N;
        const int64_t *src = v_hat + p * N;
        for (int j = 0; j < N; j++) {
            dst[j] = mont_mul(c_hat[j], src[j]);
        }
        poly_inv_ntt(dst, zetas, F_MONT);
        (*ntt_ops)++;
    }
}

static int64_t challenge_hash(int64_t msg_tag, const int64_t w1[K * N]) {
    Fnv64 h = fnv_u32(fnv_init(), msg_tag);
    for (int i = 0; i < K * N; i++) {
        h = fnv_u32(h, w1[i]);
    }
    int64_t seed = (h.hi ^ h.lo) & M32;
    return seed == 0 ? 1 : seed;
}

static int verify_sig(
    const int64_t mat_a[K * L * N], const int64_t t1d_hat[K * N],
    const int64_t z[L * N], const int64_t h[K * N], int64_t cseed,
    int64_t msg_tag, const int64_t zetas[N], int64_t w1_out[K * N],
    int64_t *ntt_ops
) {
    for (int i = 0; i < L * N; i++) {
        if (center_abs(z[i]) >= Z_BOUND) {
            return 0;
        }
    }
    int64_t hw = 0;
    for (int i = 0; i < K * N; i++) {
        hw += h[i];
    }
    if (hw > OMEGA) {
        return 0;
    }
    int64_t c_hat[N];
    sample_in_ball(c_hat, cseed);
    poly_ntt(c_hat, zetas);
    (*ntt_ops)++;

    int64_t z_hat[L * N];
    for (int i = 0; i < L * N; i++) {
        z_hat[i] = z[i];
    }
    for (int p = 0; p < L; p++) {
        poly_ntt(z_hat + p * N, zetas);
        (*ntt_ops)++;
    }

    int64_t w_approx[K * N];
    for (int r = 0; r < K; r++) {
        int64_t *dst = w_approx + r * N;
        for (int j = 0; j < N; j++) {
            dst[j] = 0;
        }
        for (int col = 0; col < L; col++) {
            const int64_t *a_rc = mat_a + (r * L + col) * N;
            const int64_t *zc = z_hat + col * N;
            for (int j = 0; j < N; j++) {
                dst[j] = add_q(dst[j], mont_mul(a_rc[j], zc[j]));
            }
        }
        const int64_t *t1r = t1d_hat + r * N;
        for (int j = 0; j < N; j++) {
            dst[j] = sub_q(dst[j], mont_mul(c_hat[j], t1r[j]));
        }
        poly_inv_ntt(dst, zetas, F_MONT);
        (*ntt_ops)++;
    }

    for (int i = 0; i < K * N; i++) {
        w1_out[i] = use_hint(h[i], w_approx[i]);
    }
    return challenge_hash(msg_tag, w1_out) == cseed ? 1 : 0;
}

static int test_ntt_roundtrip(const int64_t zetas[N]) {
    int64_t orig[N], work[N];
    int64_t rng = 305419896LL;
    for (int i = 0; i < N; i++) {
        rng = xs32(rng);
        orig[i] = rng % Q;
        work[i] = orig[i];
    }
    poly_ntt(work, zetas);
    poly_inv_ntt(work, zetas, F_STD);
    for (int i = 0; i < N; i++) {
        if (work[i] != orig[i]) {
            return 0;
        }
    }
    return 1;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) {
        return 1;
    }
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return 1;
        }
        acc = acc * 10 + (s[i] - '0');
        if (acc > 1000000) {
            return 1;
        }
    }
    return acc > 0 ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int trials = BASE_TRIALS * scale;

    int64_t zetas[N];
    build_zetas(zetas);
    int ntt_rt_ok = test_ntt_roundtrip(zetas);

    int64_t mat_a[K * L * N];
    int64_t s1_hat[L * N];
    int64_t s2_hat[K * N];
    int64_t t1[K * N];
    int64_t t0_hat[K * N];
    int64_t t1d_hat[K * N];
    int64_t y[L * N], y_hat[L * N];
    int64_t w[K * N], w1[K * N], w1_v[K * N];
    int64_t c_hat[N], cs1[L * N], cs2[K * N], ct0[K * N];
    int64_t z[L * N], h[K * N], r_vec[K * N];

    int64_t rng = 987654321LL;
    Fnv64 chk = fnv_init();
    int64_t total_a_draws = 0;
    int64_t sign_iters = 0;
    int64_t rej_z = 0, rej_r0 = 0, rej_ct0 = 0, rej_h = 0;
    int64_t hint_sum = 0;
    int64_t valid_ok = 0;
    int64_t tamper_rej = 0;
    int64_t ntt_ops = 2;

    for (int tr = 0; tr < trials; tr++) {
        int64_t draws = 0;
        rng = expand_a(mat_a, rng, &draws);
        total_a_draws += draws;

        rng = sample_eta_vec(s1_hat, L, rng);
        rng = sample_eta_vec(s2_hat, K, rng);
        for (int p = 0; p < L; p++) {
            poly_ntt(s1_hat + p * N, zetas);
            ntt_ops++;
        }
        mat_vec_mul(w, mat_a, s1_hat, zetas, &ntt_ops);
        for (int i = 0; i < K * N; i++) {
            int64_t ti = add_q(w[i], s2_hat[i]);
            int64_t hi = 0, lo = 0;
            power2round(ti, &hi, &lo);
            t1[i] = hi;
            t0_hat[i] = lo;
            t1d_hat[i] = (hi << 13) % Q;
        }
        for (int p = 0; p < K; p++) {
            poly_ntt(s2_hat + p * N, zetas);
            poly_ntt(t0_hat + p * N, zetas);
            poly_ntt(t1d_hat + p * N, zetas);
            ntt_ops += 3;
        }

        int64_t msg_tag = (int64_t)(tr + 1) * 2654435761LL & M32;
        int64_t cseed = 1;
        int64_t hw = 0;
        int signed_ok = 0;
        while (!signed_ok) {
            sign_iters++;
            rng = expand_mask(y, rng);
            for (int i = 0; i < L * N; i++) {
                y_hat[i] = y[i];
            }
            for (int p = 0; p < L; p++) {
                poly_ntt(y_hat + p * N, zetas);
                ntt_ops++;
            }
            mat_vec_mul(w, mat_a, y_hat, zetas, &ntt_ops);
            for (int i = 0; i < K * N; i++) {
                w1[i] = high_bits(w[i]);
            }
            cseed = challenge_hash(msg_tag, w1);
            sample_in_ball(c_hat, cseed);
            poly_ntt(c_hat, zetas);
            ntt_ops++;

            poly_vec_mul_c(cs1, c_hat, s1_hat, L, zetas, &ntt_ops);
            int z_bad = 0;
            for (int i = 0; i < L * N; i++) {
                z[i] = add_q(y[i], cs1[i]);
                if (center_abs(z[i]) >= Z_BOUND) {
                    z_bad = 1;
                }
            }
            if (z_bad) {
                rej_z++;
                continue;
            }

            poly_vec_mul_c(cs2, c_hat, s2_hat, K, zetas, &ntt_ops);
            int r0_bad = 0;
            for (int i = 0; i < K * N; i++) {
                r_vec[i] = sub_q(w[i], cs2[i]);
                int64_t r1 = 0, r0 = 0;
                decompose(r_vec[i], &r1, &r0);
                if (r0 <= -R0_BOUND || r0 >= R0_BOUND) {
                    r0_bad = 1;
                }
            }
            if (r0_bad) {
                rej_r0++;
                continue;
            }

            poly_vec_mul_c(ct0, c_hat, t0_hat, K, zetas, &ntt_ops);
            int ct0_bad = 0;
            for (int i = 0; i < K * N; i++) {
                if (center_abs(ct0[i]) >= GAMMA2) {
                    ct0_bad = 1;
                }
            }
            if (ct0_bad) {
                rej_ct0++;
                continue;
            }

            hw = 0;
            for (int i = 0; i < K * N; i++) {
                int64_t neg_ct0 = sub_q(0, ct0[i]);
                int64_t r_plus = add_q(r_vec[i], ct0[i]);
                h[i] = make_hint(neg_ct0, r_plus);
                hw += h[i];
            }
            if (hw > OMEGA) {
                rej_h++;
                continue;
            }
            signed_ok = 1;
        }
        hint_sum += hw;

        for (int rep = 0; rep < VERIFY_REPS; rep++) {
            int ok = verify_sig(mat_a, t1d_hat, z, h, cseed, msg_tag, zetas, w1_v, &ntt_ops);
            valid_ok += ok;
            if (rep == 0) {
                chk = fnv_u32(chk, cseed);
                chk = fnv_u32(chk, hw);
                chk = fnv_u32(chk, t1[tr % (K * N)]);
                for (int i = 0; i < K * N; i += 16) {
                    chk = fnv_u32(chk, w1_v[i]);
                }
                for (int i = 0; i < L * N; i += 16) {
                    chk = fnv_u32(chk, z[i]);
                }
            }
        }

        int64_t orig_z0 = z[0];
        z[0] = add_q(orig_z0, 1);
        int tamp_ok = verify_sig(mat_a, t1d_hat, z, h, cseed, msg_tag, zetas, w1_v, &ntt_ops);
        if (tamp_ok == 0) {
            tamper_rej++;
        }
        z[0] = orig_z0;
    }

    int64_t expected_valid = (int64_t)trials * VERIFY_REPS;
    printf(
        "crypto_mldsa_dilithium_ntt param=ML-DSA-65 k=%d l=%d n=%d q=%d scale=%d trials=%d "
        "verify_reps=%d\n"
        "result ntt_rt_ok=%d valid_ok=%" PRId64 "/%" PRId64 " tamper_rej=%" PRId64 "/%d "
        "a_draws=%" PRId64 " sign_iters=%" PRId64 " rej_z=%" PRId64 " rej_r0=%" PRId64
        " rej_ct0=%" PRId64 " rej_h=%" PRId64 " hint_sum=%" PRId64 " ntt_ops=%" PRId64
        " fnv64=%08" PRIx64 "%08" PRIx64 "\n",
        K, L, N, Q, scale, trials, VERIFY_REPS, ntt_rt_ok, valid_ok, expected_valid, tamper_rej,
        trials, total_a_draws, sign_iters, rej_z, rej_r0, rej_ct0, rej_h, hint_sum, ntt_ops,
        chk.hi, chk.lo
    );
    return (ntt_rt_ok == 1 && valid_ok == expected_valid && tamper_rej == trials) ? 0 : 1;
}
