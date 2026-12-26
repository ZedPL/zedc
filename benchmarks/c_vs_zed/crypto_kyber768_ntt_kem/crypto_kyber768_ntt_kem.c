/*
 * ML-KEM-768 / Kyber768 Modular NTT & Fujisaki-Okamoto KEM Benchmark (C99).
 *
 * Implements FIPS 203 ML-KEM-768 parameters (q=3329, n=256, k=3, eta1=2, eta2=2, du=10, dv=4):
 *   - Cooley-Tukey forward NTT and Gentleman-Sande inverse NTT in R_q = Z_3329[X]/(X^256 + 1)
 *   - Signed Montgomery reduction (R=2^16, q^-1 mod 2^16 = -3327) and Barrett reduction
 *   - Degree-2 basemul, 3x3 NTT matrix-vector multiplication (A*s + e, A^T*r + e1)
 *   - Exact integer Compress_d / Decompress_d (du=10, dv=4, dm=1)
 *   - Full KeyGen, Encaps, Decaps (FO re-encryption), and implicit-rejection tamper verification
 *   - Bit-exact 64-bit FNV-1a checksum matching crypto_kyber768_ntt_kem.zed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define Q 3329
#define QINV (-3327)
#define R_MOD_Q 2285
#define R2_MOD_Q 1353
#define F_INVNTT 1441
#define N 256
#define K 3
#define KN (K * N)
#define A_LEN (K * K * N)
#define DU 10
#define DV 4

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static U64 u64_init(void) {
    U64 h = {3421674724u, 2216829733u};
    return h;
}

static U64 fnv_u32(U64 h, int64_t v) {
    uint32_t uv = (uint32_t)(v & 0xffffffffLL);
    uint64_t hi = (uint64_t)h.hi;
    uint64_t lo = (uint64_t)h.lo;
    for (int k = 0; k < 4; ++k) {
        uint64_t x = lo ^ ((uint64_t)((uv >> (k * 8)) & 255u));
        uint64_t p = x * 435ULL;
        hi = (hi * 435ULL + (p >> 32) + (x & 16777215ULL) * 256ULL) & 0xffffffffULL;
        lo = p & 0xffffffffULL;
    }
    U64 out = {(uint32_t)hi, (uint32_t)lo};
    return out;
}

static U64 fnv_arr(U64 h, const int *a, int n) {
    for (int i = 0; i < n; ++i) {
        h = fnv_u32(h, (int64_t)a[i]);
    }
    return h;
}

static int64_t lcg(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int s16(int x) {
    int y = x & 65535;
    return (y >= 32768) ? (y - 65536) : y;
}

static int mont_reduce(int a) {
    int t = s16(s16(a) * QINV);
    return (a - t * Q) / 65536;
}

static int fqmul(int a, int b) {
    return mont_reduce(a * b);
}

static int barrett_reduce(int a) {
    int t = (20159 * a + 1107296256) / 67108864 - 16;
    return a - t * Q;
}

static int mod_q(int x) {
    int r = x % Q;
    return (r < 0) ? (r + Q) : r;
}

static int center_q(int x) {
    int r = mod_q(x);
    return (r > 1664) ? (r - Q) : r;
}

static int br7(int x) {
    int r = 0;
    for (int i = 0; i < 7; ++i) {
        r = (r << 1) | ((x >> i) & 1);
    }
    return r;
}

static int pow_mod(int base, int exp) {
    int acc = 1;
    int b = mod_q(base);
    int e = exp;
    while (e > 0) {
        if ((e & 1) != 0) {
            acc = (acc * b) % Q;
        }
        b = (b * b) % Q;
        e >>= 1;
    }
    return acc;
}

static void build_zetas(int zetas[128]) {
    for (int i = 0; i < 128; ++i) {
        int z = pow_mod(17, br7(i));
        zetas[i] = center_q(z * R_MOD_Q);
    }
}

static void ntt_poly(int p[N], const int zetas[128]) {
    int k = 1;
    for (int len = 128; len >= 2; len >>= 1) {
        for (int start = 0; start < N; start += 2 * len) {
            int zeta = zetas[k++];
            for (int j = start; j < start + len; ++j) {
                int t = fqmul(zeta, p[j + len]);
                p[j + len] = p[j] - t;
                p[j] = p[j] + t;
            }
        }
    }
    for (int i = 0; i < N; ++i) {
        p[i] = barrett_reduce(p[i]);
    }
}

static void invntt_poly(int p[N], const int zetas[128]) {
    int k = 127;
    for (int len = 2; len <= 128; len <<= 1) {
        for (int start = 0; start < N; start += 2 * len) {
            int zeta = zetas[k--];
            for (int j = start; j < start + len; ++j) {
                int t = p[j];
                p[j] = barrett_reduce(t + p[j + len]);
                p[j + len] = fqmul(zeta, p[j + len] - t);
            }
        }
    }
    for (int i = 0; i < N; ++i) {
        p[i] = fqmul(p[i], F_INVNTT);
    }
}

static void poly_basemul_acc(int out[N], const int a[N], const int b[N], const int zetas[128]) {
    for (int i = 0; i < 64; ++i) {
        int idx = 4 * i;
        int g = zetas[64 + i];
        int c0 = fqmul(fqmul(a[idx + 1], b[idx + 1]), g) + fqmul(a[idx], b[idx]);
        int c1 = fqmul(a[idx], b[idx + 1]) + fqmul(a[idx + 1], b[idx]);
        int c2 = fqmul(fqmul(a[idx + 3], b[idx + 3]), -g) + fqmul(a[idx + 2], b[idx + 2]);
        int c3 = fqmul(a[idx + 2], b[idx + 3]) + fqmul(a[idx + 3], b[idx + 2]);
        out[idx] = barrett_reduce(out[idx] + c0);
        out[idx + 1] = barrett_reduce(out[idx + 1] + c1);
        out[idx + 2] = barrett_reduce(out[idx + 2] + c2);
        out[idx + 3] = barrett_reduce(out[idx + 3] + c3);
    }
}

static void vec_ntt(int dst[KN], const int src[KN], const int zetas[128]) {
    for (int i = 0; i < KN; ++i) {
        dst[i] = src[i];
    }
    for (int r = 0; r < K; ++r) {
        ntt_poly(&dst[r * N], zetas);
    }
}

static void vec_invntt(int dst[KN], const int src[KN], const int zetas[128]) {
    for (int i = 0; i < KN; ++i) {
        dst[i] = src[i];
    }
    for (int r = 0; r < K; ++r) {
        invntt_poly(&dst[r * N], zetas);
    }
}

static void mat_vec_mul(
    int dst[KN],
    const int mat[A_LEN],
    const int vec[KN],
    const int zetas[128],
    int transpose,
    int to_mont
) {
    for (int i = 0; i < KN; ++i) {
        dst[i] = 0;
    }
    for (int r = 0; r < K; ++r) {
        for (int c = 0; c < K; ++c) {
            int m_idx = transpose ? (c * K + r) : (r * K + c);
            poly_basemul_acc(&dst[r * N], &mat[m_idx * N], &vec[c * N], zetas);
        }
        if (to_mont) {
            for (int i = 0; i < N; ++i) {
                dst[r * N + i] = fqmul(dst[r * N + i], R2_MOD_Q);
            }
        }
    }
}

static void vec_dot(int dst[N], const int a[KN], const int b[KN], const int zetas[128]) {
    for (int i = 0; i < N; ++i) {
        dst[i] = 0;
    }
    for (int r = 0; r < K; ++r) {
        poly_basemul_acc(dst, &a[r * N], &b[r * N], zetas);
    }
}

static int compress_coeff(int x, int d) {
    int u = mod_q(x);
    return (((u << (d + 1)) + Q) / (2 * Q)) & ((1 << d) - 1);
}

static int decompress_coeff(int y, int d) {
    return (y * Q + (1 << (d - 1))) >> d;
}

static void compress_arr(int *dst, const int *src, int len, int d) {
    for (int i = 0; i < len; ++i) {
        dst[i] = compress_coeff(src[i], d);
    }
}

static void decompress_arr(int *dst, const int *src, int len, int d) {
    for (int i = 0; i < len; ++i) {
        dst[i] = decompress_coeff(src[i], d);
    }
}

static int64_t sample_mat_ntt(int mat[A_LEN], int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < A_LEN; ++i) {
        int cand = Q;
        while (cand >= Q) {
            s = lcg(s);
            cand = (int)((s >> 12) & 4095LL);
        }
        mat[i] = cand;
    }
    return s;
}

static int64_t sample_cbd2(int *dst, int len, int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < len; ++i) {
        s = lcg(s);
        int x = (int)((s >> 16) & 15LL);
        int a = (x & 1) + ((x >> 1) & 1);
        int b = ((x >> 2) & 1) + ((x >> 3) & 1);
        dst[i] = a - b;
    }
    return s;
}

static int64_t sample_msg(int msg[N], int64_t seed) {
    int64_t s = seed;
    for (int i = 0; i < N; ++i) {
        s = lcg(s);
        msg[i] = (int)((s >> 20) & 1LL);
    }
    return s;
}

static int arrays_eq(const int *a, const int *b, int len) {
    for (int i = 0; i < len; ++i) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static int count_eq(const int *a, const int *b, int len) {
    int cnt = 0;
    for (int i = 0; i < len; ++i) {
        if (a[i] == b[i]) {
            cnt += 1;
        }
    }
    return cnt;
}

static U64 derive_kdf(const int *tag_arr, int tag_len, U64 ctx) {
    U64 h = fnv_u32(fnv_u32(u64_init(), (int64_t)ctx.hi), (int64_t)ctx.lo);
    return fnv_arr(h, tag_arr, tag_len);
}

static void pke_encrypt(
    int cu[KN],
    int cv[N],
    const int mat[A_LEN],
    const int t_hat[KN],
    const int msg[N],
    int64_t coins,
    const int zetas[128]
) {
    int r[KN], e1[KN], e2[N], r_hat[KN], u_hat[KN], u_raw[KN], u_vec[KN], v_hat[N], v_poly[N];
    int64_t s = sample_cbd2(r, KN, coins);
    s = sample_cbd2(e1, KN, s);
    (void)sample_cbd2(e2, N, s);
    vec_ntt(r_hat, r, zetas);
    mat_vec_mul(u_hat, mat, r_hat, zetas, 1, 0);
    vec_invntt(u_raw, u_hat, zetas);
    for (int i = 0; i < KN; ++i) {
        u_vec[i] = mod_q(u_raw[i] + e1[i]);
    }
    vec_dot(v_hat, t_hat, r_hat, zetas);
    invntt_poly(v_hat, zetas);
    for (int i = 0; i < N; ++i) {
        v_poly[i] = mod_q(v_hat[i] + e2[i] + msg[i] * 1665);
    }
    compress_arr(cu, u_vec, KN, DU);
    compress_arr(cv, v_poly, N, DV);
}

static void pke_decrypt(
    int msg_out[N],
    const int s_hat[KN],
    const int cu[KN],
    const int cv[N],
    const int zetas[128]
) {
    int u_dec[KN], v_dec[N], u_hat[KN], w_hat[N], w_poly[N];
    decompress_arr(u_dec, cu, KN, DU);
    decompress_arr(v_dec, cv, N, DV);
    vec_ntt(u_hat, u_dec, zetas);
    vec_dot(w_hat, s_hat, u_hat, zetas);
    invntt_poly(w_hat, zetas);
    for (int i = 0; i < N; ++i) {
        w_poly[i] = mod_q(v_dec[i] - w_hat[i]);
    }
    compress_arr(msg_out, w_poly, N, 1);
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    int acc = 0;
    int i = 0;
    while (s[i] != '\0') {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000) {
            return 1;
        }
        acc = acc * 10 + (s[i] - '0');
        i += 1;
    }
    return (i > 0 && acc > 0 && acc <= 1000000) ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int rounds = 16 * scale;
    int zetas[128];
    build_zetas(zetas);

    int mat[A_LEN], s_vec[KN], e_vec[KN], s_hat[KN], e_hat[KN], t_hat[KN];
    int s0_chk[N], msg[N], z_rej[N], cu[KN], cv[N], msg_dec[N], cu2[KN], cv2[N];
    int cv_bad[N], msg_bad[N], cu_bad[KN], cv_bad2[N];

    int ntt_ok = 0;
    int kem_ok = 0;
    int fo_ok = 0;
    int tamper_ok = 0;
    int msg_bits = 0;
    int ntt_calls = 0;
    U64 h = u64_init();

    for (int rnd = 0; rnd < rounds; ++rnd) {
        int64_t seed0 = lcg(123456789LL + (int64_t)rnd * 104729LL);
        int64_t s1 = sample_mat_ntt(mat, seed0);
        int64_t s2 = sample_cbd2(s_vec, KN, s1);
        int64_t s3 = sample_cbd2(e_vec, KN, s2);
        int64_t s4 = sample_msg(msg, s3);
        (void)sample_msg(z_rej, s4);

        vec_ntt(s_hat, s_vec, zetas);
        vec_ntt(e_hat, e_vec, zetas);
        mat_vec_mul(t_hat, mat, s_hat, zetas, 0, 1);
        for (int i = 0; i < KN; ++i) {
            t_hat[i] = mod_q(t_hat[i] + e_hat[i]);
        }

        for (int i = 0; i < N; ++i) {
            s0_chk[i] = s_vec[i];
        }
        ntt_poly(s0_chk, zetas);
        invntt_poly(s0_chk, zetas);
        int rt_ok = 1;
        for (int i = 0; i < N; ++i) {
            if (mod_q(mont_reduce(s0_chk[i])) != mod_q(s_vec[i])) {
                rt_ok = 0;
            }
        }
        ntt_ok += rt_ok;

        U64 pk_h = fnv_arr(u64_init(), t_hat, KN);
        U64 coins_h = derive_kdf(msg, N, pk_h);
        int64_t coins = (int64_t)(coins_h.lo & 2147483647u);

        pke_encrypt(cu, cv, mat, t_hat, msg, coins, zetas);
        U64 ct_h = fnv_arr(fnv_arr(u64_init(), cu, KN), cv, N);
        U64 ss_enc = derive_kdf(msg, N, ct_h);

        pke_decrypt(msg_dec, s_hat, cu, cv, zetas);
        U64 coins2_h = derive_kdf(msg_dec, N, pk_h);
        int64_t coins2 = (int64_t)(coins2_h.lo & 2147483647u);
        pke_encrypt(cu2, cv2, mat, t_hat, msg_dec, coins2, zetas);
        int reenc_ok = arrays_eq(cu2, cu, KN) && arrays_eq(cv2, cv, N);
        U64 ss_dec = reenc_ok ? derive_kdf(msg_dec, N, ct_h) : derive_kdf(z_rej, N, ct_h);
        int ss_match = (ss_enc.hi == ss_dec.hi) && (ss_enc.lo == ss_dec.lo);

        for (int i = 0; i < N; ++i) {
            cv_bad[i] = cv[i];
        }
        int flip_idx = (rnd * 17 + 3) & 255;
        cv_bad[flip_idx] = (cv_bad[flip_idx] ^ 7) & 15;
        U64 ct_bad_h = fnv_arr(fnv_arr(u64_init(), cu, KN), cv_bad, N);
        pke_decrypt(msg_bad, s_hat, cu, cv_bad, zetas);
        U64 coins_bad_h = derive_kdf(msg_bad, N, pk_h);
        int64_t coins_bad = (int64_t)(coins_bad_h.lo & 2147483647u);
        pke_encrypt(cu_bad, cv_bad2, mat, t_hat, msg_bad, coins_bad, zetas);
        int bad_reenc = arrays_eq(cu_bad, cu, KN) && arrays_eq(cv_bad2, cv_bad, N);
        U64 ss_bad = bad_reenc ? derive_kdf(msg_bad, N, ct_bad_h) : derive_kdf(z_rej, N, ct_bad_h);
        int rej_ok = (!bad_reenc) && ((ss_bad.hi != ss_enc.hi) || (ss_bad.lo != ss_enc.lo));

        kem_ok += ss_match;
        fo_ok += reenc_ok;
        tamper_ok += rej_ok;
        msg_bits += count_eq(msg_dec, msg, N);
        ntt_calls += 37;

        h = fnv_u32(fnv_u32(h, (int64_t)ss_dec.hi), (int64_t)ss_dec.lo);
        h = fnv_u32(fnv_u32(h, (int64_t)ss_bad.hi), (int64_t)ss_bad.lo);
        h = fnv_u32(h, (int64_t)t_hat[rnd % KN]);
        h = fnv_u32(h, (int64_t)cu[rnd % KN]);
        h = fnv_u32(h, (int64_t)cv[rnd % N]);
    }

    int ok = (ntt_ok == rounds) && (kem_ok == rounds) && (fo_ok == rounds) && (tamper_ok == rounds)
        && (msg_bits == rounds * N);
    printf(
        "crypto_kyber768_ntt_kem scale=%d rounds=%d q=%d n=%d k=%d ntt_ok=%d/%d kem_ok=%d/%d "
        "fo_ok=%d/%d tamper_ok=%d/%d msg_bits=%d/%d ntt_calls=%d ok=%d checksum=%08x%08x\n",
        scale,
        rounds,
        Q,
        N,
        K,
        ntt_ok,
        rounds,
        kem_ok,
        rounds,
        fo_ok,
        rounds,
        tamper_ok,
        rounds,
        msg_bits,
        rounds * N,
        ntt_calls,
        ok,
        h.hi,
        h.lo
    );
    return ok ? 0 : 1;
}
