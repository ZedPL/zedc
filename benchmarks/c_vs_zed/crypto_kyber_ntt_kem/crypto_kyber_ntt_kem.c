#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define Q 3329
#define QINV (-3327)
#define R2_MOD_Q 1353
#define F_INVNTT 1441
#define N 256
#define K 3
#define DU 10
#define DV 4
#define M32 0xffffffffULL
#define FNV_HI0 0xcbf29ce4ULL
#define FNV_LO0 0x84222325ULL

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

static int64_t s16(int64_t x) {
    int64_t y = x & 65535;
    return y >= 32768 ? y - 65536 : y;
}

static int64_t mont_reduce(int64_t a) {
    int64_t t = s16(s16(a) * QINV);
    return (a - t * Q) / 65536;
}

static int64_t fqmul(int64_t a, int64_t b) {
    return mont_reduce(a * b);
}

static int64_t barrett_reduce(int64_t a) {
    int64_t t = ((20159 * a + 1107296256) / 67108864) - 16;
    return a - t * Q;
}

static int64_t mod_q(int64_t x) {
    int64_t r = x % Q;
    return r < 0 ? r + Q : r;
}

static int64_t lcg(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static U64 fnv_u32(U64 h, int64_t v) {
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    uint64_t uv = (uint64_t)v & M32;
    for (int k = 0; k < 4; k++) {
        uint64_t x = lo ^ ((uv >> (k * 8)) & 255ULL);
        uint64_t p = x * 435ULL;
        hi = (hi * 435ULL + (p >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        lo = p & M32;
    }
    U64 out = {hi, lo};
    return out;
}

static U64 fnv_poly(U64 h, const int64_t *a, int len) {
    for (int i = 0; i < len; i++) {
        h = fnv_u32(h, a[i]);
    }
    return h;
}

static int64_t br7(int64_t x) {
    int64_t r = 0;
    for (int i = 0; i < 7; i++) {
        r = (r << 1) | ((x >> i) & 1);
    }
    return r;
}

static int64_t pow_mod_q(int64_t base, int64_t exp) {
    int64_t res = 1;
    int64_t b = mod_q(base);
    int64_t e = exp;
    while (e > 0) {
        if ((e & 1) != 0) res = (res * b) % Q;
        b = (b * b) % Q;
        e >>= 1;
    }
    return res;
}

static void build_zetas(int64_t zetas[128]) {
    int64_t r_mod = 65536 % Q;
    for (int i = 0; i < 128; i++) {
        int64_t v = (pow_mod_q(17, br7(i)) * r_mod) % Q;
        zetas[i] = v > (Q / 2) ? v - Q : v;
    }
}

static void ntt_poly(int64_t *r, const int64_t *zetas) {
    int k = 1;
    for (int len = 128; len >= 2; len >>= 1) {
        for (int start = 0; start < N; start += 2 * len) {
            int64_t zeta = zetas[k++];
            for (int j = start; j < start + len; j++) {
                int64_t t = fqmul(zeta, r[j + len]);
                r[j + len] = r[j] - t;
                r[j] = r[j] + t;
            }
        }
    }
    for (int i = 0; i < N; i++) {
        r[i] = barrett_reduce(r[i]);
    }
}

static void invntt_poly(int64_t *r, const int64_t *zetas) {
    int k = 127;
    for (int len = 2; len <= 128; len <<= 1) {
        for (int start = 0; start < N; start += 2 * len) {
            int64_t zeta = zetas[k--];
            for (int j = start; j < start + len; j++) {
                int64_t t = r[j];
                r[j] = barrett_reduce(t + r[j + len]);
                r[j + len] = fqmul(zeta, r[j + len] - t);
            }
        }
    }
    for (int i = 0; i < N; i++) {
        r[i] = fqmul(r[i], F_INVNTT);
    }
}

static void basemul_acc(int64_t *acc, const int64_t *a, const int64_t *b, const int64_t *zetas) {
    for (int i = 0; i < 64; i++) {
        int64_t z = zetas[64 + i];
        int idx0 = 4 * i;
        int64_t c0 = fqmul(fqmul(a[idx0 + 1], b[idx0 + 1]), z) + fqmul(a[idx0], b[idx0]);
        int64_t c1 = fqmul(a[idx0], b[idx0 + 1]) + fqmul(a[idx0 + 1], b[idx0]);
        acc[idx0] = barrett_reduce(acc[idx0] + c0);
        acc[idx0 + 1] = barrett_reduce(acc[idx0 + 1] + c1);

        int idx1 = idx0 + 2;
        int64_t d0 = fqmul(fqmul(a[idx1 + 1], b[idx1 + 1]), -z) + fqmul(a[idx1], b[idx1]);
        int64_t d1 = fqmul(a[idx1], b[idx1 + 1]) + fqmul(a[idx1 + 1], b[idx1]);
        acc[idx1] = barrett_reduce(acc[idx1] + d0);
        acc[idx1 + 1] = barrett_reduce(acc[idx1 + 1] + d1);
    }
}

static void vec_dot(int64_t *out, const int64_t *a, const int64_t *b, const int64_t *zetas) {
    for (int i = 0; i < N; i++) out[i] = 0;
    for (int k = 0; k < K; k++) {
        basemul_acc(out, a + k * N, b + k * N, zetas);
    }
}

static void mat_vec_mul(int64_t *out, const int64_t *mat, const int64_t *v,
                        const int64_t *zetas, int transpose, int to_mont) {
    for (int i = 0; i < K * N; i++) out[i] = 0;
    for (int r = 0; r < K; r++) {
        for (int c = 0; c < K; c++) {
            int m_idx = transpose ? (c * K + r) : (r * K + c);
            basemul_acc(out + r * N, mat + m_idx * N, v + c * N, zetas);
        }
        if (to_mont) {
            for (int j = 0; j < N; j++) {
                out[r * N + j] = fqmul(out[r * N + j], R2_MOD_Q);
            }
        }
    }
}

static int64_t sample_uniform(int64_t *out, int len, int64_t s) {
    for (int i = 0; i < len; i++) {
        s = lcg(s);
        out[i] = (s >> 4) % Q;
    }
    return s;
}

static int64_t sample_cbd2(int64_t *out, int len, int64_t s) {
    for (int i = 0; i < len; i++) {
        s = lcg(s);
        int64_t x = s >> 8;
        int64_t a = (x & 1) + ((x >> 1) & 1);
        int64_t b = ((x >> 2) & 1) + ((x >> 3) & 1);
        out[i] = a - b;
    }
    return s;
}

static int64_t sample_msg(int64_t *out, int64_t s) {
    for (int i = 0; i < N; i++) {
        s = lcg(s);
        out[i] = (s >> 16) & 1;
    }
    return s;
}

static int64_t compress_coeff(int64_t x, int d) {
    int64_t m = (1LL << d) - 1;
    return (((mod_q(x) << d) + (Q / 2)) / Q) & m;
}

static int64_t decompress_coeff(int64_t y, int d) {
    return ((y * Q) + (1LL << (d - 1))) >> d;
}

static void compress_arr(int64_t *dst, const int64_t *src, int len, int d) {
    for (int i = 0; i < len; i++) dst[i] = compress_coeff(src[i], d);
}

static void decompress_arr(int64_t *dst, const int64_t *src, int len, int d) {
    for (int i = 0; i < len; i++) dst[i] = decompress_coeff(src[i], d);
}

static U64 derive_ss(const int64_t *msg, U64 ct_h) {
    U64 h = {FNV_HI0, FNV_LO0};
    h = fnv_poly(h, msg, N);
    h = fnv_u32(h, (int64_t)ct_h.hi);
    h = fnv_u32(h, (int64_t)ct_h.lo);
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t rounds = 16 * scale;
    int64_t zetas[128];
    build_zetas(zetas);

    int64_t mat_a[K * K * N];
    int64_t s_vec[K * N], e_vec[K * N], t_hat[K * N];
    int64_t r_vec[K * N], e1_vec[K * N], e2_poly[N], msg[N];
    int64_t u_vec[K * N], v_poly[N], cu[K * N], cv[N];
    int64_t u_dec[K * N], v_dec[N], u_hat[K * N], w_sub[N], w_poly[N], msg_dec[N];
    int64_t u2_vec[K * N], v2_poly[N], cu2[K * N], cv2[N];

    int64_t ss_match = 0, fo_match = 0, msg_bits = 0, ntt_calls = 0;
    U64 total_h = {FNV_HI0, FNV_LO0};

    for (int64_t rnd = 0; rnd < rounds; rnd++) {
        int64_t seed = lcg(123456789LL + rnd * 1000003LL);
        seed = sample_uniform(mat_a, K * K * N, seed);
        seed = sample_cbd2(s_vec, K * N, seed);
        seed = sample_cbd2(e_vec, K * N, seed);
        seed = sample_msg(msg, seed);
        seed = sample_cbd2(r_vec, K * N, seed);
        seed = sample_cbd2(e1_vec, K * N, seed);
        seed = sample_cbd2(e2_poly, N, seed);

        /* KeyGen */
        for (int k = 0; k < K; k++) {
            ntt_poly(s_vec + k * N, zetas);
            ntt_poly(e_vec + k * N, zetas);
            ntt_calls += 2;
        }
        mat_vec_mul(t_hat, mat_a, s_vec, zetas, 0, 1);
        for (int i = 0; i < K * N; i++) {
            t_hat[i] = barrett_reduce(t_hat[i] + e_vec[i]);
        }

        /* Encaps */
        for (int k = 0; k < K; k++) {
            ntt_poly(r_vec + k * N, zetas);
            ntt_calls += 1;
        }
        mat_vec_mul(u_vec, mat_a, r_vec, zetas, 1, 0);
        for (int k = 0; k < K; k++) {
            invntt_poly(u_vec + k * N, zetas);
            ntt_calls += 1;
        }
        for (int i = 0; i < K * N; i++) {
            u_vec[i] = mod_q(u_vec[i] + e1_vec[i]);
        }
        vec_dot(v_poly, t_hat, r_vec, zetas);
        invntt_poly(v_poly, zetas);
        ntt_calls += 1;
        for (int i = 0; i < N; i++) {
            v_poly[i] = mod_q(v_poly[i] + e2_poly[i] + msg[i] * 1665);
        }
        compress_arr(cu, u_vec, K * N, DU);
        compress_arr(cv, v_poly, N, DV);

        U64 ct_h = {FNV_HI0, FNV_LO0};
        ct_h = fnv_poly(ct_h, cu, K * N);
        ct_h = fnv_poly(ct_h, cv, N);
        U64 ss_enc = derive_ss(msg, ct_h);

        /* Decaps */
        decompress_arr(u_dec, cu, K * N, DU);
        decompress_arr(v_dec, cv, N, DV);
        for (int i = 0; i < K * N; i++) u_hat[i] = u_dec[i];
        for (int k = 0; k < K; k++) {
            ntt_poly(u_hat + k * N, zetas);
            ntt_calls += 1;
        }
        vec_dot(w_sub, s_vec, u_hat, zetas);
        invntt_poly(w_sub, zetas);
        ntt_calls += 1;
        for (int i = 0; i < N; i++) {
            w_poly[i] = mod_q(v_dec[i] - w_sub[i]);
        }
        compress_arr(msg_dec, w_poly, N, 1);

        int64_t b_ok = 0;
        for (int i = 0; i < N; i++) {
            if (msg_dec[i] == msg[i]) b_ok++;
        }
        msg_bits += b_ok;

        /* FO Re-encryption verification */
        mat_vec_mul(u2_vec, mat_a, r_vec, zetas, 1, 0);
        for (int k = 0; k < K; k++) {
            invntt_poly(u2_vec + k * N, zetas);
            ntt_calls += 1;
        }
        for (int i = 0; i < K * N; i++) {
            u2_vec[i] = mod_q(u2_vec[i] + e1_vec[i]);
        }
        vec_dot(v2_poly, t_hat, r_vec, zetas);
        invntt_poly(v2_poly, zetas);
        ntt_calls += 1;
        for (int i = 0; i < N; i++) {
            v2_poly[i] = mod_q(v2_poly[i] + e2_poly[i] + msg_dec[i] * 1665);
        }
        compress_arr(cu2, u2_vec, K * N, DU);
        compress_arr(cv2, v2_poly, N, DV);

        int fo_ok = 1;
        for (int i = 0; i < K * N; i++) {
            if (cu2[i] != cu[i]) fo_ok = 0;
        }
        for (int i = 0; i < N; i++) {
            if (cv2[i] != cv[i]) fo_ok = 0;
        }
        if (fo_ok) fo_match++;

        U64 ss_dec = fo_ok ? derive_ss(msg_dec, ct_h) : fnv_u32(ct_h, rnd + 1);
        if (ss_enc.hi == ss_dec.hi && ss_enc.lo == ss_dec.lo) ss_match++;

        total_h = fnv_u32(total_h, (int64_t)ss_dec.hi);
        total_h = fnv_u32(total_h, (int64_t)ss_dec.lo);
        total_h = fnv_u32(total_h, mod_q(t_hat[rnd % (K * N)]));
    }

    printf("crypto_kyber_ntt_kem scale=%lld rounds=%lld q=%d n=%d k=%d\n",
           (long long)scale, (long long)rounds, Q, N, K);
    printf("kem ss_match=%lld/%lld fo_match=%lld/%lld msg_bits=%lld/%lld ntt_calls=%lld\n",
           (long long)ss_match, (long long)rounds, (long long)fo_match, (long long)rounds,
           (long long)msg_bits, (long long)(rounds * N), (long long)ntt_calls);
    printf("checksum fnv64=%08llx%08llx\n",
           (unsigned long long)total_h.hi, (unsigned long long)total_h.lo);
    return 0;
}
