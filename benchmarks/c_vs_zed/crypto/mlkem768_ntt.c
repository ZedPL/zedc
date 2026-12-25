/*
 * Deterministic ML-KEM-768 (FIPS 203 / Kyber-768) NTT & Ring-LWE Benchmark (C99).
 *
 * Implements the ML-KEM-768 polynomial ring R_q = Z_3329[X] / (X^256 + 1) with k = 3,
 * eta1 = eta2 = 2, d_u = 10, d_v = 4:
 *   - Precomputed FIPS 203 bit-reversed Montgomery twiddle factors (zeta = 17 mod 3329)
 *   - Montgomery reduction (R = 2^16, q^-1 mod 2^16 = -3327) and Barrett reduction
 *   - Cooley-Tukey forward NTT, Gentleman-Sande inverse NTT (normal & Montgomery-scaled)
 *   - Degree-1 basemul and 3x3 polynomial matrix-vector multiplication (A*s+e, A^T*r+e1)
 *   - Rejection sampling (SampleNTT) and centered binomial sampling (CBD eta=2)
 *   - Byte-packed polynomial compress/decompress (d_u=10, d_v=4) and message codec
 *   - Full KeyGen -> Encaps -> Decaps 256-bit recovery + NTT/compress round-trip checks
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define INSTS_PER_SCALE 256
#define KYBER_N 256
#define KYBER_K 3
#define KYBER_Q 3329LL
#define KYBER_HALF_Q 1664LL
#define KYBER_MSG_ONE 1665LL
#define KYBER_ZETA 17LL
#define MONT_R 65536LL
#define MONT_R2 1353LL
#define QINV (-3327LL)
#define INTT_MONT_F 1441LL
#define INTT_NORM_F 512LL
#define BARRETT_V 20159LL
#define BARRETT_HALF 33554432LL
#define BARRETT_DIV 67108864LL
#define MAX_DU_ERR 2LL
#define MAX_DV_ERR 105LL
#define U_BYTES_PER_POLY 320
#define V_BYTES_PER_POLY 128
#define MSG_BYTES 32
#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define SEED_BASE 135792468LL
#define SEED_STRIDE 104729LL
#define SCALE_MASK 1048575LL
#define FNV_OFFSET 0xcbf29ce484222325ULL
#define FNV_PRIME 1099511628211ULL

typedef struct {
    int64_t seed;
} Prng;

typedef struct {
    int64_t ok;
    int64_t ntt_ok;
    int64_t comp_ok;
    int64_t msg_ok;
    int64_t max_du_err;
    int64_t max_dv_err;
    uint64_t hash;
} InstRes;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static int64_t prng_byte(Prng *p) {
    p->seed = lcg_next(p->seed);
    return (p->seed >> 16) & 255LL;
}

static int64_t s16(int64_t x) {
    int64_t u = x & 65535LL;
    return (u >= 32768LL) ? (u - 65536LL) : u;
}

static int64_t mont_reduce(int64_t a) {
    int64_t t = s16(a * QINV);
    return (a - t * KYBER_Q) / MONT_R;
}

static int64_t fqmul(int64_t a, int64_t b) {
    return mont_reduce(a * b);
}

static int64_t barrett_reduce(int64_t a) {
    int64_t p = a * BARRETT_V + BARRETT_HALF;
    int64_t t = (p >= 0) ? (p / BARRETT_DIV) : -((-p + BARRETT_DIV - 1) / BARRETT_DIV);
    return a - t * KYBER_Q;
}

static int64_t canon_q(int64_t a) {
    int64_t r = barrett_reduce(a);
    if (r < 0) {
        r += KYBER_Q;
    }
    if (r >= KYBER_Q) {
        r -= KYBER_Q;
    }
    return r;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 255U);
        h *= FNV_PRIME;
    }
    return h;
}

static uint64_t fnv_i64(uint64_t h, int64_t x) {
    uint64_t u = (uint64_t)x;
    h = fnv_u32(h, (uint32_t)(u & 0xffffffffULL));
    return fnv_u32(h, (uint32_t)((u >> 32) & 0xffffffffULL));
}

static int64_t parse_pos_int(const char *s, int64_t fallback) {
    if (s == NULL || s[0] == '\0') {
        return fallback;
    }
    int64_t acc = 0;
    int64_t saw = 0;
    for (int64_t i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c >= '0' && c <= '9') {
            acc = acc * 10 + (int64_t)(c - '0');
            saw = 1;
        } else {
            break;
        }
    }
    return (saw && acc > 0) ? acc : fallback;
}

static int64_t bitrev7(int64_t x) {
    int64_t r = 0;
    for (int64_t b = 0; b < 7; b++) {
        r = (r << 1) | ((x >> b) & 1LL);
    }
    return r;
}

static void init_zetas(int64_t *zetas) {
    int64_t pows[128];
    int64_t cur = 1;
    for (int64_t i = 0; i < 128; i++) {
        int64_t m = (cur * MONT_R) % KYBER_Q;
        pows[i] = (m > KYBER_HALF_Q) ? (m - KYBER_Q) : m;
        cur = (cur * KYBER_ZETA) % KYBER_Q;
    }
    for (int64_t k = 0; k < 128; k++) {
        zetas[k] = pows[bitrev7(k)];
    }
}

static void poly_ntt(int64_t *r, const int64_t *zetas) {
    int64_t k = 1;
    for (int64_t len = 128; len >= 2; len >>= 1) {
        for (int64_t start = 0; start < KYBER_N; start += 2 * len) {
            int64_t zeta = zetas[k++];
            for (int64_t j = start; j < start + len; j++) {
                int64_t t = fqmul(zeta, r[j + len]);
                r[j + len] = r[j] - t;
                r[j] = r[j] + t;
            }
        }
    }
    for (int64_t i = 0; i < KYBER_N; i++) {
        r[i] = barrett_reduce(r[i]);
    }
}

static void poly_invntt_scaled(int64_t *r, const int64_t *zetas, int64_t scale_f) {
    int64_t k = 127;
    for (int64_t len = 2; len <= 128; len <<= 1) {
        for (int64_t start = 0; start < KYBER_N; start += 2 * len) {
            int64_t zeta = zetas[k--];
            for (int64_t j = start; j < start + len; j++) {
                int64_t t = r[j];
                r[j] = barrett_reduce(t + r[j + len]);
                r[j + len] = fqmul(zeta, r[j + len] - t);
            }
        }
    }
    for (int64_t i = 0; i < KYBER_N; i++) {
        r[i] = fqmul(r[i], scale_f);
    }
}

static void poly_basemul_acc(
    int64_t *acc,
    const int64_t *a,
    const int64_t *b,
    const int64_t *zetas
) {
    for (int64_t i = 0; i < 64; i++) {
        int64_t z = zetas[64 + i];
        int64_t idx0 = 4 * i;
        int64_t a0 = a[idx0];
        int64_t a1 = a[idx0 + 1];
        int64_t b0 = b[idx0];
        int64_t b1 = b[idx0 + 1];
        int64_t r0 = fqmul(fqmul(a1, b1), z) + fqmul(a0, b0);
        int64_t r1 = fqmul(a0, b1) + fqmul(a1, b0);
        acc[idx0] += r0;
        acc[idx0 + 1] += r1;

        int64_t idx1 = idx0 + 2;
        int64_t c0 = a[idx1];
        int64_t c1 = a[idx1 + 1];
        int64_t d0 = b[idx1];
        int64_t d1 = b[idx1 + 1];
        int64_t s0 = fqmul(fqmul(c1, d1), -z) + fqmul(c0, d0);
        int64_t s1 = fqmul(c0, d1) + fqmul(c1, d0);
        acc[idx1] += s0;
        acc[idx1 + 1] += s1;
    }
}

static void poly_frommont(int64_t *r) {
    for (int64_t i = 0; i < KYBER_N; i++) {
        r[i] = fqmul(r[i], MONT_R2);
    }
}

static void poly_add_reduce(int64_t *dst, const int64_t *a, const int64_t *b) {
    for (int64_t i = 0; i < KYBER_N; i++) {
        dst[i] = barrett_reduce(a[i] + b[i]);
    }
}

static void poly_sub_canon(int64_t *dst, const int64_t *a, const int64_t *b) {
    for (int64_t i = 0; i < KYBER_N; i++) {
        dst[i] = canon_q(a[i] - b[i]);
    }
}

static void sample_ntt_poly(int64_t *out, Prng *p) {
    int64_t j = 0;
    while (j < KYBER_N) {
        int64_t b0 = prng_byte(p);
        int64_t b1 = prng_byte(p);
        int64_t b2 = prng_byte(p);
        int64_t d1 = b0 + ((b1 & 15LL) << 8);
        int64_t d2 = (b1 >> 4) + (b2 << 4);
        if (d1 < KYBER_Q) {
            out[j++] = d1;
        }
        if (d2 < KYBER_Q && j < KYBER_N) {
            out[j++] = d2;
        }
    }
}

static void sample_cbd2_poly(int64_t *out, Prng *p) {
    for (int64_t i = 0; i < KYBER_N; i += 2) {
        int64_t b = prng_byte(p);
        int64_t a0 = (b & 1LL) + ((b >> 1) & 1LL);
        int64_t b0 = ((b >> 2) & 1LL) + ((b >> 3) & 1LL);
        int64_t a1 = ((b >> 4) & 1LL) + ((b >> 5) & 1LL);
        int64_t b1 = ((b >> 6) & 1LL) + ((b >> 7) & 1LL);
        out[i] = a0 - b0;
        out[i + 1] = a1 - b1;
    }
}

static int64_t compress_coeff(int64_t x, int64_t d) {
    int64_t c = canon_q(x);
    int64_t mask = (1LL << d) - 1LL;
    return (((c << d) + KYBER_HALF_Q) / KYBER_Q) & mask;
}

static int64_t decompress_coeff(int64_t y, int64_t d) {
    return (y * KYBER_Q + (1LL << (d - 1))) >> d;
}

static int64_t dist_mod_q(int64_t a, int64_t b) {
    int64_t d = canon_q(a) - canon_q(b);
    if (d < 0) {
        d = -d;
    }
    return (d > KYBER_HALF_Q) ? (KYBER_Q - d) : d;
}

static void compress_pack_u(int64_t *out_bytes, const int64_t *poly) {
    for (int64_t i = 0; i < 64; i++) {
        int64_t c0 = compress_coeff(poly[4 * i], 10);
        int64_t c1 = compress_coeff(poly[4 * i + 1], 10);
        int64_t c2 = compress_coeff(poly[4 * i + 2], 10);
        int64_t c3 = compress_coeff(poly[4 * i + 3], 10);
        int64_t o = 5 * i;
        out_bytes[o] = c0 & 255LL;
        out_bytes[o + 1] = ((c0 >> 8) & 3LL) | ((c1 & 63LL) << 2);
        out_bytes[o + 2] = ((c1 >> 6) & 15LL) | ((c2 & 15LL) << 4);
        out_bytes[o + 3] = ((c2 >> 4) & 63LL) | ((c3 & 3LL) << 6);
        out_bytes[o + 4] = (c3 >> 2) & 255LL;
    }
}

static void unpack_decompress_u(int64_t *poly, const int64_t *in_bytes) {
    for (int64_t i = 0; i < 64; i++) {
        int64_t o = 5 * i;
        int64_t b0 = in_bytes[o];
        int64_t b1 = in_bytes[o + 1];
        int64_t b2 = in_bytes[o + 2];
        int64_t b3 = in_bytes[o + 3];
        int64_t b4 = in_bytes[o + 4];
        int64_t c0 = b0 | ((b1 & 3LL) << 8);
        int64_t c1 = (b1 >> 2) | ((b2 & 15LL) << 6);
        int64_t c2 = (b2 >> 4) | ((b3 & 63LL) << 4);
        int64_t c3 = (b3 >> 6) | (b4 << 2);
        poly[4 * i] = decompress_coeff(c0, 10);
        poly[4 * i + 1] = decompress_coeff(c1, 10);
        poly[4 * i + 2] = decompress_coeff(c2, 10);
        poly[4 * i + 3] = decompress_coeff(c3, 10);
    }
}

static void compress_pack_v(int64_t *out_bytes, const int64_t *poly) {
    for (int64_t i = 0; i < 128; i++) {
        int64_t c0 = compress_coeff(poly[2 * i], 4);
        int64_t c1 = compress_coeff(poly[2 * i + 1], 4);
        out_bytes[i] = c0 | (c1 << 4);
    }
}

static void unpack_decompress_v(int64_t *poly, const int64_t *in_bytes) {
    for (int64_t i = 0; i < 128; i++) {
        int64_t b = in_bytes[i];
        poly[2 * i] = decompress_coeff(b & 15LL, 4);
        poly[2 * i + 1] = decompress_coeff((b >> 4) & 15LL, 4);
    }
}

static void msg_to_poly(int64_t *poly, const int64_t *msg) {
    for (int64_t i = 0; i < MSG_BYTES; i++) {
        int64_t b = msg[i];
        for (int64_t bit = 0; bit < 8; bit++) {
            poly[8 * i + bit] = ((b >> bit) & 1LL) ? KYBER_MSG_ONE : 0LL;
        }
    }
}

static void poly_to_msg(int64_t *msg, const int64_t *poly) {
    for (int64_t i = 0; i < MSG_BYTES; i++) {
        int64_t b = 0;
        for (int64_t bit = 0; bit < 8; bit++) {
            int64_t c = compress_coeff(poly[8 * i + bit], 1);
            b |= (c << bit);
        }
        msg[i] = b;
    }
}

static void matvec_mul_ntt(
    int64_t *out_vec,
    const int64_t *mat_a,
    const int64_t *in_vec,
    const int64_t *zetas,
    int64_t transpose
) {
    for (int64_t i = 0; i < KYBER_K; i++) {
        int64_t *dst = out_vec + i * KYBER_N;
        for (int64_t c = 0; c < KYBER_N; c++) {
            dst[c] = 0;
        }
        for (int64_t j = 0; j < KYBER_K; j++) {
            int64_t a_idx = transpose ? (j * KYBER_K + i) : (i * KYBER_K + j);
            poly_basemul_acc(dst, mat_a + a_idx * KYBER_N, in_vec + j * KYBER_N, zetas);
        }
        for (int64_t c = 0; c < KYBER_N; c++) {
            dst[c] = barrett_reduce(dst[c]);
        }
    }
}

static void vec_dot_ntt(
    int64_t *out_poly,
    const int64_t *v0,
    const int64_t *v1,
    const int64_t *zetas
) {
    for (int64_t c = 0; c < KYBER_N; c++) {
        out_poly[c] = 0;
    }
    for (int64_t j = 0; j < KYBER_K; j++) {
        poly_basemul_acc(out_poly, v0 + j * KYBER_N, v1 + j * KYBER_N, zetas);
    }
    for (int64_t c = 0; c < KYBER_N; c++) {
        out_poly[c] = barrett_reduce(out_poly[c]);
    }
}

static InstRes run_instance(int64_t seed0, const int64_t *zetas) {
    Prng prng = { seed0 };
    int64_t mat_a[KYBER_K * KYBER_K * KYBER_N];
    int64_t s_vec[KYBER_K * KYBER_N];
    int64_t e_vec[KYBER_K * KYBER_N];
    int64_t t_hat[KYBER_K * KYBER_N];
    int64_t r_vec[KYBER_K * KYBER_N];
    int64_t e1_vec[KYBER_K * KYBER_N];
    int64_t e2_poly[KYBER_N];
    int64_t u_vec[KYBER_K * KYBER_N];
    int64_t u_dec[KYBER_K * KYBER_N];
    int64_t u_ntt[KYBER_K * KYBER_N];
    int64_t v_poly[KYBER_N];
    int64_t v_dec[KYBER_N];
    int64_t m_poly[KYBER_N];
    int64_t su_poly[KYBER_N];
    int64_t w_poly[KYBER_N];
    int64_t rt_poly[KYBER_N];
    int64_t msg[MSG_BYTES];
    int64_t msg_dec[MSG_BYTES];
    int64_t ct_u[KYBER_K * U_BYTES_PER_POLY];
    int64_t ct_v[V_BYTES_PER_POLY];

    /* 1. Sample 3x3 matrix A_hat via FIPS 203 SampleNTT */
    for (int64_t i = 0; i < KYBER_K * KYBER_K; i++) {
        sample_ntt_poly(mat_a + i * KYBER_N, &prng);
    }

    /* 2. KeyGen: sample s, e via CBD_2, verify NTT/INTT round-trip on s[0] */
    for (int64_t i = 0; i < KYBER_K; i++) {
        sample_cbd2_poly(s_vec + i * KYBER_N, &prng);
        sample_cbd2_poly(e_vec + i * KYBER_N, &prng);
    }
    for (int64_t c = 0; c < KYBER_N; c++) {
        rt_poly[c] = s_vec[c];
    }
    poly_ntt(rt_poly, zetas);
    poly_invntt_scaled(rt_poly, zetas, INTT_NORM_F);
    int64_t ntt_ok = 1;
    for (int64_t c = 0; c < KYBER_N; c++) {
        if (canon_q(rt_poly[c]) != canon_q(s_vec[c])) {
            ntt_ok = 0;
        }
    }

    for (int64_t i = 0; i < KYBER_K; i++) {
        poly_ntt(s_vec + i * KYBER_N, zetas);
        poly_ntt(e_vec + i * KYBER_N, zetas);
    }
    matvec_mul_ntt(t_hat, mat_a, s_vec, zetas, 0);
    for (int64_t i = 0; i < KYBER_K; i++) {
        int64_t *tp = t_hat + i * KYBER_N;
        poly_frommont(tp);
        poly_add_reduce(tp, tp, e_vec + i * KYBER_N);
    }

    /* 3. Encaps: sample msg, r, e1, e2; compute u, v; compress/decompress */
    for (int64_t i = 0; i < MSG_BYTES; i++) {
        msg[i] = prng_byte(&prng);
    }
    for (int64_t i = 0; i < KYBER_K; i++) {
        sample_cbd2_poly(r_vec + i * KYBER_N, &prng);
        sample_cbd2_poly(e1_vec + i * KYBER_N, &prng);
        poly_ntt(r_vec + i * KYBER_N, zetas);
    }
    sample_cbd2_poly(e2_poly, &prng);

    matvec_mul_ntt(u_vec, mat_a, r_vec, zetas, 1);
    for (int64_t i = 0; i < KYBER_K; i++) {
        int64_t *up = u_vec + i * KYBER_N;
        poly_invntt_scaled(up, zetas, INTT_MONT_F);
        poly_add_reduce(up, up, e1_vec + i * KYBER_N);
    }

    vec_dot_ntt(v_poly, t_hat, r_vec, zetas);
    poly_invntt_scaled(v_poly, zetas, INTT_MONT_F);
    msg_to_poly(m_poly, msg);
    poly_add_reduce(v_poly, v_poly, e2_poly);
    poly_add_reduce(v_poly, v_poly, m_poly);

    int64_t max_du = 0;
    for (int64_t i = 0; i < KYBER_K; i++) {
        compress_pack_u(ct_u + i * U_BYTES_PER_POLY, u_vec + i * KYBER_N);
        unpack_decompress_u(u_dec + i * KYBER_N, ct_u + i * U_BYTES_PER_POLY);
        for (int64_t c = 0; c < KYBER_N; c++) {
            int64_t d = dist_mod_q(u_vec[i * KYBER_N + c], u_dec[i * KYBER_N + c]);
            if (d > max_du) {
                max_du = d;
            }
        }
    }
    compress_pack_v(ct_v, v_poly);
    unpack_decompress_v(v_dec, ct_v);
    int64_t max_dv = 0;
    for (int64_t c = 0; c < KYBER_N; c++) {
        int64_t d = dist_mod_q(v_poly[c], v_dec[c]);
        if (d > max_dv) {
            max_dv = d;
        }
    }
    int64_t comp_ok = (max_du <= MAX_DU_ERR && max_dv <= MAX_DV_ERR) ? 1 : 0;

    /* 4. Decaps: recover 256-bit message m_dec from (u_dec, v_dec) */
    for (int64_t i = 0; i < KYBER_K * KYBER_N; i++) {
        u_ntt[i] = u_dec[i];
    }
    for (int64_t i = 0; i < KYBER_K; i++) {
        poly_ntt(u_ntt + i * KYBER_N, zetas);
    }
    vec_dot_ntt(su_poly, s_vec, u_ntt, zetas);
    poly_invntt_scaled(su_poly, zetas, INTT_MONT_F);
    poly_sub_canon(w_poly, v_dec, su_poly);
    poly_to_msg(msg_dec, w_poly);

    int64_t msg_ok = 1;
    for (int64_t i = 0; i < MSG_BYTES; i++) {
        if (msg_dec[i] != msg[i]) {
            msg_ok = 0;
        }
    }

    uint64_t h = FNV_OFFSET;
    for (int64_t i = 0; i < KYBER_K * KYBER_N; i += 8) {
        h = fnv_i64(h, canon_q(t_hat[i]));
    }
    for (int64_t i = 0; i < KYBER_K * U_BYTES_PER_POLY; i += 4) {
        h = fnv_i64(h, ct_u[i]);
    }
    for (int64_t i = 0; i < V_BYTES_PER_POLY; i += 2) {
        h = fnv_i64(h, ct_v[i]);
    }
    for (int64_t i = 0; i < MSG_BYTES; i++) {
        h = fnv_i64(h, msg_dec[i]);
    }
    h = fnv_i64(h, ntt_ok);
    h = fnv_i64(h, comp_ok);
    h = fnv_i64(h, msg_ok);

    InstRes res;
    res.ok = (ntt_ok && comp_ok && msg_ok) ? 1 : 0;
    res.ntt_ok = ntt_ok;
    res.comp_ok = comp_ok;
    res.msg_ok = msg_ok;
    res.max_du_err = max_du;
    res.max_dv_err = max_dv;
    res.hash = h;
    return res;
}

int main(int argc, char **argv) {
    int64_t scale = ((argc > 1) ? parse_pos_int(argv[1], 1) : 1) & SCALE_MASK;
    int64_t n_inst = scale * INSTS_PER_SCALE;
    int64_t zetas[128];
    init_zetas(zetas);

    int64_t tot_ok = 0;
    int64_t tot_ntt_ok = 0;
    int64_t tot_comp_ok = 0;
    int64_t tot_msg_ok = 0;
    int64_t worst_du = 0;
    int64_t worst_dv = 0;
    uint64_t h = FNV_OFFSET;

    for (int64_t idx = 0; idx < n_inst; idx++) {
        int64_t seed0 = (SEED_BASE + idx * SEED_STRIDE) & LCG_MASK;
        InstRes r = run_instance(seed0, zetas);
        tot_ok += r.ok;
        tot_ntt_ok += r.ntt_ok;
        tot_comp_ok += r.comp_ok;
        tot_msg_ok += r.msg_ok;
        if (r.max_du_err > worst_du) {
            worst_du = r.max_du_err;
        }
        if (r.max_dv_err > worst_dv) {
            worst_dv = r.max_dv_err;
        }
        h = fnv_i64(h, (int64_t)r.hash);
    }

    int64_t total_ntts = n_inst * 19;
    int64_t total_basemuls = n_inst * 24;
    printf("mlkem768_ntt scale=%" PRId64 " instances=%" PRId64 " ntts=%" PRId64
           " basemuls=%" PRId64 " ntt_rt=%" PRId64 "/%" PRId64 " comp_rt=%" PRId64 "/%" PRId64
           " kem_ok=%" PRId64 "/%" PRId64 " verify=%" PRId64 "/%" PRId64
           " max_du_err=%" PRId64 " max_dv_err=%" PRId64 " fnv64=%016" PRIx64 "\n",
           scale, n_inst, total_ntts, total_basemuls, tot_ntt_ok, n_inst, tot_comp_ok, n_inst,
           tot_msg_ok, n_inst, tot_ok, n_inst, worst_du, worst_dv, h);
    return 0;
}
