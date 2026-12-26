/*
 * Deterministic ML-KEM-768 (Kyber) Montgomery NTT Polynomial-Matrix KEM Simulation Benchmark.
 *
 * Ring R_q = Z_3329[X] / (X^256 + 1), k = 3, eta1 = eta2 = 2, du = 10, dv = 4.
 * Implements Montgomery & Barrett reduction, radix-2 Cooley-Tukey NTT and Gentleman-Sande INTT,
 * 3x3 NTT-domain polynomial-matrix multiplication, rejection-sampled matrix A, CBD_2 noise,
 * FIPS 203 compress/decompress, Fujisaki-Okamoto KeyGen/Encaps/Decaps + implicit tamper rejection,
 * and 64-bit FNV-1a verification checksum.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    KYBER_N = 256,
    KYBER_K = 3,
    KYBER_Q = 3329,
    KYBER_QINV = -3327,
    MONT_R2 = 1353,
    F_INVNTT = 1441,
    BARRETT_V = 20159,
    BASE_TRIALS = 256
};

static const int64_t M32 = 4294967295LL;
static const int64_t FNV_OFF_HI = 3421674724LL;
static const int64_t FNV_OFF_LO = 2216829733LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Fnv64;

typedef struct {
    int64_t c[KYBER_N];
} Poly;

typedef struct {
    Poly v[KYBER_K];
} PolyVec;

typedef struct {
    PolyVec rows[KYBER_K];
} PolyMat;

typedef struct {
    int64_t w[8];
} Sponge;

static int64_t wrap_s16(int64_t x) {
    int64_t t = x & 65535LL;
    return (t >= 32768LL) ? (t - 65536LL) : t;
}

static int64_t mont_reduce(int64_t a) {
    int64_t t = wrap_s16(wrap_s16(a) * KYBER_QINV);
    return (a - t * KYBER_Q) / 65536LL;
}

static int64_t fqmul(int64_t a, int64_t b) {
    return mont_reduce(a * b);
}

static int64_t barrett_reduce(int64_t a) {
    int64_t num = BARRETT_V * a + 33554432LL + 68719476736LL;
    int64_t t = num / 67108864LL - 1024LL;
    return a - t * KYBER_Q;
}

static int64_t csubq(int64_t a) {
    int64_t r = a % KYBER_Q;
    return (r < 0) ? (r + KYBER_Q) : r;
}

static int64_t rotl32(int64_t x, int64_t r) {
    int64_t v = x & M32;
    return ((v << r) | (v >> (32 - r))) & M32;
}

static void arx_qround(int64_t st[8], int i0, int i1, int i2, int i3) {
    int64_t a = st[i0];
    int64_t b = st[i1];
    int64_t c = st[i2];
    int64_t d = st[i3];
    a = (a + b) & M32;
    d = rotl32(d ^ a, 16);
    c = (c + d) & M32;
    b = rotl32(b ^ c, 12);
    a = (a + b) & M32;
    d = rotl32(d ^ a, 8);
    c = (c + d) & M32;
    b = rotl32(b ^ c, 7);
    st[i0] = a;
    st[i1] = b;
    st[i2] = c;
    st[i3] = d;
}

static void sponge_permute(Sponge *sp) {
    static const int64_t RC[8] = {
        0x243F6A88LL, 0x85A308D3LL, 0x13198A2ELL, 0x03707344LL,
        0xA4093822LL, 0x299F31D0LL, 0x082EFA98LL, 0xEC4E6C89LL
    };
    for (int r = 0; r < 8; r++) {
        sp->w[0] = (sp->w[0] ^ RC[r]) & M32;
        arx_qround(sp->w, 0, 1, 2, 3);
        arx_qround(sp->w, 4, 5, 6, 7);
        arx_qround(sp->w, 0, 5, 2, 7);
        arx_qround(sp->w, 4, 1, 6, 3);
    }
}

static Sponge sponge_init(int64_t domain) {
    Sponge sp;
    sp.w[0] = (0x6A09E667LL ^ domain) & M32;
    sp.w[1] = 0xBB67AE85LL;
    sp.w[2] = 0x3C6EF372LL;
    sp.w[3] = 0xA54FF53ALL;
    sp.w[4] = 0x510E527FLL;
    sp.w[5] = 0x9B05688CLL;
    sp.w[6] = 0x1F83D9ABLL;
    sp.w[7] = 0x5BE0CD19LL;
    return sp;
}

static void sponge_absorb_bytes(Sponge *sp, const int64_t *bs, int n) {
    int i = 0;
    while (i < n) {
        for (int lane = 0; lane < 4 && i < n; lane++) {
            int64_t word = 0;
            for (int b = 0; b < 4 && i < n; b++) {
                word |= (bs[i] & 255LL) << (b * 8);
                i++;
            }
            sp->w[lane] = (sp->w[lane] ^ word) & M32;
        }
        sponge_permute(sp);
    }
}

static void sponge_absorb_ints(Sponge *sp, const int64_t *vals, int n) {
    int i = 0;
    while (i < n) {
        for (int lane = 0; lane < 4 && i < n; lane++) {
            int64_t v = vals[i] & M32;
            sp->w[lane] = (sp->w[lane] ^ v) & M32;
            i++;
        }
        sponge_permute(sp);
    }
}

static void sponge_squeeze_bytes(Sponge *sp, int64_t *out, int n) {
    int i = 0;
    while (i < n) {
        for (int lane = 0; lane < 4 && i < n; lane++) {
            int64_t word = sp->w[lane];
            for (int b = 0; b < 4 && i < n; b++) {
                out[i] = (word >> (b * 8)) & 255LL;
                i++;
            }
        }
        if (i < n) {
            sponge_permute(sp);
        }
    }
}

static int64_t brv7(int64_t x) {
    int64_t r = 0;
    for (int i = 0; i < 7; i++) {
        r = (r << 1) | ((x >> i) & 1LL);
    }
    return r;
}

static void init_zetas(int64_t zetas[128]) {
    int64_t pows[128];
    int64_t cur = 1;
    for (int i = 0; i < 128; i++) {
        int64_t m = (cur * 65536LL) % KYBER_Q;
        pows[i] = (m > 1664LL) ? (m - KYBER_Q) : m;
        cur = (cur * 17LL) % KYBER_Q;
    }
    for (int i = 0; i < 128; i++) {
        zetas[i] = pows[brv7(i)];
    }
}

static void poly_reduce(Poly *p) {
    for (int i = 0; i < KYBER_N; i++) {
        p->c[i] = barrett_reduce(p->c[i]);
    }
}

static void poly_tomont(Poly *p) {
    for (int i = 0; i < KYBER_N; i++) {
        p->c[i] = fqmul(p->c[i], MONT_R2);
    }
}

static void poly_add(Poly *r, const Poly *a, const Poly *b) {
    for (int i = 0; i < KYBER_N; i++) {
        r->c[i] = barrett_reduce(a->c[i] + b->c[i]);
    }
}

static void poly_sub(Poly *r, const Poly *a, const Poly *b) {
    for (int i = 0; i < KYBER_N; i++) {
        r->c[i] = barrett_reduce(a->c[i] - b->c[i]);
    }
}

static void poly_ntt(Poly *r, const int64_t zetas[128]) {
    int k = 1;
    for (int len = 128; len >= 2; len /= 2) {
        for (int start = 0; start < KYBER_N; start += 2 * len) {
            int64_t zeta = zetas[k++];
            for (int j = start; j < start + len; j++) {
                int64_t t = fqmul(zeta, r->c[j + len]);
                r->c[j + len] = r->c[j] - t;
                r->c[j] = r->c[j] + t;
            }
        }
    }
    poly_reduce(r);
}

static void poly_invntt(Poly *r, const int64_t zetas[128]) {
    int k = 127;
    for (int len = 2; len <= 128; len *= 2) {
        for (int start = 0; start < KYBER_N; start += 2 * len) {
            int64_t zeta = zetas[k--];
            for (int j = start; j < start + len; j++) {
                int64_t t = r->c[j];
                r->c[j] = barrett_reduce(t + r->c[j + len]);
                r->c[j + len] = fqmul(zeta, r->c[j + len] - t);
            }
        }
    }
    for (int j = 0; j < KYBER_N; j++) {
        r->c[j] = fqmul(r->c[j], F_INVNTT);
    }
}

static void poly_basemul_acc(Poly *acc, const Poly *a, const Poly *b, const int64_t zetas[128]) {
    for (int i = 0; i < 64; i++) {
        int64_t z = zetas[64 + i];
        int idx = 4 * i;
        int64_t a0 = a->c[idx];
        int64_t a1 = a->c[idx + 1];
        int64_t b0 = b->c[idx];
        int64_t b1 = b->c[idx + 1];
        int64_t r0 = fqmul(fqmul(a1, b1), z) + fqmul(a0, b0);
        int64_t r1 = fqmul(a0, b1) + fqmul(a1, b0);
        acc->c[idx] += r0;
        acc->c[idx + 1] += r1;

        int64_t a2 = a->c[idx + 2];
        int64_t a3 = a->c[idx + 3];
        int64_t b2 = b->c[idx + 2];
        int64_t b3 = b->c[idx + 3];
        int64_t r2 = fqmul(fqmul(a3, b3), -z) + fqmul(a2, b2);
        int64_t r3 = fqmul(a2, b3) + fqmul(a3, b2);
        acc->c[idx + 2] += r2;
        acc->c[idx + 3] += r3;
    }
}

static void polyvec_pointwise_acc(Poly *out, const PolyVec *u, const PolyVec *v, const int64_t zetas[128]) {
    for (int i = 0; i < KYBER_N; i++) {
        out->c[i] = 0;
    }
    for (int k = 0; k < KYBER_K; k++) {
        poly_basemul_acc(out, &u->v[k], &v->v[k], zetas);
    }
    poly_reduce(out);
}

static void sample_ntt_poly(Poly *p, const int64_t rho[32], int64_t row, int64_t col) {
    Sponge sp = sponge_init(0xA0000000LL | (row << 8) | col);
    sponge_absorb_bytes(&sp, rho, 32);
    int64_t buf[16];
    int count = 0;
    while (count < KYBER_N) {
        sponge_squeeze_bytes(&sp, buf, 16);
        for (int j = 0; j + 2 < 16 && count < KYBER_N; j += 3) {
            int64_t b0 = buf[j];
            int64_t b1 = buf[j + 1];
            int64_t b2 = buf[j + 2];
            int64_t d1 = b0 | ((b1 & 15LL) << 8);
            int64_t d2 = (b1 >> 4) | (b2 << 4);
            if (d1 < KYBER_Q) {
                p->c[count++] = d1;
            }
            if (d2 < KYBER_Q && count < KYBER_N) {
                p->c[count++] = d2;
            }
        }
    }
}

static void gen_matrix_a(PolyMat *a, const int64_t rho[32]) {
    for (int i = 0; i < KYBER_K; i++) {
        for (int j = 0; j < KYBER_K; j++) {
            sample_ntt_poly(&a->rows[i].v[j], rho, i, j);
        }
    }
}

static void sample_cbd2(Poly *p, const int64_t sigma[32], int64_t nonce) {
    Sponge sp = sponge_init(0xC0000000LL | nonce);
    sponge_absorb_bytes(&sp, sigma, 32);
    int64_t buf[128];
    sponge_squeeze_bytes(&sp, buf, 128);
    for (int i = 0; i < 128; i++) {
        int64_t byte = buf[i];
        int64_t a0 = (byte & 1LL) + ((byte >> 1) & 1LL);
        int64_t b0 = ((byte >> 2) & 1LL) + ((byte >> 3) & 1LL);
        int64_t a1 = ((byte >> 4) & 1LL) + ((byte >> 5) & 1LL);
        int64_t b1 = ((byte >> 6) & 1LL) + ((byte >> 7) & 1LL);
        p->c[2 * i] = a0 - b0;
        p->c[2 * i + 1] = a1 - b1;
    }
}

static void compress_poly(int64_t *out, const Poly *p, int64_t d) {
    int64_t mult = 1LL << d;
    int64_t mask = mult - 1LL;
    for (int i = 0; i < KYBER_N; i++) {
        int64_t c = csubq(p->c[i]);
        out[i] = ((c * mult + 1664LL) / KYBER_Q) & mask;
    }
}

static void decompress_poly(Poly *p, const int64_t *in, int64_t d) {
    int64_t half = 1LL << (d - 1);
    int64_t div = 1LL << d;
    for (int i = 0; i < KYBER_N; i++) {
        p->c[i] = (in[i] * KYBER_Q + half) / div;
    }
}

static void encode_msg(Poly *p, const int64_t msg[32]) {
    for (int i = 0; i < 32; i++) {
        int64_t byte = msg[i];
        for (int b = 0; b < 8; b++) {
            p->c[8 * i + b] = ((byte >> b) & 1LL) * 1665LL;
        }
    }
}

static void decode_msg(int64_t msg[32], const Poly *p) {
    for (int i = 0; i < 32; i++) {
        int64_t byte = 0;
        for (int b = 0; b < 8; b++) {
            int64_t c = csubq(p->c[8 * i + b]);
            int64_t bit = ((c * 2LL + 1664LL) / KYBER_Q) & 1LL;
            byte |= bit << b;
        }
        msg[i] = byte;
    }
}

static void hash_g64(int64_t out1[32], int64_t out2[32], const int64_t *a, int na,
                     const int64_t *b, int nb, int64_t dom) {
    Sponge sp = sponge_init(dom);
    sponge_absorb_bytes(&sp, a, na);
    if (nb > 0) {
        sponge_absorb_bytes(&sp, b, nb);
    }
    int64_t tmp[64];
    sponge_squeeze_bytes(&sp, tmp, 64);
    for (int i = 0; i < 32; i++) {
        out1[i] = tmp[i];
        out2[i] = tmp[32 + i];
    }
}

static void hash_h32_ints(int64_t out[32], const int64_t *vals, int n, int64_t dom) {
    Sponge sp = sponge_init(dom);
    sponge_absorb_ints(&sp, vals, n);
    sponge_squeeze_bytes(&sp, out, 32);
}

static void hash_kdf32(int64_t out[32], const int64_t a[32], const int64_t b[32]) {
    Sponge sp = sponge_init(0x4B444601LL);
    sponge_absorb_bytes(&sp, a, 32);
    sponge_absorb_bytes(&sp, b, 32);
    sponge_squeeze_bytes(&sp, out, 32);
}

static void indcpa_enc(int64_t ct[1024], const PolyMat *a_mat, const PolyVec *t_hat,
                       const int64_t msg[32], const int64_t coins[32], const int64_t zetas[128]) {
    PolyVec r_hat;
    PolyVec e1;
    Poly e2;
    for (int i = 0; i < KYBER_K; i++) {
        sample_cbd2(&r_hat.v[i], coins, i);
        poly_ntt(&r_hat.v[i], zetas);
    }
    for (int i = 0; i < KYBER_K; i++) {
        sample_cbd2(&e1.v[i], coins, KYBER_K + i);
    }
    sample_cbd2(&e2, coins, 2 * KYBER_K);

    for (int i = 0; i < KYBER_K; i++) {
        PolyVec col;
        for (int j = 0; j < KYBER_K; j++) {
            col.v[j] = a_mat->rows[j].v[i];
        }
        Poly u_poly;
        polyvec_pointwise_acc(&u_poly, &col, &r_hat, zetas);
        poly_invntt(&u_poly, zetas);
        poly_add(&u_poly, &u_poly, &e1.v[i]);
        compress_poly(&ct[i * KYBER_N], &u_poly, 10);
    }

    Poly v_poly;
    Poly m_poly;
    polyvec_pointwise_acc(&v_poly, t_hat, &r_hat, zetas);
    poly_invntt(&v_poly, zetas);
    encode_msg(&m_poly, msg);
    poly_add(&v_poly, &v_poly, &e2);
    poly_add(&v_poly, &v_poly, &m_poly);
    compress_poly(&ct[KYBER_K * KYBER_N], &v_poly, 4);
}

static void mlkem_decaps(int64_t ss[32], const PolyMat *a_mat, const PolyVec *t_hat,
                         const PolyVec *s_hat, const int64_t h_pk[32], const int64_t z_seed[32],
                         const int64_t ct[1024], const int64_t zetas[128]) {
    PolyVec u_hat;
    Poly v_poly;
    for (int i = 0; i < KYBER_K; i++) {
        decompress_poly(&u_hat.v[i], &ct[i * KYBER_N], 10);
        poly_ntt(&u_hat.v[i], zetas);
    }
    decompress_poly(&v_poly, &ct[KYBER_K * KYBER_N], 4);

    Poly mp;
    polyvec_pointwise_acc(&mp, s_hat, &u_hat, zetas);
    poly_invntt(&mp, zetas);
    poly_sub(&mp, &v_poly, &mp);

    int64_t m_dec[32];
    decode_msg(m_dec, &mp);

    int64_t k_bar[32];
    int64_t coins[32];
    hash_g64(k_bar, coins, m_dec, 32, h_pk, 32, 0x47454E02LL);

    int64_t ct_cmp[1024];
    indcpa_enc(ct_cmp, a_mat, t_hat, m_dec, coins, zetas);

    int64_t diff = 0;
    for (int i = 0; i < 1024; i++) {
        diff |= (ct[i] ^ ct_cmp[i]);
    }
    int64_t h_ct[32];
    hash_h32_ints(h_ct, ct, 1024, 0x48435403LL);

    int64_t sel[32];
    for (int i = 0; i < 32; i++) {
        sel[i] = (diff == 0) ? k_bar[i] : z_seed[i];
    }
    hash_kdf32(ss, sel, h_ct);
}

static Fnv64 fnv_ints(Fnv64 h, const int64_t *vals, int n) {
    for (int i = 0; i < n; i++) {
        int64_t xlo = (h.lo & M32) ^ (vals[i] & 255LL);
        int64_t p = xlo * 435LL;
        int64_t nhi = (((h.hi & M32) * 435LL) + (p >> 32) + ((xlo & 16777215LL) * 256LL)) & M32;
        h.hi = nhi;
        h.lo = p & M32;
    }
    return h;
}

static int64_t next_seed32(int64_t rng, int64_t out[32]) {
    int64_t s = rng & M32;
    for (int i = 0; i < 32; i++) {
        s = (s * 1664525LL + 1013904223LL) & M32;
        out[i] = (s >> 16) & 255LL;
    }
    return s;
}

static int eq32(const int64_t a[32], const int64_t b[32]) {
    int64_t d = 0;
    for (int i = 0; i < 32; i++) {
        d |= (a[i] ^ b[i]);
    }
    return d == 0;
}

static int64_t parse_scale(int argc, char **argv) {
    if (argc <= 1) {
        return 1;
    }
    const char *s = argv[1];
    int64_t acc = 0;
    int ok = (s[0] != '\0');
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] >= '0' && s[i] <= '9') {
            acc = acc * 10 + (int64_t)(s[i] - '0');
        } else {
            ok = 0;
        }
    }
    if (!ok || acc < 1) {
        return 1;
    }
    return (acc > 64) ? 64 : acc;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t trials = BASE_TRIALS * scale;
    int64_t zetas[128];
    init_zetas(zetas);

    int64_t rng = 0x5EED7681LL;
    Fnv64 fnv = {FNV_OFF_HI, FNV_OFF_LO};
    int64_t ss_xor = 0;
    int64_t ok_match = 0;
    int64_t ok_reject = 0;

    for (int64_t t = 0; t < trials; t++) {
        int64_t d_seed[32];
        int64_t z_seed[32];
        int64_t msg[32];
        rng = next_seed32(rng, d_seed);
        rng = next_seed32(rng, z_seed);
        rng = next_seed32(rng, msg);

        int64_t rho[32];
        int64_t sigma[32];
        hash_g64(rho, sigma, d_seed, 32, NULL, 0, 0x4B47454ELL);

        PolyMat a_mat;
        gen_matrix_a(&a_mat, rho);

        PolyVec s_hat;
        PolyVec e_hat;
        PolyVec t_hat;
        for (int i = 0; i < KYBER_K; i++) {
            sample_cbd2(&s_hat.v[i], sigma, i);
            poly_ntt(&s_hat.v[i], zetas);
            sample_cbd2(&e_hat.v[i], sigma, KYBER_K + i);
            poly_ntt(&e_hat.v[i], zetas);
        }
        int64_t pk_flat[KYBER_K * KYBER_N];
        for (int i = 0; i < KYBER_K; i++) {
            polyvec_pointwise_acc(&t_hat.v[i], &a_mat.rows[i], &s_hat, zetas);
            poly_tomont(&t_hat.v[i]);
            poly_add(&t_hat.v[i], &t_hat.v[i], &e_hat.v[i]);
            for (int j = 0; j < KYBER_N; j++) {
                pk_flat[i * KYBER_N + j] = csubq(t_hat.v[i].c[j]);
            }
        }
        int64_t h_pk[32];
        hash_h32_ints(h_pk, pk_flat, KYBER_K * KYBER_N, 0x48504B01LL);

        int64_t k_bar[32];
        int64_t coins[32];
        hash_g64(k_bar, coins, msg, 32, h_pk, 32, 0x47454E02LL);

        int64_t ct[1024];
        indcpa_enc(ct, &a_mat, &t_hat, msg, coins, zetas);

        int64_t h_ct[32];
        hash_h32_ints(h_ct, ct, 1024, 0x48435403LL);
        int64_t ss_enc[32];
        hash_kdf32(ss_enc, k_bar, h_ct);

        int64_t ss_dec[32];
        mlkem_decaps(ss_dec, &a_mat, &t_hat, &s_hat, h_pk, z_seed, ct, zetas);

        int64_t ct_bad[1024];
        for (int i = 0; i < 1024; i++) {
            ct_bad[i] = ct[i];
        }
        int64_t bad_idx = (t * 131LL + 17LL) % 1024LL;
        ct_bad[bad_idx] ^= 1LL;

        int64_t ss_rej[32];
        mlkem_decaps(ss_rej, &a_mat, &t_hat, &s_hat, h_pk, z_seed, ct_bad, zetas);

        if (eq32(ss_enc, ss_dec)) {
            ok_match++;
        }
        if (!eq32(ss_enc, ss_rej)) {
            ok_reject++;
        }

        for (int i = 0; i < 8; i++) {
            int64_t w = ss_dec[4 * i] | (ss_dec[4 * i + 1] << 8)
                        | (ss_dec[4 * i + 2] << 16) | (ss_dec[4 * i + 3] << 24);
            ss_xor = (ss_xor ^ w) & M32;
        }
        fnv = fnv_ints(fnv, pk_flat, KYBER_K * KYBER_N);
        fnv = fnv_ints(fnv, ct, 1024);
        fnv = fnv_ints(fnv, ss_enc, 32);
        fnv = fnv_ints(fnv, ss_dec, 32);
        fnv = fnv_ints(fnv, ss_rej, 32);
    }

    int64_t ntt_ops = trials * 35LL;
    printf("crypto_kyber768_ntt_kem_sim scale=%lld trials=%lld n=%d q=%d k=%d\n",
           (long long)scale, (long long)trials, KYBER_N, KYBER_Q, KYBER_K);
    printf("result ok_match=%lld ok_reject=%lld ntt_ops=%lld ss_xor=%08llx fnv64=%08llx%08llx\n",
           (long long)ok_match, (long long)ok_reject, (long long)ntt_ops,
           (unsigned long long)ss_xor, (unsigned long long)fnv.hi, (unsigned long long)fnv.lo);
    return 0;
}
