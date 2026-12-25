/*
 * Pure deterministic ML-KEM-768 (FIPS 203 / Kyber-768) C99 benchmark.
 * Ring R_q = Z_3329[X]/(X^256 + 1), k = 3, eta1 = eta2 = 2, du = 10, dv = 4.
 * Implements radix-2 Cooley-Tukey NTT, Gentleman-Sande INTT with zeta tables,
 * degree-2 base-case schoolbook multiplication, Montgomery & Barrett reductions,
 * CBD noise sampling, and A * s + e KeyGen + Encaps + FO Decaps round-trip.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define KYBER_N 256
#define KYBER_Q 3329
#define KYBER_K 3
#define KYBER_QINV (-3327)
#define KYBER_R2_MOD_Q 1353
#define KYBER_F_INVNTT 1441
#define KYBER_DU 10
#define KYBER_DV 4
#define TRIALS_PER_SCALE 256

static int64_t s16(int64_t x) {
    int64_t y = x & 65535;
    return (y >= 32768) ? (y - 65536) : y;
}

static int64_t mont_reduce(int64_t a) {
    int64_t t = s16(s16(a) * KYBER_QINV);
    return (a - t * KYBER_Q) / 65536;
}

static int64_t fqmul(int64_t a, int64_t b) {
    return mont_reduce(a * b);
}

static int64_t barrett_reduce(int64_t a) {
    int64_t t = (20159 * a + 1107296256) / 67108864 - 16;
    return a - t * KYBER_Q;
}

static int64_t mod_q(int64_t x) {
    int64_t r = x % KYBER_Q;
    return (r < 0) ? (r + KYBER_Q) : r;
}

static uint32_t xorshift32(uint32_t s) {
    uint32_t x = (s == 0u) ? 0x9E3779B9u : s;
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return x;
}

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static Fnv64 fnv64_init(void) {
    Fnv64 h;
    h.hi = 0xCBF29CE4u;
    h.lo = 0x84222325u;
    return h;
}

static Fnv64 fnv64_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t lo = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 0xFFu));
        uint64_t p = lo * 435u;
        uint64_t hi = ((uint64_t)h.hi * 435u + (p >> 32) + ((lo & 0xFFFFFFu) << 8)) & 0xFFFFFFFFu;
        h.hi = (uint32_t)hi;
        h.lo = (uint32_t)(p & 0xFFFFFFFFu);
    }
    return h;
}

static int bitrev7(int x) {
    int r = 0;
    for (int i = 0; i < 7; i++) {
        r = (r << 1) | ((x >> i) & 1);
    }
    return r;
}

static int64_t pow_mod_q(int64_t base, int exp) {
    int64_t acc = 1;
    int64_t b = mod_q(base);
    int e = exp;
    while (e > 0) {
        if ((e & 1) != 0) {
            acc = (acc * b) % KYBER_Q;
        }
        b = (b * b) % KYBER_Q;
        e >>= 1;
    }
    return acc;
}

static void init_zetas(int64_t zetas[128]) {
    for (int i = 0; i < 128; i++) {
        int64_t z = pow_mod_q(17, bitrev7(i));
        int64_t zm = (z * 65536) % KYBER_Q;
        if (zm > KYBER_Q / 2) {
            zm -= KYBER_Q;
        }
        zetas[i] = zm;
    }
}

static void poly_ntt(int64_t r[KYBER_N], const int64_t zetas[128]) {
    int k = 1;
    for (int len = 128; len >= 2; len >>= 1) {
        for (int start = 0; start < KYBER_N; start += 2 * len) {
            int64_t zeta = zetas[k++];
            for (int j = start; j < start + len; j++) {
                int64_t t = fqmul(zeta, r[j + len]);
                r[j + len] = r[j] - t;
                r[j] = r[j] + t;
            }
        }
    }
    for (int j = 0; j < KYBER_N; j++) {
        r[j] = barrett_reduce(r[j]);
    }
}

static void poly_invntt(int64_t r[KYBER_N], const int64_t zetas[128]) {
    int k = 127;
    for (int len = 2; len <= 128; len <<= 1) {
        for (int start = 0; start < KYBER_N; start += 2 * len) {
            int64_t zeta = zetas[k--];
            for (int j = start; j < start + len; j++) {
                int64_t t = r[j];
                r[j] = barrett_reduce(t + r[j + len]);
                r[j + len] = fqmul(zeta, r[j + len] - t);
            }
        }
    }
    for (int j = 0; j < KYBER_N; j++) {
        r[j] = fqmul(r[j], KYBER_F_INVNTT);
    }
}

static void poly_basemul_acc(
    int64_t out[KYBER_N],
    const int64_t a[KYBER_K][KYBER_N],
    const int64_t b[KYBER_K][KYBER_N],
    const int64_t zetas[128]
) {
    for (int j = 0; j < KYBER_N; j++) {
        out[j] = 0;
    }
    for (int m = 0; m < KYBER_K; m++) {
        for (int i = 0; i < 64; i++) {
            int64_t z = zetas[64 + i];
            int idx0 = 4 * i;
            int idx1 = idx0 + 2;

            int64_t a0 = a[m][idx0];
            int64_t a1 = a[m][idx0 + 1];
            int64_t b0 = b[m][idx0];
            int64_t b1 = b[m][idx0 + 1];
            int64_t r0 = fqmul(fqmul(a1, b1), z) + fqmul(a0, b0);
            int64_t r1 = fqmul(a0, b1) + fqmul(a1, b0);
            out[idx0] = barrett_reduce(out[idx0] + r0);
            out[idx0 + 1] = barrett_reduce(out[idx0 + 1] + r1);

            int64_t c0 = a[m][idx1];
            int64_t c1 = a[m][idx1 + 1];
            int64_t d0 = b[m][idx1];
            int64_t d1 = b[m][idx1 + 1];
            int64_t r2 = fqmul(fqmul(c1, d1), -z) + fqmul(c0, d0);
            int64_t r3 = fqmul(c0, d1) + fqmul(c1, d0);
            out[idx1] = barrett_reduce(out[idx1] + r2);
            out[idx1 + 1] = barrett_reduce(out[idx1 + 1] + r3);
        }
    }
}

static void poly_tomont(int64_t r[KYBER_N]) {
    for (int j = 0; j < KYBER_N; j++) {
        r[j] = mont_reduce(r[j] * KYBER_R2_MOD_Q);
    }
}

static uint32_t sample_poly_uniform(int64_t out[KYBER_N], uint32_t seed) {
    uint32_t s = seed;
    int pos = 0;
    while (pos < KYBER_N) {
        s = xorshift32(s);
        int64_t d0 = (int64_t)(s & 0xFFFu);
        int64_t d1 = (int64_t)((s >> 12) & 0xFFFu);
        if (d0 < KYBER_Q) {
            out[pos++] = d0;
        }
        if (pos < KYBER_N && d1 < KYBER_Q) {
            out[pos++] = d1;
        }
    }
    return s;
}

static uint32_t sample_poly_cbd2(int64_t out[KYBER_N], uint32_t seed) {
    uint32_t s = seed;
    for (int w = 0; w < 32; w++) {
        s = xorshift32(s);
        uint32_t d = (s & 0x55555555u) + ((s >> 1) & 0x55555555u);
        for (int j = 0; j < 8; j++) {
            uint32_t nibble = (d >> (j * 4)) & 0xFu;
            int64_t a = (int64_t)(nibble & 3u);
            int64_t b = (int64_t)((nibble >> 2) & 3u);
            out[w * 8 + j] = a - b;
        }
    }
    return s;
}

static int64_t compress_d(int64_t x, int d) {
    int64_t c = mod_q(x);
    int64_t mask = (1LL << d) - 1;
    return (((c << d) + 1664) / KYBER_Q) & mask;
}

static int64_t decompress_d(int64_t y, int d) {
    return ((y * KYBER_Q) + (1LL << (d - 1))) >> d;
}

static void poly_frommsg(int64_t out[KYBER_N], const uint32_t msg[8]) {
    for (int w = 0; w < 8; w++) {
        uint32_t word = msg[w];
        for (int b = 0; b < 32; b++) {
            out[w * 32 + b] = (((word >> b) & 1u) != 0u) ? 1665 : 0;
        }
    }
}

static void poly_tomsg(uint32_t msg[8], const int64_t p[KYBER_N]) {
    for (int w = 0; w < 8; w++) {
        uint32_t word = 0;
        for (int b = 0; b < 32; b++) {
            int64_t c = mod_q(p[w * 32 + b]);
            uint32_t bit = (uint32_t)((((c << 1) + 1664) / KYBER_Q) & 1);
            word |= (bit << b);
        }
        msg[w] = word;
    }
}

static uint32_t derive_coins_and_ss(
    uint32_t ss_out[8],
    const uint32_t msg[8],
    uint32_t pk_digest,
    uint32_t domain_tag
) {
    Fnv64 h = fnv64_u32(fnv64_u32(fnv64_init(), domain_tag), pk_digest);
    for (int i = 0; i < 8; i++) {
        h = fnv64_u32(h, msg[i]);
    }
    uint32_t st = h.hi ^ h.lo ^ domain_tag;
    for (int i = 0; i < 8; i++) {
        st = xorshift32(st ^ msg[i]);
        ss_out[i] = st;
    }
    return xorshift32(st ^ pk_digest);
}

static void indcpa_enc(
    int64_t u_comp[KYBER_K][KYBER_N],
    int64_t v_comp[KYBER_N],
    const int64_t mat_a[KYBER_K][KYBER_K][KYBER_N],
    const int64_t t_hat[KYBER_K][KYBER_N],
    const uint32_t msg[8],
    uint32_t coins,
    const int64_t zetas[128],
    int64_t *ntt_ops
) {
    int64_t r_hat[KYBER_K][KYBER_N];
    int64_t e1[KYBER_K][KYBER_N];
    int64_t e2[KYBER_N];
    int64_t mp[KYBER_N];
    int64_t row_t[KYBER_K][KYBER_N];
    uint32_t s = coins;

    for (int i = 0; i < KYBER_K; i++) {
        s = sample_poly_cbd2(r_hat[i], s);
        poly_ntt(r_hat[i], zetas);
        *ntt_ops += 1;
    }
    for (int i = 0; i < KYBER_K; i++) {
        s = sample_poly_cbd2(e1[i], s);
    }
    s = sample_poly_cbd2(e2, s);
    poly_frommsg(mp, msg);

    for (int i = 0; i < KYBER_K; i++) {
        for (int j = 0; j < KYBER_K; j++) {
            for (int c = 0; c < KYBER_N; c++) {
                row_t[j][c] = mat_a[j][i][c];
            }
        }
        int64_t u_i[KYBER_N];
        poly_basemul_acc(u_i, row_t, r_hat, zetas);
        poly_invntt(u_i, zetas);
        *ntt_ops += 1;
        for (int c = 0; c < KYBER_N; c++) {
            u_comp[i][c] = compress_d(u_i[c] + e1[i][c], KYBER_DU);
        }
    }

    int64_t v_poly[KYBER_N];
    poly_basemul_acc(v_poly, t_hat, r_hat, zetas);
    poly_invntt(v_poly, zetas);
    *ntt_ops += 1;
    for (int c = 0; c < KYBER_N; c++) {
        v_comp[c] = compress_d(v_poly[c] + e2[c] + mp[c], KYBER_DV);
    }
}

static void indcpa_dec(
    uint32_t msg_out[8],
    const int64_t s_hat[KYBER_K][KYBER_N],
    const int64_t u_comp[KYBER_K][KYBER_N],
    const int64_t v_comp[KYBER_N],
    const int64_t zetas[128],
    int64_t *ntt_ops
) {
    int64_t u_hat[KYBER_K][KYBER_N];
    for (int i = 0; i < KYBER_K; i++) {
        for (int c = 0; c < KYBER_N; c++) {
            u_hat[i][c] = decompress_d(u_comp[i][c], KYBER_DU);
        }
        poly_ntt(u_hat[i], zetas);
        *ntt_ops += 1;
    }
    int64_t su[KYBER_N];
    poly_basemul_acc(su, s_hat, u_hat, zetas);
    poly_invntt(su, zetas);
    *ntt_ops += 1;

    int64_t mp[KYBER_N];
    for (int c = 0; c < KYBER_N; c++) {
        mp[c] = decompress_d(v_comp[c], KYBER_DV) - su[c];
    }
    poly_tomsg(msg_out, mp);
}

static int ct_equal(
    const int64_t u1[KYBER_K][KYBER_N],
    const int64_t v1[KYBER_N],
    const int64_t u2[KYBER_K][KYBER_N],
    const int64_t v2[KYBER_N]
) {
    int64_t diff = 0;
    for (int i = 0; i < KYBER_K; i++) {
        for (int c = 0; c < KYBER_N; c++) {
            diff |= (u1[i][c] ^ u2[i][c]);
        }
    }
    for (int c = 0; c < KYBER_N; c++) {
        diff |= (v1[c] ^ v2[c]);
    }
    return (diff == 0) ? 1 : 0;
}

static void mlkem_decaps(
    uint32_t ss_out[8],
    int *fo_ok,
    const int64_t mat_a[KYBER_K][KYBER_K][KYBER_N],
    const int64_t s_hat[KYBER_K][KYBER_N],
    const int64_t t_hat[KYBER_K][KYBER_N],
    uint32_t pk_digest,
    uint32_t z_reject,
    const int64_t u_comp[KYBER_K][KYBER_N],
    const int64_t v_comp[KYBER_N],
    const int64_t zetas[128],
    int64_t *ntt_ops
) {
    uint32_t m_dec[8];
    indcpa_dec(m_dec, s_hat, u_comp, v_comp, zetas, ntt_ops);

    uint32_t ss_cand[8];
    uint32_t coins_dec = derive_coins_and_ss(ss_cand, m_dec, pk_digest, 0x4B454D31u);

    int64_t u_chk[KYBER_K][KYBER_N];
    int64_t v_chk[KYBER_N];
    indcpa_enc(u_chk, v_chk, mat_a, t_hat, m_dec, coins_dec, zetas, ntt_ops);

    int eq = ct_equal(u_comp, v_comp, u_chk, v_chk);
    *fo_ok = eq;
    if (eq) {
        for (int i = 0; i < 8; i++) {
            ss_out[i] = ss_cand[i];
        }
    } else {
        uint32_t rej_in[8];
        for (int i = 0; i < 8; i++) {
            rej_in[i] = (uint32_t)(v_comp[i * 32] ^ (u_comp[i % KYBER_K][i * 17] << 8));
        }
        (void)derive_coins_and_ss(ss_out, rej_in, z_reject, 0x52454A30u);
    }
}

static int parse_scale(int argc, char **argv) {
    if (argc < 2 || argv[1] == NULL || argv[1][0] == '\0') {
        return 1;
    }
    int64_t acc = 0;
    for (int i = 0; argv[1][i] != '\0'; i++) {
        int d = (int)(unsigned char)argv[1][i] - '0';
        if (d < 0 || d > 9 || acc > 1000000) {
            return 1;
        }
        acc = acc * 10 + d;
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int trials = scale * TRIALS_PER_SCALE;

    int64_t zetas[128];
    init_zetas(zetas);

    uint32_t rng = 0x20260768u;
    Fnv64 ss_fnv = fnv64_init();
    int64_t verified = 0;
    int64_t tamper_reject = 0;
    int64_t ntt_ops = 0;

    int64_t mat_a[KYBER_K][KYBER_K][KYBER_N];
    int64_t s_hat[KYBER_K][KYBER_N];
    int64_t e_hat[KYBER_K][KYBER_N];
    int64_t t_hat[KYBER_K][KYBER_N];
    int64_t u_comp[KYBER_K][KYBER_N];
    int64_t v_comp[KYBER_N];

    for (int tr = 0; tr < trials; tr++) {
        for (int i = 0; i < KYBER_K; i++) {
            for (int j = 0; j < KYBER_K; j++) {
                rng = sample_poly_uniform(mat_a[i][j], rng);
            }
        }
        for (int i = 0; i < KYBER_K; i++) {
            rng = sample_poly_cbd2(s_hat[i], rng);
            poly_ntt(s_hat[i], zetas);
            ntt_ops += 1;
        }
        for (int i = 0; i < KYBER_K; i++) {
            rng = sample_poly_cbd2(e_hat[i], rng);
            poly_ntt(e_hat[i], zetas);
            ntt_ops += 1;
        }
        Fnv64 pk_h = fnv64_init();
        for (int i = 0; i < KYBER_K; i++) {
            poly_basemul_acc(t_hat[i], mat_a[i], s_hat, zetas);
            poly_tomont(t_hat[i]);
            for (int c = 0; c < KYBER_N; c++) {
                t_hat[i][c] = barrett_reduce(t_hat[i][c] + e_hat[i][c]);
            }
            pk_h = fnv64_u32(pk_h, (uint32_t)mod_q(t_hat[i][0]));
            pk_h = fnv64_u32(pk_h, (uint32_t)mod_q(t_hat[i][128]));
        }
        uint32_t pk_digest = pk_h.hi ^ pk_h.lo;
        rng = xorshift32(rng);
        uint32_t z_reject = rng;

        uint32_t msg[8];
        for (int w = 0; w < 8; w++) {
            rng = xorshift32(rng);
            msg[w] = rng;
        }

        uint32_t ss_enc[8];
        uint32_t coins = derive_coins_and_ss(ss_enc, msg, pk_digest, 0x4B454D31u);
        indcpa_enc(u_comp, v_comp, mat_a, t_hat, msg, coins, zetas, &ntt_ops);

        uint32_t ss_dec[8];
        int fo_ok = 0;
        mlkem_decaps(
            ss_dec, &fo_ok, mat_a, s_hat, t_hat, pk_digest, z_reject,
            u_comp, v_comp, zetas, &ntt_ops
        );

        int ss_eq = fo_ok;
        for (int w = 0; w < 8; w++) {
            if (ss_enc[w] != ss_dec[w]) {
                ss_eq = 0;
            }
            ss_fnv = fnv64_u32(ss_fnv, ss_dec[w]);
        }
        verified += ss_eq;

        int tamper_idx = (tr * 19 + 7) & 255;
        v_comp[tamper_idx] ^= 1;
        uint32_t ss_bad[8];
        int bad_fo = 0;
        mlkem_decaps(
            ss_bad, &bad_fo, mat_a, s_hat, t_hat, pk_digest, z_reject,
            u_comp, v_comp, zetas, &ntt_ops
        );
        int bad_diff = 0;
        for (int w = 0; w < 8; w++) {
            if (ss_bad[w] != ss_enc[w]) {
                bad_diff = 1;
            }
        }
        if (bad_fo == 0 && bad_diff == 1) {
            tamper_reject += 1;
        }
        ss_fnv = fnv64_u32(ss_fnv, ss_bad[0]);
    }

    printf(
        "crypto_kyber_ml_kem scale=%d trials=%d n=%d q=%d k=%d verified=%lld/%d "
        "tamper_reject=%lld/%d ntt_ops=%lld ss_fnv64=%08x%08x\n",
        scale,
        trials,
        KYBER_N,
        KYBER_Q,
        KYBER_K,
        (long long)verified,
        trials,
        (long long)tamper_reject,
        trials,
        (long long)ntt_ops,
        ss_fnv.hi,
        ss_fnv.lo
    );
    return 0;
}
