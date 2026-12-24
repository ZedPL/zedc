#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __uint128_t u128;

typedef struct {
    uint64_t v[5];
} Fe;

static const uint64_t M51 = (1ULL << 51) - 1ULL;
static const uint64_t A24 = 121665ULL;

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static inline Fe fe_carry(Fe f) {
    uint64_t c;
    c = f.v[0] >> 51; f.v[0] &= M51; f.v[1] += c;
    c = f.v[1] >> 51; f.v[1] &= M51; f.v[2] += c;
    c = f.v[2] >> 51; f.v[2] &= M51; f.v[3] += c;
    c = f.v[3] >> 51; f.v[3] &= M51; f.v[4] += c;
    c = f.v[4] >> 51; f.v[4] &= M51; f.v[0] += c * 19ULL;
    c = f.v[0] >> 51; f.v[0] &= M51; f.v[1] += c;
    return f;
}

static inline Fe fe_add(Fe a, Fe b) {
    Fe r;
    r.v[0] = a.v[0] + b.v[0];
    r.v[1] = a.v[1] + b.v[1];
    r.v[2] = a.v[2] + b.v[2];
    r.v[3] = a.v[3] + b.v[3];
    r.v[4] = a.v[4] + b.v[4];
    return fe_carry(r);
}

static inline Fe fe_sub(Fe a, Fe b) {
    Fe r;
    r.v[0] = a.v[0] + 0xFFFFFFFFFFFDAULL - b.v[0];
    r.v[1] = a.v[1] + 0xFFFFFFFFFFFFEULL - b.v[1];
    r.v[2] = a.v[2] + 0xFFFFFFFFFFFFEULL - b.v[2];
    r.v[3] = a.v[3] + 0xFFFFFFFFFFFFEULL - b.v[3];
    r.v[4] = a.v[4] + 0xFFFFFFFFFFFFEULL - b.v[4];
    return fe_carry(r);
}

static inline void fe_cswap(Fe *a, Fe *b, uint64_t swap) {
    uint64_t mask = 0ULL - swap;
    for (int i = 0; i < 5; i++) {
        uint64_t t = mask & (a->v[i] ^ b->v[i]);
        a->v[i] ^= t;
        b->v[i] ^= t;
    }
}

static inline Fe fe_mul(Fe a, Fe b) {
    uint64_t a0 = a.v[0], a1 = a.v[1], a2 = a.v[2], a3 = a.v[3], a4 = a.v[4];
    uint64_t b0 = b.v[0], b1 = b.v[1], b2 = b.v[2], b3 = b.v[3], b4 = b.v[4];
    uint64_t b1_19 = b1 * 19ULL, b2_19 = b2 * 19ULL, b3_19 = b3 * 19ULL, b4_19 = b4 * 19ULL;

    u128 t0 = (u128)a0 * b0 + (u128)a1 * b4_19 + (u128)a2 * b3_19 + (u128)a3 * b2_19 + (u128)a4 * b1_19;
    u128 t1 = (u128)a0 * b1 + (u128)a1 * b0    + (u128)a2 * b4_19 + (u128)a3 * b3_19 + (u128)a4 * b2_19;
    u128 t2 = (u128)a0 * b2 + (u128)a1 * b1    + (u128)a2 * b0    + (u128)a3 * b4_19 + (u128)a4 * b3_19;
    u128 t3 = (u128)a0 * b3 + (u128)a1 * b2    + (u128)a2 * b1    + (u128)a3 * b0    + (u128)a4 * b4_19;
    u128 t4 = (u128)a0 * b4 + (u128)a1 * b3    + (u128)a2 * b2    + (u128)a3 * b1    + (u128)a4 * b0;

    Fe r;
    t1 += t0 >> 51; r.v[0] = (uint64_t)t0 & M51;
    t2 += t1 >> 51; r.v[1] = (uint64_t)t1 & M51;
    t3 += t2 >> 51; r.v[2] = (uint64_t)t2 & M51;
    t4 += t3 >> 51; r.v[3] = (uint64_t)t3 & M51;
    uint64_t c4 = (uint64_t)(t4 >> 51);
    r.v[4] = (uint64_t)t4 & M51;
    r.v[0] += c4 * 19ULL;
    uint64_t c0 = r.v[0] >> 51;
    r.v[0] &= M51;
    r.v[1] += c0;
    return r;
}

static inline Fe fe_sq(Fe a) {
    uint64_t a0 = a.v[0], a1 = a.v[1], a2 = a.v[2], a3 = a.v[3], a4 = a.v[4];
    uint64_t a0_2 = a0 * 2ULL, a1_2 = a1 * 2ULL;
    uint64_t a1_38 = a1 * 38ULL, a2_38 = a2 * 38ULL, a3_38 = a3 * 38ULL;
    uint64_t a3_19 = a3 * 19ULL, a4_19 = a4 * 19ULL;

    u128 t0 = (u128)a0 * a0   + (u128)a1_38 * a4 + (u128)a2_38 * a3;
    u128 t1 = (u128)a0_2 * a1 + (u128)a2_38 * a4 + (u128)a3_19 * a3;
    u128 t2 = (u128)a0_2 * a2 + (u128)a1 * a1    + (u128)a3_38 * a4;
    u128 t3 = (u128)a0_2 * a3 + (u128)a1_2 * a2  + (u128)a4_19 * a4;
    u128 t4 = (u128)a0_2 * a4 + (u128)a1_2 * a3  + (u128)a2 * a2;

    Fe r;
    t1 += t0 >> 51; r.v[0] = (uint64_t)t0 & M51;
    t2 += t1 >> 51; r.v[1] = (uint64_t)t1 & M51;
    t3 += t2 >> 51; r.v[2] = (uint64_t)t2 & M51;
    t4 += t3 >> 51; r.v[3] = (uint64_t)t3 & M51;
    uint64_t c4 = (uint64_t)(t4 >> 51);
    r.v[4] = (uint64_t)t4 & M51;
    r.v[0] += c4 * 19ULL;
    uint64_t c0 = r.v[0] >> 51;
    r.v[0] &= M51;
    r.v[1] += c0;
    return r;
}

static inline Fe fe_mul_a24(Fe a) {
    u128 t0 = (u128)a.v[0] * A24;
    u128 t1 = (u128)a.v[1] * A24;
    u128 t2 = (u128)a.v[2] * A24;
    u128 t3 = (u128)a.v[3] * A24;
    u128 t4 = (u128)a.v[4] * A24;

    Fe r;
    t1 += t0 >> 51; r.v[0] = (uint64_t)t0 & M51;
    t2 += t1 >> 51; r.v[1] = (uint64_t)t1 & M51;
    t3 += t2 >> 51; r.v[2] = (uint64_t)t2 & M51;
    t4 += t3 >> 51; r.v[3] = (uint64_t)t3 & M51;
    uint64_t c4 = (uint64_t)(t4 >> 51);
    r.v[4] = (uint64_t)t4 & M51;
    r.v[0] += c4 * 19ULL;
    uint64_t c0 = r.v[0] >> 51;
    r.v[0] &= M51;
    r.v[1] += c0;
    return r;
}

static inline Fe fe_sq_n(Fe a, int n) {
    for (int i = 0; i < n; i++) {
        a = fe_sq(a);
    }
    return a;
}

static Fe fe_invert(Fe z) {
    Fe z2 = fe_sq(z);
    Fe z9 = fe_mul(fe_sq(fe_sq(z2)), z);
    Fe z11 = fe_mul(z9, z2);
    Fe t0 = fe_sq(z11);
    Fe z_5_0 = fe_mul(t0, z9);
    Fe z_10_0 = fe_mul(fe_sq_n(z_5_0, 5), z_5_0);
    Fe z_20_0 = fe_mul(fe_sq_n(z_10_0, 10), z_10_0);
    Fe z_40_0 = fe_mul(fe_sq_n(z_20_0, 20), z_20_0);
    Fe z_50_0 = fe_mul(fe_sq_n(z_40_0, 10), z_10_0);
    Fe z_100_0 = fe_mul(fe_sq_n(z_50_0, 50), z_50_0);
    Fe z_200_0 = fe_mul(fe_sq_n(z_100_0, 100), z_100_0);
    Fe z_250_0 = fe_mul(fe_sq_n(z_200_0, 50), z_50_0);
    return fe_mul(fe_sq_n(z_250_0, 5), z11);
}

static inline uint64_t load56(const uint8_t *b, int off) {
    return (uint64_t)b[off]
        | ((uint64_t)b[off + 1] << 8)
        | ((uint64_t)b[off + 2] << 16)
        | ((uint64_t)b[off + 3] << 24)
        | ((uint64_t)b[off + 4] << 32)
        | ((uint64_t)b[off + 5] << 40)
        | ((uint64_t)b[off + 6] << 48);
}

static inline uint64_t load48(const uint8_t *b, int off) {
    return (uint64_t)b[off]
        | ((uint64_t)b[off + 1] << 8)
        | ((uint64_t)b[off + 2] << 16)
        | ((uint64_t)b[off + 3] << 24)
        | ((uint64_t)b[off + 4] << 32)
        | ((uint64_t)b[off + 5] << 40);
}

static Fe fe_from_bytes(const uint8_t b[32]) {
    Fe r;
    r.v[0] = load56(b, 0) & M51;
    r.v[1] = (load56(b, 6) >> 3) & M51;
    r.v[2] = ((load56(b, 12) >> 6) | (((uint64_t)b[19] & 1ULL) << 50)) & M51;
    r.v[3] = (load56(b, 19) >> 1) & M51;
    r.v[4] = ((load48(b, 25) >> 4) | (((uint64_t)b[31] & 127ULL) << 44)) & M51;
    return r;
}

static void fe_to_bytes(Fe f, uint8_t out[32]) {
    f = fe_carry(f);
    uint64_t q = (f.v[0] + 19ULL) >> 51;
    q = (f.v[1] + q) >> 51;
    q = (f.v[2] + q) >> 51;
    q = (f.v[3] + q) >> 51;
    q = (f.v[4] + q) >> 51;

    f.v[0] += 19ULL * q;
    uint64_t c;
    c = f.v[0] >> 51; f.v[0] &= M51; f.v[1] += c;
    c = f.v[1] >> 51; f.v[1] &= M51; f.v[2] += c;
    c = f.v[2] >> 51; f.v[2] &= M51; f.v[3] += c;
    c = f.v[3] >> 51; f.v[3] &= M51; f.v[4] += c;
    f.v[4] &= M51;

    for (int i = 0; i < 32; i++) {
        int pos = i * 8;
        int li = pos / 51;
        int bi = pos % 51;
        uint64_t lo = (f.v[li] >> bi) & 255ULL;
        if (bi > 43 && li < 4) {
            uint64_t hi = (f.v[li + 1] << (51 - bi)) & 255ULL;
            out[i] = (uint8_t)(lo | hi);
        } else {
            out[i] = (uint8_t)lo;
        }
    }
}

static void x25519(const uint8_t scalar_in[32], const uint8_t u_in[32], uint8_t out[32]) {
    uint8_t k[32];
    memcpy(k, scalar_in, 32);
    k[0] &= 248u;
    k[31] &= 127u;
    k[31] |= 64u;

    Fe x1 = fe_from_bytes(u_in);
    Fe x2 = {{1ULL, 0ULL, 0ULL, 0ULL, 0ULL}};
    Fe z2 = {{0ULL, 0ULL, 0ULL, 0ULL, 0ULL}};
    Fe x3 = x1;
    Fe z3 = {{1ULL, 0ULL, 0ULL, 0ULL, 0ULL}};
    uint64_t swap = 0ULL;

    for (int t = 254; t >= 0; t--) {
        uint64_t kt = (uint64_t)((k[t >> 3] >> (t & 7)) & 1u);
        swap ^= kt;
        fe_cswap(&x2, &x3, swap);
        fe_cswap(&z2, &z3, swap);
        swap = kt;

        Fe a = fe_add(x2, z2);
        Fe aa = fe_sq(a);
        Fe b = fe_sub(x2, z2);
        Fe bb = fe_sq(b);
        Fe e = fe_sub(aa, bb);
        Fe c = fe_add(x3, z3);
        Fe d = fe_sub(x3, z3);
        Fe da = fe_mul(d, a);
        Fe cb = fe_mul(c, b);

        x3 = fe_sq(fe_add(da, cb));
        z3 = fe_mul(x1, fe_sq(fe_sub(da, cb)));
        x2 = fe_mul(aa, bb);
        z2 = fe_mul(e, fe_add(aa, fe_mul_a24(e)));
    }
    fe_cswap(&x2, &x3, swap);
    fe_cswap(&z2, &z3, swap);

    Fe res = fe_mul(x2, fe_invert(z2));
    fe_to_bytes(res, out);
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return 0;
}

static void hex_to_bytes32(const char *hex, uint8_t out[32]) {
    for (int i = 0; i < 32; i++) {
        out[i] = (uint8_t)((hex_val(hex[i * 2]) << 4) | hex_val(hex[i * 2 + 1]));
    }
}

static void bytes32_to_hex(const uint8_t b[32], char out[65]) {
    static const char hx[] = "0123456789abcdef";
    for (int i = 0; i < 32; i++) {
        out[i * 2] = hx[(b[i] >> 4) & 15u];
        out[i * 2 + 1] = hx[b[i] & 15u];
    }
    out[64] = '\0';
}

static uint64_t fnv1a64_bytes(uint64_t h, const uint8_t *b, int n) {
    for (int i = 0; i < n; i++) {
        h ^= (uint64_t)b[i];
        h *= 0x100000001b3ULL;
    }
    return h;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v > 0) scale = v;
    }
    int iters = 8 * scale;
    int64_t t0 = now_ns();

    uint8_t k[32], u[32], out[32];
    char hex[65];

    hex_to_bytes32("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4", k);
    hex_to_bytes32("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c", u);
    x25519(k, u, out);
    bytes32_to_hex(out, hex);
    int tv1_ok = (strcmp(hex, "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552") == 0);

    hex_to_bytes32("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d", k);
    hex_to_bytes32("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493", u);
    x25519(k, u, out);
    bytes32_to_hex(out, hex);
    int tv2_ok = (strcmp(hex, "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957") == 0);

    memset(k, 0, 32);
    memset(u, 0, 32);
    k[0] = 9u;
    u[0] = 9u;
    x25519(k, u, out);
    bytes32_to_hex(out, hex);
    int base_ok = (strcmp(hex, "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079") == 0);

    memset(k, 0, 32);
    memset(u, 0, 32);
    k[0] = 9u;
    u[0] = 9u;
    uint64_t chk = 0xcbf29ce484222325ULL;
    for (int step = 0; step < iters; step++) {
        x25519(k, u, out);
        memcpy(u, k, 32);
        memcpy(k, out, 32);
        chk = fnv1a64_bytes(chk, out, 32);
    }
    bytes32_to_hex(k, hex);
    int64_t t1 = now_ns();

    printf("bench=ed25519_curve scale=%d iters=%d rfc7748_tv1=%s rfc7748_tv2=%s rfc7748_base=%s\n",
           scale, iters, tv1_ok ? "PASS" : "FAIL", tv2_ok ? "PASS" : "FAIL", base_ok ? "PASS" : "FAIL");
    printf("final_u=%s\n", hex);
    printf("fnv1a64=%016llx\n", (unsigned long long)chk);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));
    return (tv1_ok && tv2_ok && base_ok) ? 0 : 1;
}
