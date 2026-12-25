/*
 * Deterministic Batch SHA-256 + NIST P-256 (secp256r1) Jacobian ECDSA Benchmark (C99).
 * FIPS 180-4 SHA-256 message hashing, 4x64-bit limb CIOS Montgomery arithmetic mod p and mod n,
 * Jacobian (a = -3) point doubling/addition, Shamir's double scalar multiplication,
 * batch ECDSA signing/verification with tampered-signature rejection, and 64-bit FNV-1a digest.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { uint64_t l[4]; } Fe;
typedef struct { Fe x, y, z; int inf; } JacPt;
typedef struct { uint32_t h[8]; } ShaState;
typedef struct { uint32_t hi, lo; } Fnv64;

static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static const Fe P_MOD = {{0xffffffffffffffffULL, 0x00000000ffffffffULL, 0x0000000000000000ULL, 0xffffffff00000001ULL}};
static const Fe N_MOD = {{0xf3b9cac2fc632551ULL, 0xbce6faada7179e84ULL, 0xffffffffffffffffULL, 0xffffffff00000000ULL}};
static const Fe RP_ONE = {{0x0000000000000001ULL, 0xffffffff00000000ULL, 0xffffffffffffffffULL, 0x00000000fffffffeULL}};
static const Fe RN_ONE = {{0x0c46353d039cdaafULL, 0x4319055258e8617bULL, 0x0000000000000000ULL, 0x00000000ffffffffULL}};
static const Fe RN_R2 = {{0x83244c95be79eea2ULL, 0x4699799c49bd6fa6ULL, 0x2845b2392b6bec59ULL, 0x66e12d94f3d95620ULL}};
static const Fe GX_M = {{0x79e730d418a9143cULL, 0x75ba95fc5fedb601ULL, 0x79fb732b77622510ULL, 0x18905f76a53755c6ULL}};
static const Fe GY_M = {{0xddf25357ce95560aULL, 0x8b4ab8e4ba19e45cULL, 0xd2e88688dd21f325ULL, 0x8571ff1825885d85ULL}};
static const Fe P_M2 = {{0xfffffffffffffffdULL, 0x00000000ffffffffULL, 0x0000000000000000ULL, 0xffffffff00000001ULL}};
static const Fe N_M2 = {{0xf3b9cac2fc63254fULL, 0xbce6faada7179e84ULL, 0xffffffffffffffffULL, 0xffffffff00000000ULL}};
static const Fe FE_ONE = {{1ULL, 0ULL, 0ULL, 0ULL}};
static const uint64_t P_INV = 0x0000000000000001ULL;
static const uint64_t N_INV = 0xccd1c8aaee00bc4fULL;

static uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static ShaState sha256_init(void) {
    ShaState s = {{
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    }};
    return s;
}

static ShaState sha256_compress(ShaState st, const uint32_t blk[16]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) w[i] = blk[i];
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = st.h[0], b = st.h[1], c = st.h[2], d = st.h[3];
    uint32_t e = st.h[4], f = st.h[5], g = st.h[6], h = st.h[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + s1 + ch + SHA256_K[i] + w[i];
        uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    st.h[0] += a; st.h[1] += b; st.h[2] += c; st.h[3] += d;
    st.h[4] += e; st.h[5] += f; st.h[6] += g; st.h[7] += h;
    return st;
}

static Fe sha_to_fe(ShaState st) {
    Fe r;
    r.l[3] = ((uint64_t)st.h[0] << 32) | (uint64_t)st.h[1];
    r.l[2] = ((uint64_t)st.h[2] << 32) | (uint64_t)st.h[3];
    r.l[1] = ((uint64_t)st.h[4] << 32) | (uint64_t)st.h[5];
    r.l[0] = ((uint64_t)st.h[6] << 32) | (uint64_t)st.h[7];
    return r;
}

static Fe sha256_domain(uint32_t tag, uint32_t idx, uint32_t x0, uint32_t x1) {
    uint32_t blk[16];
    for (int i = 0; i < 16; ++i) {
        blk[i] = tag ^ (idx * 2654435761u) ^ ((uint32_t)i * 2246822519u) ^ x0 ^ rotr32(x1, (i & 15) + 1);
    }
    ShaState st = sha256_compress(sha256_init(), blk);
    uint32_t pad[16] = {0x80000000u, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512u};
    return sha_to_fe(sha256_compress(st, pad));
}

static Fe sha256_msg_blocks(uint32_t idx, int n_blocks) {
    ShaState st = sha256_init();
    for (int b = 0; b < n_blocks; ++b) {
        uint32_t blk[16];
        for (int i = 0; i < 16; ++i) {
            uint32_t v = (idx * 747796405u + (uint32_t)b * 2891336453u + (uint32_t)i * 1664525u + 1013904223u);
            blk[i] = v ^ rotr32(v, 13) ^ ((uint32_t)(b + 1) * 0x9e3779b9u);
        }
        st = sha256_compress(st, blk);
    }
    uint32_t pad[16] = {0x80000000u, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (uint32_t)(n_blocks * 512)};
    return sha_to_fe(sha256_compress(st, pad));
}

static void mul64_u128(uint64_t a, uint64_t b, uint64_t *hi, uint64_t *lo) {
    uint64_t al = a & 0xffffffffULL, ah = a >> 32;
    uint64_t bl = b & 0xffffffffULL, bh = b >> 32;
    uint64_t p0 = al * bl, p1 = al * bh, p2 = ah * bl, p3 = ah * bh;
    uint64_t mid = (p0 >> 32) + (p1 & 0xffffffffULL) + (p2 & 0xffffffffULL);
    *lo = (p0 & 0xffffffffULL) | (mid << 32);
    *hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);
}

static void mac64(uint64_t acc, uint64_t a, uint64_t b, uint64_t cin, uint64_t *out, uint64_t *cout) {
    uint64_t hi, lo;
    mul64_u128(a, b, &hi, &lo);
    uint64_t s1 = lo + acc;
    uint64_t c1 = (s1 < lo) ? 1ULL : 0ULL;
    uint64_t s2 = s1 + cin;
    uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
    *out = s2;
    *cout = hi + c1 + c2;
}

static Fe fe_csub(Fe a, uint64_t top, Fe m) {
    Fe r;
    uint64_t br = 0;
    for (int i = 0; i < 4; ++i) {
        uint64_t d = a.l[i] - m.l[i];
        uint64_t b1 = (a.l[i] < m.l[i]) ? 1ULL : 0ULL;
        uint64_t d2 = d - br;
        uint64_t b2 = (d < br) ? 1ULL : 0ULL;
        r.l[i] = d2;
        br = b1 + b2;
    }
    return (top != 0 || br == 0) ? r : a;
}

static Fe fe_add(Fe a, Fe b, Fe m) {
    Fe r;
    uint64_t c = 0;
    for (int i = 0; i < 4; ++i) {
        uint64_t s1 = a.l[i] + b.l[i];
        uint64_t c1 = (s1 < a.l[i]) ? 1ULL : 0ULL;
        uint64_t s2 = s1 + c;
        uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
        r.l[i] = s2;
        c = c1 + c2;
    }
    return fe_csub(r, c, m);
}

static Fe fe_sub(Fe a, Fe b, Fe m) {
    Fe r;
    uint64_t br = 0;
    for (int i = 0; i < 4; ++i) {
        uint64_t d = a.l[i] - b.l[i];
        uint64_t b1 = (a.l[i] < b.l[i]) ? 1ULL : 0ULL;
        uint64_t d2 = d - br;
        uint64_t b2 = (d < br) ? 1ULL : 0ULL;
        r.l[i] = d2;
        br = b1 + b2;
    }
    if (br != 0) {
        uint64_t c = 0;
        for (int i = 0; i < 4; ++i) {
            uint64_t s1 = r.l[i] + m.l[i];
            uint64_t c1 = (s1 < r.l[i]) ? 1ULL : 0ULL;
            uint64_t s2 = s1 + c;
            uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
            r.l[i] = s2;
            c = c1 + c2;
        }
    }
    return r;
}

static int fe_is_zero(Fe a) { return (a.l[0] | a.l[1] | a.l[2] | a.l[3]) == 0ULL; }

static int fe_eq(Fe a, Fe b) {
    return a.l[0] == b.l[0] && a.l[1] == b.l[1] && a.l[2] == b.l[2] && a.l[3] == b.l[3];
}

static Fe mont_mul(Fe a, Fe b, Fe m, uint64_t inv) {
    uint64_t t[5] = {0, 0, 0, 0, 0};
    for (int i = 0; i < 4; ++i) {
        uint64_t c = 0;
        for (int j = 0; j < 4; ++j) mac64(t[j], a.l[i], b.l[j], c, &t[j], &c);
        uint64_t s4 = t[4] + c;
        uint64_t c4 = (s4 < t[4]) ? 1ULL : 0ULL;
        t[4] = s4;
        uint64_t q = t[0] * inv;
        uint64_t k = 0, dummy = 0;
        mac64(t[0], q, m.l[0], 0ULL, &dummy, &k);
        for (int j = 1; j < 4; ++j) mac64(t[j], q, m.l[j], k, &t[j - 1], &k);
        uint64_t v4 = t[4] + k;
        uint64_t k4 = (v4 < t[4]) ? 1ULL : 0ULL;
        t[3] = v4;
        t[4] = c4 + k4;
    }
    Fe r = {{t[0], t[1], t[2], t[3]}};
    return fe_csub(r, t[4], m);
}

static int fe_bit(Fe a, int bit) { return (int)((a.l[bit >> 6] >> (bit & 63)) & 1ULL); }

static Fe mont_pow(Fe base, Fe exp, Fe m, uint64_t inv, Fe r1) {
    Fe acc = r1;
    for (int b = 255; b >= 0; --b) {
        acc = mont_mul(acc, acc, m, inv);
        if (fe_bit(exp, b)) acc = mont_mul(acc, base, m, inv);
    }
    return acc;
}

static Fe fp_add(Fe a, Fe b) { return fe_add(a, b, P_MOD); }
static Fe fp_sub(Fe a, Fe b) { return fe_sub(a, b, P_MOD); }
static Fe fp_mul(Fe a, Fe b) { return mont_mul(a, b, P_MOD, P_INV); }
static Fe fp_sqr(Fe a) { return mont_mul(a, a, P_MOD, P_INV); }
static Fe fp_inv(Fe a) { return mont_pow(a, P_M2, P_MOD, P_INV, RP_ONE); }

static Fe fn_add(Fe a, Fe b) { return fe_add(a, b, N_MOD); }
static Fe fn_mul(Fe a, Fe b) { return mont_mul(a, b, N_MOD, N_INV); }
static Fe fn_inv(Fe a) { return mont_pow(a, N_M2, N_MOD, N_INV, RN_ONE); }
static Fe fn_to_m(Fe a) { return fn_mul(a, RN_R2); }
static Fe fn_from_m(Fe a) { return fn_mul(a, FE_ONE); }

static Fe reduce_n(Fe a) {
    Fe r = fe_csub(a, 0ULL, N_MOD);
    return fe_csub(r, 0ULL, N_MOD);
}

static Fe ensure_nz(Fe a) { return fe_is_zero(a) ? FE_ONE : a; }

static JacPt jac_inf(void) {
    JacPt p = {{{0, 0, 0, 0}}, {{0, 0, 0, 0}}, {{0, 0, 0, 0}}, 1};
    return p;
}

static JacPt jac_gen(void) {
    JacPt p = {GX_M, GY_M, RP_ONE, 0};
    return p;
}

static JacPt jac_double(JacPt p) {
    if (p.inf || fe_is_zero(p.y)) return jac_inf();
    Fe z2 = fp_sqr(p.z);
    Fe y2 = fp_sqr(p.y);
    Fe s2 = fp_add(y2, y2);
    Fe s4 = fp_add(s2, s2);
    Fe s = fp_mul(p.x, s4);
    Fe m1 = fp_mul(fp_sub(p.x, z2), fp_add(p.x, z2));
    Fe m = fp_add(fp_add(m1, m1), m1);
    Fe x3 = fp_sub(fp_sqr(m), fp_add(s, s));
    Fe y4 = fp_sqr(y2);
    Fe y4_2 = fp_add(y4, y4);
    Fe y4_4 = fp_add(y4_2, y4_2);
    Fe y4_8 = fp_add(y4_4, y4_4);
    Fe y3 = fp_sub(fp_mul(m, fp_sub(s, x3)), y4_8);
    Fe yz = fp_mul(p.y, p.z);
    Fe z3 = fp_add(yz, yz);
    JacPt out = {x3, y3, z3, 0};
    return out;
}

static JacPt jac_add(JacPt p, JacPt q) {
    if (p.inf) return q;
    if (q.inf) return p;
    Fe z1z1 = fp_sqr(p.z), z2z2 = fp_sqr(q.z);
    Fe u1 = fp_mul(p.x, z2z2), u2 = fp_mul(q.x, z1z1);
    Fe s1 = fp_mul(p.y, fp_mul(q.z, z2z2));
    Fe s2 = fp_mul(q.y, fp_mul(p.z, z1z1));
    if (fe_eq(u1, u2)) return fe_eq(s1, s2) ? jac_double(p) : jac_inf();
    Fe h = fp_sub(u2, u1);
    Fe r = fp_sub(s2, s1);
    Fe hh = fp_sqr(h);
    Fe hhh = fp_mul(h, hh);
    Fe v = fp_mul(u1, hh);
    Fe x3 = fp_sub(fp_sub(fp_sqr(r), hhh), fp_add(v, v));
    Fe y3 = fp_sub(fp_mul(r, fp_sub(v, x3)), fp_mul(s1, hhh));
    Fe z3 = fp_mul(fp_mul(p.z, q.z), h);
    JacPt out = {x3, y3, z3, 0};
    return out;
}

static JacPt jac_mul(JacPt base, Fe k) {
    JacPt acc = jac_inf();
    for (int b = 255; b >= 0; --b) {
        acc = jac_double(acc);
        if (fe_bit(k, b)) acc = jac_add(acc, base);
    }
    return acc;
}

static JacPt jac_mul2(JacPt p, Fe u1, JacPt q, Fe u2) {
    JacPt pq = jac_add(p, q);
    JacPt acc = jac_inf();
    for (int b = 255; b >= 0; --b) {
        acc = jac_double(acc);
        int m = (fe_bit(u1, b) << 1) | fe_bit(u2, b);
        if (m == 1) acc = jac_add(acc, q);
        else if (m == 2) acc = jac_add(acc, p);
        else if (m == 3) acc = jac_add(acc, pq);
    }
    return acc;
}

static int jac_aff_x(JacPt p, Fe *x_out) {
    if (p.inf || fe_is_zero(p.z)) return 0;
    Fe zi = fp_inv(p.z);
    Fe zi2 = fp_sqr(zi);
    *x_out = fp_mul(fp_mul(p.x, zi2), FE_ONE);
    return 1;
}

static int ecdsa_verify(Fe z, JacPt q, Fe r, Fe s) {
    if (fe_is_zero(r) || fe_is_zero(s)) return 0;
    Fe w = fn_inv(fn_to_m(s));
    Fe u1 = fn_from_m(fn_mul(fn_to_m(z), w));
    Fe u2 = fn_from_m(fn_mul(fn_to_m(r), w));
    JacPt pt = jac_mul2(jac_gen(), u1, q, u2);
    Fe px;
    if (!jac_aff_x(pt, &px)) return 0;
    return fe_eq(reduce_n(px), r);
}

static Fnv64 fnv_u32(Fnv64 h, uint32_t v) {
    uint64_t xlo = (uint64_t)(h.lo ^ v);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)h.hi * 435ULL + (xlo & 0xffffffULL) * 256ULL + (plo >> 32)) & 0xffffffffULL;
    Fnv64 out = {(uint32_t)nhi, (uint32_t)(plo & 0xffffffffULL)};
    return out;
}

static Fnv64 fnv_fe(Fnv64 h, Fe a) {
    for (int i = 0; i < 4; ++i) {
        h = fnv_u32(h, (uint32_t)(a.l[i] >> 32));
        h = fnv_u32(h, (uint32_t)(a.l[i] & 0xffffffffULL));
    }
    return h;
}

static void print_fe_hex(Fe a) {
    printf("%016llx%016llx%016llx%016llx",
           (unsigned long long)a.l[3], (unsigned long long)a.l[2],
           (unsigned long long)a.l[1], (unsigned long long)a.l[0]);
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int acc = 0;
    for (const char *p = s; *p; ++p) {
        if (*p < '0' || *p > '9' || acc > 1000000) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int n_sigs = 4 * scale;
    int msg_blocks = 8;
    int verified = 0, rejected = 0, sha_blocks = 0;
    Fnv64 digest = {0xcbf29ce4u, 0x84222325u};
    Fe last_qx = {{0, 0, 0, 0}}, last_r = {{0, 0, 0, 0}};
    JacPt g = jac_gen();

    for (int i = 0; i < n_sigs; ++i) {
        uint32_t ui = (uint32_t)i;
        Fe z = ensure_nz(reduce_n(sha256_msg_blocks(ui, msg_blocks)));
        Fe d = ensure_nz(reduce_n(sha256_domain(0x4b455930u, ui, 0x13579bdfu, 0x2468ace0u)));
        Fe k = ensure_nz(reduce_n(sha256_domain(0x4e4f4e43u, ui, (uint32_t)d.l[0], (uint32_t)z.l[0])));
        sha_blocks += msg_blocks + 5;

        JacPt q = jac_mul(g, d);
        JacPt rpt = jac_mul(g, k);
        Fe rx, qx;
        jac_aff_x(rpt, &rx);
        jac_aff_x(q, &qx);
        Fe r = ensure_nz(reduce_n(rx));
        Fe rd = fn_mul(fn_to_m(r), fn_to_m(d));
        Fe s = ensure_nz(fn_from_m(fn_mul(fn_inv(fn_to_m(k)), fn_add(fn_to_m(z), rd))));

        Fe zv = ensure_nz(reduce_n(sha256_msg_blocks(ui, msg_blocks)));
        sha_blocks += msg_blocks + 1;
        int ok = ecdsa_verify(zv, q, r, s);
        if (ok) verified++; else rejected++;
        digest = fnv_u32(fnv_fe(fnv_fe(fnv_fe(fnv_fe(digest, zv), qx), r), s), (uint32_t)ok);

        if ((i & 3) == 3) {
            Fe s_bad = s;
            s_bad.l[0] ^= 1ULL;
            if (fe_is_zero(s_bad)) s_bad.l[0] = 2ULL;
            Fe zt = ensure_nz(reduce_n(sha256_msg_blocks(ui, msg_blocks)));
            sha_blocks += msg_blocks + 1;
            int bad_ok = ecdsa_verify(zt, q, r, s_bad);
            if (bad_ok) verified++; else rejected++;
            digest = fnv_u32(digest, (uint32_t)(bad_ok ? 1u : 2u));
        }
        last_qx = qx;
        last_r = r;
    }

    int n_verifies = verified + rejected;
    printf("crypto_ecdsa_sha256_batch scale=%d sigs=%d verifies=%d sha_blocks=%d\n",
           scale, n_sigs, n_verifies, sha_blocks);
    printf("result verified=%d rejected=%d last_qx=", verified, rejected);
    print_fe_hex(last_qx);
    printf(" last_r=");
    print_fe_hex(last_r);
    printf(" fnv64=%08x%08x\n", digest.hi, digest.lo);
    return 0;
}
