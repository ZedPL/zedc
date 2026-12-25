/*
 * CleverNet-Spec TLS 1.3 AES-128-GCM / GHASH Record-Layer Benchmark (C99).
 *
 * Exercises FIPS 197 AES-128 key schedule & block cipher, NIST SP 800-38D
 * 4-bit Shoup GHASH & GCTR, RFC 8446 Section 5.2/5.3 TLSInnerPlaintext
 * padding/unpadding, 5-byte TLSCiphertext AAD, per-record nonce XOR,
 * 8 multiplexed streams with periodic TLS 1.3 KeyUpdate epoch rotations,
 * round-trip decryption/tag verification, and tamper-rejection checks.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    NUM_STREAMS = 8,
    RECORDS_PER_SCALE = 512,
    KEY_UPDATE_INTERVAL = 32,
    MAX_INNER = 528
};

static uint64_t fnv_step(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * 0x100000001b3ULL;
}

static uint64_t fnv_u32_be(uint64_t h, uint32_t w) {
    h = fnv_step(h, (uint8_t)((w >> 24) & 0xFFu));
    h = fnv_step(h, (uint8_t)((w >> 16) & 0xFFu));
    h = fnv_step(h, (uint8_t)((w >> 8) & 0xFFu));
    return fnv_step(h, (uint8_t)(w & 0xFFu));
}

static uint64_t fnv_buf(uint64_t h, const uint8_t *buf, int len) {
    for (int i = 0; i < len; i++) {
        h = fnv_step(h, buf[i]);
    }
    return h;
}

static uint32_t xtime(uint32_t a) {
    return ((a << 1) ^ ((a >> 7) * 0x1bu)) & 0xFFu;
}

static uint32_t gf_mul(uint32_t a, uint32_t b) {
    uint32_t p = 0;
    for (int i = 0; i < 8; i++) {
        p ^= (b & 1u) * a;
        a = xtime(a);
        b >>= 1;
    }
    return p;
}

static uint32_t gf_sq(uint32_t a) {
    uint32_t t0 = (a & 1u) ^ (((a >> 1) & 1u) * 4u);
    uint32_t t1 = (((a >> 2) & 1u) * 16u) ^ (((a >> 3) & 1u) * 64u);
    uint32_t t2 = (((a >> 4) & 1u) * 27u) ^ (((a >> 5) & 1u) * 108u);
    uint32_t t3 = (((a >> 6) & 1u) * 171u) ^ (((a >> 7) & 1u) * 154u);
    return t0 ^ t1 ^ t2 ^ t3;
}

static uint32_t rotl8(uint32_t v, int n) {
    return ((v << n) | (v >> (8 - n))) & 0xFFu;
}

static void build_sbox(uint32_t sbox[256]) {
    for (uint32_t x = 0; x < 256; x++) {
        uint32_t x3 = gf_mul(gf_sq(x), x);
        uint32_t x6 = gf_sq(x3);
        uint32_t x15 = gf_mul(gf_sq(x6), x3);
        uint32_t inv = gf_sq(gf_mul(gf_mul(gf_sq(gf_sq(gf_sq(x15))), x6), x));
        uint32_t t = inv ^ rotl8(inv, 1) ^ rotl8(inv, 2) ^ rotl8(inv, 3) ^ rotl8(inv, 4) ^ 0x63u;
        sbox[x] = t;
    }
}

static void build_rtab(uint32_t rtab[16]) {
    for (uint32_t k = 0; k < 16; k++) {
        uint32_t r = 0;
        if (k & 8u) r ^= 0xE1000000u;
        if (k & 4u) r ^= 0x70800000u;
        if (k & 2u) r ^= 0x38400000u;
        if (k & 1u) r ^= 0x1C200000u;
        rtab[k] = r;
    }
}

static uint32_t pack4(uint32_t b0, uint32_t b1, uint32_t b2, uint32_t b3) {
    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;
}

static uint32_t load_w(const uint8_t *buf, int len, int p) {
    uint32_t b0 = (p < len) ? buf[p] : 0u;
    uint32_t b1 = (p + 1 < len) ? buf[p + 1] : 0u;
    uint32_t b2 = (p + 2 < len) ? buf[p + 2] : 0u;
    uint32_t b3 = (p + 3 < len) ? buf[p + 3] : 0u;
    return pack4(b0, b1, b2, b3);
}

static uint32_t sub_word(const uint32_t sbox[256], uint32_t w) {
    return pack4(
        sbox[(w >> 24) & 0xFFu],
        sbox[(w >> 16) & 0xFFu],
        sbox[(w >> 8) & 0xFFu],
        sbox[w & 0xFFu]
    );
}

static uint32_t shift_col(uint32_t w0, uint32_t w1, uint32_t w2, uint32_t w3, int do_mix) {
    uint32_t r0 = (w0 >> 24) & 0xFFu;
    uint32_t r1 = (w1 >> 16) & 0xFFu;
    uint32_t r2 = (w2 >> 8) & 0xFFu;
    uint32_t r3 = w3 & 0xFFu;
    if (!do_mix) {
        return pack4(r0, r1, r2, r3);
    }
    uint32_t t = r0 ^ r1 ^ r2 ^ r3;
    return pack4(
        r0 ^ t ^ xtime(r0 ^ r1),
        r1 ^ t ^ xtime(r1 ^ r2),
        r2 ^ t ^ xtime(r2 ^ r3),
        r3 ^ t ^ xtime(r3 ^ r0)
    );
}

static void aes128_expand_key(const uint32_t sbox[256], uint32_t k0, uint32_t k1, uint32_t k2,
                              uint32_t k3, uint32_t *rk) {
    rk[0] = k0;
    rk[1] = k1;
    rk[2] = k2;
    rk[3] = k3;
    uint32_t rcon = 1u;
    for (int i = 4; i < 44; i++) {
        uint32_t t = rk[i - 1];
        if ((i & 3) == 0) {
            uint32_t rot = (t << 8) | (t >> 24);
            t = sub_word(sbox, rot) ^ (rcon << 24);
            rcon = xtime(rcon);
        }
        rk[i] = rk[i - 4] ^ t;
    }
}

static void aes128_encrypt(const uint32_t sbox[256], const uint32_t *rk,
                           uint32_t in0, uint32_t in1, uint32_t in2, uint32_t in3,
                           uint32_t out[4]) {
    uint32_t s0 = in0 ^ rk[0];
    uint32_t s1 = in1 ^ rk[1];
    uint32_t s2 = in2 ^ rk[2];
    uint32_t s3 = in3 ^ rk[3];
    for (int r = 0; r < 10; r++) {
        uint32_t a = sub_word(sbox, s0);
        uint32_t b = sub_word(sbox, s1);
        uint32_t c = sub_word(sbox, s2);
        uint32_t d = sub_word(sbox, s3);
        int k = (r + 1) * 4;
        int dm = (r < 9);
        s0 = shift_col(a, b, c, d, dm) ^ rk[k];
        s1 = shift_col(b, c, d, a, dm) ^ rk[k + 1];
        s2 = shift_col(c, d, a, b, dm) ^ rk[k + 2];
        s3 = shift_col(d, a, b, c, dm) ^ rk[k + 3];
    }
    out[0] = s0;
    out[1] = s1;
    out[2] = s2;
    out[3] = s3;
}

static void gf128_mul_x(uint32_t v[4]) {
    uint32_t lsb = v[3] & 1u;
    v[3] = (v[3] >> 1) | ((v[2] & 1u) << 31);
    v[2] = (v[2] >> 1) | ((v[1] & 1u) << 31);
    v[1] = (v[1] >> 1) | ((v[0] & 1u) << 31);
    v[0] = (v[0] >> 1) ^ (lsb * 0xE1000000u);
}

static void shoup_build_table(uint32_t h0, uint32_t h1, uint32_t h2, uint32_t h3, uint32_t *tab) {
    uint32_t b8[4] = {h0, h1, h2, h3};
    uint32_t b4[4] = {h0, h1, h2, h3};
    gf128_mul_x(b4);
    uint32_t b2[4] = {b4[0], b4[1], b4[2], b4[3]};
    gf128_mul_x(b2);
    uint32_t b1[4] = {b2[0], b2[1], b2[2], b2[3]};
    gf128_mul_x(b1);
    for (int k = 0; k < 16; k++) {
        uint32_t z0 = 0, z1 = 0, z2 = 0, z3 = 0;
        if (k & 8) { z0 ^= b8[0]; z1 ^= b8[1]; z2 ^= b8[2]; z3 ^= b8[3]; }
        if (k & 4) { z0 ^= b4[0]; z1 ^= b4[1]; z2 ^= b4[2]; z3 ^= b4[3]; }
        if (k & 2) { z0 ^= b2[0]; z1 ^= b2[1]; z2 ^= b2[2]; z3 ^= b2[3]; }
        if (k & 1) { z0 ^= b1[0]; z1 ^= b1[1]; z2 ^= b1[2]; z3 ^= b1[3]; }
        tab[k * 4 + 0] = z0;
        tab[k * 4 + 1] = z1;
        tab[k * 4 + 2] = z2;
        tab[k * 4 + 3] = z3;
    }
}

static void gf128_mul_shoup(uint32_t x0, uint32_t x1, uint32_t x2, uint32_t x3,
                            const uint32_t *tab, const uint32_t rtab[16], uint32_t out[4]) {
    uint32_t z0 = 0, z1 = 0, z2 = 0, z3 = 0;
    for (int i = 31; i >= 0; i--) {
        uint32_t w = (i < 8) ? x0 : (i < 16) ? x1 : (i < 24) ? x2 : x3;
        int sh = (7 - (i & 7)) * 4;
        uint32_t nib = (w >> sh) & 15u;
        z0 ^= tab[nib * 4 + 0];
        z1 ^= tab[nib * 4 + 1];
        z2 ^= tab[nib * 4 + 2];
        z3 ^= tab[nib * 4 + 3];
        if (i > 0) {
            uint32_t low = z3 & 15u;
            z3 = (z3 >> 4) | ((z2 & 15u) << 28);
            z2 = (z2 >> 4) | ((z1 & 15u) << 28);
            z1 = (z1 >> 4) | ((z0 & 15u) << 28);
            z0 = (z0 >> 4) ^ rtab[low];
        }
    }
    out[0] = z0;
    out[1] = z1;
    out[2] = z2;
    out[3] = z3;
}

static void ghash_buf(uint32_t y[4], const uint32_t *tab, const uint32_t rtab[16],
                      const uint8_t *buf, int len) {
    int nblks = (len + 15) / 16;
    for (int bi = 0; bi < nblks; bi++) {
        int p = bi * 16;
        uint32_t x0 = y[0] ^ load_w(buf, len, p);
        uint32_t x1 = y[1] ^ load_w(buf, len, p + 4);
        uint32_t x2 = y[2] ^ load_w(buf, len, p + 8);
        uint32_t x3 = y[3] ^ load_w(buf, len, p + 12);
        gf128_mul_shoup(x0, x1, x2, x3, tab, rtab, y);
    }
}

static void gcm_tag(const uint32_t sbox[256], const uint32_t *rk, const uint32_t *tab,
                    const uint32_t rtab[16], uint32_t n0, uint32_t n1, uint32_t n2,
                    const uint8_t *aad, const uint8_t *ct, int ct_len, uint32_t tag[4]) {
    uint32_t y[4] = {0, 0, 0, 0};
    ghash_buf(y, tab, rtab, aad, 5);
    ghash_buf(y, tab, rtab, ct, ct_len);
    gf128_mul_shoup(y[0], y[1] ^ 40u, y[2], y[3] ^ (uint32_t)(ct_len * 8), tab, rtab, y);
    uint32_t s[4];
    aes128_encrypt(sbox, rk, n0, n1, n2, 1u, s);
    tag[0] = y[0] ^ s[0];
    tag[1] = y[1] ^ s[1];
    tag[2] = y[2] ^ s[2];
    tag[3] = y[3] ^ s[3];
}

static void aes128_ctr_xor(const uint32_t sbox[256], const uint32_t *rk,
                           uint32_t n0, uint32_t n1, uint32_t n2,
                           const uint8_t *inp, uint8_t *out, int len) {
    int nblks = (len + 15) / 16;
    for (int bi = 0; bi < nblks; bi++) {
        uint32_t ks[4];
        aes128_encrypt(sbox, rk, n0, n1, n2, (uint32_t)(bi + 2), ks);
        int base = bi * 16;
        int lim = (base + 16 < len) ? 16 : (len - base);
        for (int j = 0; j < lim; j++) {
            uint32_t w = ks[j >> 2];
            uint8_t kb = (uint8_t)((w >> ((3 - (j & 3)) * 8)) & 0xFFu);
            out[base + j] = inp[base + j] ^ kb;
        }
    }
}

typedef struct {
    uint32_t sbox[256];
    uint32_t rtab[16];
    uint32_t rks[NUM_STREAMS * 44];
    uint32_t gh_tabs[NUM_STREAMS * 64];
    uint32_t ivs[NUM_STREAMS * 3];
    uint32_t seqs[NUM_STREAMS];
    uint32_t epochs[NUM_STREAMS];
    uint8_t pt[MAX_INNER];
    uint8_t ct[MAX_INNER];
    uint8_t dec[MAX_INNER];
    uint8_t aad[5];
    int64_t records_ok;
    int64_t tags_ok;
    int64_t tamper_rejected;
    int64_t key_updates;
    int64_t bytes_sealed;
    int64_t bytes_payload;
    uint64_t fnv64;
} TlsState;

static void stream_install_key(TlsState *st, int s, uint32_t k0, uint32_t k1, uint32_t k2,
                               uint32_t k3, uint32_t iv0, uint32_t iv1, uint32_t iv2) {
    uint32_t *rk = &st->rks[s * 44];
    aes128_expand_key(st->sbox, k0, k1, k2, k3, rk);
    uint32_t h[4];
    aes128_encrypt(st->sbox, rk, 0u, 0u, 0u, 0u, h);
    shoup_build_table(h[0], h[1], h[2], h[3], &st->gh_tabs[s * 64]);
    st->ivs[s * 3 + 0] = iv0;
    st->ivs[s * 3 + 1] = iv1;
    st->ivs[s * 3 + 2] = iv2;
    st->seqs[s] = 0u;
}

static void tls13_key_update(TlsState *st, int s) {
    uint32_t next_ep = st->epochs[s] + 1u;
    const uint32_t *old_rk = &st->rks[s * 44];
    uint32_t nk[4], niv[4];
    aes128_encrypt(st->sbox, old_rk, 0x544C5331u, 0x334B5550u, (uint32_t)s, next_ep, nk);
    aes128_encrypt(st->sbox, old_rk, 0x544C5331u, 0x33495655u, (uint32_t)s, next_ep, niv);
    stream_install_key(st, s, nk[0], nk[1], nk[2], nk[3], niv[0], niv[1], niv[2]);
    st->epochs[s] = next_ep;
    st->key_updates += 1;
}

static void step_record(TlsState *st, int rec) {
    int s = rec & 7;
    if (st->seqs[s] >= (uint32_t)KEY_UPDATE_INTERVAL) {
        tls13_key_update(st, s);
    }
    int pay_len = 64 * (1 + ((rec + s) & 7));
    int pad_len = (rec * 5 + s * 3) & 15;
    uint8_t ctype = (rec % 11 == 0) ? 22u : ((rec % 29 == 0) ? 21u : 23u);
    int inner_len = pay_len + 1 + pad_len;
    uint32_t ep = st->epochs[s];
    for (int i = 0; i < pay_len; i++) {
        uint32_t v = (uint32_t)(i * 73 + rec * 131 + s * 29 + (int)ep * 17) ^ (uint32_t)(i >> 2);
        st->pt[i] = (uint8_t)(v & 0xFFu);
    }
    st->pt[pay_len] = ctype;
    for (int i = 0; i < pad_len; i++) {
        st->pt[pay_len + 1 + i] = 0u;
    }
    int rec_len = inner_len + 16;
    st->aad[0] = 23u;
    st->aad[1] = 3u;
    st->aad[2] = 3u;
    st->aad[3] = (uint8_t)((rec_len >> 8) & 0xFFu);
    st->aad[4] = (uint8_t)(rec_len & 0xFFu);

    uint32_t seq = st->seqs[s];
    uint32_t n0 = st->ivs[s * 3 + 0];
    uint32_t n1 = st->ivs[s * 3 + 1];
    uint32_t n2 = st->ivs[s * 3 + 2] ^ seq;
    const uint32_t *rk = &st->rks[s * 44];
    const uint32_t *tab = &st->gh_tabs[s * 64];

    aes128_ctr_xor(st->sbox, rk, n0, n1, n2, st->pt, st->ct, inner_len);
    uint32_t tag[4], vtag[4];
    gcm_tag(st->sbox, rk, tab, st->rtab, n0, n1, n2, st->aad, st->ct, inner_len, tag);
    gcm_tag(st->sbox, rk, tab, st->rtab, n0, n1, n2, st->aad, st->ct, inner_len, vtag);
    uint32_t tdiff = (tag[0] ^ vtag[0]) | (tag[1] ^ vtag[1]) | (tag[2] ^ vtag[2]) | (tag[3] ^ vtag[3]);

    aes128_ctr_xor(st->sbox, rk, n0, n1, n2, st->ct, st->dec, inner_len);
    int pt_match = 1;
    for (int i = 0; i < inner_len; i++) {
        if (st->dec[i] != st->pt[i]) pt_match = 0;
    }
    int end_idx = inner_len - 1;
    while (end_idx > 0 && st->dec[end_idx] == 0u) {
        end_idx--;
    }
    uint8_t dec_ctype = st->dec[end_idx];
    int dec_pay_len = end_idx;

    if ((rec & 15) == 0) {
        uint32_t bad_tag[4];
        if ((rec & 16) == 0) {
            int pos = rec % inner_len;
            st->ct[pos] ^= 1u;
            gcm_tag(st->sbox, rk, tab, st->rtab, n0, n1, n2, st->aad, st->ct, inner_len, bad_tag);
            st->ct[pos] ^= 1u;
        } else {
            st->aad[4] ^= 1u;
            gcm_tag(st->sbox, rk, tab, st->rtab, n0, n1, n2, st->aad, st->ct, inner_len, bad_tag);
            st->aad[4] ^= 1u;
        }
        uint32_t bdiff = (tag[0] ^ bad_tag[0]) | (tag[1] ^ bad_tag[1]) |
                         (tag[2] ^ bad_tag[2]) | (tag[3] ^ bad_tag[3]);
        if (bdiff != 0u) {
            st->tamper_rejected += 1;
        }
    }

    if (tdiff == 0u) st->tags_ok += 1;
    if (tdiff == 0u && pt_match && dec_ctype == ctype && dec_pay_len == pay_len) {
        st->records_ok += 1;
    }
    st->bytes_sealed += inner_len;
    st->bytes_payload += pay_len;
    st->seqs[s] = seq + 1u;

    uint64_t h = st->fnv64;
    h = fnv_u32_be(h, tag[0]);
    h = fnv_u32_be(h, tag[1]);
    h = fnv_u32_be(h, tag[2]);
    h = fnv_u32_be(h, tag[3]);
    h = fnv_step(h, dec_ctype);
    h = fnv_u32_be(h, (uint32_t)dec_pay_len);
    h = fnv_buf(h, st->ct, inner_len);
    st->fnv64 = h;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    long v = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        v = v * 10 + (s[i] - '0');
        if (v > 1000000) return def_val;
    }
    return (v > 0) ? (int)v : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_records = scale * RECORDS_PER_SCALE;
    TlsState *st = (TlsState *)calloc(1, sizeof(TlsState));
    if (!st) return 1;
    build_sbox(st->sbox);
    build_rtab(st->rtab);
    for (int s = 0; s < NUM_STREAMS; s++) {
        uint8_t kb[16], ivb[12];
        for (int i = 0; i < 16; i++) kb[i] = (uint8_t)((s * 41 + i * 37 + 19) & 0xFF);
        for (int i = 0; i < 12; i++) ivb[i] = (uint8_t)((s * 23 + i * 53 + 7) & 0xFF);
        stream_install_key(
            st, s,
            load_w(kb, 16, 0), load_w(kb, 16, 4), load_w(kb, 16, 8), load_w(kb, 16, 12),
            load_w(ivb, 12, 0), load_w(ivb, 12, 4), load_w(ivb, 12, 8)
        );
    }
    st->fnv64 = 0xcbf29ce484222325ULL;
    for (int rec = 0; rec < total_records; rec++) {
        step_record(st, rec);
    }
    printf(
        "clevernet_tls13_gcm scale=%d records=%d streams=%d key_update_interval=%d cipher=TLS_AES_128_GCM_SHA256\n"
        "result records_ok=%lld tags_verified=%lld tamper_rejected=%lld key_updates=%lld "
        "bytes_sealed=%lld bytes_payload=%lld fnv64=%016llx\n",
        scale, total_records, NUM_STREAMS, KEY_UPDATE_INTERVAL,
        (long long)st->records_ok, (long long)st->tags_ok,
        (long long)st->tamper_rejected, (long long)st->key_updates,
        (long long)st->bytes_sealed, (long long)st->bytes_payload,
        (unsigned long long)st->fnv64
    );
    free(st);
    return 0;
}
