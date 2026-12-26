/*
 * CleverNet TLS 1.3 Record Framing + ChaCha20-Poly1305 AEAD Encrypt/Decrypt
 * + Sequence-Number Nonce Pipeline Benchmark (C99 Reference).
 *
 * Implements RFC 8446 TLS 1.3 record framing (TLSInnerPlaintext with content type
 * and zero padding, 5-byte TLSCiphertext outer header AAD, per-record sequence-number
 * XOR nonce construction, periodic KeyUpdate traffic key/IV epoch rotation with
 * sequence-number reset) paired with exact RFC 8439 ChaCha20-Poly1305 AEAD
 * (20-round 32-bit ChaCha20 keystream + portable 5x26-bit Poly1305 MAC with
 * constant-time conditional reduction mod 2^130 - 5 and constant-time tag verification).
 *
 * Workload (`argv[1]` or `--scale N`, default 1):
 *   - Runs RFC 8439 Section 2.8.2 AEAD self-test once at startup.
 *   - Processes `scale * 4096` deterministic TLS 1.3 records across `scale * 4`
 *     key-update epochs (1024 records/epoch), performing full encrypt, wire framing,
 *     tag verification, decrypt, depadding, plaintext verification, and periodic
 *     1-bit ciphertext tamper rejection negative controls (every 64th record).
 *
 * Bit-exact parity with pure Zed (`net_clevernet_tls13_aead_record_pipe.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const int64_t RECORDS_PER_SCALE = 4096;
static const int64_t RECORDS_PER_EPOCH = 1024;
static const int64_t DEN_321 = 321;
#define MAX_INNER 400
#define MAX_WIRE 421
static const int64_t HDR_LEN = 5;
static const int64_t TAG_LEN = 16;

static const int64_t TLS_CT_ALERT = 21;
static const int64_t TLS_CT_HANDSHAKE = 22;
static const int64_t TLS_CT_APPDATA = 23;
static const int64_t TLS_LEGACY_MAJOR = 3;
static const int64_t TLS_LEGACY_MINOR = 3;

static const uint64_t M32 = 4294967295ULL;
static const uint64_t M27 = 134217727ULL;
static const uint64_t M26 = 67108863ULL;
static const uint64_t POLY_HIBIT = 16777216ULL;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static inline Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static inline Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)h.lo ^ (uv & M32);
    uint64_t xhi = (uint64_t)h.hi ^ ((uv >> 32) & M32);
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & M32);
    out.lo = (uint32_t)(plo & M32);
    return out;
}

static inline int64_t lcg_next(int64_t s) {
    return (((s & 2147483647LL) * 1103515245LL) + 12345LL) & 2147483647LL;
}

static inline uint32_t le32(const uint8_t *b, int64_t off) {
    return ((uint32_t)b[off]) | ((uint32_t)b[off + 1] << 8) |
           ((uint32_t)b[off + 2] << 16) | ((uint32_t)b[off + 3] << 24);
}

static inline void store_le32(uint8_t *b, int64_t off, uint64_t v) {
    uint32_t u = (uint32_t)(v & M32);
    b[off] = (uint8_t)(u & 0xFFU);
    b[off + 1] = (uint8_t)((u >> 8) & 0xFFU);
    b[off + 2] = (uint8_t)((u >> 16) & 0xFFU);
    b[off + 3] = (uint8_t)((u >> 24) & 0xFFU);
}

static inline uint32_t rotl32(uint32_t x, int n) {
    return (x << n) | (x >> (32 - n));
}

static inline void quarter_round(uint32_t *a, uint32_t *b, uint32_t *c, uint32_t *d) {
    *a += *b;
    *d = rotl32(*d ^ *a, 16);
    *c += *d;
    *b = rotl32(*b ^ *c, 12);
    *a += *b;
    *d = rotl32(*d ^ *a, 8);
    *c += *d;
    *b = rotl32(*b ^ *c, 7);
}

static void chacha20_block(
    const uint8_t *key, uint32_t counter, const uint8_t *nonce, uint32_t out_w[16]
) {
    uint32_t s[16];
    s[0] = 0x61707865U;
    s[1] = 0x3320646EU;
    s[2] = 0x79622D32U;
    s[3] = 0x6B206574U;
    s[4] = le32(key, 0);
    s[5] = le32(key, 4);
    s[6] = le32(key, 8);
    s[7] = le32(key, 12);
    s[8] = le32(key, 16);
    s[9] = le32(key, 20);
    s[10] = le32(key, 24);
    s[11] = le32(key, 28);
    s[12] = counter;
    s[13] = le32(nonce, 0);
    s[14] = le32(nonce, 4);
    s[15] = le32(nonce, 8);

    uint32_t x[16];
    for (int i = 0; i < 16; i++) {
        x[i] = s[i];
    }
    for (int r = 0; r < 10; r++) {
        quarter_round(&x[0], &x[4], &x[8], &x[12]);
        quarter_round(&x[1], &x[5], &x[9], &x[13]);
        quarter_round(&x[2], &x[6], &x[10], &x[14]);
        quarter_round(&x[3], &x[7], &x[11], &x[15]);
        quarter_round(&x[0], &x[5], &x[10], &x[15]);
        quarter_round(&x[1], &x[6], &x[11], &x[12]);
        quarter_round(&x[2], &x[7], &x[8], &x[13]);
        quarter_round(&x[3], &x[4], &x[9], &x[14]);
    }
    for (int i = 0; i < 16; i++) {
        out_w[i] = x[i] + s[i];
    }
}

static void chacha20_xor_range(
    const uint8_t *key,
    uint32_t counter,
    const uint8_t *nonce,
    const uint8_t *src,
    int64_t src_off,
    uint8_t *dst,
    int64_t dst_off,
    int64_t nlen
) {
    uint32_t blk = counter;
    int64_t off = 0;
    uint32_t w[16];
    uint8_t ks[64];
    while (off < nlen) {
        chacha20_block(key, blk, nonce, w);
        int64_t rem = nlen - off;
        if (rem >= 64) {
            for (int j = 0; j < 16; j++) {
                uint32_t u = w[j];
                int64_t sp = src_off + off + j * 4;
                int64_t dp = dst_off + off + j * 4;
                dst[dp] = (uint8_t)(src[sp] ^ (u & 0xFFU));
                dst[dp + 1] = (uint8_t)(src[sp + 1] ^ ((u >> 8) & 0xFFU));
                dst[dp + 2] = (uint8_t)(src[sp + 2] ^ ((u >> 16) & 0xFFU));
                dst[dp + 3] = (uint8_t)(src[sp + 3] ^ ((u >> 24) & 0xFFU));
            }
            off += 64;
        } else {
            for (int j = 0; j < 16; j++) {
                store_le32(ks, j * 4, w[j]);
            }
            for (int64_t i = 0; i < rem; i++) {
                dst[dst_off + off + i] = (uint8_t)(src[src_off + off + i] ^ ks[i]);
            }
            off = nlen;
        }
        blk += 1U;
    }
}

static inline uint64_t ct_sel(uint64_t m, uint64_t a, uint64_t b) {
    return a ^ (m & (a ^ b));
}

static void poly_key(const uint8_t *otk, uint64_t rk[5]) {
    uint64_t t0 = (uint64_t)le32(otk, 0);
    uint64_t t1 = (uint64_t)le32(otk, 4);
    uint64_t t2 = (uint64_t)le32(otk, 8);
    uint64_t t3 = (uint64_t)le32(otk, 12);
    rk[0] = t0 & 67108863ULL;
    rk[1] = ((t0 >> 26) | (t1 << 6)) & 67108611ULL;
    rk[2] = ((t1 >> 20) | (t2 << 12)) & 67092735ULL;
    rk[3] = ((t2 >> 14) | (t3 << 18)) & 66076671ULL;
    rk[4] = (t3 >> 8) & 1048575ULL;
}

static void poly_blocks_range(
    const uint64_t rk[5],
    uint64_t h[5],
    const uint8_t *data,
    int64_t data_off,
    int64_t data_len,
    uint64_t hibit
) {
    uint64_t r0 = rk[0] & M26;
    uint64_t r1 = rk[1] & M26;
    uint64_t r2 = rk[2] & M26;
    uint64_t r3 = rk[3] & M26;
    uint64_t r4 = rk[4] & M26;
    uint64_t s1 = r1 * 5ULL;
    uint64_t s2 = r2 * 5ULL;
    uint64_t s3 = r3 * 5ULL;
    uint64_t s4 = r4 * 5ULL;
    uint64_t hb = hibit & POLY_HIBIT;
    uint64_t h0 = h[0] & M27;
    uint64_t h1 = h[1] & M27;
    uint64_t h2 = h[2] & M27;
    uint64_t h3 = h[3] & M27;
    uint64_t h4 = h[4] & M27;
    int64_t off = 0;
    while (off + 16 <= data_len) {
        int64_t p = data_off + off;
        uint64_t b0 = (uint64_t)le32(data, p);
        uint64_t b1 = (uint64_t)le32(data, p + 4);
        uint64_t b2 = (uint64_t)le32(data, p + 8);
        uint64_t b3 = (uint64_t)le32(data, p + 12);
        uint64_t a0 = h0 + (b0 & M26);
        uint64_t a1 = h1 + (((b0 >> 26) | (b1 << 6)) & M26);
        uint64_t a2 = h2 + (((b1 >> 20) | (b2 << 12)) & M26);
        uint64_t a3 = h3 + (((b2 >> 14) | (b3 << 18)) & M26);
        uint64_t a4 = h4 + ((b3 >> 8) | hb);
        uint64_t d0 = a0 * r0 + a1 * s4 + a2 * s3 + a3 * s2 + a4 * s1;
        uint64_t d1 = a0 * r1 + a1 * r0 + a2 * s4 + a3 * s3 + a4 * s2 + (d0 >> 26);
        uint64_t d2 = a0 * r2 + a1 * r1 + a2 * r0 + a3 * s4 + a4 * s3 + (d1 >> 26);
        uint64_t d3 = a0 * r3 + a1 * r2 + a2 * r1 + a3 * r0 + a4 * s4 + (d2 >> 26);
        uint64_t d4 = a0 * r4 + a1 * r3 + a2 * r2 + a3 * r1 + a4 * r0 + (d3 >> 26);
        uint64_t o0 = (d0 & M26) + (d4 >> 26) * 5ULL;
        h0 = o0 & M26;
        h1 = (d1 & M26) + (o0 >> 26);
        h2 = d2 & M26;
        h3 = d3 & M26;
        h4 = d4 & M26;
        off += 16;
    }
    h[0] = h0;
    h[1] = h1;
    h[2] = h2;
    h[3] = h3;
    h[4] = h4;
}

static void poly_feed_pad16(
    const uint64_t rk[5], uint64_t h[5], const uint8_t *data, int64_t data_off, int64_t data_len
) {
    poly_blocks_range(rk, h, data, data_off, data_len, POLY_HIBIT);
    int64_t rem = data_len & 15;
    if (rem != 0) {
        uint8_t tail[16];
        int64_t base = data_off + data_len - rem;
        for (int64_t i = 0; i < 16; i++) {
            tail[i] = (i < rem) ? data[base + i] : 0U;
        }
        poly_blocks_range(rk, h, tail, 0, 16, POLY_HIBIT);
    }
}

static void poly_finish(const uint64_t h[5], const uint8_t *otk, uint8_t *tag, int64_t tag_off) {
    uint64_t a0 = h[0] & M27;
    uint64_t a1 = h[1] & M27;
    uint64_t a2 = h[2] & M27;
    uint64_t a3 = h[3] & M27;
    uint64_t a4 = h[4] & M27;
    uint64_t t2 = a2 + (a1 >> 26);
    uint64_t t3 = a3 + (t2 >> 26);
    uint64_t t4 = a4 + (t3 >> 26);
    uint64_t t0 = a0 + (t4 >> 26) * 5ULL;
    uint64_t t1 = (a1 & M26) + (t0 >> 26);
    uint64_t u2 = (t2 & M26) + (t1 >> 26);
    uint64_t u3 = (t3 & M26) + (u2 >> 26);
    uint64_t u4 = (t4 & M26) + (u3 >> 26);
    uint64_t h0 = t0 & M26;
    uint64_t h1 = t1 & M26;
    uint64_t h2 = u2 & M26;
    uint64_t h3 = u3 & M26;
    uint64_t h4 = u4;

    uint64_t g0 = h0 + 5ULL;
    uint64_t g1 = h1 + (g0 >> 26);
    uint64_t g2 = h2 + (g1 >> 26);
    uint64_t g3 = h3 + (g2 >> 26);
    uint64_t g4 = h4 + (g3 >> 26);
    uint64_t m = (g4 >> 26) * M26;
    uint64_t k0 = ct_sel(m, h0, g0 & M26);
    uint64_t k1 = ct_sel(m, h1, g1 & M26);
    uint64_t k2 = ct_sel(m, h2, g2 & M26);
    uint64_t k3 = ct_sel(m, h3, g3 & M26);
    uint64_t k4 = ct_sel(m, h4, g4 & M26);

    uint64_t f0 = ((k0 | (k1 << 26)) & M32) + (uint64_t)le32(otk, 16);
    uint64_t f1 = (f0 >> 32) + (((k1 >> 6) | (k2 << 20)) & M32) + (uint64_t)le32(otk, 20);
    uint64_t f2 = (f1 >> 32) + (((k2 >> 12) | (k3 << 14)) & M32) + (uint64_t)le32(otk, 24);
    uint64_t f3 = (f2 >> 32) + (((k3 >> 18) | (k4 << 8)) & M32) + (uint64_t)le32(otk, 28);
    store_le32(tag, tag_off, f0);
    store_le32(tag, tag_off + 4, f1);
    store_le32(tag, tag_off + 8, f2);
    store_le32(tag, tag_off + 12, f3);
}

static void poly1305_aead_tag_range(
    const uint8_t *key,
    const uint8_t *nonce,
    const uint8_t *aad,
    int64_t aad_off,
    int64_t aad_len,
    const uint8_t *ct,
    int64_t ct_off,
    int64_t ct_len,
    uint8_t *tag,
    int64_t tag_off
) {
    uint8_t zeros32[32] = {0};
    uint8_t otk[32];
    chacha20_xor_range(key, 0U, nonce, zeros32, 0, otk, 0, 32);
    uint64_t rk[5];
    poly_key(otk, rk);
    uint64_t h[5] = {0, 0, 0, 0, 0};
    poly_feed_pad16(rk, h, aad, aad_off, aad_len);
    poly_feed_pad16(rk, h, ct, ct_off, ct_len);
    uint8_t lens[16] = {0};
    store_le32(lens, 0, (uint64_t)aad_len);
    store_le32(lens, 8, (uint64_t)ct_len);
    poly_blocks_range(rk, h, lens, 0, 16, POLY_HIBIT);
    poly_finish(h, otk, tag, tag_off);
}

static int ct_range_eq(
    const uint8_t *a, int64_t a_off, const uint8_t *b, int64_t b_off, int64_t nlen
) {
    uint32_t diff = 0U;
    for (int64_t i = 0; i < nlen; i++) {
        diff |= (uint32_t)(a[a_off + i] ^ b[b_off + i]);
    }
    return diff == 0U;
}

static void build_tls13_nonce(const uint8_t *iv, int64_t seq, uint8_t *nonce) {
    nonce[0] = iv[0];
    nonce[1] = iv[1];
    nonce[2] = iv[2];
    nonce[3] = iv[3];
    nonce[4] = (uint8_t)(iv[4] ^ (uint8_t)((seq >> 56) & 0xFF));
    nonce[5] = (uint8_t)(iv[5] ^ (uint8_t)((seq >> 48) & 0xFF));
    nonce[6] = (uint8_t)(iv[6] ^ (uint8_t)((seq >> 40) & 0xFF));
    nonce[7] = (uint8_t)(iv[7] ^ (uint8_t)((seq >> 32) & 0xFF));
    nonce[8] = (uint8_t)(iv[8] ^ (uint8_t)((seq >> 24) & 0xFF));
    nonce[9] = (uint8_t)(iv[9] ^ (uint8_t)((seq >> 16) & 0xFF));
    nonce[10] = (uint8_t)(iv[10] ^ (uint8_t)((seq >> 8) & 0xFF));
    nonce[11] = (uint8_t)(iv[11] ^ (uint8_t)(seq & 0xFF));
}

static void init_traffic_keys(uint8_t key[32], uint8_t iv[12]) {
    uint8_t seed_key[32];
    uint8_t seed_nonce[12];
    uint8_t zeros44[44] = {0};
    uint8_t out44[44];
    for (int i = 0; i < 32; i++) {
        seed_key[i] = (uint8_t)((16 + i * 7) & 0xFF);
    }
    for (int i = 0; i < 12; i++) {
        seed_nonce[i] = (uint8_t)((96 + i * 11) & 0xFF);
    }
    chacha20_xor_range(seed_key, 1U, seed_nonce, zeros44, 0, out44, 0, 44);
    for (int i = 0; i < 32; i++) {
        key[i] = out44[i];
    }
    for (int i = 0; i < 12; i++) {
        iv[i] = out44[32 + i];
    }
}

static void derive_next_keys(uint8_t key[32], uint8_t iv[12], int64_t epoch) {
    uint8_t zeros44[44] = {0};
    uint8_t out44[44];
    chacha20_xor_range(key, (uint32_t)((epoch + 1) & 0xFFFFFFFFLL), iv, zeros44, 0, out44, 0, 44);
    for (int i = 0; i < 32; i++) {
        key[i] = out44[i];
    }
    for (int i = 0; i < 12; i++) {
        iv[i] = out44[32 + i];
    }
}

static int run_rfc8439_selftest(void) {
    uint8_t key[32];
    for (int i = 0; i < 32; i++) {
        key[i] = (uint8_t)(0x80 + i);
    }
    const uint8_t nonce[12] = {
        0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47
    };
    const uint8_t aad[12] = {
        0x50, 0x51, 0x52, 0x53, 0xC0, 0xC1, 0xC2, 0xC3, 0xC4, 0xC5, 0xC6, 0xC7
    };
    const char *pt_str =
        "Ladies and Gentlemen of the class of '99: If I could offer you only one "
        "tip for the future, sunscreen would be it.";
    int64_t pt_len = 114;
    uint8_t pt[114];
    uint8_t ct[114];
    uint8_t dec[114];
    uint8_t tag[16];
    for (int64_t i = 0; i < pt_len; i++) {
        pt[i] = (uint8_t)pt_str[i];
    }
    const uint8_t exp_tag[16] = {
        0x1A, 0xE1, 0x0B, 0x59, 0x4F, 0x09, 0xE2, 0x6A,
        0x7E, 0x90, 0x2E, 0xCB, 0xD0, 0x60, 0x06, 0x91
    };
    chacha20_xor_range(key, 1U, nonce, pt, 0, ct, 0, pt_len);
    poly1305_aead_tag_range(key, nonce, aad, 0, 12, ct, 0, pt_len, tag, 0);
    chacha20_xor_range(key, 1U, nonce, ct, 0, dec, 0, pt_len);
    return ct_range_eq(tag, 0, exp_tag, 0, 16) && ct_range_eq(dec, 0, pt, 0, pt_len);
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p != '\0'; p++) {
        if (*p < '0' || *p > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (*p - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return (acc > 0) ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_records = scale * RECORDS_PER_SCALE;
    int64_t n_epochs = scale * (RECORDS_PER_SCALE / RECORDS_PER_EPOCH);
    int64_t rfc_ok = run_rfc8439_selftest() ? 1 : 0;

    uint8_t key[32];
    uint8_t iv[12];
    init_traffic_keys(key, iv);

    uint8_t plain[MAX_INNER];
    uint8_t inner[MAX_INNER];
    uint8_t wire[MAX_WIRE];
    uint8_t dec[MAX_INNER];
    uint8_t nonce[12];
    uint8_t rx_nonce[12];
    uint8_t rx_tag[16];
    uint8_t bad_tag[16];

    int64_t ep = 0;
    int64_t seq = 0;
    int64_t rng = 135792468LL;
    int64_t plain_bytes = 0;
    int64_t wire_bytes = 0;
    int64_t app_recs = 0;
    int64_t hs_recs = 0;
    int64_t alert_recs = 0;
    int64_t tag_ok = 0;
    int64_t plain_ok = 0;
    int64_t tamper_tested = 0;
    int64_t tamper_rej = 0;
    Hash64 h = fnv_init();

    for (int64_t rec = 0; rec < n_records; rec++) {
        if (rec > 0 && (rec & 1023) == 0) {
            ep += 1;
            derive_next_keys(key, iv, ep);
            seq = 0;
        }
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        int64_t plain_len = 64 + (((r1 >> 8) & 65535LL) % DEN_321);
        int64_t pad_len = (r2 >> 16) & 15LL;
        int64_t inner_type = TLS_CT_APPDATA;
        if ((rec & 511) == 511) {
            inner_type = TLS_CT_ALERT;
            alert_recs += 1;
        } else if ((rec & 127) == 0) {
            inner_type = TLS_CT_HANDSHAKE;
            hs_recs += 1;
        } else {
            app_recs += 1;
        }

        int64_t seed_byte = r2 & 255LL;
        int64_t rec_mix = rec * 13 + ep * 7;
        for (int64_t i = 0; i < plain_len; i++) {
            uint8_t b = (uint8_t)(((i * 37 + seed_byte) ^ rec_mix) & 255LL);
            plain[i] = b;
            inner[i] = b;
        }
        inner[plain_len] = (uint8_t)inner_type;
        int64_t inner_len = plain_len + 1 + pad_len;
        for (int64_t i = plain_len + 1; i < inner_len; i++) {
            inner[i] = 0U;
        }

        int64_t enc_len = inner_len + TAG_LEN;
        wire[0] = (uint8_t)TLS_CT_APPDATA;
        wire[1] = (uint8_t)TLS_LEGACY_MAJOR;
        wire[2] = (uint8_t)TLS_LEGACY_MINOR;
        wire[3] = (uint8_t)((enc_len >> 8) & 255LL);
        wire[4] = (uint8_t)(enc_len & 255LL);

        build_tls13_nonce(iv, seq, nonce);
        chacha20_xor_range(key, 1U, nonce, inner, 0, wire, HDR_LEN, inner_len);
        poly1305_aead_tag_range(
            key, nonce, wire, 0, HDR_LEN, wire, HDR_LEN, inner_len, wire, HDR_LEN + inner_len
        );

        int64_t rx_enc_len = ((int64_t)wire[3] << 8) | (int64_t)wire[4];
        int hdr_ok = (wire[0] == (uint8_t)TLS_CT_APPDATA) &&
                     (wire[1] == (uint8_t)TLS_LEGACY_MAJOR) &&
                     (wire[2] == (uint8_t)TLS_LEGACY_MINOR) &&
                     (rx_enc_len == enc_len) && (rx_enc_len >= TAG_LEN + 1);

        build_tls13_nonce(iv, seq, rx_nonce);
        poly1305_aead_tag_range(
            key, rx_nonce, wire, 0, HDR_LEN, wire, HDR_LEN, inner_len, rx_tag, 0
        );
        int t_ok = hdr_ok && ct_range_eq(rx_tag, 0, wire, HDR_LEN + inner_len, TAG_LEN);
        if (t_ok) {
            tag_ok += 1;
        }

        chacha20_xor_range(key, 1U, rx_nonce, wire, HDR_LEN, dec, 0, inner_len);
        int64_t nz = inner_len - 1;
        while (nz > 0 && dec[nz] == 0U) {
            nz -= 1;
        }
        int64_t dec_type = (int64_t)dec[nz];
        int64_t dec_plain_len = nz;
        int p_ok = (dec_type == inner_type) && (dec_plain_len == plain_len) &&
                   ct_range_eq(dec, 0, plain, 0, plain_len);
        if (p_ok) {
            plain_ok += 1;
        }

        if ((rec & 63) == 63) {
            tamper_tested += 1;
            int64_t flip_pos = HDR_LEN + (rec & 31);
            wire[flip_pos] ^= 1U;
            poly1305_aead_tag_range(
                key, rx_nonce, wire, 0, HDR_LEN, wire, HDR_LEN, inner_len, bad_tag, 0
            );
            if (!ct_range_eq(bad_tag, 0, wire, HDR_LEN + inner_len, TAG_LEN)) {
                tamper_rej += 1;
            }
            wire[flip_pos] ^= 1U;
        }

        h = fnv_step(h, seq);
        h = fnv_step(h, inner_type);
        h = fnv_step(h, plain_len);
        h = fnv_step(h, enc_len);
        h = fnv_step(h, (int64_t)le32(wire, HDR_LEN + inner_len));
        h = fnv_step(h, (int64_t)le32(wire, HDR_LEN + inner_len + 12));
        h = fnv_step(h, (int64_t)dec[0]);
        h = fnv_step(h, (int64_t)dec[plain_len - 1]);

        plain_bytes += plain_len;
        wire_bytes += HDR_LEN + enc_len;
        seq += 1;
        rng = r2;
    }

    h = fnv_step(h, plain_bytes);
    h = fnv_step(h, wire_bytes);
    h = fnv_step(h, tag_ok);
    h = fnv_step(h, plain_ok);
    h = fnv_step(h, tamper_rej);

    int ok = (rfc_ok == 1) && (tag_ok == n_records) && (plain_ok == n_records) &&
             (tamper_rej == tamper_tested);

    printf(
        "net_clevernet_tls13_aead_record_pipe scale=%" PRId64 " records=%" PRId64
        " epochs=%" PRId64 " plain_bytes=%" PRId64 " wire_bytes=%" PRId64
        " app_recs=%" PRId64 " hs_recs=%" PRId64 " alert_recs=%" PRId64
        " rfc_ok=%" PRId64 "/1 tag_ok=%" PRId64 "/%" PRId64
        " plain_ok=%" PRId64 "/%" PRId64 " tamper_rej=%" PRId64 "/%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        n_records,
        n_epochs,
        plain_bytes,
        wire_bytes,
        app_recs,
        hs_recs,
        alert_recs,
        rfc_ok,
        tag_ok,
        n_records,
        plain_ok,
        n_records,
        tamper_rej,
        tamper_tested,
        h.hi,
        h.lo
    );

    return ok ? 0 : 1;
}
