/*
 * CleverNet-Spec HTTP/2 + HPACK + TLS 1.3 AES-128-GCM Record Pipeline Benchmark (C99 Reference).
 *
 * Exercises 8 rotating routes with dynamic response headers over 64 multiplexed HTTP/2 streams
 * and TLS 1.3 AES-128-GCM AEAD record sealing/opening across N * 4096 frames (1x: N=1, 8x: N=8).
 * Uses exact 9-byte HTTP/2 frame codec, RFC 7541 HPACK indexed/literal header encoding & decoding,
 * pure constant-time table-free AES-128-CTR + GF(2^128) GHASH, and 64-bit FNV-1a checksums.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const int FRAMES_PER_SCALE = 4096;
static const int BUF_CAP = 128;
static const uint32_t GHASH_R = 0xE1000000u;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const char HEX[] = "0123456789abcdef";

static const char *ROUTE_CTYPE[8] = {
    "text/plain",
    "application/json",
    "application/json",
    "application/json",
    "text/html",
    "text/plain",
    "application/octet-stream",
    "application/json",
};

static const char *ROUTE_PATH[8] = {
    "/health",
    "/api/v1/ping",
    "/api/v1/users",
    "/api/v1/orders",
    "/docs",
    "/api/v1/ack",
    "/assets/bin",
    "/missing",
};

static const char *ROUTE_BODY[8] = {
    "ok",
    "{\"ok\":true}",
    "{\"id\":42,\"n\":1}",
    "{\"created\":1}",
    "<h1>clever</h1>",
    "",
    "DATA01234567",
    "{\"err\":\"nf\"}",
};

static const int ROUTE_STATUS[8] = {200, 200, 200, 201, 200, 204, 206, 404};
static const int ROUTE_STAT_IDX[8] = {8, 8, 8, 0, 8, 9, 10, 13};

static inline uint64_t fnv_byte(uint64_t h, uint32_t b) {
    return (h ^ (uint64_t)(b & 0xFFu)) * FNV64_PRIME;
}

static inline uint64_t fnv_u32_be(uint64_t h, uint32_t w) {
    h = fnv_byte(h, (w >> 24) & 0xFFu);
    h = fnv_byte(h, (w >> 16) & 0xFFu);
    h = fnv_byte(h, (w >> 8) & 0xFFu);
    h = fnv_byte(h, w & 0xFFu);
    return h;
}

static inline uint32_t xtime(uint32_t a) {
    return ((a << 1) ^ ((a >> 7) * 0x1Bu)) & 0xFFu;
}

static inline uint32_t gf_mul(uint32_t a, uint32_t b) {
    uint32_t p = (b & 1u) * a;
    a = xtime(a); p ^= ((b >> 1) & 1u) * a;
    a = xtime(a); p ^= ((b >> 2) & 1u) * a;
    a = xtime(a); p ^= ((b >> 3) & 1u) * a;
    a = xtime(a); p ^= ((b >> 4) & 1u) * a;
    a = xtime(a); p ^= ((b >> 5) & 1u) * a;
    a = xtime(a); p ^= ((b >> 6) & 1u) * a;
    a = xtime(a); p ^= ((b >> 7) & 1u) * a;
    return p;
}

static inline uint32_t gf_sq(uint32_t a) {
    return ((a & 1u) * 0x01u)
        ^ (((a >> 1) & 1u) * 0x04u)
        ^ (((a >> 2) & 1u) * 0x10u)
        ^ (((a >> 3) & 1u) * 0x40u)
        ^ (((a >> 4) & 1u) * 0x1Bu)
        ^ (((a >> 5) & 1u) * 0x6Cu)
        ^ (((a >> 6) & 1u) * 0xABu)
        ^ (((a >> 7) & 1u) * 0x9Au);
}

static inline uint32_t gf_inv(uint32_t x) {
    uint32_t x2 = gf_sq(x);
    uint32_t x3 = gf_mul(x2, x);
    uint32_t x6 = gf_sq(x3);
    uint32_t x12 = gf_sq(x6);
    uint32_t x15 = gf_mul(x12, x3);
    uint32_t x30 = gf_sq(x15);
    uint32_t x60 = gf_sq(x30);
    uint32_t x120 = gf_sq(x60);
    uint32_t x126 = gf_mul(x120, x6);
    uint32_t x127 = gf_mul(x126, x);
    return gf_sq(x127);
}

static inline uint32_t rotl8(uint32_t v, int n) {
    return ((v << n) | (v >> (8 - n))) & 0xFFu;
}

static inline uint32_t sbox_byte(uint32_t x) {
    uint32_t inv = gf_inv(x);
    return inv ^ rotl8(inv, 1) ^ rotl8(inv, 2) ^ rotl8(inv, 3) ^ rotl8(inv, 4) ^ 0x63u;
}

static inline uint32_t pack4(uint32_t b0, uint32_t b1, uint32_t b2, uint32_t b3) {
    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;
}

static inline uint32_t load_w(const uint8_t *buf, int len, int p) {
    uint32_t b0 = (p < len) ? buf[p] : 0u;
    uint32_t b1 = (p + 1 < len) ? buf[p + 1] : 0u;
    uint32_t b2 = (p + 2 < len) ? buf[p + 2] : 0u;
    uint32_t b3 = (p + 3 < len) ? buf[p + 3] : 0u;
    return pack4(b0, b1, b2, b3);
}

static inline uint32_t sub_word(uint32_t w) {
    return pack4(
        sbox_byte((w >> 24) & 0xFFu),
        sbox_byte((w >> 16) & 0xFFu),
        sbox_byte((w >> 8) & 0xFFu),
        sbox_byte(w & 0xFFu)
    );
}

static inline uint32_t rot_word(uint32_t w) {
    return (w << 8) | (w >> 24);
}

static inline uint32_t mix_col(uint32_t r0, uint32_t r1, uint32_t r2, uint32_t r3) {
    uint32_t t = r0 ^ r1 ^ r2 ^ r3;
    uint32_t o0 = r0 ^ t ^ xtime(r0 ^ r1);
    uint32_t o1 = r1 ^ t ^ xtime(r1 ^ r2);
    uint32_t o2 = r2 ^ t ^ xtime(r2 ^ r3);
    uint32_t o3 = r3 ^ t ^ xtime(r3 ^ r0);
    return pack4(o0, o1, o2, o3);
}

static inline uint32_t shift_col(uint32_t w0, uint32_t w1, uint32_t w2, uint32_t w3, int dm) {
    uint32_t r0 = (w0 >> 24) & 0xFFu;
    uint32_t r1 = (w1 >> 16) & 0xFFu;
    uint32_t r2 = (w2 >> 8) & 0xFFu;
    uint32_t r3 = w3 & 0xFFu;
    return dm ? mix_col(r0, r1, r2, r3) : pack4(r0, r1, r2, r3);
}

static void aes128_expand_key(const uint8_t key[16], uint32_t rk[44]) {
    for (int i = 0; i < 4; i++) {
        rk[i] = load_w(key, 16, i * 4);
    }
    uint32_t rcon = 1u;
    for (int i = 4; i < 44; i++) {
        uint32_t t = rk[i - 1];
        if ((i & 3) == 0) {
            t = sub_word(rot_word(t)) ^ (rcon << 24);
            rcon = xtime(rcon);
        }
        rk[i] = rk[i - 4] ^ t;
    }
}

static void aes128_encrypt_block(
    uint32_t in0, uint32_t in1, uint32_t in2, uint32_t in3,
    const uint32_t rk[44], uint32_t out[4]
) {
    uint32_t s0 = in0 ^ rk[0];
    uint32_t s1 = in1 ^ rk[1];
    uint32_t s2 = in2 ^ rk[2];
    uint32_t s3 = in3 ^ rk[3];
    for (int r = 1; r <= 10; r++) {
        uint32_t a = sub_word(s0);
        uint32_t b = sub_word(s1);
        uint32_t c = sub_word(s2);
        uint32_t d = sub_word(s3);
        int dm = (r < 10);
        int k = r * 4;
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

static void gf128_mul(
    uint32_t x0, uint32_t x1, uint32_t x2, uint32_t x3,
    const uint32_t h[4], uint32_t out[4]
) {
    uint32_t z0 = 0, z1 = 0, z2 = 0, z3 = 0;
    uint32_t v0 = h[0], v1 = h[1], v2 = h[2], v3 = h[3];
    uint32_t xw[4] = {x0, x1, x2, x3};
    for (int wi = 0; wi < 4; wi++) {
        uint32_t w = xw[wi];
        for (int b = 0; b < 32; b++) {
            uint32_t bit = (w >> (31 - b)) & 1u;
            uint32_t m = 0u - bit;
            z0 ^= v0 & m;
            z1 ^= v1 & m;
            z2 ^= v2 & m;
            z3 ^= v3 & m;
            uint32_t lsb = v3 & 1u;
            v3 = (v3 >> 1) | ((v2 & 1u) << 31);
            v2 = (v2 >> 1) | ((v1 & 1u) << 31);
            v1 = (v1 >> 1) | ((v0 & 1u) << 31);
            v0 = (v0 >> 1) ^ ((0u - lsb) & GHASH_R);
        }
    }
    out[0] = z0;
    out[1] = z1;
    out[2] = z2;
    out[3] = z3;
}

static void ghash_buf(uint32_t y[4], const uint32_t h[4], const uint8_t *buf, int len) {
    int nblks = (len + 15) / 16;
    for (int bi = 0; bi < nblks; bi++) {
        int p = bi * 16;
        uint32_t ny[4];
        gf128_mul(
            y[0] ^ load_w(buf, len, p),
            y[1] ^ load_w(buf, len, p + 4),
            y[2] ^ load_w(buf, len, p + 8),
            y[3] ^ load_w(buf, len, p + 12),
            h, ny
        );
        y[0] = ny[0]; y[1] = ny[1]; y[2] = ny[2]; y[3] = ny[3];
    }
}

static void gcm_compute_tag(
    const uint32_t rk[44], const uint32_t h[4],
    uint32_t iv0, uint32_t iv1, uint32_t iv2,
    const uint8_t *aad, int aad_len,
    const uint8_t *ct, int ct_len,
    uint32_t tag[4]
) {
    uint32_t y[4] = {0, 0, 0, 0};
    ghash_buf(y, h, aad, aad_len);
    ghash_buf(y, h, ct, ct_len);
    uint32_t ny[4];
    gf128_mul(
        y[0],
        y[1] ^ (uint32_t)(aad_len * 8),
        y[2],
        y[3] ^ (uint32_t)(ct_len * 8),
        h, ny
    );
    uint32_t s[4];
    aes128_encrypt_block(iv0, iv1, iv2, 1u, rk, s);
    tag[0] = ny[0] ^ s[0];
    tag[1] = ny[1] ^ s[1];
    tag[2] = ny[2] ^ s[2];
    tag[3] = ny[3] ^ s[3];
}

static void aes128_ctr_xor(
    const uint32_t rk[44], uint32_t iv0, uint32_t iv1, uint32_t iv2,
    const uint8_t *inp, uint8_t *out, int len
) {
    int nblks = (len + 15) / 16;
    for (int bi = 0; bi < nblks; bi++) {
        uint32_t ks[4];
        aes128_encrypt_block(iv0, iv1, iv2, (uint32_t)(bi + 2), rk, ks);
        int base = bi * 16;
        for (int j = 0; j < 16 && base + j < len; j++) {
            uint32_t w = ks[j >> 2];
            uint32_t kb = (w >> (24 - (j & 3) * 8)) & 0xFFu;
            out[base + j] = (uint8_t)(inp[base + j] ^ kb);
        }
    }
}

static int write_bytes(uint8_t *buf, int pos, const char *s) {
    int n = (int)strlen(s);
    for (int i = 0; i < n; i++) {
        buf[pos + i] = (uint8_t)s[i];
    }
    return pos + n;
}

static int write_hex8(uint8_t *buf, int pos, uint32_t v) {
    for (int i = 0; i < 8; i++) {
        uint32_t nib = (v >> (28 - i * 4)) & 0xFu;
        buf[pos + i] = (uint8_t)HEX[nib];
    }
    return pos + 8;
}

static int write_u8_dec(uint8_t *buf, int pos, int v) {
    if (v >= 10) {
        buf[pos] = (uint8_t)('0' + (v / 10));
        buf[pos + 1] = (uint8_t)('0' + (v % 10));
        return pos + 2;
    }
    buf[pos] = (uint8_t)('0' + v);
    return pos + 1;
}

static void h2_write_header(uint8_t *buf, int payload_len, int ftype, int flags, int sid) {
    buf[0] = (uint8_t)((payload_len >> 16) & 0xFF);
    buf[1] = (uint8_t)((payload_len >> 8) & 0xFF);
    buf[2] = (uint8_t)(payload_len & 0xFF);
    buf[3] = (uint8_t)(ftype & 0xFF);
    buf[4] = (uint8_t)(flags & 0xFF);
    buf[5] = (uint8_t)((sid >> 24) & 0x7F);
    buf[6] = (uint8_t)((sid >> 16) & 0xFF);
    buf[7] = (uint8_t)((sid >> 8) & 0xFF);
    buf[8] = (uint8_t)(sid & 0xFF);
}

static int encode_hpack_headers(uint8_t *pt, int route, uint32_t req_id) {
    int p = 9;
    int sidx = ROUTE_STAT_IDX[route];
    if (sidx > 0) {
        pt[p++] = (uint8_t)(0x80 | sidx);
    } else {
        pt[p++] = 0x08;
        pt[p++] = 3;
        pt[p++] = '2'; pt[p++] = '0'; pt[p++] = '1';
    }
    pt[p++] = (uint8_t)(0x40 | 31);
    int clen = (int)strlen(ROUTE_CTYPE[route]);
    pt[p++] = (uint8_t)clen;
    p = write_bytes(pt, p, ROUTE_CTYPE[route]);

    int blen = (int)strlen(ROUTE_BODY[route]);
    int dlen = (route == 5) ? 0 : (blen + 8);
    pt[p++] = (uint8_t)(0x40 | 28);
    pt[p++] = (dlen >= 10) ? 2 : 1;
    p = write_u8_dec(pt, p, dlen);

    pt[p++] = 0x00;
    pt[p++] = 7;
    p = write_bytes(pt, p, "x-route");
    int plen = (int)strlen(ROUTE_PATH[route]);
    pt[p++] = (uint8_t)plen;
    p = write_bytes(pt, p, ROUTE_PATH[route]);

    pt[p++] = 0x00;
    pt[p++] = 5;
    p = write_bytes(pt, p, "x-req");
    pt[p++] = 8;
    p = write_hex8(pt, p, req_id);
    return p - 9;
}

static int encode_data_payload(uint8_t *pt, int route, uint32_t req_id) {
    int p = 9;
    if (route != 5) {
        p = write_bytes(pt, p, ROUTE_BODY[route]);
        p = write_hex8(pt, p, req_id);
    }
    return p - 9;
}

typedef struct {
    int hdr_count;
    int status;
    uint32_t digest;
} HpackDec;

static HpackDec hpack_decode_verify(const uint8_t *buf, int start, int len) {
    int pos = start;
    int end = start + len;
    int hdrs = 0;
    int status = 0;
    uint32_t dig = 2166136261u;
    while (pos < end) {
        uint8_t b = buf[pos++];
        if ((b & 0x80u) != 0u) {
            int idx = (int)(b & 0x7Fu);
            if (idx == 8) status = 200;
            else if (idx == 9) status = 204;
            else if (idx == 10) status = 206;
            else if (idx == 13) status = 404;
            dig = (dig ^ (uint32_t)idx) * 16777619u;
            hdrs++;
        } else {
            int nidx = ((b & 0xC0u) == 0x40u) ? (int)(b & 0x3Fu) : (int)(b & 0x0Fu);
            if (nidx == 0 && pos < end) {
                int nlen = (int)(buf[pos++] & 0x7Fu);
                for (int i = 0; i < nlen && pos < end; i++) {
                    dig = (dig ^ (uint32_t)buf[pos++]) * 16777619u;
                }
            }
            if (pos < end) {
                int vlen = (int)(buf[pos++] & 0x7Fu);
                if (nidx == 8 && vlen == 3 && pos + 3 <= end) {
                    status = (buf[pos] - '0') * 100
                           + (buf[pos + 1] - '0') * 10
                           + (buf[pos + 2] - '0');
                }
                for (int i = 0; i < vlen && pos < end; i++) {
                    dig = (dig ^ (uint32_t)buf[pos++]) * 16777619u;
                }
            }
            hdrs++;
        }
    }
    HpackDec r = {hdrs, status, dig};
    return r;
}

static int parse_pos_int(const char *s, int fallback) {
    if (!s || !*s) return fallback;
    int v = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return fallback;
        v = v * 10 + (*p - '0');
        if (v > 1000000) return fallback;
    }
    return (v > 0) ? v : fallback;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int total_frames = scale * FRAMES_PER_SCALE;

    uint8_t key[16];
    for (int i = 0; i < 16; i++) key[i] = (uint8_t)((i * 37 + 19) & 0xFF);
    uint8_t iv_base[12];
    for (int i = 0; i < 12; i++) iv_base[i] = (uint8_t)((i * 53 + 7) & 0xFF);

    uint32_t rk[44];
    aes128_expand_key(key, rk);
    uint32_t h[4];
    aes128_encrypt_block(0, 0, 0, 0, rk, h);

    uint32_t iv0 = load_w(iv_base, 12, 0);
    uint32_t iv1 = load_w(iv_base, 12, 4);
    uint32_t iv2_base = load_w(iv_base, 12, 8);

    uint8_t pt[128];
    uint8_t ct[128];
    uint8_t dec[128];
    uint8_t aad[5];
    memset(pt, 0, sizeof(pt));
    memset(ct, 0, sizeof(ct));
    memset(dec, 0, sizeof(dec));

    int64_t frames_ok = 0;
    int64_t tags_ok = 0;
    int64_t hpack_hdrs = 0;
    int64_t bytes_sealed = 0;
    uint64_t fnv = FNV64_OFFSET;

    for (int f = 0; f < total_frames; f++) {
        int pair = f >> 1;
        int route = pair & 7;
        int sid = ((pair & 63) * 2) + 1;
        int is_hdr = ((f & 1) == 0);
        uint32_t req_id = (uint32_t)((uint64_t)(f + 1) * 2654435761ULL);

        int plen = is_hdr ? encode_hpack_headers(pt, route, req_id)
                          : encode_data_payload(pt, route, req_id);
        int ftype = is_hdr ? 1 : 0;
        int flags = is_hdr ? ((route == 5) ? 5 : 4) : 1;
        h2_write_header(pt, plen, ftype, flags, sid);
        int pt_len = 9 + plen + 1;
        pt[9 + plen] = 0x17u;

        int rec_len = pt_len + 16;
        aad[0] = 0x17u;
        aad[1] = 0x03u;
        aad[2] = 0x03u;
        aad[3] = (uint8_t)((rec_len >> 8) & 0xFF);
        aad[4] = (uint8_t)(rec_len & 0xFF);

        uint32_t iv2 = iv2_base ^ (uint32_t)f;
        aes128_ctr_xor(rk, iv0, iv1, iv2, pt, ct, pt_len);
        uint32_t tag_e[4];
        gcm_compute_tag(rk, h, iv0, iv1, iv2, aad, 5, ct, pt_len, tag_e);
        bytes_sealed += 5 + rec_len;

        uint32_t tag_d[4];
        gcm_compute_tag(rk, h, iv0, iv1, iv2, aad, 5, ct, pt_len, tag_d);
        uint32_t diff = (tag_e[0] ^ tag_d[0]) | (tag_e[1] ^ tag_d[1])
                      | (tag_e[2] ^ tag_d[2]) | (tag_e[3] ^ tag_d[3]);

        uint32_t dec_dig = 0;
        if (diff == 0u) {
            tags_ok++;
            aes128_ctr_xor(rk, iv0, iv1, iv2, ct, dec, pt_len);
            int d_plen = ((int)dec[0] << 16) | ((int)dec[1] << 8) | (int)dec[2];
            int d_type = (int)dec[3];
            int d_sid = (((int)dec[5] & 0x7F) << 24) | ((int)dec[6] << 16)
                      | ((int)dec[7] << 8) | (int)dec[8];
            if (dec[pt_len - 1] == 0x17u && d_plen == plen && d_type == ftype && d_sid == sid) {
                if (d_type == 1) {
                    HpackDec hd = hpack_decode_verify(dec, 9, d_plen);
                    if (hd.hdr_count == 5 && hd.status == ROUTE_STATUS[route]) {
                        frames_ok++;
                        hpack_hdrs += hd.hdr_count;
                        dec_dig = hd.digest;
                    }
                } else {
                    frames_ok++;
                    dec_dig = (uint32_t)d_plen ^ (uint32_t)d_sid;
                }
            }
        }

        for (int i = 0; i < 5; i++) fnv = fnv_byte(fnv, aad[i]);
        for (int i = 0; i < pt_len; i++) fnv = fnv_byte(fnv, ct[i]);
        fnv = fnv_u32_be(fnv, tag_e[0]);
        fnv = fnv_u32_be(fnv, tag_e[1]);
        fnv = fnv_u32_be(fnv, tag_e[2]);
        fnv = fnv_u32_be(fnv, tag_e[3]);
        fnv = fnv_u32_be(fnv, dec_dig);
    }

    (void)BUF_CAP;
    printf("clevernet_h2_tls scale=%d frames=%d routes=8 streams=64 cipher=TLS_AES_128_GCM_SHA256\n",
           scale, total_frames);
    printf("result frames_processed=%lld aead_tags_verified=%lld hpack_headers=%lld bytes_sealed=%lld fnv64=%016llx\n",
           (long long)frames_ok,
           (long long)tags_ok,
           (long long)hpack_hdrs,
           (long long)bytes_sealed,
           (unsigned long long)fnv);
    return 0;
}
