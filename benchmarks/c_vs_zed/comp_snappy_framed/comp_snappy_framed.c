#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define CHUNK_SIZE 16384
#define CHUNKS_PER_SCALE 8
#define HASH_SIZE 4096
#define HASH_MASK 4095
#define HASH_SHIFT 20
#define SNAPPY_HASH_MUL 506832829u
#define CRC32C_POLY 2197175160u
#define MASK_DELTA 2726488792u
#define MAX_BLK_COMP 20480
#define MAX_FRAME_CAP 20512

typedef struct {
    int comp_len;
    int lit_bytes;
    int copy1_cnt;
    int copy2_cnt;
} CompStats;

typedef struct {
    int64_t raw_bytes;
    int64_t framed_bytes;
    int64_t comp_chunks;
    int64_t uncomp_chunks;
    int64_t lit_bytes;
    int64_t copy1_cnt;
    int64_t copy2_cnt;
    int64_t crc_ok;
    int64_t mismatches;
    uint64_t fnv;
} BenchAcc;

static inline uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static inline uint32_t read_u32_le(const uint8_t *buf, int i) {
    return (uint32_t)buf[i] |
           ((uint32_t)buf[i + 1] << 8) |
           ((uint32_t)buf[i + 2] << 16) |
           ((uint32_t)buf[i + 3] << 24);
}

static inline int snappy_hash(const uint8_t *buf, int i) {
    return (int)(((read_u32_le(buf, i) * SNAPPY_HASH_MUL) >> HASH_SHIFT) & HASH_MASK);
}

static void build_crc32c_table(uint32_t tab[256]) {
    for (int i = 0; i < 256; i++) {
        uint32_t c = (uint32_t)i;
        for (int b = 0; b < 8; b++) {
            c = (c & 1u) ? ((c >> 1) ^ CRC32C_POLY) : (c >> 1);
        }
        tab[i] = c;
    }
}

static uint32_t crc32c_slice(const uint32_t tab[256], const uint8_t *buf, int off, int len) {
    uint32_t crc = 0xffffffffu;
    for (int i = 0; i < len; i++) {
        crc = tab[(crc ^ (uint32_t)buf[off + i]) & 255u] ^ (crc >> 8);
    }
    return crc ^ 0xffffffffu;
}

static inline uint32_t mask_crc(uint32_t crc) {
    return (((crc >> 15) | (crc << 17)) + MASK_DELTA);
}

static inline uint64_t fnv_byte(uint64_t h, uint8_t b) {
    return (h ^ (uint64_t)b) * 1099511628211ULL;
}

static uint64_t fnv_u32(uint64_t h, uint32_t v) {
    h = fnv_byte(h, (uint8_t)(v & 255u));
    h = fnv_byte(h, (uint8_t)((v >> 8) & 255u));
    h = fnv_byte(h, (uint8_t)((v >> 16) & 255u));
    h = fnv_byte(h, (uint8_t)((v >> 24) & 255u));
    return h;
}

static uint64_t fnv_bytes(uint64_t h, const uint8_t *buf, int len) {
    for (int i = 0; i < len; i++) {
        h = fnv_byte(h, buf[i]);
    }
    return h;
}

static const char *const PHRASES[8] = {
    "{\"svc\":\"snappy-framed\",\"lvl\":\"INFO\",\"chunk\":",
    ",\"node\":\"edge-us-west-02\",\"codec\":\"lz77\",\"crc32c\":true}\n",
    "{\"svc\":\"snappy-framed\",\"lvl\":\"WARN\",\"retry\":",
    ",\"window\":65535,\"tag\":\"copy2\",\"status\":\"ok\"}\n",
    "frame=0xff060000734e61507059 payload=telemetry_batch_v4 ",
    "metric=throughput_mb_s bucket=hash4096 skip=32 match=4\n",
    "GET /v2/stream/chunks?format=snappy_framed&verify=crc32c ",
    "HTTP/1.1 200 OK Content-Type: application/x-snappy-framed\n",
};

static const int PHRASE_LENS[8] = {44, 56, 44, 45, 56, 55, 57, 58};

static void gen_chunk(uint8_t *raw, int blk) {
    uint32_t rng = (uint32_t)((blk + 1) * 2654435761u) ^ 0x9e3779b9u;
    if (rng == 0u) rng = 1u;
    int regime = blk & 3;
    if (regime == 0) {
        int pos = 0;
        while (pos < CHUNK_SIZE) {
            rng = xorshift32(rng);
            int p = (int)(rng & 7u);
            const char *s = PHRASES[p];
            int sl = PHRASE_LENS[p];
            for (int k = 0; k < sl && pos < CHUNK_SIZE; k++) {
                raw[pos++] = (uint8_t)s[k];
            }
            if ((p & 1) == 0 && pos + 4 <= CHUNK_SIZE) {
                rng = xorshift32(rng);
                raw[pos++] = (uint8_t)('0' + ((rng >> 0) % 10u));
                raw[pos++] = (uint8_t)('0' + ((rng >> 4) % 10u));
                raw[pos++] = (uint8_t)('0' + ((rng >> 8) % 10u));
                raw[pos++] = (uint8_t)('0' + ((rng >> 12) % 10u));
            }
        }
    } else if (regime == 1) {
        int pos = 0;
        while (pos < CHUNK_SIZE) {
            rng = xorshift32(rng);
            int run = 12 + (int)(rng & 63u);
            uint8_t base = (uint8_t)((rng >> 8) & 255u);
            int period = 1 + (int)((rng >> 16) & 3u);
            for (int k = 0; k < run && pos < CHUNK_SIZE; k++) {
                raw[pos++] = (uint8_t)((base + (uint8_t)((k % period) * 17)) & 255u);
            }
        }
    } else if (regime == 2) {
        static const uint8_t hdr[16] = {
            83, 78, 65, 80, 0, 16, 32, 48, 170, 85, 1, 2, 3, 4, 127, 128
        };
        for (int i = 0; i < CHUNK_SIZE; i++) {
            int lane = i & 63;
            if (lane < 16) {
                raw[i] = hdr[lane];
            } else if (lane < 32) {
                raw[i] = (uint8_t)(((blk * 13) + (lane * 7)) & 255);
            } else {
                rng = xorshift32(rng);
                raw[i] = (uint8_t)(rng & 255u);
            }
        }
    } else {
        for (int i = 0; i < CHUNK_SIZE; i++) {
            rng = xorshift32(rng);
            raw[i] = (uint8_t)((rng >> 16) & 255u);
        }
    }
}

static int emit_varint(uint8_t *dst, int op, int val) {
    int v = val;
    while (v >= 128) {
        dst[op++] = (uint8_t)((v & 127) | 128);
        v >>= 7;
    }
    dst[op++] = (uint8_t)(v & 127);
    return op;
}

static int emit_literal(uint8_t *dst, int op, const uint8_t *src, int lit_off, int len) {
    int n = len - 1;
    if (n < 60) {
        dst[op++] = (uint8_t)(n << 2);
    } else if (n < 256) {
        dst[op++] = (uint8_t)(60 << 2);
        dst[op++] = (uint8_t)(n & 255);
    } else {
        dst[op++] = (uint8_t)(61 << 2);
        dst[op++] = (uint8_t)(n & 255);
        dst[op++] = (uint8_t)((n >> 8) & 255);
    }
    for (int i = 0; i < len; i++) {
        dst[op++] = src[lit_off + i];
    }
    return op;
}

static int emit_copy(uint8_t *dst, int op, int offset, int len, int *c1, int *c2) {
    int rem = len;
    while (rem > 0) {
        int chunk = (rem > 64) ? 64 : rem;
        if (chunk >= 4 && chunk <= 11 && offset < 2048) {
            dst[op++] = (uint8_t)(1 | ((chunk - 4) << 2) | ((offset >> 8) << 5));
            dst[op++] = (uint8_t)(offset & 255);
            *c1 += 1;
        } else {
            dst[op++] = (uint8_t)(2 | ((chunk - 1) << 2));
            dst[op++] = (uint8_t)(offset & 255);
            dst[op++] = (uint8_t)((offset >> 8) & 255);
            *c2 += 1;
        }
        rem -= chunk;
    }
    return op;
}

static CompStats snappy_compress_block(
    const uint8_t *src, int slen, uint8_t *dst, int *htab
) {
    for (int i = 0; i < HASH_SIZE; i++) htab[i] = -1;
    int op = emit_varint(dst, 0, slen);
    int ip = 0;
    int next_emit = 0;
    int ip_limit = slen - 15;
    int lit_bytes = 0;
    int c1 = 0;
    int c2 = 0;

    if (slen >= 16) {
        ip = 1;
        while (ip < ip_limit) {
            int skip = 32;
            int cand = -1;
            int matched = 0;
            while (ip < ip_limit) {
                int h = snappy_hash(src, ip);
                cand = htab[h];
                htab[h] = ip;
                if (cand >= 0 && ip - cand <= 65535 &&
                    read_u32_le(src, cand) == read_u32_le(src, ip)) {
                    matched = 1;
                    break;
                }
                int step = skip >> 5;
                ip += step;
                skip += 1;
            }
            if (!matched) break;
            int lits = ip - next_emit;
            if (lits > 0) {
                op = emit_literal(dst, op, src, next_emit, lits);
                lit_bytes += lits;
            }
            int mlen = 4;
            while (ip + mlen < slen && src[cand + mlen] == src[ip + mlen]) {
                mlen++;
            }
            op = emit_copy(dst, op, ip - cand, mlen, &c1, &c2);
            ip += mlen;
            next_emit = ip;
            if (ip < ip_limit) {
                htab[snappy_hash(src, ip - 1)] = ip - 1;
            }
        }
    }
    if (next_emit < slen) {
        int tail = slen - next_emit;
        op = emit_literal(dst, op, src, next_emit, tail);
        lit_bytes += tail;
    }
    CompStats st = {op, lit_bytes, c1, c2};
    return st;
}

static int snappy_frame_chunk(
    const uint8_t *src, int slen, const uint8_t *blk_comp, int clen,
    uint32_t masked, uint8_t *frame, int *is_comp
) {
    static const uint8_t sid[10] = {0xff, 0x06, 0x00, 0x00, 0x73, 0x4e, 0x61, 0x50, 0x70, 0x59};
    for (int i = 0; i < 10; i++) frame[i] = sid[i];
    int op = 10;
    int use_comp = (clen < slen) ? 1 : 0;
    *is_comp = use_comp;
    int payload_len = use_comp ? clen : slen;
    int chunk_len = 4 + payload_len;
    frame[op++] = (uint8_t)(use_comp ? 0x00 : 0x01);
    frame[op++] = (uint8_t)(chunk_len & 255);
    frame[op++] = (uint8_t)((chunk_len >> 8) & 255);
    frame[op++] = (uint8_t)((chunk_len >> 16) & 255);
    frame[op++] = (uint8_t)(masked & 255u);
    frame[op++] = (uint8_t)((masked >> 8) & 255u);
    frame[op++] = (uint8_t)((masked >> 16) & 255u);
    frame[op++] = (uint8_t)((masked >> 24) & 255u);
    const uint8_t *pay = use_comp ? blk_comp : src;
    for (int i = 0; i < payload_len; i++) frame[op++] = pay[i];
    return op;
}

static int snappy_decompress_block(const uint8_t *src, int off, int slen, uint8_t *dst, int cap) {
    int ip = off;
    int end = off + slen;
    int ulen = 0;
    int shift = 0;
    int got_varint = 0;
    while (ip < end && shift < 35) {
        uint8_t b = src[ip++];
        ulen |= (int)(b & 127u) << shift;
        if ((b & 128u) == 0u) {
            got_varint = 1;
            break;
        }
        shift += 7;
    }
    if (!got_varint || ulen < 0 || ulen > cap) return -1;
    int op = 0;
    while (ip < end) {
        uint8_t tag = src[ip++];
        int ttype = (int)(tag & 3u);
        if (ttype == 0) {
            int ltag = (int)(tag >> 2);
            int llen = 0;
            if (ltag < 60) {
                llen = ltag + 1;
            } else {
                int extra = ltag - 59;
                if (ip + extra > end) return -1;
                for (int k = 0; k < extra; k++) {
                    llen |= ((int)src[ip++]) << (k * 8);
                }
                llen += 1;
            }
            if (ip + llen > end || op + llen > ulen) return -1;
            for (int k = 0; k < llen; k++) dst[op++] = src[ip++];
        } else {
            int mlen = 0;
            int moff = 0;
            if (ttype == 1) {
                if (ip >= end) return -1;
                mlen = ((int)((tag >> 2) & 7u)) + 4;
                moff = ((int)(tag & 0xe0u) << 3) | (int)src[ip++];
            } else if (ttype == 2) {
                if (ip + 2 > end) return -1;
                mlen = ((int)(tag >> 2)) + 1;
                moff = (int)src[ip] | ((int)src[ip + 1] << 8);
                ip += 2;
            } else {
                if (ip + 4 > end) return -1;
                mlen = ((int)(tag >> 2)) + 1;
                moff = (int)read_u32_le(src, ip);
                ip += 4;
            }
            if (moff <= 0 || moff > op || op + mlen > ulen) return -1;
            for (int k = 0; k < mlen; k++) {
                dst[op] = dst[op - moff];
                op++;
            }
        }
    }
    return (op == ulen) ? op : -1;
}

static int snappy_unframe_chunk(
    const uint32_t tab[256], const uint8_t *frame, int flen, uint8_t *dec, int cap, int *crc_ok
) {
    static const uint8_t sid[10] = {0xff, 0x06, 0x00, 0x00, 0x73, 0x4e, 0x61, 0x50, 0x70, 0x59};
    *crc_ok = 0;
    if (flen < 18) return -1;
    for (int i = 0; i < 10; i++) {
        if (frame[i] != sid[i]) return -1;
    }
    int ctype = (int)frame[10];
    int clen = (int)frame[11] | ((int)frame[12] << 8) | ((int)frame[13] << 16);
    if (clen < 4 || 14 + clen != flen) return -1;
    uint32_t exp_masked = read_u32_le(frame, 14);
    int dlen = -1;
    if (ctype == 0) {
        dlen = snappy_decompress_block(frame, 18, clen - 4, dec, cap);
    } else if (ctype == 1) {
        int ulen = clen - 4;
        if (ulen > cap) return -1;
        for (int i = 0; i < ulen; i++) dec[i] = frame[18 + i];
        dlen = ulen;
    } else {
        return -1;
    }
    if (dlen < 0) return -1;
    uint32_t got_masked = mask_crc(crc32c_slice(tab, dec, 0, dlen));
    *crc_ok = (got_masked == exp_masked) ? 1 : 0;
    return dlen;
}

static int parse_scale(const char *s) {
    int acc = 0;
    if (!s || s[0] == '\0') return 1;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)s[i] - 48;
        if (d < 0 || d > 9 || acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return (acc > 0) ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int nchunks = scale * CHUNKS_PER_SCALE;
    uint32_t crc_tab[256];
    build_crc32c_table(crc_tab);

    static const uint8_t test_vec[9] = {49, 50, 51, 52, 53, 54, 55, 56, 57};
    int crc_vec_ok = (crc32c_slice(crc_tab, test_vec, 0, 9) == 0xe3069283u) ? 1 : 0;

    uint8_t *raw = (uint8_t *)malloc(CHUNK_SIZE);
    uint8_t *blk_comp = (uint8_t *)malloc(MAX_BLK_COMP);
    uint8_t *frame = (uint8_t *)malloc(MAX_FRAME_CAP);
    uint8_t *dec = (uint8_t *)malloc(CHUNK_SIZE);
    int *htab = (int *)malloc(HASH_SIZE * sizeof(int));

    static const uint8_t bad_blk[3] = {10, 0x01, 0x05};
    int bounds_ok = (snappy_decompress_block(bad_blk, 0, 3, dec, CHUNK_SIZE) == -1) ? 1 : 0;

    BenchAcc acc = {0, 0, 0, 0, 0, 0, 0, 0, 0, 14695981039346656037ULL};
    for (int blk = 0; blk < nchunks; blk++) {
        gen_chunk(raw, blk);
        uint32_t raw_crc = crc32c_slice(crc_tab, raw, 0, CHUNK_SIZE);
        uint32_t masked = mask_crc(raw_crc);
        CompStats st = snappy_compress_block(raw, CHUNK_SIZE, blk_comp, htab);
        int is_comp = 0;
        int flen = snappy_frame_chunk(raw, CHUNK_SIZE, blk_comp, st.comp_len, masked, frame, &is_comp);
        int crc_ok = 0;
        int dlen = snappy_unframe_chunk(crc_tab, frame, flen, dec, CHUNK_SIZE, &crc_ok);
        int mm = (dlen != CHUNK_SIZE) ? 1 : 0;
        if (mm == 0) {
            for (int i = 0; i < CHUNK_SIZE; i++) {
                if (dec[i] != raw[i]) mm++;
            }
        }
        uint64_t h = fnv_u32(acc.fnv, (uint32_t)flen);
        h = fnv_u32(h, masked);
        h = fnv_bytes(h, frame, flen);
        h = fnv_bytes(h, dec, CHUNK_SIZE);

        acc.raw_bytes += CHUNK_SIZE;
        acc.framed_bytes += flen;
        acc.comp_chunks += is_comp;
        acc.uncomp_chunks += (1 - is_comp);
        acc.lit_bytes += st.lit_bytes;
        acc.copy1_cnt += st.copy1_cnt;
        acc.copy2_cnt += st.copy2_cnt;
        acc.crc_ok += crc_ok;
        acc.mismatches += mm;
        acc.fnv = h;
    }

    int rt_match = (acc.mismatches == 0 && acc.crc_ok == nchunks) ? 1 : 0;
    printf(
        "bench=comp_snappy_framed scale=%d chunks=%d chunk_size=%d hash_size=%d\n",
        scale, nchunks, CHUNK_SIZE, HASH_SIZE
    );
    printf(
        "raw_bytes=%lld framed_bytes=%lld comp_chunks=%lld uncomp_chunks=%lld "
        "lit_bytes=%lld copy1=%lld copy2=%lld\n",
        (long long)acc.raw_bytes, (long long)acc.framed_bytes,
        (long long)acc.comp_chunks, (long long)acc.uncomp_chunks,
        (long long)acc.lit_bytes, (long long)acc.copy1_cnt, (long long)acc.copy2_cnt
    );
    printf(
        "rt_match=%d crc_ok=%lld mismatches=%lld crc_vec_ok=%d bounds_ok=%d fnv64=%016llx\n",
        rt_match, (long long)acc.crc_ok, (long long)acc.mismatches,
        crc_vec_ok, bounds_ok, (unsigned long long)acc.fnv
    );

    free(raw);
    free(blk_comp);
    free(frame);
    free(dec);
    free(htab);
    return (rt_match == 1 && crc_vec_ok == 1 && bounds_ok == 1) ? 0 : 1;
}
