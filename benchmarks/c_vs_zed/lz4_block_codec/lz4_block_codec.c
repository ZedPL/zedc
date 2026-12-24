#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BLOCK_SIZE = 16384,
    COMP_CAP = 16640,
    HASH_SIZE = 4096,
    HASH_MASK = 4095,
    MAX_CHAIN = 8,
    MIN_MATCH = 4,
    MF_LIMIT = 12,
    LAST_LITERALS = 5,
    MAX_DIST = 65535
};

static const uint32_t P1 = 2654435761u;
static const uint32_t P2 = 2246822519u;
static const uint32_t P3 = 3266489917u;
static const uint32_t P4 = 668265263u;
static const uint32_t P5 = 374761393u;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static const char *const PHRASES[8] = {
    "{\"ts\":1735042800,\"svc\":\"ingest\",\"lvl\":\"INFO\",\"reg\":\"us-w2\",\"ms\":",
    "{\"ts\":1735042801,\"svc\":\"auth\",\"lvl\":\"WARN\",\"reg\":\"eu-c1\",\"code\":",
    "[2026-12-24T11:21:08Z] INFO worker=04 shard=0012 status=OK depth=",
    "[2026-12-24T11:21:09Z] WARN worker=07 shard=0019 status=RETRY ms=",
    "POST /v2/stream/blocks HTTP/1.1 200 16384 \"lz4-hc/1.9\" id=",
    "GET /v2/health/metrics HTTP/1.1 200 4096 \"probe/2.4\" node=",
    "metric.lz4.block.ratio=2.84 host=prod-node-03 env=prod seq=",
    "event=checkpoint_commit wal_lsn=0x004A9F20 dirty=64 tx="
};

static uint32_t rotl32(uint32_t x, int r) {
    return (x << r) | (x >> (32 - r));
}

static uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static uint32_t read_u32_le(const uint8_t *buf, int i) {
    return (uint32_t)buf[i]
        | ((uint32_t)buf[i + 1] << 8)
        | ((uint32_t)buf[i + 2] << 16)
        | ((uint32_t)buf[i + 3] << 24);
}

static int hash4(const uint8_t *buf, int pos) {
    return (int)(((read_u32_le(buf, pos) * P1) >> 20) & HASH_MASK);
}

static uint32_t xxh_round(uint32_t acc, uint32_t lane) {
    acc += lane * P2;
    acc = rotl32(acc, 13);
    return acc * P1;
}

static uint32_t xxh32(const uint8_t *buf, int len, uint32_t seed) {
    int p = 0;
    uint32_t h;
    if (len >= 16) {
        uint32_t v1 = seed + P1 + P2;
        uint32_t v2 = seed + P2;
        uint32_t v3 = seed;
        uint32_t v4 = seed - P1;
        while (p + 16 <= len) {
            v1 = xxh_round(v1, read_u32_le(buf, p));
            v2 = xxh_round(v2, read_u32_le(buf, p + 4));
            v3 = xxh_round(v3, read_u32_le(buf, p + 8));
            v4 = xxh_round(v4, read_u32_le(buf, p + 12));
            p += 16;
        }
        h = rotl32(v1, 1) + rotl32(v2, 7) + rotl32(v3, 12) + rotl32(v4, 18);
    } else {
        h = seed + P5;
    }
    h += (uint32_t)len;
    while (p + 4 <= len) {
        h += read_u32_le(buf, p) * P3;
        h = rotl32(h, 17) * P4;
        p += 4;
    }
    while (p < len) {
        h += (uint32_t)buf[p] * P5;
        h = rotl32(h, 11) * P1;
        p += 1;
    }
    h ^= h >> 15;
    h *= P2;
    h ^= h >> 13;
    h *= P3;
    h ^= h >> 16;
    return h;
}

static Fnv64 fnv_byte(Fnv64 h, uint32_t byte) {
    uint64_t xlo = (uint64_t)(h.lo ^ (byte & 0xffu));
    uint64_t prod = xlo * 435u;
    uint32_t nlo = (uint32_t)(prod & 0xffffffffu);
    uint64_t nhi = ((uint64_t)h.hi * 435u + (prod >> 32) + ((xlo & 0xffffffu) << 8)) & 0xffffffffu;
    h.hi = (uint32_t)nhi;
    h.lo = nlo;
    return h;
}

static Fnv64 fnv_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h = fnv_byte(h, (v >> (k * 8)) & 0xffu);
    }
    return h;
}

static Fnv64 fnv_bytes(Fnv64 h, const uint8_t *buf, int len) {
    for (int i = 0; i < len; i++) {
        h = fnv_byte(h, buf[i]);
    }
    return h;
}

static int emit_phrase(uint8_t *buf, int pos, uint32_t *seed_p) {
    uint32_t s = xorshift32(*seed_p);
    const char *ph = PHRASES[s & 7u];
    int plen = (int)strlen(ph);
    for (int i = 0; i < plen && pos < BLOCK_SIZE; i++) {
        buf[pos++] = (uint8_t)ph[i];
    }
    uint32_t num = (s >> 3) % 10000u;
    uint32_t divs[4] = {1000u, 100u, 10u, 1u};
    for (int d = 0; d < 4 && pos < BLOCK_SIZE; d++) {
        buf[pos++] = (uint8_t)('0' + ((num / divs[d]) % 10u));
    }
    if (pos < BLOCK_SIZE) {
        buf[pos++] = (uint8_t)'\n';
    }
    *seed_p = s;
    return pos;
}

static int emit_rle(uint8_t *buf, int pos, uint32_t *seed_p) {
    uint32_t s = xorshift32(*seed_p);
    int run_len = 12 + (int)(s & 63u);
    uint8_t ch = (uint8_t)(65u + ((s >> 6) & 15u));
    for (int i = 0; i < run_len && pos < BLOCK_SIZE; i++) {
        buf[pos++] = ch;
    }
    *seed_p = s;
    return pos;
}

static int emit_motif(uint8_t *buf, int pos, uint32_t *seed_p) {
    uint32_t s = xorshift32(*seed_p);
    int run_len = 18 + (int)(s & 31u);
    uint8_t m0 = (uint8_t)(97u + ((s >> 5) & 15u));
    uint8_t m1 = (uint8_t)(97u + ((s >> 9) & 15u));
    uint8_t m2 = (uint8_t)(97u + ((s >> 13) & 15u));
    for (int i = 0; i < run_len && pos < BLOCK_SIZE; i++) {
        int r = i % 3;
        buf[pos++] = (r == 0) ? m0 : ((r == 1) ? m1 : m2);
    }
    *seed_p = s;
    return pos;
}

static int emit_rand(uint8_t *buf, int pos, int count, uint32_t *seed_p) {
    uint32_t s = *seed_p;
    for (int i = 0; i < count && pos < BLOCK_SIZE; i++) {
        s = xorshift32(s);
        buf[pos++] = (uint8_t)(s & 255u);
    }
    *seed_p = s;
    return pos;
}

static void gen_block(uint8_t *buf, int block_idx) {
    uint32_t seed = xorshift32(P1 ^ ((uint32_t)(block_idx + 1) * P2));
    int kind = block_idx & 3;
    int pos = 0;
    while (pos < BLOCK_SIZE) {
        if (kind == 0) {
            pos = emit_phrase(buf, pos, &seed);
        } else if (kind == 1) {
            seed = xorshift32(seed);
            uint32_t sel = seed & 3u;
            if (sel == 0u) {
                pos = emit_rle(buf, pos, &seed);
            } else if (sel == 1u) {
                pos = emit_motif(buf, pos, &seed);
            } else {
                pos = emit_phrase(buf, pos, &seed);
            }
        } else if (kind == 2) {
            seed = xorshift32(seed);
            uint32_t sel = seed & 3u;
            if (sel < 2u) {
                pos = emit_phrase(buf, pos, &seed);
            } else if (sel == 2u) {
                pos = emit_rle(buf, pos, &seed);
            } else {
                pos = emit_rand(buf, pos, 24, &seed);
            }
        } else {
            pos = emit_rand(buf, pos, BLOCK_SIZE - pos, &seed);
        }
    }
}

static int write_ext_len(uint8_t *out, int op, int rem) {
    while (rem >= 255) {
        out[op++] = 255u;
        rem -= 255;
    }
    out[op++] = (uint8_t)rem;
    return op;
}

static int lz4_compress_hc(
    const uint8_t *src,
    int src_len,
    uint8_t *dst,
    int *head,
    int *prev,
    int *out_matches,
    int *out_rle
) {
    for (int i = 0; i < HASH_SIZE; i++) {
        head[i] = -1;
    }
    int mflimit = src_len - MF_LIMIT;
    int match_limit = src_len - LAST_LITERALS;
    int ip = 0;
    int anchor = 0;
    int op = 0;
    int matches = 0;
    int rle = 0;

    while (ip <= mflimit) {
        int h = hash4(src, ip);
        int cand = head[h];
        prev[ip] = cand;
        head[h] = ip;

        int best_len = 0;
        int best_off = 0;
        for (int step = 0; step < MAX_CHAIN && cand >= 0 && ip - cand <= MAX_DIST; step++) {
            if (src[cand] == src[ip]
                && src[cand + 1] == src[ip + 1]
                && src[cand + 2] == src[ip + 2]
                && src[cand + 3] == src[ip + 3]) {
                int ml = MIN_MATCH;
                while (ip + ml < match_limit && src[cand + ml] == src[ip + ml]) {
                    ml++;
                }
                if (ml > best_len) {
                    best_len = ml;
                    best_off = ip - cand;
                }
            }
            cand = prev[cand];
        }

        if (best_len >= MIN_MATCH) {
            int lit_len = ip - anchor;
            int ml_code = best_len - MIN_MATCH;
            int lit_nib = (lit_len < 15) ? lit_len : 15;
            int ml_nib = (ml_code < 15) ? ml_code : 15;
            dst[op++] = (uint8_t)((lit_nib << 4) | ml_nib);
            if (lit_len >= 15) {
                op = write_ext_len(dst, op, lit_len - 15);
            }
            for (int k = 0; k < lit_len; k++) {
                dst[op++] = src[anchor + k];
            }
            dst[op++] = (uint8_t)(best_off & 255);
            dst[op++] = (uint8_t)((best_off >> 8) & 255);
            if (ml_code >= 15) {
                op = write_ext_len(dst, op, ml_code - 15);
            }
            int end_pos = ip + best_len;
            int ins_end = (end_pos - 1 < mflimit) ? (end_pos - 1) : mflimit;
            for (int k = ip + 1; k <= ins_end; k++) {
                int hk = hash4(src, k);
                prev[k] = head[hk];
                head[hk] = k;
            }
            matches++;
            if (best_off < best_len) {
                rle++;
            }
            ip = end_pos;
            anchor = ip;
        } else {
            ip++;
        }
    }

    int last_lit = src_len - anchor;
    int last_nib = (last_lit < 15) ? last_lit : 15;
    dst[op++] = (uint8_t)(last_nib << 4);
    if (last_lit >= 15) {
        op = write_ext_len(dst, op, last_lit - 15);
    }
    for (int k = 0; k < last_lit; k++) {
        dst[op++] = src[anchor + k];
    }

    *out_matches = matches;
    *out_rle = rle;
    return op;
}

static int lz4_decompress_safe(const uint8_t *src, int src_len, uint8_t *dst, int dst_cap) {
    int ip = 0;
    int op = 0;
    while (ip < src_len) {
        uint8_t tok = src[ip++];
        int lit_len = (int)(tok >> 4);
        if (lit_len == 15) {
            int more = 1;
            while (more) {
                if (ip >= src_len) {
                    return -1;
                }
                int b = (int)src[ip++];
                lit_len += b;
                if (b != 255) {
                    more = 0;
                }
            }
        }
        if (ip + lit_len > src_len || op + lit_len > dst_cap) {
            return -1;
        }
        for (int k = 0; k < lit_len; k++) {
            dst[op + k] = src[ip + k];
        }
        ip += lit_len;
        op += lit_len;
        if (ip == src_len) {
            return op;
        }
        if (ip + 2 > src_len) {
            return -1;
        }
        int off = (int)src[ip] | ((int)src[ip + 1] << 8);
        ip += 2;
        if (off <= 0 || off > op) {
            return -1;
        }
        int ml = (int)(tok & 15u) + MIN_MATCH;
        if ((tok & 15u) == 15u) {
            int more = 1;
            while (more) {
                if (ip >= src_len) {
                    return -1;
                }
                int b = (int)src[ip++];
                ml += b;
                if (b != 255) {
                    more = 0;
                }
            }
        }
        if (op + ml > dst_cap) {
            return -1;
        }
        int base = op - off;
        for (int k = 0; k < ml; k++) {
            dst[op + k] = dst[base + k];
        }
        op += ml;
    }
    return op;
}

static int parse_pos_int(const char *s, int def_val) {
    if (s == NULL || s[0] == '\0') {
        return def_val;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return def_val;
        }
        if (acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int blocks = scale * 4;

    uint8_t *raw = (uint8_t *)malloc((size_t)BLOCK_SIZE);
    uint8_t *comp = (uint8_t *)malloc((size_t)COMP_CAP);
    uint8_t *dec = (uint8_t *)malloc((size_t)BLOCK_SIZE);
    int *head = (int *)malloc((size_t)HASH_SIZE * sizeof(int));
    int *prev = (int *)malloc((size_t)BLOCK_SIZE * sizeof(int));
    if (!raw || !comp || !dec || !head || !prev) {
        free(raw);
        free(comp);
        free(dec);
        free(head);
        free(prev);
        return 2;
    }

    uint8_t empty_blk[1] = {0u};
    int xxh_ok = (xxh32(empty_blk, 0, 0u) == 0x02CC5D05u) ? 1 : 0;
    uint8_t bad_blk[3] = {0u, 0u, 0u};
    int bounds_ok = (lz4_decompress_safe(bad_blk, 3, dec, BLOCK_SIZE) == -1) ? 1 : 0;

    int64_t total_raw = 0;
    int64_t total_comp = 0;
    int64_t total_matches = 0;
    int64_t total_rle = 0;
    int64_t total_mm = 0;
    uint32_t raw_xxh_acc = 0u;
    uint32_t comp_xxh_acc = 0u;
    Fnv64 fnv = {3421674724u, 2216829733u};

    for (int b = 0; b < blocks; b++) {
        gen_block(raw, b);
        uint32_t r_xxh = xxh32(raw, BLOCK_SIZE, 0u);
        int matches = 0;
        int rle = 0;
        int clen = lz4_compress_hc(raw, BLOCK_SIZE, comp, head, prev, &matches, &rle);
        uint32_t c_xxh = xxh32(comp, clen, 0u);
        int dlen = lz4_decompress_safe(comp, clen, dec, BLOCK_SIZE);

        int mm = 0;
        if (dlen != BLOCK_SIZE) {
            mm = BLOCK_SIZE;
        } else {
            for (int i = 0; i < BLOCK_SIZE; i++) {
                if (raw[i] != dec[i]) {
                    mm++;
                }
            }
            if (xxh32(dec, dlen, 0u) != r_xxh) {
                mm++;
            }
        }

        total_raw += BLOCK_SIZE;
        total_comp += clen;
        total_matches += matches;
        total_rle += rle;
        total_mm += mm;
        raw_xxh_acc = rotl32(raw_xxh_acc ^ r_xxh, 7) * P1;
        comp_xxh_acc = rotl32(comp_xxh_acc ^ c_xxh, 7) * P1;

        fnv = fnv_u32(fnv, (uint32_t)clen);
        fnv = fnv_u32(fnv, r_xxh);
        fnv = fnv_u32(fnv, c_xxh);
        fnv = fnv_u32(fnv, (uint32_t)matches);
        fnv = fnv_u32(fnv, (uint32_t)rle);
        fnv = fnv_bytes(fnv, comp, clen);
    }

    printf(
        "bench=lz4_block_codec scale=%d blocks=%d raw_bytes=%lld comp_bytes=%lld\n",
        scale,
        blocks,
        (long long)total_raw,
        (long long)total_comp
    );
    printf(
        "matches=%lld rle_matches=%lld mismatches=%lld xxh_ok=%d bounds_ok=%d\n",
        (long long)total_matches,
        (long long)total_rle,
        (long long)total_mm,
        xxh_ok,
        bounds_ok
    );
    printf(
        "raw_xxh32=%08x comp_xxh32=%08x fnv64=%08x%08x\n",
        raw_xxh_acc,
        comp_xxh_acc,
        fnv.hi,
        fnv.lo
    );

    free(raw);
    free(comp);
    free(dec);
    free(head);
    free(prev);
    return (total_mm == 0 && xxh_ok == 1 && bounds_ok == 1) ? 0 : 1;
}
