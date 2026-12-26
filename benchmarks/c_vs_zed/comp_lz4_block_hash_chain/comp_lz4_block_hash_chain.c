/*
 * LZ4-Style 64 KiB Block Hash-Chain Compressor + Exact Decompressor Benchmark (C99)
 *
 * Deterministic workload (4 MiB = 64 x 64 KiB blocks of structured synthetic telemetry):
 *   - Generates 64 KiB telemetry blocks (structured JSON/KV records, sensor bursts,
 *     numeric counters, and mixed high-entropy tails) via deterministic LCG.
 *   - Compresses each 64 KiB block using an LZ4 wire-format block encoder backed by a
 *     16384-slot 4-byte hash chain (depth <= 16, min match = 4, last literals = 5).
 *   - Decompresses each block with an exact LZ4 block decoder supporting overlapping
 *     RLE matches and asserts bit-exact round-trip equality for every byte.
 *   - Computes IEEE 802.3 CRC32 (0xEDB88320) over raw, decompressed, and compressed
 *     streams and prints total compressed size and CRC32 checksums.
 *
 * Bit-exact parity with Pure Zed (`comp_lz4_block_hash_chain.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NUM_BLOCKS 64
#define BLOCK_BYTES 65536
#define COMP_CAP 66560
#define HASH_BITS 14
#define HASH_SIZE (1 << HASH_BITS)
#define HASH_MASK (HASH_SIZE - 1)
#define MAX_CHAIN 16
#define MIN_MATCH 4
#define MFLIMIT 12
#define LAST_LITERALS 5
#define GOOD_MATCH 64
#define MAX_OFFSET 65535
#define HASH_MUL 1640531527ULL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define LCG_MOD 2147483647LL
#define CRC_POLY 0xEDB88320U

static void init_crc32_table(uint32_t tbl[256]) {
    for (int i = 0; i < 256; i++) {
        uint32_t c = (uint32_t)i;
        for (int k = 0; k < 8; k++) {
            if (c & 1U) {
                c = (c >> 1) ^ CRC_POLY;
            } else {
                c >>= 1;
            }
        }
        tbl[i] = c;
    }
}

static uint32_t crc32_update(uint32_t crc, const uint32_t tbl[256], const int *buf, int len) {
    uint32_t c = crc;
    for (int i = 0; i < len; i++) {
        uint32_t idx = (c ^ (uint32_t)(buf[i] & 255)) & 255U;
        c = (c >> 8) ^ tbl[idx];
    }
    return c;
}

static const char *telemetry_phrase(int p) {
    switch (p) {
        case 0: return "{\"ts\":1735200000,\"svc\":\"telemetry-ingestor\",\"region\":\"us-west-2\",\"cpu\":";
        case 1: return "metric.node.rack04.nvme_iops status=OK queue_depth=32 lat_us=";
        case 2: return "frame_hdr{proto=lz4_blk,win=65535,chain=16,min=4,seq=";
        case 3: return "sensor_burst: temp_c=42.50 volt_mv=3305 fan_rpm=4200 code=";
        case 4: return "span_trace parent=0x9a4f2c10 op=compress_block_64k bytes=";
        case 5: return "net_rx_ring: iface=eth0 rx_pkts=1048576 drop=0 csum=ok id=";
        case 6: return "alert_eval rule=p99_latency_slo state=NOMINAL shard=00";
        default: return "checkpoint crc32=ieee8023 roundtrip=verified pad=000000\n";
    }
}

static void generate_telemetry_block(int *out, int n, int block_id) {
    int len = 0;
    int64_t seed = 1357924681LL + (int64_t)block_id * 265443LL;
    while (len < n) {
        int64_t s1 = (seed * LCG_MUL + LCG_INC) % LCG_MOD;
        const char *ph = telemetry_phrase((int)(s1 % 8));
        int plen = (int)strlen(ph);
        for (int j = 0; j < plen && len < n; j++) {
            out[len++] = (int)(unsigned char)ph[j];
        }
        int64_t s2 = (s1 * LCG_MUL + LCG_INC) % LCG_MOD;
        int mode = (int)(s2 % 12);
        if (mode < 5) {
            int cnt = 4 + (int)(s2 % 8);
            int64_t sd = s2;
            for (int k = 0; k < cnt && len < n; k++) {
                sd = (sd * LCG_MUL + LCG_INC) % LCG_MOD;
                out[len++] = 48 + (int)(sd % 10);
            }
            seed = sd;
        } else if (mode < 8) {
            int cnt = 8 + (int)(s2 % 24);
            int ch = 65 + (int)(s2 % 6);
            for (int k = 0; k < cnt && len < n; k++) {
                out[len++] = ch;
            }
            seed = s2;
        } else if (mode < 10) {
            int cnt = 4 + (int)(s2 % 12);
            int64_t sd = s2;
            for (int k = 0; k < cnt && len < n; k++) {
                sd = (sd * LCG_MUL + LCG_INC) % LCG_MOD;
                out[len++] = 32 + (int)(sd % 95);
            }
            seed = sd;
        } else {
            int cnt = 2 + (int)(s2 % 6);
            int64_t sd = s2;
            for (int k = 0; k < cnt && len < n; k++) {
                sd = (sd * LCG_MUL + LCG_INC) % LCG_MOD;
                out[len++] = (int)(sd & 255);
            }
            seed = sd;
        }
        if (len < n) {
            out[len++] = 10;
        }
    }
}

static int lz4_hash4(const int *src, int pos) {
    uint64_t v = (uint64_t)(src[pos] & 255)
        | ((uint64_t)(src[pos + 1] & 255) << 8)
        | ((uint64_t)(src[pos + 2] & 255) << 16)
        | ((uint64_t)(src[pos + 3] & 255) << 24);
    uint64_t prod = (v * HASH_MUL) & 0xFFFFFFFFULL;
    return (int)((prod >> (32 - HASH_BITS)) & (uint64_t)HASH_MASK);
}

static int emit_len_ext(int *dst, int dp, int rem) {
    int r = rem;
    while (r >= 255) {
        dst[dp++] = 255;
        r -= 255;
    }
    dst[dp++] = r;
    return dp;
}

static int emit_sequence(
    int *dst,
    int dp,
    const int *src,
    int anchor,
    int lit_len,
    int match_off,
    int match_len
) {
    int lit_code = lit_len >= 15 ? 15 : lit_len;
    int ml_minus = match_len >= MIN_MATCH ? (match_len - MIN_MATCH) : 0;
    int match_code = match_len >= MIN_MATCH ? (ml_minus >= 15 ? 15 : ml_minus) : 0;
    dst[dp++] = (lit_code << 4) | match_code;
    if (lit_len >= 15) {
        dp = emit_len_ext(dst, dp, lit_len - 15);
    }
    for (int i = 0; i < lit_len; i++) {
        dst[dp++] = src[anchor + i];
    }
    if (match_len >= MIN_MATCH) {
        dst[dp++] = match_off & 255;
        dst[dp++] = (match_off >> 8) & 255;
        if (ml_minus >= 15) {
            dp = emit_len_ext(dst, dp, ml_minus - 15);
        }
    }
    return dp;
}

static void find_best_match(
    const int *src,
    int pos,
    int match_limit,
    int head_cand,
    const int *prev,
    int *out_len,
    int *out_off
) {
    int best_len = 0;
    int best_off = 0;
    int cand = head_cand;
    int probes = 0;
    int max_len = match_limit - pos;
    int b0 = src[pos];
    int b1 = src[pos + 1];
    int b2 = src[pos + 2];
    int b3 = src[pos + 3];

    while (cand >= 0 && probes < MAX_CHAIN) {
        int off = pos - cand;
        if (off <= 0 || off > MAX_OFFSET) {
            break;
        }
        if (src[cand] == b0 && src[cand + 1] == b1 && src[cand + 2] == b2 && src[cand + 3] == b3) {
            int l = 4;
            while (l < max_len && src[cand + l] == src[pos + l]) {
                l++;
            }
            if (l > best_len) {
                best_len = l;
                best_off = off;
                if (best_len >= GOOD_MATCH) {
                    break;
                }
            }
        }
        cand = prev[cand];
        probes++;
    }
    *out_len = best_len;
    *out_off = best_off;
}

static int lz4_compress_block(const int *src, int src_len, int *dst, int *head, int *prev) {
    for (int i = 0; i < HASH_SIZE; i++) {
        head[i] = -1;
    }
    for (int i = 0; i < src_len; i++) {
        prev[i] = -1;
    }

    int mf_limit = src_len - MFLIMIT;
    int match_limit = src_len - LAST_LITERALS;
    int pos = 0;
    int anchor = 0;
    int dp = 0;

    while (pos <= mf_limit) {
        int h = lz4_hash4(src, pos);
        int cand = head[h];
        prev[pos] = cand;
        head[h] = pos;

        int best_len = 0;
        int best_off = 0;
        find_best_match(src, pos, match_limit, cand, prev, &best_len, &best_off);

        if (best_len >= MIN_MATCH) {
            dp = emit_sequence(dst, dp, src, anchor, pos - anchor, best_off, best_len);
            int end_pos = pos + best_len;
            int ins = pos + 1;
            int ins_limit = end_pos < (mf_limit + 1) ? end_pos : (mf_limit + 1);
            while (ins < ins_limit) {
                int ih = lz4_hash4(src, ins);
                prev[ins] = head[ih];
                head[ih] = ins;
                ins++;
            }
            pos = end_pos;
            anchor = end_pos;
        } else {
            pos++;
        }
    }

    dp = emit_sequence(dst, dp, src, anchor, src_len - anchor, 0, 0);
    return dp;
}

static int lz4_decompress_block(const int *src, int comp_len, int *dst, int dst_cap) {
    int sp = 0;
    int dp = 0;
    while (sp < comp_len) {
        int token = src[sp++];
        int lit_len = (token >> 4) & 15;
        if (lit_len == 15) {
            int extra = 255;
            while (extra == 255) {
                if (sp >= comp_len) return -1;
                extra = src[sp++];
                lit_len += extra;
            }
        }
        if (sp + lit_len > comp_len || dp + lit_len > dst_cap) {
            return -1;
        }
        for (int i = 0; i < lit_len; i++) {
            dst[dp++] = src[sp++];
        }
        if (sp >= comp_len) {
            break;
        }
        if (sp + 2 > comp_len) {
            return -1;
        }
        int off = (src[sp] & 255) | ((src[sp + 1] & 255) << 8);
        sp += 2;
        if (off <= 0 || off > dp) {
            return -1;
        }
        int match_len = (token & 15) + MIN_MATCH;
        if ((token & 15) == 15) {
            int extra = 255;
            while (extra == 255) {
                if (sp >= comp_len) return -1;
                extra = src[sp++];
                match_len += extra;
            }
        }
        if (dp + match_len > dst_cap) {
            return -1;
        }
        for (int i = 0; i < match_len; i++) {
            dst[dp] = dst[dp - off];
            dp++;
        }
    }
    return dp;
}

int main(void) {
    uint32_t crc_tbl[256];
    init_crc32_table(crc_tbl);

    int *raw = (int *)malloc((size_t)BLOCK_BYTES * sizeof(int));
    int *comp = (int *)malloc((size_t)COMP_CAP * sizeof(int));
    int *dec = (int *)malloc((size_t)BLOCK_BYTES * sizeof(int));
    int *head = (int *)malloc((size_t)HASH_SIZE * sizeof(int));
    int *prev = (int *)malloc((size_t)BLOCK_BYTES * sizeof(int));
    if (!raw || !comp || !dec || !head || !prev) {
        free(raw);
        free(comp);
        free(dec);
        free(head);
        free(prev);
        return 2;
    }

    int64_t total_raw = 0;
    int64_t total_comp = 0;
    uint32_t raw_crc = 0xFFFFFFFFU;
    uint32_t dec_crc = 0xFFFFFFFFU;
    uint32_t comp_crc = 0xFFFFFFFFU;
    int all_exact = 1;

    for (int blk = 0; blk < NUM_BLOCKS; blk++) {
        generate_telemetry_block(raw, BLOCK_BYTES, blk);
        int clen = lz4_compress_block(raw, BLOCK_BYTES, comp, head, prev);
        int dlen = lz4_decompress_block(comp, clen, dec, BLOCK_BYTES);
        if (dlen != BLOCK_BYTES) {
            all_exact = 0;
        } else {
            for (int i = 0; i < BLOCK_BYTES; i++) {
                if (dec[i] != raw[i]) {
                    all_exact = 0;
                    break;
                }
            }
        }
        total_raw += (int64_t)BLOCK_BYTES;
        total_comp += (int64_t)clen;
        raw_crc = crc32_update(raw_crc, crc_tbl, raw, BLOCK_BYTES);
        dec_crc = crc32_update(dec_crc, crc_tbl, dec, BLOCK_BYTES);
        comp_crc = crc32_update(comp_crc, crc_tbl, comp, clen);
    }

    raw_crc ^= 0xFFFFFFFFU;
    dec_crc ^= 0xFFFFFFFFU;
    comp_crc ^= 0xFFFFFFFFU;
    if (raw_crc != dec_crc) {
        all_exact = 0;
    }

    printf(
        "comp_lz4_block_hash_chain blocks=%d block_bytes=%d raw_bytes=%lld comp_bytes=%lld "
        "raw_crc32=%08x dec_crc32=%08x comp_crc32=%08x exact=%d\n",
        NUM_BLOCKS,
        BLOCK_BYTES,
        (long long)total_raw,
        (long long)total_comp,
        raw_crc,
        dec_crc,
        comp_crc,
        all_exact
    );

    free(raw);
    free(comp);
    free(dec);
    free(head);
    free(prev);
    return all_exact ? 0 : 1;
}
