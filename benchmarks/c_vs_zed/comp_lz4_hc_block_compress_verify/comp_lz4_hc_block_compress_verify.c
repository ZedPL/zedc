/*
 * Deterministic LZ4-HC Block Compression & Exact Round-Trip Verification Benchmark (C99).
 *
 * Workload over a 256 KiB structured synthetic corpus (4 x 64 KiB blocks per scale=1):
 *   1. Four structured synthetic block regimes: telemetry logs, RLE/overlapping periodic frames,
 *      long-distance mutated dictionary clones, and mixed-entropy incompressible/motif bursts.
 *   2. LZ4-HC 8192-bucket hash-chain match finder (chain_limit=48, good_match=128) with
 *      2-step lazy matching and standard LZ4 block token/literal/offset/match encoding.
 *   3. Exact byte-for-byte LZ4 block decoder with overlapping RLE copy support, full byte
 *      equality verification, and split-limb 64-bit FNV-1a checksums.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BLOCK_SIZE 65536
#define CORPUS_BLOCKS 4
#define ROUNDS_PER_SCALE 8
#define HASH_SIZE 8192
#define HASH_MASK 8191
#define HASH_MUL 2654435761ULL
#define MIN_MATCH 4
#define LAST_LITERALS 5
#define MF_LIMIT 12
#define MAX_DISTANCE 65535
#define CHAIN_LIMIT 48
#define GOOD_MATCH 128
#define U32_MASK 0xFFFFFFFFULL
#define MAX_COMP_SIZE (BLOCK_SIZE + (BLOCK_SIZE / 255) + 64)

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int best_len;
    int best_off;
    int steps;
} MatchRes;

typedef struct {
    int comp_len;
    int64_t matches;
    int64_t lazy1_wins;
    int64_t lazy2_wins;
    int64_t literals;
    int64_t chain_steps;
} CompStats;

typedef struct {
    int64_t raw_bytes;
    int64_t comp_bytes;
    int64_t matches;
    int64_t lazy1_wins;
    int64_t lazy2_wins;
    int64_t literals;
    int64_t chain_steps;
    int64_t blocks_ok;
    int64_t mismatches;
    Hash64 raw_fnv;
    Hash64 comp_fnv;
    Hash64 dec_fnv;
} BenchAcc;

static inline uint64_t rng_next(uint64_t s) {
    return (s * 1664525ULL + 1013904223ULL) & U32_MASK;
}

static inline int rem_u(int64_t a, int m) {
    return (int)(a - (a / m) * m);
}

static inline Hash64 fnv_byte(Hash64 h, int b) {
    uint64_t x = (uint64_t)(h.lo ^ (uint32_t)(b & 255));
    uint64_t p = x * 435ULL;
    uint64_t nh = ((uint64_t)h.hi * 435ULL + (p >> 32) + ((x & 16777215ULL) * 256ULL)) & U32_MASK;
    Hash64 out = {(uint32_t)nh, (uint32_t)(p & U32_MASK)};
    return out;
}

static inline Hash64 fnv_i64(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv_byte(h, (int)((u >> (k * 8)) & 255ULL));
    }
    return h;
}

static inline int hash4(const uint8_t *src, int p) {
    uint64_t lo16 = (uint64_t)src[p] | ((uint64_t)src[p + 1] << 8);
    uint64_t hi16 = (uint64_t)src[p + 2] | ((uint64_t)src[p + 3] << 8);
    uint64_t t0 = lo16 * HASH_MUL;
    uint64_t t1 = ((hi16 * HASH_MUL) & 65535ULL) * 65536ULL;
    uint64_t prod = (t0 + t1) & U32_MASK;
    return (int)((prod >> 19) & HASH_MASK);
}

static int emit_ascii(uint8_t *dst, int pos, const char *s) {
    for (int i = 0; s[i] != '\0' && pos < BLOCK_SIZE; i++) {
        dst[pos++] = (uint8_t)s[i];
    }
    return pos;
}

static int emit_hex4(uint8_t *dst, int pos, int v) {
    for (int k = 0; k < 4 && pos < BLOCK_SIZE; k++) {
        int d = (v >> ((3 - k) * 4)) & 15;
        dst[pos++] = (uint8_t)(d < 10 ? (48 + d) : (87 + d));
    }
    return pos;
}

static int emit_dec3(uint8_t *dst, int pos, int v) {
    int x = rem_u(v, 1000);
    if (pos < BLOCK_SIZE) dst[pos++] = (uint8_t)(48 + x / 100);
    int r = x - (x / 100) * 100;
    if (pos < BLOCK_SIZE) dst[pos++] = (uint8_t)(48 + r / 10);
    if (pos < BLOCK_SIZE) dst[pos++] = (uint8_t)(48 + (r - (r / 10) * 10));
    return pos;
}

static void gen_regime0_telemetry(uint8_t *dst, int blk) {
    uint64_t rng = ((uint64_t)(blk + 1) * 2654435761ULL + 17ULL) & U32_MASK;
    int pos = 0;
    int rec = 0;
    while (pos < BLOCK_SIZE) {
        rng = rng_next(rng);
        if (rec > 4 && rem_u(rec, 7) == 0 && pos >= 128) {
            int back = 64 + (int)((rng >> 8) & 127ULL);
            int span = 48 + (int)((rng >> 16) & 31ULL);
            int start = pos - back;
            if (start < 0) start = 0;
            for (int k = 0; k < span && pos < BLOCK_SIZE; k++) {
                dst[pos] = dst[start + k];
                pos++;
            }
        } else {
            pos = emit_ascii(dst, pos, "{\"id\":");
            pos = emit_hex4(dst, pos, (int)(rng & 65535ULL));
            pos = emit_ascii(dst, pos, ",\"svc\":\"node-");
            pos = emit_dec3(dst, pos, (int)((rng >> 16) & 63ULL));
            pos = emit_ascii(dst, pos, "\",\"op\":\"sync_ok\",\"lat\":");
            pos = emit_dec3(dst, pos, (int)((rng >> 10) & 511ULL));
            if (rem_u(rec, 19) == 0) {
                pos = emit_ascii(dst, pos, ",\"msg\":\"heartbeat_cluster_node_status_ok_v2\"");
            }
            pos = emit_ascii(dst, pos, "}\n");
        }
        rec++;
    }
}

static void gen_regime1_rle_periodic(uint8_t *dst, int blk) {
    static const uint8_t pat3[3] = {76, 90, 52};
    static const uint8_t pat7[7] = {17, 34, 51, 68, 85, 102, 119};
    uint64_t rng = ((uint64_t)(blk + 1) * 1597334677ULL + 99ULL) & U32_MASK;
    int pos = 0;
    while (pos < BLOCK_SIZE) {
        rng = rng_next(rng);
        int kind = (int)(rng & 3ULL);
        int val = (int)((rng >> 8) & 255ULL);
        if (kind == 0) {
            int run = 12 + rem_u((int)(rng >> 16), 52);
            for (int k = 0; k < run && pos < BLOCK_SIZE; k++) {
                dst[pos++] = (uint8_t)val;
            }
        } else if (kind == 1) {
            int run = 18 + rem_u((int)(rng >> 16), 60);
            for (int k = 0; k < run && pos < BLOCK_SIZE; k++) {
                dst[pos++] = (uint8_t)((pat3[rem_u(k, 3)] + (val & 7)) & 255);
            }
        } else if (kind == 2) {
            int run = 28 + rem_u((int)(rng >> 16), 70);
            for (int k = 0; k < run && pos < BLOCK_SIZE; k++) {
                dst[pos++] = (uint8_t)((pat7[rem_u(k, 7)] ^ (val & 15)) & 255);
            }
        } else {
            if (pos < BLOCK_SIZE) dst[pos++] = 76;
            if (pos < BLOCK_SIZE) dst[pos++] = 90;
            if (pos < BLOCK_SIZE) dst[pos++] = 52;
            if (pos < BLOCK_SIZE) dst[pos++] = 72;
            for (int k = 0; k < 12 && pos < BLOCK_SIZE; k++) {
                rng = rng_next(rng);
                dst[pos++] = (uint8_t)((rng >> 16) & 255ULL);
            }
        }
    }
}

static void gen_regime2_long_dict(uint8_t *dst, int blk) {
    uint64_t rng = ((uint64_t)(blk + 1) * 2246822519ULL + 313ULL) & U32_MASK;
    int pos = 0;
    int idx = 0;
    while (pos < 4096) {
        rng = rng_next(rng);
        pos = emit_ascii(dst, pos, "key_");
        pos = emit_hex4(dst, pos, idx);
        pos = emit_ascii(dst, pos, "=val_");
        pos = emit_hex4(dst, pos, (int)(rng & 65535ULL));
        pos = emit_ascii(dst, pos, "_seg_");
        pos = emit_dec3(dst, pos, rem_u(idx, 64));
        pos = emit_ascii(dst, pos, ";\n");
        idx++;
    }
    while (pos < BLOCK_SIZE) {
        rng = rng_next(rng);
        int hdr = 12 + (int)(rng & 15ULL);
        for (int k = 0; k < hdr && pos < BLOCK_SIZE; k++) {
            rng = rng_next(rng);
            dst[pos++] = (uint8_t)(33 + rem_u((int)(rng >> 16), 90));
        }
        rng = rng_next(rng);
        int dist_sel = (int)(rng & 3ULL);
        int dist = 256;
        if (dist_sel == 1) dist = 4096;
        else if (dist_sel == 2) dist = 24576;
        else if (dist_sel == 3) dist = 57344;
        if (dist >= pos) dist = pos - 64;
        if (dist < 1) dist = 1;
        int span = 96 + (int)((rng >> 8) & 127ULL);
        int src_p = pos - dist;
        int mut_at = rem_u((int)(rng >> 16), 48) + 8;
        for (int k = 0; k < span && pos < BLOCK_SIZE; k++) {
            uint8_t b = dst[src_p + k];
            if (k == mut_at || k == mut_at + 29) {
                b = (uint8_t)((b ^ 23) & 255);
            }
            dst[pos++] = b;
        }
    }
}

static void gen_regime3_mixed_entropy(uint8_t *dst, int blk) {
    static const uint32_t motifs[8] = {
        0xCAFEBABEU, 0x13579BDFU, 0x2468ACE0U, 0x7F3E1D0CU,
        0x91827364U, 0x55AA33CCU, 0xA55A0FF0U, 0xDEADBEEFU
    };
    uint64_t rng = ((uint64_t)(blk + 1) * 3266489917ULL + 701ULL) & U32_MASK;
    int pos = 0;
    int phase = 0;
    while (pos < BLOCK_SIZE) {
        rng = rng_next(rng);
        if ((phase & 1) == 0) {
            int len = 300 + (int)(rng & 127ULL);
            for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                rng = rng_next(rng);
                dst[pos++] = (uint8_t)((rng >> 16) & 255ULL);
            }
        } else {
            int len = 180 + (int)(rng & 127ULL);
            int m_idx = (int)((rng >> 8) & 7ULL);
            uint32_t m0 = motifs[m_idx];
            uint32_t m1 = motifs[(m_idx + 3) & 7];
            for (int k = 0; k < len && pos < BLOCK_SIZE; k++) {
                uint32_t w = ((k & 4) == 0) ? m0 : m1;
                dst[pos++] = (uint8_t)((w >> ((k & 3) * 8)) & 255U);
            }
        }
        phase++;
    }
}

static void generate_block(uint8_t *dst, int blk) {
    int r = rem_u(blk, 4);
    if (r == 0) gen_regime0_telemetry(dst, blk);
    else if (r == 1) gen_regime1_rle_periodic(dst, blk);
    else if (r == 2) gen_regime2_long_dict(dst, blk);
    else gen_regime3_mixed_entropy(dst, blk);
}

static inline void insert_pos(const uint8_t *src, int *head, int *chain, int p) {
    int h = hash4(src, p);
    chain[p] = head[h];
    head[h] = p;
}

static MatchRes find_best_match(const uint8_t *src, const int *head, const int *chain,
                                int pos, int mlimit) {
    int h = hash4(src, pos);
    int cur = head[h];
    int best_len = 0;
    int best_off = 0;
    int steps = 0;
    int max_len = mlimit - pos;
    while (cur >= 0 && steps < CHAIN_LIMIT) {
        int off = pos - cur;
        if (off > MAX_DISTANCE) break;
        steps++;
        int ok = 1;
        if (best_len >= MIN_MATCH && src[cur + best_len] != src[pos + best_len]) {
            ok = 0;
        }
        if (ok && src[cur] == src[pos] && src[cur + 1] == src[pos + 1]
            && src[cur + 2] == src[pos + 2] && src[cur + 3] == src[pos + 3]) {
            int ml = MIN_MATCH;
            while (ml < max_len && src[cur + ml] == src[pos + ml]) {
                ml++;
            }
            if (ml > best_len) {
                best_len = ml;
                best_off = off;
                if (best_len >= GOOD_MATCH || best_len == max_len) break;
            }
        }
        cur = chain[cur];
    }
    MatchRes res = {best_len, best_off, steps};
    return res;
}

static int emit_len_ext(uint8_t *out, int op, int rem) {
    while (rem >= 255) {
        out[op++] = 255;
        rem -= 255;
    }
    out[op++] = (uint8_t)rem;
    return op;
}

static int emit_sequence(uint8_t *out, int op, const uint8_t *src,
                         int anchor, int lit_len, int m_off, int m_len) {
    int lit_nib = lit_len < 15 ? lit_len : 15;
    int match_base = m_len - MIN_MATCH;
    int match_nib = match_base < 15 ? match_base : 15;
    out[op++] = (uint8_t)((lit_nib << 4) | match_nib);
    if (lit_len >= 15) op = emit_len_ext(out, op, lit_len - 15);
    for (int k = 0; k < lit_len; k++) out[op++] = src[anchor + k];
    out[op++] = (uint8_t)(m_off & 255);
    out[op++] = (uint8_t)((m_off >> 8) & 255);
    if (match_base >= 15) op = emit_len_ext(out, op, match_base - 15);
    return op;
}

static int emit_last_literals(uint8_t *out, int op, const uint8_t *src, int anchor, int lit_len) {
    int lit_nib = lit_len < 15 ? lit_len : 15;
    out[op++] = (uint8_t)(lit_nib << 4);
    if (lit_len >= 15) op = emit_len_ext(out, op, lit_len - 15);
    for (int k = 0; k < lit_len; k++) out[op++] = src[anchor + k];
    return op;
}

static CompStats lz4_hc_compress(const uint8_t *src, int src_len, uint8_t *out,
                                 int *head, int *chain) {
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int i = 0; i < src_len; i++) chain[i] = -1;

    int mf_end = src_len - MF_LIMIT;
    int mlimit = src_len - LAST_LITERALS;
    int ip = 0;
    int anchor = 0;
    int next_ins = 0;
    int op = 0;
    CompStats st = {0, 0, 0, 0, 0, 0};

    while (ip <= mf_end) {
        while (next_ins < ip) {
            insert_pos(src, head, chain, next_ins);
            next_ins++;
        }
        MatchRes m0 = find_best_match(src, head, chain, ip, mlimit);
        st.chain_steps += m0.steps;
        insert_pos(src, head, chain, ip);
        next_ins = ip + 1;

        if (m0.best_len < MIN_MATCH) {
            ip++;
            continue;
        }
        if (ip + 1 <= mf_end && m0.best_len < GOOD_MATCH) {
            MatchRes m1 = find_best_match(src, head, chain, ip + 1, mlimit);
            st.chain_steps += m1.steps;
            insert_pos(src, head, chain, ip + 1);
            next_ins = ip + 2;
            if (m1.best_len >= m0.best_len + 2) {
                ip++;
                m0 = m1;
                st.lazy1_wins++;
                if (ip + 1 <= mf_end && m0.best_len < GOOD_MATCH) {
                    MatchRes m2 = find_best_match(src, head, chain, ip + 1, mlimit);
                    st.chain_steps += m2.steps;
                    insert_pos(src, head, chain, ip + 1);
                    next_ins = ip + 2;
                    if (m2.best_len >= m0.best_len + 2) {
                        ip++;
                        m0 = m2;
                        st.lazy2_wins++;
                    }
                }
            }
        }
        int lit_len = ip - anchor;
        op = emit_sequence(out, op, src, anchor, lit_len, m0.best_off, m0.best_len);
        st.literals += lit_len;
        st.matches++;
        ip += m0.best_len;
        anchor = ip;
    }
    int tail_lits = src_len - anchor;
    op = emit_last_literals(out, op, src, anchor, tail_lits);
    st.literals += tail_lits;
    st.comp_len = op;
    return st;
}

static int lz4_block_decode(const uint8_t *comp, int comp_len, uint8_t *dec, int dst_cap) {
    int ci = 0;
    int di = 0;
    while (ci < comp_len) {
        int tok = comp[ci++];
        int lit_len = tok >> 4;
        if (lit_len == 15) {
            int b = 255;
            while (b == 255 && ci < comp_len) {
                b = comp[ci++];
                lit_len += b;
            }
        }
        if (ci + lit_len > comp_len || di + lit_len > dst_cap) return -1;
        for (int k = 0; k < lit_len; k++) dec[di++] = comp[ci++];
        if (ci >= comp_len) break;
        if (ci + 2 > comp_len) return -1;
        int off = (int)comp[ci] | ((int)comp[ci + 1] << 8);
        ci += 2;
        if (off < 1 || off > di) return -1;
        int match_len = (tok & 15) + MIN_MATCH;
        if ((tok & 15) == 15) {
            int b = 255;
            while (b == 255 && ci < comp_len) {
                b = comp[ci++];
                match_len += b;
            }
        }
        if (di + match_len > dst_cap) return -1;
        for (int k = 0; k < match_len; k++) {
            dec[di] = dec[di - off];
            di++;
        }
    }
    return di;
}

static int parse_scale_str(const char *s) {
    if (!s || s[0] == '\0') return 1;
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 100) return 1;
        acc = acc * 10 + d;
    }
    return (acc >= 1 && acc <= 64) ? acc : 1;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        if (a[0] == '-' && a[1] == '-' && a[2] == 's' && a[3] == 'c'
            && a[4] == 'a' && a[5] == 'l' && a[6] == 'e' && a[7] == '\0' && i + 1 < argc) {
            return parse_scale_str(argv[i + 1]);
        }
    }
    return (argc > 1) ? parse_scale_str(argv[1]) : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int rounds = scale * ROUNDS_PER_SCALE;
    int num_blocks = rounds * CORPUS_BLOCKS;

    uint8_t *src = (uint8_t *)malloc(BLOCK_SIZE);
    uint8_t *comp = (uint8_t *)malloc(MAX_COMP_SIZE);
    uint8_t *dec = (uint8_t *)malloc(BLOCK_SIZE);
    int *head = (int *)malloc(HASH_SIZE * sizeof(int));
    int *chain = (int *)malloc(BLOCK_SIZE * sizeof(int));
    if (!src || !comp || !dec || !head || !chain) return 2;

    BenchAcc acc = {0, 0, 0, 0, 0, 0, 0, 0, 0,
                    {3421674724U, 2216829733U},
                    {3421674724U, 2216829733U},
                    {3421674724U, 2216829733U}};

    for (int blk = 0; blk < num_blocks; blk++) {
        generate_block(src, blk);
        CompStats st = lz4_hc_compress(src, BLOCK_SIZE, comp, head, chain);
        int dec_len = lz4_block_decode(comp, st.comp_len, dec, BLOCK_SIZE);

        int64_t mm = (dec_len == BLOCK_SIZE) ? 0 : BLOCK_SIZE;
        for (int i = 0; i < BLOCK_SIZE; i++) {
            acc.raw_fnv = fnv_byte(acc.raw_fnv, src[i]);
            if (dec_len == BLOCK_SIZE) {
                acc.dec_fnv = fnv_byte(acc.dec_fnv, dec[i]);
                if (dec[i] != src[i]) mm++;
            }
        }
        for (int i = 0; i < st.comp_len; i++) {
            acc.comp_fnv = fnv_byte(acc.comp_fnv, comp[i]);
        }
        acc.raw_bytes += BLOCK_SIZE;
        acc.comp_bytes += st.comp_len;
        acc.matches += st.matches;
        acc.lazy1_wins += st.lazy1_wins;
        acc.lazy2_wins += st.lazy2_wins;
        acc.literals += st.literals;
        acc.chain_steps += st.chain_steps;
        acc.mismatches += mm;
        if (dec_len == BLOCK_SIZE && mm == 0) acc.blocks_ok++;
    }

    int ok = (acc.blocks_ok == num_blocks && acc.mismatches == 0
              && acc.raw_fnv.hi == acc.dec_fnv.hi && acc.raw_fnv.lo == acc.dec_fnv.lo) ? 1 : 0;
    Hash64 h = acc.comp_fnv;
    h = fnv_i64(h, (int64_t)acc.raw_fnv.hi);
    h = fnv_i64(h, (int64_t)acc.raw_fnv.lo);
    h = fnv_i64(h, acc.comp_bytes);
    h = fnv_i64(h, acc.matches);
    h = fnv_i64(h, acc.lazy1_wins);
    h = fnv_i64(h, acc.lazy2_wins);
    h = fnv_i64(h, acc.literals);
    h = fnv_i64(h, acc.chain_steps);

    printf("comp_lz4_hc_block_compress_verify scale=%d rounds=%d corpus_bytes=%d blocks=%d"
           " raw_bytes=%lld comp_bytes=%lld matches=%lld lazy1=%lld lazy2=%lld literals=%lld"
           " chain_steps=%lld blocks_ok=%lld mismatches=%lld ok=%d checksum=%08x%08x\n",
           scale, rounds, CORPUS_BLOCKS * BLOCK_SIZE, num_blocks, (long long)acc.raw_bytes,
           (long long)acc.comp_bytes,
           (long long)acc.matches, (long long)acc.lazy1_wins, (long long)acc.lazy2_wins,
           (long long)acc.literals, (long long)acc.chain_steps, (long long)acc.blocks_ok,
           (long long)acc.mismatches, ok, h.hi, h.lo);

    free(src);
    free(comp);
    free(dec);
    free(head);
    free(chain);
    return ok ? 0 : 1;
}
