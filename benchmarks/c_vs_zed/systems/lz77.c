#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum {
    CORPUS_LEN = 65536,
    WIN_SIZE = 4096,
    WIN_MASK = 4095,
    HASH_SIZE = 4096,
    HASH_MASK = 4095,
    MAX_CHAIN = 16,
    MIN_MATCH = 3,
    MAX_MATCH = 64
};

static int64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static uint32_t fnv1a_32(const uint8_t *buf, size_t n) {
    uint32_t h = 2166136261u;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint32_t)buf[i];
        h *= 16777619u;
    }
    return h;
}

static void generate_corpus(uint8_t *out, size_t n) {
    static const char *phrases[8] = {
        "fn process_frame(buf: [int], len: int) -> int {\n",
        "    loop i { initial acc = 2166136261; while i < len;\n",
        "    if state == 0 { emit_match(dist, best_len); }\n",
        "    // zedpl systems benchmark telemetry record id=",
        "    struct Packet { tag: int, size: int, crc: int }\n",
        "    match status { #ok(v) -> v, #err(e) -> 0 - 1 }\n",
        "    acc' = bitXor(acc, byte_val) * 16777619;\n",
        "    return checksum_finalize(acc, len);\n}\n"
    };
    int64_t seed = 13374219LL;
    size_t pos = 0;
    while (pos < n) {
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        int64_t pick = seed % 8;
        const char *p = phrases[pick];
        size_t plen = strlen(p);
        for (size_t j = 0; j < plen && pos < n; j++) {
            out[pos++] = (uint8_t)p[j];
        }
        seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
        int64_t suffix_len = 4 + (seed % 12);
        for (int64_t k = 0; k < suffix_len && pos < n; k++) {
            seed = (seed * 1103515245LL + 12345LL) % 2147483647LL;
            out[pos++] = (uint8_t)(48 + (seed % 74));
        }
        if (pos < n) {
            out[pos++] = (uint8_t)'\n';
        }
    }
}

static inline int hash3(const uint8_t *in, size_t pos) {
    return (int)(((int)in[pos] * 257 + (int)in[pos + 1] * 31 + (int)in[pos + 2]) & HASH_MASK);
}

static size_t lz77_compress(const uint8_t *in, size_t n, uint8_t *out) {
    int head[HASH_SIZE];
    int prev[WIN_SIZE];
    for (int i = 0; i < HASH_SIZE; i++) head[i] = -1;
    for (int i = 0; i < WIN_SIZE; i++) prev[i] = -1;

    size_t pos = 0;
    size_t out_len = 0;
    while (pos < n) {
        int best_len = 0;
        int best_dist = 0;
        if (pos + MIN_MATCH <= n) {
            int h = hash3(in, pos);
            int cand = head[h];
            int steps = 0;
            int min_pos = (pos > (size_t)WIN_SIZE) ? (int)(pos - (size_t)WIN_SIZE) : 0;
            while (cand >= min_pos && steps < MAX_CHAIN) {
                int dist = (int)pos - cand;
                if (dist > 0 && dist <= WIN_SIZE) {
                    int max_l = MAX_MATCH;
                    if ((int)(n - pos) < max_l) max_l = (int)(n - pos);
                    int mlen = 0;
                    while (mlen < max_l && in[cand + mlen] == in[pos + (size_t)mlen]) {
                        mlen++;
                    }
                    if (mlen > best_len) {
                        best_len = mlen;
                        best_dist = dist;
                        if (best_len == max_l) break;
                    }
                }
                int nxt = prev[cand & WIN_MASK];
                if (nxt >= cand) break;
                cand = nxt;
                steps++;
            }
        }
        int step_adv = 1;
        if (best_len >= MIN_MATCH) {
            out[out_len++] = 1u;
            out[out_len++] = (uint8_t)((best_dist >> 8) & 255);
            out[out_len++] = (uint8_t)(best_dist & 255);
            out[out_len++] = (uint8_t)best_len;
            step_adv = best_len;
        } else {
            out[out_len++] = 0u;
            out[out_len++] = in[pos];
        }
        for (int a = 0; a < step_adv; a++) {
            size_t p = pos + (size_t)a;
            if (p + MIN_MATCH <= n) {
                int h = hash3(in, p);
                prev[p & WIN_MASK] = head[h];
                head[h] = (int)p;
            }
        }
        pos += (size_t)step_adv;
    }
    return out_len;
}

static size_t lz77_decompress(const uint8_t *comp, size_t clen, uint8_t *out) {
    size_t ip = 0;
    size_t op = 0;
    while (ip < clen) {
        uint8_t tag = comp[ip++];
        if (tag == 0u) {
            out[op++] = comp[ip++];
        } else {
            int dist = ((int)comp[ip] << 8) | (int)comp[ip + 1];
            int mlen = (int)comp[ip + 2];
            ip += 3;
            for (int k = 0; k < mlen; k++) {
                out[op] = out[op - (size_t)dist];
                op++;
            }
        }
    }
    return op;
}

int main(int argc, char **argv) {
    size_t corpus_len = CORPUS_LEN;
    if (argc > 1) { int v = atoi(argv[1]); if (v > 0) corpus_len = (size_t)v; }
    uint8_t *orig = (uint8_t *)malloc(corpus_len);
    uint8_t *comp = (uint8_t *)malloc(corpus_len * 2 + 16);
    uint8_t *decomp = (uint8_t *)malloc(corpus_len + 16);
    if (!orig || !comp || !decomp) return 1;

    int64_t t0 = now_ns();
    generate_corpus(orig, corpus_len);
    size_t clen = lz77_compress(orig, corpus_len, comp);
    size_t dlen = lz77_decompress(comp, clen, decomp);
    int64_t t1 = now_ns();

    int mismatches = (dlen == corpus_len) ? 0 : 1;
    if (mismatches == 0) {
        for (size_t i = 0; i < corpus_len; i++) {
            if (orig[i] != decomp[i]) mismatches++;
        }
    }
    uint32_t h_orig = fnv1a_32(orig, corpus_len);
    uint32_t h_comp = fnv1a_32(comp, clen);
    uint32_t h_decomp = fnv1a_32(decomp, dlen);

    printf("bench=lz77 orig_bytes=%zu comp_bytes=%zu decomp_bytes=%zu mismatches=%d\n",
           corpus_len, clen, dlen, mismatches);
    printf("hashes orig=%u comp=%u decomp=%u\n", h_orig, h_comp, h_decomp);
    fprintf(stderr, "elapsed_ns=%lld\n", (long long)(t1 - t0));

    free(orig);
    free(comp);
    free(decomp);
    return (mismatches == 0 && h_orig == h_decomp) ? 0 : 1;
}
