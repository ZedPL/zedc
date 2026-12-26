/*
 * Coreutils grep-style Boyer-Moore-Horspool Multi-Line Substring Search
 * Benchmark (Strict C99, -ffp-contract=off).
 *
 * Bit-exact C99 counterpart to `coreutils_grep_boyer_moore.zed`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    CORPUS_BYTES = 524288,
    MAX_LINES = 16384,
    N_PATTERNS = 12,
    N_ROUNDS_BASE = 36,
    ALPHA_SIZE = 256,
    LCG_MASK = 2147483647,
    SEED_INIT = 135792468
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t total_matches;
    int64_t lines_matched;
    int64_t sum_lines;
    int64_t sum_offsets;
    Hash64 hash;
} SearchAcc;

static int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = (uint64_t)(h.hi ^ whi) * 435ULL
                 + (xlo & 16777215ULL) * 256ULL
                 + (plo >> 32);
    Hash64 out = {(uint32_t)(nhi & 0xffffffffULL), (uint32_t)(plo & 0xffffffffULL)};
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    return fnv64_mix(h, (uint32_t)((uv >> 32) & 0xffffffffULL), (uint32_t)(uv & 0xffffffffULL));
}

static int buf_push_str(uint8_t *buf, int pos, const char *s) {
    for (int i = 0; s[i] != '\0'; i++) {
        buf[pos++] = (uint8_t)s[i];
    }
    return pos;
}

static int buf_push_dec6(uint8_t *buf, int pos, int v) {
    int x = v % 1000000;
    buf[pos + 0] = (uint8_t)('0' + (x / 100000) % 10);
    buf[pos + 1] = (uint8_t)('0' + (x / 10000) % 10);
    buf[pos + 2] = (uint8_t)('0' + (x / 1000) % 10);
    buf[pos + 3] = (uint8_t)('0' + (x / 100) % 10);
    buf[pos + 4] = (uint8_t)('0' + (x / 10) % 10);
    buf[pos + 5] = (uint8_t)('0' + (x % 10));
    return pos + 6;
}

static int buf_push_hex4(uint8_t *buf, int pos, int v) {
    static const char HEX[16] = "0123456789abcdef";
    buf[pos + 0] = (uint8_t)HEX[(v >> 12) & 15];
    buf[pos + 1] = (uint8_t)HEX[(v >> 8) & 15];
    buf[pos + 2] = (uint8_t)HEX[(v >> 4) & 15];
    buf[pos + 3] = (uint8_t)HEX[v & 15];
    return pos + 4;
}

static const char *sev_token(int idx) {
    static const char *const SEVS[8] = {
        "INFO", "WARN", "ERROR", "DEBUG", "TRACE", "INFO", "WARN", "FATAL"
    };
    return SEVS[idx & 7];
}

static const char *subsys_token(int idx) {
    static const char *const SUBS[8] = {
        "net/http", "core/sched", "mem/arena", "fs/journal",
        "grep/bmh", "crypto/sha", "auth/token", "io/epoll"
    };
    return SUBS[idx & 7];
}

static const char *msg_token(int idx) {
    static const char *const MSGS[16] = {
        "timeout_ms", "checksum_err", "retry_limit", "connection_reset",
        "overflow_guard", "boyer_moore", "needle_hit", "deadlock_warn",
        "packet_drop", "cache_miss", "frame_sync", "buffer_full",
        "socket_eof", "quota_exceed", "worker_idle", "lease_renew"
    };
    return MSGS[idx & 15];
}

static int generate_corpus(uint8_t *corpus, int *line_starts, int *line_ends) {
    int64_t seed = SEED_INIT;
    int pos = 0;
    int n_lines = 0;
    while (pos < CORPUS_BYTES && n_lines < MAX_LINES) {
        int64_t r0 = lcg_next(seed);
        int64_t r1 = lcg_next(r0);
        int64_t r2 = lcg_next(r1);
        int64_t r3 = lcg_next(r2);
        seed = r3;

        const char *sev = sev_token((int)(r0 & 7));
        const char *sub = subsys_token((int)((r0 >> 3) & 7));
        const char *m1 = msg_token((int)((r1 >> 4) & 15));
        const char *m2 = msg_token((int)((r2 >> 4) & 15));
        const char *m3 = msg_token((int)((r3 >> 16) & 15));
        int has_tag = (n_lines % 3 == 0) ? 1 : 0;

        int est = 9 + (int)strlen(sev) + 1 + (int)strlen(sub) + 1
                + (int)strlen(m1) + 1 + (int)strlen(m2) + 10
                + (has_tag ? (5 + (int)strlen(m3)) : 0) + 1;
        if (pos + est > CORPUS_BYTES) {
            line_starts[n_lines] = pos;
            while (pos < CORPUS_BYTES - 1) {
                corpus[pos++] = (uint8_t)'.';
            }
            line_ends[n_lines] = pos;
            corpus[pos++] = (uint8_t)'\n';
            n_lines++;
            break;
        }

        int start = pos;
        corpus[pos++] = (uint8_t)'[';
        pos = buf_push_dec6(corpus, pos, n_lines);
        corpus[pos++] = (uint8_t)']';
        corpus[pos++] = (uint8_t)' ';
        pos = buf_push_str(corpus, pos, sev);
        corpus[pos++] = (uint8_t)' ';
        pos = buf_push_str(corpus, pos, sub);
        corpus[pos++] = (uint8_t)' ';
        pos = buf_push_str(corpus, pos, m1);
        corpus[pos++] = (uint8_t)' ';
        pos = buf_push_str(corpus, pos, m2);
        pos = buf_push_str(corpus, pos, " code=");
        pos = buf_push_hex4(corpus, pos, (int)(r3 & 65535));
        if (has_tag) {
            pos = buf_push_str(corpus, pos, " tag=");
            pos = buf_push_str(corpus, pos, m3);
        }
        line_starts[n_lines] = start;
        line_ends[n_lines] = pos;
        corpus[pos++] = (uint8_t)'\n';
        n_lines++;
    }
    return n_lines;
}

static void bmh_build_table(const uint8_t *pat, int pat_len, int *shift) {
    for (int i = 0; i < ALPHA_SIZE; i++) {
        shift[i] = pat_len;
    }
    int last = pat_len - 1;
    for (int i = 0; i < last; i++) {
        shift[pat[i]] = last - i;
    }
}

static void bmh_search_corpus(
    const uint8_t *corpus,
    const int *line_starts,
    const int *line_ends,
    int n_lines,
    const uint8_t *pat,
    int pat_len,
    const int *shift,
    SearchAcc *acc
) {
    int last = pat_len - 1;
    int64_t total_matches = acc->total_matches;
    int64_t lines_matched = acc->lines_matched;
    int64_t sum_lines = acc->sum_lines;
    int64_t sum_offsets = acc->sum_offsets;
    Hash64 h = acc->hash;

    for (int li = 0; li < n_lines; li++) {
        int pos = line_starts[li];
        int limit = line_ends[li] - pat_len;
        int line_hits = 0;
        int64_t line_no = (int64_t)li + 1;
        while (pos <= limit) {
            int j = last;
            while (j >= 0 && corpus[pos + j] == pat[j]) {
                j--;
            }
            if (j < 0) {
                line_hits++;
                total_matches++;
                sum_lines += line_no;
                sum_offsets += (int64_t)pos;
                h = fnv64_i64(fnv64_i64(h, line_no), (int64_t)pos);
                pos += pat_len;
            } else {
                pos += shift[corpus[pos + last]];
            }
        }
        if (line_hits > 0) {
            lines_matched++;
        }
    }

    acc->total_matches = total_matches;
    acc->lines_matched = lines_matched;
    acc->sum_lines = sum_lines;
    acc->sum_offsets = sum_offsets;
    acc->hash = h;
}

static void perturb_corpus_round(uint8_t *corpus, int round_idx) {
    for (int k = 0; k < 16; k++) {
        int idx = (round_idx * 131071 + k * 997) & (CORPUS_BYTES - 1);
        uint8_t b = corpus[idx];
        if (b >= (uint8_t)'a' && b <= (uint8_t)'z') {
            corpus[idx] = (uint8_t)(b - 32);
        } else if (b >= (uint8_t)'A' && b <= (uint8_t)'Z') {
            corpus[idx] = (uint8_t)(b + 32);
        }
    }
}

static int parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) {
            return 1000000;
        }
    }
    return (int)acc;
}

static int parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0) {
            int v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    static const char *const PATTERNS[N_PATTERNS] = {
        "ERROR",
        "timeout_ms",
        "connection_reset",
        "mem/arena",
        "WARN",
        "checksum_err",
        "retry_limit",
        "boyer_moore",
        "fs/journal",
        "deadlock",
        "io/epoll",
        "NO_SUCH_NEEDLE!"
    };

    int scale = parse_scale(argc, argv);
    int total_rounds = N_ROUNDS_BASE * scale;

    uint8_t *corpus = (uint8_t *)malloc((size_t)CORPUS_BYTES);
    int *line_starts = (int *)malloc((size_t)MAX_LINES * sizeof(int));
    int *line_ends = (int *)malloc((size_t)MAX_LINES * sizeof(int));
    if (corpus == NULL || line_starts == NULL || line_ends == NULL) {
        free(corpus);
        free(line_starts);
        free(line_ends);
        return 1;
    }

    int n_lines = generate_corpus(corpus, line_starts, line_ends);
    int shift[ALPHA_SIZE];
    SearchAcc acc;
    acc.total_matches = 0;
    acc.lines_matched = 0;
    acc.sum_lines = 0;
    acc.sum_offsets = 0;
    acc.hash.hi = 3421674724U;
    acc.hash.lo = 2216829733U;

    for (int r = 0; r < total_rounds; r++) {
        if (r > 0) {
            perturb_corpus_round(corpus, r);
        }
        for (int p = 0; p < N_PATTERNS; p++) {
            const uint8_t *pat = (const uint8_t *)PATTERNS[p];
            int pat_len = (int)strlen(PATTERNS[p]);
            bmh_build_table(pat, pat_len, shift);
            bmh_search_corpus(
                corpus, line_starts, line_ends, n_lines, pat, pat_len, shift, &acc
            );
        }
    }

    Hash64 hf = fnv64_i64(fnv64_i64(acc.hash, acc.total_matches), acc.lines_matched);
    hf = fnv64_i64(fnv64_i64(hf, acc.sum_lines), acc.sum_offsets);
    hf = fnv64_i64(hf, (int64_t)n_lines);

    int ok = (n_lines > 0) && (acc.total_matches > 0) && (acc.lines_matched > 0)
          && (acc.sum_offsets > 0);
    printf(
        "coreutils_grep_boyer_moore scale=%d corpus_bytes=%d lines=%d patterns=%d"
        " rounds=%d total_matches=%lld lines_matched=%lld sum_lines=%lld"
        " sum_offsets=%lld ok=%d checksum=%08x%08x\n",
        scale, CORPUS_BYTES, n_lines, N_PATTERNS, total_rounds,
        (long long)acc.total_matches, (long long)acc.lines_matched,
        (long long)acc.sum_lines, (long long)acc.sum_offsets,
        ok ? 1 : 0, hf.hi, hf.lo
    );

    free(corpus);
    free(line_starts);
    free(line_ends);
    return ok ? 0 : 1;
}
