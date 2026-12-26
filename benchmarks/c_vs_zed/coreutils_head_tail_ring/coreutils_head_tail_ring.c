/*
 * Coreutils `head -n` / `tail -n` / `head -n -K` Streaming Circular Line Ring
 * Buffer over 200,000 Deterministic Synthetic Lines (C99).
 *
 * Exercises constant-memory streaming line generation, byte-level newline
 * framing, head-window retention (`head -n 128`), circular tail-window ring
 * buffering (`tail -n 256`), delayed ring eviction (`head -n -256`), and
 * full post-stream chronological ring drain with exact boundary line checksums.
 *
 * Bit-exact C99 counterpart to `coreutils_head_tail_ring.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_LINES = 200000,
    HEAD_N = 128,
    TAIL_N = 256,
    SLOT_STRIDE = 128,
    MIN_PAYLOAD = 55,
    PAYLOAD_SPAN = 64,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_INIT = 135792468
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_byte(U64 h, int64_t b) {
    uint64_t byte = ((uint64_t)b) & 255ULL;
    uint64_t x = h.lo ^ byte;
    uint64_t prod = x * 435ULL;
    uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
    h.hi = nh;
    h.lo = prod & M32;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h = fnv_byte(h, (int64_t)((uv >> (k * 8)) & 255ULL));
    }
    return h;
}

static U64 hash_slice(const int64_t *buf, int64_t base, int64_t len) {
    U64 h = fnv_init();
    for (int64_t k = 0; k < len; ++k) {
        h = fnv_byte(h, buf[base + k]);
    }
    return h;
}

static int64_t gen_line(int64_t *line_buf, int64_t line_idx, int64_t *state_io) {
    int64_t s = lcg_next(*state_io);
    int64_t payload_len = MIN_PAYLOAD + ((s >> 10) % PAYLOAD_SPAN);
    int64_t x = line_idx;
    for (int64_t k = 5; k >= 0; --k) {
        line_buf[k] = 48 + (x % 10);
        x /= 10;
    }
    line_buf[6] = 58;
    line_buf[7] = 32;
    for (int64_t k = 0; k < payload_len; ++k) {
        s = lcg_next(s);
        line_buf[8 + k] = 33 + ((s >> 12) % 94);
    }
    line_buf[8 + payload_len] = 10;
    *state_io = s;
    return 9 + payload_len;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_lines = (int64_t)BASE_LINES * scale;

    int64_t *line_buf = (int64_t *)calloc((size_t)SLOT_STRIDE, sizeof(int64_t));
    int64_t *head_buf = (int64_t *)calloc((size_t)(HEAD_N * SLOT_STRIDE), sizeof(int64_t));
    int64_t *head_len = (int64_t *)calloc((size_t)HEAD_N, sizeof(int64_t));
    int64_t *head_seq = (int64_t *)calloc((size_t)HEAD_N, sizeof(int64_t));
    int64_t *head_hi = (int64_t *)calloc((size_t)HEAD_N, sizeof(int64_t));
    int64_t *head_lo = (int64_t *)calloc((size_t)HEAD_N, sizeof(int64_t));

    int64_t *ring_buf = (int64_t *)calloc((size_t)(TAIL_N * SLOT_STRIDE), sizeof(int64_t));
    int64_t *ring_len = (int64_t *)calloc((size_t)TAIL_N, sizeof(int64_t));
    int64_t *ring_seq = (int64_t *)calloc((size_t)TAIL_N, sizeof(int64_t));
    int64_t *ring_hi = (int64_t *)calloc((size_t)TAIL_N, sizeof(int64_t));
    int64_t *ring_lo = (int64_t *)calloc((size_t)TAIL_N, sizeof(int64_t));

    if (!line_buf || !head_buf || !head_len || !head_seq || !head_hi || !head_lo ||
        !ring_buf || !ring_len || !ring_seq || !ring_hi || !ring_lo) {
        fprintf(stderr, "oom\n");
        return 2;
    }

    int64_t rng = SEED_INIT;
    int64_t total_bytes = 0;
    int64_t min_len = SLOT_STRIDE;
    int64_t max_len = 0;
    int64_t evicted_count = 0;
    int64_t verify_err = 0;
    int64_t ring_pos = 0;

    U64 stream_h = fnv_init();
    U64 evicted_h = fnv_init();
    U64 evicted_last_h = fnv_init();

    for (int64_t idx = 0; idx < total_lines; ++idx) {
        int64_t len = gen_line(line_buf, idx, &rng);
        total_bytes += len;
        if (len < min_len) {
            min_len = len;
        }
        if (len > max_len) {
            max_len = len;
        }
        if (line_buf[len - 1] != 10) {
            ++verify_err;
        }

        U64 lh = hash_slice(line_buf, 0, len);
        stream_h = fnv_i64(fnv_i64(fnv_i64(stream_h, len), (int64_t)lh.hi), (int64_t)lh.lo);

        if (idx < HEAD_N) {
            int64_t hbase = idx * SLOT_STRIDE;
            for (int64_t k = 0; k < len; ++k) {
                head_buf[hbase + k] = line_buf[k];
            }
            head_len[idx] = len;
            head_seq[idx] = idx;
            head_hi[idx] = (int64_t)lh.hi;
            head_lo[idx] = (int64_t)lh.lo;
        }

        int64_t rbase = ring_pos * SLOT_STRIDE;
        if (idx >= TAIL_N) {
            int64_t ev_seq = ring_seq[ring_pos];
            int64_t ev_len = ring_len[ring_pos];
            if (ev_seq != idx - TAIL_N) {
                ++verify_err;
            }
            evicted_h = fnv_i64(
                fnv_i64(fnv_i64(evicted_h, ev_seq), ring_hi[ring_pos]),
                ring_lo[ring_pos]
            );
            evicted_h = fnv_i64(evicted_h, ev_len);
            evicted_last_h.hi = (uint64_t)ring_hi[ring_pos];
            evicted_last_h.lo = (uint64_t)ring_lo[ring_pos];
            ++evicted_count;
        }

        for (int64_t k = 0; k < len; ++k) {
            ring_buf[rbase + k] = line_buf[k];
        }
        ring_len[ring_pos] = len;
        ring_seq[ring_pos] = idx;
        ring_hi[ring_pos] = (int64_t)lh.hi;
        ring_lo[ring_pos] = (int64_t)lh.lo;

        ring_pos += 1;
        if (ring_pos == TAIL_N) {
            ring_pos = 0;
        }
    }

    int64_t head_kept = total_lines < HEAD_N ? total_lines : HEAD_N;
    int64_t tail_kept = total_lines < TAIL_N ? total_lines : TAIL_N;

    U64 head_sum = fnv_init();
    U64 head_first_h = fnv_init();
    U64 head_last_h = fnv_init();
    for (int64_t i = 0; i < head_kept; ++i) {
        int64_t len = head_len[i];
        U64 chk = hash_slice(head_buf, i * SLOT_STRIDE, len);
        if (head_seq[i] != i || (int64_t)chk.hi != head_hi[i] || (int64_t)chk.lo != head_lo[i]) {
            ++verify_err;
        }
        if (i == 0) {
            head_first_h = chk;
        }
        if (i == head_kept - 1) {
            head_last_h = chk;
        }
        head_sum = fnv_i64(fnv_i64(fnv_i64(head_sum, i), (int64_t)chk.hi), (int64_t)chk.lo);
    }

    U64 tail_sum = fnv_init();
    U64 tail_first_h = fnv_init();
    U64 tail_last_h = fnv_init();
    int64_t start_slot = total_lines >= TAIL_N ? ring_pos : 0;
    int64_t expected_base = total_lines - tail_kept;
    for (int64_t j = 0; j < tail_kept; ++j) {
        int64_t slot = start_slot + j;
        if (slot >= TAIL_N) {
            slot -= TAIL_N;
        }
        int64_t len = ring_len[slot];
        U64 chk = hash_slice(ring_buf, slot * SLOT_STRIDE, len);
        if (ring_seq[slot] != expected_base + j ||
            (int64_t)chk.hi != ring_hi[slot] ||
            (int64_t)chk.lo != ring_lo[slot]) {
            ++verify_err;
        }
        if (j == 0) {
            tail_first_h = chk;
        }
        if (j == tail_kept - 1) {
            tail_last_h = chk;
        }
        tail_sum = fnv_i64(
            fnv_i64(fnv_i64(tail_sum, expected_base + j), (int64_t)chk.hi),
            (int64_t)chk.lo
        );
    }

    U64 hf = stream_h;
    hf = fnv_i64(hf, total_lines);
    hf = fnv_i64(hf, total_bytes);
    hf = fnv_i64(hf, evicted_count);
    hf = fnv_i64(hf, min_len);
    hf = fnv_i64(hf, max_len);
    hf = fnv_i64(fnv_i64(hf, (int64_t)head_sum.hi), (int64_t)head_sum.lo);
    hf = fnv_i64(fnv_i64(hf, (int64_t)tail_sum.hi), (int64_t)tail_sum.lo);
    hf = fnv_i64(fnv_i64(hf, (int64_t)evicted_h.hi), (int64_t)evicted_h.lo);
    hf = fnv_i64(fnv_i64(hf, (int64_t)evicted_last_h.hi), (int64_t)evicted_last_h.lo);

    int64_t ok = (verify_err == 0 && total_lines > 0 && head_kept == HEAD_N &&
                  tail_kept == TAIL_N && evicted_count == total_lines - TAIL_N)
                     ? 1
                     : 0;

    printf(
        "coreutils_head_tail_ring scale=%" PRId64 " lines=%" PRId64
        " bytes=%" PRId64 " head_n=%" PRId64 " tail_n=%" PRId64
        " evicted=%" PRId64 " min_len=%" PRId64 " max_len=%" PRId64
        " head_first=%08" PRIx32 "%08" PRIx32
        " head_last=%08" PRIx32 "%08" PRIx32
        " evicted_last=%08" PRIx32 "%08" PRIx32
        " tail_first=%08" PRIx32 "%08" PRIx32
        " tail_last=%08" PRIx32 "%08" PRIx32
        " head_sum=%08" PRIx32 "%08" PRIx32
        " tail_sum=%08" PRIx32 "%08" PRIx32
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_lines,
        total_bytes,
        head_kept,
        tail_kept,
        evicted_count,
        min_len,
        max_len,
        (uint32_t)head_first_h.hi,
        (uint32_t)head_first_h.lo,
        (uint32_t)head_last_h.hi,
        (uint32_t)head_last_h.lo,
        (uint32_t)evicted_last_h.hi,
        (uint32_t)evicted_last_h.lo,
        (uint32_t)tail_first_h.hi,
        (uint32_t)tail_first_h.lo,
        (uint32_t)tail_last_h.hi,
        (uint32_t)tail_last_h.lo,
        (uint32_t)head_sum.hi,
        (uint32_t)head_sum.lo,
        (uint32_t)tail_sum.hi,
        (uint32_t)tail_sum.lo,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(line_buf);
    free(head_buf);
    free(head_len);
    free(head_seq);
    free(head_hi);
    free(head_lo);
    free(ring_buf);
    free(ring_len);
    free(ring_seq);
    free(ring_hi);
    free(ring_lo);

    return ok ? 0 : 1;
}
