/*
 * BSD 16-bit rotating checksum (`sum -r`) and SysV 16-bit folded checksum
 * (`sum -s`) over a 4 MiB deterministic payload across multiple block
 * boundaries (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_sum_bsd_sysv_crc.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    PAYLOAD_BYTES = 4194304,
    SEGMENTS_PER_PASS = 83,
    BSD_BLOCK_SIZE = 1024,
    SYSV_BLOCK_SIZE = 512,
    M16 = 65535,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 135792468,
    SEED_STRIDE = 26544357
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t total_bytes;
    int64_t total_segments;
    int64_t total_bsd_blocks;
    int64_t total_sysv_blocks;
    uint64_t xor_bsd;
    uint64_t xor_sysv;
    uint64_t xor_stream_bsd;
    uint64_t xor_stream_sysv;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        uint64_t byte = (uv >> (k * 8)) & 255ULL;
        uint64_t x = h.lo ^ byte;
        uint64_t prod = x * 435ULL;
        uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
        h.hi = nh;
        h.lo = prod & M32;
    }
    return h;
}

static uint64_t bsd_update(uint64_t init, const uint8_t *buf, int64_t start, int64_t end) {
    uint64_t c = init & (uint64_t)M16;
    for (int64_t i = start; i < end; ++i) {
        c = ((c >> 1) + ((c & 1ULL) << 15) + (uint64_t)buf[i]) & (uint64_t)M16;
    }
    return c;
}

static uint64_t sysv_sum_scalar(uint64_t acc, const uint8_t *buf, int64_t start, int64_t end) {
    uint64_t s = acc;
    for (int64_t i = start; i < end; ++i) {
        s += (uint64_t)buf[i];
    }
    return s;
}

static uint64_t sysv_sum_unrolled4(uint64_t acc, const uint8_t *buf, int64_t start, int64_t end) {
    uint64_t s = acc;
    int64_t n = end - start;
    int64_t quads = n / 4;
    for (int64_t q = 0; q < quads; ++q) {
        int64_t p = start + q * 4;
        s += (uint64_t)buf[p] + (uint64_t)buf[p + 1] + (uint64_t)buf[p + 2] + (uint64_t)buf[p + 3];
    }
    for (int64_t i = start + quads * 4; i < end; ++i) {
        s += (uint64_t)buf[i];
    }
    return s;
}

static uint64_t sysv_fold16(uint64_t sum) {
    uint64_t r = (sum & (uint64_t)M16) + ((sum & M32) >> 16);
    return (r & (uint64_t)M16) + (r >> 16);
}

static int64_t bsd_block_count(int64_t len) {
    return len > 0 ? (len + (int64_t)BSD_BLOCK_SIZE - 1) / (int64_t)BSD_BLOCK_SIZE : 0;
}

static int64_t sysv_block_count(int64_t len) {
    return len > 0 ? (len + (int64_t)SYSV_BLOCK_SIZE - 1) / (int64_t)SYSV_BLOCK_SIZE : 0;
}

static int64_t segment_len(int64_t seg_idx) {
    static const int64_t boundary_lens[22] = {
        511, 512, 513,
        1023, 1024, 1025,
        2047, 2048, 2049,
        4095, 4096, 4097,
        8191, 8192, 8193,
        16383, 16384, 16385,
        32767, 32768, 32769,
        1536
    };
    if (seg_idx >= 0 && seg_idx < 22) {
        return boundary_lens[seg_idx];
    }
    return 65536;
}

static int64_t run_kat_checks(void) {
    int64_t err = 0;

    /* 1. Empty input: sum -r -> 00000 0, sum -s -> 0 0 */
    uint8_t dummy[1] = {0};
    if (bsd_update(0ULL, dummy, 0, 0) != 0ULL || bsd_block_count(0) != 0) {
        err += 1;
    }
    if (sysv_fold16(sysv_sum_unrolled4(0ULL, dummy, 0, 0)) != 0ULL || sysv_block_count(0) != 0) {
        err += 1;
    }

    /* 2. "123456789" (len=9): sum -r -> 53615 1, sum -s -> 477 1 */
    uint8_t v9[9] = {'1', '2', '3', '4', '5', '6', '7', '8', '9'};
    if (bsd_update(0ULL, v9, 0, 9) != 53615ULL || bsd_block_count(9) != 1) {
        err += 1;
    }
    if (sysv_fold16(sysv_sum_unrolled4(0ULL, v9, 0, 9)) != 477ULL || sysv_block_count(9) != 1) {
        err += 1;
    }

    /* 3. "The quick brown fox jumps over the lazy dog" (len=43): sum -r -> 50542 1, sum -s -> 4057 1 */
    const uint8_t fox[43] = {
        84, 104, 101, 32, 113, 117, 105, 99, 107, 32, 98, 114, 111, 119, 110, 32,
        102, 111, 120, 32, 106, 117, 109, 112, 115, 32, 111, 118, 101, 114, 32,
        116, 104, 101, 32, 108, 97, 122, 121, 32, 100, 111, 103
    };
    if (bsd_update(0ULL, fox, 0, 43) != 50542ULL || bsd_block_count(43) != 1) {
        err += 1;
    }
    if (sysv_fold16(sysv_sum_unrolled4(0ULL, fox, 0, 43)) != 4057ULL || sysv_block_count(43) != 1) {
        err += 1;
    }

    /* 4. 1025-byte ramp (i & 255): sum -r -> 01024 2, sum -s -> 65025 3 */
    uint8_t ramp[1025];
    for (int i = 0; i < 1025; ++i) {
        ramp[i] = (uint8_t)(i & 255);
    }
    if (bsd_update(0ULL, ramp, 0, 1025) != 1024ULL || bsd_block_count(1025) != 2) {
        err += 1;
    }
    if (sysv_fold16(sysv_sum_unrolled4(0ULL, ramp, 0, 1025)) != 65025ULL || sysv_block_count(1025) != 3) {
        err += 1;
    }

    /* 5. 1024 bytes of 0xFF (double-fold SysV test): sum -r -> 33787 1, sum -s -> 64515 2 */
    uint8_t ff[1024];
    for (int i = 0; i < 1024; ++i) {
        ff[i] = 255U;
    }
    if (bsd_update(0ULL, ff, 0, 1024) != 33787ULL || bsd_block_count(1024) != 1) {
        err += 1;
    }
    if (sysv_fold16(sysv_sum_unrolled4(0ULL, ff, 0, 1024)) != 64515ULL || sysv_block_count(1024) != 2) {
        err += 1;
    }

    /* 6. 512/513-byte boundary transition: (i * 37 + 13) & 255 */
    uint8_t b513[513];
    for (int i = 0; i < 513; ++i) {
        b513[i] = (uint8_t)((i * 37 + 13) & 255);
    }
    if (bsd_update(0ULL, b513, 0, 512) != 18722ULL || bsd_block_count(512) != 1) {
        err += 1;
    }
    if (sysv_fold16(sysv_sum_unrolled4(0ULL, b513, 0, 512)) != 65280ULL || sysv_block_count(512) != 1) {
        err += 1;
    }
    if (bsd_update(0ULL, b513, 0, 513) != 9374ULL || bsd_block_count(513) != 1) {
        err += 1;
    }
    if (sysv_fold16(sysv_sum_unrolled4(0ULL, b513, 0, 513)) != 65293ULL || sysv_block_count(513) != 2) {
        err += 1;
    }

    return err;
}

static int64_t fill_segment(uint8_t *buf, int64_t n, int64_t seed) {
    int64_t s = seed;
    for (int64_t i = 0; i < n; ++i) {
        s = lcg_next(s);
        buf[i] = (uint8_t)((s >> 16) & 255);
    }
    return s;
}

static void run_pass(int64_t pass_idx, uint8_t *buf, BenchSummary *sum) {
    int64_t seed = lcg_next((SEED_BASE + pass_idx * SEED_STRIDE) & M31);
    uint64_t stream_bsd = 0ULL;
    uint64_t stream_sysv_raw = 0ULL;
    int64_t pass_bytes = 0;

    for (int64_t seg = 0; seg < (int64_t)SEGMENTS_PER_PASS; ++seg) {
        int64_t n = segment_len(seg);
        seed = fill_segment(buf, n, seed);

        stream_bsd = bsd_update(stream_bsd, buf, 0, n);
        stream_sysv_raw = sysv_sum_unrolled4(stream_sysv_raw, buf, 0, n);

        uint64_t seg_bsd = bsd_update(0ULL, buf, 0, n);
        int64_t s1 = n / 3;
        int64_t s2 = (n * 2) / 3;
        uint64_t seg_bsd_split = bsd_update(
            bsd_update(bsd_update(0ULL, buf, 0, s1), buf, s1, s2),
            buf,
            s2,
            n
        );

        uint64_t seg_sysv_u = sysv_fold16(sysv_sum_unrolled4(0ULL, buf, 0, n));
        uint64_t seg_sysv_s = sysv_fold16(
            sysv_sum_scalar(sysv_sum_scalar(0ULL, buf, 0, s1), buf, s1, n)
        );

        if (seg_bsd != seg_bsd_split || seg_sysv_u != seg_sysv_s) {
            sum->verify_err += 1;
        }

        int64_t b_blk = bsd_block_count(n);
        int64_t s_blk = sysv_block_count(n);

        pass_bytes += n;
        sum->total_bytes += n;
        sum->total_segments += 1;
        sum->total_bsd_blocks += b_blk;
        sum->total_sysv_blocks += s_blk;
        sum->xor_bsd = (sum->xor_bsd ^ seg_bsd) & (uint64_t)M16;
        sum->xor_sysv = (sum->xor_sysv ^ seg_sysv_u) & (uint64_t)M16;

        U64 h = sum->h;
        h = fnv_i64(h, n);
        h = fnv_i64(h, (int64_t)seg_bsd);
        h = fnv_i64(h, (int64_t)seg_sysv_u);
        h = fnv_i64(h, b_blk);
        h = fnv_i64(h, s_blk);
        sum->h = h;
    }

    uint64_t stream_sysv = sysv_fold16(stream_sysv_raw);
    int64_t pass_bsd_blk = bsd_block_count(pass_bytes);
    int64_t pass_sysv_blk = sysv_block_count(pass_bytes);

    if (pass_bytes != (int64_t)PAYLOAD_BYTES || pass_bsd_blk != 4096 || pass_sysv_blk != 8192) {
        sum->verify_err += 1;
    }

    sum->xor_stream_bsd = (sum->xor_stream_bsd ^ stream_bsd) & (uint64_t)M16;
    sum->xor_stream_sysv = (sum->xor_stream_sysv ^ stream_sysv) & (uint64_t)M16;

    U64 h = sum->h;
    h = fnv_i64(h, pass_bytes);
    h = fnv_i64(h, (int64_t)stream_bsd);
    h = fnv_i64(h, (int64_t)stream_sysv);
    h = fnv_i64(h, pass_bsd_blk);
    h = fnv_i64(h, pass_sysv_blk);
    sum->h = h;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || s[0] == '\0') {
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

    int64_t kat_err = run_kat_checks();
    int64_t kat_ok = (kat_err == 0) ? 1 : 0;

    uint8_t *buf = (uint8_t *)malloc(65536);
    if (!buf) {
        fprintf(stderr, "oom\n");
        return 2;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t p = 0; p < scale; ++p) {
        run_pass(p, buf, &sum);
    }

    free(buf);

    U64 hf = sum.h;
    hf = fnv_i64(hf, sum.total_bytes);
    hf = fnv_i64(hf, sum.total_segments);
    hf = fnv_i64(hf, sum.total_bsd_blocks);
    hf = fnv_i64(hf, sum.total_sysv_blocks);
    hf = fnv_i64(hf, (int64_t)sum.xor_bsd);
    hf = fnv_i64(hf, (int64_t)sum.xor_sysv);
    hf = fnv_i64(hf, (int64_t)sum.xor_stream_bsd);
    hf = fnv_i64(hf, (int64_t)sum.xor_stream_sysv);
    hf = fnv_i64(hf, kat_ok);

    int64_t ok = (kat_err == 0
        && sum.verify_err == 0
        && sum.total_bytes == (int64_t)PAYLOAD_BYTES * scale
        && sum.total_segments == (int64_t)SEGMENTS_PER_PASS * scale) ? 1 : 0;

    printf(
        "coreutils_sum_bsd_sysv_crc scale=%" PRId64 " bytes=%" PRId64
        " segments=%" PRId64 " bsd_blocks=%" PRId64 " sysv_blocks=%" PRId64
        " xor_bsd=%04" PRIx32 " xor_sysv=%04" PRIx32
        " xor_stream_bsd=%04" PRIx32 " xor_stream_sysv=%04" PRIx32
        " kat_ok=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        sum.total_bytes,
        sum.total_segments,
        sum.total_bsd_blocks,
        sum.total_sysv_blocks,
        (uint32_t)sum.xor_bsd,
        (uint32_t)sum.xor_sysv,
        (uint32_t)sum.xor_stream_bsd,
        (uint32_t)sum.xor_stream_sysv,
        kat_ok,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
