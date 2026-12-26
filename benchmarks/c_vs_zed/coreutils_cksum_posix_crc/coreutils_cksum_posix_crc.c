/*
 * POSIX.2 32-bit CRC (`cksum` with length-appended octets + 256-entry table &
 * slicing-by-8) over deterministic byte streams (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_cksum_posix_crc.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_STREAMS = 24,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 26544357
};

static const uint64_t POSIX_CRC_POLY = 0x04C11DB7ULL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t total_bytes;
    uint64_t xor_le;
    uint64_t xor_be;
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

static uint64_t crc_bitwise_byte(uint64_t crc, uint64_t b) {
    uint64_t c = (crc ^ ((b & 255ULL) << 24)) & M32;
    for (int bit = 0; bit < 8; ++bit) {
        if ((c & 0x80000000ULL) != 0ULL) {
            c = ((c << 1) ^ POSIX_CRC_POLY) & M32;
        } else {
            c = (c << 1) & M32;
        }
    }
    return c;
}

static uint64_t crc_bitwise_update(uint64_t crc, const uint8_t *buf, int64_t start, int64_t end) {
    uint64_t c = crc & M32;
    for (int64_t i = start; i < end; ++i) {
        c = crc_bitwise_byte(c, (uint64_t)buf[i]);
    }
    return c;
}

static void build_crc_tables(uint32_t *tab) {
    for (int i = 0; i < 256; ++i) {
        tab[i] = (uint32_t)crc_bitwise_byte(0ULL, (uint64_t)i);
    }
    for (int k = 1; k < 8; ++k) {
        for (int i = 0; i < 256; ++i) {
            uint64_t prev = (uint64_t)tab[(k - 1) * 256 + i];
            uint64_t next = ((prev << 8) & M32) ^ (uint64_t)tab[(prev >> 24) & 255ULL];
            tab[k * 256 + i] = (uint32_t)next;
        }
    }
}

static uint64_t crc_table256_update(
    const uint32_t *tab,
    uint64_t crc,
    const uint8_t *buf,
    int64_t start,
    int64_t end
) {
    uint64_t c = crc & M32;
    for (int64_t i = start; i < end; ++i) {
        uint64_t idx = ((c >> 24) ^ (uint64_t)buf[i]) & 255ULL;
        c = ((c << 8) & M32) ^ (uint64_t)tab[idx];
    }
    return c;
}

static uint64_t crc_slice8_update(
    const uint32_t *tab,
    uint64_t crc,
    const uint8_t *buf,
    int64_t start,
    int64_t end
) {
    uint64_t c = crc & M32;
    int64_t n = end - start;
    int64_t blocks = n / 8;
    for (int64_t blk = 0; blk < blocks; ++blk) {
        int64_t p = start + blk * 8;
        uint64_t i7 = ((c >> 24) ^ (uint64_t)buf[p]) & 255ULL;
        uint64_t i6 = ((c >> 16) ^ (uint64_t)buf[p + 1]) & 255ULL;
        uint64_t i5 = ((c >> 8) ^ (uint64_t)buf[p + 2]) & 255ULL;
        uint64_t i4 = (c ^ (uint64_t)buf[p + 3]) & 255ULL;
        c = (uint64_t)tab[1792 + i7]
            ^ (uint64_t)tab[1536 + i6]
            ^ (uint64_t)tab[1280 + i5]
            ^ (uint64_t)tab[1024 + i4]
            ^ (uint64_t)tab[768 + (uint64_t)buf[p + 4]]
            ^ (uint64_t)tab[512 + (uint64_t)buf[p + 5]]
            ^ (uint64_t)tab[256 + (uint64_t)buf[p + 6]]
            ^ (uint64_t)tab[(uint64_t)buf[p + 7]];
    }
    for (int64_t i = start + blocks * 8; i < end; ++i) {
        uint64_t idx = ((c >> 24) ^ (uint64_t)buf[i]) & 255ULL;
        c = ((c << 8) & M32) ^ (uint64_t)tab[idx];
    }
    return c;
}

static uint64_t finalize_posix_le(const uint32_t *tab, uint64_t crc, int64_t len) {
    uint64_t c = crc & M32;
    int64_t n = len;
    while (n > 0) {
        uint64_t oct = (uint64_t)(n & 255);
        c = ((c << 8) & M32) ^ (uint64_t)tab[((c >> 24) ^ oct) & 255ULL];
        n >>= 8;
    }
    return c ^ M32;
}

static uint64_t finalize_posix_be(const uint32_t *tab, uint64_t crc, int64_t len) {
    uint64_t c = crc & M32;
    if (len > 0) {
        int64_t tmp = len;
        int octets = 0;
        while (tmp > 0) {
            octets += 1;
            tmp >>= 8;
        }
        for (int k = octets - 1; k >= 0; --k) {
            uint64_t oct = (uint64_t)((len >> (k * 8)) & 255);
            c = ((c << 8) & M32) ^ (uint64_t)tab[((c >> 24) ^ oct) & 255ULL];
        }
    }
    return c ^ M32;
}

static int64_t run_kat_checks(const uint32_t *tab) {
    int64_t err = 0;

    /* 1. Empty stream (len=0) -> 4294967295 (0xFFFFFFFF) */
    uint8_t dummy[1] = {0};
    uint64_t r0_b = crc_bitwise_update(0ULL, dummy, 0, 0);
    uint64_t r0_t = crc_table256_update(tab, 0ULL, dummy, 0, 0);
    uint64_t r0_s = crc_slice8_update(tab, 0ULL, dummy, 0, 0);
    if (r0_b != 0ULL || r0_t != 0ULL || r0_s != 0ULL) {
        err += 1;
    }
    if (finalize_posix_le(tab, r0_s, 0) != 4294967295ULL) {
        err += 1;
    }
    if (finalize_posix_be(tab, r0_s, 0) != 4294967295ULL) {
        err += 1;
    }

    /* 2. Standard POSIX.2 check value "123456789" (len=9) -> 930766865 (0x377A6011) */
    uint8_t v9[9] = {'1', '2', '3', '4', '5', '6', '7', '8', '9'};
    uint64_t r9_b = crc_bitwise_update(0ULL, v9, 0, 9);
    uint64_t r9_t = crc_table256_update(tab, 0ULL, v9, 0, 9);
    uint64_t r9_s = crc_slice8_update(tab, 0ULL, v9, 0, 9);
    if (r9_b != r9_t || r9_t != r9_s) {
        err += 1;
    }
    if (finalize_posix_le(tab, r9_s, 9) != 930766865ULL) {
        err += 1;
    }
    if (finalize_posix_be(tab, r9_s, 9) != 930766865ULL) {
        err += 1;
    }

    /* 3. Multi-octet length vector: bytes 0..299 mod 256 (len=300) -> 3300625067 */
    uint8_t v300[300];
    for (int i = 0; i < 300; ++i) {
        v300[i] = (uint8_t)(i & 255);
    }
    uint64_t r300_b = crc_bitwise_update(0ULL, v300, 0, 300);
    uint64_t r300_t = crc_table256_update(tab, 0ULL, v300, 0, 300);
    uint64_t r300_s = crc_slice8_update(tab, 0ULL, v300, 0, 300);
    if (r300_b != r300_t || r300_t != r300_s) {
        err += 1;
    }
    if (finalize_posix_le(tab, r300_s, 300) != 3300625067ULL) {
        err += 1;
    }
    if (finalize_posix_be(tab, r300_s, 300) == finalize_posix_le(tab, r300_s, 300)) {
        err += 1;
    }

    return err;
}

static uint8_t *gen_stream(int64_t idx, int64_t n) {
    uint8_t *buf = (uint8_t *)malloc((size_t)(n > 0 ? n : 1));
    if (!buf) {
        fprintf(stderr, "oom\n");
        exit(2);
    }
    int64_t s = lcg_next((SEED_BASE + idx * SEED_STRIDE) & M31);
    for (int64_t i = 0; i < n; ++i) {
        s = lcg_next(s);
        buf[i] = (uint8_t)((s >> 16) & 255);
    }
    return buf;
}

static void run_stream(const uint32_t *tab, int64_t idx, BenchSummary *sum) {
    int64_t n = 65536 + (((idx * 19937 + 12345) & 65535)) + (idx % 8);
    uint8_t *buf = gen_stream(idx, n);

    uint64_t raw_t256 = crc_table256_update(tab, 0ULL, buf, 0, n);
    uint64_t raw_s8 = crc_slice8_update(tab, 0ULL, buf, 0, n);
    int64_t split = (n / 3) + (idx % 7);
    uint64_t raw_p1 = crc_slice8_update(tab, 0ULL, buf, 0, split);
    uint64_t raw_chunked = crc_slice8_update(tab, raw_p1, buf, split, n);

    if (raw_t256 != raw_s8 || raw_chunked != raw_s8) {
        sum->verify_err += 1;
    }

    uint64_t ck_le = finalize_posix_le(tab, raw_s8, n);
    uint64_t ck_be = finalize_posix_be(tab, raw_s8, n);

    sum->total_bytes += n;
    sum->xor_le = (sum->xor_le ^ ck_le) & M32;
    sum->xor_be = (sum->xor_be ^ ck_be) & M32;

    U64 h = sum->h;
    h = fnv_i64(h, n);
    h = fnv_i64(h, (int64_t)raw_s8);
    h = fnv_i64(h, (int64_t)ck_le);
    h = fnv_i64(h, (int64_t)ck_be);
    sum->h = h;

    free(buf);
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
    int64_t total_streams = (int64_t)BASE_STREAMS * scale;

    uint32_t tab[2048];
    build_crc_tables(tab);

    int64_t kat_err = run_kat_checks(tab);
    int64_t kat_ok = (kat_err == 0) ? 1 : 0;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t i = 0; i < total_streams; ++i) {
        run_stream(tab, i, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_streams);
    hf = fnv_i64(hf, sum.total_bytes);
    hf = fnv_i64(hf, (int64_t)sum.xor_le);
    hf = fnv_i64(hf, (int64_t)sum.xor_be);
    hf = fnv_i64(hf, kat_ok);

    int64_t ok = (kat_err == 0 && sum.verify_err == 0 && total_streams > 0) ? 1 : 0;

    printf(
        "coreutils_cksum_posix_crc scale=%" PRId64 " streams=%" PRId64
        " bytes=%" PRId64 " xor_le=%08" PRIx32 " xor_be=%08" PRIx32
        " kat_ok=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_streams,
        sum.total_bytes,
        (uint32_t)sum.xor_le,
        (uint32_t)sum.xor_be,
        kat_ok,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
