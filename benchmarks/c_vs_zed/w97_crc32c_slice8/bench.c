#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_BYTES = 8388608,
    N_WORDS = 2097152,
    N_PASSES = 4,
    TBL_STRIDE = 256,
    TBL_LEN = 2048
};

static const uint32_t CRC32C_POLY = 0x82F63B78u;
static const uint32_t SEED_INIT = 0x243F6A88u;
static const uint32_t CHECK_EXPECTED = 0xE3069283u;

static void build_tables(uint32_t tbl[TBL_LEN]) {
    for (uint32_t i = 0; i < 256u; ++i) {
        uint32_t c = i;
        for (int b = 0; b < 8; ++b) {
            c = (c & 1u) ? ((c >> 1) ^ CRC32C_POLY) : (c >> 1);
        }
        tbl[i] = c;
    }
    for (int t = 1; t < 8; ++t) {
        for (int i = 0; i < 256; ++i) {
            uint32_t prev = tbl[(t - 1) * TBL_STRIDE + i];
            tbl[t * TBL_STRIDE + i] = (prev >> 8) ^ tbl[prev & 0xFFu];
        }
    }
}

static uint32_t crc32c_slice8(const uint32_t tbl[TBL_LEN], uint32_t init_crc, const uint8_t *buf, size_t len) {
    uint32_t c = init_crc ^ 0xFFFFFFFFu;
    size_t i = 0;
    const uint32_t *t0 = tbl + 0 * TBL_STRIDE;
    const uint32_t *t1 = tbl + 1 * TBL_STRIDE;
    const uint32_t *t2 = tbl + 2 * TBL_STRIDE;
    const uint32_t *t3 = tbl + 3 * TBL_STRIDE;
    const uint32_t *t4 = tbl + 4 * TBL_STRIDE;
    const uint32_t *t5 = tbl + 5 * TBL_STRIDE;
    const uint32_t *t6 = tbl + 6 * TBL_STRIDE;
    const uint32_t *t7 = tbl + 7 * TBL_STRIDE;

    while (i + 8u <= len) {
        uint32_t lo = 0;
        uint32_t hi = 0;
        memcpy(&lo, buf + i, 4);
        memcpy(&hi, buf + i + 4, 4);
        uint32_t x = c ^ lo;
        c = (t7[x & 0xFFu] ^ t6[(x >> 8) & 0xFFu])
            ^ (t5[(x >> 16) & 0xFFu] ^ t4[(x >> 24) & 0xFFu])
            ^ (t3[hi & 0xFFu] ^ t2[(hi >> 8) & 0xFFu])
            ^ (t1[(hi >> 16) & 0xFFu] ^ t0[(hi >> 24) & 0xFFu]);
        i += 8u;
    }
    while (i < len) {
        c = (c >> 8) ^ t0[(c ^ buf[i]) & 0xFFu];
        ++i;
    }
    return c ^ 0xFFFFFFFFu;
}

static void fill_deterministic_bytes(uint8_t *buf, size_t n_words) {
    uint32_t s = SEED_INIT;
    for (size_t i = 0; i < n_words; ++i) {
        s ^= s << 13;
        s ^= s >> 17;
        s ^= s << 5;
        buf[i * 4u + 0u] = (uint8_t)(s & 0xFFu);
        buf[i * 4u + 1u] = (uint8_t)((s >> 8) & 0xFFu);
        buf[i * 4u + 2u] = (uint8_t)((s >> 16) & 0xFFu);
        buf[i * 4u + 3u] = (uint8_t)((s >> 24) & 0xFFu);
    }
}

int main(void) {
    uint32_t tbl[TBL_LEN];
    build_tables(tbl);

    const uint8_t check_bytes[9] = { '1', '2', '3', '4', '5', '6', '7', '8', '9' };
    uint32_t check_crc = crc32c_slice8(tbl, 0u, check_bytes, 9u);

    uint8_t *buf = (uint8_t *)malloc((size_t)N_BYTES);
    if (!buf) {
        return 1;
    }
    fill_deterministic_bytes(buf, (size_t)N_WORDS);

    uint32_t crc = 0u;
    for (int pass = 0; pass < N_PASSES; ++pass) {
        crc = crc32c_slice8(tbl, crc, buf, (size_t)N_BYTES);
    }
    free(buf);

    int ok = (check_crc == CHECK_EXPECTED) ? 1 : 0;
    printf(
        "w97_crc32c_slice8 bytes=%d passes=%d total_bytes=%lld check=%08x crc32c=%08x ok=%d\n",
        N_BYTES,
        N_PASSES,
        (long long)N_BYTES * (long long)N_PASSES,
        check_crc,
        crc,
        ok
    );
    return ok ? 0 : 1;
}
