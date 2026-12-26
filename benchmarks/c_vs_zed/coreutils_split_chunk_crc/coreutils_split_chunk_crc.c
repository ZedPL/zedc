/*
 * Streaming fixed-size & line-delimited `split` chunker over a 2 MiB synthetic
 * payload with per-chunk IEEE 802.3 CRC-32 rollup checksum (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_split_chunk_crc.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_PASSES = 6,
    BLK_SIZE = 65536,
    N_BLOCKS = 32,
    PAYLOAD_BYTES = BLK_SIZE * N_BLOCKS,
    CHUNK_B_BYTES = 4096,
    CHUNK_L_LINES = 128,
    CHUNK_C_BYTES = 8192,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 314159265,
    SEED_STRIDE = 26544357
};

static const uint64_t IEEE_CRC_POLY = 0xEDB88320ULL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    uint64_t cur_crc;
    int64_t cur_len;
    int64_t chunks;
    int64_t total_bytes;
    uint64_t xor_crc;
    U64 h;
} FixedState;

typedef struct {
    uint64_t cur_crc;
    int64_t cur_len;
    int64_t cur_lines;
    int64_t chunks;
    int64_t total_bytes;
    int64_t total_lines;
    uint64_t xor_crc;
    U64 h;
} LineState;

typedef struct {
    uint64_t cur_crc;
    int64_t cur_len;
    int64_t line_len;
    int64_t chunks;
    int64_t total_bytes;
    int64_t max_chunk;
    uint64_t xor_crc;
    U64 h;
} CapState;

typedef struct {
    int64_t total_bytes;
    int64_t total_lines;
    int64_t chunks_b;
    int64_t chunks_l;
    int64_t chunks_c;
    uint64_t xor_stream;
    uint64_t xor_b;
    uint64_t xor_l;
    uint64_t xor_c;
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

static uint64_t crc32_bitwise_byte(uint64_t crc, uint64_t b) {
    uint64_t c = (crc ^ (b & 255ULL)) & M32;
    for (int bit = 0; bit < 8; ++bit) {
        if ((c & 1ULL) != 0ULL) {
            c = (c >> 1) ^ IEEE_CRC_POLY;
        } else {
            c = c >> 1;
        }
    }
    return c & M32;
}

static void build_crc32_table(uint32_t *tab) {
    for (int i = 0; i < 256; ++i) {
        tab[i] = (uint32_t)crc32_bitwise_byte(0ULL, (uint64_t)i);
    }
}

static uint64_t crc32_update(
    const uint32_t *tab,
    uint64_t crc,
    const uint8_t *buf,
    int64_t start,
    int64_t end
) {
    uint64_t c = crc & M32;
    for (int64_t i = start; i < end; ++i) {
        uint64_t idx = (c ^ (uint64_t)buf[i]) & 255ULL;
        c = (c >> 8) ^ (uint64_t)tab[idx];
    }
    return c & M32;
}

static int64_t run_kat_checks(const uint32_t *tab) {
    int64_t err = 0;
    uint8_t dummy[1] = {0};
    uint64_t c0 = crc32_update(tab, M32, dummy, 0, 0) ^ M32;
    if (c0 != 0ULL) {
        err += 1;
    }
    /* Standard IEEE 802.3 CRC-32 check value: "123456789" -> 0xCBF43926 */
    uint8_t v9[9] = {'1', '2', '3', '4', '5', '6', '7', '8', '9'};
    uint64_t c9 = crc32_update(tab, M32, v9, 0, 9) ^ M32;
    if (c9 != 0xCBF43926ULL) {
        err += 1;
    }
    uint64_t p1 = crc32_update(tab, M32, v9, 0, 4);
    uint64_t p2 = crc32_update(tab, p1, v9, 4, 9) ^ M32;
    if (p2 != c9) {
        err += 1;
    }
    return err;
}

static void gen_block(uint8_t *buf, int64_t *seed_io, int64_t *line_pos_io, int64_t *line_tgt_io) {
    int64_t s = *seed_io;
    int64_t lpos = *line_pos_io;
    int64_t ltgt = *line_tgt_io;
    for (int64_t i = 0; i < BLK_SIZE; ++i) {
        s = lcg_next(s);
        if (lpos >= ltgt) {
            buf[i] = 10U; /* '\n' */
            lpos = 0;
            ltgt = 24 + ((s >> 8) & 63) + (((s >> 16) & 15) == 0 ? 32 : 0);
        } else {
            int64_t r = (s >> 16) & 63;
            uint8_t ch;
            if (r < 26) {
                ch = (uint8_t)(97 + r);
            } else if (r < 52) {
                ch = (uint8_t)(65 + (r - 26));
            } else if (r < 62) {
                ch = (uint8_t)(48 + (r - 52));
            } else {
                ch = (uint8_t)(r == 62 ? 32 : 44);
            }
            buf[i] = ch;
            lpos += 1;
        }
    }
    *seed_io = s;
    *line_pos_io = lpos;
    *line_tgt_io = ltgt;
}

static void fixed_emit(FixedState *st) {
    uint64_t fin = st->cur_crc ^ M32;
    st->chunks += 1;
    st->total_bytes += st->cur_len;
    st->xor_crc = (st->xor_crc ^ fin) & M32;
    st->h = fnv_i64(fnv_i64(fnv_i64(st->h, st->chunks), st->cur_len), (int64_t)fin);
    st->cur_crc = M32;
    st->cur_len = 0;
}

static void fixed_feed(const uint32_t *tab, FixedState *st, const uint8_t *buf, int64_t n) {
    int64_t pos = 0;
    while (pos < n) {
        int64_t rem = (int64_t)CHUNK_B_BYTES - st->cur_len;
        int64_t avail = n - pos;
        int64_t take = rem < avail ? rem : avail;
        st->cur_crc = crc32_update(tab, st->cur_crc, buf, pos, pos + take);
        st->cur_len += take;
        pos += take;
        if (st->cur_len == (int64_t)CHUNK_B_BYTES) {
            fixed_emit(st);
        }
    }
}

static void line_emit(LineState *st) {
    uint64_t fin = st->cur_crc ^ M32;
    st->chunks += 1;
    st->total_bytes += st->cur_len;
    st->total_lines += st->cur_lines;
    st->xor_crc = (st->xor_crc ^ fin) & M32;
    U64 h1 = fnv_i64(fnv_i64(st->h, st->chunks), st->cur_len);
    st->h = fnv_i64(fnv_i64(h1, st->cur_lines), (int64_t)fin);
    st->cur_crc = M32;
    st->cur_len = 0;
    st->cur_lines = 0;
}

static void line_feed(const uint32_t *tab, LineState *st, const uint8_t *buf, int64_t n) {
    int64_t pos = 0;
    while (pos < n) {
        int64_t nl = pos;
        while (nl < n && buf[nl] != 10U) {
            nl += 1;
        }
        if (nl < n) {
            int64_t end = nl + 1;
            st->cur_crc = crc32_update(tab, st->cur_crc, buf, pos, end);
            st->cur_len += end - pos;
            st->cur_lines += 1;
            pos = end;
            if (st->cur_lines == (int64_t)CHUNK_L_LINES) {
                line_emit(st);
            }
        } else {
            st->cur_crc = crc32_update(tab, st->cur_crc, buf, pos, n);
            st->cur_len += n - pos;
            pos = n;
        }
    }
}

static void cap_emit(CapState *st) {
    uint64_t fin = st->cur_crc ^ M32;
    st->chunks += 1;
    st->total_bytes += st->cur_len;
    if (st->cur_len > st->max_chunk) {
        st->max_chunk = st->cur_len;
    }
    st->xor_crc = (st->xor_crc ^ fin) & M32;
    st->h = fnv_i64(fnv_i64(fnv_i64(st->h, st->chunks), st->cur_len), (int64_t)fin);
    st->cur_crc = M32;
    st->cur_len = 0;
}

static void cap_flush_line(const uint32_t *tab, CapState *st, const uint8_t *lbuf) {
    if (st->line_len <= 0) {
        return;
    }
    if (st->cur_len > 0 && st->cur_len + st->line_len > (int64_t)CHUNK_C_BYTES) {
        cap_emit(st);
    }
    st->cur_crc = crc32_update(tab, st->cur_crc, lbuf, 0, st->line_len);
    st->cur_len += st->line_len;
    st->line_len = 0;
    if (st->cur_len == (int64_t)CHUNK_C_BYTES) {
        cap_emit(st);
    }
}

static void cap_feed(
    const uint32_t *tab,
    CapState *st,
    uint8_t *lbuf,
    const uint8_t *buf,
    int64_t n
) {
    for (int64_t i = 0; i < n; ++i) {
        uint8_t b = buf[i];
        lbuf[st->line_len] = b;
        st->line_len += 1;
        if (b == 10U || st->line_len == (int64_t)CHUNK_C_BYTES) {
            cap_flush_line(tab, st, lbuf);
        }
    }
}

static void run_pass(
    const uint32_t *tab,
    int64_t pass_idx,
    uint8_t *blk_buf,
    uint8_t *line_buf,
    BenchSummary *sum
) {
    int64_t seed = lcg_next((SEED_BASE + pass_idx * SEED_STRIDE) & M31);
    int64_t lpos = 0;
    int64_t ltgt = 36 + (pass_idx % 17);
    uint64_t stream_crc = M32;

    FixedState fb;
    memset(&fb, 0, sizeof(fb));
    fb.cur_crc = M32;
    fb.h = fnv_init();

    LineState fl;
    memset(&fl, 0, sizeof(fl));
    fl.cur_crc = M32;
    fl.h = fnv_init();

    CapState fc;
    memset(&fc, 0, sizeof(fc));
    fc.cur_crc = M32;
    fc.h = fnv_init();

    for (int64_t blk = 0; blk < N_BLOCKS; ++blk) {
        gen_block(blk_buf, &seed, &lpos, &ltgt);
        stream_crc = crc32_update(tab, stream_crc, blk_buf, 0, BLK_SIZE);
        fixed_feed(tab, &fb, blk_buf, BLK_SIZE);
        line_feed(tab, &fl, blk_buf, BLK_SIZE);
        cap_feed(tab, &fc, line_buf, blk_buf, BLK_SIZE);
    }

    if (fb.cur_len > 0) {
        fixed_emit(&fb);
    }
    if (fl.cur_len > 0) {
        line_emit(&fl);
    }
    cap_flush_line(tab, &fc, line_buf);
    if (fc.cur_len > 0) {
        cap_emit(&fc);
    }

    uint64_t fin_stream = stream_crc ^ M32;
    if (fb.total_bytes != (int64_t)PAYLOAD_BYTES || fl.total_bytes != (int64_t)PAYLOAD_BYTES
        || fc.total_bytes != (int64_t)PAYLOAD_BYTES || fc.max_chunk > (int64_t)CHUNK_C_BYTES) {
        sum->verify_err += 1;
    }

    sum->total_bytes += (int64_t)PAYLOAD_BYTES;
    sum->total_lines += fl.total_lines;
    sum->chunks_b += fb.chunks;
    sum->chunks_l += fl.chunks;
    sum->chunks_c += fc.chunks;
    sum->xor_stream = (sum->xor_stream ^ fin_stream) & M32;
    sum->xor_b = (sum->xor_b ^ fb.xor_crc) & M32;
    sum->xor_l = (sum->xor_l ^ fl.xor_crc) & M32;
    sum->xor_c = (sum->xor_c ^ fc.xor_crc) & M32;

    U64 h = sum->h;
    h = fnv_i64(h, (int64_t)fin_stream);
    h = fnv_i64(h, (int64_t)fb.h.hi);
    h = fnv_i64(h, (int64_t)fb.h.lo);
    h = fnv_i64(h, (int64_t)fl.h.hi);
    h = fnv_i64(h, (int64_t)fl.h.lo);
    h = fnv_i64(h, (int64_t)fc.h.hi);
    h = fnv_i64(h, (int64_t)fc.h.lo);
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
    int64_t total_passes = (int64_t)BASE_PASSES * scale;

    uint32_t tab[256];
    build_crc32_table(tab);

    int64_t kat_err = run_kat_checks(tab);
    int64_t kat_ok = (kat_err == 0) ? 1 : 0;

    uint8_t *blk_buf = (uint8_t *)malloc((size_t)BLK_SIZE);
    uint8_t *line_buf = (uint8_t *)malloc((size_t)CHUNK_C_BYTES);
    if (!blk_buf || !line_buf) {
        free(blk_buf);
        free(line_buf);
        fprintf(stderr, "oom\n");
        return 2;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t p = 0; p < total_passes; ++p) {
        run_pass(tab, p, blk_buf, line_buf, &sum);
    }

    free(blk_buf);
    free(line_buf);

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_passes);
    hf = fnv_i64(hf, sum.total_bytes);
    hf = fnv_i64(hf, sum.total_lines);
    hf = fnv_i64(hf, sum.chunks_b);
    hf = fnv_i64(hf, sum.chunks_l);
    hf = fnv_i64(hf, sum.chunks_c);
    hf = fnv_i64(hf, (int64_t)sum.xor_stream);
    hf = fnv_i64(hf, (int64_t)sum.xor_b);
    hf = fnv_i64(hf, (int64_t)sum.xor_l);
    hf = fnv_i64(hf, (int64_t)sum.xor_c);
    hf = fnv_i64(hf, kat_ok);

    int64_t ok = (kat_err == 0 && sum.verify_err == 0 && total_passes > 0) ? 1 : 0;

    printf(
        "coreutils_split_chunk_crc scale=%" PRId64 " passes=%" PRId64
        " bytes=%" PRId64 " lines=%" PRId64 " chunks_b=%" PRId64
        " chunks_l=%" PRId64 " chunks_c=%" PRId64 " crc_stream=%08" PRIx32
        " xor_b=%08" PRIx32 " xor_l=%08" PRIx32 " xor_c=%08" PRIx32
        " kat_ok=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_passes,
        sum.total_bytes,
        sum.total_lines,
        sum.chunks_b,
        sum.chunks_l,
        sum.chunks_c,
        (uint32_t)sum.xor_stream,
        (uint32_t)sum.xor_b,
        (uint32_t)sum.xor_l,
        (uint32_t)sum.xor_c,
        kat_ok,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
