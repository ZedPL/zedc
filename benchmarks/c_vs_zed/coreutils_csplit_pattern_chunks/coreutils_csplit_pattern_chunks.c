/*
 * Pattern-delimited `csplit` chunk splitter over a 2 MiB synthetic log stream
 * with per-chunk byte/line IEEE 802.3 CRC-32 checksum rollup (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_csplit_pattern_chunks.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_PASSES = 4,
    PAYLOAD_BYTES = 2097152,
    MAX_LINE = 128,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 271828183,
    SEED_STRIDE = 26544357
};

static const uint64_t IEEE_CRC_POLY = 0xEDB88320ULL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

static const uint8_t PAT_HDR[11] = {'=', '=', '=', ' ', 'S', 'E', 'C', 'T', 'I', 'O', 'N'};
static const uint8_t PAT_ERR[6] = {'E', 'R', 'R', 'O', 'R', ':'};
static const uint8_t PAT_CHK[9] = {'-', '-', '-', ' ', 'C', 'H', 'K', 'P', 'T'};

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    uint64_t cur_crc;
    int64_t cur_bytes;
    int64_t cur_lines;
    int64_t chunks;
    int64_t total_bytes;
    int64_t total_lines;
    int64_t max_chunk_bytes;
    uint64_t xor_crc;
    U64 h;
} HdrState;

typedef struct {
    uint64_t cur_crc;
    int64_t cur_bytes;
    int64_t cur_lines;
    int64_t pending_cut;
    int64_t chunks;
    int64_t total_bytes;
    int64_t total_lines;
    int64_t max_chunk_lines;
    uint64_t xor_crc;
    U64 h;
} ErrState;

typedef struct {
    uint64_t cur_crc;
    int64_t cur_bytes;
    int64_t cur_lines;
    int64_t active;
    int64_t chunks;
    int64_t total_bytes;
    int64_t total_lines;
    int64_t suppressed_bytes;
    int64_t suppressed_lines;
    uint64_t xor_crc;
    U64 h;
} SkipState;

typedef struct {
    int64_t total_bytes;
    int64_t total_lines;
    int64_t chunks_hdr;
    int64_t chunks_err;
    int64_t chunks_skip;
    int64_t suppressed_lines;
    uint64_t xor_stream;
    uint64_t xor_hdr;
    uint64_t xor_err;
    uint64_t xor_skip;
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

static int64_t match_prefix(const uint8_t *buf, int64_t len, const uint8_t *pat, int64_t plen) {
    if (len < plen) {
        return 0;
    }
    for (int64_t i = 0; i < plen; ++i) {
        if (buf[i] != pat[i]) {
            return 0;
        }
    }
    return 1;
}

static int64_t match_substr(const uint8_t *buf, int64_t len, const uint8_t *pat, int64_t plen) {
    if (len < plen) {
        return 0;
    }
    int64_t limit = len - plen;
    for (int64_t pos = 0; pos <= limit; ++pos) {
        if (buf[pos] == pat[0]) {
            int64_t ok = 1;
            for (int64_t j = 1; j < plen; ++j) {
                if (buf[pos + j] != pat[j]) {
                    ok = 0;
                    break;
                }
            }
            if (ok != 0) {
                return 1;
            }
        }
    }
    return 0;
}

static uint8_t payload_char(int64_t r) {
    if (r < 26) {
        return (uint8_t)(97 + r);
    }
    if (r < 52) {
        return (uint8_t)(65 + (r - 26));
    }
    if (r < 62) {
        return (uint8_t)(48 + (r - 52));
    }
    return (uint8_t)(r == 62 ? 32 : 45);
}

static int64_t gen_log_line(uint8_t *buf, int64_t rem, int64_t line_idx, int64_t *seed_io) {
    int64_t s = lcg_next(*seed_io);
    int64_t want = 32 + ((s >> 8) & 63);
    int64_t len = want < rem ? want : rem;
    if (len <= 0) {
        *seed_io = s;
        return 0;
    }
    int64_t body_len = len - 1;
    int64_t kind = 3;
    if (line_idx > 0 && (line_idx % 96) == 0 && body_len >= 12) {
        kind = 2;
    } else if (((s >> 14) % 47) == 0 && body_len >= 14) {
        kind = 0;
    } else if (((s >> 17) % 23) == 0 && body_len >= 20) {
        kind = 1;
    }

    int64_t pos = 0;
    if (kind == 0) {
        for (int64_t k = 0; k < 11; ++k) {
            buf[pos++] = PAT_HDR[k];
        }
        buf[pos++] = 32U;
    } else if (kind == 2) {
        for (int64_t k = 0; k < 9; ++k) {
            buf[pos++] = PAT_CHK[k];
        }
        buf[pos++] = 32U;
    } else if (kind == 1) {
        const uint8_t tag[7] = {'[', 'E', 'R', 'R', ']', ' ', ' '};
        for (int64_t k = 0; k < 6; ++k) {
            buf[pos++] = tag[k];
        }
    } else if (body_len >= 6) {
        const uint8_t tag[6] = {'[', 'I', 'N', 'F', ']', ' '};
        for (int64_t k = 0; k < 6; ++k) {
            buf[pos++] = tag[k];
        }
    }

    int64_t err_at = (kind == 1) ? (pos + ((body_len - pos - 6) / 2)) : -1;
    while (pos < body_len) {
        if (kind == 1 && pos == err_at && pos + 6 <= body_len) {
            for (int64_t k = 0; k < 6; ++k) {
                buf[pos++] = PAT_ERR[k];
            }
        } else {
            s = lcg_next(s);
            buf[pos++] = payload_char((s >> 16) & 63);
        }
    }
    buf[body_len] = 10U;
    *seed_io = s;
    return len;
}

static void hdr_emit(HdrState *st) {
    uint64_t fin = st->cur_crc ^ M32;
    st->chunks += 1;
    st->total_bytes += st->cur_bytes;
    st->total_lines += st->cur_lines;
    if (st->cur_bytes > st->max_chunk_bytes) {
        st->max_chunk_bytes = st->cur_bytes;
    }
    st->xor_crc = (st->xor_crc ^ fin) & M32;
    U64 h1 = fnv_i64(fnv_i64(st->h, st->chunks), st->cur_bytes);
    st->h = fnv_i64(fnv_i64(h1, st->cur_lines), (int64_t)fin);
    st->cur_crc = M32;
    st->cur_bytes = 0;
    st->cur_lines = 0;
}

static void hdr_feed_line(const uint32_t *tab, HdrState *st, const uint8_t *buf, int64_t len) {
    if (st->cur_bytes > 0 && match_prefix(buf, len, PAT_HDR, 11) != 0) {
        hdr_emit(st);
    }
    st->cur_crc = crc32_update(tab, st->cur_crc, buf, 0, len);
    st->cur_bytes += len;
    st->cur_lines += 1;
}

static void err_emit(ErrState *st) {
    uint64_t fin = st->cur_crc ^ M32;
    st->chunks += 1;
    st->total_bytes += st->cur_bytes;
    st->total_lines += st->cur_lines;
    if (st->cur_lines > st->max_chunk_lines) {
        st->max_chunk_lines = st->cur_lines;
    }
    st->xor_crc = (st->xor_crc ^ fin) & M32;
    U64 h1 = fnv_i64(fnv_i64(st->h, st->chunks), st->cur_bytes);
    st->h = fnv_i64(fnv_i64(h1, st->cur_lines), (int64_t)fin);
    st->cur_crc = M32;
    st->cur_bytes = 0;
    st->cur_lines = 0;
}

static void err_feed_line(const uint32_t *tab, ErrState *st, const uint8_t *buf, int64_t len) {
    st->cur_crc = crc32_update(tab, st->cur_crc, buf, 0, len);
    st->cur_bytes += len;
    st->cur_lines += 1;
    if (st->pending_cut > 0) {
        st->pending_cut -= 1;
        if (st->pending_cut == 0) {
            err_emit(st);
        }
    } else if (match_substr(buf, len, PAT_ERR, 6) != 0) {
        st->pending_cut = 1;
    }
}

static void skip_emit(SkipState *st) {
    uint64_t fin = st->cur_crc ^ M32;
    st->chunks += 1;
    st->total_bytes += st->cur_bytes;
    st->total_lines += st->cur_lines;
    st->xor_crc = (st->xor_crc ^ fin) & M32;
    U64 h1 = fnv_i64(fnv_i64(st->h, st->chunks), st->cur_bytes);
    st->h = fnv_i64(fnv_i64(h1, st->cur_lines), (int64_t)fin);
    st->cur_crc = M32;
    st->cur_bytes = 0;
    st->cur_lines = 0;
}

static void skip_feed_line(const uint32_t *tab, SkipState *st, const uint8_t *buf, int64_t len) {
    int64_t is_chk = match_prefix(buf, len, PAT_CHK, 9);
    if (st->active == 0) {
        if (is_chk != 0) {
            st->active = 1;
            st->cur_crc = crc32_update(tab, st->cur_crc, buf, 0, len);
            st->cur_bytes += len;
            st->cur_lines += 1;
        } else {
            st->suppressed_bytes += len;
            st->suppressed_lines += 1;
        }
        return;
    }
    int64_t is_hdr = match_prefix(buf, len, PAT_HDR, 11);
    if (st->cur_bytes > 0 && (is_chk != 0 || is_hdr != 0)) {
        skip_emit(st);
    }
    st->cur_crc = crc32_update(tab, st->cur_crc, buf, 0, len);
    st->cur_bytes += len;
    st->cur_lines += 1;
}

static int64_t run_kat_checks(const uint32_t *tab) {
    int64_t err = 0;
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
    uint8_t s_hdr[15] = {'=', '=', '=', ' ', 'S', 'E', 'C', 'T', 'I', 'O', 'N', ' ', '1', '0', 10};
    uint8_t s_err[14] = {'a', 'b', ' ', 'E', 'R', 'R', 'O', 'R', ':', ' ', '9', '9', ' ', 10};
    uint8_t s_chk[12] = {'-', '-', '-', ' ', 'C', 'H', 'K', 'P', 'T', ' ', '1', 10};
    if (match_prefix(s_hdr, 15, PAT_HDR, 11) != 1 || match_prefix(s_err, 14, PAT_HDR, 11) != 0) {
        err += 1;
    }
    if (match_substr(s_err, 14, PAT_ERR, 6) != 1 || match_substr(s_hdr, 15, PAT_ERR, 6) != 0) {
        err += 1;
    }
    if (match_prefix(s_chk, 12, PAT_CHK, 9) != 1 || match_prefix(s_hdr, 15, PAT_CHK, 9) != 0) {
        err += 1;
    }
    return err;
}

static void run_pass(const uint32_t *tab, int64_t pass_idx, uint8_t *line_buf, BenchSummary *sum) {
    int64_t seed = lcg_next((SEED_BASE + pass_idx * SEED_STRIDE) & M31);
    int64_t emitted = 0;
    int64_t lines = 0;
    uint64_t stream_crc = M32;

    HdrState hs;
    memset(&hs, 0, sizeof(hs));
    hs.cur_crc = M32;
    hs.h = fnv_init();

    ErrState es;
    memset(&es, 0, sizeof(es));
    es.cur_crc = M32;
    es.h = fnv_init();

    SkipState ss;
    memset(&ss, 0, sizeof(ss));
    ss.cur_crc = M32;
    ss.h = fnv_init();

    while (emitted < (int64_t)PAYLOAD_BYTES) {
        int64_t rem = (int64_t)PAYLOAD_BYTES - emitted;
        int64_t len = gen_log_line(line_buf, rem, lines, &seed);
        stream_crc = crc32_update(tab, stream_crc, line_buf, 0, len);
        hdr_feed_line(tab, &hs, line_buf, len);
        err_feed_line(tab, &es, line_buf, len);
        skip_feed_line(tab, &ss, line_buf, len);
        emitted += len;
        lines += 1;
    }

    if (hs.cur_bytes > 0) {
        hdr_emit(&hs);
    }
    if (es.cur_bytes > 0) {
        err_emit(&es);
    }
    if (ss.cur_bytes > 0) {
        skip_emit(&ss);
    }

    uint64_t fin_stream = stream_crc ^ M32;
    if (hs.total_bytes != (int64_t)PAYLOAD_BYTES || hs.total_lines != lines
        || es.total_bytes != (int64_t)PAYLOAD_BYTES || es.total_lines != lines
        || (ss.total_bytes + ss.suppressed_bytes) != (int64_t)PAYLOAD_BYTES
        || (ss.total_lines + ss.suppressed_lines) != lines) {
        sum->verify_err += 1;
    }

    sum->total_bytes += (int64_t)PAYLOAD_BYTES;
    sum->total_lines += lines;
    sum->chunks_hdr += hs.chunks;
    sum->chunks_err += es.chunks;
    sum->chunks_skip += ss.chunks;
    sum->suppressed_lines += ss.suppressed_lines;
    sum->xor_stream = (sum->xor_stream ^ fin_stream) & M32;
    sum->xor_hdr = (sum->xor_hdr ^ hs.xor_crc) & M32;
    sum->xor_err = (sum->xor_err ^ es.xor_crc) & M32;
    sum->xor_skip = (sum->xor_skip ^ ss.xor_crc) & M32;

    U64 h = sum->h;
    h = fnv_i64(h, (int64_t)fin_stream);
    h = fnv_i64(h, (int64_t)hs.h.hi);
    h = fnv_i64(h, (int64_t)hs.h.lo);
    h = fnv_i64(h, hs.max_chunk_bytes);
    h = fnv_i64(h, (int64_t)es.h.hi);
    h = fnv_i64(h, (int64_t)es.h.lo);
    h = fnv_i64(h, es.max_chunk_lines);
    h = fnv_i64(h, (int64_t)ss.h.hi);
    h = fnv_i64(h, (int64_t)ss.h.lo);
    h = fnv_i64(h, ss.suppressed_bytes);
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

    uint8_t line_buf[MAX_LINE];
    memset(line_buf, 0, sizeof(line_buf));

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t p = 0; p < total_passes; ++p) {
        run_pass(tab, p, line_buf, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_passes);
    hf = fnv_i64(hf, sum.total_bytes);
    hf = fnv_i64(hf, sum.total_lines);
    hf = fnv_i64(hf, sum.chunks_hdr);
    hf = fnv_i64(hf, sum.chunks_err);
    hf = fnv_i64(hf, sum.chunks_skip);
    hf = fnv_i64(hf, sum.suppressed_lines);
    hf = fnv_i64(hf, (int64_t)sum.xor_stream);
    hf = fnv_i64(hf, (int64_t)sum.xor_hdr);
    hf = fnv_i64(hf, (int64_t)sum.xor_err);
    hf = fnv_i64(hf, (int64_t)sum.xor_skip);
    hf = fnv_i64(hf, kat_ok);

    int64_t ok = (kat_err == 0 && sum.verify_err == 0 && total_passes > 0) ? 1 : 0;

    printf(
        "coreutils_csplit_pattern_chunks scale=%" PRId64 " passes=%" PRId64
        " bytes=%" PRId64 " lines=%" PRId64 " chunks_hdr=%" PRId64
        " chunks_err=%" PRId64 " chunks_skip=%" PRId64 " suppressed=%" PRId64
        " crc_stream=%08" PRIx32 " xor_hdr=%08" PRIx32 " xor_err=%08" PRIx32
        " xor_skip=%08" PRIx32 " kat_ok=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_passes,
        sum.total_bytes,
        sum.total_lines,
        sum.chunks_hdr,
        sum.chunks_err,
        sum.chunks_skip,
        sum.suppressed_lines,
        (uint32_t)sum.xor_stream,
        (uint32_t)sum.xor_hdr,
        (uint32_t)sum.xor_err,
        (uint32_t)sum.xor_skip,
        kat_ok,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
