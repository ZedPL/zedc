/*
 * POSIX `nl` Logical Page Header/Body/Footer Section Line Numbering
 * over 100,000 Deterministic Synthetic Lines (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_nl_line_number.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    NUM_PROFILES = 4,
    PAGES_PER_PROFILE = 100,
    LINES_PER_PAGE = 250,
    HEADER_BODY_LINES = 6,
    BODY_LINES = 234,
    FOOTER_LINES = 7,
    IN_BUF_CAP = 49152,
    OUT_BUF_CAP = 57344,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 314159265,
    SEED_STRIDE = 17320508,
    CH_TAB = 9,
    CH_LF = 10,
    CH_SP = 32,
    CH_HASH = 35,
    CH_ZERO = 48,
    CH_COLON = 58,
    CH_BSLASH = 92,
    CH_A = 97,
    CH_PIPE = 124,
    SEC_HEADER = 0,
    SEC_BODY = 1,
    SEC_FOOTER = 2,
    STYLE_ALL = 0,
    STYLE_NONEMPTY = 1,
    STYLE_NONE = 2,
    STYLE_MATCH = 3,
    FMT_RN = 0,
    FMT_RZ = 1,
    FMT_LN = 2
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t *buf;
    int64_t len;
    int64_t cap;
} ByteBuf;

typedef struct {
    int64_t header_style;
    int64_t body_style;
    int64_t footer_style;
    int64_t num_fmt;
    int64_t num_width;
    int64_t start_num;
    int64_t incr;
    int64_t join_blank;
    int64_t no_renumber;
    int64_t sep_ch;
    int64_t match_ch;
} NlConfig;

typedef struct {
    ByteBuf out;
    int64_t next_line_no;
    int64_t delim_lines;
    int64_t header_lines;
    int64_t body_lines;
    int64_t footer_lines;
    int64_t numbered_lines;
    int64_t unnumbered_lines;
    int64_t blank_joined;
    int64_t out_lines;
} NlPageResult;

typedef struct {
    int64_t total_lines;
    int64_t in_bytes;
    int64_t out_bytes;
    int64_t delim_lines;
    int64_t header_lines;
    int64_t body_lines;
    int64_t footer_lines;
    int64_t numbered_lines;
    int64_t unnumbered_lines;
    int64_t blank_joined;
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

static U64 fnv_byte(U64 h, int64_t b) {
    uint64_t byte = (uint64_t)(b & 255);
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

static ByteBuf buf_new(int64_t cap) {
    ByteBuf b;
    b.buf = (int64_t *)calloc((size_t)cap, sizeof(int64_t));
    b.len = 0;
    b.cap = cap;
    return b;
}

static void buf_push(ByteBuf *b, int64_t ch) {
    if (b->len < b->cap) {
        b->buf[b->len] = ch;
        b->len += 1;
    }
}

static void buf_emit_delim(ByteBuf *b, int64_t pairs) {
    for (int64_t i = 0; i < pairs; ++i) {
        buf_push(b, CH_BSLASH);
        buf_push(b, CH_COLON);
    }
    buf_push(b, CH_LF);
}

static NlConfig make_config(int64_t prof) {
    NlConfig c;
    c.match_ch = CH_HASH;
    if (prof == 0) {
        c.header_style = STYLE_NONE;
        c.body_style = STYLE_NONEMPTY;
        c.footer_style = STYLE_NONE;
        c.num_fmt = FMT_RN;
        c.num_width = 6;
        c.start_num = 1;
        c.incr = 1;
        c.join_blank = 1;
        c.no_renumber = 0;
        c.sep_ch = CH_TAB;
    } else if (prof == 1) {
        c.header_style = STYLE_ALL;
        c.body_style = STYLE_ALL;
        c.footer_style = STYLE_NONE;
        c.num_fmt = FMT_RZ;
        c.num_width = 6;
        c.start_num = 10;
        c.incr = 2;
        c.join_blank = 2;
        c.no_renumber = 0;
        c.sep_ch = CH_COLON;
    } else if (prof == 2) {
        c.header_style = STYLE_NONEMPTY;
        c.body_style = STYLE_NONEMPTY;
        c.footer_style = STYLE_NONEMPTY;
        c.num_fmt = FMT_LN;
        c.num_width = 5;
        c.start_num = 1;
        c.incr = 3;
        c.join_blank = 1;
        c.no_renumber = 1;
        c.sep_ch = CH_PIPE;
    } else {
        c.header_style = STYLE_ALL;
        c.body_style = STYLE_MATCH;
        c.footer_style = STYLE_NONEMPTY;
        c.num_fmt = FMT_RN;
        c.num_width = 6;
        c.start_num = 100;
        c.incr = 5;
        c.join_blank = 1;
        c.no_renumber = 0;
        c.sep_ch = CH_TAB;
    }
    return c;
}

static int64_t emit_text_line(ByteBuf *b, int64_t s0, int64_t n_words, int64_t prefix_ch) {
    int64_t s = s0;
    if (prefix_ch > 0) {
        buf_push(b, prefix_ch);
        buf_push(b, CH_SP);
    }
    for (int64_t w = 0; w < n_words; ++w) {
        if (w > 0) {
            buf_push(b, CH_SP);
        }
        s = lcg_next(s);
        int64_t wlen = 4 + ((s >> 9) % 8);
        for (int64_t c = 0; c < wlen; ++c) {
            s = lcg_next(s);
            buf_push(b, CH_A + ((s >> 11) % 26));
        }
    }
    buf_push(b, CH_LF);
    return s;
}

static int64_t emit_near_delim(ByteBuf *b, int64_t s0) {
    buf_push(b, CH_BSLASH);
    buf_push(b, CH_COLON);
    buf_push(b, CH_BSLASH);
    buf_push(b, CH_COLON);
    return emit_text_line(b, s0, 5, 0);
}

static ByteBuf gen_page(int64_t page_id) {
    ByteBuf b = buf_new(IN_BUF_CAP);
    int64_t s = lcg_next((SEED_BASE + page_id * SEED_STRIDE) & M31);

    buf_emit_delim(&b, 3);
    for (int64_t i = 0; i < HEADER_BODY_LINES; ++i) {
        if (i == 3) {
            buf_push(&b, CH_LF);
        } else {
            s = lcg_next(s);
            int64_t nw = 6 + ((s >> 10) % 6);
            s = emit_text_line(&b, s, nw, 0);
        }
    }

    buf_emit_delim(&b, 2);
    for (int64_t i = 0; i < BODY_LINES; ++i) {
        int64_t m = i % 19;
        if (m == 5 || m == 6 || m == 14) {
            buf_push(&b, CH_LF);
        } else if (m == 11) {
            s = emit_near_delim(&b, s);
        } else {
            s = lcg_next(s);
            int64_t nw = 9 + ((s >> 10) % 8);
            int64_t pfx = (i % 4 == 0) ? CH_HASH : 0;
            s = emit_text_line(&b, s, nw, pfx);
        }
    }

    buf_emit_delim(&b, 1);
    for (int64_t i = 0; i < FOOTER_LINES; ++i) {
        if (i == 2 || i == 5) {
            buf_push(&b, CH_LF);
        } else {
            s = lcg_next(s);
            int64_t nw = 5 + ((s >> 10) % 5);
            s = emit_text_line(&b, s, nw, 0);
        }
    }
    return b;
}

static int64_t detect_delim(const int64_t *buf, int64_t start, int64_t end) {
    int64_t len = end - start;
    if (len == 6 && buf[start] == CH_BSLASH && buf[start + 1] == CH_COLON
        && buf[start + 2] == CH_BSLASH && buf[start + 3] == CH_COLON
        && buf[start + 4] == CH_BSLASH && buf[start + 5] == CH_COLON) {
        return SEC_HEADER;
    }
    if (len == 4 && buf[start] == CH_BSLASH && buf[start + 1] == CH_COLON
        && buf[start + 2] == CH_BSLASH && buf[start + 3] == CH_COLON) {
        return SEC_BODY;
    }
    if (len == 2 && buf[start] == CH_BSLASH && buf[start + 1] == CH_COLON) {
        return SEC_FOOTER;
    }
    return -1;
}

static int64_t section_style(NlConfig cfg, int64_t sec) {
    if (sec == SEC_HEADER) {
        return cfg.header_style;
    }
    if (sec == SEC_FOOTER) {
        return cfg.footer_style;
    }
    return cfg.body_style;
}

static void emit_number_prefix(ByteBuf *out, int64_t num, NlConfig cfg) {
    int64_t digits[20];
    int64_t n = 0;
    int64_t v = (num < 0) ? 0 : num;
    if (v == 0) {
        digits[0] = 0;
        n = 1;
    } else {
        while (v > 0 && n < 20) {
            digits[n] = v % 10;
            v /= 10;
            n += 1;
        }
    }
    int64_t pad = (cfg.num_width > n) ? (cfg.num_width - n) : 0;
    if (cfg.num_fmt == FMT_LN) {
        for (int64_t k = n - 1; k >= 0; --k) {
            buf_push(out, CH_ZERO + digits[k]);
        }
        for (int64_t p = 0; p < pad; ++p) {
            buf_push(out, CH_SP);
        }
    } else {
        int64_t pad_ch = (cfg.num_fmt == FMT_RZ) ? CH_ZERO : CH_SP;
        for (int64_t p = 0; p < pad; ++p) {
            buf_push(out, pad_ch);
        }
        for (int64_t k = n - 1; k >= 0; --k) {
            buf_push(out, CH_ZERO + digits[k]);
        }
    }
    buf_push(out, cfg.sep_ch);
}

static void emit_blank_prefix(ByteBuf *out, NlConfig cfg) {
    for (int64_t p = 0; p <= cfg.num_width; ++p) {
        buf_push(out, CH_SP);
    }
}

static NlPageResult nl_process_page(ByteBuf inp, NlConfig cfg, int64_t init_line_no) {
    NlPageResult res;
    res.out = buf_new(OUT_BUF_CAP);
    res.next_line_no = init_line_no;
    res.delim_lines = 0;
    res.header_lines = 0;
    res.body_lines = 0;
    res.footer_lines = 0;
    res.numbered_lines = 0;
    res.unnumbered_lines = 0;
    res.blank_joined = 0;
    res.out_lines = 0;

    int64_t sec = SEC_BODY;
    int64_t line_no = init_line_no;
    int64_t blank_run = 0;
    int64_t pos = 0;

    while (pos < inp.len) {
        int64_t end = pos;
        while (end < inp.len && inp.buf[end] != CH_LF) {
            end += 1;
        }
        int64_t delim = detect_delim(inp.buf, pos, end);
        if (delim >= 0) {
            sec = delim;
            blank_run = 0;
            if (delim == SEC_HEADER && cfg.no_renumber == 0) {
                line_no = cfg.start_num;
            }
            buf_push(&res.out, CH_LF);
            res.delim_lines += 1;
            res.out_lines += 1;
        } else {
            if (sec == SEC_HEADER) {
                res.header_lines += 1;
            } else if (sec == SEC_FOOTER) {
                res.footer_lines += 1;
            } else {
                res.body_lines += 1;
            }
            int64_t style = section_style(cfg, sec);
            int64_t is_empty = (end == pos) ? 1 : 0;
            int64_t do_num = 0;
            if (style == STYLE_ALL) {
                if (is_empty) {
                    blank_run += 1;
                    if (blank_run >= cfg.join_blank) {
                        do_num = 1;
                        blank_run = 0;
                    } else {
                        res.blank_joined += 1;
                    }
                } else {
                    blank_run = 0;
                    do_num = 1;
                }
            } else if (style == STYLE_NONEMPTY) {
                blank_run = 0;
                do_num = is_empty ? 0 : 1;
            } else if (style == STYLE_MATCH) {
                blank_run = 0;
                do_num = (!is_empty && inp.buf[pos] == cfg.match_ch) ? 1 : 0;
            } else {
                blank_run = 0;
                do_num = 0;
            }

            if (do_num) {
                emit_number_prefix(&res.out, line_no, cfg);
                line_no += cfg.incr;
                res.numbered_lines += 1;
            } else {
                emit_blank_prefix(&res.out, cfg);
                res.unnumbered_lines += 1;
            }
            for (int64_t k = pos; k < end; ++k) {
                buf_push(&res.out, inp.buf[k]);
            }
            buf_push(&res.out, CH_LF);
            res.out_lines += 1;
        }
        pos = (end < inp.len) ? (end + 1) : end;
    }

    res.next_line_no = line_no;
    return res;
}

static U64 hash_bytes(U64 h, ByteBuf b) {
    for (int64_t i = 0; i < b.len; ++i) {
        h = fnv_byte(h, b.buf[i]);
    }
    return h;
}

static int64_t count_newlines(ByteBuf b) {
    int64_t cnt = 0;
    for (int64_t i = 0; i < b.len; ++i) {
        if (b.buf[i] == CH_LF) {
            cnt += 1;
        }
    }
    return cnt;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t a = 0;
    for (size_t i = 0; s[i]; ++i) {
        int64_t d = (int64_t)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) {
            return 0;
        }
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return (v > 0) ? v : 1;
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
    int64_t pages_per_prof = PAGES_PER_PROFILE * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t prof = 0; prof < NUM_PROFILES; ++prof) {
        NlConfig cfg = make_config(prof);
        int64_t line_no = cfg.start_num;
        for (int64_t p = 0; p < pages_per_prof; ++p) {
            int64_t page_id = prof * pages_per_prof + p;
            ByteBuf inp = gen_page(page_id);
            NlPageResult res = nl_process_page(inp, cfg, line_no);

            int64_t err = 0;
            if (res.delim_lines != 3) {
                err += 1;
            }
            if (res.delim_lines + res.header_lines + res.body_lines + res.footer_lines != LINES_PER_PAGE) {
                err += 1;
            }
            if (res.delim_lines + res.numbered_lines + res.unnumbered_lines != LINES_PER_PAGE) {
                err += 1;
            }
            if (res.out_lines != LINES_PER_PAGE || count_newlines(res.out) != LINES_PER_PAGE) {
                err += 1;
            }
            if (cfg.no_renumber == 1 && res.next_line_no != line_no + res.numbered_lines * cfg.incr) {
                err += 1;
            }

            sum.h = hash_bytes(sum.h, res.out);
            sum.h = fnv_i64(fnv_i64(sum.h, res.numbered_lines), res.next_line_no);

            sum.total_lines += res.out_lines;
            sum.in_bytes += inp.len;
            sum.out_bytes += res.out.len;
            sum.delim_lines += res.delim_lines;
            sum.header_lines += res.header_lines;
            sum.body_lines += res.body_lines;
            sum.footer_lines += res.footer_lines;
            sum.numbered_lines += res.numbered_lines;
            sum.unnumbered_lines += res.unnumbered_lines;
            sum.blank_joined += res.blank_joined;
            sum.verify_err += err;
            line_no = res.next_line_no;

            free(inp.buf);
            free(res.out.buf);
        }
    }

    U64 hf = fnv_i64(fnv_i64(fnv_i64(sum.h, sum.total_lines), sum.in_bytes), sum.out_bytes);
    hf = fnv_i64(fnv_i64(fnv_i64(hf, sum.numbered_lines), sum.unnumbered_lines), sum.blank_joined);

    int ok = (sum.verify_err == 0
        && sum.total_lines == NUM_PROFILES * pages_per_prof * LINES_PER_PAGE
        && sum.delim_lines > 0
        && sum.numbered_lines > 0
        && sum.blank_joined > 0) ? 1 : 0;

    printf(
        "coreutils_nl_line_number scale=%" PRId64 " lines=%" PRId64
        " in_bytes=%" PRId64 " out_bytes=%" PRId64
        " delims=%" PRId64 " header=%" PRId64 " body=%" PRId64 " footer=%" PRId64
        " numbered=%" PRId64 " unnumbered=%" PRId64 " blank_joined=%" PRId64
        " ok=%d checksum=%08" PRIx64 "%08" PRIx64 "\n",
        scale, sum.total_lines, sum.in_bytes, sum.out_bytes,
        sum.delim_lines, sum.header_lines, sum.body_lines, sum.footer_lines,
        sum.numbered_lines, sum.unnumbered_lines, sum.blank_joined,
        ok, hf.hi, hf.lo);
    return ok ? 0 : 1;
}
