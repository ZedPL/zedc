/*
 * POSIX `expand` and `unexpand` 8-Column Tab-Stop Round-Trip Benchmark (C99).
 *
 * Exercises 8-column tab expansion (`expand`), leading-blank tab compression
 * (`unexpand`), all-blank tab compression (`unexpand -a`), backspace column
 * tracking, and exact round-trip verification over 100,000 synthetic indented
 * lines (at scale=1).
 *
 * Bit-exact C99 counterpart to `coreutils_expand_unexpand_tabs.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_LINES = 100000,
    TAB_STOP = 8,
    LINE_CAP = 512,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_INIT = 314159265,
    CH_BS = 8,
    CH_TAB = 9,
    CH_LF = 10,
    CH_SP = 32,
    CH_COMMA = 44,
    CH_DOT = 46,
    CH_ZERO = 48,
    CH_COLON = 58,
    CH_EQ = 61,
    CH_UNDERSCORE = 95,
    CH_A = 97
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t len;
    int64_t tabs;
    int64_t extra;
} PassOut;

typedef struct {
    int64_t lines;
    int64_t in_bytes;
    int64_t exp_bytes;
    int64_t unexp_lead_bytes;
    int64_t unexp_all_bytes;
    int64_t tabs_expanded;
    int64_t lead_tabs_emitted;
    int64_t all_tabs_emitted;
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

static U64 fnv_buf(U64 h, const int64_t *buf, int64_t len) {
    for (int64_t i = 0; i < len; ++i) {
        h = fnv_byte(h, buf[i]);
    }
    return h;
}

static int64_t push_byte(int64_t *buf, int64_t len, int64_t b) {
    if (len < LINE_CAP) {
        buf[len] = b;
        return len + 1;
    }
    return len;
}

static int64_t gen_token_char(int64_t r) {
    int64_t k = r & 31;
    if (k < 26) {
        return CH_A + k;
    }
    if (k == 26) {
        return CH_UNDERSCORE;
    }
    if (k == 27) {
        return CH_ZERO + ((r >> 5) % 10);
    }
    if (k == 28) {
        return CH_COLON;
    }
    if (k == 29) {
        return CH_EQ;
    }
    if (k == 30) {
        return CH_COMMA;
    }
    return CH_DOT;
}

static int64_t generate_line(int64_t *buf, int64_t *seed_io) {
    int64_t s = *seed_io;
    int64_t len = 0;

    s = lcg_next(s);
    int64_t indent_mode = (s >> 8) & 7;
    s = lcg_next(s);
    int64_t indent_n = (s >> 8) & 15;

    if (indent_mode == 0) {
        int64_t nt = 1 + (indent_n & 3);
        for (int64_t i = 0; i < nt; ++i) {
            len = push_byte(buf, len, CH_TAB);
        }
    } else if (indent_mode == 1 || indent_mode == 2) {
        int64_t ns = 2 + indent_n;
        for (int64_t i = 0; i < ns; ++i) {
            len = push_byte(buf, len, CH_SP);
        }
    } else if (indent_mode == 3) {
        int64_t nt = 1 + (indent_n & 1);
        int64_t ns = 1 + ((indent_n >> 1) & 7);
        for (int64_t i = 0; i < nt; ++i) {
            len = push_byte(buf, len, CH_TAB);
        }
        for (int64_t i = 0; i < ns; ++i) {
            len = push_byte(buf, len, CH_SP);
        }
    } else if (indent_mode == 4) {
        int64_t ns1 = 1 + (indent_n & 3);
        int64_t ns2 = 1 + ((indent_n >> 2) & 3);
        for (int64_t i = 0; i < ns1; ++i) {
            len = push_byte(buf, len, CH_SP);
        }
        len = push_byte(buf, len, CH_TAB);
        for (int64_t i = 0; i < ns2; ++i) {
            len = push_byte(buf, len, CH_SP);
        }
    } else if (indent_mode == 5) {
        int64_t ns = 8 + (indent_n & 7);
        for (int64_t i = 0; i < ns; ++i) {
            len = push_byte(buf, len, CH_SP);
        }
    } else if (indent_mode == 6) {
        len = push_byte(buf, len, CH_SP);
    }

    s = lcg_next(s);
    int64_t n_segs = 3 + ((s >> 8) & 3);

    for (int64_t seg = 0; seg < n_segs; ++seg) {
        if (seg > 0) {
            s = lcg_next(s);
            int64_t gap_mode = (s >> 8) & 7;
            if (gap_mode < 2) {
                len = push_byte(buf, len, CH_SP);
            } else if (gap_mode < 5) {
                int64_t gsp = 2 + ((s >> 11) & 7);
                for (int64_t g = 0; g < gsp; ++g) {
                    len = push_byte(buf, len, CH_SP);
                }
            } else if (gap_mode == 5) {
                len = push_byte(buf, len, CH_TAB);
            } else if (gap_mode == 6) {
                len = push_byte(buf, len, CH_SP);
                len = push_byte(buf, len, CH_TAB);
            } else {
                len = push_byte(buf, len, CH_TAB);
                len = push_byte(buf, len, CH_SP);
                len = push_byte(buf, len, CH_SP);
            }
        }

        s = lcg_next(s);
        int64_t tok_len = 3 + ((s >> 8) & 7);
        for (int64_t j = 0; j < tok_len; ++j) {
            s = lcg_next(s);
            len = push_byte(buf, len, gen_token_char(s >> 8));
        }

        s = lcg_next(s);
        if (((s >> 8) & 31) == 0) {
            len = push_byte(buf, len, CH_BS);
            s = lcg_next(s);
            len = push_byte(buf, len, gen_token_char(s >> 8));
        }
    }

    len = push_byte(buf, len, CH_LF);
    *seed_io = s;
    return len;
}

static PassOut expand_line(const int64_t *in_buf, int64_t in_len, int64_t *out_buf) {
    int64_t out_len = 0;
    int64_t col = 0;
    int64_t tabs = 0;
    int64_t spaces = 0;

    for (int64_t i = 0; i < in_len; ++i) {
        int64_t c = in_buf[i];
        if (c == CH_TAB) {
            int64_t n = TAB_STOP - (col & 7);
            for (int64_t k = 0; k < n; ++k) {
                out_len = push_byte(out_buf, out_len, CH_SP);
            }
            col += n;
            tabs += 1;
            spaces += n;
        } else if (c == CH_BS) {
            out_len = push_byte(out_buf, out_len, CH_BS);
            if (col > 0) {
                col -= 1;
            }
        } else if (c == CH_LF) {
            out_len = push_byte(out_buf, out_len, CH_LF);
            col = 0;
        } else {
            out_len = push_byte(out_buf, out_len, c);
            col += 1;
        }
    }

    PassOut res;
    res.len = out_len;
    res.tabs = tabs;
    res.extra = spaces;
    return res;
}

static PassOut unexpand_line(const int64_t *in_buf, int64_t in_len, int64_t *out_buf,
                             int64_t all_blanks) {
    int64_t out_len = 0;
    int64_t col = 0;
    int64_t pending = 0;
    int64_t in_leading = 1;
    int64_t tabs = 0;
    int64_t flushed_spaces = 0;

    for (int64_t i = 0; i < in_len; ++i) {
        int64_t c = in_buf[i];
        int64_t convert = (all_blanks != 0 || in_leading != 0) ? 1 : 0;

        if (convert != 0 && c == CH_SP) {
            col += 1;
            pending += 1;
            if ((col & 7) == 0) {
                if (pending >= 2) {
                    out_len = push_byte(out_buf, out_len, CH_TAB);
                    tabs += 1;
                } else {
                    out_len = push_byte(out_buf, out_len, CH_SP);
                    flushed_spaces += 1;
                }
                pending = 0;
            }
        } else if (convert != 0 && c == CH_TAB) {
            int64_t step = TAB_STOP - (col & 7);
            col += step;
            pending = 0;
            out_len = push_byte(out_buf, out_len, CH_TAB);
            tabs += 1;
        } else {
            for (int64_t k = 0; k < pending; ++k) {
                out_len = push_byte(out_buf, out_len, CH_SP);
            }
            flushed_spaces += pending;
            pending = 0;

            out_len = push_byte(out_buf, out_len, c);
            if (c == CH_LF) {
                col = 0;
                in_leading = 1;
            } else if (c == CH_BS) {
                if (col > 0) {
                    col -= 1;
                }
                in_leading = 0;
            } else {
                col += 1;
                in_leading = 0;
            }
        }
    }

    for (int64_t k = 0; k < pending; ++k) {
        out_len = push_byte(out_buf, out_len, CH_SP);
    }
    flushed_spaces += pending;

    PassOut res;
    res.len = out_len;
    res.tabs = tabs;
    res.extra = flushed_spaces;
    return res;
}

static int64_t bufs_equal(const int64_t *a, int64_t a_len, const int64_t *b, int64_t b_len) {
    if (a_len != b_len) {
        return 0;
    }
    for (int64_t i = 0; i < a_len; ++i) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || s[0] == '\0') {
        return 0;
    }
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) {
            return 0;
        }
        a = a * 10 + (int64_t)d;
    }
    return (a > 0 && a <= 1000000) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0) {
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

    int64_t *in_buf = (int64_t *)calloc((size_t)LINE_CAP, sizeof(int64_t));
    int64_t *exp1_buf = (int64_t *)calloc((size_t)LINE_CAP, sizeof(int64_t));
    int64_t *unexp_lead_buf = (int64_t *)calloc((size_t)LINE_CAP, sizeof(int64_t));
    int64_t *unexp_all_buf = (int64_t *)calloc((size_t)LINE_CAP, sizeof(int64_t));
    int64_t *exp2_buf = (int64_t *)calloc((size_t)LINE_CAP, sizeof(int64_t));
    int64_t *exp3_buf = (int64_t *)calloc((size_t)LINE_CAP, sizeof(int64_t));

    if (!in_buf || !exp1_buf || !unexp_lead_buf || !unexp_all_buf || !exp2_buf || !exp3_buf) {
        free(in_buf);
        free(exp1_buf);
        free(unexp_lead_buf);
        free(unexp_all_buf);
        free(exp2_buf);
        free(exp3_buf);
        return 1;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    int64_t seed = SEED_INIT;

    for (int64_t i = 0; i < total_lines; ++i) {
        int64_t in_len = generate_line(in_buf, &seed);
        PassOut e1 = expand_line(in_buf, in_len, exp1_buf);
        PassOut ul = unexpand_line(exp1_buf, e1.len, unexp_lead_buf, 0);
        PassOut ua = unexpand_line(exp1_buf, e1.len, unexp_all_buf, 1);
        PassOut e2 = expand_line(unexp_lead_buf, ul.len, exp2_buf);
        PassOut e3 = expand_line(unexp_all_buf, ua.len, exp3_buf);

        int64_t err = 0;
        if (bufs_equal(exp1_buf, e1.len, exp2_buf, e2.len) == 0) {
            err += 1;
        }
        if (bufs_equal(exp1_buf, e1.len, exp3_buf, e3.len) == 0) {
            err += 1;
        }
        if (ua.len > ul.len || ul.len > e1.len) {
            err += 1;
        }

        U64 h1 = fnv_buf(sum.h, exp1_buf, e1.len);
        U64 h2 = fnv_buf(h1, unexp_lead_buf, ul.len);
        U64 h3 = fnv_buf(h2, unexp_all_buf, ua.len);

        sum.lines += 1;
        sum.in_bytes += in_len;
        sum.exp_bytes += e1.len;
        sum.unexp_lead_bytes += ul.len;
        sum.unexp_all_bytes += ua.len;
        sum.tabs_expanded += e1.tabs;
        sum.lead_tabs_emitted += ul.tabs;
        sum.all_tabs_emitted += ua.tabs;
        sum.verify_err += err;
        sum.h = h3;
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, sum.lines);
    hf = fnv_i64(hf, sum.in_bytes);
    hf = fnv_i64(hf, sum.exp_bytes);
    hf = fnv_i64(hf, sum.unexp_lead_bytes);
    hf = fnv_i64(hf, sum.unexp_all_bytes);
    hf = fnv_i64(hf, sum.tabs_expanded);
    hf = fnv_i64(hf, sum.lead_tabs_emitted);
    hf = fnv_i64(hf, sum.all_tabs_emitted);

    int64_t ok = (sum.verify_err == 0 && sum.lines == total_lines && sum.tabs_expanded > 0 &&
                  sum.lead_tabs_emitted > 0 && sum.all_tabs_emitted > sum.lead_tabs_emitted &&
                  sum.unexp_all_bytes < sum.unexp_lead_bytes &&
                  sum.unexp_lead_bytes < sum.exp_bytes)
                     ? 1
                     : 0;

    printf(
        "coreutils_expand_unexpand_tabs scale=%" PRId64 " lines=%" PRId64
        " in_bytes=%" PRId64 " exp_bytes=%" PRId64
        " unexp_lead_bytes=%" PRId64 " unexp_all_bytes=%" PRId64
        " tabs_exp=%" PRId64 " lead_tabs=%" PRId64 " all_tabs=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        sum.lines,
        sum.in_bytes,
        sum.exp_bytes,
        sum.unexp_lead_bytes,
        sum.unexp_all_bytes,
        sum.tabs_expanded,
        sum.lead_tabs_emitted,
        sum.all_tabs_emitted,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(in_buf);
    free(exp1_buf);
    free(unexp_lead_buf);
    free(unexp_all_buf);
    free(exp2_buf);
    free(exp3_buf);
    return ok ? 0 : 1;
}
