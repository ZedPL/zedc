/*
 * POSIX `fold -s -w 72` Space-Aware Column Line Wrapper over 1 MiB Synthetic
 * Prose Lines (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_fold_word_wrap.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MIB_BYTES = 1048576,
    FOLD_WIDTH = 72,
    LINE_BUF_CAP = 512,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 314159265,
    SEED_STRIDE = 27182819,
    CH_BS = 8,
    CH_TAB = 9,
    CH_LF = 10,
    CH_CR = 13,
    CH_SP = 32,
    CH_COMMA = 44,
    CH_HYPHEN = 45,
    CH_DOT = 46,
    CH_COLON = 58,
    CH_SEMI = 59,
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
    int64_t *buf;
    int64_t len;
    int64_t cap;
} ByteBuf;

typedef struct {
    int64_t in_bytes;
    int64_t in_lines;
    int64_t out_lines;
    int64_t soft_breaks;
    int64_t hard_breaks;
    int64_t out_bytes;
    int64_t max_col;
    int64_t verify_err;
    U64 h;
} FoldStats;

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

static void buf_push_lim(ByteBuf *b, int64_t ch, int64_t lim) {
    if (b->len < lim) {
        b->buf[b->len] = ch;
        b->len += 1;
    }
}

static int64_t punct_for(int64_t w) {
    int64_t r = w % 20;
    if (r == 5) {
        return CH_COMMA;
    }
    if (r == 11) {
        return CH_DOT;
    }
    if (r == 16) {
        return CH_SEMI;
    }
    if (r == 19) {
        return CH_COLON;
    }
    return 0;
}

static ByteBuf gen_prose_1mib(int64_t pass_idx) {
    int64_t body_lim = (int64_t)MIB_BYTES - 1;
    ByteBuf b = buf_new((int64_t)MIB_BYTES);
    int64_t s = lcg_next((SEED_BASE + pass_idx * SEED_STRIDE) & M31);
    int64_t line_idx = 0;

    while (b.len < body_lim) {
        if (line_idx > 0 && (line_idx % 17) == 0) {
            buf_push_lim(&b, CH_LF, body_lim);
            line_idx += 1;
            continue;
        }
        s = lcg_next(s);
        int64_t kind = (s >> 18) % 10;
        int64_t n_words = (kind == 0) ? (3 + ((s >> 10) % 6)) : (12 + ((s >> 10) % 28));

        for (int64_t w = 0; w < n_words && b.len < body_lim; ++w) {
            if (w > 0) {
                s = lcg_next(s);
                int64_t sep_r = (s >> 17) % 24;
                if (sep_r == 0) {
                    buf_push_lim(&b, CH_TAB, body_lim);
                } else if (sep_r == 1) {
                    buf_push_lim(&b, CH_SP, body_lim);
                    buf_push_lim(&b, CH_SP, body_lim);
                } else {
                    buf_push_lim(&b, CH_SP, body_lim);
                }
            }
            if (b.len >= body_lim) {
                break;
            }
            s = lcg_next(s);
            int64_t long_r = (s >> 19) % 83;
            int64_t wlen = (long_r == 0) ? (75 + ((s >> 8) % 21)) : (1 + ((s >> 8) % 11));
            s = lcg_next(s);
            int64_t do_bs = (w > 0 && wlen >= 5 && ((s >> 21) % 67) == 0) ? 1 : 0;
            int64_t do_cr = (w > 2 && wlen >= 4 && do_bs == 0 && ((s >> 14) % 131) == 0) ? 1 : 0;

            for (int64_t c = 0; c < wlen && b.len < body_lim; ++c) {
                s = lcg_next(s);
                int64_t ch = (c == 4 && wlen > 9 && (w % 5) == 0)
                                 ? CH_HYPHEN
                                 : (CH_A + ((s >> 11) % 26));
                buf_push_lim(&b, ch, body_lim);
                if (do_bs == 1 && c == 2 && b.len < body_lim) {
                    s = lcg_next(s);
                    buf_push_lim(&b, CH_BS, body_lim);
                    buf_push_lim(&b, CH_A + ((s >> 11) % 26), body_lim);
                } else if (do_cr == 1 && c == 1 && b.len < body_lim) {
                    buf_push_lim(&b, CH_CR, body_lim);
                }
            }
            int64_t p = punct_for(w);
            if (p != 0 && b.len < body_lim) {
                buf_push_lim(&b, p, body_lim);
            }
        }
        buf_push_lim(&b, CH_LF, body_lim);
        line_idx += 1;
    }
    buf_push_lim(&b, CH_LF, (int64_t)MIB_BYTES);
    return b;
}

static int64_t adjust_col(int64_t col, int64_t ch) {
    if (ch == CH_BS) {
        return col > 0 ? col - 1 : 0;
    }
    if (ch == CH_CR) {
        return 0;
    }
    if (ch == CH_TAB) {
        return ((col >> 3) + 1) << 3;
    }
    return col + 1;
}

static int64_t line_width(const int64_t *lbuf, int64_t start, int64_t end) {
    int64_t col = 0;
    for (int64_t i = start; i < end; ++i) {
        col = adjust_col(col, lbuf[i]);
    }
    return col;
}

static int64_t find_last_blank(const int64_t *lbuf, int64_t llen) {
    for (int64_t k = 0; k < llen; ++k) {
        int64_t idx = llen - 1 - k;
        int64_t ch = lbuf[idx];
        if (ch == CH_SP || ch == CH_TAB) {
            return idx;
        }
    }
    return -1;
}

static U64 hash_range(U64 h, const int64_t *src, int64_t start, int64_t end) {
    for (int64_t i = start; i < end; ++i) {
        h = fnv_byte(h, src[i]);
    }
    return h;
}

static void fold_pass(const ByteBuf *inp, FoldStats *st) {
    int64_t lbuf[LINE_BUF_CAP];
    memset(lbuf, 0, sizeof(lbuf));
    int64_t llen = 0;
    int64_t col = 0;
    int64_t in_lines = 0;
    int64_t out_lines = 0;
    int64_t soft_breaks = 0;
    int64_t hard_breaks = 0;
    int64_t out_bytes = 0;
    int64_t max_col = st->max_col;
    int64_t verify_err = 0;
    U64 h = st->h;

    for (int64_t i = 0; i < inp->len; ++i) {
        int64_t ch = inp->buf[i];
        if (ch == CH_LF) {
            in_lines += 1;
            h = hash_range(h, lbuf, 0, llen);
            h = fnv_byte(h, CH_LF);
            out_bytes += llen + 1;
            out_lines += 1;
            if (col > max_col) {
                max_col = col;
            }
            if (col > FOLD_WIDTH) {
                verify_err += 1;
            }
            llen = 0;
            col = 0;
        } else {
            while (llen > 0 && (adjust_col(col, ch) > FOLD_WIDTH || llen >= LINE_BUF_CAP - 4)) {
                int64_t sp = find_last_blank(lbuf, llen);
                if (sp >= 0) {
                    int64_t emit_end = sp + 1;
                    int64_t ew = line_width(lbuf, 0, emit_end);
                    if (ew > max_col) {
                        max_col = ew;
                    }
                    if (ew > FOLD_WIDTH) {
                        verify_err += 1;
                    }
                    h = hash_range(h, lbuf, 0, emit_end);
                    h = fnv_byte(h, CH_LF);
                    out_bytes += emit_end + 1;
                    out_lines += 1;
                    soft_breaks += 1;
                    int64_t rem = llen - emit_end;
                    for (int64_t k = 0; k < rem; ++k) {
                        lbuf[k] = lbuf[emit_end + k];
                    }
                    llen = rem;
                    col = line_width(lbuf, 0, llen);
                } else {
                    if (col > max_col) {
                        max_col = col;
                    }
                    if (col > FOLD_WIDTH) {
                        verify_err += 1;
                    }
                    h = hash_range(h, lbuf, 0, llen);
                    h = fnv_byte(h, CH_LF);
                    out_bytes += llen + 1;
                    out_lines += 1;
                    hard_breaks += 1;
                    llen = 0;
                    col = 0;
                }
            }
            lbuf[llen] = ch;
            llen += 1;
            col = adjust_col(col, ch);
        }
    }

    if (llen > 0) {
        if (col > max_col) {
            max_col = col;
        }
        if (col > FOLD_WIDTH) {
            verify_err += 1;
        }
        h = hash_range(h, lbuf, 0, llen);
        out_bytes += llen;
        out_lines += 1;
    }

    if (out_bytes != inp->len + soft_breaks + hard_breaks) {
        verify_err += 1;
    }
    if (out_lines != in_lines + soft_breaks + hard_breaks) {
        verify_err += 1;
    }

    st->in_bytes += inp->len;
    st->in_lines += in_lines;
    st->out_lines += out_lines;
    st->soft_breaks += soft_breaks;
    st->hard_breaks += hard_breaks;
    st->out_bytes += out_bytes;
    st->max_col = max_col;
    st->verify_err += verify_err;
    st->h = h;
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

    FoldStats st;
    memset(&st, 0, sizeof(st));
    st.h = fnv_init();

    for (int64_t p = 0; p < scale; ++p) {
        ByteBuf inp = gen_prose_1mib(p);
        fold_pass(&inp, &st);
        free(inp.buf);
    }

    U64 hf = st.h;
    hf = fnv_i64(hf, st.in_bytes);
    hf = fnv_i64(hf, st.in_lines);
    hf = fnv_i64(hf, st.out_lines);
    hf = fnv_i64(hf, st.soft_breaks);
    hf = fnv_i64(hf, st.hard_breaks);
    hf = fnv_i64(hf, st.out_bytes);

    int64_t ok = (st.verify_err == 0 && st.in_bytes == (int64_t)MIB_BYTES * scale &&
                  st.out_lines > st.in_lines && st.soft_breaks > 0 && st.hard_breaks > 0 &&
                  st.max_col <= FOLD_WIDTH)
                     ? 1
                     : 0;

    printf(
        "coreutils_fold_word_wrap scale=%" PRId64 " in_bytes=%" PRId64 " in_lines=%" PRId64
        " out_lines=%" PRId64 " soft_breaks=%" PRId64 " hard_breaks=%" PRId64
        " out_bytes=%" PRId64 " max_col=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        st.in_bytes,
        st.in_lines,
        st.out_lines,
        st.soft_breaks,
        st.hard_breaks,
        st.out_bytes,
        st.max_col,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
