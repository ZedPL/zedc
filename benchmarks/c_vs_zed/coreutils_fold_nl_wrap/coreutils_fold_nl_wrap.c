/*
 * Word-Boundary Line Folding (`fold -s -w 72`) + Section-Aware Line Numbering
 * (`nl -ba`) over Deterministic Paragraph Corpora (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_fold_nl_wrap.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_DOCS = 256,
    FOLD_WIDTH = 72,
    TAB_STOP = 8,
    NL_NUM_WIDTH = 6,
    LINE_BUF_CAP = 512,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 19384751,
    CH_BS = 8,
    CH_TAB = 9,
    CH_LF = 10,
    CH_CR = 13,
    CH_SP = 32,
    CH_COMMA = 44,
    CH_DOT = 46,
    CH_ZERO = 48,
    CH_COLON = 58,
    CH_BSLASH = 92,
    CH_A = 97,
    SEC_HEADER = 0,
    SEC_BODY = 1,
    SEC_FOOTER = 2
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
    ByteBuf out;
    int64_t folded_lines;
    int64_t soft_breaks;
    int64_t hard_breaks;
    int64_t max_col;
} FoldResult;

typedef struct {
    ByteBuf out;
    int64_t delim_lines;
    int64_t header_lines;
    int64_t body_lines;
    int64_t footer_lines;
    int64_t numbered_lines;
} NlResult;

typedef struct {
    int64_t in_bytes;
    int64_t folded_lines;
    int64_t soft_breaks;
    int64_t hard_breaks;
    int64_t delim_lines;
    int64_t header_lines;
    int64_t body_lines;
    int64_t footer_lines;
    int64_t numbered_lines;
    int64_t out_bytes;
    int64_t max_col;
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

static int64_t emit_line(ByteBuf *b, int64_t s0, int64_t n_words, int64_t allow_long) {
    int64_t s = s0;
    for (int64_t w = 0; w < n_words; ++w) {
        if (w > 0) {
            s = lcg_next(s);
            int64_t sep_r = (s >> 17) % 16;
            if (sep_r == 0) {
                buf_push(b, CH_TAB);
            } else if (sep_r == 1) {
                buf_push(b, CH_SP);
                buf_push(b, CH_SP);
            } else {
                buf_push(b, CH_SP);
            }
        }
        s = lcg_next(s);
        int64_t long_r = (s >> 20) % 47;
        int64_t wlen = 0;
        if (allow_long && long_r == 0) {
            wlen = 74 + ((s >> 8) % 20);
        } else {
            wlen = 1 + ((s >> 8) % 11);
        }
        s = lcg_next(s);
        int64_t do_bs = (allow_long && w > 0 && wlen >= 4 && ((s >> 22) % 31) == 0) ? 1 : 0;
        for (int64_t c = 0; c < wlen; ++c) {
            s = lcg_next(s);
            buf_push(b, CH_A + ((s >> 11) % 26));
            if (do_bs && c == 2) {
                s = lcg_next(s);
                buf_push(b, CH_BS);
                buf_push(b, CH_A + ((s >> 11) % 26));
            }
        }
        if ((w % 7) == 6) {
            buf_push(b, ((w % 14) == 6) ? CH_COMMA : CH_DOT);
        }
    }
    buf_push(b, CH_LF);
    return s;
}

static ByteBuf gen_doc(int64_t doc_idx) {
    ByteBuf b = buf_new(32768);
    int64_t s = lcg_next((SEED_BASE + doc_idx * SEED_STRIDE) & M31);
    int64_t n_sections = 3 + (doc_idx % 3);

    for (int64_t sec_i = 0; sec_i < n_sections; ++sec_i) {
        int64_t kind = (doc_idx + sec_i) % 4;
        if (kind == 0) {
            buf_emit_delim(&b, 3);
            s = lcg_next(s);
            int64_t n_words = 4 + ((s >> 10) % 9);
            s = emit_line(&b, s, n_words, 0);
        } else if (kind == 3) {
            buf_emit_delim(&b, 1);
            s = lcg_next(s);
            int64_t n_words = 3 + ((s >> 10) % 6);
            s = emit_line(&b, s, n_words, 0);
            buf_push(&b, CH_LF);
        } else {
            buf_emit_delim(&b, 2);
            s = lcg_next(s);
            int64_t n_paras = 2 + ((s >> 16) % 3);
            for (int64_t p = 0; p < n_paras; ++p) {
                if (p > 0) {
                    buf_push(&b, CH_LF);
                }
                s = lcg_next(s);
                int64_t n_lines = 2 + ((s >> 12) % 3);
                for (int64_t li = 0; li < n_lines; ++li) {
                    s = lcg_next(s);
                    int64_t n_words = 10 + ((s >> 10) % 22);
                    s = emit_line(&b, s, n_words, 1);
                }
            }
        }
    }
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

static int64_t line_width(const int64_t *buf, int64_t start, int64_t end) {
    int64_t col = 0;
    for (int64_t i = start; i < end; ++i) {
        col = adjust_col(col, buf[i]);
    }
    return col;
}

static FoldResult fold_s_w72(const ByteBuf *in) {
    FoldResult res;
    res.out = buf_new(in->len * 2 + 128);
    res.folded_lines = 0;
    res.soft_breaks = 0;
    res.hard_breaks = 0;
    res.max_col = 0;

    int64_t *lbuf = (int64_t *)calloc((size_t)LINE_BUF_CAP, sizeof(int64_t));
    int64_t llen = 0;
    int64_t col = 0;

    for (int64_t i = 0; i < in->len; ++i) {
        int64_t ch = in->buf[i];
        if (ch == CH_LF) {
            for (int64_t j = 0; j < llen; ++j) {
                buf_push(&res.out, lbuf[j]);
            }
            buf_push(&res.out, CH_LF);
            res.folded_lines += 1;
            if (col > res.max_col) {
                res.max_col = col;
            }
            llen = 0;
            col = 0;
        } else {
            while (llen > 0 && (adjust_col(col, ch) > FOLD_WIDTH || llen >= LINE_BUF_CAP - 4)) {
                int64_t sp = -1;
                for (int64_t j = llen - 1; j >= 0; --j) {
                    if (lbuf[j] == CH_SP || lbuf[j] == CH_TAB) {
                        sp = j;
                        break;
                    }
                }
                if (sp >= 0) {
                    int64_t emit_end = sp + 1;
                    int64_t w = line_width(lbuf, 0, emit_end);
                    if (w > res.max_col) {
                        res.max_col = w;
                    }
                    for (int64_t j = 0; j < emit_end; ++j) {
                        buf_push(&res.out, lbuf[j]);
                    }
                    buf_push(&res.out, CH_LF);
                    res.soft_breaks += 1;
                    res.folded_lines += 1;

                    int64_t rem = llen - emit_end;
                    for (int64_t j = 0; j < rem; ++j) {
                        lbuf[j] = lbuf[emit_end + j];
                    }
                    llen = rem;
                    col = line_width(lbuf, 0, llen);
                } else {
                    if (col > res.max_col) {
                        res.max_col = col;
                    }
                    for (int64_t j = 0; j < llen; ++j) {
                        buf_push(&res.out, lbuf[j]);
                    }
                    buf_push(&res.out, CH_LF);
                    res.hard_breaks += 1;
                    res.folded_lines += 1;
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
        for (int64_t j = 0; j < llen; ++j) {
            buf_push(&res.out, lbuf[j]);
        }
        res.folded_lines += 1;
        if (col > res.max_col) {
            res.max_col = col;
        }
    }

    free(lbuf);
    return res;
}

static int64_t is_delim_pairs(const int64_t *buf, int64_t start, int64_t end, int64_t pairs) {
    if (end - start != pairs * 2) {
        return 0;
    }
    for (int64_t i = 0; i < pairs; ++i) {
        if (buf[start + i * 2] != CH_BSLASH || buf[start + i * 2 + 1] != CH_COLON) {
            return 0;
        }
    }
    return 1;
}

static void push_line_number(ByteBuf *out, int64_t num) {
    int64_t digits[16];
    int64_t nd = 0;
    int64_t x = num;
    if (x == 0) {
        digits[0] = 0;
        nd = 1;
    } else {
        while (x > 0 && nd < 16) {
            digits[nd] = x % 10;
            nd += 1;
            x /= 10;
        }
    }
    int64_t pad = NL_NUM_WIDTH - nd;
    for (int64_t i = 0; i < pad; ++i) {
        buf_push(out, CH_SP);
    }
    for (int64_t i = nd - 1; i >= 0; --i) {
        buf_push(out, CH_ZERO + digits[i]);
    }
    buf_push(out, CH_TAB);
}

static NlResult nl_ba_sections(const ByteBuf *folded, int64_t folded_lines) {
    NlResult res;
    res.out = buf_new(folded->len + folded_lines * 16 + 128);
    res.delim_lines = 0;
    res.header_lines = 0;
    res.body_lines = 0;
    res.footer_lines = 0;
    res.numbered_lines = 0;

    int64_t sec = SEC_BODY;
    int64_t line_no = 1;
    int64_t pos = 0;

    while (pos < folded->len) {
        int64_t end = pos;
        while (end < folded->len && folded->buf[end] != CH_LF) {
            end += 1;
        }
        int64_t has_lf = (end < folded->len) ? 1 : 0;

        if (is_delim_pairs(folded->buf, pos, end, 3)) {
            sec = SEC_HEADER;
            line_no = 1;
            res.delim_lines += 1;
            buf_push(&res.out, CH_LF);
        } else if (is_delim_pairs(folded->buf, pos, end, 2)) {
            sec = SEC_BODY;
            line_no = 1;
            res.delim_lines += 1;
            buf_push(&res.out, CH_LF);
        } else if (is_delim_pairs(folded->buf, pos, end, 1)) {
            sec = SEC_FOOTER;
            line_no = 1;
            res.delim_lines += 1;
            buf_push(&res.out, CH_LF);
        } else {
            if (sec == SEC_HEADER) {
                res.header_lines += 1;
            } else if (sec == SEC_BODY) {
                res.body_lines += 1;
            } else {
                res.footer_lines += 1;
            }
            if (sec == SEC_BODY) {
                push_line_number(&res.out, line_no);
                line_no += 1;
                res.numbered_lines += 1;
            } else {
                for (int64_t p = 0; p < NL_NUM_WIDTH + 1; ++p) {
                    buf_push(&res.out, CH_SP);
                }
            }
            for (int64_t j = pos; j < end; ++j) {
                buf_push(&res.out, folded->buf[j]);
            }
            if (has_lf) {
                buf_push(&res.out, CH_LF);
            }
        }
        pos = has_lf ? end + 1 : end;
    }

    return res;
}

static int64_t verify_fold_invariants(const ByteBuf *in, const ByteBuf *folded) {
    int64_t err = 0;
    int64_t i = 0;
    int64_t j = 0;
    while (i < in->len || j < folded->len) {
        while (i < in->len && in->buf[i] == CH_LF) {
            i += 1;
        }
        while (j < folded->len && folded->buf[j] == CH_LF) {
            j += 1;
        }
        if (i < in->len && j < folded->len) {
            if (in->buf[i] != folded->buf[j]) {
                err += 1;
            }
            i += 1;
            j += 1;
        } else if (i < in->len || j < folded->len) {
            err += 1;
            break;
        }
    }

    int64_t col = 0;
    for (int64_t k = 0; k < folded->len; ++k) {
        int64_t ch = folded->buf[k];
        if (ch == CH_LF) {
            if (col > FOLD_WIDTH) {
                err += 1;
            }
            col = 0;
        } else {
            col = adjust_col(col, ch);
        }
    }
    if (col > FOLD_WIDTH) {
        err += 1;
    }
    return err;
}

static void process_doc(int64_t doc_idx, BenchSummary *sum) {
    ByteBuf in = gen_doc(doc_idx);
    FoldResult fr = fold_s_w72(&in);
    NlResult nr = nl_ba_sections(&fr.out, fr.folded_lines);

    int64_t err = verify_fold_invariants(&in, &fr.out);
    if (nr.delim_lines + nr.header_lines + nr.body_lines + nr.footer_lines != fr.folded_lines) {
        err += 1;
    }
    if (nr.numbered_lines != nr.body_lines) {
        err += 1;
    }

    U64 h = sum->h;
    for (int64_t i = 0; i < nr.out.len; ++i) {
        h = fnv_byte(h, nr.out.buf[i]);
    }
    h = fnv_i64(h, fr.folded_lines);
    h = fnv_i64(h, fr.soft_breaks);
    h = fnv_i64(h, fr.hard_breaks);
    h = fnv_i64(h, nr.numbered_lines);

    sum->in_bytes += in.len;
    sum->folded_lines += fr.folded_lines;
    sum->soft_breaks += fr.soft_breaks;
    sum->hard_breaks += fr.hard_breaks;
    sum->delim_lines += nr.delim_lines;
    sum->header_lines += nr.header_lines;
    sum->body_lines += nr.body_lines;
    sum->footer_lines += nr.footer_lines;
    sum->numbered_lines += nr.numbered_lines;
    sum->out_bytes += nr.out.len;
    if (fr.max_col > sum->max_col) {
        sum->max_col = fr.max_col;
    }
    sum->verify_err += err;
    sum->h = h;

    free(in.buf);
    free(fr.out.buf);
    free(nr.out.buf);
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
    int64_t total_docs = (int64_t)BASE_DOCS * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t i = 0; i < total_docs; ++i) {
        process_doc(i, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_docs);
    hf = fnv_i64(hf, sum.in_bytes);
    hf = fnv_i64(hf, sum.folded_lines);
    hf = fnv_i64(hf, sum.soft_breaks);
    hf = fnv_i64(hf, sum.hard_breaks);
    hf = fnv_i64(hf, sum.numbered_lines);
    hf = fnv_i64(hf, sum.out_bytes);

    int64_t ok = (sum.verify_err == 0 && sum.folded_lines > 0 && sum.soft_breaks > 0 &&
                  sum.hard_breaks > 0 && sum.numbered_lines > 0 && sum.max_col <= FOLD_WIDTH)
                     ? 1
                     : 0;

    printf(
        "coreutils_fold_nl_wrap scale=%" PRId64 " docs=%" PRId64
        " in_bytes=%" PRId64 " folded_lines=%" PRId64
        " soft_breaks=%" PRId64 " hard_breaks=%" PRId64
        " delims=%" PRId64 " header=%" PRId64 " body=%" PRId64 " footer=%" PRId64
        " numbered=%" PRId64 " out_bytes=%" PRId64 " max_col=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_docs,
        sum.in_bytes,
        sum.folded_lines,
        sum.soft_breaks,
        sum.hard_breaks,
        sum.delim_lines,
        sum.header_lines,
        sum.body_lines,
        sum.footer_lines,
        sum.numbered_lines,
        sum.out_bytes,
        sum.max_col,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
