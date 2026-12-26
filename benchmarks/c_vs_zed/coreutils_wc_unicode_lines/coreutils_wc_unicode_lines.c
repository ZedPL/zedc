/*
 * UTF-8 Byte/Char/Word/Line Counter (`wc -l -w -m -c`) over a Deterministic
 * 2 MiB Synthetic Multi-Byte UTF-8 Corpus with CJK, Accented Latin, and
 * ASCII Runs (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_wc_unicode_lines.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_CHUNKS = 32,
    CHUNK_BYTES = 65536,
    SCAN_PASSES = 8,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 271828183,
    SEED_STRIDE = 31415926,
    BYTE_MASK = 255,
    CONT_MASK = 192,
    CONT_TAG = 128,
    ASCII_LIMIT = 128,
    BYTE_TAB = 9,
    BYTE_NL = 10,
    BYTE_CR = 13,
    BYTE_SPACE = 32,
    BYTE_NBSP_B0 = 194,
    BYTE_NBSP_B1 = 160,
    BYTE_CJK_SP_B0 = 227,
    BYTE_CJK_SP_B1 = 128,
    BYTE_CJK_SP_B2 = 128,
    CP_NBSP = 160,
    CP_EN_QUAD = 8192,
    CP_HAIR_SP = 8202,
    CP_LINE_SEP = 8232,
    CP_PARA_SEP = 8233,
    CP_IDEO_SP = 12288,
    MIN_LINE_BYTES = 40,
    LINE_SPAN_MASK = 63,
    MIN_RUN_STEPS = 5,
    RUN_STEP_MASK = 15
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;
static const uint64_t FNV_PRIME_LO = 435ULL;
static const uint64_t MASK_24 = 16777215ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t lines;
    int64_t words;
    int64_t chars;
    int64_t bytes;
    int64_t ascii_chars;
    int64_t mb2_chars;
    int64_t mb3_chars;
    int64_t mb4_chars;
    int64_t invalid_bytes;
    int64_t in_word;
    int64_t cur_line_chars;
    int64_t max_line_chars;
    int64_t cp_mix;
    U64 h;
} WcState;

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
    U64 c = h;
    for (int k = 0; k < 8; k++) {
        uint64_t b = (uv >> (k * 8)) & (uint64_t)BYTE_MASK;
        uint64_t x = c.lo ^ b;
        uint64_t prod = x * FNV_PRIME_LO;
        uint64_t nh = (c.hi * FNV_PRIME_LO + (prod >> 32) + (x & MASK_24) * 256ULL) & M32;
        c.hi = nh;
        c.lo = prod & M32;
    }
    return c;
}

static int64_t ascii_word_byte(int64_t r) {
    int64_t sel = r & 63;
    if (sel < 26) {
        return 97 + sel;
    }
    if (sel < 52) {
        return 65 + (sel - 26);
    }
    if (sel < 62) {
        return 48 + (sel - 52);
    }
    return sel == 62 ? 45 : 95;
}

static int64_t emit_token(int64_t *buf, int64_t pos, int64_t rem, int64_t mode, int64_t r) {
    int64_t sp = r & 15;
    if (mode == 0) {
        int64_t b = (sp == 0) ? BYTE_TAB : ((sp <= 2) ? BYTE_SPACE : ascii_word_byte(r >> 4));
        buf[pos] = b;
        return 1;
    }
    if (mode == 1 && rem >= 2) {
        if (sp == 0) {
            buf[pos] = BYTE_NBSP_B0;
            buf[pos + 1] = BYTE_NBSP_B1;
            return 2;
        }
        if (sp == 1) {
            buf[pos] = BYTE_SPACE;
            return 1;
        }
        buf[pos] = ((r >> 4) & 1) == 0 ? 195 : 196;
        buf[pos + 1] = 128 + ((r >> 5) & 63);
        return 2;
    }
    if (mode == 2 && rem >= 3) {
        if (sp == 0) {
            buf[pos] = BYTE_CJK_SP_B0;
            buf[pos + 1] = BYTE_CJK_SP_B1;
            buf[pos + 2] = BYTE_CJK_SP_B2;
            return 3;
        }
        if (sp == 1) {
            buf[pos] = BYTE_SPACE;
            return 1;
        }
        buf[pos] = 229 + ((r >> 4) & 3);
        buf[pos + 1] = 128 + ((r >> 6) & 63);
        buf[pos + 2] = 128 + ((r >> 12) & 63);
        return 3;
    }
    if (mode == 3 && rem >= 4) {
        if (sp <= 2) {
            buf[pos] = BYTE_SPACE;
            return 1;
        }
        buf[pos] = 240;
        buf[pos + 1] = 159;
        buf[pos + 2] = 152;
        buf[pos + 3] = 128 + ((r >> 4) & 63);
        return 4;
    }
    buf[pos] = ascii_word_byte(r >> 4);
    return 1;
}

static void gen_chunk(int64_t *buf, int64_t chunk_idx) {
    int64_t rng = lcg_next((int64_t)SEED_BASE + chunk_idx * (int64_t)SEED_STRIDE);
    int64_t pos = 0;
    int64_t lb = 0;
    int64_t lt = MIN_LINE_BYTES + (rng & LINE_SPAN_MASK);
    rng = lcg_next(rng);
    int64_t mode = rng & 3;
    int64_t rl = MIN_RUN_STEPS + ((rng >> 4) & RUN_STEP_MASK);
    while (pos < CHUNK_BYTES) {
        int64_t rem = CHUNK_BYTES - pos;
        rng = lcg_next(rng);
        int64_t r = rng >> 4;
        if (rem == 1 || lb >= lt) {
            buf[pos] = BYTE_NL;
            pos += 1;
            lb = 0;
            lt = MIN_LINE_BYTES + (r & LINE_SPAN_MASK);
        } else {
            int64_t nr = rl - 1;
            if (nr <= 0) {
                mode = (r >> 12) & 3;
                rl = MIN_RUN_STEPS + ((r >> 14) & RUN_STEP_MASK);
            } else {
                rl = nr;
            }
            int64_t wrote = emit_token(buf, pos, rem, mode, r);
            pos += wrote;
            lb += wrote;
        }
    }
}

static int64_t is_unicode_ws(int64_t cp) {
    if (cp == BYTE_SPACE || (cp >= BYTE_TAB && cp <= BYTE_CR)) {
        return 1;
    }
    if (cp == CP_NBSP || cp == CP_IDEO_SP) {
        return 1;
    }
    return ((cp >= CP_EN_QUAD && cp <= CP_HAIR_SP) || cp == CP_LINE_SEP || cp == CP_PARA_SEP)
        ? 1 : 0;
}

static int64_t valid_utf8_3(int64_t b0, int64_t b1, int64_t b2) {
    return ((b1 & CONT_MASK) == CONT_TAG && (b2 & CONT_MASK) == CONT_TAG)
        && !(b0 == 224 && b1 < 160)
        && !(b0 == 237 && b1 >= 160);
}

static int64_t valid_utf8_4(int64_t b0, int64_t b1, int64_t b2, int64_t b3) {
    return ((b1 & CONT_MASK) == CONT_TAG && (b2 & CONT_MASK) == CONT_TAG
            && (b3 & CONT_MASK) == CONT_TAG)
        && !(b0 == 240 && b1 < 144)
        && !(b0 == 244 && b1 >= 144);
}

static WcState scan_chunk(const int64_t *buf, int64_t n, WcState st) {
    int64_t i = 0, lines = 0, words = 0, chars = 0;
    int64_t ascii = 0, mb2 = 0, mb3 = 0, mb4 = 0, inv = 0;
    int64_t iw = st.in_word, cl = st.cur_line_chars, ml = st.max_line_chars, mix = st.cp_mix;

    while (i < n) {
        int64_t b0 = buf[i];
        if (b0 < ASCII_LIMIT) {
            int64_t is_nl = (b0 == BYTE_NL) ? 1 : 0;
            int64_t is_ws = (b0 == BYTE_SPACE || (b0 >= BYTE_TAB && b0 <= BYTE_CR)) ? 1 : 0;
            if (is_nl) {
                lines += 1;
                if (cl > ml) {
                    ml = cl;
                }
                cl = 0;
            } else {
                cl += 1;
            }
            if (is_ws) {
                iw = 0;
            } else if (iw == 0) {
                words += 1;
                iw = 1;
            }
            chars += 1;
            ascii += 1;
            mix = (mix * 31 + b0 + 1) & M31;
            i += 1;
        } else if (b0 >= 194 && b0 <= 223 && i + 1 < n && (buf[i + 1] & CONT_MASK) == CONT_TAG) {
            int64_t cp = ((b0 & 31) << 6) | (buf[i + 1] & 63);
            if (is_unicode_ws(cp)) {
                iw = 0;
            } else if (iw == 0) {
                words += 1;
                iw = 1;
            }
            cl += 1;
            chars += 1;
            mb2 += 1;
            mix = (mix * 31 + cp + 1) & M31;
            i += 2;
        } else if (b0 >= 224 && b0 <= 239 && i + 2 < n
            && valid_utf8_3(b0, buf[i + 1], buf[i + 2])) {
            int64_t cp = ((b0 & 15) << 12) | ((buf[i + 1] & 63) << 6) | (buf[i + 2] & 63);
            if (is_unicode_ws(cp)) {
                iw = 0;
            } else if (iw == 0) {
                words += 1;
                iw = 1;
            }
            cl += 1;
            chars += 1;
            mb3 += 1;
            mix = (mix * 31 + cp + 1) & M31;
            i += 3;
        } else if (b0 >= 240 && b0 <= 244 && i + 3 < n
            && valid_utf8_4(b0, buf[i + 1], buf[i + 2], buf[i + 3])) {
            int64_t cp = ((b0 & 7) << 18) | ((buf[i + 1] & 63) << 12)
                | ((buf[i + 2] & 63) << 6) | (buf[i + 3] & 63);
            if (iw == 0) {
                words += 1;
                iw = 1;
            }
            cl += 1;
            chars += 1;
            mb4 += 1;
            mix = (mix * 31 + cp + 1) & M31;
            i += 4;
        } else {
            inv += 1;
            iw = 0;
            i += 1;
        }
    }

    st.lines += lines;
    st.words += words;
    st.chars += chars;
    st.bytes += n;
    st.ascii_chars += ascii;
    st.mb2_chars += mb2;
    st.mb3_chars += mb3;
    st.mb4_chars += mb4;
    st.invalid_bytes += inv;
    st.in_word = iw;
    st.cur_line_chars = cl;
    st.max_line_chars = ml;
    st.cp_mix = mix;
    st.h = fnv_i64(fnv_i64(fnv_i64(fnv_i64(st.h, lines), words), chars), mix);
    return st;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)d;
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        const char *a = argv[i];
        if (a[0] == '-' && a[1] == '-' && a[2] == 's' && a[3] == 'c'
            && a[4] == 'a' && a[5] == 'l' && a[6] == 'e' && a[7] == '\0') {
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

static WcState run_pass(int64_t *buf, int64_t total_chunks, U64 seed_h) {
    WcState st = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, seed_h};
    for (int64_t c = 0; c < total_chunks; c++) {
        gen_chunk(buf, c);
        st = scan_chunk(buf, CHUNK_BYTES, st);
    }
    return st;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_chunks = (int64_t)BASE_CHUNKS * scale;
    int64_t *buf = (int64_t *)calloc((size_t)CHUNK_BYTES, sizeof(int64_t));
    if (buf == NULL) {
        return 1;
    }
    WcState first = run_pass(buf, total_chunks, fnv_init());
    U64 acc_h = first.h;
    int stable = 1;
    for (int64_t p = 1; p < SCAN_PASSES; p++) {
        WcState cur = run_pass(buf, total_chunks, acc_h);
        if (cur.lines != first.lines || cur.words != first.words
            || cur.chars != first.chars || cur.bytes != first.bytes) {
            stable = 0;
        }
        acc_h = cur.h;
    }
    free(buf);

    int64_t max_line = (first.cur_line_chars > first.max_line_chars)
        ? first.cur_line_chars : first.max_line_chars;
    U64 h1 = fnv_i64(fnv_i64(fnv_i64(fnv_i64(acc_h, total_chunks), first.lines), first.words),
        first.chars);
    U64 h2 = fnv_i64(fnv_i64(fnv_i64(h1, first.bytes), first.ascii_chars), first.mb2_chars);
    U64 hf = fnv_i64(fnv_i64(fnv_i64(h2, first.mb3_chars), first.mb4_chars), max_line);

    int64_t byte_check = first.ascii_chars + first.mb2_chars * 2 + first.mb3_chars * 3
        + first.mb4_chars * 4 + first.invalid_bytes;
    int ok = stable && (first.invalid_bytes == 0) && (byte_check == first.bytes)
        && (first.bytes == total_chunks * (int64_t)CHUNK_BYTES)
        && (first.chars == first.ascii_chars + first.mb2_chars + first.mb3_chars + first.mb4_chars)
        && (first.lines > 0) && (first.words > 0);
    uint64_t hash64 = (hf.hi << 32) | hf.lo;
    printf(
        "coreutils_wc_unicode_lines scale=%" PRId64 " chunks=%" PRId64 " passes=%d"
        " lines=%" PRId64 " words=%" PRId64 " chars=%" PRId64 " bytes=%" PRId64
        " ascii=%" PRId64 " mb2=%" PRId64 " mb3=%" PRId64 " mb4=%" PRId64
        " max_line=%" PRId64 " invalid=%" PRId64 " ok=%d checksum=%016" PRIx64 "\n",
        scale, total_chunks, SCAN_PASSES, first.lines, first.words, first.chars, first.bytes,
        first.ascii_chars, first.mb2_chars, first.mb3_chars, first.mb4_chars,
        max_line, first.invalid_bytes, ok ? 1 : 0, hash64);
    return ok ? 0 : 1;
}
