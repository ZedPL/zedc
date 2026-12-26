/*
 * Fast Streaming `wc -lwc` + Full UTF-8 Codepoint & Line-Width Counter
 * over a Deterministic Multi-Megabyte Synthetic ASCII+UTF-8 Corpus (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_wc_fast.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_CHUNKS = 64,
    CHUNK_BYTES = 65536,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 192837465,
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
    int64_t bytes;
    int64_t lines;
    int64_t words;
    int64_t chars;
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

static int64_t ascii_word_byte(int64_t v) {
    int64_t k = v % 68;
    if (k < 26) {
        return 97 + k;
    }
    if (k < 52) {
        return 65 + (k - 26);
    }
    if (k < 62) {
        return 48 + (k - 52);
    }
    if (k == 62) {
        return 45;
    }
    if (k == 63) {
        return 95;
    }
    if (k == 64) {
        return 46;
    }
    if (k == 65) {
        return 44;
    }
    if (k == 66) {
        return 58;
    }
    return 47;
}

static void gen_chunk(int64_t *buf, int64_t chunk_idx) {
    int64_t s = lcg_next((SEED_BASE + chunk_idx * SEED_STRIDE) & M31);
    int64_t pos = 0;
    int64_t col = 0;

    while (pos < CHUNK_BYTES) {
        int64_t rem = CHUNK_BYTES - pos;
        s = lcg_next(s);
        int64_t r = (s >> 8) & 1023;
        int64_t v = (s >> 18) & 4095;

        if (col >= 72 && (r & 7) == 0) {
            if (rem >= 2 && (v & 3) == 0) {
                buf[pos] = 13;
                buf[pos + 1] = 10;
                pos += 2;
            } else {
                buf[pos] = 10;
                pos += 1;
            }
            col = 0;
        } else if (r < 680) {
            buf[pos] = ascii_word_byte(v);
            pos += 1;
            col += 1;
        } else if (r < 830) {
            int64_t k = v & 15;
            if (k == 0) {
                buf[pos] = 10;
                pos += 1;
                col = 0;
            } else if (k == 1) {
                buf[pos] = 9;
                pos += 1;
                col += 4;
            } else if (k == 2 && rem >= 2) {
                buf[pos] = 13;
                buf[pos + 1] = 10;
                pos += 2;
                col = 0;
            } else {
                buf[pos] = 32;
                pos += 1;
                col += 1;
            }
        } else if (r < 920 && rem >= 2) {
            int64_t k = v & 255;
            int64_t cp = 0;
            if (k < 8) {
                cp = 160;
            } else if (k < 100) {
                cp = 192 + (k % 64);
            } else if (k < 180) {
                cp = 913 + (k % 56);
            } else {
                cp = 1040 + (k % 64);
            }
            buf[pos] = 192 | (cp >> 6);
            buf[pos + 1] = 128 | (cp & 63);
            pos += 2;
            col += 1;
        } else if (r < 980 && rem >= 3) {
            int64_t k = v & 1023;
            int64_t cp = 0;
            if (k < 24) {
                cp = 12288;
            } else if (k < 300) {
                cp = 12353 + (k % 86);
            } else {
                cp = 19968 + (v % 4096);
            }
            buf[pos] = 224 | (cp >> 12);
            buf[pos + 1] = 128 | ((cp >> 6) & 63);
            buf[pos + 2] = 128 | (cp & 63);
            pos += 3;
            col += 1;
        } else if (rem >= 4) {
            int64_t cp = 127744 + (v % 848);
            buf[pos] = 240 | (cp >> 18);
            buf[pos + 1] = 128 | ((cp >> 12) & 63);
            buf[pos + 2] = 128 | ((cp >> 6) & 63);
            buf[pos + 3] = 128 | (cp & 63);
            pos += 4;
            col += 1;
        } else {
            buf[pos] = 10;
            pos += 1;
            col = 0;
        }
    }
}

static void scan_chunk(const int64_t *buf, int64_t n, WcState *st) {
    int64_t lines = 0;
    int64_t words = 0;
    int64_t chars = 0;
    int64_t ascii = 0;
    int64_t mb2 = 0;
    int64_t mb3 = 0;
    int64_t mb4 = 0;
    int64_t inv = 0;
    int64_t in_word = st->in_word;
    int64_t cur_line = st->cur_line_chars;
    int64_t max_line = st->max_line_chars;
    int64_t mix = st->cp_mix;

    int64_t i = 0;
    while (i < n) {
        int64_t b0 = buf[i];
        if (b0 < 128) {
            chars += 1;
            ascii += 1;
            mix = (mix * 31 + b0) & M31;
            if (b0 == 10) {
                lines += 1;
                if (cur_line > max_line) {
                    max_line = cur_line;
                }
                cur_line = 0;
                in_word = 0;
            } else {
                cur_line += 1;
                if (b0 == 32 || (b0 >= 9 && b0 <= 13)) {
                    in_word = 0;
                } else if (in_word == 0) {
                    words += 1;
                    in_word = 1;
                }
            }
            i += 1;
        } else if ((b0 & 224) == 192 && i + 1 < n) {
            int64_t b1 = buf[i + 1];
            if ((b1 & 192) == 128) {
                int64_t cp = ((b0 & 31) << 6) | (b1 & 63);
                if (cp >= 128) {
                    chars += 1;
                    mb2 += 1;
                    cur_line += 1;
                    mix = (mix * 31 + cp) & M31;
                    if (cp == 160) {
                        in_word = 0;
                    } else if (in_word == 0) {
                        words += 1;
                        in_word = 1;
                    }
                    i += 2;
                } else {
                    inv += 1;
                    in_word = 0;
                    i += 1;
                }
            } else {
                inv += 1;
                in_word = 0;
                i += 1;
            }
        } else if ((b0 & 240) == 224 && i + 2 < n) {
            int64_t b1 = buf[i + 1];
            int64_t b2 = buf[i + 2];
            if ((b1 & 192) == 128 && (b2 & 192) == 128) {
                int64_t cp = ((b0 & 15) << 12) | ((b1 & 63) << 6) | (b2 & 63);
                if (cp >= 2048 && (cp < 55296 || cp > 57343)) {
                    chars += 1;
                    mb3 += 1;
                    cur_line += 1;
                    mix = (mix * 31 + cp) & M31;
                    if (cp == 12288) {
                        in_word = 0;
                    } else if (in_word == 0) {
                        words += 1;
                        in_word = 1;
                    }
                    i += 3;
                } else {
                    inv += 1;
                    in_word = 0;
                    i += 1;
                }
            } else {
                inv += 1;
                in_word = 0;
                i += 1;
            }
        } else if ((b0 & 248) == 240 && i + 3 < n) {
            int64_t b1 = buf[i + 1];
            int64_t b2 = buf[i + 2];
            int64_t b3 = buf[i + 3];
            if ((b1 & 192) == 128 && (b2 & 192) == 128 && (b3 & 192) == 128) {
                int64_t cp =
                    ((b0 & 7) << 18) | ((b1 & 63) << 12) | ((b2 & 63) << 6) | (b3 & 63);
                if (cp >= 65536 && cp <= 1114111) {
                    chars += 1;
                    mb4 += 1;
                    cur_line += 1;
                    mix = (mix * 31 + cp) & M31;
                    if (in_word == 0) {
                        words += 1;
                        in_word = 1;
                    }
                    i += 4;
                } else {
                    inv += 1;
                    in_word = 0;
                    i += 1;
                }
            } else {
                inv += 1;
                in_word = 0;
                i += 1;
            }
        } else {
            inv += 1;
            in_word = 0;
            i += 1;
        }
    }

    st->bytes += n;
    st->lines += lines;
    st->words += words;
    st->chars += chars;
    st->ascii_chars += ascii;
    st->mb2_chars += mb2;
    st->mb3_chars += mb3;
    st->mb4_chars += mb4;
    st->invalid_bytes += inv;
    st->in_word = in_word;
    st->cur_line_chars = cur_line;
    st->max_line_chars = max_line;
    st->cp_mix = mix;

    U64 h = st->h;
    h = fnv_i64(h, lines);
    h = fnv_i64(h, words);
    h = fnv_i64(h, chars);
    h = fnv_i64(h, mix);
    st->h = h;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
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
    int64_t total_chunks = (int64_t)BASE_CHUNKS * scale;

    int64_t *buf = (int64_t *)calloc((size_t)CHUNK_BYTES, sizeof(int64_t));
    if (buf == NULL) {
        return 2;
    }

    WcState st;
    memset(&st, 0, sizeof(st));
    st.h = fnv_init();

    for (int64_t c = 0; c < total_chunks; ++c) {
        gen_chunk(buf, c);
        scan_chunk(buf, CHUNK_BYTES, &st);
    }

    if (st.cur_line_chars > st.max_line_chars) {
        st.max_line_chars = st.cur_line_chars;
    }

    U64 hf = st.h;
    hf = fnv_i64(hf, total_chunks);
    hf = fnv_i64(hf, st.bytes);
    hf = fnv_i64(hf, st.lines);
    hf = fnv_i64(hf, st.words);
    hf = fnv_i64(hf, st.chars);
    hf = fnv_i64(hf, st.ascii_chars);
    hf = fnv_i64(hf, st.mb2_chars);
    hf = fnv_i64(hf, st.mb3_chars);
    hf = fnv_i64(hf, st.mb4_chars);
    hf = fnv_i64(hf, st.max_line_chars);

    int64_t byte_check =
        st.ascii_chars + st.mb2_chars * 2 + st.mb3_chars * 3 + st.mb4_chars * 4 + st.invalid_bytes;
    int64_t ok = (st.invalid_bytes == 0 && byte_check == st.bytes &&
                  st.chars == st.ascii_chars + st.mb2_chars + st.mb3_chars + st.mb4_chars &&
                  st.lines > 0 && st.words > 0)
                     ? 1
                     : 0;

    printf(
        "coreutils_wc_fast scale=%" PRId64 " chunks=%" PRId64 " bytes=%" PRId64
        " lines=%" PRId64 " words=%" PRId64 " chars=%" PRId64 " ascii=%" PRId64
        " mb2=%" PRId64 " mb3=%" PRId64 " mb4=%" PRId64 " max_line=%" PRId64
        " invalid=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_chunks,
        st.bytes,
        st.lines,
        st.words,
        st.chars,
        st.ascii_chars,
        st.mb2_chars,
        st.mb3_chars,
        st.mb4_chars,
        st.max_line_chars,
        st.invalid_bytes,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(buf);
    return ok ? 0 : 1;
}
