/*
 * POSIX `od -tx4 -to2 -An` Binary Dump Formatter over 512 KiB Deterministic
 * Byte Buffer with Duplicate-Row `*` Suppression & Round-Trip Verifier (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_od_octal_hex_dump.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_BUF_BYTES = 524288,
    ROW_BYTES = 16,
    LINE_CAP = 64,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_INIT = 135792468,
    MAX_SCALE = 1000000,
    CH_NL = 10,
    CH_SPACE = 32,
    CH_STAR = 42,
    CH_ZERO = 48,
    CH_NINE = 57,
    CH_SEVEN = 55,
    CH_LOWER_A = 97,
    CH_LOWER_F = 102,
    HEX_ALPHA_OFF = 87,
    ZONE_COUNT = 8,
    ZONE_STRIDE = 4
};

static const uint64_t FNV_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV_PRIME = 1099511628211ULL;

typedef struct {
    uint64_t h;
    int64_t has_prev;
    int64_t prev_off;
    int64_t prev_len;
    int64_t in_star;
    int64_t out_bytes;
    int64_t lines;
    int64_t hex_lines;
    int64_t oct_lines;
    int64_t stars;
    int64_t suppressed;
    int64_t verify_err;
} DumpState;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static uint64_t fnv_byte(uint64_t h, int64_t byte) {
    return (h ^ (uint64_t)(byte & 255)) * FNV_PRIME;
}

static uint64_t fnv_buf(uint64_t h, const uint8_t *buf, int64_t len) {
    for (int64_t i = 0; i < len; ++i) {
        h = fnv_byte(h, (int64_t)buf[i]);
    }
    return h;
}

static uint8_t hex_digit(int64_t d) {
    return (uint8_t)(d < 10 ? CH_ZERO + d : HEX_ALPHA_OFF + d);
}

static uint8_t oct_digit(int64_t d) {
    return (uint8_t)(CH_ZERO + (d & 7));
}

static int64_t hex_val(uint8_t ch) {
    if (ch >= CH_ZERO && ch <= CH_NINE) {
        return (int64_t)(ch - CH_ZERO);
    }
    if (ch >= CH_LOWER_A && ch <= CH_LOWER_F) {
        return (int64_t)(ch - HEX_ALPHA_OFF);
    }
    return -1;
}

static int64_t oct_val(uint8_t ch) {
    if (ch >= CH_ZERO && ch <= CH_SEVEN) {
        return (int64_t)(ch - CH_ZERO);
    }
    return -1;
}

static int64_t boundary_byte(int64_t pick) {
    if (pick == 0) return 0;
    if (pick == 1) return 1;
    if (pick == 2) return 127;
    if (pick == 3) return 128;
    if (pick == 4) return 254;
    return 255;
}

static int64_t fill_row(uint8_t *buf, int64_t row, int64_t s0) {
    int64_t base = row * ROW_BYTES;
    int64_t grp = row / ZONE_STRIDE;
    int64_t zone = grp % ZONE_COUNT;
    int64_t s = s0;

    if (zone == 0) {
        for (int64_t j = 0; j < ROW_BYTES; ++j) {
            buf[base + j] = 0;
        }
    } else if (zone == 1) {
        for (int64_t j = 0; j < ROW_BYTES; ++j) {
            buf[base + j] = 255;
        }
    } else if (zone == 2) {
        for (int64_t j = 0; j < ROW_BYTES; ++j) {
            buf[base + j] = (uint8_t)((j * 17 + grp * 5) & 255);
        }
    } else if (zone == 3) {
        for (int64_t j = 0; j < ROW_BYTES; ++j) {
            buf[base + j] = (uint8_t)((row * 13 + j * 29 + 7) & 255);
        }
    } else if (zone == 4) {
        int64_t odd = row & 1;
        for (int64_t j = 0; j < ROW_BYTES; ++j) {
            int64_t pat = ((j + odd) & 1) == 0 ? 170 : 85;
            buf[base + j] = (uint8_t)pat;
        }
    } else if (zone == 5) {
        int64_t pair_id = row / 2;
        for (int64_t j = 0; j < ROW_BYTES; ++j) {
            buf[base + j] = (uint8_t)((pair_id * 37 + j * 11) & 255);
        }
    } else if (zone == 6) {
        for (int64_t j = 0; j < ROW_BYTES; ++j) {
            s = lcg_next(s);
            buf[base + j] = (uint8_t)((s >> 16) & 255);
        }
    } else {
        for (int64_t j = 0; j < ROW_BYTES; ++j) {
            s = lcg_next(s);
            int64_t pick = (s >> 16) % 8;
            if (pick < 6) {
                buf[base + j] = (uint8_t)boundary_byte(pick);
            } else {
                buf[base + j] = (uint8_t)((s >> 8) & 255);
            }
        }
    }
    return s;
}

static void generate_buffer(uint8_t *buf, int64_t total_bytes) {
    int64_t num_rows = total_bytes / ROW_BYTES;
    int64_t s = SEED_INIT;
    for (int64_t row = 0; row < num_rows; ++row) {
        s = fill_row(buf, row, s);
    }
}

static int64_t byte_or_zero(const uint8_t *buf, int64_t off, int64_t rem, int64_t idx) {
    return idx < rem ? (int64_t)buf[off + idx] : 0;
}

static int64_t rows_equal(const uint8_t *buf, int64_t a_off, int64_t b_off, int64_t len) {
    for (int64_t j = 0; j < len; ++j) {
        if (buf[a_off + j] != buf[b_off + j]) {
            return 0;
        }
    }
    return 1;
}

static int64_t format_tx4_line(const uint8_t *buf, int64_t off, int64_t rem, uint8_t *line) {
    int64_t n_u32 = (rem + 3) / 4;
    int64_t pos = 0;
    for (int64_t w = 0; w < n_u32; ++w) {
        for (int64_t sp = 0; sp < 6; ++sp) {
            line[pos++] = (uint8_t)CH_SPACE;
        }
        int64_t b0 = byte_or_zero(buf, off, rem, w * 4 + 0);
        int64_t b1 = byte_or_zero(buf, off, rem, w * 4 + 1);
        int64_t b2 = byte_or_zero(buf, off, rem, w * 4 + 2);
        int64_t b3 = byte_or_zero(buf, off, rem, w * 4 + 3);
        line[pos++] = hex_digit((b3 >> 4) & 15);
        line[pos++] = hex_digit(b3 & 15);
        line[pos++] = hex_digit((b2 >> 4) & 15);
        line[pos++] = hex_digit(b2 & 15);
        line[pos++] = hex_digit((b1 >> 4) & 15);
        line[pos++] = hex_digit(b1 & 15);
        line[pos++] = hex_digit((b0 >> 4) & 15);
        line[pos++] = hex_digit(b0 & 15);
    }
    line[pos++] = (uint8_t)CH_NL;
    return pos;
}

static int64_t verify_tx4_line(const uint8_t *buf, int64_t off, int64_t rem,
                               const uint8_t *line, int64_t len) {
    int64_t n_u32 = (rem + 3) / 4;
    if (len != n_u32 * 14 + 1 || line[len - 1] != (uint8_t)CH_NL) {
        return 1;
    }
    for (int64_t w = 0; w < n_u32; ++w) {
        int64_t base = w * 14;
        for (int64_t sp = 0; sp < 6; ++sp) {
            if (line[base + sp] != (uint8_t)CH_SPACE) {
                return 1;
            }
        }
        for (int64_t bi = 0; bi < 4; ++bi) {
            int64_t hi = hex_val(line[base + 6 + (3 - bi) * 2]);
            int64_t lo = hex_val(line[base + 6 + (3 - bi) * 2 + 1]);
            if (hi < 0 || lo < 0) {
                return 1;
            }
            int64_t got = (hi << 4) | lo;
            int64_t exp = byte_or_zero(buf, off, rem, w * 4 + bi);
            if (got != exp) {
                return 1;
            }
        }
    }
    return 0;
}

static int64_t format_to2_line(const uint8_t *buf, int64_t off, int64_t rem, uint8_t *line) {
    int64_t n_u16 = (rem + 1) / 2;
    int64_t pos = 0;
    for (int64_t w = 0; w < n_u16; ++w) {
        line[pos++] = (uint8_t)CH_SPACE;
        int64_t lo = byte_or_zero(buf, off, rem, w * 2 + 0);
        int64_t hi = byte_or_zero(buf, off, rem, w * 2 + 1);
        int64_t val = lo + hi * 256;
        line[pos++] = oct_digit((val >> 15) & 7);
        line[pos++] = oct_digit((val >> 12) & 7);
        line[pos++] = oct_digit((val >> 9) & 7);
        line[pos++] = oct_digit((val >> 6) & 7);
        line[pos++] = oct_digit((val >> 3) & 7);
        line[pos++] = oct_digit(val & 7);
    }
    line[pos++] = (uint8_t)CH_NL;
    return pos;
}

static int64_t verify_to2_line(const uint8_t *buf, int64_t off, int64_t rem,
                               const uint8_t *line, int64_t len) {
    int64_t n_u16 = (rem + 1) / 2;
    if (len != n_u16 * 7 + 1 || line[len - 1] != (uint8_t)CH_NL) {
        return 1;
    }
    for (int64_t w = 0; w < n_u16; ++w) {
        int64_t base = w * 7;
        if (line[base] != (uint8_t)CH_SPACE) {
            return 1;
        }
        int64_t val = 0;
        for (int64_t d = 0; d < 6; ++d) {
            int64_t ov = oct_val(line[base + 1 + d]);
            if (ov < 0) {
                return 1;
            }
            val = val * 8 + ov;
        }
        int64_t exp_lo = byte_or_zero(buf, off, rem, w * 2 + 0);
        int64_t exp_hi = byte_or_zero(buf, off, rem, w * 2 + 1);
        if ((val & 255) != exp_lo || ((val >> 8) & 255) != exp_hi) {
            return 1;
        }
    }
    return 0;
}

static DumpState dump_buffer(const uint8_t *buf, int64_t total_bytes) {
    DumpState st;
    memset(&st, 0, sizeof(st));
    st.h = FNV_OFFSET;
    uint8_t line[LINE_CAP];

    for (int64_t off = 0; off < total_bytes; off += ROW_BYTES) {
        int64_t rem = total_bytes - off;
        if (rem > ROW_BYTES) {
            rem = ROW_BYTES;
        }
        int64_t is_dup = st.has_prev && rem == st.prev_len
            && rows_equal(buf, st.prev_off, off, rem);
        if (is_dup) {
            st.suppressed += 1;
            if (!st.in_star) {
                st.h = fnv_byte(fnv_byte(st.h, CH_STAR), CH_NL);
                st.out_bytes += 2;
                st.lines += 1;
                st.stars += 1;
                st.in_star = 1;
            }
        } else {
            int64_t len_x4 = format_tx4_line(buf, off, rem, line);
            st.h = fnv_buf(st.h, line, len_x4);
            st.verify_err += verify_tx4_line(buf, off, rem, line, len_x4);

            int64_t len_o2 = format_to2_line(buf, off, rem, line);
            st.h = fnv_buf(st.h, line, len_o2);
            st.verify_err += verify_to2_line(buf, off, rem, line, len_o2);

            st.out_bytes += len_x4 + len_o2;
            st.lines += 2;
            st.hex_lines += 1;
            st.oct_lines += 1;
            st.has_prev = 1;
            st.prev_off = off;
            st.prev_len = rem;
            st.in_star = 0;
        }
    }
    return st;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        int64_t d = (int64_t)(unsigned char)s[i] - CH_ZERO;
        if (d < 0 || d > 9 || a > MAX_SCALE) {
            return 0;
        }
        a = a * 10 + d;
    }
    return (a > 0 && a <= MAX_SCALE) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 0; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        return v > 0 ? v : 1;
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_bytes = (int64_t)BASE_BUF_BYTES * scale;
    uint8_t *buf = (uint8_t *)malloc((size_t)total_bytes);
    if (buf == NULL) {
        return 1;
    }
    generate_buffer(buf, total_bytes);
    DumpState st = dump_buffer(buf, total_bytes);
    free(buf);

    int ok = st.verify_err == 0
        && st.lines > 0
        && st.hex_lines == st.oct_lines
        && st.stars > 0
        && st.suppressed > st.stars;

    printf("coreutils_od_octal_hex_dump scale=%" PRId64 " in_bytes=%" PRId64
           " out_bytes=%" PRId64 " lines=%" PRId64 " hex_lines=%" PRId64
           " oct_lines=%" PRId64 " stars=%" PRId64 " suppressed=%" PRId64
           " ok=%d checksum=%016" PRIx64 "\n",
           scale, total_bytes, st.out_bytes, st.lines, st.hex_lines,
           st.oct_lines, st.stars, st.suppressed, ok ? 1 : 0, st.h);
    return ok ? 0 : 1;
}
