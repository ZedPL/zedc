/*
 * Octal/Hex/ASCII Multi-Format Binary Dump with Duplicate-Line `*` Suppression
 * (`od -tx1 -tc`, `od -A x -to1 -tx1 -tc`, `od -A o -tx2 -tc`, `hexdump -C`)
 * & Round-Trip Formatter Verifier over Structured Binary Payloads (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_od_hexdump_fmt.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_PAYLOADS = 160,
    LINE_CAP = 128,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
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
    int64_t payloads;
    int64_t in_bytes;
    int64_t out_bytes;
    int64_t lines;
    int64_t suppressed;
    int64_t stars;
    int64_t escapes;
    int64_t printable;
    int64_t octal_esc;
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

static U64 fnv_byte(U64 h, int64_t byte) {
    uint64_t b = (uint64_t)(byte & 255);
    uint64_t x = h.lo ^ b;
    uint64_t prod = x * 435ULL;
    uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
    h.hi = nh;
    h.lo = prod & M32;
    return h;
}

static U64 fnv_buf(U64 h, const int64_t *buf, int64_t len) {
    for (int64_t i = 0; i < len; ++i) {
        h = fnv_byte(h, buf[i]);
    }
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h = fnv_byte(h, (int64_t)((uv >> (k * 8)) & 255ULL));
    }
    return h;
}

static int64_t hex_digit(int64_t d) {
    return d < 10 ? (48 + d) : (87 + d);
}

static int64_t oct_digit(int64_t d) {
    return 48 + (d & 7);
}

static int64_t hex_val(int64_t ch) {
    if (ch >= 48 && ch <= 57) {
        return ch - 48;
    }
    if (ch >= 97 && ch <= 102) {
        return ch - 87;
    }
    return -1;
}

static int64_t oct_val(int64_t ch) {
    if (ch >= 48 && ch <= 55) {
        return ch - 48;
    }
    return -1;
}

static int64_t *gen_payload(int64_t payload_idx, int64_t *out_len) {
    int64_t n_blocks = 128 + (payload_idx % 5) * 64;
    int64_t tail = (payload_idx * 7 + 3) % 16;
    int64_t total_len = n_blocks * 16 + tail;
    int64_t *data = (int64_t *)calloc((size_t)total_len, sizeof(int64_t));
    if (!data) {
        *out_len = 0;
        return NULL;
    }

    int64_t s = lcg_next((SEED_BASE + payload_idx * SEED_STRIDE) & M31);

    /* Block 0: ELF-like binary header */
    data[0] = 0x7f;
    data[1] = 0x45;
    data[2] = 0x4c;
    data[3] = 0x46;
    data[4] = 0x02;
    data[5] = 0x01;
    data[6] = 0x01;
    data[7] = 0x00;
    data[8] = 0x00;
    data[9] = 0x00;
    data[10] = 0x00;
    data[11] = 0x00;
    data[12] = payload_idx & 255;
    data[13] = (payload_idx >> 8) & 255;
    data[14] = 0x3e;
    data[15] = 0x00;

    static const int64_t esc_table[8] = {0, 7, 8, 9, 10, 11, 12, 13};

    for (int64_t b = 1; b < n_blocks; ++b) {
        int64_t base = b * 16;
        int64_t zone = ((b / 4) + payload_idx) % 7;
        if (zone == 0) {
            /* All-zero page gap (triggers duplicate-line `*` suppression) */
            for (int64_t j = 0; j < 16; ++j) {
                data[base + j] = 0;
            }
        } else if (zone == 1) {
            /* Constant fill blocks (0xcc or 0xff) */
            int64_t fill = ((payload_idx + (b / 4)) & 1) == 0 ? 0xcc : 0xff;
            for (int64_t j = 0; j < 16; ++j) {
                data[base + j] = fill;
            }
        } else if (zone == 2) {
            /* Repeated 16-byte structured record across 4 consecutive blocks */
            int64_t rec_seed = (payload_idx * 17 + (b / 4) * 31) & 255;
            for (int64_t j = 0; j < 16; ++j) {
                data[base + j] = (rec_seed + j * 13) & 255;
            }
        } else if (zone == 3) {
            /* C-escape & control-character dense region */
            for (int64_t j = 0; j < 16; ++j) {
                s = lcg_next(s);
                int64_t pick = (s >> 10) & 15;
                if (pick < 8) {
                    data[base + j] = esc_table[pick];
                } else {
                    data[base + j] = 32 + ((s >> 16) % 95);
                }
            }
        } else if (zone == 4) {
            /* Printable ASCII string table with NUL/LF delimiters */
            for (int64_t j = 0; j < 16; ++j) {
                s = lcg_next(s);
                int64_t r = (s >> 9) & 15;
                if (r == 0) {
                    data[base + j] = 0;
                } else if (r == 1) {
                    data[base + j] = 10;
                } else {
                    data[base + j] = 32 + ((s >> 15) % 95);
                }
            }
        } else if (zone == 5) {
            /* Non-printable & high-bit binary bytes (octal escapes in `-tc`) */
            for (int64_t j = 0; j < 16; ++j) {
                s = lcg_next(s);
                if (((s >> 12) & 1) == 0) {
                    data[base + j] = 1 + ((s >> 16) % 31);
                } else {
                    data[base + j] = 127 + ((s >> 16) % 129);
                }
            }
        } else {
            /* Uniform pseudo-random binary */
            for (int64_t j = 0; j < 16; ++j) {
                s = lcg_next(s);
                data[base + j] = (s >> 16) & 255;
            }
        }
    }

    int64_t tail_base = n_blocks * 16;
    for (int64_t j = 0; j < tail; ++j) {
        s = lcg_next(s);
        data[tail_base + j] = (s >> 16) & 255;
    }

    *out_len = total_len;
    return data;
}

static int64_t write_oct_addr(int64_t *buf, int64_t pos, int64_t addr) {
    for (int64_t i = 0; i < 7; ++i) {
        int64_t shift = (6 - i) * 3;
        buf[pos + i] = oct_digit((addr >> shift) & 7);
    }
    return pos + 7;
}

static int64_t write_hex_addr(int64_t *buf, int64_t pos, int64_t addr, int64_t width) {
    for (int64_t i = 0; i < width; ++i) {
        int64_t shift = (width - 1 - i) * 4;
        buf[pos + i] = hex_digit((addr >> shift) & 15);
    }
    return pos + width;
}

static int64_t write_spaces(int64_t *buf, int64_t pos, int64_t count) {
    for (int64_t i = 0; i < count; ++i) {
        buf[pos + i] = 32;
    }
    return pos + count;
}

static int64_t verify_oct_addr(const int64_t *buf, int64_t expected) {
    int64_t acc = 0;
    for (int64_t i = 0; i < 7; ++i) {
        int64_t d = oct_val(buf[i]);
        if (d < 0) {
            return 1;
        }
        acc = (acc << 3) | d;
    }
    return acc == expected ? 0 : 1;
}

static int64_t verify_hex_addr(const int64_t *buf, int64_t width, int64_t expected) {
    int64_t acc = 0;
    for (int64_t i = 0; i < width; ++i) {
        int64_t d = hex_val(buf[i]);
        if (d < 0) {
            return 1;
        }
        acc = (acc << 4) | d;
    }
    return acc == expected ? 0 : 1;
}

static int64_t fmt_tx1_row(
    int64_t *buf,
    const int64_t *data,
    int64_t off,
    int64_t chunk_len,
    int64_t addr_width,
    int64_t emit_oct_addr
) {
    int64_t pos = 0;
    if (emit_oct_addr == 1) {
        pos = write_oct_addr(buf, pos, off);
    } else {
        pos = write_spaces(buf, pos, addr_width);
    }
    for (int64_t j = 0; j < chunk_len; ++j) {
        int64_t b = data[off + j] & 255;
        buf[pos] = 32;
        buf[pos + 1] = hex_digit((b >> 4) & 15);
        buf[pos + 2] = hex_digit(b & 15);
        pos += 3;
    }
    buf[pos] = 10;
    return pos + 1;
}

static int64_t verify_tx1_row(
    const int64_t *buf,
    int64_t line_len,
    const int64_t *data,
    int64_t off,
    int64_t chunk_len,
    int64_t addr_width
) {
    if (line_len != addr_width + chunk_len * 3 + 1 || buf[line_len - 1] != 10) {
        return 1;
    }
    int64_t err = 0;
    for (int64_t j = 0; j < chunk_len; ++j) {
        int64_t p = addr_width + j * 3;
        int64_t hi = hex_val(buf[p + 1]);
        int64_t lo = hex_val(buf[p + 2]);
        if (buf[p] != 32 || hi < 0 || lo < 0 || ((hi << 4) | lo) != (data[off + j] & 255)) {
            err += 1;
        }
    }
    return err;
}

static int64_t fmt_to1_row(
    int64_t *buf,
    const int64_t *data,
    int64_t off,
    int64_t chunk_len
) {
    int64_t pos = write_hex_addr(buf, 0, off, 6);
    for (int64_t j = 0; j < chunk_len; ++j) {
        int64_t b = data[off + j] & 255;
        buf[pos] = 32;
        buf[pos + 1] = oct_digit((b >> 6) & 7);
        buf[pos + 2] = oct_digit((b >> 3) & 7);
        buf[pos + 3] = oct_digit(b & 7);
        pos += 4;
    }
    buf[pos] = 10;
    return pos + 1;
}

static int64_t verify_to1_row(
    const int64_t *buf,
    int64_t line_len,
    const int64_t *data,
    int64_t off,
    int64_t chunk_len
) {
    if (line_len != 6 + chunk_len * 4 + 1 || buf[line_len - 1] != 10) {
        return 1;
    }
    int64_t err = verify_hex_addr(buf, 6, off);
    for (int64_t j = 0; j < chunk_len; ++j) {
        int64_t p = 6 + j * 4;
        int64_t d2 = oct_val(buf[p + 1]);
        int64_t d1 = oct_val(buf[p + 2]);
        int64_t d0 = oct_val(buf[p + 3]);
        if (buf[p] != 32 || d2 < 0 || d1 < 0 || d0 < 0 ||
            ((d2 << 6) | (d1 << 3) | d0) != (data[off + j] & 255)) {
            err += 1;
        }
    }
    return err;
}

static int64_t fmt_tx2_row(
    int64_t *buf,
    const int64_t *data,
    int64_t off,
    int64_t chunk_len
) {
    int64_t pos = write_oct_addr(buf, 0, off);
    int64_t n_words = (chunk_len + 1) / 2;
    for (int64_t w_idx = 0; w_idx < n_words; ++w_idx) {
        int64_t j = w_idx * 2;
        int64_t b0 = data[off + j] & 255;
        int64_t b1 = (j + 1 < chunk_len) ? (data[off + j + 1] & 255) : 0;
        int64_t w = b0 | (b1 << 8);
        buf[pos] = 32;
        buf[pos + 1] = hex_digit((w >> 12) & 15);
        buf[pos + 2] = hex_digit((w >> 8) & 15);
        buf[pos + 3] = hex_digit((w >> 4) & 15);
        buf[pos + 4] = hex_digit(w & 15);
        pos += 5;
    }
    buf[pos] = 10;
    return pos + 1;
}

static int64_t verify_tx2_row(
    const int64_t *buf,
    int64_t line_len,
    const int64_t *data,
    int64_t off,
    int64_t chunk_len
) {
    int64_t n_words = (chunk_len + 1) / 2;
    if (line_len != 7 + n_words * 5 + 1 || buf[line_len - 1] != 10) {
        return 1;
    }
    int64_t err = verify_oct_addr(buf, off);
    for (int64_t w_idx = 0; w_idx < n_words; ++w_idx) {
        int64_t p = 7 + w_idx * 5;
        int64_t h3 = hex_val(buf[p + 1]);
        int64_t h2 = hex_val(buf[p + 2]);
        int64_t h1 = hex_val(buf[p + 3]);
        int64_t h0 = hex_val(buf[p + 4]);
        int64_t j = w_idx * 2;
        int64_t b0 = data[off + j] & 255;
        int64_t b1 = (j + 1 < chunk_len) ? (data[off + j + 1] & 255) : 0;
        int64_t expected = b0 | (b1 << 8);
        if (buf[p] != 32 || h3 < 0 || h2 < 0 || h1 < 0 || h0 < 0 ||
            ((h3 << 12) | (h2 << 8) | (h1 << 4) | h0) != expected) {
            err += 1;
        }
    }
    return err;
}

static int64_t fmt_tc_row(
    int64_t *buf,
    const int64_t *data,
    int64_t off,
    int64_t chunk_len,
    int64_t indent,
    int64_t *escapes,
    int64_t *printable,
    int64_t *octal_esc
) {
    int64_t pos = write_spaces(buf, 0, indent);
    int64_t esc = 0;
    int64_t prn = 0;
    int64_t oct = 0;
    for (int64_t j = 0; j < chunk_len; ++j) {
        int64_t b = data[off + j] & 255;
        int64_t esc_ch = 0;
        if (b == 0) {
            esc_ch = 48; /* '0' */
        } else if (b == 7) {
            esc_ch = 97; /* 'a' */
        } else if (b == 8) {
            esc_ch = 98; /* 'b' */
        } else if (b == 9) {
            esc_ch = 116; /* 't' */
        } else if (b == 10) {
            esc_ch = 110; /* 'n' */
        } else if (b == 11) {
            esc_ch = 118; /* 'v' */
        } else if (b == 12) {
            esc_ch = 102; /* 'f' */
        } else if (b == 13) {
            esc_ch = 114; /* 'r' */
        }

        if (esc_ch != 0) {
            buf[pos] = 32;
            buf[pos + 1] = 32;
            buf[pos + 2] = 92; /* '\\' */
            buf[pos + 3] = esc_ch;
            esc += 1;
        } else if (b >= 32 && b <= 126) {
            buf[pos] = 32;
            buf[pos + 1] = 32;
            buf[pos + 2] = 32;
            buf[pos + 3] = b;
            prn += 1;
        } else {
            buf[pos] = 32;
            buf[pos + 1] = oct_digit((b >> 6) & 7);
            buf[pos + 2] = oct_digit((b >> 3) & 7);
            buf[pos + 3] = oct_digit(b & 7);
            oct += 1;
        }
        pos += 4;
    }
    buf[pos] = 10;
    *escapes += esc;
    *printable += prn;
    *octal_esc += oct;
    return pos + 1;
}

static int64_t fmt_hexdump_c_row(
    int64_t *buf,
    const int64_t *data,
    int64_t off,
    int64_t chunk_len,
    int64_t *printable
) {
    int64_t pos = write_hex_addr(buf, 0, off, 8);
    buf[pos] = 32;
    buf[pos + 1] = 32;
    pos += 2;

    for (int64_t j = 0; j < 16; ++j) {
        if (j == 8) {
            buf[pos] = 32;
            pos += 1;
        }
        if (j < chunk_len) {
            int64_t b = data[off + j] & 255;
            buf[pos] = hex_digit((b >> 4) & 15);
            buf[pos + 1] = hex_digit(b & 15);
            buf[pos + 2] = 32;
        } else {
            buf[pos] = 32;
            buf[pos + 1] = 32;
            buf[pos + 2] = 32;
        }
        pos += 3;
    }

    buf[pos] = 32;
    buf[pos + 1] = 124; /* '|' */
    pos += 2;

    int64_t prn = 0;
    for (int64_t j = 0; j < chunk_len; ++j) {
        int64_t b = data[off + j] & 255;
        if (b >= 32 && b <= 126) {
            buf[pos] = b;
            prn += 1;
        } else {
            buf[pos] = 46; /* '.' */
        }
        pos += 1;
    }
    buf[pos] = 124; /* '|' */
    buf[pos + 1] = 10;
    *printable += prn;
    return pos + 2;
}

static int64_t verify_hexdump_c_row(
    const int64_t *buf,
    int64_t line_len,
    const int64_t *data,
    int64_t off,
    int64_t chunk_len
) {
    if (line_len != 61 + chunk_len + 2 || buf[line_len - 1] != 10) {
        return 1;
    }
    int64_t err = verify_hex_addr(buf, 8, off);
    for (int64_t j = 0; j < chunk_len; ++j) {
        int64_t p = 10 + j * 3 + (j >= 8 ? 1 : 0);
        int64_t hi = hex_val(buf[p]);
        int64_t lo = hex_val(buf[p + 1]);
        if (hi < 0 || lo < 0 || ((hi << 4) | lo) != (data[off + j] & 255)) {
            err += 1;
        }
    }
    return err;
}

static int64_t blocks_equal16(const int64_t *data, int64_t off_a, int64_t off_b) {
    for (int64_t j = 0; j < 16; ++j) {
        if (data[off_a + j] != data[off_b + j]) {
            return 0;
        }
    }
    return 1;
}

static void dump_payload(int64_t payload_idx, BenchSummary *sum, int64_t *line_buf) {
    int64_t total_len = 0;
    int64_t *data = gen_payload(payload_idx, &total_len);
    if (!data) {
        sum->verify_err += 1;
        return;
    }

    int64_t mode = payload_idx % 4;
    int64_t has_prev = 0;
    int64_t prev_off = 0;
    int64_t in_star = 0;

    U64 h = sum->h;
    int64_t out_bytes = 0;
    int64_t lines = 0;
    int64_t suppressed = 0;
    int64_t stars = 0;
    int64_t escapes = 0;
    int64_t printable = 0;
    int64_t octal_esc = 0;
    int64_t verify_err = 0;

    for (int64_t off = 0; off < total_len; off += 16) {
        int64_t rem = total_len - off;
        int64_t chunk_len = rem < 16 ? rem : 16;

        int64_t is_dup = (chunk_len == 16 && has_prev == 1 &&
                          blocks_equal16(data, off, prev_off) == 1)
                             ? 1
                             : 0;

        if (is_dup == 1) {
            suppressed += 1;
            if (in_star == 0) {
                line_buf[0] = 42; /* '*' */
                line_buf[1] = 10; /* '\n' */
                h = fnv_buf(h, line_buf, 2);
                out_bytes += 2;
                lines += 1;
                stars += 1;
                in_star = 1;
            }
        } else {
            in_star = 0;
            if (chunk_len == 16) {
                has_prev = 1;
                prev_off = off;
            }

            if (mode == 0) {
                /* od -A o -tx1 -tc */
                int64_t len1 = fmt_tx1_row(line_buf, data, off, chunk_len, 7, 1);
                verify_err += verify_oct_addr(line_buf, off);
                verify_err += verify_tx1_row(line_buf, len1, data, off, chunk_len, 7);
                h = fnv_buf(h, line_buf, len1);

                int64_t len2 = fmt_tc_row(
                    line_buf, data, off, chunk_len, 7, &escapes, &printable, &octal_esc
                );
                if (len2 != 7 + chunk_len * 4 + 1 || line_buf[len2 - 1] != 10) {
                    verify_err += 1;
                }
                h = fnv_buf(h, line_buf, len2);

                out_bytes += len1 + len2;
                lines += 2;
            } else if (mode == 1) {
                /* od -A x -to1 -tx1 -tc */
                int64_t len1 = fmt_to1_row(line_buf, data, off, chunk_len);
                verify_err += verify_to1_row(line_buf, len1, data, off, chunk_len);
                h = fnv_buf(h, line_buf, len1);

                int64_t len2 = fmt_tx1_row(line_buf, data, off, chunk_len, 6, 0);
                verify_err += verify_tx1_row(line_buf, len2, data, off, chunk_len, 6);
                h = fnv_buf(h, line_buf, len2);

                int64_t len3 = fmt_tc_row(
                    line_buf, data, off, chunk_len, 6, &escapes, &printable, &octal_esc
                );
                if (len3 != 6 + chunk_len * 4 + 1 || line_buf[len3 - 1] != 10) {
                    verify_err += 1;
                }
                h = fnv_buf(h, line_buf, len3);

                out_bytes += len1 + len2 + len3;
                lines += 3;
            } else if (mode == 2) {
                /* od -A o -tx2 -tc */
                int64_t len1 = fmt_tx2_row(line_buf, data, off, chunk_len);
                verify_err += verify_tx2_row(line_buf, len1, data, off, chunk_len);
                h = fnv_buf(h, line_buf, len1);

                int64_t len2 = fmt_tc_row(
                    line_buf, data, off, chunk_len, 7, &escapes, &printable, &octal_esc
                );
                if (len2 != 7 + chunk_len * 4 + 1 || line_buf[len2 - 1] != 10) {
                    verify_err += 1;
                }
                h = fnv_buf(h, line_buf, len2);

                out_bytes += len1 + len2;
                lines += 2;
            } else {
                /* hexdump -C canonical hex+ASCII */
                int64_t len1 = fmt_hexdump_c_row(line_buf, data, off, chunk_len, &printable);
                verify_err += verify_hexdump_c_row(line_buf, len1, data, off, chunk_len);
                h = fnv_buf(h, line_buf, len1);

                out_bytes += len1;
                lines += 1;
            }
        }
    }

    /* Final end-of-input address line */
    int64_t end_len = 0;
    if (mode == 0 || mode == 2) {
        end_len = write_oct_addr(line_buf, 0, total_len);
        verify_err += verify_oct_addr(line_buf, total_len);
    } else if (mode == 1) {
        end_len = write_hex_addr(line_buf, 0, total_len, 6);
        verify_err += verify_hex_addr(line_buf, 6, total_len);
    } else {
        end_len = write_hex_addr(line_buf, 0, total_len, 8);
        verify_err += verify_hex_addr(line_buf, 8, total_len);
    }
    line_buf[end_len] = 10;
    end_len += 1;
    h = fnv_buf(h, line_buf, end_len);
    out_bytes += end_len;
    lines += 1;

    sum->payloads += 1;
    sum->in_bytes += total_len;
    sum->out_bytes += out_bytes;
    sum->lines += lines;
    sum->suppressed += suppressed;
    sum->stars += stars;
    sum->escapes += escapes;
    sum->printable += printable;
    sum->octal_esc += octal_esc;
    sum->verify_err += verify_err;
    sum->h = h;

    free(data);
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
    int64_t total_payloads = (int64_t)BASE_PAYLOADS * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    int64_t line_buf[LINE_CAP];
    memset(line_buf, 0, sizeof(line_buf));

    for (int64_t i = 0; i < total_payloads; ++i) {
        dump_payload(i, &sum, line_buf);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, sum.payloads);
    hf = fnv_i64(hf, sum.in_bytes);
    hf = fnv_i64(hf, sum.out_bytes);
    hf = fnv_i64(hf, sum.lines);
    hf = fnv_i64(hf, sum.suppressed);
    hf = fnv_i64(hf, sum.stars);
    hf = fnv_i64(hf, sum.escapes);
    hf = fnv_i64(hf, sum.printable);
    hf = fnv_i64(hf, sum.octal_esc);

    int64_t ok = (sum.verify_err == 0 && sum.payloads == total_payloads &&
                  sum.suppressed > 0 && sum.stars > 0 && sum.escapes > 0 &&
                  sum.printable > 0 && sum.octal_esc > 0)
                     ? 1
                     : 0;

    printf(
        "coreutils_od_hexdump_fmt scale=%" PRId64 " payloads=%" PRId64
        " in_bytes=%" PRId64 " out_bytes=%" PRId64 " lines=%" PRId64
        " suppressed=%" PRId64 " stars=%" PRId64 " escapes=%" PRId64
        " printable=%" PRId64 " octal_esc=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        sum.payloads,
        sum.in_bytes,
        sum.out_bytes,
        sum.lines,
        sum.suppressed,
        sum.stars,
        sum.escapes,
        sum.printable,
        sum.octal_esc,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
