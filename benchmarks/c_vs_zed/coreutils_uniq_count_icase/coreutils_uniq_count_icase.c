/*
 * Coreutils `uniq -c -i -d` Case-Insensitive & Count-Prefixed Streaming
 * Deduplicator over 300,000 Synthetic Lines (C99).
 *
 * Streams 60 * scale deterministic chunks of 5,000 synthetic ASCII lines each
 * (300,000 lines at scale=1) with mixed-case duplicate runs and near-miss run
 * boundaries, collapses adjacent runs under ASCII case-folding (`-i`), formats
 * POSIX/GNU count-prefixed records (`-c`) for duplicate groups (`-d`, count>=2),
 * verifies structural invariants, and emits unique/duplicate line counts plus a
 * 64-bit FNV-1a checksum.
 *
 * Bit-exact C99 counterpart to `coreutils_uniq_count_icase.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_CHUNKS = 60,
    CHUNK_LINES = 5000,
    MAX_LINE = 64,
    OUT_CAP = 80,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 738560931,
    SEED_STRIDE = 19349663
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t total_lines;
    int64_t total_bytes;
    int64_t total_runs;
    int64_t unique_lines;
    int64_t dup_groups;
    int64_t dup_lines;
    int64_t dup_dropped;
    int64_t case_folded_hits;
    int64_t max_run;
    int64_t hist_short;
    int64_t hist_med;
    int64_t hist_long;
    int64_t emitted_d_bytes;
    U64 h;
} UniqStats;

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

static int64_t base36_char(int64_t d) {
    return d < 10 ? (48 + d) : (97 + (d - 10));
}

static int64_t fold_ascii(int64_t b) {
    if (b >= 65 && b <= 90) {
        return b + 32;
    }
    return b;
}

static int64_t maybe_upper(int64_t b, int64_t flip) {
    if (flip != 0 && b >= 97 && b <= 122) {
        return b - 32;
    }
    return b;
}

static int64_t tag_byte(int64_t tag_id, int64_t pos) {
    static const int64_t TAGS[8][4] = {
        {101, 114, 114, 58}, /* err: */
        {119, 114, 110, 58}, /* wrn: */
        {105, 110, 102, 58}, /* inf: */
        {100, 98, 103, 58},  /* dbg: */
        {115, 121, 115, 58}, /* sys: */
        {110, 101, 116, 58}, /* net: */
        {105, 111, 95, 58},  /* io_: */
        {109, 101, 109, 58}  /* mem: */
    };
    return TAGS[tag_id & 7][pos & 3];
}

static int64_t pick_run_len(int64_t s) {
    int64_t r = (s >> 12) % 100;
    if (r < 42) {
        return 1;
    }
    if (r < 77) {
        return 2 + ((s >> 19) % 3);
    }
    if (r < 94) {
        return 5 + ((s >> 19) % 8);
    }
    return 13 + ((s >> 19) % 16);
}

static void start_new_run(
    int64_t *s_io,
    int64_t *rem_io,
    int64_t *key_io,
    int64_t *len_io,
    int64_t *base_buf
) {
    int64_t s1 = lcg_next(*s_io);
    int64_t near_miss = (*len_io > 0) && (((s1 >> 8) % 5) == 0);
    int64_t s2 = lcg_next(s1);
    int64_t run_len = pick_run_len(s2);

    if (near_miss) {
        int64_t pos = *len_io - 1;
        int64_t prev_b = base_buf[pos];
        int64_t next_b = (prev_b >= 97 && prev_b < 122) ? (prev_b + 1) : 97;
        if (next_b == prev_b) {
            next_b = 98;
        }
        base_buf[pos] = next_b;
        *s_io = s2;
        *rem_io = run_len;
        return;
    }

    int64_t new_key = *key_io + 1 + ((s1 >> 11) % 7);
    int64_t tag_id = (s1 >> 4) & 7;
    for (int64_t k = 0; k < 4; ++k) {
        base_buf[k] = tag_byte(tag_id, k);
    }

    int64_t x = new_key;
    for (int64_t k = 5; k >= 0; --k) {
        base_buf[4 + k] = base36_char(x % 36);
        x /= 36;
    }
    base_buf[10] = 45; /* '-' */

    int64_t s3 = lcg_next(s2);
    int64_t suf_len = 4 + ((s3 >> 6) % 11);
    int64_t sc = s3;
    for (int64_t k = 0; k < suf_len; ++k) {
        sc = lcg_next(sc);
        base_buf[11 + k] = base36_char((sc >> 10) % 36);
    }

    *s_io = sc;
    *rem_io = run_len;
    *key_io = new_key;
    *len_io = 11 + suf_len;
}

static void emit_case_variant(
    const int64_t *base_buf,
    int64_t base_len,
    int64_t mask,
    int64_t *out_buf
) {
    for (int64_t i = 0; i < base_len; ++i) {
        int64_t flip = (mask >> (i % 24)) & 1;
        out_buf[i] = maybe_upper(base_buf[i], flip);
    }
}

static int64_t eq_icase(
    const int64_t *a,
    int64_t len_a,
    const int64_t *b,
    int64_t len_b,
    int64_t *out_exact
) {
    if (len_a != len_b) {
        *out_exact = 0;
        return 0;
    }
    int64_t exact = 1;
    for (int64_t i = 0; i < len_a; ++i) {
        int64_t ba = a[i];
        int64_t bb = b[i];
        if (ba != bb) {
            exact = 0;
            if (fold_ascii(ba) != fold_ascii(bb)) {
                *out_exact = 0;
                return 0;
            }
        }
    }
    *out_exact = exact;
    return 1;
}

static int64_t format_count_line(
    int64_t count,
    const int64_t *line,
    int64_t line_len,
    int64_t *out_buf
) {
    int64_t digits[16];
    int64_t nd = 0;
    int64_t v = count;
    do {
        digits[nd++] = 48 + (v % 10);
        v /= 10;
    } while (v > 0);

    int64_t pos = 0;
    int64_t pad = nd < 7 ? (7 - nd) : 0;
    for (int64_t i = 0; i < pad; ++i) {
        out_buf[pos++] = 32; /* ' ' */
    }
    for (int64_t i = nd - 1; i >= 0; --i) {
        out_buf[pos++] = digits[i];
    }
    out_buf[pos++] = 32; /* ' ' */
    for (int64_t i = 0; i < line_len; ++i) {
        out_buf[pos++] = line[i];
    }
    out_buf[pos++] = 10; /* '\n' */
    return pos;
}

static void flush_run(
    const int64_t *rep_buf,
    int64_t rep_len,
    int64_t run_cnt,
    int64_t *fmt_buf,
    UniqStats *st
) {
    st->total_runs += 1;
    if (run_cnt > st->max_run) {
        st->max_run = run_cnt;
    }
    if (run_cnt == 1) {
        st->unique_lines += 1;
        return;
    }
    st->dup_groups += 1;
    st->dup_lines += run_cnt;
    st->dup_dropped += run_cnt - 1;
    if (run_cnt <= 4) {
        st->hist_short += 1;
    } else if (run_cnt <= 12) {
        st->hist_med += 1;
    } else {
        st->hist_long += 1;
    }
    int64_t flen = format_count_line(run_cnt, rep_buf, rep_len, fmt_buf);
    st->emitted_d_bytes += flen;
    U64 h = st->h;
    for (int64_t i = 0; i < flen; ++i) {
        h = fnv_byte(h, fmt_buf[i]);
    }
    st->h = h;
}

static void process_chunk(int64_t chunk_idx, UniqStats *st) {
    int64_t base_buf[MAX_LINE];
    int64_t prev_buf[MAX_LINE];
    int64_t cur_buf[MAX_LINE];
    int64_t fmt_buf[OUT_CAP];
    memset(base_buf, 0, sizeof(base_buf));
    memset(prev_buf, 0, sizeof(prev_buf));
    memset(cur_buf, 0, sizeof(cur_buf));
    memset(fmt_buf, 0, sizeof(fmt_buf));

    int64_t s = lcg_next((SEED_BASE + chunk_idx * SEED_STRIDE) & M31);
    int64_t rem = 0;
    int64_t key_id = 100 + chunk_idx * 97;
    int64_t base_len = 0;

    start_new_run(&s, &rem, &key_id, &base_len, base_buf);
    s = lcg_next(s);
    emit_case_variant(base_buf, base_len, s, prev_buf);
    rem -= 1;

    int64_t prev_len = base_len;
    int64_t run_cnt = 1;
    st->total_lines += 1;
    st->total_bytes += prev_len + 1;

    for (int64_t i = 1; i < CHUNK_LINES; ++i) {
        if (rem <= 0) {
            start_new_run(&s, &rem, &key_id, &base_len, base_buf);
        }
        s = lcg_next(s);
        emit_case_variant(base_buf, base_len, s, cur_buf);
        rem -= 1;

        int64_t cur_len = base_len;
        st->total_lines += 1;
        st->total_bytes += cur_len + 1;

        int64_t exact = 0;
        int64_t same = eq_icase(prev_buf, prev_len, cur_buf, cur_len, &exact);
        if (same) {
            run_cnt += 1;
            if (!exact) {
                st->case_folded_hits += 1;
            }
        } else {
            flush_run(prev_buf, prev_len, run_cnt, fmt_buf, st);
            for (int64_t k = 0; k < cur_len; ++k) {
                prev_buf[k] = cur_buf[k];
            }
            prev_len = cur_len;
            run_cnt = 1;
        }
    }
    flush_run(prev_buf, prev_len, run_cnt, fmt_buf, st);
}

static int64_t parse_pos_int(const char *s) {
    if (!s || !s[0]) {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000) {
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
    int64_t target_lines = total_chunks * (int64_t)CHUNK_LINES;

    UniqStats st;
    memset(&st, 0, sizeof(st));
    st.h = fnv_init();

    for (int64_t c = 0; c < total_chunks; ++c) {
        process_chunk(c, &st);
    }

    U64 hf = st.h;
    hf = fnv_i64(hf, st.total_lines);
    hf = fnv_i64(hf, st.total_bytes);
    hf = fnv_i64(hf, st.total_runs);
    hf = fnv_i64(hf, st.unique_lines);
    hf = fnv_i64(hf, st.dup_groups);
    hf = fnv_i64(hf, st.dup_lines);
    hf = fnv_i64(hf, st.dup_dropped);
    hf = fnv_i64(hf, st.case_folded_hits);
    hf = fnv_i64(hf, st.emitted_d_bytes);

    int64_t ok = (st.total_lines == target_lines && st.total_runs > 0 && st.unique_lines > 0 &&
                  st.dup_groups > 0 && st.case_folded_hits > 0 &&
                  st.unique_lines + st.dup_groups == st.total_runs &&
                  st.unique_lines + st.dup_lines == st.total_lines &&
                  st.total_lines - st.total_runs == st.dup_dropped)
                     ? 1
                     : 0;

    printf(
        "coreutils_uniq_count_icase scale=%" PRId64 " lines=%" PRId64
        " bytes=%" PRId64 " runs=%" PRId64 " unique=%" PRId64
        " dup_groups=%" PRId64 " dup_lines=%" PRId64 " dropped=%" PRId64
        " icase_hits=%" PRId64 " max_run=%" PRId64
        " hist=%" PRId64 "/%" PRId64 "/%" PRId64 " d_bytes=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        st.total_lines,
        st.total_bytes,
        st.total_runs,
        st.unique_lines,
        st.dup_groups,
        st.dup_lines,
        st.dup_dropped,
        st.case_folded_hits,
        st.max_run,
        st.hist_short,
        st.hist_med,
        st.hist_long,
        st.emitted_d_bytes,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
