/*
 * Coreutils `uniq -c -d -u` Adjacent Duplicate Collapsing & Run-Length
 * Frequency Counting over Sorted Deterministic Token Streams (C99).
 *
 * Exercises exact (`uniq`), case-insensitive (`uniq -i`), and field-skipping
 * width-limited (`uniq -f 1 -w 6`) duplicate collapsing, run-length frequency
 * histograms, and full round-trip expansion + strict-order verification.
 *
 * Bit-exact C99 counterpart to `coreutils_uniq_runlen.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_STREAMS = 48,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 246813579,
    SEED_STRIDE = 31415927,
    KEY_WIDTH = 6,
    CHECK_WIDTH = 6
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t mode;
    int64_t n_tok;
    int64_t buf_len;
    int64_t *buf;
    int64_t *tok_off;
    int64_t *tok_len;
} TokenStream;

typedef struct {
    int64_t n_runs;
    int64_t *run_rep;
    int64_t *run_cnt;
} UniqResult;

typedef struct {
    int64_t total_tokens;
    int64_t total_bytes;
    int64_t total_runs;
    int64_t unique_only;
    int64_t dup_groups;
    int64_t dup_dropped;
    int64_t max_run;
    int64_t hist_short;
    int64_t hist_med;
    int64_t hist_long;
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

static int64_t base36_char(int64_t d) {
    return d < 10 ? (48 + d) : (97 + (d - 10));
}

static int64_t maybe_upper(int64_t ch, int64_t flip) {
    if (flip != 0 && ch >= 97 && ch <= 122) {
        return ch - 32;
    }
    return ch;
}

static int64_t fold_byte(int64_t b, int64_t mode) {
    if (mode == 1 && b >= 65 && b <= 90) {
        return b + 32;
    }
    return b;
}

static void skip_one_field(
    const int64_t *buf,
    int64_t off,
    int64_t len,
    int64_t *out_off,
    int64_t *out_len
) {
    int64_t i = 0;
    while (i < len && buf[off + i] != 32) {
        ++i;
    }
    while (i < len && buf[off + i] == 32) {
        ++i;
    }
    *out_off = off + i;
    *out_len = len - i;
}

static int64_t cmp_tokens(
    const int64_t *buf,
    int64_t off_a,
    int64_t len_a,
    int64_t off_b,
    int64_t len_b,
    int64_t mode
) {
    int64_t oa = off_a;
    int64_t la = len_a;
    int64_t ob = off_b;
    int64_t lb = len_b;
    if (mode == 2) {
        skip_one_field(buf, oa, la, &oa, &la);
        skip_one_field(buf, ob, lb, &ob, &lb);
        if (la > CHECK_WIDTH) {
            la = CHECK_WIDTH;
        }
        if (lb > CHECK_WIDTH) {
            lb = CHECK_WIDTH;
        }
    }
    int64_t lim = la < lb ? la : lb;
    for (int64_t i = 0; i < lim; ++i) {
        int64_t ba = fold_byte(buf[oa + i], mode);
        int64_t bb = fold_byte(buf[ob + i], mode);
        if (ba < bb) {
            return -1;
        }
        if (ba > bb) {
            return 1;
        }
    }
    if (la < lb) {
        return -1;
    }
    if (la > lb) {
        return 1;
    }
    return 0;
}

static int64_t pick_run_len(int64_t s, int64_t rem) {
    int64_t r_pick = (s >> 12) % 100;
    int64_t rl = 1;
    if (r_pick < 40) {
        rl = 1;
    } else if (r_pick < 75) {
        rl = 2 + ((s >> 19) % 4);
    } else if (r_pick < 95) {
        rl = 6 + ((s >> 19) % 19);
    } else {
        rl = 25 + ((s >> 19) % 72);
    }
    return rl > rem ? rem : rl;
}

static void encode_key6(int64_t key_id, int64_t out[KEY_WIDTH]) {
    int64_t x = key_id;
    for (int k = KEY_WIDTH - 1; k >= 0; --k) {
        out[k] = base36_char(x % 36);
        x /= 36;
    }
}

static TokenStream gen_stream(int64_t stream_idx) {
    int64_t mode = stream_idx % 3;
    int64_t target_tokens = 3072 + (stream_idx % 4) * 1024;
    int64_t buf_cap = target_tokens * 16;

    int64_t *buf = (int64_t *)calloc((size_t)buf_cap, sizeof(int64_t));
    int64_t *tok_off = (int64_t *)calloc((size_t)target_tokens, sizeof(int64_t));
    int64_t *tok_len = (int64_t *)calloc((size_t)target_tokens, sizeof(int64_t));
    if (!buf || !tok_off || !tok_len) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    int64_t s = lcg_next((SEED_BASE + stream_idx * SEED_STRIDE) & M31);
    int64_t key_id = 100 + (stream_idx % 17) * 7;
    int64_t n_tok = 0;
    int64_t buf_pos = 0;

    while (n_tok < target_tokens) {
        s = lcg_next(s);
        key_id += 1 + ((s >> 10) % 19);

        s = lcg_next(s);
        int64_t run_len = pick_run_len(s, target_tokens - n_tok);
        int64_t suf_len = (s >> 7) % 4;

        s = lcg_next(s);
        int64_t suf[3];
        suf[0] = base36_char((s >> 4) % 36);
        suf[1] = base36_char((s >> 10) % 36);
        suf[2] = base36_char((s >> 16) % 36);

        int64_t key_chars[KEY_WIDTH];
        encode_key6(key_id, key_chars);

        for (int64_t rep = 0; rep < run_len; ++rep) {
            int64_t start_pos = buf_pos;
            tok_off[n_tok] = start_pos;

            if (mode == 2) {
                s = lcg_next(s);
                buf[buf_pos++] = base36_char((s >> 6) % 36);
                buf[buf_pos++] = base36_char((s >> 12) % 36);
                buf[buf_pos++] = 32;
            }

            int64_t case_mask = 0;
            if (mode == 1) {
                s = lcg_next(s);
                case_mask = s;
            }

            for (int k = 0; k < KEY_WIDTH; ++k) {
                int64_t flip = mode == 1 ? ((case_mask >> (8 + k)) & 1) : 0;
                buf[buf_pos++] = maybe_upper(key_chars[k], flip);
            }

            if (mode == 2) {
                s = lcg_next(s);
                int64_t v_len = (s >> 5) % 4;
                for (int k = 0; k < v_len; ++k) {
                    buf[buf_pos++] = base36_char((s >> (8 + k * 6)) % 36);
                }
            } else {
                for (int k = 0; k < suf_len; ++k) {
                    int64_t flip = mode == 1 ? ((case_mask >> (14 + k)) & 1) : 0;
                    buf[buf_pos++] = maybe_upper(suf[k], flip);
                }
            }

            tok_len[n_tok] = buf_pos - start_pos;
            ++n_tok;
        }
    }

    TokenStream st;
    st.mode = mode;
    st.n_tok = n_tok;
    st.buf_len = buf_pos;
    st.buf = buf;
    st.tok_off = tok_off;
    st.tok_len = tok_len;
    return st;
}

static UniqResult uniq_collapse(const TokenStream *st) {
    int64_t *run_rep = (int64_t *)calloc((size_t)st->n_tok, sizeof(int64_t));
    int64_t *run_cnt = (int64_t *)calloc((size_t)st->n_tok, sizeof(int64_t));
    if (!run_rep || !run_cnt) {
        fprintf(stderr, "oom\n");
        exit(2);
    }

    int64_t n_runs = 0;
    if (st->n_tok > 0) {
        int64_t cur_start = 0;
        int64_t cur_cnt = 1;
        for (int64_t i = 1; i < st->n_tok; ++i) {
            int64_t c = cmp_tokens(
                st->buf,
                st->tok_off[cur_start],
                st->tok_len[cur_start],
                st->tok_off[i],
                st->tok_len[i],
                st->mode
            );
            if (c == 0) {
                ++cur_cnt;
            } else {
                run_rep[n_runs] = cur_start;
                run_cnt[n_runs] = cur_cnt;
                ++n_runs;
                cur_start = i;
                cur_cnt = 1;
            }
        }
        run_rep[n_runs] = cur_start;
        run_cnt[n_runs] = cur_cnt;
        ++n_runs;
    }

    UniqResult res;
    res.n_runs = n_runs;
    res.run_rep = run_rep;
    res.run_cnt = run_cnt;
    return res;
}

static int64_t verify_runs(const TokenStream *st, const UniqResult *res) {
    int64_t err = 0;
    int64_t pos = 0;
    for (int64_t r = 0; r < res->n_runs; ++r) {
        int64_t rep = res->run_rep[r];
        int64_t cnt = res->run_cnt[r];
        if (rep != pos || cnt <= 0 || pos + cnt > st->n_tok) {
            ++err;
            break;
        }
        if (r > 0) {
            int64_t prev = res->run_rep[r - 1];
            int64_t ord = cmp_tokens(
                st->buf,
                st->tok_off[prev],
                st->tok_len[prev],
                st->tok_off[rep],
                st->tok_len[rep],
                st->mode
            );
            if (ord >= 0) {
                ++err;
            }
        }
        for (int64_t k = 1; k < cnt; ++k) {
            int64_t eq = cmp_tokens(
                st->buf,
                st->tok_off[rep],
                st->tok_len[rep],
                st->tok_off[pos + k],
                st->tok_len[pos + k],
                st->mode
            );
            if (eq != 0) {
                ++err;
            }
        }
        pos += cnt;
    }
    if (pos != st->n_tok) {
        ++err;
    }
    return err;
}

static void process_stream(int64_t stream_idx, BenchSummary *sum) {
    TokenStream st = gen_stream(stream_idx);
    UniqResult res = uniq_collapse(&st);
    int64_t err = verify_runs(&st, &res);

    int64_t uniq_only = 0;
    int64_t dup_grps = 0;
    int64_t dup_drop = 0;
    int64_t max_r = sum->max_run;
    int64_t h_short = 0;
    int64_t h_med = 0;
    int64_t h_long = 0;
    U64 h = sum->h;

    for (int64_t r = 0; r < res.n_runs; ++r) {
        int64_t rep = res.run_rep[r];
        int64_t cnt = res.run_cnt[r];
        if (cnt == 1) {
            ++uniq_only;
        } else {
            ++dup_grps;
            dup_drop += cnt - 1;
            if (cnt <= 4) {
                ++h_short;
            } else if (cnt <= 16) {
                ++h_med;
            } else {
                ++h_long;
            }
        }
        if (cnt > max_r) {
            max_r = cnt;
        }
        h = fnv_i64(h, rep);
        h = fnv_i64(h, cnt);
        h = fnv_i64(h, st.tok_len[rep]);
        h = fnv_i64(h, st.buf[st.tok_off[rep]]);
    }

    if (uniq_only + dup_grps != res.n_runs || st.n_tok - res.n_runs != dup_drop) {
        ++err;
    }

    sum->total_tokens += st.n_tok;
    sum->total_bytes += st.buf_len;
    sum->total_runs += res.n_runs;
    sum->unique_only += uniq_only;
    sum->dup_groups += dup_grps;
    sum->dup_dropped += dup_drop;
    sum->max_run = max_r;
    sum->hist_short += h_short;
    sum->hist_med += h_med;
    sum->hist_long += h_long;
    sum->verify_err += err;
    sum->h = h;

    free(res.run_rep);
    free(res.run_cnt);
    free(st.buf);
    free(st.tok_off);
    free(st.tok_len);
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
    int64_t total_streams = (int64_t)BASE_STREAMS * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t i = 0; i < total_streams; ++i) {
        process_stream(i, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, total_streams);
    hf = fnv_i64(hf, sum.total_tokens);
    hf = fnv_i64(hf, sum.total_bytes);
    hf = fnv_i64(hf, sum.total_runs);
    hf = fnv_i64(hf, sum.unique_only);
    hf = fnv_i64(hf, sum.dup_groups);
    hf = fnv_i64(hf, sum.dup_dropped);
    hf = fnv_i64(hf, sum.max_run);

    int64_t ok = (sum.verify_err == 0 && sum.total_tokens > 0 && sum.total_runs > 0 &&
                  sum.unique_only > 0 && sum.dup_groups > 0 &&
                  sum.unique_only + sum.dup_groups == sum.total_runs &&
                  sum.total_tokens - sum.total_runs == sum.dup_dropped)
                     ? 1
                     : 0;

    printf(
        "coreutils_uniq_runlen scale=%" PRId64 " streams=%" PRId64
        " tokens=%" PRId64 " bytes=%" PRId64 " runs=%" PRId64
        " uniq_u=%" PRId64 " dup_d=%" PRId64 " dropped=%" PRId64
        " max_run=%" PRId64 " hist=%" PRId64 "/%" PRId64 "/%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_streams,
        sum.total_tokens,
        sum.total_bytes,
        sum.total_runs,
        sum.unique_only,
        sum.dup_groups,
        sum.dup_dropped,
        sum.max_run,
        sum.hist_short,
        sum.hist_med,
        sum.hist_long,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
