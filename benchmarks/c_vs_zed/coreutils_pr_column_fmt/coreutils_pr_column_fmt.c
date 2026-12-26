/*
 * Coreutils `pr` + `expand` + `fmt` Multi-Column Pagination, Tab Expansion,
 * and Greedy/DP Line-Wrapping Formatter Benchmark (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_pr_column_fmt.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_DOCS = 1200,
    MAX_RAW_BYTES = 16384,
    MAX_EXP_BYTES = 24576,
    MAX_WORDS = 512,
    MAX_FMT_LINES = 1024,
    MAX_FMT_BYTES = 32768,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 415926535,
    SEED_STRIDE = 27182819,
    OVERFULL_PENALTY = 100000,
    NON_SENT_PENALTY = 150
};

static const int64_t INF_COST = 1000000000000000LL;
static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t tab_width;
    int64_t n_cols;
    int64_t col_gap;
    int64_t page_width;
    int64_t col_width;
    int64_t goal_width;
    int64_t page_body_lines;
    int64_t across_mode;
    int64_t n_raw_lines;
} DocConfig;

typedef struct {
    int64_t total_raw_bytes;
    int64_t total_exp_bytes;
    int64_t total_tabs;
    int64_t total_paragraphs;
    int64_t total_words;
    int64_t total_dp_lines;
    int64_t total_greedy_lines;
    int64_t total_pages;
    int64_t total_out_bytes;
    int64_t total_clipped;
    int64_t total_dp_cost;
    int64_t total_greedy_cost;
    int64_t verify_err;
    U64 h;
} BenchSummary;

typedef struct {
    int64_t *raw_buf;
    int64_t *exp_buf;
    int64_t *fmt_buf;
    int64_t *fmt_off;
    int64_t *fmt_len;
    int64_t *w_start;
    int64_t *w_len;
    int64_t *w_sent;
    int64_t *pref_len;
    int64_t *pref_sent;
    int64_t *dp;
    int64_t *parent;
    int64_t *rev_s;
    int64_t *rev_e;
    int64_t *opt_s;
    int64_t *opt_e;
} Scratch;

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

static DocConfig make_doc_config(int64_t doc_idx) {
    DocConfig cfg;
    cfg.tab_width = (doc_idx & 1) == 0 ? 8 : 4;
    cfg.n_cols = 2 + (doc_idx % 3);
    cfg.col_gap = 2 + (doc_idx & 1);
    cfg.page_width = 80 + (doc_idx % 3) * 16;
    cfg.col_width = (cfg.page_width - (cfg.n_cols - 1) * cfg.col_gap) / cfg.n_cols;
    int64_t goal_raw = (cfg.col_width * 93) / 100;
    if (goal_raw < 12) {
        cfg.goal_width = 12;
    } else if (goal_raw >= cfg.col_width) {
        cfg.goal_width = cfg.col_width - 1;
    } else {
        cfg.goal_width = goal_raw;
    }
    cfg.page_body_lines = 16 + ((doc_idx / 3) % 3) * 4;
    cfg.across_mode = (doc_idx >> 1) & 1;
    cfg.n_raw_lines = 24 + ((doc_idx * 7) % 25);
    return cfg;
}

static int64_t gen_raw_doc(int64_t doc_idx, const DocConfig *cfg, int64_t *raw_buf) {
    int64_t s = lcg_next((SEED_BASE + doc_idx * SEED_STRIDE) & M31);
    int64_t pos = 0;

    for (int64_t line_i = 0; line_i < cfg->n_raw_lines; ++line_i) {
        s = lcg_next(s);
        int is_blank = (line_i > 0 && line_i + 1 < cfg->n_raw_lines && (line_i % 6) == 5);
        if (is_blank) {
            if (pos < MAX_RAW_BYTES) {
                raw_buf[pos++] = 10;
            }
            continue;
        }

        int64_t ind_kind = (s >> 8) & 7;
        if (ind_kind == 0) {
            if (pos < MAX_RAW_BYTES) {
                raw_buf[pos++] = 9;
            }
        } else if (ind_kind == 1) {
            for (int k = 0; k < 2 && pos < MAX_RAW_BYTES; ++k) {
                raw_buf[pos++] = 32;
            }
        } else if (ind_kind == 2) {
            for (int k = 0; k < 4 && pos < MAX_RAW_BYTES; ++k) {
                raw_buf[pos++] = 32;
            }
        }

        int64_t nw = 4 + ((s >> 12) % 7);
        for (int64_t wi = 0; wi < nw; ++wi) {
            if (wi > 0) {
                s = lcg_next(s);
                int64_t sep_r = (s >> 8) & 15;
                if (sep_r == 0) {
                    if (pos + 2 < MAX_RAW_BYTES) {
                        raw_buf[pos++] = 9;
                    }
                } else if (sep_r == 1) {
                    if (pos + 3 < MAX_RAW_BYTES) {
                        raw_buf[pos++] = 32;
                        raw_buf[pos++] = 32;
                    }
                } else {
                    if (pos + 2 < MAX_RAW_BYTES) {
                        raw_buf[pos++] = 32;
                    }
                }
            }

            s = lcg_next(s);
            int64_t wl = 2 + ((s >> 8) % 9);
            int has_punct = (((s >> 16) & 7) == 0);
            int64_t p_kind = (s >> 20) % 3;
            int64_t p_ch = p_kind == 0 ? 46 : (p_kind == 1 ? 33 : 63);

            for (int64_t ci = 0; ci < wl; ++ci) {
                s = lcg_next(s);
                int64_t ch_r = (s >> 8) % 32;
                int64_t ch = ch_r < 26
                    ? (97 + ch_r)
                    : (ch_r < 30 ? (48 + (ch_r - 26)) : (ch_r == 30 ? 45 : 95));
                if (pos + 4 < MAX_RAW_BYTES) {
                    raw_buf[pos++] = ch;
                }
            }
            if (has_punct && pos + 3 < MAX_RAW_BYTES) {
                raw_buf[pos++] = p_ch;
            }
        }

        if (pos < MAX_RAW_BYTES) {
            raw_buf[pos++] = 10;
        }
    }

    return pos;
}

static void expand_tabs(
    const int64_t *raw_buf,
    int64_t raw_len,
    int64_t tab_width,
    int64_t *exp_buf,
    int64_t *out_exp_len,
    int64_t *out_tabs,
    int64_t *out_tab_spaces
) {
    int64_t col = 0;
    int64_t epos = 0;
    int64_t tabs = 0;
    int64_t tab_spaces = 0;

    for (int64_t i = 0; i < raw_len; ++i) {
        int64_t b = raw_buf[i];
        if (b == 9) {
            int64_t sp = tab_width - (col % tab_width);
            for (int64_t k = 0; k < sp; ++k) {
                if (epos < MAX_EXP_BYTES) {
                    exp_buf[epos++] = 32;
                }
            }
            col += sp;
            tabs += 1;
            tab_spaces += sp;
        } else if (b == 10) {
            if (epos < MAX_EXP_BYTES) {
                exp_buf[epos++] = 10;
            }
            col = 0;
        } else {
            if (epos < MAX_EXP_BYTES) {
                exp_buf[epos++] = b;
            }
            col += 1;
        }
    }

    *out_exp_len = epos;
    *out_tabs = tabs;
    *out_tab_spaces = tab_spaces;
}

static int64_t para_line_width(const Scratch *sc, int64_t j, int64_t i) {
    int64_t words_len = sc->pref_len[i] - sc->pref_len[j];
    int64_t gaps = (i - j) - 1;
    int64_t extra_sent = sc->pref_sent[i - 1] - sc->pref_sent[j];
    return words_len + gaps + extra_sent;
}

static int64_t compute_line_cost(
    int64_t w,
    int64_t eff_goal,
    int64_t eff_max,
    int is_last,
    int64_t ends_sent
) {
    if (w > eff_max) {
        int64_t d = w - eff_max;
        return (int64_t)OVERFULL_PENALTY + d * d;
    }
    if (is_last) {
        if (w > eff_goal) {
            int64_t d = w - eff_goal;
            return 10 * d * d;
        }
        return 0;
    }
    int64_t d = eff_goal - w;
    return 10 * d * d + (ends_sent == 1 ? 0 : (int64_t)NON_SENT_PENALTY);
}

static void format_paragraph(
    const DocConfig *cfg,
    Scratch *sc,
    int64_t n_words,
    int64_t first_indent,
    int64_t para_idx,
    int64_t *fmt_lines,
    int64_t *fmt_pos,
    BenchSummary *sum
) {
    if (n_words <= 0) {
        return;
    }

    if (para_idx > 0 && *fmt_lines < MAX_FMT_LINES) {
        sc->fmt_off[*fmt_lines] = *fmt_pos;
        sc->fmt_len[*fmt_lines] = 0;
        *fmt_lines += 1;
    }

    int64_t max_ind = cfg->col_width / 4;
    int64_t indent = first_indent > max_ind ? max_ind : first_indent;
    int64_t eff_max = cfg->col_width - indent;
    int64_t eff_goal_raw = cfg->goal_width - indent;
    int64_t eff_goal = eff_goal_raw < 8
        ? 8
        : (eff_goal_raw >= eff_max ? eff_max - 1 : eff_goal_raw);

    sc->pref_len[0] = 0;
    sc->pref_sent[0] = 0;
    for (int64_t i = 0; i < n_words; ++i) {
        sc->pref_len[i + 1] = sc->pref_len[i] + sc->w_len[i];
        sc->pref_sent[i + 1] = sc->pref_sent[i] + sc->w_sent[i];
    }

    /* Greedy fmt baseline */
    int64_t greedy_lines = 0;
    int64_t greedy_cost = 0;
    int64_t gj = 0;
    while (gj < n_words) {
        int64_t gi = gj + 1;
        while (gi < n_words && para_line_width(sc, gj, gi + 1) <= eff_max) {
            gi += 1;
        }
        int64_t w = para_line_width(sc, gj, gi);
        greedy_cost += compute_line_cost(w, eff_goal, eff_max, gi == n_words, sc->w_sent[gi - 1]);
        greedy_lines += 1;
        gj = gi;
    }

    /* DP optimal fmt */
    sc->dp[0] = 0;
    sc->parent[0] = -1;
    for (int64_t i = 1; i <= n_words; ++i) {
        sc->dp[i] = INF_COST;
        sc->parent[i] = -1;
        for (int64_t k = 0; k < i; ++k) {
            int64_t j = i - 1 - k;
            int64_t w = para_line_width(sc, j, i);
            if (k > 0 && w > eff_max) {
                break;
            }
            int64_t lc = compute_line_cost(w, eff_goal, eff_max, i == n_words, sc->w_sent[i - 1]);
            if (sc->dp[j] < INF_COST) {
                int64_t cand = sc->dp[j] + lc;
                if (cand < sc->dp[i]) {
                    sc->dp[i] = cand;
                    sc->parent[i] = j;
                }
            }
        }
    }

    int64_t opt_cost = sc->dp[n_words];
    int64_t rcnt = 0;
    int64_t cur = n_words;
    while (cur > 0 && rcnt < n_words) {
        int64_t pj = sc->parent[cur];
        if (pj < 0) {
            break;
        }
        sc->rev_s[rcnt] = pj;
        sc->rev_e[rcnt] = cur;
        rcnt += 1;
        cur = pj;
    }

    for (int64_t k = 0; k < rcnt; ++k) {
        sc->opt_s[k] = sc->rev_s[rcnt - 1 - k];
        sc->opt_e[k] = sc->rev_e[rcnt - 1 - k];
    }

    /* Verify DP reconstruction & materialize lines */
    int64_t recheck_cost = 0;
    int64_t perr = (cur != 0 || opt_cost > greedy_cost) ? 1 : 0;
    for (int64_t l = 0; l < rcnt; ++l) {
        int64_t s = sc->opt_s[l];
        int64_t e = sc->opt_e[l];
        int64_t w = para_line_width(sc, s, e);
        recheck_cost += compute_line_cost(w, eff_goal, eff_max, l + 1 == rcnt, sc->w_sent[e - 1]);

        if (*fmt_lines < MAX_FMT_LINES) {
            int64_t start_pos = *fmt_pos;
            for (int64_t k = 0; k < indent; ++k) {
                if (*fmt_pos < MAX_FMT_BYTES) {
                    sc->fmt_buf[*fmt_pos] = 32;
                    *fmt_pos += 1;
                }
            }
            for (int64_t wi = s; wi < e; ++wi) {
                if (wi > s) {
                    if (*fmt_pos < MAX_FMT_BYTES) {
                        sc->fmt_buf[*fmt_pos] = 32;
                        *fmt_pos += 1;
                    }
                    if (sc->w_sent[wi - 1] == 1 && *fmt_pos < MAX_FMT_BYTES) {
                        sc->fmt_buf[*fmt_pos] = 32;
                        *fmt_pos += 1;
                    }
                }
                int64_t ws = sc->w_start[wi];
                int64_t wl = sc->w_len[wi];
                for (int64_t ci = 0; ci < wl; ++ci) {
                    if (*fmt_pos < MAX_FMT_BYTES) {
                        sc->fmt_buf[*fmt_pos] = sc->exp_buf[ws + ci];
                        *fmt_pos += 1;
                    }
                }
            }
            sc->fmt_off[*fmt_lines] = start_pos;
            sc->fmt_len[*fmt_lines] = *fmt_pos - start_pos;
            *fmt_lines += 1;
        }
    }

    if (recheck_cost != opt_cost) {
        perr += 1;
    }

    sum->total_paragraphs += 1;
    sum->total_words += n_words;
    sum->total_dp_lines += rcnt;
    sum->total_greedy_lines += greedy_lines;
    sum->total_dp_cost += opt_cost;
    sum->total_greedy_cost += greedy_cost;
    sum->verify_err += perr;
}

static void process_doc(int64_t doc_idx, Scratch *sc, BenchSummary *sum) {
    DocConfig cfg = make_doc_config(doc_idx);
    int64_t raw_len = gen_raw_doc(doc_idx, &cfg, sc->raw_buf);

    int64_t exp_len = 0;
    int64_t tabs = 0;
    int64_t tab_spaces = 0;
    expand_tabs(sc->raw_buf, raw_len, cfg.tab_width, sc->exp_buf, &exp_len, &tabs, &tab_spaces);

    if (exp_len != raw_len - tabs + tab_spaces) {
        sum->verify_err += 1;
    }

    /* Split expanded text into paragraphs and format each */
    int64_t fmt_lines = 0;
    int64_t fmt_pos = 0;
    int64_t para_idx = 0;
    int64_t n_words = 0;
    int64_t first_indent = 0;
    int64_t pos = 0;

    while (pos < exp_len) {
        int64_t line_start = pos;
        while (pos < exp_len && sc->exp_buf[pos] != 10) {
            pos += 1;
        }
        int64_t line_end = pos;
        if (pos < exp_len && sc->exp_buf[pos] == 10) {
            pos += 1;
        }

        int64_t lead = 0;
        while (line_start + lead < line_end && sc->exp_buf[line_start + lead] == 32) {
            lead += 1;
        }

        if (line_start + lead == line_end) {
            if (n_words > 0) {
                format_paragraph(
                    &cfg, sc, n_words, first_indent, para_idx, &fmt_lines, &fmt_pos, sum
                );
                para_idx += 1;
                n_words = 0;
                first_indent = 0;
            }
            continue;
        }

        if (n_words == 0) {
            first_indent = lead;
        }

        int64_t p = line_start + lead;
        while (p < line_end) {
            while (p < line_end && sc->exp_buf[p] == 32) {
                p += 1;
            }
            if (p >= line_end) {
                break;
            }
            int64_t ws = p;
            while (p < line_end && sc->exp_buf[p] != 32) {
                p += 1;
            }
            int64_t wl = p - ws;
            if (n_words < MAX_WORDS) {
                int64_t last_b = sc->exp_buf[p - 1];
                sc->w_start[n_words] = ws;
                sc->w_len[n_words] = wl;
                sc->w_sent[n_words] = (last_b == 46 || last_b == 33 || last_b == 63) ? 1 : 0;
                n_words += 1;
            }
        }
    }

    if (n_words > 0) {
        format_paragraph(&cfg, sc, n_words, first_indent, para_idx, &fmt_lines, &fmt_pos, sum);
    }

    /* Multi-column pagination (`pr -N` / `pr -a -N`) */
    int64_t cap = cfg.page_body_lines * cfg.n_cols;
    int64_t n_pages = fmt_lines == 0 ? 1 : (fmt_lines + cap - 1) / cap;
    int64_t rendered_lines = 0;
    int64_t doc_out_bytes = 0;
    int64_t doc_clipped = 0;
    U64 h = sum->h;

    for (int64_t page = 0; page < n_pages; ++page) {
        int64_t base = page * cap;
        int64_t hdr_sig = (doc_idx * 131 + (page + 1) * 31 + n_pages * 7 + cfg.across_mode) & M31;
        h = fnv_i64(h, hdr_sig);
        doc_out_bytes += cfg.page_width + 3;

        for (int64_t r = 0; r < cfg.page_body_lines; ++r) {
            int64_t last_col = -1;
            for (int64_t c = 0; c < cfg.n_cols; ++c) {
                int64_t idx = cfg.across_mode == 0
                    ? (base + c * cfg.page_body_lines + r)
                    : (base + r * cfg.n_cols + c);
                if (idx < fmt_lines) {
                    last_col = c;
                }
            }

            int64_t row_mix = (page * 67 + r * 13 + 7) & M31;
            for (int64_t c = 0; c < cfg.n_cols; ++c) {
                int64_t idx = cfg.across_mode == 0
                    ? (base + c * cfg.page_body_lines + r)
                    : (base + r * cfg.n_cols + c);
                if (idx < fmt_lines) {
                    rendered_lines += 1;
                    int64_t off = sc->fmt_off[idx];
                    int64_t llen = sc->fmt_len[idx];
                    int64_t vis = llen > cfg.col_width ? cfg.col_width : llen;
                    doc_clipped += llen - vis;
                    for (int64_t bi = 0; bi < vis; ++bi) {
                        row_mix = (row_mix * 131 + sc->fmt_buf[off + bi]) & M31;
                    }
                    doc_out_bytes += vis;
                    if (c < last_col) {
                        int64_t pad = cfg.col_width - vis + cfg.col_gap;
                        doc_out_bytes += pad;
                        row_mix = (row_mix * 131 + pad + 32) & M31;
                    }
                } else if (c < last_col) {
                    int64_t pad = cfg.col_width + cfg.col_gap;
                    doc_out_bytes += pad;
                    row_mix = (row_mix * 131 + pad + 32) & M31;
                }
            }
            doc_out_bytes += 1;
            h = fnv_i64(h, row_mix);
        }
    }

    if (rendered_lines != fmt_lines) {
        sum->verify_err += 1;
    }

    sum->total_raw_bytes += raw_len;
    sum->total_exp_bytes += exp_len;
    sum->total_tabs += tabs;
    sum->total_pages += n_pages;
    sum->total_out_bytes += doc_out_bytes;
    sum->total_clipped += doc_clipped;
    sum->h = h;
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
    int64_t total_docs = (int64_t)BASE_DOCS * scale;

    Scratch sc;
    sc.raw_buf = (int64_t *)calloc((size_t)MAX_RAW_BYTES, sizeof(int64_t));
    sc.exp_buf = (int64_t *)calloc((size_t)MAX_EXP_BYTES, sizeof(int64_t));
    sc.fmt_buf = (int64_t *)calloc((size_t)MAX_FMT_BYTES, sizeof(int64_t));
    sc.fmt_off = (int64_t *)calloc((size_t)MAX_FMT_LINES, sizeof(int64_t));
    sc.fmt_len = (int64_t *)calloc((size_t)MAX_FMT_LINES, sizeof(int64_t));
    sc.w_start = (int64_t *)calloc((size_t)MAX_WORDS, sizeof(int64_t));
    sc.w_len = (int64_t *)calloc((size_t)MAX_WORDS, sizeof(int64_t));
    sc.w_sent = (int64_t *)calloc((size_t)MAX_WORDS, sizeof(int64_t));
    sc.pref_len = (int64_t *)calloc((size_t)(MAX_WORDS + 1), sizeof(int64_t));
    sc.pref_sent = (int64_t *)calloc((size_t)(MAX_WORDS + 1), sizeof(int64_t));
    sc.dp = (int64_t *)calloc((size_t)(MAX_WORDS + 1), sizeof(int64_t));
    sc.parent = (int64_t *)calloc((size_t)(MAX_WORDS + 1), sizeof(int64_t));
    sc.rev_s = (int64_t *)calloc((size_t)MAX_WORDS, sizeof(int64_t));
    sc.rev_e = (int64_t *)calloc((size_t)MAX_WORDS, sizeof(int64_t));
    sc.opt_s = (int64_t *)calloc((size_t)MAX_WORDS, sizeof(int64_t));
    sc.opt_e = (int64_t *)calloc((size_t)MAX_WORDS, sizeof(int64_t));

    if (!sc.raw_buf || !sc.exp_buf || !sc.fmt_buf || !sc.fmt_off || !sc.fmt_len
        || !sc.w_start || !sc.w_len || !sc.w_sent || !sc.pref_len || !sc.pref_sent
        || !sc.dp || !sc.parent || !sc.rev_s || !sc.rev_e || !sc.opt_s || !sc.opt_e) {
        return 1;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t d = 0; d < total_docs; ++d) {
        process_doc(d, &sc, &sum);
    }

    int64_t saved = sum.total_greedy_cost - sum.total_dp_cost;
    U64 hf = sum.h;
    hf = fnv_i64(hf, total_docs);
    hf = fnv_i64(hf, sum.total_raw_bytes);
    hf = fnv_i64(hf, sum.total_exp_bytes);
    hf = fnv_i64(hf, sum.total_tabs);
    hf = fnv_i64(hf, sum.total_paragraphs);
    hf = fnv_i64(hf, sum.total_words);
    hf = fnv_i64(hf, sum.total_dp_lines);
    hf = fnv_i64(hf, sum.total_greedy_lines);
    hf = fnv_i64(hf, sum.total_pages);
    hf = fnv_i64(hf, sum.total_out_bytes);
    hf = fnv_i64(hf, sum.total_clipped);
    hf = fnv_i64(hf, sum.total_dp_cost);
    hf = fnv_i64(hf, saved);

    int64_t ok = (sum.verify_err == 0 && sum.total_pages > 0 && saved > 0) ? 1 : 0;

    printf(
        "coreutils_pr_column_fmt scale=%" PRId64 " docs=%" PRId64
        " raw_bytes=%" PRId64 " exp_bytes=%" PRId64 " tabs=%" PRId64
        " paragraphs=%" PRId64 " words=%" PRId64 " dp_lines=%" PRId64
        " greedy_lines=%" PRId64 " pages=%" PRId64 " out_bytes=%" PRId64
        " clipped=%" PRId64 " dp_cost=%" PRId64 " greedy_cost=%" PRId64
        " saved=%" PRId64 " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_docs,
        sum.total_raw_bytes,
        sum.total_exp_bytes,
        sum.total_tabs,
        sum.total_paragraphs,
        sum.total_words,
        sum.total_dp_lines,
        sum.total_greedy_lines,
        sum.total_pages,
        sum.total_out_bytes,
        sum.total_clipped,
        sum.total_dp_cost,
        sum.total_greedy_cost,
        saved,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(sc.raw_buf);
    free(sc.exp_buf);
    free(sc.fmt_buf);
    free(sc.fmt_off);
    free(sc.fmt_len);
    free(sc.w_start);
    free(sc.w_len);
    free(sc.w_sent);
    free(sc.pref_len);
    free(sc.pref_sent);
    free(sc.dp);
    free(sc.parent);
    free(sc.rev_s);
    free(sc.rev_e);
    free(sc.opt_s);
    free(sc.opt_e);

    return ok ? 0 : 1;
}
