/*
 * Optimal Raggedness-Minimizing Paragraph Formatting (GNU fmt / Knuth-Plass DP)
 * with 4-Class Fitness Demerits, Sentence-Break Bonuses, Greedy Baseline & Verifier (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_fmt_knuth_plass.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_PARAGRAPHS = 800,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 271828183,
    SEED_STRIDE = 31415927,
    FITNESS_CLASSES = 4,
    FITNESS_DEMERIT = 3000,
    OVERFULL_PENALTY = 100000,
    WIDOW_PENALTY = 1500,
    NON_SENT_PENALTY = 200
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
    int64_t n_words;
    int64_t goal_width;
    int64_t max_width;
    int64_t *w_len;
    int64_t *sent_end;
    int64_t *pref_len;
    int64_t *pref_sent;
} Paragraph;

typedef struct {
    int64_t n_lines;
    int64_t opt_cost;
    int64_t *line_start;
    int64_t *line_end;
    int64_t *line_cls;
} FmtSolution;

typedef struct {
    int64_t total_words;
    int64_t total_opt_lines;
    int64_t total_greedy_lines;
    int64_t total_sent_breaks;
    int64_t total_overfull;
    int64_t total_opt_cost;
    int64_t total_greedy_cost;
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

static int64_t abs_i64(int64_t x) {
    return x < 0 ? -x : x;
}

static int64_t line_width(const Paragraph *p, int64_t j, int64_t i) {
    int64_t words_len = p->pref_len[i] - p->pref_len[j];
    int64_t gaps = (i - j) - 1;
    int64_t extra_sent = p->pref_sent[i - 1] - p->pref_sent[j];
    return words_len + gaps + extra_sent;
}

static int64_t fitness_class(int64_t w, int64_t goal) {
    if (w > goal) {
        return 0;
    }
    if (w >= goal - 6) {
        return 1;
    }
    if (w >= goal - 14) {
        return 2;
    }
    return 3;
}

static int64_t compute_line_cost(
    int64_t w,
    int64_t goal,
    int64_t max_w,
    int64_t is_last,
    int64_t n_on_line,
    int64_t total_words,
    int64_t ends_sent
) {
    if (w > max_w) {
        int64_t d = w - max_w;
        return (int64_t)OVERFULL_PENALTY + d * d;
    }
    if (is_last) {
        if (w > goal) {
            int64_t d = w - goal;
            return 20 * d * d * d;
        }
        if (n_on_line == 1 && total_words > 1) {
            return (int64_t)WIDOW_PENALTY;
        }
        return 0;
    }
    int64_t base = 0;
    if (w > goal) {
        int64_t d = w - goal;
        base = 20 * d * d * d;
    } else {
        int64_t d = goal - w;
        base = d * d * d;
    }
    return base + (ends_sent == 0 ? (int64_t)NON_SENT_PENALTY : 0);
}

static Paragraph gen_paragraph(int64_t p_idx) {
    int64_t n_words = 80 + (p_idx % 5) * 30;
    int64_t wp = p_idx % 4;
    int64_t goal_width = 60;
    int64_t max_width = 65;
    if (wp == 1) {
        goal_width = 70;
        max_width = 75;
    } else if (wp == 2) {
        goal_width = 72;
        max_width = 80;
    } else if (wp == 3) {
        goal_width = 76;
        max_width = 84;
    }

    int64_t *w_len = (int64_t *)calloc((size_t)n_words, sizeof(int64_t));
    int64_t *sent_end = (int64_t *)calloc((size_t)n_words, sizeof(int64_t));
    int64_t *pref_len = (int64_t *)calloc((size_t)(n_words + 1), sizeof(int64_t));
    int64_t *pref_sent = (int64_t *)calloc((size_t)(n_words + 1), sizeof(int64_t));

    int64_t s = lcg_next((SEED_BASE + p_idx * SEED_STRIDE) & M31);
    for (int64_t i = 0; i < n_words; ++i) {
        s = lcg_next(s);
        int64_t r = (s >> 8) % 100;
        int64_t len = 0;
        if (r < 20) {
            len = 2 + ((s >> 16) % 2);
        } else if (r < 55) {
            len = 4 + ((s >> 16) % 3);
        } else if (r < 85) {
            len = 7 + ((s >> 16) % 4);
        } else if (r < 98) {
            len = 11 + ((s >> 16) % 5);
        } else {
            len = (((s >> 22) & 3) == 0) ? (max_width + 3) : (16 + ((s >> 16) % 6));
        }
        int64_t se = (i == n_words - 1 || ((s >> 20) % 11) == 0) ? 1 : 0;
        w_len[i] = len;
        sent_end[i] = se;
        pref_len[i + 1] = pref_len[i] + len;
        pref_sent[i + 1] = pref_sent[i] + se;
    }

    Paragraph p;
    p.n_words = n_words;
    p.goal_width = goal_width;
    p.max_width = max_width;
    p.w_len = w_len;
    p.sent_end = sent_end;
    p.pref_len = pref_len;
    p.pref_sent = pref_sent;
    return p;
}

static FmtSolution solve_knuth_plass(const Paragraph *p) {
    int64_t n = p->n_words;
    int64_t states = (n + 1) * FITNESS_CLASSES;
    int64_t *dp = (int64_t *)malloc((size_t)states * sizeof(int64_t));
    int64_t *parent_j = (int64_t *)malloc((size_t)states * sizeof(int64_t));
    int64_t *parent_c = (int64_t *)malloc((size_t)states * sizeof(int64_t));

    for (int64_t k = 0; k < states; ++k) {
        dp[k] = INF_COST;
        parent_j[k] = -1;
        parent_c[k] = -1;
    }
    dp[1] = 0;

    for (int64_t i = 1; i <= n; ++i) {
        int64_t is_last = (i == n) ? 1 : 0;
        int64_t ends_sent = p->sent_end[i - 1];
        for (int64_t k = 0; k < i; ++k) {
            int64_t j = i - 1 - k;
            int64_t w = line_width(p, j, i);
            if (k > 0 && w > p->max_width) {
                break;
            }
            int64_t cls = fitness_class(w, p->goal_width);
            int64_t lc = compute_line_cost(
                w, p->goal_width, p->max_width, is_last, i - j, n, ends_sent
            );
            int64_t dst = i * FITNESS_CLASSES + cls;
            int64_t cur_best = dp[dst];
            int64_t best_j = parent_j[dst];
            int64_t best_pc = parent_c[dst];
            for (int64_t pc = 0; pc < FITNESS_CLASSES; ++pc) {
                int64_t prev = dp[j * FITNESS_CLASSES + pc];
                if (prev < INF_COST) {
                    int64_t dem = (j > 0 && abs_i64(cls - pc) > 1) ? (int64_t)FITNESS_DEMERIT : 0;
                    int64_t cand = prev + lc + dem;
                    if (cand < cur_best) {
                        cur_best = cand;
                        best_j = j;
                        best_pc = pc;
                    }
                }
            }
            dp[dst] = cur_best;
            parent_j[dst] = best_j;
            parent_c[dst] = best_pc;
        }
    }

    int64_t best_cls = 0;
    int64_t opt_cost = dp[n * FITNESS_CLASSES];
    for (int64_t c = 1; c < FITNESS_CLASSES; ++c) {
        int64_t v = dp[n * FITNESS_CLASSES + c];
        if (v < opt_cost) {
            opt_cost = v;
            best_cls = c;
        }
    }

    int64_t *rev_s = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *rev_e = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t *rev_c = (int64_t *)malloc((size_t)n * sizeof(int64_t));
    int64_t count = 0;
    int64_t ci = n;
    int64_t cc = best_cls;
    while (ci > 0 && count < n) {
        int64_t pj = parent_j[ci * FITNESS_CLASSES + cc];
        int64_t pc = parent_c[ci * FITNESS_CLASSES + cc];
        if (pj < 0) {
            break;
        }
        rev_s[count] = pj;
        rev_e[count] = ci;
        rev_c[count] = cc;
        count += 1;
        ci = pj;
        cc = pc;
    }

    int64_t *ls = (int64_t *)malloc((size_t)(count > 0 ? count : 1) * sizeof(int64_t));
    int64_t *le = (int64_t *)malloc((size_t)(count > 0 ? count : 1) * sizeof(int64_t));
    int64_t *lc_arr = (int64_t *)malloc((size_t)(count > 0 ? count : 1) * sizeof(int64_t));
    for (int64_t k = 0; k < count; ++k) {
        int64_t ridx = count - 1 - k;
        ls[k] = rev_s[ridx];
        le[k] = rev_e[ridx];
        lc_arr[k] = rev_c[ridx];
    }

    free(dp);
    free(parent_j);
    free(parent_c);
    free(rev_s);
    free(rev_e);
    free(rev_c);

    FmtSolution sol;
    sol.n_lines = count;
    sol.opt_cost = opt_cost;
    sol.line_start = ls;
    sol.line_end = le;
    sol.line_cls = lc_arr;
    return sol;
}

static void run_greedy_baseline(const Paragraph *p, int64_t *out_lines, int64_t *out_cost) {
    int64_t n = p->n_words;
    int64_t j = 0;
    int64_t lines = 0;
    int64_t total_cost = 0;
    int64_t prev_cls = 1;
    while (j < n) {
        int64_t i = j + 1;
        while (i < n && line_width(p, j, i + 1) <= p->goal_width) {
            i += 1;
        }
        int64_t w = line_width(p, j, i);
        int64_t cls = fitness_class(w, p->goal_width);
        int64_t is_last = (i == n) ? 1 : 0;
        int64_t lc = compute_line_cost(
            w, p->goal_width, p->max_width, is_last, i - j, n, p->sent_end[i - 1]
        );
        int64_t dem = (lines > 0 && abs_i64(cls - prev_cls) > 1) ? (int64_t)FITNESS_DEMERIT : 0;
        total_cost += lc + dem;
        prev_cls = cls;
        lines += 1;
        j = i;
    }
    *out_lines = lines;
    *out_cost = total_cost;
}

static void process_paragraph(int64_t p_idx, BenchSummary *sum) {
    Paragraph p = gen_paragraph(p_idx);
    FmtSolution sol = solve_knuth_plass(&p);
    int64_t greedy_lines = 0;
    int64_t greedy_cost = 0;
    run_greedy_baseline(&p, &greedy_lines, &greedy_cost);

    int64_t err = 0;
    if (sol.n_lines <= 0 || sol.line_start[0] != 0 || sol.line_end[sol.n_lines - 1] != p.n_words) {
        err += 1;
    }

    int64_t recheck = 0;
    int64_t prev_cls = 1;
    int64_t sent_breaks = 0;
    int64_t overfull = 0;
    U64 h = sum->h;
    h = fnv_i64(h, p.n_words);
    h = fnv_i64(h, p.goal_width);
    h = fnv_i64(h, sol.n_lines);
    h = fnv_i64(h, sol.opt_cost);
    h = fnv_i64(h, greedy_cost);

    for (int64_t k = 0; k < sol.n_lines; ++k) {
        int64_t s = sol.line_start[k];
        int64_t e = sol.line_end[k];
        int64_t c = sol.line_cls[k];
        if (s >= e || (k > 0 && s != sol.line_end[k - 1])) {
            err += 1;
        }
        int64_t w = line_width(&p, s, e);
        if (e - s > 1 && w > p.max_width) {
            err += 1;
        }
        if (w > p.max_width) {
            overfull += 1;
        }
        int64_t ends_sent = p.sent_end[e - 1];
        if (k + 1 < sol.n_lines && ends_sent == 1) {
            sent_breaks += 1;
        }
        int64_t exp_cls = fitness_class(w, p.goal_width);
        if (exp_cls != c) {
            err += 1;
        }
        int64_t is_last = (k + 1 == sol.n_lines) ? 1 : 0;
        int64_t lc = compute_line_cost(
            w, p.goal_width, p.max_width, is_last, e - s, p.n_words, ends_sent
        );
        int64_t dem = (k > 0 && abs_i64(c - prev_cls) > 1) ? (int64_t)FITNESS_DEMERIT : 0;
        recheck += lc + dem;
        prev_cls = c;
        h = fnv_i64(h, s * 1024 + e);
        h = fnv_i64(h, w * 8 + c);
    }

    if (recheck != sol.opt_cost || sol.opt_cost > greedy_cost) {
        err += 1;
    }

    sum->total_words += p.n_words;
    sum->total_opt_lines += sol.n_lines;
    sum->total_greedy_lines += greedy_lines;
    sum->total_sent_breaks += sent_breaks;
    sum->total_overfull += overfull;
    sum->total_opt_cost += sol.opt_cost;
    sum->total_greedy_cost += greedy_cost;
    sum->verify_err += err;
    sum->h = h;

    free(p.w_len);
    free(p.sent_end);
    free(p.pref_len);
    free(p.pref_sent);
    free(sol.line_start);
    free(sol.line_end);
    free(sol.line_cls);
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
    int64_t total_paragraphs = (int64_t)BASE_PARAGRAPHS * scale;

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t i = 0; i < total_paragraphs; ++i) {
        process_paragraph(i, &sum);
    }

    int64_t saved = sum.total_greedy_cost - sum.total_opt_cost;
    U64 hf = sum.h;
    hf = fnv_i64(hf, total_paragraphs);
    hf = fnv_i64(hf, sum.total_words);
    hf = fnv_i64(hf, sum.total_opt_lines);
    hf = fnv_i64(hf, sum.total_greedy_lines);
    hf = fnv_i64(hf, sum.total_sent_breaks);
    hf = fnv_i64(hf, sum.total_overfull);
    hf = fnv_i64(hf, sum.total_opt_cost);
    hf = fnv_i64(hf, saved);

    int64_t ok = (sum.verify_err == 0 && sum.total_opt_lines > 0 && saved > 0) ? 1 : 0;

    printf(
        "coreutils_fmt_knuth_plass scale=%" PRId64 " paragraphs=%" PRId64
        " words=%" PRId64 " opt_lines=%" PRId64 " greedy_lines=%" PRId64
        " sent_breaks=%" PRId64 " overfull=%" PRId64 " opt_cost=%" PRId64
        " greedy_cost=%" PRId64 " saved=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_paragraphs,
        sum.total_words,
        sum.total_opt_lines,
        sum.total_greedy_lines,
        sum.total_sent_breaks,
        sum.total_overfull,
        sum.total_opt_cost,
        sum.total_greedy_cost,
        saved,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    return ok ? 0 : 1;
}
