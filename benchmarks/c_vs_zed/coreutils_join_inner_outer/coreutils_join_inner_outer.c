/*
 * Sorted Relational Join (Inner + Left-Unpaired `-a 1`) over Two 100,000-Row
 * Keyed Synthetic Tables (Strict C99 Reference).
 *
 * Bit-exact C99 counterpart to `coreutils_join_inner_outer.zed`.
 * Build: gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
 *            coreutils_join_inner_outer.c -o coreutils_join_inner_outer_c -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_ROWS = 100000,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_LEFT = 173205081,
    SEED_RIGHT = 271828183,
    EMPTY_V1 = -1,
    EMPTY_V2 = -999999,
    TAG_INNER = 1,
    TAG_LEFT_UNPAIRED = 2
};

typedef struct {
    int64_t n_rows;
    int64_t *keys;
    int64_t *val1;
    int64_t *val2;
} KeyedTable;

typedef struct {
    int64_t out_rows;
    int64_t matched_rows;
    int64_t left_matched;
    int64_t right_matched;
    int64_t unpaired_left;
    int64_t unpaired_right;
    int64_t groups;
    int64_t max_group;
    uint64_t hash;
} JoinStats;

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & (int64_t)M31;
}

static inline uint64_t fnv_init(void) {
    return 14695981039346656037ULL;
}

static inline uint64_t fnv_byte(uint64_t h, uint8_t b) {
    h ^= (uint64_t)b;
    return h * 1099511628211ULL;
}

static inline uint64_t fnv_u32(uint64_t h, int64_t v) {
    uint32_t u = (uint32_t)v;
    h = fnv_byte(h, (uint8_t)(u & 255u));
    h = fnv_byte(h, (uint8_t)((u >> 8) & 255u));
    h = fnv_byte(h, (uint8_t)((u >> 16) & 255u));
    h = fnv_byte(h, (uint8_t)((u >> 24) & 255u));
    return h;
}

static inline uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h = fnv_byte(h, (uint8_t)((u >> (k * 8)) & 255u));
    }
    return h;
}

static inline uint64_t hash_row(
    uint64_t h,
    int64_t tag,
    int64_t key,
    int64_t lv1,
    int64_t lv2,
    int64_t rv1,
    int64_t rv2
) {
    h = fnv_byte(h, (uint8_t)(tag & 255));
    h = fnv_u32(h, key);
    h = fnv_u32(h, lv1);
    h = fnv_u32(h, lv2);
    h = fnv_u32(h, rv1);
    h = fnv_u32(h, rv2);
    return h;
}

static KeyedTable gen_table(int64_t n_rows, int64_t seed0, int64_t side_tag) {
    KeyedTable t;
    t.n_rows = n_rows;
    t.keys = (int64_t *)calloc((size_t)n_rows, sizeof(int64_t));
    t.val1 = (int64_t *)calloc((size_t)n_rows, sizeof(int64_t));
    t.val2 = (int64_t *)calloc((size_t)n_rows, sizeof(int64_t));
    if (!t.keys || !t.val1 || !t.val2) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t s = seed0;
    int64_t cur_key = 100;
    int64_t run_len = 0;
    int64_t dup_thresh = (side_tag == 0) ? 22 : 24;

    for (int64_t i = 0; i < n_rows; i++) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        int64_t r = (s1 >> 8) % 100;
        if (i == 0) {
            run_len = 1;
        } else if (r < dup_thresh && run_len < 4) {
            run_len += 1;
        } else {
            int64_t step = 1 + ((s1 >> 16) % 3);
            cur_key += step;
            run_len = 1;
        }
        t.keys[i] = cur_key;
        t.val1[i] = ((s1 >> 4) % 100000) - 50000 + side_tag * 17;
        t.val2[i] = ((s2 >> 4) % 200000) + side_tag * 31;
        s = s2;
    }

    return t;
}

static void free_table(KeyedTable *t) {
    free(t->keys);
    free(t->val1);
    free(t->val2);
    t->keys = NULL;
    t->val1 = NULL;
    t->val2 = NULL;
}

static int64_t check_sorted(const KeyedTable *t) {
    int64_t errs = 0;
    for (int64_t i = 1; i < t->n_rows; i++) {
        if (t->keys[i] < t->keys[i - 1]) {
            errs += 1;
        }
    }
    return errs;
}

static JoinStats run_join(
    const KeyedTable *left,
    const KeyedTable *right,
    int include_left_unpaired,
    uint64_t h0
) {
    JoinStats st;
    memset(&st, 0, sizeof(st));
    uint64_t h = h0;

    int64_t i = 0;
    int64_t j = 0;
    int64_t nl = left->n_rows;
    int64_t nr = right->n_rows;

    while (i < nl && j < nr) {
        int64_t lk = left->keys[i];
        int64_t rk = right->keys[j];
        if (lk < rk) {
            st.unpaired_left += 1;
            if (include_left_unpaired != 0) {
                st.out_rows += 1;
                h = hash_row(
                    h,
                    TAG_LEFT_UNPAIRED,
                    lk,
                    left->val1[i],
                    left->val2[i],
                    EMPTY_V1,
                    EMPTY_V2
                );
            }
            i += 1;
        } else if (lk > rk) {
            st.unpaired_right += 1;
            j += 1;
        } else {
            int64_t i_end = i + 1;
            while (i_end < nl && left->keys[i_end] == lk) {
                i_end += 1;
            }
            int64_t j_end = j + 1;
            while (j_end < nr && right->keys[j_end] == rk) {
                j_end += 1;
            }
            int64_t l_cnt = i_end - i;
            int64_t r_cnt = j_end - j;
            int64_t prod = l_cnt * r_cnt;

            st.groups += 1;
            st.left_matched += l_cnt;
            st.right_matched += r_cnt;
            st.matched_rows += prod;
            st.out_rows += prod;
            if (prod > st.max_group) {
                st.max_group = prod;
            }

            for (int64_t p = i; p < i_end; p++) {
                int64_t lv1 = left->val1[p];
                int64_t lv2 = left->val2[p];
                for (int64_t q = j; q < j_end; q++) {
                    h = hash_row(
                        h,
                        TAG_INNER,
                        lk,
                        lv1,
                        lv2,
                        right->val1[q],
                        right->val2[q]
                    );
                }
            }

            i = i_end;
            j = j_end;
        }
    }

    while (i < nl) {
        st.unpaired_left += 1;
        if (include_left_unpaired != 0) {
            st.out_rows += 1;
            h = hash_row(
                h,
                TAG_LEFT_UNPAIRED,
                left->keys[i],
                left->val1[i],
                left->val2[i],
                EMPTY_V1,
                EMPTY_V2
            );
        }
        i += 1;
    }

    if (j < nr) {
        st.unpaired_right += (nr - j);
    }

    st.hash = h;
    return st;
}

static int64_t parse_pos_int(const char *s) {
    if (!s || s[0] == '\0') {
        return 0;
    }
    int64_t a = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d < 0 || d > 9 || a > 1000000) {
            return 0;
        }
        a = a * 10 + d;
    }
    return (a > 0 && a <= 1000000) ? a : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return (v > 0) ? v : 1;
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
    int64_t n_rows = (int64_t)BASE_ROWS * scale;

    KeyedTable left = gen_table(n_rows, SEED_LEFT, 0);
    KeyedTable right = gen_table(n_rows, SEED_RIGHT, 1);

    int64_t order_err = check_sorted(&left) + check_sorted(&right);

    JoinStats inner = run_join(&left, &right, 0, fnv_init());
    JoinStats outer = run_join(&left, &right, 1, inner.hash);

    int inv_ok =
        (order_err == 0) &&
        (inner.matched_rows == outer.matched_rows) &&
        (inner.out_rows == inner.matched_rows) &&
        (outer.out_rows == outer.matched_rows + outer.unpaired_left) &&
        (inner.groups == outer.groups) &&
        (inner.max_group == outer.max_group) &&
        (inner.left_matched == outer.left_matched) &&
        (inner.right_matched == outer.right_matched) &&
        (inner.unpaired_left == outer.unpaired_left) &&
        (inner.unpaired_right == outer.unpaired_right) &&
        (outer.left_matched + outer.unpaired_left == n_rows) &&
        (outer.right_matched + outer.unpaired_right == n_rows) &&
        (inner.matched_rows > 0) &&
        (outer.unpaired_left > 0) &&
        (outer.unpaired_right > 0);

    uint64_t hf = outer.hash;
    hf = fnv_i64(hf, scale);
    hf = fnv_i64(hf, n_rows);
    hf = fnv_i64(hf, n_rows);
    hf = fnv_i64(hf, inner.out_rows);
    hf = fnv_i64(hf, outer.out_rows);
    hf = fnv_i64(hf, outer.left_matched);
    hf = fnv_i64(hf, outer.right_matched);
    hf = fnv_i64(hf, outer.unpaired_left);
    hf = fnv_i64(hf, outer.unpaired_right);
    hf = fnv_i64(hf, outer.groups);
    hf = fnv_i64(hf, outer.max_group);

    printf(
        "coreutils_join_inner_outer scale=%lld left_rows=%lld right_rows=%lld"
        " inner_rows=%lld outer_rows=%lld left_matched=%lld right_matched=%lld"
        " unpaired_left=%lld unpaired_right=%lld groups=%lld max_group=%lld"
        " ok=%d checksum=%016llx\n",
        (long long)scale,
        (long long)n_rows,
        (long long)n_rows,
        (long long)inner.out_rows,
        (long long)outer.out_rows,
        (long long)outer.left_matched,
        (long long)outer.right_matched,
        (long long)outer.unpaired_left,
        (long long)outer.unpaired_right,
        (long long)outer.groups,
        (long long)outer.max_group,
        inv_ok ? 1 : 0,
        (unsigned long long)hf
    );

    free_table(&left);
    free_table(&right);

    return inv_ok ? 0 : 1;
}
