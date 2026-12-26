/*
 * Iterative Segment Tree + Fenwick BIT Benchmark (C99).
 *
 * Bit-exact C99 reference for `benchmarks/c_vs_zed/w97_fenwick_segtree/bench.zed`.
 * Maintains an iterative segment tree (range-sum + range-min) and a Fenwick
 * Binary Indexed Tree (range-sum) over N=65536 dynamic signed 64-bit elements,
 * executes 524,288 deterministic interleaved point updates and range-sum /
 * range-min queries, cross-checks BIT vs segment tree sums on every range-sum
 * query, and prints the exact deterministic checksum line.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    N_ELEMS = 65536,
    N_MASK = 65535,
    N_OPS = 524288,
};

static const int64_t RNG_MUL = 1103515245LL;
static const int64_t RNG_INC = 12345LL;
static const int64_t RNG_MASK = 2147483647LL;
static const int64_t M32 = 4294967295LL;
static const int64_t M48 = 281474976710655LL;
static const int64_t INF_VAL = 1000000000000LL;

static inline int64_t next_rng(int64_t s) {
    return (s * RNG_MUL + RNG_INC) & RNG_MASK;
}

static inline int64_t bit_prefix_sum(const int64_t *bit, int64_t idx1) {
    int64_t acc = 0;
    int64_t i = idx1;
    while (i > 0) {
        acc += bit[i];
        i -= i & (-i);
    }
    return acc;
}

static inline void bit_add(int64_t *bit, int64_t idx1, int64_t delta) {
    int64_t i = idx1;
    while (i <= N_ELEMS) {
        bit[i] += delta;
        i += i & (-i);
    }
}

static inline void seg_point_set(
    int64_t *seg_sum,
    int64_t *seg_min,
    int64_t pos,
    int64_t val
) {
    int64_t p = pos + N_ELEMS;
    seg_sum[p] = val;
    seg_min[p] = val;
    p >>= 1;
    while (p > 0) {
        int64_t lc = p << 1;
        int64_t rc = lc + 1;
        seg_sum[p] = seg_sum[lc] + seg_sum[rc];
        int64_t lv = seg_min[lc];
        int64_t rv = seg_min[rc];
        seg_min[p] = (lv < rv) ? lv : rv;
        p >>= 1;
    }
}

static inline int64_t seg_range_sum(const int64_t *seg_sum, int64_t l, int64_t r) {
    int64_t left = l + N_ELEMS;
    int64_t right = r + 1 + N_ELEMS;
    int64_t acc = 0;
    while (left < right) {
        if ((left & 1) == 1) {
            acc += seg_sum[left];
            left++;
        }
        if ((right & 1) == 1) {
            right--;
            acc += seg_sum[right];
        }
        left >>= 1;
        right >>= 1;
    }
    return acc;
}

static inline int64_t seg_range_min(const int64_t *seg_min, int64_t l, int64_t r) {
    int64_t left = l + N_ELEMS;
    int64_t right = r + 1 + N_ELEMS;
    int64_t best = INF_VAL;
    while (left < right) {
        if ((left & 1) == 1) {
            int64_t v = seg_min[left];
            if (v < best) {
                best = v;
            }
            left++;
        }
        if ((right & 1) == 1) {
            right--;
            int64_t v = seg_min[right];
            if (v < best) {
                best = v;
            }
        }
        left >>= 1;
        right >>= 1;
    }
    return best;
}

static inline int64_t fold_hash(int64_t h, int64_t val, int64_t op) {
    int64_t v32 = val & M32;
    return ((h * 31LL + v32) ^ op) & M48;
}

int main(void) {
    int64_t *arr = (int64_t *)calloc((size_t)N_ELEMS, sizeof(int64_t));
    int64_t *bit = (int64_t *)calloc((size_t)(N_ELEMS + 1), sizeof(int64_t));
    int64_t *seg_sum = (int64_t *)calloc((size_t)(2 * N_ELEMS), sizeof(int64_t));
    int64_t *seg_min = (int64_t *)calloc((size_t)(2 * N_ELEMS), sizeof(int64_t));
    if (arr == NULL || bit == NULL || seg_sum == NULL || seg_min == NULL) {
        free(arr);
        free(bit);
        free(seg_sum);
        free(seg_min);
        return 1;
    }

    int64_t rng = 123456789LL;
    for (int64_t i = 0; i < N_ELEMS; i++) {
        rng = next_rng(rng);
        int64_t v = ((rng >> 10) & 1048575LL) - 524288LL;
        arr[i] = v;
        bit[i + 1] = v;
        seg_sum[N_ELEMS + i] = v;
        seg_min[N_ELEMS + i] = v;
    }

    for (int64_t i = 1; i <= N_ELEMS; i++) {
        int64_t j = i + (i & (-i));
        if (j <= N_ELEMS) {
            bit[j] += bit[i];
        }
    }

    for (int64_t i = N_ELEMS - 1; i >= 1; i--) {
        int64_t lc = i << 1;
        int64_t rc = lc + 1;
        seg_sum[i] = seg_sum[lc] + seg_sum[rc];
        int64_t lv = seg_min[lc];
        int64_t rv = seg_min[rc];
        seg_min[i] = (lv < rv) ? lv : rv;
    }

    int64_t updates = 0;
    int64_t sum_queries = 0;
    int64_t min_queries = 0;
    int64_t mismatches = 0;
    int64_t sum_acc = 0;
    int64_t min_acc = 0;
    int64_t chk_hash = 146959810393466LL;

    for (int64_t op = 0; op < N_OPS; op++) {
        rng = next_rng(rng);
        int64_t kind = (rng >> 28) & 3LL;
        if (kind == 0) {
            int64_t pos = (rng >> 12) & N_MASK;
            rng = next_rng(rng);
            int64_t new_val = ((rng >> 10) & 1048575LL) - 524288LL;
            int64_t delta = new_val - arr[pos];
            arr[pos] = new_val;
            bit_add(bit, pos + 1, delta);
            seg_point_set(seg_sum, seg_min, pos, new_val);
            updates++;
        } else if (kind == 1) {
            int64_t pos = (rng >> 12) & N_MASK;
            rng = next_rng(rng);
            int64_t delta = ((rng >> 10) & 65535LL) - 32768LL;
            int64_t new_val = arr[pos] + delta;
            arr[pos] = new_val;
            bit_add(bit, pos + 1, delta);
            seg_point_set(seg_sum, seg_min, pos, new_val);
            updates++;
        } else if (kind == 2) {
            int64_t u = (rng >> 12) & N_MASK;
            rng = next_rng(rng);
            int64_t v = (rng >> 12) & N_MASK;
            int64_t l = (u < v) ? u : v;
            int64_t r = (u < v) ? v : u;
            int64_t bs = bit_prefix_sum(bit, r + 1) - bit_prefix_sum(bit, l);
            int64_t ss = seg_range_sum(seg_sum, l, r);
            if (bs != ss) {
                mismatches++;
            }
            sum_acc = (sum_acc + (bs & M48)) & M48;
            chk_hash = fold_hash(chk_hash, bs, op);
            sum_queries++;
        } else {
            int64_t u = (rng >> 12) & N_MASK;
            rng = next_rng(rng);
            int64_t v = (rng >> 12) & N_MASK;
            int64_t l = (u < v) ? u : v;
            int64_t r = (u < v) ? v : u;
            int64_t mn = seg_range_min(seg_min, l, r);
            min_acc = (min_acc + (mn & M48)) & M48;
            chk_hash = fold_hash(chk_hash, mn, op);
            min_queries++;
        }
    }

    int64_t final_bit_sum = bit_prefix_sum(bit, N_ELEMS);
    int64_t final_seg_sum = seg_sum[1];
    int64_t final_seg_min = seg_min[1];
    if (final_bit_sum != final_seg_sum) {
        mismatches++;
    }

    printf(
        "w97_fenwick_segtree n=%d ops=%d updates=%" PRId64 " sum_q=%" PRId64
        " min_q=%" PRId64 " mismatches=%" PRId64 " final_sum=%" PRId64
        " final_min=%" PRId64 " sum_acc=%" PRId64 " min_acc=%" PRId64
        " chk=%" PRId64 "\n",
        N_ELEMS,
        N_OPS,
        updates,
        sum_queries,
        min_queries,
        mismatches,
        final_seg_sum,
        final_seg_min,
        sum_acc,
        min_acc,
        chk_hash
    );

    free(arr);
    free(bit);
    free(seg_sum);
    free(seg_min);
    return (mismatches == 0) ? 0 : 1;
}
