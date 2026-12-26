/*
 * Deterministic LSM-Tree Storage Engine Benchmark (C99 Reference).
 *
 * Workload per round:
 *   - 4 sorted SSTable runs x 16,384 keys (65,536 total entries) with 64-key data blocks
 *     and 256-entry min/max fence-key block indexes per run.
 *   - Split-Block Bloom Filter (SBBF): 1,024 cache-line blocks x 256 bits (8 x 32-bit lanes)
 *     per run (16 bits/key).
 *   - 65,536 deterministic point-lookup probes across L0..L3 (SBBF filter -> block index
 *     binary search -> 64-key block binary search) with newest-run shadowing & tombstones.
 *   - 4-way tournament-tree merge compaction with shadow deduplication, bottom-level
 *     tombstone dropping, strict-order verification, and compacted-table oracle check.
 *   - Split-32 unsigned 64-bit FNV-1a digest over all metrics and compacted entries.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_RUNS 4
#define KEYS_PER_RUN 16384
#define TOTAL_KEYS (N_RUNS * KEYS_PER_RUN)
#define BLOCK_SIZE 64
#define BLOCKS_PER_RUN (KEYS_PER_RUN / BLOCK_SIZE)
#define BF_BLOCKS_PER_RUN 1024
#define BF_WORDS_PER_BLOCK 8
#define BF_WORDS_PER_RUN (BF_BLOCKS_PER_RUN * BF_WORDS_PER_BLOCK)
#define BF_TOTAL_WORDS (N_RUNS * BF_WORDS_PER_RUN)
#define N_PROBES 65536
#define INF_KEY ((int64_t)999999999999LL)
#define LCG_MASK ((int64_t)2147483647LL)
#define U32_MASK ((int64_t)4294967295LL)

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t found;
    int64_t tomb_hits;
    int64_t misses;
    int64_t bf_rej;
    int64_t bf_fp;
    int64_t comp_out;
    int64_t dedup;
    int64_t tomb_drop;
    int64_t oracle_err;
    Hash64 h;
} BenchTotals;

static const int64_t BF_SALTS[8] = {
    12031213LL, 14981237LL, 11239841LL, 15912379LL,
    13198247LL, 10928371LL, 16123987LL, 12893417LL
};

static Hash64 hash_init(void) {
    Hash64 h;
    h.hi = 3421674724LL;
    h.lo = 2216829733LL;
    return h;
}

static Hash64 fnv_u32(Hash64 h, int64_t v) {
    int64_t hi = h.hi;
    int64_t lo = h.lo;
    for (int k = 0; k < 4; k++) {
        int64_t b = (v >> (k * 8)) & 255LL;
        int64_t x = lo ^ b;
        int64_t p = x * 435LL;
        hi = (hi * 435LL + (p >> 32) + ((x & 16777215LL) * 256LL)) & U32_MASK;
        lo = p & U32_MASK;
    }
    h.hi = hi;
    h.lo = lo;
    return h;
}

static Hash64 fnv_i64(Hash64 h, int64_t v) {
    h = fnv_u32(h, v & U32_MASK);
    return fnv_u32(h, (v >> 32) & U32_MASK);
}

static void u32_to_hex(int64_t v, char out[9]) {
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 8; i++) {
        int shift = (7 - i) * 4;
        out[i] = HEX[(v >> shift) & 15LL];
    }
    out[8] = '\0';
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & LCG_MASK;
}

static int64_t hash_key32(int64_t key) {
    int64_t u = key & U32_MASK;
    u = u ^ (u >> 16);
    u = (u * 16777619LL) & U32_MASK;
    u = u ^ (u >> 13);
    u = (u * 16777259LL) & U32_MASK;
    u = u ^ (u >> 16);
    return u;
}

static void sbbf_insert(int64_t *bf, int run, int64_t key) {
    int64_t h = hash_key32(key);
    int64_t blk = h & (BF_BLOCKS_PER_RUN - 1);
    int64_t base = (int64_t)run * BF_WORDS_PER_RUN + blk * BF_WORDS_PER_BLOCK;
    for (int w = 0; w < BF_WORDS_PER_BLOCK; w++) {
        int64_t bit_pos = (((h * BF_SALTS[w]) & U32_MASK) >> 27) & 31LL;
        bf[base + w] |= ((int64_t)1 << bit_pos);
    }
}

static int sbbf_may_contain(const int64_t *bf, int run, int64_t key) {
    int64_t h = hash_key32(key);
    int64_t blk = h & (BF_BLOCKS_PER_RUN - 1);
    int64_t base = (int64_t)run * BF_WORDS_PER_RUN + blk * BF_WORDS_PER_BLOCK;
    for (int w = 0; w < BF_WORDS_PER_BLOCK; w++) {
        int64_t bit_pos = (((h * BF_SALTS[w]) & U32_MASK) >> 27) & 31LL;
        if ((bf[base + w] & ((int64_t)1 << bit_pos)) == 0) {
            return 0;
        }
    }
    return 1;
}

static void build_runs_and_filters(
    int round,
    int64_t *run_keys,
    int64_t *run_vals,
    int64_t *idx_min,
    int64_t *idx_max,
    int64_t *bf
) {
    memset(bf, 0, (size_t)BF_TOTAL_WORDS * sizeof(int64_t));
    for (int r = 0; r < N_RUNS; r++) {
        int64_t rng = ((int64_t)(round + 1) * 97531LL + (int64_t)(r + 1) * 19381LL) & LCG_MASK;
        int64_t k = 1LL + (int64_t)r * 7LL + (int64_t)round * 13LL;
        int64_t run_base = (int64_t)r * KEYS_PER_RUN;
        int64_t idx_base = (int64_t)r * BLOCKS_PER_RUN;
        for (int i = 0; i < KEYS_PER_RUN; i++) {
            rng = lcg_next(rng);
            int64_t step = 1LL + ((rng >> 16) & 3LL);
            k += step;
            rng = lcg_next(rng);
            int64_t is_tomb = (((rng >> 20) & 15LL) == 0LL) ? 1LL : 0LL;
            int64_t val = is_tomb ? -1LL : (((k * 2654435761LL) ^ rng) & LCG_MASK);
            run_keys[run_base + i] = k;
            run_vals[run_base + i] = val;
            sbbf_insert(bf, r, k);
            if ((i & (BLOCK_SIZE - 1)) == 0) {
                idx_min[idx_base + (i >> 6)] = k;
            }
            if ((i & (BLOCK_SIZE - 1)) == (BLOCK_SIZE - 1)) {
                idx_max[idx_base + (i >> 6)] = k;
            }
        }
    }
}

static int64_t sstable_search_run(
    const int64_t *run_keys,
    const int64_t *run_vals,
    const int64_t *idx_min,
    const int64_t *idx_max,
    int run,
    int64_t key,
    int *found_flag
) {
    int64_t idx_base = (int64_t)run * BLOCKS_PER_RUN;
    if (key < idx_min[idx_base] || key > idx_max[idx_base + BLOCKS_PER_RUN - 1]) {
        *found_flag = 0;
        return 0;
    }
    int lo = 0;
    int hi = BLOCKS_PER_RUN - 1;
    int blk = 0;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        if (idx_min[idx_base + mid] <= key) {
            blk = mid;
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    if (key > idx_max[idx_base + blk]) {
        *found_flag = 0;
        return 0;
    }
    int64_t d_lo = (int64_t)run * KEYS_PER_RUN + (int64_t)blk * BLOCK_SIZE;
    int64_t d_hi = d_lo + BLOCK_SIZE - 1;
    while (d_lo <= d_hi) {
        int64_t mid = (d_lo + d_hi) >> 1;
        int64_t mk = run_keys[mid];
        if (mk == key) {
            *found_flag = 1;
            return run_vals[mid];
        } else if (mk < key) {
            d_lo = mid + 1;
        } else {
            d_hi = mid - 1;
        }
    }
    *found_flag = 0;
    return 0;
}

static int64_t comp_binary_search(
    const int64_t *comp_keys,
    const int64_t *comp_vals,
    int64_t comp_len,
    int64_t key,
    int *found_flag
) {
    int64_t lo = 0;
    int64_t hi = comp_len - 1;
    while (lo <= hi) {
        int64_t mid = (lo + hi) >> 1;
        int64_t mk = comp_keys[mid];
        if (mk == key) {
            *found_flag = 1;
            return comp_vals[mid];
        } else if (mk < key) {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    *found_flag = 0;
    return 0;
}

static int tourney_better(const int64_t *cur_keys, int a, int b) {
    int64_t ka = cur_keys[a];
    int64_t kb = cur_keys[b];
    if (ka < kb) return a;
    if (kb < ka) return b;
    return (a < b) ? a : b;
}

static int64_t run_compaction(
    const int64_t *run_keys,
    const int64_t *run_vals,
    int64_t *comp_keys,
    int64_t *comp_vals,
    int64_t *out_dedup,
    int64_t *out_tomb_drop,
    Hash64 *h_io
) {
    int64_t pos[N_RUNS];
    int64_t cur_keys[N_RUNS];
    int tree[8];
    for (int r = 0; r < N_RUNS; r++) {
        pos[r] = 0;
        cur_keys[r] = run_keys[(int64_t)r * KEYS_PER_RUN];
        tree[4 + r] = r;
    }
    tree[2] = tourney_better(cur_keys, tree[4], tree[5]);
    tree[3] = tourney_better(cur_keys, tree[6], tree[7]);
    tree[1] = tourney_better(cur_keys, tree[2], tree[3]);

    int64_t out_len = 0;
    int64_t dedup = 0;
    int64_t tomb_drop = 0;
    int64_t last_key = -1;
    Hash64 h = *h_io;

    for (int64_t step = 0; step < TOTAL_KEYS; step++) {
        int w = tree[1];
        int64_t k = cur_keys[w];
        if (k >= INF_KEY) break;
        int64_t idx = (int64_t)w * KEYS_PER_RUN + pos[w];
        int64_t v = run_vals[idx];
        pos[w]++;
        if (pos[w] < KEYS_PER_RUN) {
            cur_keys[w] = run_keys[(int64_t)w * KEYS_PER_RUN + pos[w]];
        } else {
            cur_keys[w] = INF_KEY;
        }
        int parent = (4 + w) >> 1;
        tree[parent] = tourney_better(cur_keys, tree[parent * 2], tree[parent * 2 + 1]);
        tree[1] = tourney_better(cur_keys, tree[2], tree[3]);

        if (k == last_key) {
            dedup++;
        } else {
            last_key = k;
            if (v == -1LL) {
                tomb_drop++;
            } else {
                comp_keys[out_len] = k;
                comp_vals[out_len] = v;
                out_len++;
                h = fnv_i64(h, k);
                h = fnv_i64(h, v);
            }
        }
    }

    *out_dedup = dedup;
    *out_tomb_drop = tomb_drop;
    *h_io = h;
    return out_len;
}

static void run_round(
    int round,
    int64_t *run_keys,
    int64_t *run_vals,
    int64_t *idx_min,
    int64_t *idx_max,
    int64_t *bf,
    int64_t *comp_keys,
    int64_t *comp_vals,
    int64_t *probe_keys,
    int64_t *probe_res,
    BenchTotals *tot
) {
    build_runs_and_filters(round, run_keys, run_vals, idx_min, idx_max, bf);

    int64_t prng = ((int64_t)(round + 1) * 314159LL + 271828LL) & LCG_MASK;
    int64_t max_key = run_keys[KEYS_PER_RUN - 1];
    for (int r = 1; r < N_RUNS; r++) {
        int64_t rk = run_keys[(int64_t)r * KEYS_PER_RUN + KEYS_PER_RUN - 1];
        if (rk > max_key) max_key = rk;
    }
    int64_t key_span = max_key + 4096LL;

    for (int p = 0; p < N_PROBES; p++) {
        prng = lcg_next(prng);
        int64_t qk;
        if ((p & 1) == 0) {
            int pick_run = (int)((prng >> 20) & 3LL);
            int pick_idx = (int)((prng >> 4) & (KEYS_PER_RUN - 1));
            qk = run_keys[(int64_t)pick_run * KEYS_PER_RUN + pick_idx];
        } else {
            qk = 1LL + (prng % key_span);
        }
        probe_keys[p] = qk;

        int hit = 0;
        int64_t hit_val = -2LL;
        for (int r = 0; r < N_RUNS; r++) {
            if (!sbbf_may_contain(bf, r, qk)) {
                tot->bf_rej++;
                continue;
            }
            int found = 0;
            int64_t v = sstable_search_run(run_keys, run_vals, idx_min, idx_max, r, qk, &found);
            if (found) {
                hit = 1;
                hit_val = v;
                break;
            } else {
                tot->bf_fp++;
            }
        }
        if (hit) {
            if (hit_val == -1LL) {
                tot->tomb_hits++;
                probe_res[p] = -1LL;
            } else {
                tot->found++;
                probe_res[p] = hit_val;
                tot->h = fnv_i64(tot->h, hit_val);
            }
        } else {
            tot->misses++;
            probe_res[p] = -2LL;
        }
    }

    int64_t dedup = 0;
    int64_t tomb_drop = 0;
    int64_t comp_len = run_compaction(
        run_keys, run_vals, comp_keys, comp_vals, &dedup, &tomb_drop, &tot->h
    );
    tot->comp_out += comp_len;
    tot->dedup += dedup;
    tot->tomb_drop += tomb_drop;

    if (comp_len + dedup + tomb_drop != TOTAL_KEYS) {
        tot->oracle_err++;
    }
    for (int64_t i = 1; i < comp_len; i++) {
        if (comp_keys[i - 1] >= comp_keys[i]) {
            tot->oracle_err++;
        }
    }
    for (int p = 0; p < N_PROBES; p += 16) {
        int found = 0;
        int64_t cv = comp_binary_search(comp_keys, comp_vals, comp_len, probe_keys[p], &found);
        int64_t pr = probe_res[p];
        if (pr >= 0) {
            if (!found || cv != pr) tot->oracle_err++;
        } else {
            if (found) tot->oracle_err++;
        }
    }
}

static int parse_scale(int argc, char **argv) {
    int scale = 1;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = atoi(argv[i + 1]);
            i++;
        } else if (argv[i][0] != '-') {
            scale = atoi(argv[i]);
        }
    }
    if (scale < 1) scale = 1;
    if (scale > 16) scale = 16;
    return scale;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);

    int64_t *run_keys = (int64_t *)malloc((size_t)TOTAL_KEYS * sizeof(int64_t));
    int64_t *run_vals = (int64_t *)malloc((size_t)TOTAL_KEYS * sizeof(int64_t));
    int64_t *idx_min = (int64_t *)malloc((size_t)(N_RUNS * BLOCKS_PER_RUN) * sizeof(int64_t));
    int64_t *idx_max = (int64_t *)malloc((size_t)(N_RUNS * BLOCKS_PER_RUN) * sizeof(int64_t));
    int64_t *bf = (int64_t *)malloc((size_t)BF_TOTAL_WORDS * sizeof(int64_t));
    int64_t *comp_keys = (int64_t *)malloc((size_t)TOTAL_KEYS * sizeof(int64_t));
    int64_t *comp_vals = (int64_t *)malloc((size_t)TOTAL_KEYS * sizeof(int64_t));
    int64_t *probe_keys = (int64_t *)malloc((size_t)N_PROBES * sizeof(int64_t));
    int64_t *probe_res = (int64_t *)malloc((size_t)N_PROBES * sizeof(int64_t));

    if (!run_keys || !run_vals || !idx_min || !idx_max || !bf ||
        !comp_keys || !comp_vals || !probe_keys || !probe_res) {
        free(run_keys); free(run_vals); free(idx_min); free(idx_max); free(bf);
        free(comp_keys); free(comp_vals); free(probe_keys); free(probe_res);
        return 1;
    }

    BenchTotals tot;
    memset(&tot, 0, sizeof(tot));
    tot.h = hash_init();
    tot.h = fnv_i64(tot.h, (int64_t)scale);

    for (int round = 0; round < scale; round++) {
        run_round(
            round, run_keys, run_vals, idx_min, idx_max, bf,
            comp_keys, comp_vals, probe_keys, probe_res, &tot
        );
    }

    tot.h = fnv_i64(tot.h, tot.found);
    tot.h = fnv_i64(tot.h, tot.tomb_hits);
    tot.h = fnv_i64(tot.h, tot.misses);
    tot.h = fnv_i64(tot.h, tot.bf_rej);
    tot.h = fnv_i64(tot.h, tot.bf_fp);
    tot.h = fnv_i64(tot.h, tot.comp_out);
    tot.h = fnv_i64(tot.h, tot.dedup);
    tot.h = fnv_i64(tot.h, tot.tomb_drop);
    tot.h = fnv_i64(tot.h, tot.oracle_err);

    char hi_hex[9];
    char lo_hex[9];
    u32_to_hex(tot.h.hi, hi_hex);
    u32_to_hex(tot.h.lo, lo_hex);

    printf(
        "db_lsm_bloom_compaction scale=%d runs=%d keys_per_run=%d probes=%d "
        "found=%lld tomb_hits=%lld misses=%lld bf_rej=%lld bf_fp=%lld "
        "comp_out=%lld dedup=%lld tomb_drop=%lld oracle_err=%lld fnv64=%s%s\n",
        scale, N_RUNS, KEYS_PER_RUN, N_PROBES,
        (long long)tot.found, (long long)tot.tomb_hits, (long long)tot.misses,
        (long long)tot.bf_rej, (long long)tot.bf_fp, (long long)tot.comp_out,
        (long long)tot.dedup, (long long)tot.tomb_drop, (long long)tot.oracle_err,
        hi_hex, lo_hex
    );

    free(run_keys);
    free(run_vals);
    free(idx_min);
    free(idx_max);
    free(bf);
    free(comp_keys);
    free(comp_vals);
    free(probe_keys);
    free(probe_res);
    return 0;
}
