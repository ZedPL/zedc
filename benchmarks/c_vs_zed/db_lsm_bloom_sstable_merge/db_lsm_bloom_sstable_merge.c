/*
 * LSM-Tree K-Way Sorted SSTable Compaction Merge with Tombstone Elimination + Blocked Bloom Filter (C99).
 *
 * Generates K=16 overlapping sorted SSTable runs with monotonic sequence numbers and tombstones, runs a
 * binary min-heap K-way compaction merge that resolves duplicate keys by newest sequence number and drops
 * bottommost tombstones, builds a 256-bit cache-line blocked Bloom filter over surviving live keys, and
 * executes deterministic hit/tombstone/absent point-lookup probes verified by binary search and FNV-1a.
 *
 * Bit-exact integer parity with Pure Zed (`db_lsm_bloom_sstable_merge.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NUM_RUNS 16
#define BASE_RUN_LEN 4096
#define BASE_PROBES 65536
#define BF_BITS_PER_KEY 10
#define BF_PROBES 6
#define BF_BLOCK_WORDS 8

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t run_len;
    int64_t in_entries;
    int64_t *keys;
    int64_t *seqs;
    int64_t *vals;
    int64_t *kinds;
} SstRuns;

typedef struct {
    int64_t *out_keys;
    int64_t *out_vals;
    int64_t *tomb_keys;
    int64_t out_live;
    int64_t tomb_len;
    int64_t dedup_dropped;
    int64_t tomb_eliminated;
    Hash64 comp_hash;
} CompactResult;

typedef struct {
    int64_t n_probes;
    int64_t true_hits;
    int64_t bf_true_neg;
    int64_t bf_false_pos;
    int64_t false_neg;
    Hash64 probe_hash;
} ProbeResult;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t mix32(int64_t x) {
    uint64_t a = (uint64_t)x & 0xFFFFFFFFULL;
    uint64_t b = ((a ^ (a >> 16)) * 73244475ULL) & 0xFFFFFFFFULL;
    uint64_t c = ((b ^ (b >> 16)) * 73244475ULL) & 0xFFFFFFFFULL;
    return (int64_t)((c ^ (c >> 16)) & 0xFFFFFFFFULL);
}

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)(uv & 0xFFFFFFFFULL));
    uint64_t xhi = (uint64_t)(h.hi ^ (uint32_t)((uv >> 32) & 0xFFFFFFFFULL));
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static SstRuns generate_sst_runs(int64_t scale) {
    int64_t run_len = (int64_t)BASE_RUN_LEN * scale;
    int64_t in_entries = (int64_t)NUM_RUNS * run_len;
    int64_t *keys = (int64_t *)malloc((size_t)in_entries * sizeof(int64_t));
    int64_t *seqs = (int64_t *)malloc((size_t)in_entries * sizeof(int64_t));
    int64_t *vals = (int64_t *)malloc((size_t)in_entries * sizeof(int64_t));
    int64_t *kinds = (int64_t *)malloc((size_t)in_entries * sizeof(int64_t));
    if (!keys || !seqs || !vals || !kinds) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    for (int64_t r = 0; r < NUM_RUNS; ++r) {
        int64_t rng = (246353424LL + r * 104729LL + scale * 7919LL) & 2147483647LL;
        int64_t seq_base = ((int64_t)NUM_RUNS - r) * 10000000LL;
        int is_new = (r < 4);
        int64_t key = 1 + r * 3;
        int64_t base = r * run_len;
        for (int64_t j = 0; j < run_len; ++j) {
            int64_t r1 = lcg_next(rng);
            int64_t r2 = lcg_next(r1);
            int64_t gap = 1 + ((r1 >> 8) % 11);
            int64_t nk = key + gap;
            int64_t sq = seq_base + j + 1;
            int64_t tomb;
            if (is_new) {
                tomb = (((r2 >> 10) & 3LL) == 0) ? 1 : 0;
            } else {
                tomb = (((r2 >> 10) & 7LL) == 0) ? 1 : 0;
            }
            int64_t v = (tomb == 1) ? 0 : ((r2 ^ (nk * 131LL + sq)) & 2147483647LL);
            keys[base + j] = nk;
            seqs[base + j] = sq;
            vals[base + j] = v;
            kinds[base + j] = tomb;
            key = nk;
            rng = r2;
        }
    }

    SstRuns runs;
    runs.run_len = run_len;
    runs.in_entries = in_entries;
    runs.keys = keys;
    runs.seqs = seqs;
    runs.vals = vals;
    runs.kinds = kinds;
    return runs;
}

static void free_sst_runs(SstRuns *runs) {
    free(runs->keys);
    free(runs->seqs);
    free(runs->vals);
    free(runs->kinds);
}

static int heap_less(
    int64_t ra,
    int64_t rb,
    const int64_t *keys,
    const int64_t *seqs,
    const int64_t *cursor
) {
    int64_t ia = cursor[ra];
    int64_t ib = cursor[rb];
    int64_t ka = keys[ia];
    int64_t kb = keys[ib];
    if (ka != kb) {
        return ka < kb;
    }
    return seqs[ia] > seqs[ib];
}

static void heap_sift_down(
    int64_t *hp,
    int64_t start,
    int64_t hsize,
    const int64_t *keys,
    const int64_t *seqs,
    const int64_t *cursor
) {
    int64_t i = start;
    for (;;) {
        int64_t l = i * 2 + 1;
        if (l >= hsize) {
            break;
        }
        int64_t r = l + 1;
        int64_t best = (r < hsize && heap_less(hp[r], hp[l], keys, seqs, cursor)) ? r : l;
        if (heap_less(hp[best], hp[i], keys, seqs, cursor)) {
            int64_t tmp = hp[i];
            hp[i] = hp[best];
            hp[best] = tmp;
            i = best;
        } else {
            break;
        }
    }
}

static CompactResult compact_kway_merge(const SstRuns *runs, int64_t scale) {
    int64_t cursor[NUM_RUNS];
    int64_t limit[NUM_RUNS];
    int64_t hp[NUM_RUNS];
    for (int64_t r = 0; r < NUM_RUNS; ++r) {
        cursor[r] = r * runs->run_len;
        limit[r] = (r + 1) * runs->run_len;
        hp[r] = r;
    }
    for (int64_t idx = (NUM_RUNS >> 1) - 1; idx >= 0; --idx) {
        heap_sift_down(hp, idx, NUM_RUNS, runs->keys, runs->seqs, cursor);
    }

    int64_t max_tomb_keep = 4096LL * scale;
    int64_t *out_keys = (int64_t *)malloc((size_t)runs->in_entries * sizeof(int64_t));
    int64_t *out_vals = (int64_t *)malloc((size_t)runs->in_entries * sizeof(int64_t));
    int64_t *tomb_keys = (int64_t *)malloc((size_t)max_tomb_keep * sizeof(int64_t));
    if (!out_keys || !out_vals || !tomb_keys) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    int64_t hsize = NUM_RUNS;
    int has_prev = 0;
    int64_t prev_key = 0;
    int64_t out_live = 0;
    int64_t tomb_len = 0;
    int64_t dedup_dropped = 0;
    int64_t tomb_eliminated = 0;
    Hash64 comp_hash = fnv_init();

    while (hsize > 0) {
        int64_t r = hp[0];
        int64_t idx = cursor[r];
        int64_t k = runs->keys[idx];
        int64_t sq = runs->seqs[idx];
        int64_t v = runs->vals[idx];
        int64_t kd = runs->kinds[idx];
        int64_t nxt = idx + 1;
        if (nxt < limit[r]) {
            cursor[r] = nxt;
            heap_sift_down(hp, 0, hsize, runs->keys, runs->seqs, cursor);
        } else {
            hsize--;
            if (hsize > 0) {
                hp[0] = hp[hsize];
                heap_sift_down(hp, 0, hsize, runs->keys, runs->seqs, cursor);
            }
        }

        if (has_prev && k == prev_key) {
            dedup_dropped++;
        } else {
            has_prev = 1;
            prev_key = k;
            if (kd == 1) {
                tomb_eliminated++;
                if (tomb_len < max_tomb_keep) {
                    tomb_keys[tomb_len++] = k;
                }
            } else {
                out_keys[out_live] = k;
                out_vals[out_live] = v;
                out_live++;
                comp_hash = fnv_step(fnv_step(fnv_step(comp_hash, k), sq), v);
            }
        }
    }

    CompactResult cr;
    cr.out_keys = out_keys;
    cr.out_vals = out_vals;
    cr.tomb_keys = tomb_keys;
    cr.out_live = out_live;
    cr.tomb_len = tomb_len;
    cr.dedup_dropped = dedup_dropped;
    cr.tomb_eliminated = tomb_eliminated;
    cr.comp_hash = comp_hash;
    return cr;
}

static void free_compact_result(CompactResult *cr) {
    free(cr->out_keys);
    free(cr->out_vals);
    free(cr->tomb_keys);
}

static int64_t *bf_build_blocked(const int64_t *out_keys, int64_t n_live, int64_t num_blocks) {
    int64_t bf_len = num_blocks * BF_BLOCK_WORDS;
    int64_t *bf = (int64_t *)calloc((size_t)bf_len, sizeof(int64_t));
    if (!bf) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }
    for (int64_t i = 0; i < n_live; ++i) {
        int64_t k = out_keys[i];
        int64_t h1 = mix32(k + 1664525LL);
        int64_t h2 = mix32((k ^ 1013904223LL) + 271828183LL) | 1LL;
        int64_t base = (h1 % num_blocks) * BF_BLOCK_WORDS;
        for (int64_t p = 0; p < BF_PROBES; ++p) {
            int64_t bit = ((h1 >> 8) + p * h2) & 255LL;
            int64_t wi = base + (bit >> 5);
            bf[wi] |= (1LL << (bit & 31LL));
        }
    }
    return bf;
}

static int bf_may_contain(const int64_t *bf, int64_t num_blocks, int64_t k) {
    int64_t h1 = mix32(k + 1664525LL);
    int64_t h2 = mix32((k ^ 1013904223LL) + 271828183LL) | 1LL;
    int64_t base = (h1 % num_blocks) * BF_BLOCK_WORDS;
    for (int64_t p = 0; p < BF_PROBES; ++p) {
        int64_t bit = ((h1 >> 8) + p * h2) & 255LL;
        int64_t wi = base + (bit >> 5);
        if ((bf[wi] & (1LL << (bit & 31LL))) == 0) {
            return 0;
        }
    }
    return 1;
}

static int64_t sst_binsearch(const int64_t *out_keys, int64_t n_live, int64_t k) {
    int64_t lo = 0;
    int64_t hi = n_live - 1;
    while (lo <= hi) {
        int64_t mid = (lo + hi) >> 1;
        int64_t mk = out_keys[mid];
        if (mk == k) {
            return mid;
        }
        if (mk < k) {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    return -1;
}

static ProbeResult run_probes(
    const CompactResult *cr,
    const int64_t *bf,
    int64_t num_blocks,
    int64_t scale
) {
    int64_t n_probes = (int64_t)BASE_PROBES * scale;
    int64_t n_live = cr->out_live;
    int64_t n_tomb = cr->tomb_len;
    int64_t max_key = (n_live > 0) ? cr->out_keys[n_live - 1] : 1;
    int64_t rng = (987654321LL + scale * 31337LL) & 2147483647LL;

    int64_t true_hits = 0;
    int64_t bf_true_neg = 0;
    int64_t bf_false_pos = 0;
    int64_t false_neg = 0;
    Hash64 probe_hash = fnv_init();

    for (int64_t q = 0; q < n_probes; ++q) {
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        rng = r2;
        int64_t mode = q & 3LL;
        int expect_present = (mode < 2 && n_live > 0);
        int64_t idx_sel = expect_present ? (r1 % n_live) : 0;
        int64_t qk;
        if (expect_present) {
            qk = cr->out_keys[idx_sel];
        } else if (mode == 2 && n_tomb > 0) {
            qk = cr->tomb_keys[r1 % n_tomb];
        } else {
            qk = 1 + (r1 % (max_key + 8192LL));
        }
        int64_t expect_val = expect_present ? cr->out_vals[idx_sel] : 0;

        if (!bf_may_contain(bf, num_blocks, qk)) {
            if (expect_present) {
                false_neg++;
            } else {
                bf_true_neg++;
            }
        } else {
            int64_t pos = sst_binsearch(cr->out_keys, n_live, qk);
            if (pos >= 0) {
                true_hits++;
                int64_t fv = cr->out_vals[pos];
                if (expect_present && fv != expect_val) {
                    false_neg++;
                }
                probe_hash = fnv_step(probe_hash, qk ^ fv);
            } else {
                bf_false_pos++;
                if (expect_present) {
                    false_neg++;
                }
            }
        }
    }

    ProbeResult pr;
    pr.n_probes = n_probes;
    pr.true_hits = true_hits;
    pr.bf_true_neg = bf_true_neg;
    pr.bf_false_pos = bf_false_pos;
    pr.false_neg = false_neg;
    pr.probe_hash = probe_hash;
    return pr;
}

static Hash64 compute_final_hash(
    const SstRuns *runs,
    const CompactResult *cr,
    const int64_t *bf,
    int64_t num_blocks,
    const ProbeResult *pr
) {
    Hash64 h = fnv_init();
    h = fnv_step(h, runs->in_entries);
    h = fnv_step(h, cr->out_live);
    h = fnv_step(h, cr->dedup_dropped);
    h = fnv_step(h, cr->tomb_eliminated);
    h = fnv_step(h, num_blocks);
    h = fnv_step(h, pr->true_hits);
    h = fnv_step(h, pr->bf_true_neg);
    h = fnv_step(h, pr->bf_false_pos);
    h = fnv_step(h, pr->false_neg);
    h = fnv_step(h, (int64_t)cr->comp_hash.hi);
    h = fnv_step(h, (int64_t)cr->comp_hash.lo);
    h = fnv_step(h, (int64_t)pr->probe_hash.hi);
    h = fnv_step(h, (int64_t)pr->probe_hash.lo);
    int64_t bf_len = num_blocks * BF_BLOCK_WORDS;
    for (int64_t i = 0; i < bf_len; ++i) {
        h = fnv_step(h, bf[i]);
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return def_val;
        }
        int64_t next = acc * 10 + (int64_t)(c - '0');
        if (next > 1000000) {
            return def_val;
        }
        acc = next;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t scale = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            scale = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            scale = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (scale < 1) {
        scale = 1;
    }
    if (scale > 64) {
        scale = 64;
    }
    return scale;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    SstRuns runs = generate_sst_runs(scale);
    CompactResult cr = compact_kway_merge(&runs, scale);
    int64_t num_blocks = (cr.out_live > 0) ? ((cr.out_live * BF_BITS_PER_KEY + 255LL) / 256LL) : 1;
    int64_t *bf = bf_build_blocked(cr.out_keys, cr.out_live, num_blocks);
    ProbeResult pr = run_probes(&cr, bf, num_blocks, scale);
    Hash64 h = compute_final_hash(&runs, &cr, bf, num_blocks, &pr);

    printf(
        "db_lsm_bloom_sstable_merge scale=%" PRId64 " runs=%d in_entries=%" PRId64
        " out_live=%" PRId64 " dedup=%" PRId64 " tomb_elim=%" PRId64 " bf_blocks=%" PRId64
        " probes=%" PRId64 " hits=%" PRId64 " bf_tn=%" PRId64 " bf_fp=%" PRId64
        " fn=%" PRId64 " fnv64=%08x%08x\n",
        scale,
        NUM_RUNS,
        runs.in_entries,
        cr.out_live,
        cr.dedup_dropped,
        cr.tomb_eliminated,
        num_blocks,
        pr.n_probes,
        pr.true_hits,
        pr.bf_true_neg,
        pr.bf_false_pos,
        pr.false_neg,
        h.hi,
        h.lo
    );

    free(bf);
    free_compact_result(&cr);
    free_sst_runs(&runs);
    return 0;
}
