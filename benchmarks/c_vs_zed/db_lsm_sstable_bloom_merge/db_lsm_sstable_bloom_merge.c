/* LSM-Tree K-Way SSTable Merge Compaction + 512-bit Cache-Line Blocked Bloom Filter
 * + Castagnoli CRC32C Data-Block Checksum Benchmark (C99 Reference).
 *
 * Pure deterministic integer computation with zero UB and bit-exact parity
 * with the Pure-Zed counterpart (`db_lsm_sstable_bloom_merge.zed`).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NUM_RUNS 16
#define BASE_RUN_LEN 4096
#define BASE_PROBES 131072
#define BLOCK_ENTRIES 64
#define BF_BITS_PER_KEY 10
#define BF_BLOCK_BITS 512
#define BF_BLOCK_WORDS 16
#define BF_PROBES 7
#define CRC32C_POLY 0x82F63B78U
#define MIX_C1 668265261U
#define MIX_C2 374761393U
#define U32_MASK 0xFFFFFFFFU

static uint32_t xorshift32(uint32_t x) {
    x ^= (x << 13);
    x ^= (x >> 17);
    x ^= (x << 5);
    return x;
}

static uint32_t mix32(uint32_t x) {
    uint32_t a = (uint32_t)(((uint64_t)(x ^ (x >> 16)) * (uint64_t)MIX_C1) & U32_MASK);
    uint32_t b = (uint32_t)(((uint64_t)(a ^ (a >> 16)) * (uint64_t)MIX_C2) & U32_MASK);
    return b ^ (b >> 16);
}

static uint64_t fnv64_step(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static void build_crc32c_table(uint32_t tbl[256]) {
    for (uint32_t i = 0; i < 256; i++) {
        uint32_t c = i;
        for (int b = 0; b < 8; b++) {
            c = (c & 1U) ? ((c >> 1) ^ CRC32C_POLY) : (c >> 1);
        }
        tbl[i] = c;
    }
}

static uint32_t crc32c_u32(uint32_t crc, uint32_t val, const uint32_t tbl[256]) {
    crc = tbl[(crc ^ (val & 0xFFU)) & 0xFFU] ^ (crc >> 8);
    crc = tbl[(crc ^ ((val >> 8) & 0xFFU)) & 0xFFU] ^ (crc >> 8);
    crc = tbl[(crc ^ ((val >> 16) & 0xFFU)) & 0xFFU] ^ (crc >> 8);
    crc = tbl[(crc ^ ((val >> 24) & 0xFFU)) & 0xFFU] ^ (crc >> 8);
    return crc;
}

typedef struct {
    int run_len;
    int in_entries;
    uint32_t *keys;
    uint32_t *vals;
    uint32_t *seqs;
    uint32_t *tomb;
} SstRuns;

typedef struct {
    uint32_t *out_keys;
    uint32_t *out_vals;
    uint32_t *out_seqs;
    int out_live;
    int dedup_dropped;
    int tomb_eliminated;
} CompactOut;

typedef struct {
    int n_blocks;
    uint32_t *idx_max_keys;
    uint32_t *block_crcs;
    uint32_t crc_xor;
    uint64_t crc_sum;
} BlockIndex;

typedef struct {
    int n_probes;
    int true_hits;
    int bf_true_neg;
    int bf_false_pos;
    int false_neg;
    int crc_checks;
    int crc_ok;
    uint64_t val_acc;
} ProbeStats;

static SstRuns generate_runs(int scale) {
    SstRuns r;
    r.run_len = BASE_RUN_LEN * scale;
    r.in_entries = NUM_RUNS * r.run_len;
    r.keys = (uint32_t *)malloc((size_t)r.in_entries * sizeof(uint32_t));
    r.vals = (uint32_t *)malloc((size_t)r.in_entries * sizeof(uint32_t));
    r.seqs = (uint32_t *)malloc((size_t)r.in_entries * sizeof(uint32_t));
    r.tomb = (uint32_t *)malloc((size_t)r.in_entries * sizeof(uint32_t));

    for (int run = 0; run < NUM_RUNS; run++) {
        uint32_t seed_raw = (uint32_t)(0x9E3779B9U + (uint32_t)run * 2654435761U + (uint32_t)scale * 97U);
        uint32_t rng = mix32(seed_raw);
        if (rng == 0U) rng = 1U;
        uint32_t cur_key = (uint32_t)(run * 3 + 1);
        int base = run * r.run_len;
        for (int i = 0; i < r.run_len; i++) {
            rng = xorshift32(rng);
            cur_key += 1U + (rng & 3U);
            rng = xorshift32(rng);
            uint32_t val = mix32(cur_key ^ rng ^ (uint32_t)run);
            uint32_t seq = (uint32_t)(run * r.run_len + i + 1);
            uint32_t is_tomb = ((rng & 31U) < 3U) ? 1U : 0U;
            r.keys[base + i] = cur_key;
            r.vals[base + i] = val;
            r.seqs[base + i] = seq;
            r.tomb[base + i] = is_tomb;
        }
    }
    return r;
}

static int heap_less(const SstRuns *r, int ra, int pa, int rb, int pb) {
    int ia = ra * r->run_len + pa;
    int ib = rb * r->run_len + pb;
    if (r->keys[ia] != r->keys[ib]) {
        return r->keys[ia] < r->keys[ib];
    }
    return r->seqs[ia] > r->seqs[ib];
}

static void heap_sift_down(const SstRuns *r, int *heap_run, const int *run_pos, int heap_sz, int idx) {
    while (1) {
        int left = idx * 2 + 1;
        if (left >= heap_sz) break;
        int best = left;
        int right = left + 1;
        if (right < heap_sz &&
            heap_less(r, heap_run[right], run_pos[heap_run[right]],
                      heap_run[best], run_pos[heap_run[best]])) {
            best = right;
        }
        if (heap_less(r, heap_run[best], run_pos[heap_run[best]],
                      heap_run[idx], run_pos[heap_run[idx]])) {
            int tmp = heap_run[idx];
            heap_run[idx] = heap_run[best];
            heap_run[best] = tmp;
            idx = best;
        } else {
            break;
        }
    }
}

static CompactOut compact_kway_merge(const SstRuns *r) {
    CompactOut out;
    out.out_keys = (uint32_t *)malloc((size_t)r->in_entries * sizeof(uint32_t));
    out.out_vals = (uint32_t *)malloc((size_t)r->in_entries * sizeof(uint32_t));
    out.out_seqs = (uint32_t *)malloc((size_t)r->in_entries * sizeof(uint32_t));
    out.out_live = 0;
    out.dedup_dropped = 0;
    out.tomb_eliminated = 0;

    int heap_run[NUM_RUNS];
    int run_pos[NUM_RUNS];
    int heap_sz = NUM_RUNS;
    for (int i = 0; i < NUM_RUNS; i++) {
        heap_run[i] = i;
        run_pos[i] = 0;
    }
    for (int i = heap_sz / 2 - 1; i >= 0; i--) {
        heap_sift_down(r, heap_run, run_pos, heap_sz, i);
    }

    int has_prev = 0;
    uint32_t prev_key = 0U;
    while (heap_sz > 0) {
        int top_run = heap_run[0];
        int pos = run_pos[top_run];
        int idx = top_run * r->run_len + pos;
        uint32_t k = r->keys[idx];
        uint32_t v = r->vals[idx];
        uint32_t s = r->seqs[idx];
        uint32_t tb = r->tomb[idx];

        if (has_prev && k == prev_key) {
            out.dedup_dropped++;
        } else {
            has_prev = 1;
            prev_key = k;
            if (tb != 0U) {
                out.tomb_eliminated++;
            } else {
                out.out_keys[out.out_live] = k;
                out.out_vals[out.out_live] = v;
                out.out_seqs[out.out_live] = s;
                out.out_live++;
            }
        }

        int next_pos = pos + 1;
        run_pos[top_run] = next_pos;
        if (next_pos < r->run_len) {
            heap_sift_down(r, heap_run, run_pos, heap_sz, 0);
        } else {
            heap_sz--;
            if (heap_sz > 0) {
                heap_run[0] = heap_run[heap_sz];
                heap_sift_down(r, heap_run, run_pos, heap_sz, 0);
            }
        }
    }
    return out;
}

static uint32_t compute_block_crc(const CompactOut *c, int blk, const uint32_t tbl[256]) {
    int start = blk * BLOCK_ENTRIES;
    int end = start + BLOCK_ENTRIES;
    if (end > c->out_live) end = c->out_live;
    uint32_t crc = 0xFFFFFFFFU;
    for (int i = start; i < end; i++) {
        crc = crc32c_u32(crc, c->out_keys[i], tbl);
        crc = crc32c_u32(crc, c->out_vals[i], tbl);
        crc = crc32c_u32(crc, c->out_seqs[i], tbl);
    }
    return crc ^ 0xFFFFFFFFU;
}

static BlockIndex build_block_index(const CompactOut *c, const uint32_t tbl[256]) {
    BlockIndex bi;
    bi.n_blocks = (c->out_live + BLOCK_ENTRIES - 1) / BLOCK_ENTRIES;
    if (bi.n_blocks < 1) bi.n_blocks = 1;
    bi.idx_max_keys = (uint32_t *)calloc((size_t)bi.n_blocks, sizeof(uint32_t));
    bi.block_crcs = (uint32_t *)calloc((size_t)bi.n_blocks, sizeof(uint32_t));
    bi.crc_xor = 0U;
    bi.crc_sum = 0ULL;

    for (int b = 0; b < bi.n_blocks; b++) {
        int end = (b + 1) * BLOCK_ENTRIES;
        if (end > c->out_live) end = c->out_live;
        if (end > b * BLOCK_ENTRIES) {
            bi.idx_max_keys[b] = c->out_keys[end - 1];
        }
        uint32_t crc = compute_block_crc(c, b, tbl);
        bi.block_crcs[b] = crc;
        bi.crc_xor ^= crc;
        bi.crc_sum += (uint64_t)crc;
    }
    return bi;
}

static uint32_t *bf_build(const CompactOut *c, int num_bf_blocks) {
    uint32_t *bf = (uint32_t *)calloc((size_t)(num_bf_blocks * BF_BLOCK_WORDS), sizeof(uint32_t));
    for (int i = 0; i < c->out_live; i++) {
        uint32_t k = c->out_keys[i];
        uint32_t h1 = mix32(k ^ 0xA5A5A5A5U);
        uint32_t h2 = mix32(k ^ 0x5A5A5A5AU) | 1U;
        int blk = (int)(h1 % (uint32_t)num_bf_blocks);
        int base = blk * BF_BLOCK_WORDS;
        for (int p = 0; p < BF_PROBES; p++) {
            uint32_t bit = (h1 + (uint32_t)p * h2) & (uint32_t)(BF_BLOCK_BITS - 1);
            bf[base + (int)(bit >> 5)] |= (1U << (bit & 31U));
        }
    }
    return bf;
}

static int bf_may_contain(const uint32_t *bf, int num_bf_blocks, uint32_t k) {
    uint32_t h1 = mix32(k ^ 0xA5A5A5A5U);
    uint32_t h2 = mix32(k ^ 0x5A5A5A5AU) | 1U;
    int blk = (int)(h1 % (uint32_t)num_bf_blocks);
    int base = blk * BF_BLOCK_WORDS;
    for (int p = 0; p < BF_PROBES; p++) {
        uint32_t bit = (h1 + (uint32_t)p * h2) & (uint32_t)(BF_BLOCK_BITS - 1);
        if ((bf[base + (int)(bit >> 5)] & (1U << (bit & 31U))) == 0U) {
            return 0;
        }
    }
    return 1;
}

static int sstable_lookup(const CompactOut *c, const BlockIndex *bi, uint32_t k, int *out_blk) {
    if (c->out_live <= 0) return -1;
    int lo = 0;
    int hi = bi->n_blocks - 1;
    while (lo < hi) {
        int mid = lo + (hi - lo) / 2;
        if (bi->idx_max_keys[mid] < k) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    int blk = lo;
    *out_blk = blk;
    int s = blk * BLOCK_ENTRIES;
    int e = s + BLOCK_ENTRIES;
    if (e > c->out_live) e = c->out_live;
    int blo = s;
    int bhi = e - 1;
    while (blo <= bhi) {
        int mid = blo + (bhi - blo) / 2;
        uint32_t mk = c->out_keys[mid];
        if (mk == k) return mid;
        if (mk < k) {
            blo = mid + 1;
        } else {
            bhi = mid - 1;
        }
    }
    return -1;
}

static ProbeStats run_probes(
    const CompactOut *c,
    const BlockIndex *bi,
    const uint32_t *bf,
    int num_bf_blocks,
    const uint32_t tbl[256],
    int scale
) {
    ProbeStats ps;
    memset(&ps, 0, sizeof(ps));
    ps.n_probes = BASE_PROBES * scale;
    uint32_t rng = mix32((uint32_t)(0x13579BDFU + (uint32_t)scale * 131U));
    if (rng == 0U) rng = 1U;
    uint32_t max_k = (c->out_live > 0) ? c->out_keys[c->out_live - 1] : 1000U;

    for (int i = 0; i < ps.n_probes; i++) {
        rng = xorshift32(rng);
        int mode = i % 3;
        int known_live = (mode == 0 && c->out_live > 0);
        uint32_t qk;
        if (known_live) {
            qk = c->out_keys[(int)(rng % (uint32_t)c->out_live)];
        } else if (mode == 1) {
            qk = (rng % (max_k + 64U)) + 1U;
        } else {
            qk = max_k + 1000U + (rng & 0xFFFFFU);
        }

        if (!bf_may_contain(bf, num_bf_blocks, qk)) {
            if (known_live) {
                ps.false_neg++;
            } else {
                ps.bf_true_neg++;
            }
        } else {
            int blk = 0;
            int pos = sstable_lookup(c, bi, qk, &blk);
            if (pos >= 0) {
                ps.true_hits++;
                ps.val_acc += (uint64_t)c->out_vals[pos];
                if ((ps.true_hits & 127) == 0) {
                    ps.crc_checks++;
                    if (compute_block_crc(c, blk, tbl) == bi->block_crcs[blk]) {
                        ps.crc_ok++;
                    }
                }
            } else {
                ps.bf_false_pos++;
            }
        }
    }
    return ps;
}

static uint64_t compute_final_fnv64(
    const SstRuns *r,
    const CompactOut *c,
    const BlockIndex *bi,
    const uint32_t *bf,
    int num_bf_blocks,
    const ProbeStats *ps
) {
    uint64_t h = 14695981039346656037ULL;
    h = fnv64_step(h, (int64_t)r->in_entries);
    h = fnv64_step(h, (int64_t)c->out_live);
    h = fnv64_step(h, (int64_t)c->dedup_dropped);
    h = fnv64_step(h, (int64_t)c->tomb_eliminated);
    h = fnv64_step(h, (int64_t)bi->n_blocks);
    h = fnv64_step(h, (int64_t)bi->crc_xor);
    h = fnv64_step(h, (int64_t)bi->crc_sum);
    for (int b = 0; b < bi->n_blocks; b++) {
        h = fnv64_step(h, (int64_t)bi->block_crcs[b]);
    }
    int n_words = num_bf_blocks * BF_BLOCK_WORDS;
    for (int w = 0; w < n_words; w++) {
        h = fnv64_step(h, (int64_t)bf[w]);
    }
    h = fnv64_step(h, (int64_t)ps->true_hits);
    h = fnv64_step(h, (int64_t)ps->bf_true_neg);
    h = fnv64_step(h, (int64_t)ps->bf_false_pos);
    h = fnv64_step(h, (int64_t)ps->false_neg);
    h = fnv64_step(h, (int64_t)ps->crc_checks);
    h = fnv64_step(h, (int64_t)ps->crc_ok);
    h = fnv64_step(h, (int64_t)(ps->val_acc & 0x7FFFFFFFFFFFFFFFULL));
    return h;
}

int main(int argc, char **argv) {
    int scale = 1;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v >= 1 && v <= 64) scale = (int)v;
    }

    uint32_t crc_tbl[256];
    build_crc32c_table(crc_tbl);

    SstRuns runs = generate_runs(scale);
    CompactOut comp = compact_kway_merge(&runs);
    BlockIndex bi = build_block_index(&comp, crc_tbl);
    int num_bf_blocks = (comp.out_live > 0)
        ? (comp.out_live * BF_BITS_PER_KEY + BF_BLOCK_BITS - 1) / BF_BLOCK_BITS
        : 1;
    uint32_t *bf = bf_build(&comp, num_bf_blocks);
    ProbeStats ps = run_probes(&comp, &bi, bf, num_bf_blocks, crc_tbl, scale);
    uint64_t h = compute_final_fnv64(&runs, &comp, &bi, bf, num_bf_blocks, &ps);

    printf("db_lsm_sstable_bloom_merge scale=%d runs=%d in_entries=%d out_live=%d dedup=%d"
           " tomb_elim=%d blocks=%d bf_blocks=%d probes=%d hits=%d bf_tn=%d bf_fp=%d"
           " fn=%d crc_ok=%d/%d crc32c_xor=%08x fnv64=%016llx\n",
           scale, NUM_RUNS, runs.in_entries, comp.out_live, comp.dedup_dropped,
           comp.tomb_eliminated, bi.n_blocks, num_bf_blocks, ps.n_probes, ps.true_hits,
           ps.bf_true_neg, ps.bf_false_pos, ps.false_neg, ps.crc_ok, ps.crc_checks,
           bi.crc_xor, (unsigned long long)h);

    free(bf);
    free(bi.idx_max_keys);
    free(bi.block_crcs);
    free(comp.out_keys);
    free(comp.out_vals);
    free(comp.out_seqs);
    free(runs.keys);
    free(runs.vals);
    free(runs.seqs);
    free(runs.tomb);
    return 0;
}
