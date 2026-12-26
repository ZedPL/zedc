/* vLLM-style PagedAttention Block-Table Indirection + Grouped-Query Attention Decode Benchmark (C99).
 *
 * Workload: Continuous-batching GQA decode (2 layers, 16 Q heads, 4 KV heads, head_dim=32, page=16)
 *           with scrambled physical KV-cache block pool, shared system-prompt prefix blocks,
 *           Copy-on-Write (CoW) tail-block forking, and exact non-contracting f64 dot/softmax.
 * Parity:   Strict IEEE-754 bit-exact f64 parity with Pure-Zed (-ffp-contract=off, sqrt only).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_LAYERS = 2,
    N_Q_HEADS = 16,
    N_KV_HEADS = 4,
    GQA_GROUP = N_Q_HEADS / N_KV_HEADS,
    HEAD_DIM = 32,
    BLOCK_SIZE = 16,
    MAX_BLOCKS_PER_SEQ = 16,
    MAX_SEQ_LEN = MAX_BLOCKS_PER_SEQ * BLOCK_SIZE,
    BATCH_SEQS = 8,
    SHARED_PREFIX_BLOCKS = 2,
    NUM_PHYS_BLOCKS = 128,
    DECODE_STEPS = 12,
    KV_HEAD_STRIDE = BLOCK_SIZE * HEAD_DIM,
    BLOCK_STRIDE = N_KV_HEADS * KV_HEAD_STRIDE,
    LAYER_POOL_STRIDE = NUM_PHYS_BLOCKS * BLOCK_STRIDE,
    TOTAL_POOL_ELEMS = N_LAYERS * LAYER_POOL_STRIDE,
    Q_DIM = N_Q_HEADS * HEAD_DIM,
    SEQ_Q_ELEMS = BATCH_SEQS * Q_DIM,
    BT_ELEMS = BATCH_SEQS * MAX_BLOCKS_PER_SEQ
};

static const double NEG_INF = -1.0e30;
static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

typedef struct {
    int64_t blocks_alloc;
    int64_t cow_copies;
    int64_t kv_tokens;
    double out_sq_sum;
    double max_attn;
    double max_prob_err;
    uint64_t fnv;
} Stats;

typedef struct {
    double *k_pool;
    double *v_pool;
    double *q_state;
    double *scores;
    int *block_tables;
    int *refcounts;
    int *free_list;
    int *seq_lens;
    int free_top;
} PagedState;

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t round_i64(double x) {
    return (int64_t)((x >= 0.0) ? (x + 0.5) : (x - 0.5));
}

static double fabs_d(double x) {
    return (x < 0.0) ? (0.0 - x) : x;
}

static double fast_exp(double x) {
    if (x < -300.0) {
        return 0.0;
    }
    if (x > 300.0) {
        return 1.0e130;
    }
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = (x - (double)k * (2977044471.0 / 4294967296.0)) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
        + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = (k >= 0) ? k : (0 - k);
    double base = (k >= 0) ? 2.0 : 0.5;
    double sc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0LL) {
            sc = sc * base;
        }
        e = e >> 1;
        if (e > 0) {
            base = base * base;
        }
    }
    return p * sc;
}

static uint64_t fnv64_u64(uint64_t h, uint64_t v) {
    return (h ^ v) * FNV64_PRIME;
}

static uint64_t fnv64_f64_range(uint64_t h, const double *a, int len) {
    for (int i = 0; i < len; i++) {
        uint64_t bits = 0;
        double x = a[i];
        if (x != 0.0) {
            memcpy(&bits, &x, sizeof(bits));
        }
        h = (h ^ bits) * FNV64_PRIME;
    }
    return h;
}

static int alloc_block(PagedState *ps, Stats *st) {
    int pb = ps->free_list[ps->free_top];
    ps->free_top += 1;
    ps->refcounts[pb] = 1;
    st->blocks_alloc += 1;
    return pb;
}

static int64_t fill_phys_block(PagedState *ps, int pb, int64_t seed) {
    for (int l = 0; l < N_LAYERS; l++) {
        int base = l * LAYER_POOL_STRIDE + pb * BLOCK_STRIDE;
        for (int i = 0; i < BLOCK_STRIDE; i++) {
            seed = lcg_next(seed);
            ps->k_pool[base + i] = (double)((seed % 2001LL) - 1000LL) * 0.00045;
            seed = lcg_next(seed);
            ps->v_pool[base + i] = (double)((seed % 2001LL) - 1000LL) * 0.00040;
        }
    }
    return seed;
}

static void cow_copy_block(PagedState *ps, int src_pb, int dst_pb) {
    for (int l = 0; l < N_LAYERS; l++) {
        int s_base = l * LAYER_POOL_STRIDE + src_pb * BLOCK_STRIDE;
        int d_base = l * LAYER_POOL_STRIDE + dst_pb * BLOCK_STRIDE;
        for (int i = 0; i < BLOCK_STRIDE; i++) {
            ps->k_pool[d_base + i] = ps->k_pool[s_base + i];
            ps->v_pool[d_base + i] = ps->v_pool[s_base + i];
        }
    }
}

static int initial_seq_len(int seq) {
    if (seq == 0) {
        return 30;
    }
    if (seq == 1) {
        return 31;
    }
    return 32 + (seq - 1) * 16 + ((seq * 3) % 13);
}

static void init_round(PagedState *ps, Stats *st, int rd) {
    for (int i = 0; i < NUM_PHYS_BLOCKS; i++) {
        ps->free_list[i] = (i * 37 + rd * 13 + 5) % NUM_PHYS_BLOCKS;
        ps->refcounts[i] = 0;
    }
    ps->free_top = 0;
    for (int i = 0; i < BT_ELEMS; i++) {
        ps->block_tables[i] = 0;
    }
    int64_t seed = 135792468LL + (int64_t)rd * 104729LL;
    int shared_pbs[SHARED_PREFIX_BLOCKS];
    for (int b = 0; b < SHARED_PREFIX_BLOCKS; b++) {
        int pb = alloc_block(ps, st);
        shared_pbs[b] = pb;
        seed = fill_phys_block(ps, pb, seed);
        ps->refcounts[pb] = BATCH_SEQS;
    }
    for (int seq = 0; seq < BATCH_SEQS; seq++) {
        int slen = initial_seq_len(seq);
        ps->seq_lens[seq] = slen;
        int n_blks = (slen + BLOCK_SIZE - 1) / BLOCK_SIZE;
        int bt_off = seq * MAX_BLOCKS_PER_SEQ;
        for (int b = 0; b < SHARED_PREFIX_BLOCKS; b++) {
            ps->block_tables[bt_off + b] = shared_pbs[b];
        }
        for (int b = SHARED_PREFIX_BLOCKS; b < n_blks; b++) {
            int pb = alloc_block(ps, st);
            ps->block_tables[bt_off + b] = pb;
            seed = fill_phys_block(ps, pb, seed);
        }
    }
    for (int i = 0; i < SEQ_Q_ELEMS; i++) {
        seed = lcg_next(seed);
        ps->q_state[i] = (double)((seed % 2001LL) - 1000LL) * 0.00050;
    }
}

static void append_kv_token(PagedState *ps, int seq, int layer, int tail_pb, int slot) {
    int q_seq = seq * Q_DIM;
    double l_scale_k = 1.0 + 0.05 * (double)layer;
    double l_scale_v = 1.0 - 0.04 * (double)layer;
    int blk_base = layer * LAYER_POOL_STRIDE + tail_pb * BLOCK_STRIDE;
    for (int kvh = 0; kvh < N_KV_HEADS; kvh++) {
        int g_base = q_seq + (kvh * GQA_GROUP) * HEAD_DIM;
        int dst_base = blk_base + kvh * KV_HEAD_STRIDE + slot * HEAD_DIM;
        for (int d = 0; d < HEAD_DIM; d++) {
            double q0 = ps->q_state[g_base + d];
            double q1 = ps->q_state[g_base + HEAD_DIM + d];
            double q2 = ps->q_state[g_base + 2 * HEAD_DIM + d];
            double q3 = ps->q_state[g_base + 3 * HEAD_DIM + d];
            double kv = (0.45 * q0 - 0.25 * q1 + 0.35 * q2 - 0.15 * q3) * l_scale_k;
            double vv = (0.30 * q0 + 0.40 * q1 - 0.20 * q2 + 0.30 * q3) * l_scale_v;
            ps->k_pool[dst_base + d] = kv;
            ps->v_pool[dst_base + d] = vv;
        }
    }
}

static void paged_gqa_head(PagedState *ps, Stats *st, int seq, int layer, int qh, int new_len,
                           int n_blks, double inv_sd) {
    int kvh = qh / GQA_GROUP;
    int q_base = seq * Q_DIM + qh * HEAD_DIM;
    int bt_off = seq * MAX_BLOCKS_PER_SEQ;
    int l_off = layer * LAYER_POOL_STRIDE + kvh * KV_HEAD_STRIDE;
    double mx = NEG_INF;
    for (int bi = 0; bi < n_blks; bi++) {
        int pb = ps->block_tables[bt_off + bi];
        int btoks = (bi + 1 == n_blks) ? (new_len - bi * BLOCK_SIZE) : BLOCK_SIZE;
        int kv_base = l_off + pb * BLOCK_STRIDE;
        int sc_base = bi * BLOCK_SIZE;
        for (int sl = 0; sl < btoks; sl++) {
            int k_off = kv_base + sl * HEAD_DIM;
            double dot = 0.0;
            for (int d = 0; d < HEAD_DIM; d++) {
                dot = dot + ps->q_state[q_base + d] * ps->k_pool[k_off + d];
            }
            double sc = dot * inv_sd;
            ps->scores[sc_base + sl] = sc;
            if (sc > mx) {
                mx = sc;
            }
        }
    }
    double rsum = 0.0;
    for (int t = 0; t < new_len; t++) {
        double e = fast_exp(ps->scores[t] - mx);
        ps->scores[t] = e;
        rsum = rsum + e;
    }
    double inv_sum = 1.0 / rsum;
    double psum = 0.0;
    for (int t = 0; t < new_len; t++) {
        double p = ps->scores[t] * inv_sum;
        ps->scores[t] = p;
        psum = psum + p;
        if (p > st->max_attn) {
            st->max_attn = p;
        }
    }
    double perr = fabs_d(psum - 1.0);
    if (perr > st->max_prob_err) {
        st->max_prob_err = perr;
    }
    for (int d = 0; d < HEAD_DIM; d++) {
        double acc = 0.0;
        for (int bi = 0; bi < n_blks; bi++) {
            int pb = ps->block_tables[bt_off + bi];
            int btoks = (bi + 1 == n_blks) ? (new_len - bi * BLOCK_SIZE) : BLOCK_SIZE;
            int kv_base = l_off + pb * BLOCK_STRIDE;
            int sc_base = bi * BLOCK_SIZE;
            for (int sl = 0; sl < btoks; sl++) {
                acc = acc + ps->scores[sc_base + sl] * ps->v_pool[kv_base + sl * HEAD_DIM + d];
            }
        }
        st->out_sq_sum = st->out_sq_sum + acc * acc;
        ps->q_state[q_base + d] = 0.65 * ps->q_state[q_base + d] + 0.35 * acc;
    }
}

static void decode_seq_step(PagedState *ps, Stats *st, int seq, double inv_sd) {
    int pos = ps->seq_lens[seq];
    int lb = pos / BLOCK_SIZE;
    int slot = pos % BLOCK_SIZE;
    int bt_idx = seq * MAX_BLOCKS_PER_SEQ + lb;
    int tail_pb = 0;
    if (slot == 0) {
        tail_pb = alloc_block(ps, st);
        ps->block_tables[bt_idx] = tail_pb;
    } else {
        int cur_pb = ps->block_tables[bt_idx];
        if (ps->refcounts[cur_pb] > 1) {
            int new_pb = alloc_block(ps, st);
            ps->refcounts[cur_pb] -= 1;
            cow_copy_block(ps, cur_pb, new_pb);
            ps->block_tables[bt_idx] = new_pb;
            st->cow_copies += 1;
            tail_pb = new_pb;
        } else {
            tail_pb = cur_pb;
        }
    }
    int new_len = pos + 1;
    ps->seq_lens[seq] = new_len;
    int n_blks = (new_len + BLOCK_SIZE - 1) / BLOCK_SIZE;
    st->kv_tokens += (int64_t)new_len * (int64_t)N_LAYERS;
    for (int l = 0; l < N_LAYERS; l++) {
        append_kv_token(ps, seq, l, tail_pb, slot);
        for (int qh = 0; qh < N_Q_HEADS; qh++) {
            paged_gqa_head(ps, st, seq, l, qh, new_len, n_blks, inv_sd);
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? (int)acc : def_val;
}

static int parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0) {
            return parse_pos_int(argv[i + 1], 1);
        }
    }
    return (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    double inv_sd = 1.0 / sqrt((double)HEAD_DIM);
    PagedState ps;
    ps.k_pool = (double *)calloc((size_t)TOTAL_POOL_ELEMS, sizeof(double));
    ps.v_pool = (double *)calloc((size_t)TOTAL_POOL_ELEMS, sizeof(double));
    ps.q_state = (double *)calloc((size_t)SEQ_Q_ELEMS, sizeof(double));
    ps.scores = (double *)calloc((size_t)MAX_SEQ_LEN, sizeof(double));
    ps.block_tables = (int *)calloc((size_t)BT_ELEMS, sizeof(int));
    ps.refcounts = (int *)calloc((size_t)NUM_PHYS_BLOCKS, sizeof(int));
    ps.free_list = (int *)calloc((size_t)NUM_PHYS_BLOCKS, sizeof(int));
    ps.seq_lens = (int *)calloc((size_t)BATCH_SEQS, sizeof(int));
    ps.free_top = 0;
    if (!ps.k_pool || !ps.v_pool || !ps.q_state || !ps.scores || !ps.block_tables ||
        !ps.refcounts || !ps.free_list || !ps.seq_lens) {
        free(ps.k_pool);
        free(ps.v_pool);
        free(ps.q_state);
        free(ps.scores);
        free(ps.block_tables);
        free(ps.refcounts);
        free(ps.free_list);
        free(ps.seq_lens);
        return 1;
    }
    Stats st = {0, 0, 0, 0.0, 0.0, 0.0, FNV64_OFFSET};
    for (int rd = 0; rd < scale; rd++) {
        init_round(&ps, &st, rd);
        for (int step = 0; step < DECODE_STEPS; step++) {
            for (int seq = 0; seq < BATCH_SEQS; seq++) {
                decode_seq_step(&ps, &st, seq, inv_sd);
            }
        }
        st.fnv = fnv64_f64_range(st.fnv, ps.q_state, SEQ_Q_ELEMS);
        st.fnv = fnv64_u64(st.fnv, (uint64_t)st.blocks_alloc);
        st.fnv = fnv64_u64(st.fnv, (uint64_t)st.cow_copies);
    }
    double out_l2 = sqrt(st.out_sq_sum);
    printf("ml_kv_cache_paged_attn scale=%d rounds=%d seqs=%d layers=%d qh=%d kvh=%d dim=%d blk=%d "
           "steps=%d\n",
           scale, scale, BATCH_SEQS, N_LAYERS, N_Q_HEADS, N_KV_HEADS, HEAD_DIM, BLOCK_SIZE,
           DECODE_STEPS);
    printf("stats blocks_alloc=%lld cow_copies=%lld kv_tokens=%lld out_l2_e6=%lld max_attn_e6=%lld "
           "prob_err_e12=%lld fnv64=%016llx\n",
           (long long)st.blocks_alloc, (long long)st.cow_copies, (long long)st.kv_tokens,
           (long long)round_i64(out_l2 * 1.0e6), (long long)round_i64(st.max_attn * 1.0e6),
           (long long)round_i64(st.max_prob_err * 1.0e12), (unsigned long long)st.fnv);
    free(ps.k_pool);
    free(ps.v_pool);
    free(ps.q_state);
    free(ps.scores);
    free(ps.block_tables);
    free(ps.refcounts);
    free(ps.free_list);
    free(ps.seq_lens);
    return 0;
}
