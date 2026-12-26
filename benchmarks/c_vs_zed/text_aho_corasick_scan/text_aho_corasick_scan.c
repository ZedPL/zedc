/*
 * Bit-Exact C99 Benchmark: Aho-Corasick Multi-Pattern DFA Construction (128 patterns)
 * + Deterministic Scan over a 2 MiB Synthetic Corpus.
 *
 * Bit-exact counterpart to `text_aho_corasick_scan.zed`.
 * Compile: gcc -std=c99 -O3 -ffp-contract=off text_aho_corasick_scan.c -o c.bin -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_PATTERNS = 128,
    ALPHA_SIZE = 32,
    ALPHA_SHIFT = 5,
    ALPHA_MASK = 31,
    MAX_STATES = 2048,
    TABLE_SIZE = MAX_STATES * ALPHA_SIZE,
    MAX_PAT_BYTES = 2048,
    CORPUS_BYTES = 2097152,
    ROUNDS_BASE = 8,
    LCG_MASK = 2147483647,
    SEED_PATTERNS = 987654321,
    SEED_CORPUS = 135792468
};

#define HASH_MASK INT64_C(72057594037927935)
#define U32_MASK UINT64_C(4294967295)

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int32_t *data;
    int32_t *off;
    int32_t *len;
    int32_t total_len;
} PatternSet;

typedef struct {
    int32_t *goto_tbl;
    int32_t *fail;
    int32_t *out_count;
    int64_t *out_weight;
    int32_t n_states;
} AcDfa;

static int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * INT64_C(1103515245) + INT64_C(12345)) & (int64_t)LCG_MASK;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * UINT64_C(435);
    uint64_t nhi = ((uint64_t)(h.hi ^ whi) * UINT64_C(435)
                    + (xlo & UINT64_C(16777215)) * UINT64_C(256)
                    + (plo >> 32))
                   & U32_MASK;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & U32_MASK);
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    return fnv64_mix(h, (uint32_t)((uv >> 32) & U32_MASK), (uint32_t)(uv & U32_MASK));
}

static void generate_patterns(PatternSet *ps) {
    int64_t seed = (int64_t)SEED_PATTERNS;
    int32_t cursor = 0;

    for (int32_t p = 0; p < N_PATTERNS; p++) {
        seed = lcg_next(seed);
        int32_t plen;
        if (p < 32) {
            plen = 4 + (int32_t)((seed >> 16) % 4);
        } else {
            plen = 6 + (int32_t)((seed >> 16) % 8);
        }
        ps->off[p] = cursor;
        ps->len[p] = plen;

        for (int32_t j = 0; j < plen; j++) {
            seed = lcg_next(seed);
            int32_t sym;
            if (p < 32) {
                sym = (int32_t)((seed >> 16) & 15);
            } else {
                sym = (int32_t)((seed >> 16) & ALPHA_MASK);
            }
            ps->data[cursor + j] = sym;
        }

        if (p >= 32 && (p & 1) == 0) {
            int32_t src = p & 31;
            int32_t src_off = ps->off[src];
            for (int32_t j = 0; j < 3; j++) {
                ps->data[cursor + j] = ps->data[src_off + j];
            }
        }
        if (p >= 32 && (p % 3) == 0) {
            int32_t src = (p * 7) & 31;
            int32_t src_off = ps->off[src];
            int32_t src_len = ps->len[src];
            int32_t copy_n = src_len < plen ? src_len : plen;
            int32_t dst_start = cursor + plen - copy_n;
            for (int32_t j = 0; j < copy_n; j++) {
                ps->data[dst_start + j] = ps->data[src_off + j];
            }
        }

        cursor += plen;
    }
    ps->total_len = cursor;
}

static void build_aho_corasick(const PatternSet *ps, AcDfa *dfa, int32_t *queue) {
    for (int32_t i = 0; i < TABLE_SIZE; i++) {
        dfa->goto_tbl[i] = -1;
    }
    for (int32_t i = 0; i < MAX_STATES; i++) {
        dfa->fail[i] = 0;
        dfa->out_count[i] = 0;
        dfa->out_weight[i] = 0;
    }

    int32_t n_states = 1;
    for (int32_t p = 0; p < N_PATTERNS; p++) {
        int32_t cur = 0;
        int32_t off = ps->off[p];
        int32_t plen = ps->len[p];
        for (int32_t j = 0; j < plen; j++) {
            int32_t c = ps->data[off + j];
            int32_t slot = (cur << ALPHA_SHIFT) + c;
            int32_t nxt = dfa->goto_tbl[slot];
            if (nxt < 0) {
                nxt = n_states;
                n_states++;
                dfa->goto_tbl[slot] = nxt;
            }
            cur = nxt;
        }
        dfa->out_count[cur] += 1;
        dfa->out_weight[cur] += (int64_t)(p + 1) * INT64_C(131) + INT64_C(17);
    }

    int32_t q_head = 0;
    int32_t q_tail = 0;
    for (int32_t c = 0; c < ALPHA_SIZE; c++) {
        int32_t nxt = dfa->goto_tbl[c];
        if (nxt >= 0) {
            dfa->fail[nxt] = 0;
            queue[q_tail] = nxt;
            q_tail++;
        } else {
            dfa->goto_tbl[c] = 0;
        }
    }

    while (q_head < q_tail) {
        int32_t u = queue[q_head];
        q_head++;
        int32_t f = dfa->fail[u];
        int32_t u_base = u << ALPHA_SHIFT;
        int32_t f_base = f << ALPHA_SHIFT;
        for (int32_t c = 0; c < ALPHA_SIZE; c++) {
            int32_t v = dfa->goto_tbl[u_base + c];
            if (v >= 0) {
                int32_t fv = dfa->goto_tbl[f_base + c];
                dfa->fail[v] = fv;
                dfa->out_count[v] += dfa->out_count[fv];
                dfa->out_weight[v] += dfa->out_weight[fv];
                queue[q_tail] = v;
                q_tail++;
            } else {
                dfa->goto_tbl[u_base + c] = dfa->goto_tbl[f_base + c];
            }
        }
    }

    dfa->n_states = n_states;
}

static void generate_corpus(int32_t *corpus, const PatternSet *ps) {
    for (int32_t i = 0; i < CORPUS_BYTES; i++) {
        int64_t x = ((int64_t)(i + 1) * INT64_C(1103515245) + (int64_t)SEED_CORPUS) & (int64_t)LCG_MASK;
        int64_t y = (x * INT64_C(1103515245) + INT64_C(12345)) & (int64_t)LCG_MASK;
        int32_t raw = (int32_t)(y >> 16);
        int32_t sym = ((raw & 3) == 3) ? (16 + ((raw >> 2) & 15)) : ((raw >> 2) & 15);
        corpus[i] = sym;
    }

    int32_t pos = 64;
    int32_t idx = 0;
    while (pos + 16 < CORPUS_BYTES) {
        int32_t p = (idx * 37 + 11) & (N_PATTERNS - 1);
        int32_t off = ps->off[p];
        int32_t plen = ps->len[p];
        for (int32_t j = 0; j < plen; j++) {
            corpus[pos + j] = ps->data[off + j];
        }
        pos += 512 + ((idx * 19) & 127);
        idx++;
    }
}

static void perturb_corpus_round(int32_t *corpus, int32_t round_idx) {
    for (int32_t k = 0; k < 32; k++) {
        int32_t idx = (round_idx * 131071 + k * 997) & (CORPUS_BYTES - 1);
        corpus[idx] = (corpus[idx] + round_idx * 7 + k + 1) & ALPHA_MASK;
    }
}

static int parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
        if (acc > 1000000) {
            return 1000000;
        }
    }
    return (int)acc;
}

static int parse_scale(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0) {
            int v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int total_rounds = ROUNDS_BASE * scale;

    PatternSet ps;
    ps.data = (int32_t *)malloc((size_t)MAX_PAT_BYTES * sizeof(int32_t));
    ps.off = (int32_t *)malloc((size_t)N_PATTERNS * sizeof(int32_t));
    ps.len = (int32_t *)malloc((size_t)N_PATTERNS * sizeof(int32_t));
    ps.total_len = 0;

    AcDfa dfa;
    dfa.goto_tbl = (int32_t *)malloc((size_t)TABLE_SIZE * sizeof(int32_t));
    dfa.fail = (int32_t *)malloc((size_t)MAX_STATES * sizeof(int32_t));
    dfa.out_count = (int32_t *)malloc((size_t)MAX_STATES * sizeof(int32_t));
    dfa.out_weight = (int64_t *)malloc((size_t)MAX_STATES * sizeof(int64_t));
    dfa.n_states = 0;

    int32_t *queue = (int32_t *)malloc((size_t)MAX_STATES * sizeof(int32_t));
    int32_t *corpus = (int32_t *)malloc((size_t)CORPUS_BYTES * sizeof(int32_t));

    if (!ps.data || !ps.off || !ps.len || !dfa.goto_tbl || !dfa.fail
        || !dfa.out_count || !dfa.out_weight || !queue || !corpus) {
        free(ps.data);
        free(ps.off);
        free(ps.len);
        free(dfa.goto_tbl);
        free(dfa.fail);
        free(dfa.out_count);
        free(dfa.out_weight);
        free(queue);
        free(corpus);
        return 1;
    }

    generate_patterns(&ps);
    build_aho_corasick(&ps, &dfa, queue);
    generate_corpus(corpus, &ps);

    const int32_t *goto_tbl = dfa.goto_tbl;
    const int32_t *out_count = dfa.out_count;
    const int64_t *out_weight = dfa.out_weight;

    int64_t total_matches = 0;
    int64_t pos_hash = 0;
    int32_t last_state = 0;

    for (int r = 0; r < total_rounds; r++) {
        if (r > 0) {
            perturb_corpus_round(corpus, r);
        }
        int32_t state = 0;
        for (int32_t i = 0; i < CORPUS_BYTES; i++) {
            state = goto_tbl[(state << ALPHA_SHIFT) + corpus[i]];
            int32_t mc = out_count[state];
            if (mc > 0) {
                total_matches += (int64_t)mc;
                int64_t term = (int64_t)(i + 1) * out_weight[state] + (int64_t)mc * INT64_C(17);
                pos_hash = (pos_hash * INT64_C(31) + term) & HASH_MASK;
            }
        }
        last_state = state;
    }

    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    h = fnv64_i64(h, (int64_t)dfa.n_states);
    h = fnv64_i64(h, total_matches);
    h = fnv64_i64(h, pos_hash);
    h = fnv64_i64(h, (int64_t)last_state);

    int ok = (dfa.n_states > 0 && total_matches > 0 && pos_hash > 0) ? 1 : 0;
    printf(
        "text_aho_corasick_scan scale=%d corpus_bytes=%d patterns=%d states=%d"
        " rounds=%d total_matches=%lld pos_hash=%lld ok=%d checksum=%08x%08x\n",
        scale,
        CORPUS_BYTES,
        N_PATTERNS,
        dfa.n_states,
        total_rounds,
        (long long)total_matches,
        (long long)pos_hash,
        ok,
        h.hi,
        h.lo
    );

    free(ps.data);
    free(ps.off);
    free(ps.len);
    free(dfa.goto_tbl);
    free(dfa.fail);
    free(dfa.out_count);
    free(dfa.out_weight);
    free(queue);
    free(corpus);
    return ok ? 0 : 1;
}
