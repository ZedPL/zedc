/* C99 (-O3 -ffp-contract=off -pthread) Parallel Signed Bellman-Ford SSSP + Neg-Cycle Benchmark.
 * 8 deterministic shards x 2000 16-node signed directed graphs = 16,000 Bellman-Ford runs.
 * Biased 4x15-bit packed signed distances (BIAS=16384, INF=32767); canonical 8-shard tree
 * reduction guarantees 1/2/4/8-core bit-identical parity with Pure-Zed.
 */

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int64_t MOD_P = 1000000007LL;
static const int64_t M30 = 1073741823LL;
static const int64_t BIAS = 16384LL;
static const int64_t INF_RAW = 32767LL;
static const int64_t D_MASK = 32767LL;
static const int64_t WORD_INF = 1152921504606846975LL;

static inline int64_t get_d(int64_t d0, int64_t d1, int64_t d2, int64_t d3, int64_t u) {
    int64_t w = (u < 4) ? d0 : (u < 8) ? d1 : (u < 12) ? d2 : d3;
    return (w >> ((u & 3) * 15)) & D_MASK;
}

static inline int64_t upd_word(int64_t w, int64_t slot, int64_t val) {
    int64_t sh = slot * 15;
    int64_t clr = w & ~(D_MASK << sh);
    return clr | ((val & D_MASK) << sh);
}

static int64_t run_bf16(int64_t seed, int64_t src, int64_t *neg_out) {
    int64_t d0 = WORD_INF, d1 = WORD_INF, d2 = WORD_INF, d3 = WORD_INF;
    int64_t sl = src & 3;
    if (src < 4) d0 = upd_word(d0, sl, BIAS);
    else if (src < 8) d1 = upd_word(d1, sl, BIAS);
    else if (src < 12) d2 = upd_word(d2, sl, BIAS);
    else d3 = upd_word(d3, sl, BIAS);

    int64_t neg_cyc = 0;
    int64_t has_neg_inj = ((seed & 3) == 0) ? 1 : 0;

    for (int64_t pass = 0; pass < 16; pass++) {
        int64_t changed = 0;
        for (int64_t u = 0; u < 16; u++) {
            int64_t du = get_d(d0, d1, d2, d3, u);
            if (du == INF_RAW) continue;

            /* Edge 0: spine (or injected 4-node negative cycle on 25% of graphs). */
            int64_t v0 = (has_neg_inj && u < 4) ? ((u + 1) & 3) : ((u + 1) & 15);
            int64_t w0 = (has_neg_inj && u < 4) ? -3LL : (3LL + ((seed + u * 5LL) & 15));
            int64_t nd0 = du + w0;
            if (nd0 > 0 && nd0 < get_d(d0, d1, d2, d3, v0)) {
                if (pass == 15) {
                    neg_cyc = 1;
                } else {
                    int64_t sv = v0 & 3;
                    if (v0 < 4) d0 = upd_word(d0, sv, nd0);
                    else if (v0 < 8) d1 = upd_word(d1, sv, nd0);
                    else if (v0 < 12) d2 = upd_word(d2, sv, nd0);
                    else d3 = upd_word(d3, sv, nd0);
                    changed = 1;
                }
            }

            /* Edges 1..2: LCG signed edges (negative allowed forward u < v). */
            int64_t rng = (seed + u * 2654435761LL + 41LL) & 2147483647LL;
            for (int k = 0; k < 2; k++) {
                rng = (rng * 1103515245LL + 12345LL) & 2147483647LL;
                int64_t v = (rng >> 7) & 15;
                int64_t raw_w = (rng >> 11) & 31;
                int64_t wt = (v > u) ? (raw_w - 6LL) : (raw_w + 4LL);
                int64_t nd = du + wt;
                if (nd > 0 && nd < get_d(d0, d1, d2, d3, v)) {
                    if (pass == 15) {
                        neg_cyc = 1;
                    } else {
                        int64_t sv = v & 3;
                        if (v < 4) d0 = upd_word(d0, sv, nd);
                        else if (v < 8) d1 = upd_word(d1, sv, nd);
                        else if (v < 12) d2 = upd_word(d2, sv, nd);
                        else d3 = upd_word(d3, sv, nd);
                        changed = 1;
                    }
                }
            }
        }
        if (pass < 15 && changed == 0) break;
    }

    *neg_out = neg_cyc;
    if (neg_cyc != 0) {
        return 99991LL + (seed % 1000LL);
    }
    int64_t tot = 0;
    for (int64_t u = 0; u < 16; u++) {
        int64_t du = get_d(d0, d1, d2, d3, u);
        if (du != INF_RAW) {
            tot += (du - BIAS + 4096LL);
        }
    }
    return tot;
}

static void *bf_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 1000000LL;
    int64_t instances = v % 1000000LL;
    int64_t sum = 0;
    int64_t xr = 0;
    for (int64_t i = 0; i < instances; i++) {
        int64_t seed = (sid * 100003LL + i * 7919LL + 5557LL) & 2147483647LL;
        int64_t src = (sid + i) & 3;
        int64_t neg = 0;
        int64_t res = run_bf16(seed, src, &neg);
        sum = (sum + res + neg * 1000003LL) % MOD_P;
        xr ^= ((res * 131LL + neg * 17LL + i) & M30);
    }
    int64_t packed = (sum << 30) | (xr & M30);
    return (void *)(intptr_t)packed;
}

static int get_threads(void) {
    const char *e = getenv("ZED_THREADS");
    if (!e || !*e) e = getenv("OMP_NUM_THREADS");
    if (!e || !*e) e = getenv("C_THREADS");
    int nt = (e && *e) ? atoi(e) : 1;
    if (nt < 1) nt = 1;
    if (nt > 16) nt = 16;
    return nt;
}

int main(void) {
    int nt = get_threads();
    const int shards = 8;
    const int64_t instances = 2000LL;
    int64_t s[8];
    int64_t x[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)bf_worker(
                (void *)(intptr_t)(sid * 1000000LL + instances));
            s[sid] = (rv >> 30) & M30;
            x[sid] = rv & M30;
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(
                        &tids[j], NULL, bf_worker,
                        (void *)(intptr_t)(sid * 1000000LL + instances)) != 0) {
                    return 91;
                }
            }
            for (int j = 0; j < batch; j++) {
                void *ret = NULL;
                if (pthread_join(tids[j], &ret) != 0) {
                    return 92;
                }
                int64_t rv = (int64_t)(intptr_t)ret;
                s[base + j] = (rv >> 30) & M30;
                x[base + j] = rv & M30;
            }
        }
    }
    int64_t s01 = (s[0] + s[1]) % MOD_P;
    int64_t s23 = (s[2] + s[3]) % MOD_P;
    int64_t s45 = (s[4] + s[5]) % MOD_P;
    int64_t s67 = (s[6] + s[7]) % MOD_P;
    int64_t sum_tree = ((s01 + s23) % MOD_P + (s45 + s67) % MOD_P) % MOD_P;
    int64_t xor_tree = ((x[0] ^ x[1]) ^ (x[2] ^ x[3])) ^ ((x[4] ^ x[5]) ^ (x[6] ^ x[7]));
    printf("GRAPH_BELLMAN_FORD_PAR_SHARDS=8 N=16 DIST_SUM=%lld XOR=%lld\n",
           (long long)sum_tree, (long long)xor_tree);
    return 0;
}
