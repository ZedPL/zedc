/* C99 (-O3 -ffp-contract=off -pthread) Parallel Multi-Source Dijkstra SSSP Benchmark.
 * 8 deterministic shards x 2400 16-node weighted directed graphs x 4 sources = 76,800 Dijkstra runs.
 * Distances packed 4x15-bit per 64-bit word (INF=30000); canonical tree reduction ensures
 * 1/2/4/8-core bit-identical parity with Pure-Zed.
 */

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int64_t MOD_P = 1000000007LL;
static const int64_t M30 = 1073741823LL;
static const int64_t INF_D = 30000LL;
static const int64_t D_MASK = 32767LL;
static const int64_t WORD_INF = 30000LL | (30000LL << 15) | (30000LL << 30) | (30000LL << 45);

static inline int64_t get_d(int64_t d0, int64_t d1, int64_t d2, int64_t d3, int64_t u) {
    int64_t w = (u < 4) ? d0 : (u < 8) ? d1 : (u < 12) ? d2 : d3;
    return (w >> ((u & 3) * 15)) & D_MASK;
}

static inline int64_t upd_word(int64_t w, int64_t slot, int64_t val) {
    int64_t sh = slot * 15;
    int64_t clr = w & ~(D_MASK << sh);
    return clr | ((val & D_MASK) << sh);
}

static int64_t run_dijkstra16(int64_t seed, int64_t src) {
    int64_t d0 = WORD_INF, d1 = WORD_INF, d2 = WORD_INF, d3 = WORD_INF;
    int64_t sl = src & 3;
    if (src < 4) d0 = upd_word(d0, sl, 0);
    else if (src < 8) d1 = upd_word(d1, sl, 0);
    else if (src < 12) d2 = upd_word(d2, sl, 0);
    else d3 = upd_word(d3, sl, 0);

    int64_t settled = 0;
    for (int64_t step = 0; step < 16; step++) {
        int64_t best_u = -1;
        int64_t best_d = INF_D;
        for (int64_t u = 0; u < 16; u++) {
            if ((settled & (1LL << u)) == 0) {
                int64_t du = get_d(d0, d1, d2, d3, u);
                if (du < best_d) {
                    best_d = du;
                    best_u = u;
                }
            }
        }
        if (best_u < 0) break;
        settled |= (1LL << best_u);

        /* Spine edge guarantees full reachability. */
        int64_t v0 = (best_u + 1) & 15;
        int64_t w0 = 1 + ((seed + best_u * 7) & 15);
        int64_t nd0 = best_d + w0;
        if (nd0 < get_d(d0, d1, d2, d3, v0)) {
            int64_t sv = v0 & 3;
            if (v0 < 4) d0 = upd_word(d0, sv, nd0);
            else if (v0 < 8) d1 = upd_word(d1, sv, nd0);
            else if (v0 < 12) d2 = upd_word(d2, sv, nd0);
            else d3 = upd_word(d3, sv, nd0);
        }

        /* 3 LCG weighted outgoing edges. */
        int64_t rng = (seed + best_u * 2654435761LL + 131LL) & 2147483647LL;
        for (int k = 0; k < 3; k++) {
            rng = (rng * 1103515245LL + 12345LL) & 2147483647LL;
            int64_t v = (rng >> 7) & 15;
            int64_t wt = 1 + ((rng >> 11) & 127);
            int64_t nd = best_d + wt;
            if (nd < get_d(d0, d1, d2, d3, v)) {
                int64_t sv = v & 3;
                if (v < 4) d0 = upd_word(d0, sv, nd);
                else if (v < 8) d1 = upd_word(d1, sv, nd);
                else if (v < 12) d2 = upd_word(d2, sv, nd);
                else d3 = upd_word(d3, sv, nd);
            }
        }
    }

    int64_t total = 0;
    for (int64_t u = 0; u < 16; u++) {
        total += get_d(d0, d1, d2, d3, u);
    }
    return total;
}

static void *dijk_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 1000000LL;
    int64_t instances = v % 1000000LL;
    int64_t sum = 0;
    int64_t xr = 0;
    for (int64_t i = 0; i < instances; i++) {
        int64_t seed = (sid * 104729LL + i * 7919LL + 31337LL) & 2147483647LL;
        for (int64_t s_idx = 0; s_idx < 4; s_idx++) {
            int64_t src = (sid * 3 + i + s_idx * 4) & 15;
            int64_t res = run_dijkstra16(seed, src);
            sum = (sum + res) % MOD_P;
            xr ^= ((res * 131LL + i + s_idx) & M30);
        }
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
    const int64_t instances = 2400LL;
    int64_t s[8];
    int64_t x[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)dijk_worker(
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
                        &tids[j], NULL, dijk_worker,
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
    printf("GRAPH_DIJKSTRA_PAR_SHARDS=8 N=16 DIST_SUM=%lld XOR=%lld\n",
           (long long)sum_tree, (long long)xor_tree);
    return 0;
}
