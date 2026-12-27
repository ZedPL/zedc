/* C99 (-O3 -ffp-contract=off -pthread) Parallel Fixed-Point Damped PageRank Benchmark.
 * 8 deterministic shards x 1600 12-node directed graphs (with dangling nodes) x 20 power iterations.
 * Ranks packed 2x28-bit per 64-bit word (SCALE=1,000,000, d=0.85); exact integer arithmetic
 * guarantees 1/2/4/8-core bit-identical parity with Pure-Zed.
 */

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int64_t MOD_P = 1000000007LL;
static const int64_t M30 = 1073741823LL;
static const int64_t SCALE = 1000000LL;
static const int64_t R_MASK = 268435455LL;
static const int64_t INIT_W = 1000000LL | (1000000LL << 28);

static inline int64_t out_mask12(int64_t seed, int64_t u) {
    if (u == (seed % 12)) return 0;
    int64_t m = 1LL << ((u + 1) % 12);
    int64_t s = (seed + u * 2654435761LL + 73LL) & 2147483647LL;
    for (int k = 0; k < 2; k++) {
        s = (s * 1103515245LL + 12345LL) & 2147483647LL;
        int64_t v = (s >> 7) % 12;
        m |= (1LL << v);
    }
    return m;
}

static inline int64_t popcount12(int64_t x) {
    int64_t c = 0;
    while (x != 0) {
        x &= (x - 1);
        c++;
    }
    return c;
}

static inline int64_t get_r(int64_t r0, int64_t r1, int64_t r2, int64_t r3,
                            int64_t r4, int64_t r5, int64_t u) {
    int64_t w = (u < 2) ? r0 : (u < 4) ? r1 : (u < 6) ? r2 :
                (u < 8) ? r3 : (u < 10) ? r4 : r5;
    return ((u & 1) == 0) ? (w & R_MASK) : ((w >> 28) & R_MASK);
}

static inline int64_t pack2(int64_t a, int64_t b) {
    return (a & R_MASK) | ((b & R_MASK) << 28);
}

static int64_t run_pagerank12(int64_t seed) {
    int64_t r0 = INIT_W, r1 = INIT_W, r2 = INIT_W;
    int64_t r3 = INIT_W, r4 = INIT_W, r5 = INIT_W;

    for (int it = 0; it < 20; it++) {
        int64_t dang = 0;
        for (int64_t u = 0; u < 12; u++) {
            if (out_mask12(seed, u) == 0) {
                dang += get_r(r0, r1, r2, r3, r4, r5, u);
            }
        }
        int64_t base = (15LL * SCALE) / 100LL + (85LL * dang) / 1200LL;
        int64_t nr[12];
        for (int64_t v = 0; v < 12; v++) {
            int64_t vbit = 1LL << v;
            int64_t contrib = 0;
            for (int64_t u = 0; u < 12; u++) {
                int64_t om = out_mask12(seed, u);
                if ((om & vbit) != 0) {
                    int64_t deg = popcount12(om);
                    contrib += get_r(r0, r1, r2, r3, r4, r5, u) / deg;
                }
            }
            nr[v] = base + (85LL * contrib) / 100LL;
        }
        r0 = pack2(nr[0], nr[1]);
        r1 = pack2(nr[2], nr[3]);
        r2 = pack2(nr[4], nr[5]);
        r3 = pack2(nr[6], nr[7]);
        r4 = pack2(nr[8], nr[9]);
        r5 = pack2(nr[10], nr[11]);
    }

    int64_t h = 0;
    for (int64_t u = 0; u < 12; u++) {
        int64_t ru = get_r(r0, r1, r2, r3, r4, r5, u);
        h = (h * 31LL + ru) % MOD_P;
    }
    return h;
}

static void *pr_graph_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 1000000LL;
    int64_t instances = v % 1000000LL;
    int64_t sum = 0;
    int64_t xr = 0;
    for (int64_t i = 0; i < instances; i++) {
        int64_t seed = (sid * 100003LL + i * 7919LL + 4242LL) & 2147483647LL;
        int64_t res = run_pagerank12(seed);
        sum = (sum + res) % MOD_P;
        xr ^= ((res ^ (i * 131LL)) & M30);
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
    const int64_t instances = 1600LL;
    int64_t s[8];
    int64_t x[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)pr_graph_worker(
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
                        &tids[j], NULL, pr_graph_worker,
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
    printf("GRAPH_PAGERANK_PAR_SHARDS=8 N=12 RANK_SUM=%lld XOR=%lld\n",
           (long long)sum_tree, (long long)xor_tree);
    return 0;
}
