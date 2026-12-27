/* C99 (-O3 -ffp-contract=off -pthread) Parallel Bit-Parallel FW-BW Exact SCC Benchmark.
 * 8 deterministic shards x 1200 32-node community-structured directed graphs = 9,600 SCC decompositions.
 * Forward-Backward reachability closure finds exact Strongly Connected Components with canonical
 * 8-shard tree reduction for 1/2/4/8-core bit-identical parity with Pure-Zed.
 */

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int64_t MOD_P = 1000000007LL;
static const int64_t M30 = 1073741823LL;
static const int64_t ALL32 = 4294967295LL;

static inline int64_t adj_mask32(int64_t seed, int64_t u) {
    int64_t c = u >> 3;
    int64_t off = u & 7;
    int64_t m = 0;
    if (((seed + c * 17LL) & 3) != 0) {
        m |= (1LL << ((c << 3) + ((off + 1) & 7)));
    }
    int64_t s = (seed + u * 2654435761LL + 59LL) & 2147483647LL;
    s = (s * 1103515245LL + 12345LL) & 2147483647LL;
    if (((s >> 5) & 3) != 0) {
        int64_t v1 = (c << 3) + ((s >> 7) & 7);
        m |= (1LL << v1);
    }
    s = (s * 1103515245LL + 12345LL) & 2147483647LL;
    if (((s >> 5) & 7) < 2) {
        int64_t v2 = (s >> 8) & 31;
        m |= (1LL << v2);
    }
    return m;
}

static inline int64_t popcount32(int64_t x) {
    int64_t c = 0;
    while (x != 0) {
        x &= (x - 1);
        c++;
    }
    return c;
}

static int64_t bfs_fwd32(int64_t seed, int64_t start_bit, int64_t allowed) {
    int64_t reached = start_bit;
    int64_t frontier = start_bit;
    while (frontier != 0) {
        int64_t nf = 0;
        for (int64_t u = 0; u < 32; u++) {
            if ((frontier & (1LL << u)) != 0) {
                nf |= adj_mask32(seed, u);
            }
        }
        nf &= (allowed & (ALL32 ^ reached));
        reached |= nf;
        frontier = nf;
    }
    return reached;
}

static int64_t bfs_bwd32(int64_t seed, int64_t start_bit, int64_t allowed) {
    int64_t reached = start_bit;
    int64_t frontier = start_bit;
    while (frontier != 0) {
        int64_t rem = allowed & (ALL32 ^ reached);
        int64_t nf = 0;
        for (int64_t u = 0; u < 32; u++) {
            int64_t ub = 1LL << u;
            if ((rem & ub) != 0) {
                if ((adj_mask32(seed, u) & frontier) != 0) {
                    nf |= ub;
                }
            }
        }
        reached |= nf;
        frontier = nf;
    }
    return reached;
}

static int64_t run_scc32(int64_t seed) {
    int64_t assigned = 0;
    int64_t scc_cnt = 0;
    int64_t max_scc = 0;
    int64_t h = 0;
    for (int64_t p = 0; p < 32; p++) {
        int64_t pb = 1LL << p;
        if ((assigned & pb) == 0) {
            int64_t unass = ALL32 ^ assigned;
            int64_t fwd = bfs_fwd32(seed, pb, unass);
            int64_t bwd = bfs_bwd32(seed, pb, unass);
            int64_t scc = fwd & bwd;
            int64_t sz = popcount32(scc);
            scc_cnt++;
            if (sz > max_scc) max_scc = sz;
            assigned |= scc;
            h = (h * 31LL + p * 37LL + sz * 131LL) % MOD_P;
        }
    }
    return (h + scc_cnt * 1009LL + max_scc * 17LL) % MOD_P;
}

static void *scc_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 1000000LL;
    int64_t instances = v % 1000000LL;
    int64_t sum = 0;
    int64_t xr = 0;
    for (int64_t i = 0; i < instances; i++) {
        int64_t seed = (sid * 100003LL + i * 7919LL + 9001LL) & 2147483647LL;
        int64_t res = run_scc32(seed);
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
    const int64_t instances = 1200LL;
    int64_t s[8];
    int64_t x[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            int64_t rv = (int64_t)(intptr_t)scc_worker(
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
                        &tids[j], NULL, scc_worker,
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
    printf("GRAPH_SCC_PAR_SHARDS=8 N=32 SCC_SUM=%lld XOR=%lld\n",
           (long long)sum_tree, (long long)xor_tree);
    return 0;
}
