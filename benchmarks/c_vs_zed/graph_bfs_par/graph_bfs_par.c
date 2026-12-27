/* C99 (-O3 -ffp-contract=off -pthread) Parallel Multi-Source Level-Synchronous BFS Benchmark.
 * 8 deterministic shards x 2400 48-node directed graphs x 4 sources = 76,800 BFS traversals.
 * Canonical balanced binary tree reduction guarantees 1/2/4/8-core bit-identical parity.
 */

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const int64_t MOD_P = 1000000007LL;
static const int64_t M30 = 1073741823LL;
static const int64_t ALL48 = (1LL << 48) - 1LL;

static inline int64_t adj_mask48(int64_t seed, int64_t u) {
    int64_t v0 = (u + 1) % 48;
    int64_t m = 1LL << v0;
    int64_t s = (seed + u * 2654435761LL + 97LL) & 2147483647LL;
    for (int k = 0; k < 3; k++) {
        s = (s * 1103515245LL + 12345LL) & 2147483647LL;
        int64_t v = (s >> 7) % 48;
        m |= (1LL << v);
    }
    return m;
}

static inline int64_t popcount48(int64_t x) {
    int64_t c = 0;
    while (x != 0) {
        x &= (x - 1);
        c++;
    }
    return c;
}

static int64_t run_bfs48(int64_t seed, int64_t src) {
    int64_t visited = 1LL << src;
    int64_t frontier = visited;
    int64_t level = 0;
    int64_t dist_sum = 0;
    int64_t max_d = 0;
    while (frontier != 0) {
        int64_t next_f = 0;
        for (int64_t u = 0; u < 48; u++) {
            if ((frontier & (1LL << u)) != 0) {
                next_f |= adj_mask48(seed, u);
            }
        }
        next_f &= (ALL48 ^ visited);
        if (next_f != 0) {
            level++;
            int64_t cnt = popcount48(next_f);
            dist_sum += level * cnt;
            visited |= next_f;
            max_d = level;
        }
        frontier = next_f;
    }
    return dist_sum * 64 + max_d;
}

static void *bfs_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 1000000LL;
    int64_t instances = v % 1000000LL;
    int64_t sum = 0;
    int64_t xr = 0;
    for (int64_t i = 0; i < instances; i++) {
        int64_t seed = ((sid * 100003LL + i * 7919LL + 1337LL) & 2147483647LL);
        for (int64_t s_idx = 0; s_idx < 4; s_idx++) {
            int64_t src = (sid * 5 + i + s_idx * 11) % 48;
            int64_t res = run_bfs48(seed, src);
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
            int64_t rv = (int64_t)(intptr_t)bfs_worker(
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
                        &tids[j], NULL, bfs_worker,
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
    printf("GRAPH_BFS_PAR_SHARDS=8 N=48 DIST_SUM=%lld XOR=%lld\n",
           (long long)sum_tree, (long long)xor_tree);
    return 0;
}
