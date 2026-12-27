#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t fj_leaf(int64_t leaf_id, int64_t iters) {
    int64_t x = ((leaf_id + 1) * 1234567LL + 97LL) % 2147483647LL;
    int64_t acc = 0;
    for (int64_t i = 0; i < iters; i++) {
        x = (x * 1103515245LL + 12345LL) & 2147483647LL;
        int64_t v = (x & 65535LL) + (leaf_id * 17LL);
        acc = (acc * 31LL + v) % 1000000007LL;
    }
    return acc;
}

static int64_t fj_subtree(int64_t sid, int64_t depth, int64_t iters_per_leaf) {
    if (depth == 0) {
        return fj_leaf(sid, iters_per_leaf);
    }
    int64_t left = fj_subtree(sid * 2, depth - 1, iters_per_leaf);
    int64_t right = fj_subtree(sid * 2 + 1, depth - 1, iters_per_leaf);
    return (left * 131LL + right + depth * 997LL) % 1000000007LL;
}

static void *fj_worker(void *arg) {
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t sid = v / 100000000LL;
    int64_t iters_per_leaf = v % 100000000LL;
    int64_t res = fj_subtree(sid, 3, iters_per_leaf);
    return (void *)(intptr_t)res;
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
    const int64_t iters_per_leaf = 400000LL;
    int64_t results[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            results[sid] = (int64_t)(intptr_t)fj_worker(
                (void *)(intptr_t)(sid * 100000000LL + iters_per_leaf));
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(
                        &tids[j], NULL, fj_worker,
                        (void *)(intptr_t)(sid * 100000000LL + iters_per_leaf)) != 0) {
                    return 91;
                }
            }
            for (int j = 0; j < batch; j++) {
                void *ret = NULL;
                if (pthread_join(tids[j], &ret) != 0) {
                    return 92;
                }
                results[base + j] = (int64_t)(intptr_t)ret;
            }
        }
    }
    int64_t checksum = 0;
    int64_t merge_xor = 0;
    for (int i = 0; i < shards; i++) {
        checksum = (checksum * 131LL + results[i]) % 1000000007LL;
        merge_xor ^= results[i];
    }
    printf("FORK_JOIN_TASKS=64 CHECKSUM=%lld MERGE_XOR=%lld\n",
           (long long)checksum, (long long)merge_xor);
    return 0;
}
