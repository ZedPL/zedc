#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t bt_eval(int64_t depth, int64_t node_id) {
    int64_t id_m = node_id & 1073741823LL;
    if (depth == 0) {
        int64_t h = ((id_m * 1103515245LL + 12345LL) >> 16) & 1073741823LL;
        return (1LL << 32) | h;
    }
    int64_t l = bt_eval(depth - 1, (id_m * 2 + 1) & 1073741823LL);
    int64_t r = bt_eval(depth - 1, (id_m * 2 + 2) & 1073741823LL);
    int64_t cnt = (l >> 32) + (r >> 32) + 1LL;
    int64_t lh = l & 1073741823LL;
    int64_t rh = r & 1073741823LL;
    int64_t h = (lh * 31LL + rh + id_m + depth) & 1073741823LL;
    return (cnt << 32) | h;
}

/* Read once before starting any worker. */
static int workload_scale = 1;

static void *bt_worker(void *arg) {
    int64_t sid = (int64_t)(intptr_t)arg;
    const int64_t min_depth = 4;
    const int64_t max_depth = 16;
    int64_t total_nodes = 0;
    int64_t total_hash = 0;
    for (int64_t d = min_depth; d <= max_depth; d += 2) {
        int64_t iters_all = workload_scale * (1LL << (max_depth - d + min_depth));
        int64_t lo = (iters_all * sid) / 8LL;
        int64_t hi = (iters_all * (sid + 1)) / 8LL;
        for (int64_t k = lo; k < hi; k++) {
            int64_t seed = ((d << 16) + k + 1) & 1073741823LL;
            int64_t res = bt_eval(d, seed);
            total_nodes += (res >> 32);
            total_hash = (total_hash * 131LL + (res & 1073741823LL)) & 1073741823LL;
        }
    }
    int64_t packed = ((total_nodes & 1073741823LL) << 30) | total_hash;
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

int main(int argc, char **argv) {
    if (argc > 1) {
        int n = 0;
        for (const char *p = argv[1]; *p; p++) {
            if (*p < '0' || *p > '9') return 2;
            n = n * 10 + (*p - '0');
            if (n > 64) return 2;
        }
        if (n == 0) return 2;
        workload_scale = n;
    }
    int nt = get_threads();
    const int shards = 8;
    int64_t stretch = bt_eval(17, 1);
    int64_t long_lived = bt_eval(16, 2);
    int64_t results[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            results[sid] = (int64_t)(intptr_t)bt_worker((void *)(intptr_t)sid);
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(&tids[j], NULL, bt_worker, (void *)(intptr_t)sid) != 0) {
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
    int64_t total_nodes = 0;
    int64_t merge_hash = 0;
    for (int i = 0; i < shards; i++) {
        int64_t n = (results[i] >> 30) & 1073741823LL;
        int64_t h = results[i] & 1073741823LL;
        total_nodes += n;
        merge_hash = (merge_hash * 131LL + h) % 1000000007LL;
    }
    printf("BINARY_TREES STRETCH=%lld LONG_LIVED=%lld NODES=%lld HASH=%lld\n",
           (long long)(stretch >> 32), (long long)(long_lived >> 32),
           (long long)total_nodes, (long long)merge_hash);
    return 0;
}
