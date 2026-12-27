#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t ws_task_cost(int64_t task_id) {
    /* Deterministic skewed workload: heavy tasks on even indices, light on odd */
    int64_t bucket = task_id & 7LL;
    return 180000LL + (bucket * bucket) * 14000LL;
}

static int64_t ws_run_task(int64_t task_id) {
    int64_t steps = ws_task_cost(task_id);
    int64_t x = ((task_id + 1) * 7919LL + 104729LL) % 2147483647LL;
    int64_t acc = task_id * 131LL;
    for (int64_t i = 0; i < steps; i++) {
        x = (x * 1103515245LL + 12345LL) & 2147483647LL;
        acc = (acc * 17LL + (x & 32767LL)) % 1000000007LL;
    }
    return acc;
}

static void *ws_worker(void *arg) {
    /* Each worker owns 4 local tasks (LIFO pop) + steals 4 tasks from victim (FIFO steal) */
    int64_t sid = (int64_t)(intptr_t)arg;
    int64_t victim = (sid + 3) & 7LL;
    int64_t checksum = 0;
    /* Local LIFO pops: indices 3, 2, 1, 0 in own deque */
    for (int64_t k = 3; k >= 0; k--) {
        int64_t tid = sid * 8LL + k;
        int64_t r = ws_run_task(tid);
        checksum = (checksum * 131LL + r) % 1000000007LL;
    }
    /* Deterministic FIFO steals: indices 4, 5, 6, 7 from victim deque */
    for (int64_t k = 4; k < 8; k++) {
        int64_t tid = victim * 8LL + k;
        int64_t r = ws_run_task(tid);
        checksum = (checksum * 131LL + r) % 1000000007LL;
    }
    return (void *)(intptr_t)checksum;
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
    int64_t results[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            results[sid] = (int64_t)(intptr_t)ws_worker((void *)(intptr_t)sid);
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(&tids[j], NULL, ws_worker, (void *)(intptr_t)sid) != 0) {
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
    int64_t steal_digest = 0;
    for (int i = 0; i < shards; i++) {
        checksum = (checksum * 131LL + results[i]) % 1000000007LL;
        steal_digest ^= results[i];
    }
    printf("WORKSTEAL_TASKS=64 CHECKSUM=%lld STEAL_DIGEST=%lld\n",
           (long long)checksum, (long long)steal_digest);
    return 0;
}
