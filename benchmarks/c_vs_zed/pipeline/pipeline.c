#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void *pipe_worker(void *arg) {
    /* 4-Stage Streaming Dataflow Pipeline: Ingest -> Transform -> Filter/Hash -> Ordered Sink */
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t batch_id = v / 100000000LL;
    int64_t items = v % 100000000LL;
    int64_t seed = ((batch_id + 1) * 99991LL + 4242LL) % 2147483647LL;
    int64_t sink = 0;
    int64_t stage_xor = 0;
    for (int64_t i = 0; i < items; i++) {
        /* Stage 1: Ingest */
        seed = (seed * 1103515245LL + 12345LL) & 2147483647LL;
        int64_t s1 = (seed & 65535LL) + batch_id * 37LL;
        /* Stage 2: Transform (affine + bit-mix) */
        int64_t s2 = ((s1 * 257LL + 13LL) ^ (s1 >> 3)) & 1048575LL;
        /* Stage 3: Filter/Hash (keep items passing predicate) */
        int64_t keep = ((s2 & 3LL) != 0) ? 1LL : 0LL;
        int64_t s3 = keep ? ((s2 * 31LL + (i & 255LL)) & 1073741823LL) : 0LL;
        /* Stage 4: Sink accumulate */
        sink = (sink + s3) % 1000000007LL;
        stage_xor ^= s3;
    }
    int64_t packed = (sink << 30) | (stage_xor & 1073741823LL);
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
    const int batches = 8;
    const int64_t items = 3000000LL;
    int64_t results[8];
    if (nt == 1) {
        for (int bid = 0; bid < batches; bid++) {
            results[bid] = (int64_t)(intptr_t)pipe_worker(
                (void *)(intptr_t)(bid * 100000000LL + items));
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < batches; base += nt) {
            int batch = (base + nt <= batches) ? nt : (batches - base);
            for (int j = 0; j < batch; j++) {
                int bid = base + j;
                if (pthread_create(
                        &tids[j], NULL, pipe_worker,
                        (void *)(intptr_t)(bid * 100000000LL + items)) != 0) {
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
    int64_t sink_checksum = 0;
    int64_t stage_xor = 0;
    for (int i = 0; i < batches; i++) {
        int64_t sk = (results[i] >> 30) & 1073741823LL;
        int64_t sx = results[i] & 1073741823LL;
        sink_checksum = (sink_checksum * 131LL + sk) % 1000000007LL;
        stage_xor ^= sx;
    }
    printf("PIPELINE_BATCHES=8 SINK_CHECKSUM=%lld STAGE_XOR=%lld\n",
           (long long)sink_checksum, (long long)stage_xor);
    return 0;
}
