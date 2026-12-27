#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void *cr_worker(void *arg) {
    /* Bounded 8-actor ring-buffer channel relay with backpressure wrap-around */
    int64_t v = (int64_t)(intptr_t)arg;
    int64_t lane = v / 100000000LL;
    int64_t hops = v % 100000000LL;
    int64_t a0 = (lane + 1) * 101LL;
    int64_t a1 = (lane + 1) * 211LL;
    int64_t a2 = (lane + 1) * 307LL;
    int64_t a3 = (lane + 1) * 401LL;
    int64_t token = ((lane + 1) * 65521LL + 19LL) % 1000000007LL;
    int64_t head = 0;
    int64_t digest = 0;
    for (int64_t i = 0; i < hops; i++) {
        int64_t actor = head & 3LL;
        int64_t prev = (actor == 0) ? a0 : (actor == 1) ? a1 : (actor == 2) ? a2 : a3;
        int64_t next_tok = (token * 131LL + prev + head * 7LL) % 1000000007LL;
        int64_t next_state = (prev + (next_tok & 65535LL)) & 1073741823LL;
        if (actor == 0) a0 = next_state;
        else if (actor == 1) a1 = next_state;
        else if (actor == 2) a2 = next_state;
        else a3 = next_state;
        token = next_tok;
        head = (head + 1) & 15LL;
        digest ^= (next_tok & 1073741823LL);
    }
    int64_t actor_sum = (a0 + a1 + a2 + a3) % 1000000007LL;
    int64_t packed = (actor_sum << 30) | (digest & 1073741823LL);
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
    const int lanes = 8;
    const int64_t hops = 2200000LL;
    int64_t results[8];
    if (nt == 1) {
        for (int lane = 0; lane < lanes; lane++) {
            results[lane] = (int64_t)(intptr_t)cr_worker(
                (void *)(intptr_t)(lane * 100000000LL + hops));
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < lanes; base += nt) {
            int batch = (base + nt <= lanes) ? nt : (lanes - base);
            for (int j = 0; j < batch; j++) {
                int lane = base + j;
                if (pthread_create(
                        &tids[j], NULL, cr_worker,
                        (void *)(intptr_t)(lane * 100000000LL + hops)) != 0) {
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
    int64_t actor_sum = 0;
    int64_t msg_digest = 0;
    for (int i = 0; i < lanes; i++) {
        int64_t as = (results[i] >> 30) & 1073741823LL;
        int64_t dg = results[i] & 1073741823LL;
        actor_sum = (actor_sum + as) % 1000000007LL;
        msg_digest ^= dg;
    }
    printf("CHANNEL_RING_LANES=8 MSG_DIGEST=%lld ACTOR_SUM=%lld\n",
           (long long)msg_digest, (long long)actor_sum);
    return 0;
}
