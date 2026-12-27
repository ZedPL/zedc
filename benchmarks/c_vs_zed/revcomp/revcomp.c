#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t lcg_advance(int64_t seed, int64_t steps) {
    const int64_t M = 139968LL;
    int64_t a = 3877LL;
    int64_t c = 29573LL;
    int64_t ra = 1LL;
    int64_t rc = 0LL;
    int64_t k = steps;
    while (k > 0) {
        if ((k & 1LL) != 0) {
            ra = (ra * a) % M;
            rc = (rc * a + c) % M;
        }
        c = (a * c + c) % M;
        a = (a * a) % M;
        k >>= 1;
    }
    return (ra * seed + rc) % M;
}

static int64_t iub_char(int64_t r) {
    if (r < 37791LL) return 97LL;
    if (r < 54587LL) return 99LL;
    if (r < 71383LL) return 103LL;
    if (r < 109175LL) return 116LL;
    int64_t idx = ((r - 109175LL) * 11LL) / 30793LL;
    if (idx == 0) return 66LL;
    if (idx == 1) return 68LL;
    if (idx == 2) return 72LL;
    if (idx == 3) return 75LL;
    if (idx == 4) return 77LL;
    if (idx == 5) return 78LL;
    if (idx == 6) return 82LL;
    if (idx == 7) return 83LL;
    if (idx == 8) return 86LL;
    if (idx == 9) return 87LL;
    return 89LL;
}

static int64_t iupac_comp(int64_t ch) {
    int64_t u = (ch >= 97LL && ch <= 122LL) ? (ch - 32LL) : ch;
    if (u == 65LL) return 84LL;
    if (u == 84LL) return 65LL;
    if (u == 67LL) return 71LL;
    if (u == 71LL) return 67LL;
    if (u == 77LL) return 75LL;
    if (u == 75LL) return 77LL;
    if (u == 82LL) return 89LL;
    if (u == 89LL) return 82LL;
    if (u == 86LL) return 66LL;
    if (u == 66LL) return 86LL;
    if (u == 72LL) return 68LL;
    if (u == 68LL) return 72LL;
    if (u == 85LL) return 65LL;
    return u;
}

static void *revcomp_worker(void *arg) {
    int64_t sid = (int64_t)(intptr_t)arg;
    const int64_t blocks = 20000LL;
    const int64_t line_len = 60LL;
    const int64_t MOD_P = 1000000007LL;

    int64_t sd = lcg_advance(42LL, sid * blocks * line_len);
    int64_t total_hash = 0;
    int64_t tg_cnt = 0;

    for (int64_t b = 0; b < blocks; b++) {
        int64_t blk_h = 0;
        int64_t p_pow = 1;
        for (int64_t i = 0; i < line_len; i++) {
            sd = (sd * 3877LL + 29573LL) % 139968LL;
            int64_t ch = iub_char(sd);
            int64_t rc = iupac_comp(ch);
            blk_h = (blk_h + rc * p_pow) % MOD_P;
            p_pow = (p_pow * 131LL) % MOD_P;
            if (rc == 84LL || rc == 71LL) tg_cnt++;
        }
        total_hash = (total_hash * 31LL + blk_h) & 1073741823LL;
    }

    int64_t packed = ((tg_cnt & 1073741823LL) << 30) | total_hash;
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
    int64_t results[8];
    if (nt == 1) {
        for (int sid = 0; sid < shards; sid++) {
            results[sid] = (int64_t)(intptr_t)revcomp_worker((void *)(intptr_t)sid);
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(&tids[j], NULL, revcomp_worker, (void *)(intptr_t)sid) != 0) {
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
    int64_t total_tg = 0;
    int64_t merge_hash = 0;
    for (int i = 0; i < shards; i++) {
        int64_t tg = (results[i] >> 30) & 1073741823LL;
        int64_t h = results[i] & 1073741823LL;
        total_tg += tg;
        merge_hash = (merge_hash * 131LL + h) % 1000000007LL;
    }
    printf("REVCOMP_BASES=9600000 TG_COUNT=%lld HASH=%lld\n",
           (long long)total_tg, (long long)merge_hash);
    return 0;
}
