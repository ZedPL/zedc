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

static int64_t iub_code(int64_t r) {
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

static int64_t homo_code(int64_t r) {
    if (r < 42404LL) return 97LL;
    if (r < 70116LL) return 99LL;
    if (r < 97766LL) return 103LL;
    return 116LL;
}

static void *fasta_worker(void *arg) {
    int64_t sid = (int64_t)(intptr_t)arg;
    const int64_t chunk = 200000LL;
    const int64_t alu_len = 2LL * chunk;
    const int64_t iub_len = 3LL * chunk;
    const int64_t homo_len = 5LL * chunk;
    const int64_t total_iub = 8LL * iub_len;

    int64_t hash = 2166136261LL;
    int64_t ac_cnt = 0;

    int64_t alu_pos = (sid * alu_len) % 287LL;
    for (int64_t i = 0; i < alu_len; i++) {
        int64_t b2 = (alu_pos * 5LL + 3LL) & 3LL;
        int64_t ch = (b2 == 0) ? 65LL : (b2 == 1) ? 67LL : (b2 == 2) ? 71LL : 84LL;
        hash = ((hash ^ ch) * 16777619LL) & 1073741823LL;
        if (b2 < 2) ac_cnt++;
        alu_pos++;
        if (alu_pos == 287LL) alu_pos = 0;
    }

    int64_t sd = lcg_advance(42LL, sid * iub_len);
    for (int64_t i = 0; i < iub_len; i++) {
        sd = (sd * 3877LL + 29573LL) % 139968LL;
        int64_t ch = iub_code(sd);
        hash = ((hash ^ ch) * 16777619LL) & 1073741823LL;
        if (ch == 97LL || ch == 99LL) ac_cnt++;
    }

    int64_t sd2 = lcg_advance(42LL, total_iub + sid * homo_len);
    for (int64_t i = 0; i < homo_len; i++) {
        sd2 = (sd2 * 3877LL + 29573LL) % 139968LL;
        int64_t ch = homo_code(sd2);
        hash = ((hash ^ ch) * 16777619LL) & 1073741823LL;
        if (ch == 97LL || ch == 99LL) ac_cnt++;
    }

    int64_t packed = ((ac_cnt & 1073741823LL) << 30) | hash;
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
            results[sid] = (int64_t)(intptr_t)fasta_worker((void *)(intptr_t)sid);
        }
    } else {
        pthread_t tids[16];
        for (int base = 0; base < shards; base += nt) {
            int batch = (base + nt <= shards) ? nt : (shards - base);
            for (int j = 0; j < batch; j++) {
                int sid = base + j;
                if (pthread_create(&tids[j], NULL, fasta_worker, (void *)(intptr_t)sid) != 0) {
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
    int64_t total_ac = 0;
    int64_t merge_hash = 0;
    for (int i = 0; i < shards; i++) {
        int64_t ac = (results[i] >> 30) & 1073741823LL;
        int64_t h = results[i] & 1073741823LL;
        total_ac += ac;
        merge_hash = (merge_hash * 131LL + h) % 1000000007LL;
    }
    printf("FASTA_BASES=16000000 AC_COUNT=%lld HASH=%lld\n",
           (long long)total_ac, (long long)merge_hash);
    return 0;
}
