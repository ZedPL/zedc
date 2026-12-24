/* Cache-line-blocked 64-bit Bloom filter + 4-row Count-Min Sketch streaming telemetry.
 *
 * Uses SplitMix64 + MurmurHash3 fmix64 finalizers over a deterministic Zipfian stream
 * of inserts, membership queries, and heavy-hitter queries.
 *
 * CLI scaling:
 *   argv[1] <= 256  -> scale multiplier (1 -> 32,768 events, 8 -> 262,144 events)
 *   argv[1] >  256  -> explicit event count (32768 or 262144)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_EVENTS = 32768,
    BLOOM_BLOCKS = 4096,
    BLOOM_MASK = 4095,
    WORDS_PER_BLOCK = 8,
    BLOOM_WORDS = BLOOM_BLOCKS * WORDS_PER_BLOCK,
    CMS_ROWS = 4,
    CMS_WIDTH = 4096,
    CMS_MASK = 4095,
    CMS_CELLS = CMS_ROWS * CMS_WIDTH
};

static const uint64_t PRNG_SEED = 0x243f6a8885a308d3ULL;
static const uint64_t SM64_INC = 0x9e3779b97f4a7c15ULL;
static const uint64_t SM64_M1 = 0xbf58476d1ce4e5b9ULL;
static const uint64_t SM64_M2 = 0x94d049bb133111ebULL;
static const uint64_t FMIX_M1 = 0xff51afd7ed558ccdULL;
static const uint64_t FMIX_M2 = 0xc4ceb9fe1a85ec53ULL;
static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;

static inline uint64_t splitmix64_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * SM64_M1;
    z = (z ^ (z >> 27)) * SM64_M2;
    return z ^ (z >> 31);
}

static inline uint64_t fmix64(uint64_t k) {
    k ^= k >> 33;
    k *= FMIX_M1;
    k ^= k >> 33;
    k *= FMIX_M2;
    k ^= k >> 33;
    return k;
}

static inline uint64_t fnv64_step(uint64_t h, uint64_t v) {
    return (h ^ v) * FNV64_PRIME;
}

static inline void bloom_set_bit(uint64_t *bloom, uint64_t base, uint64_t bit) {
    uint64_t w = bit >> 6;
    uint64_t b = bit & 63ULL;
    bloom[base + w] |= (1ULL << b);
}

static inline int bloom_test_bit(const uint64_t *bloom, uint64_t base, uint64_t bit) {
    uint64_t w = bit >> 6;
    uint64_t b = bit & 63ULL;
    return (bloom[base + w] & (1ULL << b)) != 0ULL;
}

static inline void bloom_insert(uint64_t *bloom, uint64_t h1, uint64_t h2) {
    uint64_t base = (h1 & BLOOM_MASK) * WORDS_PER_BLOCK;
    bloom_set_bit(bloom, base, (h1 >> 12) & 511ULL);
    bloom_set_bit(bloom, base, (h1 >> 21) & 511ULL);
    bloom_set_bit(bloom, base, (h1 >> 30) & 511ULL);
    bloom_set_bit(bloom, base, h2 & 511ULL);
    bloom_set_bit(bloom, base, (h2 >> 9) & 511ULL);
    bloom_set_bit(bloom, base, (h2 >> 18) & 511ULL);
}

static inline int bloom_query(const uint64_t *bloom, uint64_t h1, uint64_t h2) {
    uint64_t base = (h1 & BLOOM_MASK) * WORDS_PER_BLOCK;
    if (!bloom_test_bit(bloom, base, (h1 >> 12) & 511ULL)) return 0;
    if (!bloom_test_bit(bloom, base, (h1 >> 21) & 511ULL)) return 0;
    if (!bloom_test_bit(bloom, base, (h1 >> 30) & 511ULL)) return 0;
    if (!bloom_test_bit(bloom, base, h2 & 511ULL)) return 0;
    if (!bloom_test_bit(bloom, base, (h2 >> 9) & 511ULL)) return 0;
    return bloom_test_bit(bloom, base, (h2 >> 18) & 511ULL);
}

static inline void cms_add(int64_t *cms, uint64_t h1, uint64_t h2, int64_t wt) {
    uint64_t c0 = (h1 >> 40) & CMS_MASK;
    uint64_t c1 = (h1 >> 52) & CMS_MASK;
    uint64_t c2 = (h2 >> 27) & CMS_MASK;
    uint64_t c3 = (h2 >> 39) & CMS_MASK;
    cms[0 * CMS_WIDTH + c0] += wt;
    cms[1 * CMS_WIDTH + c1] += wt;
    cms[2 * CMS_WIDTH + c2] += wt;
    cms[3 * CMS_WIDTH + c3] += wt;
}

static inline int64_t cms_query(const int64_t *cms, uint64_t h1, uint64_t h2) {
    uint64_t c0 = (h1 >> 40) & CMS_MASK;
    uint64_t c1 = (h1 >> 52) & CMS_MASK;
    uint64_t c2 = (h2 >> 27) & CMS_MASK;
    uint64_t c3 = (h2 >> 39) & CMS_MASK;
    int64_t m = cms[0 * CMS_WIDTH + c0];
    int64_t v1 = cms[1 * CMS_WIDTH + c1];
    int64_t v2 = cms[2 * CMS_WIDTH + c2];
    int64_t v3 = cms[3 * CMS_WIDTH + c3];
    if (v1 < m) m = v1;
    if (v2 < m) m = v2;
    if (v3 < m) m = v3;
    return m;
}

static inline uint64_t zipf_rank(uint64_t u) {
    uint64_t p = u & 0xFFFFFULL;
    uint64_t q = (u >> 20) & 0xFFFFFULL;
    if (p < 131072ULL) return q & 3ULL;
    if (p < 262144ULL) return 4ULL + (q & 15ULL);
    if (p < 425984ULL) return 20ULL + (q & 63ULL);
    if (p < 622592ULL) return 84ULL + (q & 255ULL);
    if (p < 819200ULL) return 340ULL + (q & 1023ULL);
    if (p < 950272ULL) return 1364ULL + (q & 4095ULL);
    return 5460ULL + (q & 65535ULL);
}

static int parse_events(const char *s) {
    if (!s || !s[0]) return BASE_EVENTS;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return BASE_EVENTS;
        acc = acc * 10 + (s[i] - '0');
    }
    if (acc <= 0) return BASE_EVENTS;
    return (acc <= 256) ? (int)(acc * BASE_EVENTS) : (int)acc;
}

int main(int argc, char **argv) {
    int n_events = (argc > 1) ? parse_events(argv[1]) : BASE_EVENTS;
    int64_t hh_thresh = n_events / 1024;
    if (hh_thresh < 16) hh_thresh = 16;

    uint64_t *bloom = (uint64_t *)calloc((size_t)BLOOM_WORDS, sizeof(uint64_t));
    int64_t *cms = (int64_t *)calloc((size_t)CMS_CELLS, sizeof(int64_t));
    if (!bloom || !cms) {
        free(bloom);
        free(cms);
        return 1;
    }

    uint64_t rng = PRNG_SEED;
    uint64_t chk = FNV64_OFFSET;
    int64_t inserts = 0;
    int64_t queries = 0;
    int64_t bloom_hits = 0;
    int64_t bloom_fp = 0;
    int64_t hh_hits = 0;
    int64_t freq_sum = 0;
    int64_t hh_freq_sum = 0;

    for (int i = 0; i < n_events; i++) {
        rng += SM64_INC;
        uint64_t u = splitmix64_mix(rng);
        uint64_t rank = zipf_rank(u);
        uint64_t key = fmix64(rank + 1ULL);
        uint64_t h1 = fmix64(key);
        uint64_t h2 = splitmix64_mix(key ^ SM64_INC);
        uint64_t op = (u >> 40) & 7ULL;
        int64_t wt = (int64_t)(((u >> 43) & 3ULL) + 1ULL);

        if (op < 4ULL) {
            bloom_insert(bloom, h1, h2);
            cms_add(cms, h1, h2, wt);
            inserts++;
        } else if (op < 6ULL) {
            queries++;
            int hit = bloom_query(bloom, h1, h2);
            if (hit) {
                int64_t est = cms_query(cms, h1, h2);
                bloom_hits++;
                freq_sum += est;
                chk = fnv64_step(chk, (uint64_t)est);
            } else {
                chk = fnv64_step(chk, 0ULL);
            }
            if (op == 5ULL) {
                uint64_t neg_key = fmix64(1000000ULL + (uint64_t)i);
                uint64_t nh1 = fmix64(neg_key);
                uint64_t nh2 = splitmix64_mix(neg_key ^ SM64_INC);
                int nhit = bloom_query(bloom, nh1, nh2);
                if (nhit) bloom_fp++;
                chk = fnv64_step(chk, (uint64_t)nhit);
            }
        } else {
            queries++;
            int hit = bloom_query(bloom, h1, h2);
            if (hit) {
                int64_t est = cms_query(cms, h1, h2);
                bloom_hits++;
                freq_sum += est;
                if (est >= hh_thresh) {
                    hh_hits++;
                    hh_freq_sum += est;
                    chk = fnv64_step(fnv64_step(chk, key), (uint64_t)est);
                } else {
                    chk = fnv64_step(chk, (uint64_t)est);
                }
            } else {
                chk = fnv64_step(chk, 0ULL);
            }
        }
    }

    for (uint64_t r = 0; r < 64ULL; r++) {
        uint64_t key = fmix64(r + 1ULL);
        uint64_t h1 = fmix64(key);
        uint64_t h2 = splitmix64_mix(key ^ SM64_INC);
        int hit = bloom_query(bloom, h1, h2);
        int64_t est = hit ? cms_query(cms, h1, h2) : 0;
        chk = fnv64_step(chk, (uint64_t)est);
    }

    chk = fnv64_step(chk, (uint64_t)inserts);
    chk = fnv64_step(chk, (uint64_t)queries);
    chk = fnv64_step(chk, (uint64_t)bloom_hits);
    chk = fnv64_step(chk, (uint64_t)bloom_fp);
    chk = fnv64_step(chk, (uint64_t)hh_hits);
    chk = fnv64_step(chk, (uint64_t)freq_sum);
    chk = fnv64_step(chk, (uint64_t)hh_freq_sum);

    printf("bench=bloom_cms events=%d blocks=%d cms_rows=%d cms_width=%d\n",
           n_events, BLOOM_BLOCKS, CMS_ROWS, CMS_WIDTH);
    printf("result inserts=%lld queries=%lld bloom_hits=%lld bloom_fp=%lld "
           "hh_hits=%lld freq_sum=%lld hh_freq_sum=%lld fnv64=%016llx\n",
           (long long)inserts, (long long)queries, (long long)bloom_hits,
           (long long)bloom_fp, (long long)hh_hits, (long long)freq_sum,
           (long long)hh_freq_sum, (unsigned long long)chk);

    free(bloom);
    free(cms);
    return 0;
}
