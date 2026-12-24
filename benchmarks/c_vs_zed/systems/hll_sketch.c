/* 14-bit precision (16,384-register) HyperLogLog++ cardinality estimator
 * and multi-shard streaming max-register merge benchmark.
 *
 * Exercises:
 *   - 64-bit cross-lane avalanche hashing (zero-overflow 2x32-bit limbs)
 *   - 50-bit leading-zero counting (rho = clz50 + 1)
 *   - 4-shard streaming sketch ingestion with cross-shard & local duplicates
 *   - Element-wise max-register multi-shard merge
 *   - Harmonic mean estimation + Linear Counting small-range correction
 *   - Exact 64-bit FNV-1a checksum over all 16,384 merged registers & estimates
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    P_BITS = 14,
    M_REGS = 16384,
    N_SHARDS = 4,
    DEFAULT_KEYS = 32768,
    INV_POW2_LEN = 52,
    LCG_MULT = 1103515245,
    LCG_INC = 12345,
    LCG_MASK = 2147483647,
    SHARD_STRIDE = 1000003,
    LOCAL_POOL_MASK = 1023,
    SHARED_POOL_MASK = 4095,
    UNIQUE_OFFSET = 1024,
    LN_TERMS = 16
};

static const uint32_t U32_MASK = 4294967295u;
static const uint32_t REM_HI_MASK = 262143u;
static const uint32_t SALT_HI = 2654435769u;
static const uint32_t SALT_LO = 2135587861u;
static const uint32_t MIX_A = 73244475u;
static const uint32_t MIX_B = 668265261u;
static const uint32_t MIX_C = 1540483477u;
static const uint32_t MIX_D = 374761393u;

static const uint64_t FNV64_OFFSET = 14695981039346656037ULL;
static const uint64_t FNV64_PRIME = 1099511628211ULL;

static const double M_REGS_F = 16384.0;
static const double SMALL_RANGE_MULT = 2.5;
static const double LN2 = 0.69314718055994530941723212145818;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t est_e3;
    int64_t raw_e3;
    int zero_regs;
    int max_reg;
} HllStats;

static inline int64_t lcg_next(int64_t s) {
    return (s * (int64_t)LCG_MULT + (int64_t)LCG_INC) & (int64_t)LCG_MASK;
}

static inline uint64_t fnv64_step(uint64_t h, uint64_t v) {
    return (h ^ v) * FNV64_PRIME;
}

static inline Hash64 hash64_key(int64_t key) {
    uint32_t k_lo = (uint32_t)((uint64_t)key & (uint64_t)U32_MASK);
    uint32_t k_mix = (uint32_t)(((uint64_t)(key >> 16) + (uint64_t)key * 31ULL) & (uint64_t)U32_MASK);
    uint32_t h1 = k_lo ^ SALT_HI;
    uint32_t h2 = k_mix ^ SALT_LO;

    h1 = (uint32_t)(((uint64_t)(h1 ^ (h1 >> 16)) * (uint64_t)MIX_A) & (uint64_t)U32_MASK);
    h2 = (uint32_t)(((uint64_t)(h2 ^ (h2 >> 16)) * (uint64_t)MIX_B) & (uint64_t)U32_MASK);

    uint32_t r2 = (h2 >> 13) | ((h2 << 19) & U32_MASK);
    h1 ^= r2;
    uint32_t r1 = (h1 >> 15) | ((h1 << 17) & U32_MASK);
    h2 ^= r1;

    h1 = (uint32_t)(((uint64_t)(h1 ^ (h1 >> 16)) * (uint64_t)MIX_C) & (uint64_t)U32_MASK);
    h2 = (uint32_t)(((uint64_t)(h2 ^ (h2 >> 16)) * (uint64_t)MIX_D) & (uint64_t)U32_MASK);

    h1 ^= (h1 >> 16);
    h2 ^= (h2 >> 16);

    Hash64 out;
    out.hi = h1;
    out.lo = h2;
    return out;
}

static inline int clz32_pos(uint32_t x) {
    int n = 0;
    if (x < 65536u) {
        n += 16;
        x <<= 16;
    }
    if (x < 16777216u) {
        n += 8;
        x <<= 8;
    }
    if (x < 268435456u) {
        n += 4;
        x <<= 4;
    }
    if (x < 1073741824u) {
        n += 2;
        x <<= 2;
    }
    if (x < 2147483648u) {
        n += 1;
    }
    return n;
}

static inline int rho_from_hash(uint32_t h1, uint32_t h2) {
    uint32_t rem_hi = h1 & REM_HI_MASK;
    if (rem_hi != 0u) {
        return clz32_pos(rem_hi) - P_BITS + 1;
    }
    if (h2 != 0u) {
        return 19 + clz32_pos(h2);
    }
    return 51;
}

static double ln_pos(double x0) {
    double x = x0;
    int e = 0;
    while (x >= 2.0) {
        x = x * 0.5;
        e++;
    }
    double y = (x - 1.0) / (x + 1.0);
    double y2 = y * y;
    double term = y;
    double acc = 0.0;
    for (int k = 0; k < LN_TERMS; k++) {
        acc = acc + term / (double)(2 * k + 1);
        term = term * y2;
    }
    return (double)e * LN2 + 2.0 * acc;
}

static int64_t round_i64(double x) {
    return (x >= 0.0) ? (int64_t)(x + 0.5) : (int64_t)(x - 0.5);
}

static void build_inv_pow2(double *tbl) {
    double v = 1.0;
    for (int i = 0; i < INV_POW2_LEN; i++) {
        tbl[i] = v;
        v = v * 0.5;
    }
}

static void build_shard(int shard_id, int shard_keys, int *regs) {
    for (int i = 0; i < M_REGS; i++) {
        regs[i] = 0;
    }
    int64_t st = (135792469LL + (int64_t)shard_id * 26544357LL) & (int64_t)LCG_MASK;
    int64_t base = (int64_t)(shard_id + 1) * (int64_t)SHARD_STRIDE;
    for (int i = 0; i < shard_keys; i++) {
        st = lcg_next(st);
        int64_t kind = (st >> 4) & 7LL;
        int64_t key;
        if (kind == 0LL) {
            key = (st >> 7) & (int64_t)SHARED_POOL_MASK;
        } else if (kind == 1LL) {
            key = base + ((st >> 7) & (int64_t)LOCAL_POOL_MASK);
        } else {
            key = base + (int64_t)UNIQUE_OFFSET + (int64_t)i;
        }
        Hash64 h = hash64_key(key);
        int idx = (int)(h.hi >> 18);
        int rho = rho_from_hash(h.hi, h.lo);
        if (rho > regs[idx]) {
            regs[idx] = rho;
        }
    }
}

static void merge_into(int *dst, const int *src) {
    for (int i = 0; i < M_REGS; i++) {
        if (src[i] > dst[i]) {
            dst[i] = src[i];
        }
    }
}

static HllStats estimate_hll(const int *regs, const double *inv_pow2) {
    double inv_sum = 0.0;
    int zeros = 0;
    int max_reg = 0;
    for (int i = 0; i < M_REGS; i++) {
        int r = regs[i];
        inv_sum = inv_sum + inv_pow2[r];
        if (r == 0) {
            zeros++;
        }
        if (r > max_reg) {
            max_reg = r;
        }
    }
    double alpha_m = 0.7213 / (1.0 + 1.079 / M_REGS_F);
    double raw_est = alpha_m * M_REGS_F * M_REGS_F / inv_sum;
    double est = raw_est;
    if (raw_est <= SMALL_RANGE_MULT * M_REGS_F && zeros > 0) {
        est = M_REGS_F * ln_pos(M_REGS_F / (double)zeros);
    }
    HllStats s;
    s.est_e3 = round_i64(est * 1000.0);
    s.raw_e3 = round_i64(raw_est * 1000.0);
    s.zero_regs = zeros;
    s.max_reg = max_reg;
    return s;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int n_keys = (argc > 1) ? parse_pos_int(argv[1], DEFAULT_KEYS) : DEFAULT_KEYS;
    int base_keys = n_keys / N_SHARDS;
    int rem_keys = n_keys % N_SHARDS;

    double inv_pow2[INV_POW2_LEN];
    build_inv_pow2(inv_pow2);

    int *merged = (int *)malloc((size_t)M_REGS * sizeof(int));
    int *shard = (int *)malloc((size_t)M_REGS * sizeof(int));
    if (!merged || !shard) {
        free(merged);
        free(shard);
        return 1;
    }

    int64_t shard_est[N_SHARDS];
    build_shard(0, base_keys + rem_keys, merged);
    shard_est[0] = estimate_hll(merged, inv_pow2).est_e3;

    for (int s = 1; s < N_SHARDS; s++) {
        build_shard(s, base_keys, shard);
        shard_est[s] = estimate_hll(shard, inv_pow2).est_e3;
        merge_into(merged, shard);
    }

    HllStats ms = estimate_hll(merged, inv_pow2);
    uint64_t chk = FNV64_OFFSET;
    for (int i = 0; i < M_REGS; i++) {
        chk = fnv64_step(chk, (uint64_t)(uint32_t)merged[i]);
    }
    for (int s = 0; s < N_SHARDS; s++) {
        chk = fnv64_step(chk, (uint64_t)shard_est[s]);
    }
    chk = fnv64_step(chk, (uint64_t)ms.est_e3);
    chk = fnv64_step(chk, (uint64_t)ms.raw_e3);
    chk = fnv64_step(chk, (uint64_t)(uint32_t)ms.zero_regs);
    chk = fnv64_step(chk, (uint64_t)(uint32_t)ms.max_reg);

    uint32_t chk_hi = (uint32_t)(chk >> 32);
    uint32_t chk_lo = (uint32_t)(chk & (uint64_t)U32_MASK);

    printf("bench=hll_sketch n_keys=%d shards=%d precision=%d registers=%d\n",
           n_keys, N_SHARDS, P_BITS, M_REGS);
    printf("result merged_est_e3=%lld raw_est_e3=%lld zero_regs=%d max_reg=%d checksum=%08x%08x\n",
           (long long)ms.est_e3, (long long)ms.raw_e3, ms.zero_regs, ms.max_reg, chk_hi, chk_lo);

    free(merged);
    free(shard);
    return 0;
}
