#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BLOOM_BLOCKS = 64,
    BLOOM_BLOCK_MASK = 63,
    BLOOM_BLOCK_WORDS = 16,
    BLOOM_WORDS = 1024,
    BLOOM_BLOCK_BIT_MASK = 511,
    BLOOM_K = 6,
    CUCKOO_BUCKETS = 1024,
    CUCKOO_BUCKET_MASK = 1023,
    BUCKET_WAYS = 4,
    CUCKOO_SLOTS = 4096,
    FP_MASK = 4095,
    MAX_KICKS = 500,
    INSERT_N = 3600,
    DELETE_STEP = 3,
    REINSERT_N = 600,
    AUDIT_N = 4096,
    KEY_STRIDE = 100000,
    AUDIT_OFFSET = 50000
};

static const int64_t U32_MASK = 4294967295LL;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t FNV_INIT_HI = 3421674724LL;
static const int64_t FNV_INIT_LO = 2216829733LL;
static const int64_t MIX_MUL1 = 1597334677LL;
static const int64_t MIX_MUL2 = 1664525LL;
static const int64_t MIX_ADD2 = 1013904223LL;
static const int64_t HASH_B_SALT = 134775813LL;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & LCG_MASK;
}

static int64_t hash32(int64_t x) {
    int64_t u = x & U32_MASK;
    int64_t h0 = ((u ^ (u >> 16)) * MIX_MUL1) & U32_MASK;
    int64_t h1 = (((h0 ^ (h0 >> 15)) * MIX_MUL2) + MIX_ADD2) & U32_MASK;
    return (h1 ^ (h1 >> 16)) & U32_MASK;
}

static int64_t hash32_b(int64_t x) {
    return hash32((x ^ HASH_B_SALT) + 1LL);
}

static void fnv_u32(int64_t *hi, int64_t *lo, int64_t v) {
    int64_t h = *hi;
    int64_t l = *lo;
    for (int k = 0; k < 4; k++) {
        int64_t x = l ^ ((v >> (k * 8)) & 255LL);
        int64_t p = x * 435LL;
        h = (h * 435LL + (p >> 32) + (x & 16777215LL) * 256LL) & U32_MASK;
        l = p & U32_MASK;
    }
    *hi = h;
    *lo = l;
}

static void bloom_insert(int64_t *bf, int64_t key) {
    int64_t h1 = hash32(key);
    int64_t h2 = hash32_b(key) | 1LL;
    int64_t base = (h1 & BLOOM_BLOCK_MASK) << 4;
    int64_t h1_hi = h1 >> 8;
    for (int p = 0; p < BLOOM_K; p++) {
        int64_t bit = (h1_hi + (int64_t)p * h2) & BLOOM_BLOCK_BIT_MASK;
        int64_t w = base + (bit >> 5);
        int64_t mask = 1LL << (bit & 31LL);
        bf[w] |= mask;
    }
}

static int bloom_lookup(const int64_t *bf, int64_t key) {
    int64_t h1 = hash32(key);
    int64_t h2 = hash32_b(key) | 1LL;
    int64_t base = (h1 & BLOOM_BLOCK_MASK) << 4;
    int64_t h1_hi = h1 >> 8;
    for (int p = 0; p < BLOOM_K; p++) {
        int64_t bit = (h1_hi + (int64_t)p * h2) & BLOOM_BLOCK_BIT_MASK;
        int64_t w = base + (bit >> 5);
        int64_t mask = 1LL << (bit & 31LL);
        if ((bf[w] & mask) == 0LL) {
            return 0;
        }
    }
    return 1;
}

static int64_t cuckoo_fp(int64_t key) {
    int64_t raw = hash32_b(key) & FP_MASK;
    return raw == 0LL ? 1LL : raw;
}

static int64_t cuckoo_i1(int64_t key) {
    return hash32(key) & CUCKOO_BUCKET_MASK;
}

static int64_t cuckoo_alt(int64_t idx, int64_t fp) {
    return (idx ^ hash32(fp)) & CUCKOO_BUCKET_MASK;
}

static int bucket_find_slot(const int64_t *tbl, int64_t b, int64_t target) {
    int64_t base = b << 2;
    for (int s = 0; s < BUCKET_WAYS; s++) {
        if (tbl[base + s] == target) {
            return s;
        }
    }
    return -1;
}

static int cuckoo_insert(int64_t *tbl, int64_t key, int64_t *rng, int64_t *kicks_out) {
    int64_t fp = cuckoo_fp(key);
    int64_t i1 = cuckoo_i1(key);
    int64_t i2 = cuckoo_alt(i1, fp);
    int s1 = bucket_find_slot(tbl, i1, 0LL);
    if (s1 >= 0) {
        tbl[(i1 << 2) + s1] = fp;
        *kicks_out = 0LL;
        return 1;
    }
    int s2 = bucket_find_slot(tbl, i2, 0LL);
    if (s2 >= 0) {
        tbl[(i2 << 2) + s2] = fp;
        *kicks_out = 0LL;
        return 1;
    }
    int64_t r = lcg_next(*rng);
    int64_t cur_b = (((r >> 4) & 1LL) == 0LL) ? i1 : i2;
    int64_t cur_fp = fp;
    int64_t kicks = 0LL;
    int placed = 0;
    for (int k = 0; k < MAX_KICKS && !placed; k++) {
        r = lcg_next(r);
        int64_t slot = (r >> 4) & 3LL;
        int64_t pos = (cur_b << 2) + slot;
        int64_t evicted = tbl[pos];
        tbl[pos] = cur_fp;
        int64_t next_b = cuckoo_alt(cur_b, evicted);
        kicks++;
        int empty = bucket_find_slot(tbl, next_b, 0LL);
        if (empty >= 0) {
            tbl[(next_b << 2) + empty] = evicted;
            placed = 1;
        } else {
            cur_b = next_b;
            cur_fp = evicted;
        }
    }
    *rng = r;
    *kicks_out = kicks;
    return placed;
}

static int cuckoo_lookup(const int64_t *tbl, int64_t key) {
    int64_t fp = cuckoo_fp(key);
    int64_t i1 = cuckoo_i1(key);
    if (bucket_find_slot(tbl, i1, fp) >= 0) {
        return 1;
    }
    int64_t i2 = cuckoo_alt(i1, fp);
    return bucket_find_slot(tbl, i2, fp) >= 0;
}

static int cuckoo_delete(int64_t *tbl, int64_t key) {
    int64_t fp = cuckoo_fp(key);
    int64_t i1 = cuckoo_i1(key);
    int s1 = bucket_find_slot(tbl, i1, fp);
    if (s1 >= 0) {
        tbl[(i1 << 2) + s1] = 0LL;
        return 1;
    }
    int64_t i2 = cuckoo_alt(i1, fp);
    int s2 = bucket_find_slot(tbl, i2, fp);
    if (s2 >= 0) {
        tbl[(i2 << 2) + s2] = 0LL;
        return 1;
    }
    return 0;
}

static void run_round(int64_t round_idx, int64_t *tot) {
    int64_t bf[BLOOM_WORDS];
    int64_t tbl[CUCKOO_SLOTS];
    memset(bf, 0, sizeof(bf));
    memset(tbl, 0, sizeof(tbl));

    int64_t key_base = round_idx * KEY_STRIDE + 1LL;
    int64_t rng = (192837465LL + round_idx * 1664525LL) & LCG_MASK;

    int64_t ck_ins = 0, ck_fail = 0, ck_kicks = 0, ck_max_kick = 0;
    int64_t bl_pos = 0, ck_pos = 0;
    int64_t ck_del = 0, bl_del_ret = 0, ck_del_ghost = 0;
    int64_t bl_fp = 0, ck_fp = 0;

    for (int64_t i = 0; i < INSERT_N; i++) {
        int64_t key = key_base + i;
        bloom_insert(bf, key);
        int64_t k = 0;
        if (cuckoo_insert(tbl, key, &rng, &k)) {
            ck_ins++;
        } else {
            ck_fail++;
        }
        ck_kicks += k;
        if (k > ck_max_kick) {
            ck_max_kick = k;
        }
    }

    for (int64_t i = 0; i < INSERT_N; i++) {
        int64_t key = key_base + i;
        bl_pos += bloom_lookup(bf, key);
        ck_pos += cuckoo_lookup(tbl, key);
    }

    for (int64_t i = 0; i < INSERT_N; i += DELETE_STEP) {
        int64_t key = key_base + i;
        ck_del += cuckoo_delete(tbl, key);
    }

    for (int64_t i = 0; i < INSERT_N; i += DELETE_STEP) {
        int64_t key = key_base + i;
        bl_del_ret += bloom_lookup(bf, key);
        ck_del_ghost += cuckoo_lookup(tbl, key);
    }

    for (int64_t i = 0; i < REINSERT_N; i++) {
        int64_t key = key_base + INSERT_N + i;
        bloom_insert(bf, key);
        int64_t k = 0;
        if (cuckoo_insert(tbl, key, &rng, &k)) {
            ck_ins++;
        } else {
            ck_fail++;
        }
        ck_kicks += k;
        if (k > ck_max_kick) {
            ck_max_kick = k;
        }
    }

    for (int64_t i = 0; i < REINSERT_N; i++) {
        int64_t key = key_base + INSERT_N + i;
        bl_pos += bloom_lookup(bf, key);
        ck_pos += cuckoo_lookup(tbl, key);
    }

    for (int64_t j = 0; j < AUDIT_N; j++) {
        int64_t key = key_base + AUDIT_OFFSET + j;
        bl_fp += bloom_lookup(bf, key);
        ck_fp += cuckoo_lookup(tbl, key);
    }

    int64_t fh = tot[11];
    int64_t fl = tot[12];
    for (int i = 0; i < BLOOM_WORDS; i++) {
        fnv_u32(&fh, &fl, bf[i]);
    }
    for (int i = 0; i < CUCKOO_SLOTS; i++) {
        fnv_u32(&fh, &fl, tbl[i]);
    }
    fnv_u32(&fh, &fl, ck_kicks);
    fnv_u32(&fh, &fl, bl_fp);
    fnv_u32(&fh, &fl, ck_fp);

    tot[0] += ck_ins;
    tot[1] += ck_fail;
    tot[2] += ck_kicks;
    if (ck_max_kick > tot[3]) {
        tot[3] = ck_max_kick;
    }
    tot[4] += bl_pos;
    tot[5] += ck_pos;
    tot[6] += ck_del;
    tot[7] += bl_del_ret;
    tot[8] += ck_del_ghost;
    tot[9] += bl_fp;
    tot[10] += ck_fp;
    tot[11] = fh;
    tot[12] = fl;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = argc > 1 ? parse_pos_int(argv[1], 1) : 1;
    int64_t tot[13];
    memset(tot, 0, sizeof(tot));
    tot[11] = FNV_INIT_HI;
    tot[12] = FNV_INIT_LO;

    for (int64_t r = 0; r < scale; r++) {
        run_round(r, tot);
    }

    int64_t total_audits = scale * AUDIT_N;
    int64_t bl_ppm = (tot[9] * 1000000LL) / total_audits;
    int64_t ck_ppm = (tot[10] * 1000000LL) / total_audits;

    printf(
        "bloom_cuckoo_filter scale=%" PRId64 " rounds=%" PRId64 " bloom_blocks=%d bloom_k=%d"
        " cuckoo_buckets=%d ways=%d fp_bits=12\n",
        scale, scale, BLOOM_BLOCKS, BLOOM_K, CUCKOO_BUCKETS, BUCKET_WAYS
    );
    printf(
        "inserts total=%" PRId64 " cuckoo_ok=%" PRId64 " cuckoo_fail=%" PRId64 " kicks=%" PRId64
        " max_kick=%" PRId64 "\n",
        scale * (INSERT_N + REINSERT_N), tot[0], tot[1], tot[2], tot[3]
    );
    printf(
        "lookups bloom_hits=%" PRId64 " cuckoo_hits=%" PRId64 " deletes=%" PRId64
        " bloom_del_ret=%" PRId64 " cuckoo_del_ghost=%" PRId64 "\n",
        tot[4], tot[5], tot[6], tot[7], tot[8]
    );
    printf(
        "audit neg_keys=%" PRId64 " bloom_fp=%" PRId64 " bloom_fp_ppm=%" PRId64
        " cuckoo_fp=%" PRId64 " cuckoo_fp_ppm=%" PRId64 " fnv64=%08" PRIx64 "%08" PRIx64 "\n",
        total_audits, tot[9], bl_ppm, tot[10], ck_ppm, tot[11], tot[12]
    );
    return 0;
}
