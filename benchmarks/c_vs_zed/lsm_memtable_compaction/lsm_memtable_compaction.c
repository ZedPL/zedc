#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    ENTRY_W = 4,
    MEM_CAP = 64,
    L0_MAX = 4,
    BLOOM_WORDS = 32,
    BLOOM_BITS = 1024,
    BLOOM_MASK = 1023,
    BLOOM_K = 4,
    OPS_PER_ROUND = 1536,
    KEY_SPACE = 1024,
    QUERY_SPACE = 1408,
    KIND_DEL = 0,
    KIND_PUT = 1,
    GET_MISS = 0,
    GET_FOUND = 1,
    GET_TOMB = 2
};

static const int64_t U32_MASK = 4294967295LL;
static const int64_t FNV_INIT_HI = 3421674724LL;
static const int64_t FNV_INIT_LO = 2216829733LL;
static const int64_t LCG_MASK = 2147483647LL;

typedef struct {
    int64_t *data;
    int64_t len;
    int64_t cap;
} IntVec;

typedef struct {
    IntVec mem;
    IntVec l0_data;
    IntVec l0_off;
    IntVec l0_len;
    IntVec l0_min;
    IntVec l0_max;
    IntVec l0_bloom;
    IntVec l1_data;
    int64_t l1_bloom[BLOOM_WORDS];
    int64_t l1_min;
    int64_t l1_max;
    int64_t l1_len;
    int64_t seq;
    int64_t st[14];
} LsmDb;

static void iv_init(IntVec *v) {
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void iv_free(IntVec *v) {
    free(v->data);
    v->data = NULL;
    v->len = 0;
    v->cap = 0;
}

static void iv_reserve(IntVec *v, int64_t need) {
    if (need <= v->cap) {
        return;
    }
    int64_t ncap = v->cap > 0 ? v->cap : 64;
    while (ncap < need) {
        ncap *= 2;
    }
    int64_t *p = (int64_t *)realloc(v->data, (size_t)ncap * sizeof(int64_t));
    if (!p) {
        abort();
    }
    v->data = p;
    v->cap = ncap;
}

static void iv_push(IntVec *v, int64_t x) {
    iv_reserve(v, v->len + 1);
    v->data[v->len++] = x;
}

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & LCG_MASK;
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

static void fnv_u64(int64_t *hi, int64_t *lo, int64_t v) {
    fnv_u32(hi, lo, v & U32_MASK);
    fnv_u32(hi, lo, (v >> 32) & U32_MASK);
}

static void bloom_hashes(int64_t key, int64_t *h1, int64_t *h2) {
    int64_t hi = FNV_INIT_HI;
    int64_t lo = FNV_INIT_LO;
    fnv_u64(&hi, &lo, key);
    fnv_u32(&hi, &lo, key ^ 1597334677LL);
    *h1 = lo;
    *h2 = hi | 1LL;
}

static void bloom_build(const int64_t *entries, int64_t n, int64_t *bloom) {
    memset(bloom, 0, (size_t)BLOOM_WORDS * sizeof(int64_t));
    for (int64_t i = 0; i < n; i++) {
        int64_t h1 = 0, h2 = 0;
        bloom_hashes(entries[i * ENTRY_W], &h1, &h2);
        for (int p = 0; p < BLOOM_K; p++) {
            int64_t idx = (h1 + (int64_t)p * h2) & BLOOM_MASK;
            int64_t w = idx >> 5;
            int64_t m = 1LL << (idx & 31LL);
            bloom[w] |= m;
        }
    }
}

static int bloom_may_contain(const int64_t *bloom, int64_t base, int64_t key) {
    int64_t h1 = 0, h2 = 0;
    bloom_hashes(key, &h1, &h2);
    for (int p = 0; p < BLOOM_K; p++) {
        int64_t idx = (h1 + (int64_t)p * h2) & BLOOM_MASK;
        int64_t w = base + (idx >> 5);
        int64_t m = 1LL << (idx & 31LL);
        if ((bloom[w] & m) == 0) {
            return 0;
        }
    }
    return 1;
}

static int64_t lower_bound_run(const int64_t *data, int64_t off, int64_t len, int64_t key) {
    int64_t lo = 0;
    int64_t hi = len;
    while (lo < hi) {
        int64_t mid = (lo + hi) >> 1;
        if (data[(off + mid) * ENTRY_W] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static void lsm_compact(LsmDb *db) {
    int64_t l0_cnt = db->l0_len.len;
    int64_t has_l1 = db->l1_len > 0 ? 1 : 0;
    int64_t k = l0_cnt + has_l1;
    int64_t pos[L0_MAX + 1];
    int64_t lim[L0_MAX + 1];
    for (int64_t s = 0; s < k; s++) {
        pos[s] = 0;
        if (s < l0_cnt) {
            lim[s] = db->l0_len.data[l0_cnt - 1 - s];
        } else {
            lim[s] = db->l1_len;
        }
    }
    IntVec out;
    iv_init(&out);
    int64_t dropped = 0;
    for (;;) {
        int64_t min_k = -1;
        for (int64_t s = 0; s < k; s++) {
            if (pos[s] < lim[s]) {
                const int64_t *src = s < l0_cnt ? db->l0_data.data : db->l1_data.data;
                int64_t off = s < l0_cnt ? db->l0_off.data[l0_cnt - 1 - s] : 0;
                int64_t key = src[(off + pos[s]) * ENTRY_W];
                if (min_k < 0 || key < min_k) {
                    min_k = key;
                }
            }
        }
        if (min_k < 0) {
            break;
        }
        int64_t best_val = 0, best_seq = -1, best_kind = 0;
        for (int64_t s = 0; s < k; s++) {
            if (pos[s] < lim[s]) {
                const int64_t *src = s < l0_cnt ? db->l0_data.data : db->l1_data.data;
                int64_t off = s < l0_cnt ? db->l0_off.data[l0_cnt - 1 - s] : 0;
                int64_t base = (off + pos[s]) * ENTRY_W;
                if (src[base] == min_k) {
                    if (src[base + 2] > best_seq) {
                        best_val = src[base + 1];
                        best_seq = src[base + 2];
                        best_kind = src[base + 3];
                    }
                    pos[s]++;
                }
            }
        }
        if (best_kind == KIND_PUT) {
            iv_push(&out, min_k);
            iv_push(&out, best_val);
            iv_push(&out, best_seq);
            iv_push(&out, KIND_PUT);
        } else {
            dropped++;
        }
    }
    iv_free(&db->l1_data);
    db->l1_data = out;
    db->l1_len = out.len >> 2;
    db->l1_min = db->l1_len > 0 ? out.data[0] : 0;
    db->l1_max = db->l1_len > 0 ? out.data[(db->l1_len - 1) * ENTRY_W] : 0;
    bloom_build(db->l1_data.data, db->l1_len, db->l1_bloom);
    db->l0_data.len = 0;
    db->l0_off.len = 0;
    db->l0_len.len = 0;
    db->l0_min.len = 0;
    db->l0_max.len = 0;
    db->l0_bloom.len = 0;
    db->st[3] += 1;
    db->st[4] += dropped;
}

static void lsm_flush(LsmDb *db) {
    int64_t n = db->mem.len >> 2;
    if (n == 0) {
        return;
    }
    int64_t bf[BLOOM_WORDS];
    bloom_build(db->mem.data, n, bf);
    int64_t off = db->l0_data.len >> 2;
    for (int64_t i = 0; i < db->mem.len; i++) {
        iv_push(&db->l0_data, db->mem.data[i]);
    }
    for (int i = 0; i < BLOOM_WORDS; i++) {
        iv_push(&db->l0_bloom, bf[i]);
    }
    iv_push(&db->l0_off, off);
    iv_push(&db->l0_len, n);
    iv_push(&db->l0_min, db->mem.data[0]);
    iv_push(&db->l0_max, db->mem.data[(n - 1) * ENTRY_W]);
    db->mem.len = 0;
    db->st[2] += 1;
    if (db->l0_len.len >= L0_MAX) {
        lsm_compact(db);
    }
}

static void lsm_write(LsmDb *db, int64_t key, int64_t val, int64_t kind) {
    db->seq += 1;
    int64_t n = db->mem.len >> 2;
    int64_t pos = lower_bound_run(db->mem.data, 0, n, key);
    if (pos < n && db->mem.data[pos * ENTRY_W] == key) {
        int64_t b = pos * ENTRY_W;
        db->mem.data[b + 1] = val;
        db->mem.data[b + 2] = db->seq;
        db->mem.data[b + 3] = kind;
    } else {
        iv_reserve(&db->mem, (n + 1) * ENTRY_W);
        int64_t b = pos * ENTRY_W;
        if (pos < n) {
            memmove(
                db->mem.data + b + ENTRY_W,
                db->mem.data + b,
                (size_t)((n - pos) * ENTRY_W) * sizeof(int64_t)
            );
        }
        db->mem.data[b] = key;
        db->mem.data[b + 1] = val;
        db->mem.data[b + 2] = db->seq;
        db->mem.data[b + 3] = kind;
        db->mem.len = (n + 1) * ENTRY_W;
    }
    if (kind == KIND_PUT) {
        db->st[0] += 1;
    } else {
        db->st[1] += 1;
    }
    if ((db->mem.len >> 2) >= MEM_CAP) {
        lsm_flush(db);
    }
}

static void lsm_get(LsmDb *db, int64_t key) {
    int64_t status = GET_MISS;
    int64_t val = 0;
    int64_t mem_n = db->mem.len >> 2;
    if (mem_n > 0) {
        int64_t p = lower_bound_run(db->mem.data, 0, mem_n, key);
        if (p < mem_n && db->mem.data[p * ENTRY_W] == key) {
            int64_t knd = db->mem.data[p * ENTRY_W + 3];
            status = knd == KIND_PUT ? GET_FOUND : GET_TOMB;
            val = knd == KIND_PUT ? db->mem.data[p * ENTRY_W + 1] : 0;
        }
    }
    if (status == GET_MISS) {
        for (int64_t idx = db->l0_len.len - 1; idx >= 0; idx--) {
            if (key >= db->l0_min.data[idx] && key <= db->l0_max.data[idx]) {
                if (!bloom_may_contain(db->l0_bloom.data, idx * BLOOM_WORDS, key)) {
                    db->st[8] += 1;
                } else {
                    int64_t off = db->l0_off.data[idx];
                    int64_t len = db->l0_len.data[idx];
                    int64_t p = lower_bound_run(db->l0_data.data, off, len, key);
                    if (p < len && db->l0_data.data[(off + p) * ENTRY_W] == key) {
                        int64_t b = (off + p) * ENTRY_W;
                        int64_t knd = db->l0_data.data[b + 3];
                        status = knd == KIND_PUT ? GET_FOUND : GET_TOMB;
                        val = knd == KIND_PUT ? db->l0_data.data[b + 1] : 0;
                        break;
                    } else {
                        db->st[9] += 1;
                    }
                }
            }
        }
    }
    if (status == GET_MISS && db->l1_len > 0 && key >= db->l1_min && key <= db->l1_max) {
        if (!bloom_may_contain(db->l1_bloom, 0, key)) {
            db->st[8] += 1;
        } else {
            int64_t p = lower_bound_run(db->l1_data.data, 0, db->l1_len, key);
            if (p < db->l1_len && db->l1_data.data[p * ENTRY_W] == key) {
                int64_t b = p * ENTRY_W;
                int64_t knd = db->l1_data.data[b + 3];
                status = knd == KIND_PUT ? GET_FOUND : GET_TOMB;
                val = knd == KIND_PUT ? db->l1_data.data[b + 1] : 0;
            } else {
                db->st[9] += 1;
            }
        }
    }
    if (status == GET_FOUND) {
        db->st[5] += 1;
    } else if (status == GET_TOMB) {
        db->st[6] += 1;
    } else {
        db->st[7] += 1;
    }
    fnv_u32(&db->st[12], &db->st[13], status);
    fnv_u64(&db->st[12], &db->st[13], val);
}

static int64_t lsm_scan(LsmDb *db, int64_t lo, int64_t hi, int record_scan) {
    int64_t l0_cnt = db->l0_len.len;
    int64_t mem_n = db->mem.len >> 2;
    int64_t k = 1 + l0_cnt + (db->l1_len > 0 ? 1 : 0);
    int64_t pos[L0_MAX + 2];
    int64_t lim[L0_MAX + 2];
    pos[0] = mem_n > 0 ? lower_bound_run(db->mem.data, 0, mem_n, lo) : 0;
    lim[0] = mem_n;
    for (int64_t i = 0; i < l0_cnt; i++) {
        int64_t r = l0_cnt - 1 - i;
        int64_t len = db->l0_len.data[r];
        if (db->l0_max.data[r] < lo || db->l0_min.data[r] > hi) {
            pos[1 + i] = len;
        } else {
            pos[1 + i] = lower_bound_run(db->l0_data.data, db->l0_off.data[r], len, lo);
        }
        lim[1 + i] = len;
    }
    if (db->l1_len > 0) {
        if (db->l1_max < lo || db->l1_min > hi) {
            pos[1 + l0_cnt] = db->l1_len;
        } else {
            pos[1 + l0_cnt] = lower_bound_run(db->l1_data.data, 0, db->l1_len, lo);
        }
        lim[1 + l0_cnt] = db->l1_len;
    }
    int64_t rows = 0;
    int64_t sum = 0;
    for (;;) {
        int64_t min_k = -1;
        for (int64_t s = 0; s < k; s++) {
            if (pos[s] < lim[s]) {
                const int64_t *src =
                    s == 0 ? db->mem.data : (s <= l0_cnt ? db->l0_data.data : db->l1_data.data);
                int64_t off = (s > 0 && s <= l0_cnt) ? db->l0_off.data[l0_cnt - s] : 0;
                int64_t key = src[(off + pos[s]) * ENTRY_W];
                if (key <= hi && (min_k < 0 || key < min_k)) {
                    min_k = key;
                }
            }
        }
        if (min_k < 0) {
            break;
        }
        int64_t best_val = 0, best_seq = -1, best_kind = 0;
        for (int64_t s = 0; s < k; s++) {
            if (pos[s] < lim[s]) {
                const int64_t *src =
                    s == 0 ? db->mem.data : (s <= l0_cnt ? db->l0_data.data : db->l1_data.data);
                int64_t off = (s > 0 && s <= l0_cnt) ? db->l0_off.data[l0_cnt - s] : 0;
                int64_t base = (off + pos[s]) * ENTRY_W;
                if (src[base] == min_k) {
                    if (src[base + 2] > best_seq) {
                        best_val = src[base + 1];
                        best_seq = src[base + 2];
                        best_kind = src[base + 3];
                    }
                    pos[s]++;
                }
            }
        }
        if (best_kind == KIND_PUT) {
            rows += 1;
            sum += best_val;
            fnv_u32(&db->st[12], &db->st[13], min_k);
            fnv_u64(&db->st[12], &db->st[13], best_val);
        }
    }
    if (record_scan) {
        db->st[10] += rows;
        db->st[11] += sum;
    }
    return rows;
}

static int64_t run_round(int64_t r, int64_t tot[15]) {
    LsmDb db;
    memset(&db, 0, sizeof(db));
    iv_init(&db.mem);
    iv_init(&db.l0_data);
    iv_init(&db.l0_off);
    iv_init(&db.l0_len);
    iv_init(&db.l0_min);
    iv_init(&db.l0_max);
    iv_init(&db.l0_bloom);
    iv_init(&db.l1_data);
    db.st[12] = tot[13];
    db.st[13] = tot[14];

    int64_t seed = (192837465LL + r * 2654435761LL) & LCG_MASK;
    for (int64_t op = 0; op < OPS_PER_ROUND; op++) {
        int64_t s1 = lcg_next(seed);
        int64_t s2 = lcg_next(s1);
        int64_t r1 = s1 >> 4;
        int64_t r2 = s2 >> 4;
        if (op < 1152) {
            int64_t act = op & 15;
            if (act < 8) {
                int64_t key = (r1 % KEY_SPACE) + 1;
                int64_t val = (r2 % 90000) + 100;
                lsm_write(&db, key, val, KIND_PUT);
            } else if (act < 10) {
                int64_t key = (r1 % KEY_SPACE) + 1;
                lsm_write(&db, key, 0, KIND_DEL);
            } else if (act < 14) {
                int64_t key = (r1 % QUERY_SPACE) + 1;
                lsm_get(&db, key);
            } else {
                int64_t lo = (r1 % (KEY_SPACE - 96)) + 1;
                lsm_scan(&db, lo, lo + 95, 1);
            }
        } else {
            if ((op & 3) != 3) {
                int64_t key = (r1 % QUERY_SPACE) + 1;
                lsm_get(&db, key);
            } else {
                int64_t lo = (r1 % (KEY_SPACE - 128)) + 1;
                lsm_scan(&db, lo, lo + 127, 1);
            }
        }
        seed = s2;
    }
    int64_t live = lsm_scan(&db, 1, KEY_SPACE, 0);
    for (int i = 0; i < 12; i++) {
        tot[i] += db.st[i];
    }
    tot[12] += live;
    tot[13] = db.st[12];
    tot[14] = db.st[13];

    iv_free(&db.mem);
    iv_free(&db.l0_data);
    iv_free(&db.l0_off);
    iv_free(&db.l0_len);
    iv_free(&db.l0_min);
    iv_free(&db.l0_max);
    iv_free(&db.l0_bloom);
    iv_free(&db.l1_data);
    return live;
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
    int64_t tot[15];
    memset(tot, 0, sizeof(tot));
    tot[13] = FNV_INIT_HI;
    tot[14] = FNV_INIT_LO;
    for (int64_t r = 0; r < scale; r++) {
        (void)run_round(r, tot);
    }
    printf(
        "lsm_memtable_compaction scale=%" PRId64 " rounds=%" PRId64 " ops=%" PRId64
        " mem_cap=%d l0_max=%d bloom_bits=%d\n",
        scale, scale, scale * OPS_PER_ROUND, MEM_CAP, L0_MAX, BLOOM_BITS
    );
    printf(
        "storage puts=%" PRId64 " deletes=%" PRId64 " flushes=%" PRId64 " compactions=%" PRId64
        " tombs_dropped=%" PRId64 "\n",
        tot[0], tot[1], tot[2], tot[3], tot[4]
    );
    printf(
        "reads found=%" PRId64 " tombstone=%" PRId64 " miss=%" PRId64 " bloom_skips=%" PRId64
        " bloom_fp=%" PRId64 "\n",
        tot[5], tot[6], tot[7], tot[8], tot[9]
    );
    printf(
        "result live_keys=%" PRId64 " scan_rows=%" PRId64 " scan_sum=%" PRId64
        " fnv64=%08" PRIx64 "%08" PRIx64 "\n",
        tot[12], tot[10], tot[11], tot[13], tot[14]
    );
    return 0;
}
