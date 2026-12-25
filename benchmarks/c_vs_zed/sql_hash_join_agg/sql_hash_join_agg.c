#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    VEC_SIZE = 1024,
    RADIX_PARTS = 16,
    AGG_SLOTS = 1024,
    MAX_GROUPS = 512,
    CREDIT_MIN = 450
};

static const int64_t M32 = 4294967295LL;
static const int64_t FNV_HI0 = 3421674724LL;
static const int64_t FNV_LO0 = 2216829733LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} U64;

typedef struct {
    int64_t *key;
    int64_t *meta;
    int64_t *credit;
    int64_t *active;
    int64_t len;
} CustTable;

typedef struct {
    int64_t *ckey;
    int64_t *chan;
    int64_t *qty;
    int64_t *amt;
    int64_t *disc;
    int64_t *status;
    int64_t len;
} OrdTable;

typedef struct {
    int64_t *key;
    int64_t *v0;
    int64_t *v1;
    int64_t *v2;
    int64_t len;
} Batch;

typedef struct {
    int64_t off[RADIX_PARTS + 1];
    int64_t *key;
    int64_t *v0;
    int64_t *v1;
    int64_t *v2;
    int64_t len;
} RadixBuf;

typedef struct {
    int64_t ht_key[AGG_SLOTS];
    int64_t ht_gid[AGG_SLOTS];
    int64_t grp[MAX_GROUPS * 5];
    int64_t meta[6];
} AggState;

static void *xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1, sz);
    if (!p) {
        fprintf(stderr, "oom\n");
        exit(1);
    }
    return p;
}

static int64_t lcg(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t hash32(int64_t x) {
    int64_t h0 = x & M32;
    int64_t h1 = ((h0 ^ (h0 >> 16)) * 1597334677LL) & M32;
    int64_t h2 = ((h1 ^ (h1 >> 13)) * 1103515245LL) & M32;
    return h2 ^ (h2 >> 16);
}

static int64_t next_pow2(int64_t n) {
    int64_t p = 1;
    while (p < n) {
        p <<= 1;
    }
    return p;
}

static U64 fnv_u32(U64 h, int64_t v) {
    for (int k = 0; k < 4; k++) {
        int64_t b = (v >> (k * 8)) & 255LL;
        int64_t x = h.lo ^ b;
        int64_t p = x * 435LL;
        h.hi = (h.hi * 435LL + (p >> 32) + ((x & 16777215LL) * 256LL)) & M32;
        h.lo = p & M32;
    }
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    h = fnv_u32(h, v & M32);
    return fnv_u32(h, (v >> 32) & M32);
}

static CustTable gen_customers(int64_t scale) {
    int64_t n = 4096LL * scale;
    CustTable t;
    t.key = xcalloc((size_t)n, sizeof(int64_t));
    t.meta = xcalloc((size_t)n, sizeof(int64_t));
    t.credit = xcalloc((size_t)n, sizeof(int64_t));
    t.active = xcalloc((size_t)n, sizeof(int64_t));
    t.len = n;
    int64_t s = 135792468LL;
    for (int64_t i = 0; i < n; i++) {
        int64_t s1 = lcg(s);
        int64_t s2 = lcg(s1);
        int64_t reg = (s1 >> 4) % 8;
        int64_t tier = (s1 >> 10) % 4;
        int64_t seg = (s1 >> 14) % 4;
        t.key[i] = i + 1;
        t.meta[i] = reg * 16 + tier * 4 + seg;
        t.credit[i] = 300 + ((s2 >> 4) % 551);
        t.active[i] = ((s2 >> 16) % 4 == 0) ? 0 : 1;
        s = s2;
    }
    return t;
}

static OrdTable gen_orders(int64_t scale, int64_t n_cust) {
    int64_t n = 16384LL * scale;
    int64_t dom = n_cust + (n_cust / 3);
    OrdTable t;
    t.ckey = xcalloc((size_t)n, sizeof(int64_t));
    t.chan = xcalloc((size_t)n, sizeof(int64_t));
    t.qty = xcalloc((size_t)n, sizeof(int64_t));
    t.amt = xcalloc((size_t)n, sizeof(int64_t));
    t.disc = xcalloc((size_t)n, sizeof(int64_t));
    t.status = xcalloc((size_t)n, sizeof(int64_t));
    t.len = n;
    int64_t s = 246813579LL;
    for (int64_t i = 0; i < n; i++) {
        int64_t s1 = lcg(s);
        int64_t s2 = lcg(s1);
        int64_t s3 = lcg(s2);
        int64_t qv = 1 + ((s2 >> 4) % 12);
        int64_t up = 50 + ((s2 >> 12) % 951);
        int64_t am = qv * up;
        int64_t dp = (s3 >> 4) % 21;
        t.ckey[i] = 1 + ((s1 >> 4) % dom);
        t.chan[i] = (s1 >> 20) % 4;
        t.qty[i] = qv;
        t.amt[i] = am;
        t.disc[i] = (am * dp) / 100;
        t.status[i] = (s3 >> 12) % 4;
        s = s3;
    }
    return t;
}

static Batch filter_customers(const CustTable *t) {
    Batch b;
    b.key = xcalloc((size_t)t->len, sizeof(int64_t));
    b.v0 = xcalloc((size_t)t->len, sizeof(int64_t));
    b.v1 = NULL;
    b.v2 = NULL;
    b.len = 0;
    int64_t sel[VEC_SIZE];
    for (int64_t base = 0; base < t->len; base += VEC_SIZE) {
        int64_t end = base + VEC_SIZE;
        if (end > t->len) end = t->len;
        int64_t cnt = 0;
        for (int64_t i = base; i < end; i++) {
            if (t->active[i] == 1 && t->credit[i] >= CREDIT_MIN) {
                sel[cnt++] = i;
            }
        }
        for (int64_t k = 0; k < cnt; k++) {
            int64_t idx = sel[k];
            b.key[b.len] = t->key[idx];
            b.v0[b.len] = t->meta[idx];
            b.len++;
        }
    }
    return b;
}

static Batch filter_orders(const OrdTable *t) {
    Batch b;
    b.key = xcalloc((size_t)t->len, sizeof(int64_t));
    b.v0 = xcalloc((size_t)t->len, sizeof(int64_t));
    b.v1 = xcalloc((size_t)t->len, sizeof(int64_t));
    b.v2 = xcalloc((size_t)t->len, sizeof(int64_t));
    b.len = 0;
    int64_t sel[VEC_SIZE];
    for (int64_t base = 0; base < t->len; base += VEC_SIZE) {
        int64_t end = base + VEC_SIZE;
        if (end > t->len) end = t->len;
        int64_t cnt = 0;
        for (int64_t i = base; i < end; i++) {
            if (t->status[i] != 3) {
                sel[cnt++] = i;
            }
        }
        for (int64_t k = 0; k < cnt; k++) {
            int64_t idx = sel[k];
            b.key[b.len] = t->ckey[idx];
            b.v0[b.len] = t->chan[idx];
            b.v1[b.len] = t->amt[idx] - t->disc[idx];
            b.v2[b.len] = t->qty[idx];
            b.len++;
        }
    }
    return b;
}

static RadixBuf radix_partition(const Batch *b, int is_ord) {
    RadixBuf r;
    int64_t cnt[RADIX_PARTS];
    int64_t cur[RADIX_PARTS];
    for (int p = 0; p < RADIX_PARTS; p++) cnt[p] = 0;
    for (int64_t i = 0; i < b->len; i++) {
        int64_t p = hash32(b->key[i]) & (RADIX_PARTS - 1);
        cnt[p]++;
    }
    r.off[0] = 0;
    for (int p = 0; p < RADIX_PARTS; p++) {
        cur[p] = r.off[p];
        r.off[p + 1] = r.off[p] + cnt[p];
    }
    r.len = b->len;
    r.key = xcalloc((size_t)b->len, sizeof(int64_t));
    r.v0 = xcalloc((size_t)b->len, sizeof(int64_t));
    r.v1 = is_ord ? xcalloc((size_t)b->len, sizeof(int64_t)) : NULL;
    r.v2 = is_ord ? xcalloc((size_t)b->len, sizeof(int64_t)) : NULL;
    for (int64_t i = 0; i < b->len; i++) {
        int64_t p = hash32(b->key[i]) & (RADIX_PARTS - 1);
        int64_t pos = cur[p]++;
        r.key[pos] = b->key[i];
        r.v0[pos] = b->v0[i];
        if (is_ord) {
            r.v1[pos] = b->v1[i];
            r.v2[pos] = b->v2[i];
        }
    }
    return r;
}

static void agg_update(AggState *st, int64_t gkey, int64_t net, int64_t qty) {
    int64_t slot = hash32(gkey + 1) & (AGG_SLOTS - 1);
    while (st->ht_key[slot] != -1 && st->ht_key[slot] != gkey) {
        slot = (slot + 1) & (AGG_SLOTS - 1);
    }
    int64_t gid;
    if (st->ht_key[slot] == -1) {
        gid = st->meta[0]++;
        st->ht_key[slot] = gkey;
        st->ht_gid[slot] = gid;
        int64_t b = gid * 5;
        st->grp[b + 0] = 1;
        st->grp[b + 1] = net;
        st->grp[b + 2] = qty;
        st->grp[b + 3] = net;
        st->grp[b + 4] = net;
    } else {
        gid = st->ht_gid[slot];
        int64_t b = gid * 5;
        st->grp[b + 0] += 1;
        st->grp[b + 1] += net;
        st->grp[b + 2] += qty;
        if (net < st->grp[b + 3]) st->grp[b + 3] = net;
        if (net > st->grp[b + 4]) st->grp[b + 4] = net;
    }
}

static void join_partition(AggState *st, const RadixBuf *pc, const RadixBuf *po, int p) {
    int64_t c0 = pc->off[p], c1 = pc->off[p + 1];
    int64_t o0 = po->off[p], o1 = po->off[p + 1];
    int64_t bcnt = c1 - c0;
    int64_t bw_need = (bcnt + 3) / 4;
    if (bw_need < 16) bw_need = 16;
    int64_t bwords = next_pow2(bw_need);
    int64_t bmask = bwords * 32 - 1;
    int64_t ht_need = bcnt * 2 + 1;
    if (ht_need < 64) ht_need = 64;
    int64_t ht_sz = next_pow2(ht_need);
    int64_t hmask = ht_sz - 1;

    int64_t *bloom = xcalloc((size_t)bwords, sizeof(int64_t));
    int64_t *ht_k = xcalloc((size_t)ht_sz, sizeof(int64_t));
    int64_t *ht_v = xcalloc((size_t)ht_sz, sizeof(int64_t));
    for (int64_t i = 0; i < ht_sz; i++) ht_k[i] = -1;

    for (int64_t i = c0; i < c1; i++) {
        int64_t k = pc->key[i];
        int64_t h = hash32(k);
        int64_t b1 = (h >> 4) & bmask;
        int64_t b2 = ((h >> 16) + (((h >> 4) & 255LL) * 31LL)) & bmask;
        bloom[b1 >> 5] |= (1LL << (b1 & 31));
        bloom[b2 >> 5] |= (1LL << (b2 & 31));
        int64_t s = (h >> 4) & hmask;
        while (ht_k[s] != -1) {
            st->meta[5]++;
            s = (s + 1) & hmask;
        }
        ht_k[s] = k;
        ht_v[s] = pc->v0[i];
    }

    for (int64_t base = o0; base < o1; base += VEC_SIZE) {
        int64_t end = base + VEC_SIZE;
        if (end > o1) end = o1;
        for (int64_t i = base; i < end; i++) {
            int64_t k = po->key[i];
            int64_t h = hash32(k);
            int64_t b1 = (h >> 4) & bmask;
            int64_t b2 = ((h >> 16) + (((h >> 4) & 255LL) * 31LL)) & bmask;
            int64_t hit1 = (bloom[b1 >> 5] >> (b1 & 31)) & 1LL;
            int64_t hit2 = (bloom[b2 >> 5] >> (b2 & 31)) & 1LL;
            if (hit1 == 0 || hit2 == 0) {
                st->meta[2]++;
                continue;
            }
            int64_t s = (h >> 4) & hmask;
            int found = 0;
            while (ht_k[s] != -1) {
                st->meta[4]++;
                if (ht_k[s] == k) {
                    int64_t gkey = ht_v[s] * 4 + po->v0[i];
                    agg_update(st, gkey, po->v1[i], po->v2[i]);
                    st->meta[1]++;
                    found = 1;
                    break;
                }
                s = (s + 1) & hmask;
            }
            if (!found) {
                st->meta[3]++;
            }
        }
    }
    free(bloom);
    free(ht_k);
    free(ht_v);
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9' || acc > 1000000LL) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000LL) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    CustTable ct = gen_customers(scale);
    OrdTable ot = gen_orders(scale, ct.len);
    Batch fc = filter_customers(&ct);
    Batch fo = filter_orders(&ot);
    RadixBuf pc = radix_partition(&fc, 0);
    RadixBuf po = radix_partition(&fo, 1);

    AggState st;
    for (int i = 0; i < AGG_SLOTS; i++) {
        st.ht_key[i] = -1;
        st.ht_gid[i] = 0;
    }
    for (int i = 0; i < MAX_GROUPS * 5; i++) st.grp[i] = 0;
    for (int i = 0; i < 6; i++) st.meta[i] = 0;

    for (int p = 0; p < RADIX_PARTS; p++) {
        join_partition(&st, &pc, &po, p);
    }

    int64_t t_cnt = 0, t_net = 0, t_qty = 0;
    int64_t g_min = 0, g_max = 0, s_min = 0, s_max = 0;
    int have_grp = 0;
    U64 h = {FNV_HI0, FNV_LO0};

    for (int64_t gk = 0; gk < MAX_GROUPS; gk++) {
        int64_t slot = hash32(gk + 1) & (AGG_SLOTS - 1);
        while (st.ht_key[slot] != -1 && st.ht_key[slot] != gk) {
            slot = (slot + 1) & (AGG_SLOTS - 1);
        }
        if (st.ht_key[slot] == gk) {
            int64_t b = st.ht_gid[slot] * 5;
            int64_t cnt = st.grp[b + 0];
            int64_t snet = st.grp[b + 1];
            int64_t sqty = st.grp[b + 2];
            int64_t mnet = st.grp[b + 3];
            int64_t xnet = st.grp[b + 4];
            t_cnt += cnt;
            t_net += snet;
            t_qty += sqty;
            s_min += mnet;
            s_max += xnet;
            if (!have_grp || mnet < g_min) g_min = mnet;
            if (!have_grp || xnet > g_max) g_max = xnet;
            have_grp = 1;
            h = fnv_i64(h, gk);
            h = fnv_i64(h, cnt);
            h = fnv_i64(h, snet);
            h = fnv_i64(h, sqty);
            h = fnv_i64(h, mnet);
            h = fnv_i64(h, xnet);
        }
    }
    for (int i = 0; i < 6; i++) h = fnv_i64(h, st.meta[i]);

    printf("sql_hash_join_agg scale=%lld customers=%lld orders=%lld vec_size=%d radix_parts=%d\n",
           (long long)scale, (long long)ct.len, (long long)ot.len, VEC_SIZE, RADIX_PARTS);
    printf("filter cust_sel=%lld ord_sel=%lld bloom_reject=%lld bloom_fp=%lld\n",
           (long long)fc.len, (long long)fo.len, (long long)st.meta[2], (long long)st.meta[3]);
    printf("join matches=%lld build_coll=%lld ht_probes=%lld groups=%lld\n",
           (long long)st.meta[1], (long long)st.meta[5], (long long)st.meta[4], (long long)st.meta[0]);
    printf("agg count=%lld sum_net=%lld sum_qty=%lld min_net=%lld max_net=%lld "
           "sum_min=%lld sum_max=%lld fnv64=%08llx%08llx\n",
           (long long)t_cnt, (long long)t_net, (long long)t_qty, (long long)g_min,
           (long long)g_max, (long long)s_min, (long long)s_max,
           (unsigned long long)h.hi, (unsigned long long)h.lo);

    free(ct.key); free(ct.meta); free(ct.credit); free(ct.active);
    free(ot.ckey); free(ot.chan); free(ot.qty); free(ot.amt); free(ot.disc); free(ot.status);
    free(fc.key); free(fc.v0);
    free(fo.key); free(fo.v0); free(fo.v1); free(fo.v2);
    free(pc.key); free(pc.v0);
    free(po.key); free(po.v0); free(po.v1); free(po.v2);
    return 0;
}
