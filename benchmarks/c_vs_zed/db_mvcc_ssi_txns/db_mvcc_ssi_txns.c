/*
 * Deterministic MVCC + Serializable Snapshot Isolation (SSI) Benchmark (C99).
 *
 * Multi-version row store (256 keys, version chains, First-Committer-Wins WW-conflict detection,
 * epoch MVCC vacuum) + Cahill SSI SIREAD locks, rw-antidependency graph, dangerous-structure &
 * exact 2/3+-cycle detection, conservation/write-skew invariant verification, and FNV-1a 64-bit.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum {
    N_KEYS = 256,
    N_SLOTS = 16,
    N_EPOCHS = 256,
    MAX_VER = 512,
    VER_STRIDE = 4,
    TX_STRIDE = 12,
    N_STATS = 14
};

typedef struct {
    int64_t head[N_KEYS];
    int64_t ver[MAX_VER * VER_STRIDE];
    int64_t siread[N_KEYS];
    int64_t tx[N_SLOTS * TX_STRIDE];
    int64_t rw[N_SLOTS * 2];
    int64_t st[N_STATS + 3]; /* 0..13 stats, 14=v_cnt, 15=g_ts, 16=rng */
} Db;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & 2147483647LL;
}

static uint64_t fnv_i64(uint64_t h, int64_t v) {
    uint64_t u = (uint64_t)v;
    for (int k = 0; k < 8; k++) {
        h ^= (u >> (k * 8)) & 0xffULL;
        h *= 0x100000001b3ULL;
    }
    return h;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; i++) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9' || acc > 1000000) return def_val;
        acc = acc * 10 + (int64_t)(b - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static void db_init(Db *db, int64_t seed0) {
    memset(db, 0, sizeof(*db));
    for (int k = 0; k < N_KEYS; k++) {
        db->head[k] = k;
        int64_t val = (k < 128) ? 1000 : ((k < 192) ? 100 : 50);
        int b = k * VER_STRIDE;
        db->ver[b] = val;
        db->ver[b + 1] = -1;
        db->ver[b + 2] = 0;
        db->ver[b + 3] = -1;
    }
    db->st[14] = N_KEYS;
    db->st[15] = 1;
    db->st[16] = seed0;
}

static void add_rw_edge(Db *db, int64_t src, int64_t dst) {
    if (src < 0 || dst < 0 || src == dst) return;
    int64_t b_dst = 1LL << dst;
    if ((db->rw[src] & b_dst) != 0) return;
    db->rw[src] |= b_dst;
    db->rw[N_SLOTS + dst] |= (1LL << src);
    db->st[4] += 1;
}

static int64_t cycle_kind(const Db *db, int64_t live, int64_t s) {
    int64_t out_s = db->rw[s] & live;
    int64_t in_s = db->rw[N_SLOTS + s] & live;
    if ((out_s & in_s) != 0) return 1;
    int64_t front = out_s;
    int64_t vis = out_s;
    bool found = false;
    for (int d = 0; d < N_SLOTS && front != 0 && !found; d++) {
        int64_t nxt = 0;
        for (int u = 0; u < N_SLOTS; u++) {
            if ((front & (1LL << u)) != 0) {
                nxt |= (db->rw[u] & live);
            }
        }
        if ((nxt & (1LL << s)) != 0) found = true;
        front = nxt & (65535LL ^ vis);
        vis |= nxt;
    }
    return found ? 2 : 3;
}

static int64_t ssi_check_commit(const Db *db, int64_t s) {
    int64_t live = 0;
    int64_t comm = 0;
    for (int t = 0; t < N_SLOTS; t++) {
        int64_t ts = db->tx[t * TX_STRIDE];
        int64_t bit = 1LL << t;
        if (ts == 1 || ts == 2) live |= bit;
        if (ts == 2) comm |= bit;
    }
    int64_t in_s = db->rw[N_SLOTS + s] & live;
    int64_t out_s = db->rw[s] & live;
    bool pivot_hit = (in_s != 0) && ((out_s & comm) != 0);
    int64_t in_comm = in_s & comm;
    bool chain_hit = false;
    for (int p = 0; p < N_SLOTS && !chain_hit; p++) {
        if (((in_comm & (1LL << p)) != 0) && ((db->rw[N_SLOTS + p] & live) != 0)) {
            chain_hit = true;
        }
    }
    return (pivot_hit || chain_hit) ? cycle_kind(db, live, s) : 0;
}

static int64_t find_live_head(const Db *db, int64_t head_idx) {
    int64_t idx = head_idx;
    while (idx >= 0 && db->ver[idx * VER_STRIDE + 2] == -2) {
        idx = db->ver[idx * VER_STRIDE + 3];
    }
    return idx;
}

static void record_write_rw(Db *db, int64_t sr_mask, int64_t s, int64_t snap) {
    for (int rs = 0; rs < N_SLOTS; rs++) {
        if (rs != s && ((sr_mask & (1LL << rs)) != 0)) {
            int64_t rst = db->tx[rs * TX_STRIDE];
            int64_t rcts = db->tx[rs * TX_STRIDE + 2];
            if (rst == 1 || (rst == 2 && rcts > snap)) {
                add_rw_edge(db, rs, s);
            }
        }
    }
}

static int64_t mvcc_read(Db *db, int64_t s, int64_t k) {
    db->siread[k] |= (1LL << s);
    int64_t snap = db->tx[s * TX_STRIDE + 1];
    db->st[8] += 1;
    int64_t idx = db->head[k];
    while (idx >= 0) {
        int64_t b = idx * VER_STRIDE;
        int64_t xm = db->ver[b + 1];
        int64_t cts = db->ver[b + 2];
        db->st[10] += 1;
        if (cts == -2) {
            idx = db->ver[b + 3];
        } else if (xm == s || xm == -1 || (cts > 0 && cts <= snap)) {
            return db->ver[b];
        } else {
            add_rw_edge(db, s, xm);
            idx = db->ver[b + 3];
        }
    }
    return 0;
}

static void mvcc_abort(Db *db, int64_t s, int64_t reason_idx, int64_t cyc_idx) {
    int64_t tb = s * TX_STRIDE;
    int64_t w0 = db->tx[tb + 10];
    int64_t w1 = db->tx[tb + 11];
    if (w0 >= 0) db->ver[w0 * VER_STRIDE + 2] = -2;
    if (w1 >= 0) db->ver[w1 * VER_STRIDE + 2] = -2;
    db->tx[tb] = 3;
    db->st[reason_idx] += 1;
    if (cyc_idx >= 0) db->st[cyc_idx] += 1;
}

static void mvcc_write_adv(Db *db, int64_t s, int64_t k, int64_t val, int64_t next_step) {
    int64_t tb = s * TX_STRIDE;
    int64_t snap = db->tx[tb + 1];
    int64_t cur = find_live_head(db, db->head[k]);
    int64_t xm = (cur >= 0) ? db->ver[cur * VER_STRIDE + 1] : -1;
    int64_t cts = (cur >= 0) ? db->ver[cur * VER_STRIDE + 2] : 0;
    if (cur >= 0 && xm == s) {
        db->ver[cur * VER_STRIDE] = val;
        db->tx[tb + 4] = next_step;
        db->st[9] += 1;
        record_write_rw(db, db->siread[k], s, snap);
    } else if (cur >= 0 && (cts == -1 || cts > snap)) {
        mvcc_abort(db, s, 2, -1);
    } else {
        int64_t nv = db->st[14];
        int64_t b = nv * VER_STRIDE;
        db->ver[b] = val;
        db->ver[b + 1] = s;
        db->ver[b + 2] = -1;
        db->ver[b + 3] = db->head[k];
        db->head[k] = nv;
        if (db->tx[tb + 10] < 0) {
            db->tx[tb + 10] = nv;
        } else {
            db->tx[tb + 11] = nv;
        }
        db->tx[tb + 4] = next_step;
        db->st[9] += 1;
        db->st[14] = nv + 1;
        record_write_rw(db, db->siread[k], s, snap);
    }
}

static void mvcc_commit(Db *db, int64_t s) {
    int64_t chk = ssi_check_commit(db, s);
    if (chk != 0) {
        mvcc_abort(db, s, 3, (chk == 1) ? 5 : ((chk == 2) ? 6 : 7));
        return;
    }
    int64_t nts = db->st[15] + 1;
    int64_t tb = s * TX_STRIDE;
    int64_t w0 = db->tx[tb + 10];
    int64_t w1 = db->tx[tb + 11];
    if (w0 >= 0) db->ver[w0 * VER_STRIDE + 2] = nts;
    if (w1 >= 0) db->ver[w1 * VER_STRIDE + 2] = nts;
    db->tx[tb] = 2;
    db->tx[tb + 2] = nts;
    db->st[1] += 1;
    db->st[15] = nts;
}

static void mvcc_vacuum_verify(Db *db) {
    int64_t vals[N_KEYS];
    int64_t xsum = 0;
    int64_t sviol = 0;
    int64_t prev_p = 0;
    for (int k = 0; k < N_KEYS; k++) {
        int64_t live = find_live_head(db, db->head[k]);
        int64_t val = (live >= 0) ? db->ver[live * VER_STRIDE] : 0;
        vals[k] = val;
        if (k < 128) xsum += val;
        if (k >= 128 && k < 192 && (k & 1) == 1 && prev_p + val < 100) sviol += 1;
        prev_p = val;
    }
    memset(db->ver, 0, sizeof(db->ver));
    for (int k = 0; k < N_KEYS; k++) {
        int b = k * VER_STRIDE;
        db->ver[b] = vals[k];
        db->ver[b + 1] = -1;
        db->ver[b + 2] = 0;
        db->ver[b + 3] = -1;
        db->head[k] = k;
    }
    int64_t drift = xsum - 128000;
    int64_t ad = (drift < 0) ? -drift : drift;
    db->st[11] += db->st[14] - N_KEYS;
    db->st[12] += ad;
    db->st[13] += sviol;
    db->st[14] = N_KEYS;
    memset(db->siread, 0, sizeof(db->siread));
    memset(db->tx, 0, sizeof(db->tx));
    memset(db->rw, 0, sizeof(db->rw));
}

static void init_epoch_txns(Db *db) {
    memset(db->tx, 0, sizeof(db->tx));
    int64_t rng = db->st[16];
    for (int s = 0; s < N_SLOTS; s++) {
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        int64_t r3 = lcg_next(r2);
        rng = r3;
        int64_t u1 = r1 >> 4;
        int64_t u2 = r2 >> 4;
        int64_t u3 = r3 >> 4;
        int64_t kind = (s < 5) ? 0 : ((s < 9) ? 1 : ((s < 11) ? 2 : 3));
        bool hot = (u3 & 3) != 0;
        int64_t k1, k2, arg;
        if (kind == 0) {
            int64_t a = hot ? (u1 % 24) : (u1 % 128);
            int64_t b0 = hot ? (u2 % 24) : (u2 % 128);
            k1 = a;
            k2 = (b0 == a) ? ((b0 + 1) % 128) : b0;
            arg = (u3 % 50) + 1;
        } else if (kind == 1 || kind == 2) {
            int64_t p = hot ? (u1 % 8) : (u1 % 32);
            k1 = 128 + p * 2;
            k2 = 128 + p * 2 + 1;
            arg = u2 & 1;
        } else {
            k1 = hot ? (192 + (u1 % 3) * 2) : (192 + (u1 % 56));
            k2 = hot ? 2 : (4 + (u2 % 5));
            arg = (hot || (u3 & 1) == 1) ? 1 : 0;
        }
        int tb = s * TX_STRIDE;
        db->tx[tb] = 0;
        db->tx[tb + 3] = kind;
        db->tx[tb + 4] = 0;
        db->tx[tb + 5] = k1;
        db->tx[tb + 6] = k2;
        db->tx[tb + 7] = arg;
        db->tx[tb + 10] = -1;
        db->tx[tb + 11] = -1;
    }
    db->st[0] += N_SLOTS;
    db->st[16] = rng;
}

static int64_t step_range_read(Db *db, int64_t s, int64_t lo, int64_t len) {
    int64_t acc = 0;
    for (int64_t i = 0; i < len; i++) {
        acc += mvcc_read(db, s, lo + i);
    }
    return acc;
}

static void step_txn_write(Db *db, int64_t s, int64_t kind, int64_t k1, int64_t k2,
                           int64_t arg, int64_t v1, int64_t v2) {
    if (kind == 0) {
        if (v1 >= arg) mvcc_write_adv(db, s, k1, v1 - arg, 4);
        else mvcc_commit(db, s);
    } else if (kind == 1) {
        if (v1 + v2 >= 180) {
            if ((arg == 0 && v1 >= 80) || v2 < 80) mvcc_write_adv(db, s, k1, v1 - 80, 5);
            else mvcc_write_adv(db, s, k2, v2 - 80, 5);
        } else {
            mvcc_commit(db, s);
        }
    } else if (kind == 2) {
        if (v1 + v2 < 200) {
            if (v1 <= v2) mvcc_write_adv(db, s, k1, v1 + 80, 5);
            else mvcc_write_adv(db, s, k2, v2 + 80, 5);
        } else {
            mvcc_commit(db, s);
        }
    } else if (arg == 1) {
        int64_t tgt = (k2 == 2) ? (192 + ((k1 - 192 + 2) % 6)) : (192 + ((k1 + k2) & 63));
        mvcc_write_adv(db, s, tgt, (v1 & 1023) + 1, 5);
    } else {
        mvcc_commit(db, s);
    }
}

static void step_txn(Db *db, int64_t s) {
    int64_t tb = s * TX_STRIDE;
    int64_t state = db->tx[tb];
    if (state >= 2) return;
    if (state == 0) {
        db->tx[tb] = 1;
        db->tx[tb + 1] = db->st[15];
        db->tx[tb + 4] = 1;
        return;
    }
    int64_t kind = db->tx[tb + 3];
    int64_t stp = db->tx[tb + 4];
    int64_t k1 = db->tx[tb + 5];
    int64_t k2 = db->tx[tb + 6];
    if (stp == 1) {
        int64_t rv = (kind == 3) ? step_range_read(db, s, k1, k2) : mvcc_read(db, s, k1);
        db->tx[tb + 8] = rv;
        db->tx[tb + 4] = (kind == 3) ? 3 : 2;
    } else if (stp == 2) {
        int64_t rv = mvcc_read(db, s, k2);
        db->tx[tb + 9] = rv;
        db->tx[tb + 4] = 3;
    } else if (stp == 3) {
        step_txn_write(db, s, kind, k1, k2, db->tx[tb + 7], db->tx[tb + 8], db->tx[tb + 9]);
    } else if (stp == 4) {
        mvcc_write_adv(db, s, k2, db->tx[tb + 9] + db->tx[tb + 7], 5);
    } else {
        mvcc_commit(db, s);
    }
}

static void run_epoch(Db *db) {
    init_epoch_txns(db);
    int rem = N_SLOTS;
    while (rem > 0) {
        int64_t nr = lcg_next(db->st[16]);
        db->st[16] = nr;
        int64_t pick = (nr >> 4) & 15;
        int64_t slot = -1;
        for (int off = 0; off < N_SLOTS && slot < 0; off++) {
            int64_t cand = (pick + off) & 15;
            if (db->tx[cand * TX_STRIDE] < 2) slot = cand;
        }
        step_txn(db, slot);
        if (db->tx[slot * TX_STRIDE] >= 2) rem -= 1;
    }
    mvcc_vacuum_verify(db);
}

static uint64_t hash_db(const Db *db, uint64_t h) {
    for (int k = 0; k < N_KEYS; k++) {
        h = fnv_i64(h, db->ver[db->head[k] * VER_STRIDE]);
    }
    for (int i = 0; i < N_STATS; i++) {
        h = fnv_i64(h, db->st[i]);
    }
    return h;
}

int main(int argc, char **argv) {
    int64_t scale = ((argc > 1) ? parse_pos_int(argv[1], 1) : 1) & 1048575;
    int64_t tot[N_STATS];
    memset(tot, 0, sizeof(tot));
    uint64_t h = 0xcbf29ce484222325ULL;
    Db db;
    for (int64_t r = 0; r < scale; r++) {
        int64_t seed0 = (246813579LL + r * 2654435761LL) & 2147483647LL;
        db_init(&db, seed0);
        for (int ep = 0; ep < N_EPOCHS; ep++) {
            run_epoch(&db);
        }
        for (int i = 0; i < N_STATS; i++) {
            tot[i] += db.st[i];
        }
        h = hash_db(&db, h);
    }
    printf("db_mvcc_ssi_txns scale=%" PRId64 " rounds=%" PRId64 " epochs=%" PRId64
           " keys=256 slots=16\n",
           scale, scale, scale * N_EPOCHS);
    printf("txns total=%" PRId64 " committed=%" PRId64 " ww_aborts=%" PRId64
           " ssi_aborts=%" PRId64 "\n",
           tot[0], tot[1], tot[2], tot[3]);
    printf("ssi rw_edges=%" PRId64 " cyc2=%" PRId64 " cyc3p=%" PRId64 " pivots=%" PRId64 "\n",
           tot[4], tot[5], tot[6], tot[7]);
    printf("mvcc reads=%" PRId64 " writes=%" PRId64 " chain_steps=%" PRId64
           " gc_reclaimed=%" PRId64 "\n",
           tot[8], tot[9], tot[10], tot[11]);
    printf("verify xfer_drift=%" PRId64 " skew_violations=%" PRId64 " fnv64=%016" PRIx64 "\n",
           tot[12], tot[13], h);
    return 0;
}
