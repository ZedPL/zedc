/* Deterministic 7-Node Raft Log Replication, Leader Election, Snapshot Compaction & Quorum Commit
 * Simulator (C99 Reference).
 * Pure deterministic computation with CRC32C WAL framing and bit-exact 64-bit FNV-1a parity with
 * its Pure-Zed counterpart.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_NODES 7
#define QUORUM 4
#define SM_KEYS 128
#define LOG_CAP 128
#define ENTRY_WORDS 6
#define SNAP_THRESHOLD 32
#define MAX_BATCH 6
#define TICKS_PER_ROUND 240
#define ACTIVE_TICKS 192
#define BASE_ROUNDS 160
#define NODE_STRIDE 27
#define ST_LEN 14

#define ROLE_FOLLOWER 0
#define ROLE_CANDIDATE 1
#define ROLE_LEADER 2

#define OP_SET 0
#define OP_ADD 1
#define OP_XOR 2
#define OP_XFER 3
#define OP_NOOP 4

#define FRAME_MAGIC 1380009556LL
#define CRC32C_POLY 2197175160LL
#define U32_MASK 4294967295LL
#define I31_MASK 2147483647LL

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t meta[N_NODES * NODE_STRIDE];
    int64_t log[N_NODES * LOG_CAP * ENTRY_WORDS];
    int64_t kv[N_NODES * SM_KEYS];
    int64_t snap_kv[N_NODES * SM_KEYS];
    int64_t part[N_NODES];
    int64_t st[ST_LEN];
} Cluster;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & I31_MASK;
}

static inline int meta_off(int n, int f) {
    return n * NODE_STRIDE + f;
}

static inline int log_off(int n, int slot) {
    return (n * LOG_CAP + slot) * ENTRY_WORDS;
}

static void init_crc32c_table(int64_t *tab) {
    for (int i = 0; i < 256; i++) {
        int64_t c = (int64_t)i;
        for (int b = 0; b < 8; b++) {
            if ((c & 1LL) != 0) {
                c = ((c >> 1) ^ CRC32C_POLY) & U32_MASK;
            } else {
                c = (c >> 1) & U32_MASK;
            }
        }
        tab[i] = c;
    }
}

static inline int64_t crc32c_u32(const int64_t *tab, int64_t crc, int64_t w) {
    int64_t c1 = ((crc >> 8) ^ tab[(crc ^ (w & 255LL)) & 255LL]) & U32_MASK;
    int64_t c2 = ((c1 >> 8) ^ tab[(c1 ^ ((w >> 8) & 255LL)) & 255LL]) & U32_MASK;
    int64_t c3 = ((c2 >> 8) ^ tab[(c2 ^ ((w >> 16) & 255LL)) & 255LL]) & U32_MASK;
    return ((c3 >> 8) ^ tab[(c3 ^ ((w >> 24) & 255LL)) & 255LL]) & U32_MASK;
}

static int64_t entry_crc(const int64_t *tab, int64_t idx, int64_t term, int64_t op, int64_t key,
                         int64_t val, int64_t prev_crc) {
    int64_t c = crc32c_u32(tab, U32_MASK, FRAME_MAGIC);
    c = crc32c_u32(tab, c, idx);
    c = crc32c_u32(tab, c, term);
    c = crc32c_u32(tab, c, op);
    c = crc32c_u32(tab, c, key);
    c = crc32c_u32(tab, c, val);
    c = crc32c_u32(tab, c, prev_crc);
    return (c ^ U32_MASK) & U32_MASK;
}

static int64_t state_crc(const int64_t *tab, int64_t snap_idx, int64_t snap_term,
                         const int64_t *kv, int base_off) {
    int64_t c = crc32c_u32(tab, U32_MASK, FRAME_MAGIC);
    c = crc32c_u32(tab, c, snap_idx);
    c = crc32c_u32(tab, c, snap_term);
    for (int i = 0; i < SM_KEYS; i++) {
        c = crc32c_u32(tab, c, kv[base_off + i] & U32_MASK);
    }
    return (c ^ U32_MASK) & U32_MASK;
}

static Hash64 fnv64_u32(Hash64 h, int64_t v) {
    int64_t x = v & U32_MASK;
    for (int k = 0; k < 4; k++) {
        int64_t b = (x >> (k * 8)) & 255LL;
        int64_t lo1 = (h.lo ^ b) & U32_MASK;
        int64_t p0 = lo1 * 435LL;
        int64_t carry = (p0 >> 32) & U32_MASK;
        int64_t nhi = (h.hi * 435LL + (lo1 & 16777215LL) * 256LL + carry) & U32_MASK;
        h.hi = nhi;
        h.lo = p0 & U32_MASK;
    }
    return h;
}

static int64_t last_log_idx(const Cluster *cl, int n) {
    return cl->meta[meta_off(n, 6)] + cl->meta[meta_off(n, 9)];
}

static int64_t term_at(const Cluster *cl, int n, int64_t idx) {
    int64_t base = cl->meta[meta_off(n, 6)];
    int64_t len = cl->meta[meta_off(n, 9)];
    if (idx == base) {
        return cl->meta[meta_off(n, 7)];
    }
    if (idx > base && idx <= base + len) {
        int slot = (int)(idx - base - 1);
        return cl->log[log_off(n, slot) + 1];
    }
    return -1;
}

static int64_t crc_at(const Cluster *cl, int n, int64_t idx) {
    int64_t base = cl->meta[meta_off(n, 6)];
    int64_t len = cl->meta[meta_off(n, 9)];
    if (idx == base) {
        return cl->meta[meta_off(n, 26)];
    }
    if (idx > base && idx <= base + len) {
        int slot = (int)(idx - base - 1);
        return cl->log[log_off(n, slot) + 5];
    }
    return 0;
}

static void init_cluster(const int64_t *tab, Cluster *cl, int r) {
    memset(cl, 0, sizeof(Cluster));
    int64_t init_crc = state_crc(tab, 0, 0, cl->kv, 0);
    for (int n = 0; n < N_NODES; n++) {
        cl->meta[meta_off(n, 1)] = -1;
        cl->meta[meta_off(n, 2)] = ROLE_FOLLOWER;
        cl->meta[meta_off(n, 4)] = 10 + ((r * 5 + n * 7) % 13);
        cl->meta[meta_off(n, 8)] = init_crc;
        cl->meta[meta_off(n, 26)] = init_crc;
        for (int p = 0; p < N_NODES; p++) {
            cl->meta[meta_off(n, 12 + p)] = 1;
        }
    }
}

static int64_t run_election(const int64_t *tab, Cluster *cl, int n, int64_t sd) {
    int64_t new_term = cl->meta[meta_off(n, 0)] + 1;
    int64_t sd1 = lcg_next(sd);
    cl->meta[meta_off(n, 0)] = new_term;
    cl->meta[meta_off(n, 1)] = n;
    cl->meta[meta_off(n, 2)] = ROLE_CANDIDATE;
    cl->meta[meta_off(n, 3)] = 0;
    cl->meta[meta_off(n, 4)] = 12 + ((sd1 >> 12) & 15LL);
    cl->st[0] += 1;

    int64_t my_last = last_log_idx(cl, n);
    int64_t my_term = term_at(cl, n, my_last);
    int votes = 1;

    for (int p = 0; p < N_NODES; p++) {
        if (p == n || cl->part[p] != cl->part[n]) {
            continue;
        }
        int64_t p_term = cl->meta[meta_off(p, 0)];
        if (new_term > p_term) {
            cl->meta[meta_off(p, 0)] = new_term;
            cl->meta[meta_off(p, 1)] = -1;
            cl->meta[meta_off(p, 2)] = ROLE_FOLLOWER;
        }
        if (cl->meta[meta_off(p, 0)] == new_term &&
            (cl->meta[meta_off(p, 1)] == -1 || cl->meta[meta_off(p, 1)] == n)) {
            int64_t p_last = last_log_idx(cl, p);
            int64_t p_lterm = term_at(cl, p, p_last);
            if (my_term > p_lterm || (my_term == p_lterm && my_last >= p_last)) {
                cl->meta[meta_off(p, 1)] = n;
                cl->meta[meta_off(p, 3)] = 0;
                votes += 1;
            }
        }
    }
    if (votes >= QUORUM) {
        cl->meta[meta_off(n, 2)] = ROLE_LEADER;
        cl->meta[meta_off(n, 5)] = 0;
        int64_t n_last = my_last;
        if (cl->meta[meta_off(n, 9)] < LOG_CAP) {
            int64_t idx = my_last + 1;
            int64_t prev_c = crc_at(cl, n, my_last);
            int64_t ecrc = entry_crc(tab, idx, new_term, OP_NOOP, 0, 0, prev_c);
            int slot = (int)cl->meta[meta_off(n, 9)];
            int o = log_off(n, slot);
            cl->log[o + 0] = idx;
            cl->log[o + 1] = new_term;
            cl->log[o + 2] = OP_NOOP;
            cl->log[o + 3] = 0;
            cl->log[o + 4] = 0;
            cl->log[o + 5] = ecrc;
            cl->meta[meta_off(n, 9)] = slot + 1;
            cl->st[12] += 1;
            n_last = idx;
        }
        for (int j = 0; j < N_NODES; j++) {
            cl->meta[meta_off(n, 12 + j)] = n_last + 1;
            cl->meta[meta_off(n, 19 + j)] = (j == n) ? n_last : 0;
        }
        cl->st[1] += 1;
    }
    return sd1;
}

static int64_t propose_batch(const int64_t *tab, Cluster *cl, int64_t sd) {
    int leader = -1;
    for (int n = 0; n < N_NODES; n++) {
        if (cl->meta[meta_off(n, 2)] == ROLE_LEADER && cl->meta[meta_off(n, 9)] < LOG_CAP - 4) {
            leader = n;
            break;
        }
    }
    if (leader < 0) {
        return sd;
    }
    int64_t cur_sd = sd;
    int64_t l_term = cl->meta[meta_off(leader, 0)];
    for (int k = 0; k < 2; k++) {
        cur_sd = lcg_next(cur_sd);
        int64_t op = (cur_sd >> 16) & 3LL;
        int64_t key = (cur_sd >> 9) & 127LL;
        int64_t val = ((cur_sd >> 2) & 32767LL) + 1LL;
        int64_t idx = last_log_idx(cl, leader) + 1;
        int64_t prev_c = crc_at(cl, leader, idx - 1);
        int64_t ecrc = entry_crc(tab, idx, l_term, op, key, val, prev_c);
        int slot = (int)cl->meta[meta_off(leader, 9)];
        int o = log_off(leader, slot);
        cl->log[o + 0] = idx;
        cl->log[o + 1] = l_term;
        cl->log[o + 2] = op;
        cl->log[o + 3] = key;
        cl->log[o + 4] = val;
        cl->log[o + 5] = ecrc;
        cl->meta[meta_off(leader, 9)] = slot + 1;
        cl->meta[meta_off(leader, 19 + leader)] = idx;
        cl->meta[meta_off(leader, 12 + leader)] = idx + 1;
        cl->st[2] += 1;
        cl->st[12] += 1;
    }
    return cur_sd;
}

static void install_snapshot(const int64_t *tab, Cluster *cl, int l, int p) {
    int64_t l_snap = cl->meta[meta_off(l, 6)];
    int64_t l_sterm = cl->meta[meta_off(l, 7)];
    int64_t l_scrc = cl->meta[meta_off(l, 8)];
    int64_t check_c = state_crc(tab, l_snap, l_sterm, cl->snap_kv, l * SM_KEYS);
    cl->st[12] += 1;
    if (check_c == l_scrc && l_snap > cl->meta[meta_off(p, 6)]) {
        for (int i = 0; i < SM_KEYS; i++) {
            int64_t v = cl->snap_kv[l * SM_KEYS + i];
            cl->snap_kv[p * SM_KEYS + i] = v;
            cl->kv[p * SM_KEYS + i] = v;
        }
        cl->meta[meta_off(p, 6)] = l_snap;
        cl->meta[meta_off(p, 7)] = l_sterm;
        cl->meta[meta_off(p, 8)] = l_scrc;
        cl->meta[meta_off(p, 26)] = cl->meta[meta_off(l, 26)];
        cl->meta[meta_off(p, 9)] = 0;
        if (l_snap > cl->meta[meta_off(p, 10)]) {
            cl->meta[meta_off(p, 10)] = l_snap;
        }
        cl->meta[meta_off(p, 11)] = l_snap;
        cl->st[11] += 1;
    }
    cl->meta[meta_off(l, 19 + p)] = l_snap;
    cl->meta[meta_off(l, 12 + p)] = l_snap + 1;
}

static void replicate_peer(const int64_t *tab, Cluster *cl, int l, int p) {
    int64_t l_term = cl->meta[meta_off(l, 0)];
    int64_t p_term = cl->meta[meta_off(p, 0)];
    if (p_term > l_term) {
        cl->meta[meta_off(l, 0)] = p_term;
        cl->meta[meta_off(l, 1)] = -1;
        cl->meta[meta_off(l, 2)] = ROLE_FOLLOWER;
        cl->meta[meta_off(l, 3)] = 0;
        return;
    }
    if (l_term > p_term) {
        cl->meta[meta_off(p, 0)] = l_term;
        cl->meta[meta_off(p, 1)] = -1;
        cl->meta[meta_off(p, 2)] = ROLE_FOLLOWER;
    }
    cl->meta[meta_off(p, 3)] = 0;

    int64_t ni = cl->meta[meta_off(l, 12 + p)];
    int64_t l_snap = cl->meta[meta_off(l, 6)];
    if (ni <= l_snap) {
        install_snapshot(tab, cl, l, p);
        return;
    }

    cl->st[3] += 1;
    int64_t prev_idx = ni - 1;
    int64_t prev_term = term_at(cl, l, prev_idx);
    int64_t p_snap = cl->meta[meta_off(p, 6)];
    int64_t p_last = last_log_idx(cl, p);

    if (prev_idx < p_snap) {
        cl->st[5] += 1;
        cl->meta[meta_off(l, 12 + p)] = p_snap + 1;
        return;
    }
    if (prev_idx > p_last || term_at(cl, p, prev_idx) != prev_term) {
        cl->st[5] += 1;
        int64_t back = ni - 4;
        cl->meta[meta_off(l, 12 + p)] = (back >= 1) ? back : 1;
        return;
    }

    int64_t l_last = last_log_idx(cl, l);
    int64_t to_send = l_last - prev_idx;
    if (to_send > MAX_BATCH) {
        to_send = MAX_BATCH;
    }
    int64_t avail = LOG_CAP - (prev_idx - p_snap);
    if (avail < 0) {
        avail = 0;
    }
    if (to_send > avail) {
        to_send = avail;
    }

    int64_t p_len = cl->meta[meta_off(p, 9)];
    int truncated = 0;
    for (int64_t k = 0; k < to_send; k++) {
        int64_t eidx = prev_idx + 1 + k;
        int l_slot = (int)(eidx - l_snap - 1);
        int lo = log_off(l, l_slot);
        int64_t eterm = cl->log[lo + 1];
        int64_t eop = cl->log[lo + 2];
        int64_t ekey = cl->log[lo + 3];
        int64_t eval = cl->log[lo + 4];
        int64_t ecrc = cl->log[lo + 5];
        int64_t prev_c = crc_at(cl, l, eidx - 1);
        int64_t expect_c = entry_crc(tab, eidx, eterm, eop, ekey, eval, prev_c);
        cl->st[12] += 1;
        if (expect_c != ecrc) {
            break;
        }
        int p_slot = (int)(eidx - p_snap - 1);
        int po = log_off(p, p_slot);
        if (p_slot < p_len && cl->log[po + 1] != eterm) {
            truncated = 1;
        }
        cl->log[po + 0] = eidx;
        cl->log[po + 1] = eterm;
        cl->log[po + 2] = eop;
        cl->log[po + 3] = ekey;
        cl->log[po + 4] = eval;
        cl->log[po + 5] = ecrc;
        cl->st[4] += 1;
    }

    int64_t end_len = (prev_idx - p_snap) + to_send;
    if (truncated || end_len > p_len) {
        cl->meta[meta_off(p, 9)] = end_len;
    }
    int64_t p_new_last = last_log_idx(cl, p);
    int64_t l_comm = cl->meta[meta_off(l, 10)];
    int64_t cand_c = (l_comm < p_new_last) ? l_comm : p_new_last;
    if (cand_c > cl->meta[meta_off(p, 10)]) {
        cl->meta[meta_off(p, 10)] = cand_c;
    }
    cl->meta[meta_off(l, 19 + p)] = prev_idx + to_send;
    cl->meta[meta_off(l, 12 + p)] = prev_idx + to_send + 1;
}

static void advance_commit(Cluster *cl, int l) {
    int64_t old_c = cl->meta[meta_off(l, 10)];
    int64_t l_last = last_log_idx(cl, l);
    int64_t l_term = cl->meta[meta_off(l, 0)];
    for (int64_t cand = l_last; cand > old_c; cand--) {
        if (term_at(cl, l, cand) != l_term) {
            continue;
        }
        int cnt = 0;
        for (int j = 0; j < N_NODES; j++) {
            if (cl->meta[meta_off(l, 19 + j)] >= cand) {
                cnt += 1;
            }
        }
        if (cnt >= QUORUM) {
            cl->meta[meta_off(l, 10)] = cand;
            cl->st[6] += (cand - old_c);
            break;
        }
    }
}

static void apply_and_compact(const int64_t *tab, Cluster *cl, int n) {
    int64_t snap_idx = cl->meta[meta_off(n, 6)];
    int64_t comm = cl->meta[meta_off(n, 10)];
    int64_t app = cl->meta[meta_off(n, 11)];
    if (app < snap_idx) {
        app = snap_idx;
    }
    int base = n * SM_KEYS;
    while (app < comm) {
        int64_t nxt = app + 1;
        int slot = (int)(nxt - snap_idx - 1);
        int o = log_off(n, slot);
        int64_t eterm = cl->log[o + 1];
        int64_t op = cl->log[o + 2];
        int64_t key = cl->log[o + 3];
        int64_t val = cl->log[o + 4];
        int64_t ecrc = cl->log[o + 5];
        int64_t prev_c = crc_at(cl, n, nxt - 1);
        int64_t expect_c = entry_crc(tab, nxt, eterm, op, key, val, prev_c);
        cl->st[12] += 1;
        if (expect_c != ecrc) {
            break;
        }
        int k = (int)(key & 127LL);
        if (op == OP_SET) {
            cl->kv[base + k] = val & I31_MASK;
        } else if (op == OP_ADD) {
            cl->kv[base + k] = (cl->kv[base + k] + val) & I31_MASK;
        } else if (op == OP_XOR) {
            cl->kv[base + k] = (cl->kv[base + k] ^ val) & I31_MASK;
        } else if (op == OP_XFER) {
            int64_t amt = (val & 255LL) + 1LL;
            int k2 = (int)((k + 1 + (val >> 8)) & 127LL);
            if (cl->kv[base + k] >= amt) {
                cl->kv[base + k] = (cl->kv[base + k] - amt) & I31_MASK;
                cl->kv[base + k2] = (cl->kv[base + k2] + amt) & I31_MASK;
                cl->st[8] += 1;
            } else {
                cl->st[9] += 1;
            }
        }
        cl->st[7] += 1;
        app = nxt;
    }
    cl->meta[meta_off(n, 11)] = app;

    if (app - snap_idx >= SNAP_THRESHOLD) {
        int64_t new_sterm = term_at(cl, n, app);
        int64_t new_ecrc = crc_at(cl, n, app);
        for (int i = 0; i < SM_KEYS; i++) {
            cl->snap_kv[base + i] = cl->kv[base + i];
        }
        int64_t new_scrc = state_crc(tab, app, new_sterm, cl->kv, base);
        cl->st[12] += 1;
        int64_t drop = app - snap_idx;
        int64_t old_len = cl->meta[meta_off(n, 9)];
        int64_t rem = old_len - drop;
        if (rem < 0) {
            rem = 0;
        }
        for (int64_t i = 0; i < rem; i++) {
            int src = log_off(n, (int)(drop + i));
            int dst = log_off(n, (int)i);
            for (int w = 0; w < ENTRY_WORDS; w++) {
                cl->log[dst + w] = cl->log[src + w];
            }
        }
        cl->meta[meta_off(n, 6)] = app;
        cl->meta[meta_off(n, 7)] = new_sterm;
        cl->meta[meta_off(n, 8)] = new_scrc;
        cl->meta[meta_off(n, 26)] = new_ecrc;
        cl->meta[meta_off(n, 9)] = rem;
        cl->st[10] += 1;
    }
}

static int64_t run_tick(const int64_t *tab, Cluster *cl, int tick, int64_t sd) {
    int64_t cur_sd = sd;
    if (tick >= ACTIVE_TICKS) {
        for (int i = 0; i < N_NODES; i++) {
            cl->part[i] = 0;
        }
    } else if (tick > 0 && (tick % 48) == 0) {
        cur_sd = lcg_next(cur_sd);
        int p1 = (int)((cur_sd >> 16) % N_NODES);
        int p2 = (p1 + 1 + (int)((cur_sd >> 8) % (N_NODES - 1))) % N_NODES;
        for (int i = 0; i < N_NODES; i++) {
            cl->part[i] = (i == p1 || i == p2) ? 1 : 0;
        }
    } else if ((tick % 48) == 28) {
        for (int i = 0; i < N_NODES; i++) {
            cl->part[i] = 0;
        }
    }

    for (int n = 0; n < N_NODES; n++) {
        if (cl->meta[meta_off(n, 2)] != ROLE_LEADER) {
            int64_t et = cl->meta[meta_off(n, 3)] + 1;
            cl->meta[meta_off(n, 3)] = et;
            if (et >= cl->meta[meta_off(n, 4)]) {
                cur_sd = run_election(tab, cl, n, cur_sd);
            }
        }
    }

    if (tick < ACTIVE_TICKS) {
        cur_sd = propose_batch(tab, cl, cur_sd);
    }

    for (int l = 0; l < N_NODES; l++) {
        if (cl->meta[meta_off(l, 2)] == ROLE_LEADER) {
            int64_t hb = cl->meta[meta_off(l, 5)] + 1;
            if (hb >= 2 || tick >= ACTIVE_TICKS) {
                cl->meta[meta_off(l, 5)] = 0;
                for (int p = 0; p < N_NODES; p++) {
                    if (p == l || cl->part[p] != cl->part[l]) {
                        continue;
                    }
                    if (cl->meta[meta_off(l, 2)] != ROLE_LEADER) {
                        break;
                    }
                    replicate_peer(tab, cl, l, p);
                }
                if (cl->meta[meta_off(l, 2)] == ROLE_LEADER) {
                    advance_commit(cl, l);
                }
            } else {
                cl->meta[meta_off(l, 5)] = hb;
            }
        }
    }

    for (int n = 0; n < N_NODES; n++) {
        apply_and_compact(tab, cl, n);
    }
    return cur_sd;
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) {
        return 1;
    }
    int acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') {
            return 1;
        }
        acc = acc * 10 + (int)(c - '0');
        if (acc > 64) {
            acc = 64;
        }
    }
    return (acc >= 1) ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int rounds = scale * BASE_ROUNDS;
    int64_t tab[256];
    init_crc32c_table(tab);

    Cluster *cl = (Cluster *)malloc(sizeof(Cluster));
    if (!cl) {
        return 1;
    }

    int64_t tot[ST_LEN];
    memset(tot, 0, sizeof(tot));
    int64_t applied_sum = 0;
    Hash64 h = {3421674724LL, 2216829733LL};

    for (int r = 0; r < rounds; r++) {
        init_cluster(tab, cl, r);
        int64_t sd = (987654321LL + (int64_t)r * 2654435761LL) & I31_MASK;
        for (int tick = 0; tick < TICKS_PER_ROUND; tick++) {
            sd = run_tick(tab, cl, tick, sd);
        }
        int64_t ref_app = cl->meta[meta_off(0, 11)];
        int64_t ref_crc = state_crc(tab, ref_app, term_at(cl, 0, ref_app), cl->kv, 0);
        int64_t ok = 1;
        for (int n = 1; n < N_NODES; n++) {
            int64_t app_n = cl->meta[meta_off(n, 11)];
            int64_t nc = state_crc(tab, app_n, term_at(cl, n, app_n), cl->kv, n * SM_KEYS);
            if (nc != ref_crc || app_n != ref_app) {
                ok = 0;
            }
        }
        cl->st[13] = ok;
        applied_sum += ref_app;
        h = fnv64_u32(fnv64_u32(h, ref_crc), ref_app);
        for (int i = 0; i < ST_LEN; i++) {
            tot[i] += cl->st[i];
            h = fnv64_u32(h, cl->st[i]);
        }
    }

    int64_t conv_ok = (tot[13] == rounds) ? 1 : 0;
    uint64_t fnv = ((uint64_t)h.hi << 32) | (uint64_t)h.lo;

    printf("dist_raft_log_quorum_sim scale=%d rounds=%d nodes=%d quorum=%d ticks=%d\n",
           scale, rounds, N_NODES, QUORUM, rounds * TICKS_PER_ROUND);
    printf("raft elections=%lld leaders=%lld proposals=%lld ae_rpcs=%lld ae_entries=%lld conflicts=%lld\n",
           (long long)tot[0], (long long)tot[1], (long long)tot[2], (long long)tot[3],
           (long long)tot[4], (long long)tot[5]);
    printf("commit quorum_commits=%lld applied=%lld xfer_hits=%lld xfer_misses=%lld\n",
           (long long)tot[6], (long long)tot[7], (long long)tot[8], (long long)tot[9]);
    printf("snap compactions=%lld install_snaps=%lld crc_checks=%lld\n",
           (long long)tot[10], (long long)tot[11], (long long)tot[12]);
    printf("verify converged=%lld/%d ok=%lld applied_sum=%lld fnv64=%016llx\n",
           (long long)tot[13], rounds, (long long)conv_ok, (long long)applied_sum,
           (unsigned long long)fnv);

    free(cl);
    return 0;
}
