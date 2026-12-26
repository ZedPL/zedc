/*
 * Deterministic 5-Node Raft Replicated Key-Value State Machine with CRC32C WAL
 * Framing, Log-Index Replication, and Snapshot Compaction.
 *
 * Self-contained flat-arena C99 baseline designed for bit-exact parity with
 * `db_raft_wal_crc_log_apply.zed`. Uses strictly 32-bit/64-bit integer
 * arithmetic (zero UB, zero floating point) and a fixed LCG PRNG seed.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_NODES = 5,
    QUORUM = 3,
    KV_SIZE = 256,
    LOG_CAP = 512,
    SNAP_THRESHOLD = 48,
    MAX_BATCH = 8,
    NODE_STRIDE = 24,
    WAL_WORDS = 8,
    TICKS_PER_ROUND = 360,
    ACTIVE_TICKS = 310,
    BASE_ROUNDS = 288,
    OP_PUT = 1,
    OP_ADD = 2,
    OP_CAS = 3,
    OP_DEL = 4,
    ROLE_FOLLOWER = 0,
    ROLE_CANDIDATE = 1,
    ROLE_LEADER = 2,
    ST_LEN = 16
};

static const int64_t WAL_MAGIC = 1380009556LL;    /* 0x52414654 "RAFT" */
static const int64_t CRC32C_POLY = 2197175160LL;  /* 0x82F63B78 Castagnoli */
static const int64_t U32_MASK = 4294967295LL;     /* 0xFFFFFFFF */
static const int64_t I31_MASK = 2147483647LL;     /* 0x7FFFFFFF */

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t meta[N_NODES * NODE_STRIDE];
    int64_t wal[N_NODES * LOG_CAP * WAL_WORDS];
    int64_t kv[N_NODES * KV_SIZE];
    int64_t snap_kv[N_NODES * KV_SIZE];
    int64_t part[N_NODES];
    int64_t st[ST_LEN];
} RaftCluster;

static int64_t g_crc_tab[256];

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & I31_MASK;
}

static void init_crc32c_table(void) {
    for (int i = 0; i < 256; ++i) {
        int64_t c = (int64_t)i;
        for (int b = 0; b < 8; ++b) {
            if ((c & 1LL) != 0) {
                c = ((c >> 1) ^ CRC32C_POLY) & U32_MASK;
            } else {
                c = (c >> 1) & U32_MASK;
            }
        }
        g_crc_tab[i] = c;
    }
}

static int64_t crc32c_u32(int64_t crc, int64_t w) {
    int64_t c = crc;
    c = ((c >> 8) ^ g_crc_tab[(c ^ (w & 255LL)) & 255LL]) & U32_MASK;
    c = ((c >> 8) ^ g_crc_tab[(c ^ ((w >> 8) & 255LL)) & 255LL]) & U32_MASK;
    c = ((c >> 8) ^ g_crc_tab[(c ^ ((w >> 16) & 255LL)) & 255LL]) & U32_MASK;
    c = ((c >> 8) ^ g_crc_tab[(c ^ ((w >> 24) & 255LL)) & 255LL]) & U32_MASK;
    return c;
}

static int64_t wal_frame_crc(int64_t magic, int64_t idx, int64_t term,
                             int64_t op, int64_t key, int64_t val,
                             int64_t prev_crc) {
    int64_t c = U32_MASK;
    c = crc32c_u32(c, magic);
    c = crc32c_u32(c, idx);
    c = crc32c_u32(c, term);
    c = crc32c_u32(c, op);
    c = crc32c_u32(c, key);
    c = crc32c_u32(c, val);
    c = crc32c_u32(c, prev_crc);
    return (c ^ U32_MASK) & U32_MASK;
}

static int64_t snap_crc32c(int64_t snap_idx, int64_t snap_term,
                           const int64_t *kv_arr, int64_t base_off) {
    int64_t c = U32_MASK;
    c = crc32c_u32(c, WAL_MAGIC);
    c = crc32c_u32(c, snap_idx);
    c = crc32c_u32(c, snap_term);
    for (int i = 0; i < KV_SIZE; ++i) {
        c = crc32c_u32(c, kv_arr[base_off + i] & U32_MASK);
    }
    return (c ^ U32_MASK) & U32_MASK;
}

static Hash64 fnv64_byte(Hash64 h, int64_t b) {
    int64_t lo = (h.lo ^ (b & 255LL)) & U32_MASK;
    int64_t hi = h.hi & U32_MASK;
    int64_t p0 = lo * 435LL;
    int64_t carry = (p0 >> 32) & U32_MASK;
    int64_t nlo = p0 & U32_MASK;
    int64_t nhi = (hi * 435LL + (lo << 8) + carry) & U32_MASK;
    Hash64 out = {nhi, nlo};
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    int64_t x = v & U32_MASK;
    h = fnv64_byte(h, x & 255LL);
    h = fnv64_byte(h, (x >> 8) & 255LL);
    h = fnv64_byte(h, (x >> 16) & 255LL);
    h = fnv64_byte(h, (x >> 24) & 255LL);
    return h;
}

static int64_t meta_off(int n, int f) {
    return (int64_t)n * NODE_STRIDE + f;
}

static int64_t wal_off(int n, int slot) {
    return ((int64_t)n * LOG_CAP + slot) * WAL_WORDS;
}

static int64_t last_log_idx(const RaftCluster *c, int n) {
    return c->meta[meta_off(n, 6)] + c->meta[meta_off(n, 7)];
}

static int64_t term_at(const RaftCluster *c, int n, int64_t idx) {
    int64_t base = c->meta[meta_off(n, 6)];
    int64_t len = c->meta[meta_off(n, 7)];
    if (idx == 0) return 0;
    if (idx == base) return c->meta[meta_off(n, 11)];
    if (idx > base && idx <= base + len) {
        int slot = (int)(idx - base - 1);
        return c->wal[wal_off(n, slot) + 2];
    }
    return -1;
}

static int64_t last_log_term(const RaftCluster *c, int n) {
    return term_at(c, n, last_log_idx(c, n));
}

static void init_cluster(RaftCluster *c, int64_t round_idx) {
    memset(c, 0, sizeof(*c));
    for (int n = 0; n < N_NODES; ++n) {
        int64_t sc = snap_crc32c(0, 0, c->snap_kv, (int64_t)n * KV_SIZE);
        c->meta[meta_off(n, 0)] = 0;
        c->meta[meta_off(n, 1)] = -1;
        c->meta[meta_off(n, 2)] = ROLE_FOLLOWER;
        c->meta[meta_off(n, 3)] = 3 + ((n * 2 + (int)round_idx) % 5);
        c->meta[meta_off(n, 4)] = 0;
        c->meta[meta_off(n, 5)] = -1;
        c->meta[meta_off(n, 12)] = sc;
        c->meta[meta_off(n, 13)] = sc;
        for (int p = 0; p < N_NODES; ++p) {
            c->meta[meta_off(n, 14 + p)] = 1;
            c->meta[meta_off(n, 19 + p)] = 0;
        }
    }
}

static void append_wal_entry(RaftCluster *c, int n, int64_t term,
                             int64_t op, int64_t key, int64_t val) {
    int64_t base = c->meta[meta_off(n, 6)];
    int64_t len = c->meta[meta_off(n, 7)];
    if (len >= LOG_CAP) return;
    int64_t idx = base + len + 1;
    int64_t prev_crc = c->meta[meta_off(n, 13)];
    int64_t rec_crc = wal_frame_crc(WAL_MAGIC, idx, term, op, key, val, prev_crc);
    int64_t wo = wal_off(n, (int)len);
    c->wal[wo + 0] = WAL_MAGIC;
    c->wal[wo + 1] = idx;
    c->wal[wo + 2] = term;
    c->wal[wo + 3] = op;
    c->wal[wo + 4] = key;
    c->wal[wo + 5] = val;
    c->wal[wo + 6] = prev_crc;
    c->wal[wo + 7] = rec_crc;
    c->meta[meta_off(n, 7)] = len + 1;
    c->meta[meta_off(n, 13)] = rec_crc;
    c->st[6] += 32;
}

static void apply_one_op(RaftCluster *c, int n, int64_t op, int64_t key, int64_t val) {
    int64_t ko = (int64_t)n * KV_SIZE + key;
    int64_t cur = c->kv[ko];
    if (op == OP_PUT) {
        c->kv[ko] = val;
    } else if (op == OP_ADD) {
        c->kv[ko] = (cur + val) & I31_MASK;
    } else if (op == OP_CAS) {
        if ((cur & 15LL) == (val & 15LL)) {
            c->kv[ko] = (cur ^ val) & I31_MASK;
            c->st[10] += 1;
        } else {
            c->st[11] += 1;
        }
    } else {
        c->kv[ko] = 0;
    }
    c->st[9] += 1;
}

static void maybe_compact(RaftCluster *c, int n) {
    int64_t base = c->meta[meta_off(n, 6)];
    int64_t len = c->meta[meta_off(n, 7)];
    int64_t applied = c->meta[meta_off(n, 9)];
    if (applied - base < SNAP_THRESHOLD) return;
    int64_t drop = applied - base;
    if (drop <= 0 || drop > len) return;
    int64_t cut_term = term_at(c, n, applied);
    int64_t kbase = (int64_t)n * KV_SIZE;
    for (int i = 0; i < KV_SIZE; ++i) {
        c->snap_kv[kbase + i] = c->kv[kbase + i];
    }
    int64_t new_scrc = snap_crc32c(applied, cut_term, c->snap_kv, kbase);
    int64_t rem = len - drop;
    int64_t prev_crc = new_scrc;
    for (int64_t s = 0; s < rem; ++s) {
        int64_t src = wal_off(n, (int)(s + drop));
        int64_t dst = wal_off(n, (int)s);
        int64_t idx = c->wal[src + 1];
        int64_t tm = c->wal[src + 2];
        int64_t op = c->wal[src + 3];
        int64_t key = c->wal[src + 4];
        int64_t val = c->wal[src + 5];
        int64_t rc = wal_frame_crc(WAL_MAGIC, idx, tm, op, key, val, prev_crc);
        c->wal[dst + 0] = WAL_MAGIC;
        c->wal[dst + 1] = idx;
        c->wal[dst + 2] = tm;
        c->wal[dst + 3] = op;
        c->wal[dst + 4] = key;
        c->wal[dst + 5] = val;
        c->wal[dst + 6] = prev_crc;
        c->wal[dst + 7] = rc;
        prev_crc = rc;
    }
    c->meta[meta_off(n, 6)] = applied;
    c->meta[meta_off(n, 7)] = rem;
    c->meta[meta_off(n, 10)] = applied;
    c->meta[meta_off(n, 11)] = cut_term;
    c->meta[meta_off(n, 12)] = new_scrc;
    c->meta[meta_off(n, 13)] = prev_crc;
    c->st[12] += 1;
}

static void apply_committed(RaftCluster *c, int n) {
    int64_t commit_idx = c->meta[meta_off(n, 8)];
    int64_t applied = c->meta[meta_off(n, 9)];
    int64_t base = c->meta[meta_off(n, 6)];
    int64_t len = c->meta[meta_off(n, 7)];
    while (applied < commit_idx && applied < base + len) {
        int64_t next_i = applied + 1;
        int64_t wo = wal_off(n, (int)(next_i - base - 1));
        apply_one_op(c, n, c->wal[wo + 3], c->wal[wo + 4], c->wal[wo + 5]);
        applied = next_i;
    }
    c->meta[meta_off(n, 9)] = applied;
    maybe_compact(c, n);
}

static void start_election(RaftCluster *c, int cand) {
    int64_t new_term = c->meta[meta_off(cand, 0)] + 1;
    c->meta[meta_off(cand, 0)] = new_term;
    c->meta[meta_off(cand, 1)] = cand;
    c->meta[meta_off(cand, 2)] = ROLE_CANDIDATE;
    c->meta[meta_off(cand, 3)] = 5 + (cand % 3);
    c->meta[meta_off(cand, 5)] = -1;
    c->st[0] += 1;

    int votes = 1;
    int64_t c_last_idx = last_log_idx(c, cand);
    int64_t c_last_term = last_log_term(c, cand);
    for (int p = 0; p < N_NODES; ++p) {
        if (p == cand) continue;
        if (c->part[cand] != 0 || c->part[p] != 0) continue;
        int64_t p_term = c->meta[meta_off(p, 0)];
        if (new_term < p_term) continue;
        if (new_term > p_term) {
            c->meta[meta_off(p, 0)] = new_term;
            c->meta[meta_off(p, 1)] = -1;
            c->meta[meta_off(p, 2)] = ROLE_FOLLOWER;
            c->meta[meta_off(p, 5)] = -1;
        }
        int64_t p_vf = c->meta[meta_off(p, 1)];
        int64_t p_last_idx = last_log_idx(c, p);
        int64_t p_last_term = last_log_term(c, p);
        int up_to_date = (c_last_term > p_last_term) ||
                         (c_last_term == p_last_term && c_last_idx >= p_last_idx);
        if ((p_vf == -1 || p_vf == cand) && up_to_date) {
            c->meta[meta_off(p, 1)] = cand;
            c->meta[meta_off(p, 3)] = 5 + (p % 3);
            votes += 1;
        }
    }
    if (votes >= QUORUM) {
        c->meta[meta_off(cand, 2)] = ROLE_LEADER;
        c->meta[meta_off(cand, 5)] = cand;
        c->meta[meta_off(cand, 4)] = 0;
        for (int p = 0; p < N_NODES; ++p) {
            c->meta[meta_off(cand, 14 + p)] = c_last_idx + 1;
            c->meta[meta_off(cand, 19 + p)] = (p == cand) ? c_last_idx : 0;
        }
    }
}

static void install_snapshot_rpc(RaftCluster *c, int ldr, int peer) {
    int64_t l_term = c->meta[meta_off(ldr, 0)];
    int64_t s_idx = c->meta[meta_off(ldr, 10)];
    int64_t s_term = c->meta[meta_off(ldr, 11)];
    int64_t s_crc = c->meta[meta_off(ldr, 12)];
    int64_t l_kbase = (int64_t)ldr * KV_SIZE;
    int64_t p_kbase = (int64_t)peer * KV_SIZE;

    int64_t check_crc = snap_crc32c(s_idx, s_term, c->snap_kv, l_kbase);
    c->st[5] += 1;
    if (check_crc != s_crc) return;

    c->meta[meta_off(peer, 0)] = l_term;
    c->meta[meta_off(peer, 2)] = ROLE_FOLLOWER;
    c->meta[meta_off(peer, 5)] = ldr;
    c->meta[meta_off(peer, 3)] = 5 + (peer % 3);

    if (s_idx > c->meta[meta_off(peer, 10)]) {
        for (int i = 0; i < KV_SIZE; ++i) {
            int64_t v = c->snap_kv[l_kbase + i];
            c->snap_kv[p_kbase + i] = v;
            c->kv[p_kbase + i] = v;
        }
        c->meta[meta_off(peer, 6)] = s_idx;
        c->meta[meta_off(peer, 7)] = 0;
        c->meta[meta_off(peer, 8)] = s_idx;
        c->meta[meta_off(peer, 9)] = s_idx;
        c->meta[meta_off(peer, 10)] = s_idx;
        c->meta[meta_off(peer, 11)] = s_term;
        c->meta[meta_off(peer, 12)] = s_crc;
        c->meta[meta_off(peer, 13)] = s_crc;
        c->st[13] += 1;
    }
    c->meta[meta_off(ldr, 14 + peer)] = s_idx + 1;
    c->meta[meta_off(ldr, 19 + peer)] = s_idx;
}

static void replicate_to_peer(RaftCluster *c, int ldr, int peer) {
    if (c->part[ldr] != 0 || c->part[peer] != 0) return;
    int64_t l_term = c->meta[meta_off(ldr, 0)];
    int64_t p_term = c->meta[meta_off(peer, 0)];
    if (p_term > l_term) {
        c->meta[meta_off(ldr, 0)] = p_term;
        c->meta[meta_off(ldr, 1)] = -1;
        c->meta[meta_off(ldr, 2)] = ROLE_FOLLOWER;
        c->meta[meta_off(ldr, 5)] = -1;
        return;
    }
    int64_t next_i = c->meta[meta_off(ldr, 14 + peer)];
    int64_t l_base = c->meta[meta_off(ldr, 6)];
    if (next_i <= l_base) {
        install_snapshot_rpc(c, ldr, peer);
        return;
    }

    c->st[2] += 1;
    c->meta[meta_off(peer, 0)] = l_term;
    c->meta[meta_off(peer, 2)] = ROLE_FOLLOWER;
    c->meta[meta_off(peer, 5)] = ldr;
    c->meta[meta_off(peer, 3)] = 5 + (peer % 3);

    int64_t prev_idx = next_i - 1;
    int64_t prev_term = term_at(c, ldr, prev_idx);
    int64_t peer_prev_term = term_at(c, peer, prev_idx);
    if (peer_prev_term != prev_term) {
        c->st[4] += 1;
        int64_t dec = (next_i > 1) ? (next_i - 1) : 1;
        c->meta[meta_off(ldr, 14 + peer)] = dec;
        return;
    }

    int64_t p_base = c->meta[meta_off(peer, 6)];
    int64_t p_len = c->meta[meta_off(peer, 7)];
    int64_t want_len = prev_idx - p_base;
    if (want_len < p_len) {
        c->st[4] += 1;
        c->meta[meta_off(peer, 7)] = want_len;
        if (want_len == 0) {
            c->meta[meta_off(peer, 13)] = c->meta[meta_off(peer, 12)];
        } else {
            c->meta[meta_off(peer, 13)] = c->wal[wal_off(peer, (int)(want_len - 1)) + 7];
        }
    }

    int64_t l_last = last_log_idx(c, ldr);
    int sent = 0;
    while (next_i + sent <= l_last && sent < MAX_BATCH) {
        int64_t e_idx = next_i + sent;
        int64_t lwo = wal_off(ldr, (int)(e_idx - l_base - 1));
        int64_t emagic = c->wal[lwo + 0];
        int64_t eterm = c->wal[lwo + 2];
        int64_t eop = c->wal[lwo + 3];
        int64_t ekey = c->wal[lwo + 4];
        int64_t eval = c->wal[lwo + 5];
        int64_t eprev = c->wal[lwo + 6];
        int64_t ecrc = c->wal[lwo + 7];
        int64_t ver = wal_frame_crc(emagic, e_idx, eterm, eop, ekey, eval, eprev);
        c->st[5] += 1;
        if (emagic != WAL_MAGIC || ver != ecrc) break;
        append_wal_entry(c, peer, eterm, eop, ekey, eval);
        c->st[3] += 1;
        sent += 1;
    }

    int64_t new_match = prev_idx + sent;
    c->meta[meta_off(ldr, 14 + peer)] = new_match + 1;
    c->meta[meta_off(ldr, 19 + peer)] = new_match;

    int64_t l_commit = c->meta[meta_off(ldr, 8)];
    int64_t p_last = last_log_idx(c, peer);
    int64_t p_commit = c->meta[meta_off(peer, 8)];
    int64_t tgt = (l_commit < p_last) ? l_commit : p_last;
    if (tgt > p_commit) {
        c->meta[meta_off(peer, 8)] = tgt;
    }
    apply_committed(c, peer);
}

static void advance_leader_commit(RaftCluster *c, int ldr) {
    int64_t l_term = c->meta[meta_off(ldr, 0)];
    int64_t l_last = last_log_idx(c, ldr);
    int64_t cur_commit = c->meta[meta_off(ldr, 8)];
    c->meta[meta_off(ldr, 19 + ldr)] = l_last;
    for (int64_t idx = cur_commit + 1; idx <= l_last; ++idx) {
        if (term_at(c, ldr, idx) != l_term) continue;
        int cnt = 0;
        for (int p = 0; p < N_NODES; ++p) {
            if (c->meta[meta_off(ldr, 19 + p)] >= idx) cnt += 1;
        }
        if (cnt >= QUORUM) cur_commit = idx;
    }
    c->meta[meta_off(ldr, 8)] = cur_commit;
    apply_committed(c, ldr);
}

static void crash_and_wal_recover(RaftCluster *c, int n) {
    int64_t s_idx = c->meta[meta_off(n, 10)];
    int64_t s_crc = c->meta[meta_off(n, 12)];
    int64_t len = c->meta[meta_off(n, 7)];
    int64_t kbase = (int64_t)n * KV_SIZE;

    /* Inject torn tail frame corruption on the latest WAL slot if present. */
    if (len > 0) {
        int64_t tail_wo = wal_off(n, (int)(len - 1));
        c->wal[tail_wo + 5] = (c->wal[tail_wo + 5] ^ 255LL) & I31_MASK;
    }

    /* Reset volatile state & restore KV from last compacted snapshot. */
    for (int i = 0; i < KV_SIZE; ++i) {
        c->kv[kbase + i] = c->snap_kv[kbase + i];
    }
    c->meta[meta_off(n, 2)] = ROLE_FOLLOWER;
    c->meta[meta_off(n, 5)] = -1;
    c->meta[meta_off(n, 3)] = 4 + (n % 3);

    /* Scan WAL forward, verifying CRC32C chain, truncating at first corrupt frame. */
    int64_t prev_crc = s_crc;
    int64_t valid = 0;
    for (int64_t s = 0; s < len; ++s) {
        int64_t wo = wal_off(n, (int)s);
        int64_t magic = c->wal[wo + 0];
        int64_t idx = c->wal[wo + 1];
        int64_t tm = c->wal[wo + 2];
        int64_t op = c->wal[wo + 3];
        int64_t key = c->wal[wo + 4];
        int64_t val = c->wal[wo + 5];
        int64_t pc = c->wal[wo + 6];
        int64_t rc = c->wal[wo + 7];
        int64_t ver = wal_frame_crc(magic, idx, tm, op, key, val, pc);
        c->st[5] += 1;
        if (magic != WAL_MAGIC || idx != s_idx + s + 1 || pc != prev_crc || ver != rc) {
            c->st[8] += (len - s);
            break;
        }
        prev_crc = rc;
        valid = s + 1;
        c->st[7] += 1;
    }
    c->meta[meta_off(n, 7)] = valid;
    c->meta[meta_off(n, 13)] = prev_crc;
    int64_t new_last = s_idx + valid;
    if (c->meta[meta_off(n, 8)] > new_last) {
        c->meta[meta_off(n, 8)] = new_last;
    }
    c->meta[meta_off(n, 9)] = s_idx;
    apply_committed(c, n);
}

static int find_leader(const RaftCluster *c) {
    int best = -1;
    int64_t best_term = -1;
    for (int n = 0; n < N_NODES; ++n) {
        if (c->meta[meta_off(n, 2)] == ROLE_LEADER && c->part[n] == 0) {
            int64_t tm = c->meta[meta_off(n, 0)];
            if (tm > best_term) {
                best_term = tm;
                best = n;
            }
        }
    }
    return best;
}

static Hash64 run_round(int64_t r, int64_t tot[ST_LEN], Hash64 h) {
    RaftCluster cl;
    init_cluster(&cl, r);
    int64_t sd = 135791113LL + r * 2654435761LL;
    sd &= I31_MASK;
    int iso_ldr = -1;

    for (int tick = 0; tick < TICKS_PER_ROUND; ++tick) {
        /* Scheduled fault injection & heal. */
        if (tick == 60) {
            cl.part[(int)((r + 1) % N_NODES)] = 1;
        } else if (tick == 115) {
            cl.part[(int)((r + 1) % N_NODES)] = 0;
        } else if (tick == 125) {
            crash_and_wal_recover(&cl, (int)((r + 2) % N_NODES));
        } else if (tick == 160) {
            iso_ldr = find_leader(&cl);
            if (iso_ldr >= 0) cl.part[iso_ldr] = 1;
        } else if (tick == 215) {
            if (iso_ldr >= 0) cl.part[iso_ldr] = 0;
            iso_ldr = -1;
        } else if (tick == 245) {
            crash_and_wal_recover(&cl, (int)((r + 3) % N_NODES));
        } else if (tick == ACTIVE_TICKS) {
            for (int n = 0; n < N_NODES; ++n) cl.part[n] = 0;
        }

        /* Election timers. */
        for (int n = 0; n < N_NODES; ++n) {
            if (cl.meta[meta_off(n, 2)] != ROLE_LEADER) {
                int64_t et = cl.meta[meta_off(n, 3)] - 1;
                cl.meta[meta_off(n, 3)] = et;
                if (et <= 0) {
                    start_election(&cl, n);
                }
            }
        }

        /* Client proposals on active leader. */
        int ldr = find_leader(&cl);
        if (ldr >= 0 && tick < ACTIVE_TICKS) {
            sd = lcg_next(sd);
            int n_ops = 1 + (int)((sd >> 8) % 3);
            int64_t l_term = cl.meta[meta_off(ldr, 0)];
            for (int k = 0; k < n_ops; ++k) {
                sd = lcg_next(sd);
                int64_t op = 1 + ((sd >> 7) & 3LL);
                int64_t key = (sd >> 11) & 255LL;
                sd = lcg_next(sd);
                int64_t val = sd & I31_MASK;
                append_wal_entry(&cl, ldr, l_term, op, key, val);
                cl.st[1] += 1;
            }
        }

        /* Leader replication & commit advancement. */
        for (int n = 0; n < N_NODES; ++n) {
            if (cl.meta[meta_off(n, 2)] == ROLE_LEADER) {
                for (int p = 0; p < N_NODES; ++p) {
                    if (p != n) replicate_to_peer(&cl, n, p);
                }
                if (cl.meta[meta_off(n, 2)] == ROLE_LEADER) {
                    advance_leader_commit(&cl, n);
                }
            }
        }
    }

    /* Verify cluster-wide convergence & fold KV CRC32C into FNV-1a digest. */
    int64_t ref_crc = snap_crc32c(cl.meta[meta_off(0, 9)],
                                  term_at(&cl, 0, cl.meta[meta_off(0, 9)]),
                                  cl.kv, 0);
    int64_t ref_app = cl.meta[meta_off(0, 9)];
    int conv = 1;
    for (int n = 1; n < N_NODES; ++n) {
        int64_t nc = snap_crc32c(cl.meta[meta_off(n, 9)],
                                 term_at(&cl, n, cl.meta[meta_off(n, 9)]),
                                 cl.kv, (int64_t)n * KV_SIZE);
        if (nc != ref_crc || cl.meta[meta_off(n, 9)] != ref_app) {
            conv = 0;
        }
    }
    cl.st[14] = conv;
    cl.st[15] = ref_app;

    h = fnv64_i64(h, ref_crc);
    h = fnv64_i64(h, ref_app);
    for (int i = 0; i < ST_LEN; ++i) {
        tot[i] += cl.st[i];
        h = fnv64_i64(h, cl.st[i]);
    }
    return h;
}

static int parse_scale(const char *s) {
    if (!s || s[0] == '\0') return 1;
    int v = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') return 1;
        v = v * 10 + (s[i] - '0');
        if (v > 64) return 64;
    }
    return (v < 1) ? 1 : v;
}

int main(int argc, char **argv) {
    init_crc32c_table();
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int64_t rounds = (int64_t)scale * BASE_ROUNDS;
    int64_t tot[ST_LEN];
    memset(tot, 0, sizeof(tot));
    Hash64 h = {3421674724LL, 2216829733LL};

    for (int64_t r = 0; r < rounds; ++r) {
        h = run_round(r, tot, h);
    }

    int conv_ok = (tot[14] == rounds) ? 1 : 0;
    printf("db_raft_wal_crc_log_apply scale=%d rounds=%lld nodes=%d ticks=%lld\n",
           scale, (long long)rounds, N_NODES, (long long)(rounds * TICKS_PER_ROUND));
    printf("raft elections=%lld proposals=%lld ae_rpcs=%lld ae_entries=%lld conflicts=%lld\n",
           (long long)tot[0], (long long)tot[1], (long long)tot[2],
           (long long)tot[3], (long long)tot[4]);
    printf("wal crc_checks=%lld bytes=%lld replays=%lld corrupt_trunc=%lld\n",
           (long long)tot[5], (long long)tot[6], (long long)tot[7], (long long)tot[8]);
    printf("state applied=%lld cas_hits=%lld cas_misses=%lld compactions=%lld install_snaps=%lld\n",
           (long long)tot[9], (long long)tot[10], (long long)tot[11],
           (long long)tot[12], (long long)tot[13]);
    printf("verify converged=%d/%lld ok=%d applied_sum=%lld fnv64=%08llx%08llx\n",
           (int)tot[14], (long long)rounds, conv_ok, (long long)tot[15],
           (unsigned long long)(h.hi & U32_MASK),
           (unsigned long long)(h.lo & U32_MASK));
    return 0;
}
