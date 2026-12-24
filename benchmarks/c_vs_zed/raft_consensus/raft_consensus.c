/*
 * Deterministic 5-Node Raft Replicated State Machine Simulator (C99 Reference).
 *
 * Simulates a 5-node Raft cluster over N*64 deterministic ticks (1x: 64 ticks, 8x: 512 ticks):
 * leader election terms, RequestVote RPCs with log up-to-date checks, AppendEntries RPC log
 * replication with conflict backtracking, majority commit-index advancement, periodic network
 * partition/healing and node crash/recovery fault injection, InstallSnapshot catch-up, and
 * 64-key KV state-machine apply + log compaction with 64-bit FNV-1a digests.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_NODES = 5,
    QUORUM = 3,
    TICKS_BASE = 64,
    LOG_CAP = 256,
    LOG_MASK = 255,
    LOG_STRIDE = 4,
    KV_SIZE = 64,
    COMPACT_THRESH = 64,
    CMDS_PER_TICK = 16,
    APPEND_BATCH = 32,
    NODE_STRIDE = 24,
    ROLE_FOLLOWER = 0,
    ROLE_CANDIDATE = 1,
    ROLE_LEADER = 2,
    F_TERM = 0,
    F_ROLE = 1,
    F_VOTED = 2,
    F_LEADER = 3,
    F_TIMER = 4,
    F_LAST_IDX = 5,
    F_COMMIT = 6,
    F_APPLIED = 7,
    F_SNAP_IDX = 8,
    F_SNAP_TERM = 9,
    F_PART = 10,
    F_CRASH = 11,
    F_NEXT0 = 14,
    F_MATCH0 = 19,
    M_RNG = 0,
    M_ELECTIONS = 1,
    M_RV = 2,
    M_AE = 3,
    M_SNAP = 4,
    M_COMMITS = 5,
    M_APPLIES = 6,
    M_COMPACTS = 7,
    M_FAULTS = 8,
    M_H_HI = 9,
    M_H_LO = 10,
    M_CMD_SEQ = 11,
    META_LEN = 12
};

static const uint64_t U32_MASK = 4294967295ULL;
static const uint64_t FNV64_OFF_HI = 3421674724ULL;
static const uint64_t FNV64_OFF_LO = 2216829733ULL;

typedef struct {
    int64_t nodes[N_NODES * NODE_STRIDE];
    int64_t logs[N_NODES * LOG_CAP * LOG_STRIDE];
    int64_t kv[N_NODES * KV_SIZE];
    int64_t meta[META_LEN];
} Sim;

static inline int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) % 2147483647LL;
}

static inline void fnv_fold(int64_t *meta, int64_t v) {
    uint64_t hi = (uint64_t)meta[M_H_HI];
    uint64_t lo = (uint64_t)meta[M_H_LO];
    uint64_t lo_x = lo ^ ((uint64_t)v & U32_MASK);
    uint64_t carry = (lo_x * 435ULL) >> 32;
    uint64_t hi_shl = (lo_x & 16777215ULL) * 256ULL;
    meta[M_H_HI] = (int64_t)((hi * 435ULL + carry + hi_shl) & U32_MASK);
    meta[M_H_LO] = (int64_t)((lo_x * 435ULL) & U32_MASK);
}

static inline int64_t log_term_at(const Sim *s, int64_t n, int64_t idx) {
    int64_t nb = n * NODE_STRIDE;
    if (idx == 0) return 0;
    if (idx == s->nodes[nb + F_SNAP_IDX]) return s->nodes[nb + F_SNAP_TERM];
    if (idx < s->nodes[nb + F_SNAP_IDX] || idx > s->nodes[nb + F_LAST_IDX]) return -1;
    int64_t off = ((n * LOG_CAP) + (idx & LOG_MASK)) * LOG_STRIDE;
    return s->logs[off];
}

static inline int reachable(const Sim *s, int64_t a, int64_t b) {
    int64_t ab = a * NODE_STRIDE;
    int64_t bb = b * NODE_STRIDE;
    return s->nodes[ab + F_CRASH] == 0 && s->nodes[bb + F_CRASH] == 0 &&
           s->nodes[ab + F_PART] == s->nodes[bb + F_PART];
}

static inline void reset_timer(Sim *s, int64_t n) {
    int64_t r = lcg_next(s->meta[M_RNG]);
    s->meta[M_RNG] = r;
    s->nodes[n * NODE_STRIDE + F_TIMER] = 5 + (r % 5);
}

static inline void step_down(Sim *s, int64_t n, int64_t new_term, int64_t ldr) {
    int64_t nb = n * NODE_STRIDE;
    s->nodes[nb + F_TERM] = new_term;
    s->nodes[nb + F_ROLE] = ROLE_FOLLOWER;
    s->nodes[nb + F_VOTED] = -1;
    s->nodes[nb + F_LEADER] = ldr;
}

static int64_t find_leader(const Sim *s, int64_t fallback) {
    for (int64_t n = 0; n < N_NODES; n++) {
        int64_t nb = n * NODE_STRIDE;
        if (s->nodes[nb + F_CRASH] == 0 && s->nodes[nb + F_ROLE] == ROLE_LEADER) {
            return n;
        }
    }
    return fallback;
}

static void inject_faults(Sim *s, int64_t tick) {
    int64_t phase = tick % 32;
    int64_t cyc = tick / 32;
    if (phase == 10) {
        int64_t v = find_leader(s, cyc % N_NODES);
        int64_t v2 = (v + 1) % N_NODES;
        for (int64_t n = 0; n < N_NODES; n++) {
            s->nodes[n * NODE_STRIDE + F_PART] = (n == v || n == v2) ? 1 : 0;
        }
        s->meta[M_FAULTS]++;
    } else if (phase == 18) {
        for (int64_t n = 0; n < N_NODES; n++) {
            s->nodes[n * NODE_STRIDE + F_PART] = 0;
        }
        s->meta[M_FAULTS]++;
    } else if (phase == 22) {
        int64_t v = find_leader(s, (cyc + 2) % N_NODES);
        s->nodes[v * NODE_STRIDE + F_CRASH] = 1;
        s->meta[M_FAULTS]++;
    } else if (phase == 27) {
        for (int64_t n = 0; n < N_NODES; n++) {
            int64_t nb = n * NODE_STRIDE;
            if (s->nodes[nb + F_CRASH] != 0) {
                s->nodes[nb + F_CRASH] = 0;
                s->nodes[nb + F_ROLE] = ROLE_FOLLOWER;
                s->nodes[nb + F_LEADER] = -1;
                reset_timer(s, n);
            }
        }
        s->meta[M_FAULTS]++;
    }
}

static void run_election(Sim *s, int64_t c) {
    int64_t cb = c * NODE_STRIDE;
    int64_t c_term = s->nodes[cb + F_TERM] + 1;
    s->nodes[cb + F_TERM] = c_term;
    s->nodes[cb + F_ROLE] = ROLE_CANDIDATE;
    s->nodes[cb + F_VOTED] = c;
    s->nodes[cb + F_LEADER] = -1;
    reset_timer(s, c);
    s->meta[M_ELECTIONS]++;

    int64_t c_last_idx = s->nodes[cb + F_LAST_IDX];
    int64_t c_last_term = log_term_at(s, c, c_last_idx);
    int64_t votes = 1;

    for (int64_t p = 0; p < N_NODES; p++) {
        if (p == c || s->nodes[cb + F_ROLE] != ROLE_CANDIDATE) continue;
        if (!reachable(s, c, p)) continue;
        s->meta[M_RV]++;
        int64_t pb = p * NODE_STRIDE;
        int64_t p_term = s->nodes[pb + F_TERM];
        if (c_term > p_term) {
            step_down(s, p, c_term, -1);
            p_term = c_term;
        }
        if (p_term > c_term) {
            step_down(s, c, p_term, -1);
            continue;
        }
        int64_t p_last_idx = s->nodes[pb + F_LAST_IDX];
        int64_t p_last_term = log_term_at(s, p, p_last_idx);
        int64_t p_voted = s->nodes[pb + F_VOTED];
        int log_ok = (c_last_term > p_last_term) ||
                     (c_last_term == p_last_term && c_last_idx >= p_last_idx);
        if ((p_voted == -1 || p_voted == c) && log_ok) {
            s->nodes[pb + F_VOTED] = c;
            reset_timer(s, p);
            votes++;
        }
    }

    if (s->nodes[cb + F_ROLE] == ROLE_CANDIDATE && votes >= QUORUM) {
        s->nodes[cb + F_ROLE] = ROLE_LEADER;
        s->nodes[cb + F_LEADER] = c;
        for (int64_t p = 0; p < N_NODES; p++) {
            s->nodes[cb + F_NEXT0 + p] = c_last_idx + 1;
            s->nodes[cb + F_MATCH0 + p] = (p == c) ? c_last_idx : 0;
        }
    }
}

static void tick_timers_and_elections(Sim *s) {
    for (int64_t n = 0; n < N_NODES; n++) {
        int64_t nb = n * NODE_STRIDE;
        if (s->nodes[nb + F_CRASH] != 0 || s->nodes[nb + F_ROLE] == ROLE_LEADER) continue;
        int64_t tm = s->nodes[nb + F_TIMER] - 1;
        s->nodes[nb + F_TIMER] = tm;
        if (tm <= 0) {
            run_election(s, n);
        }
    }
}

static void propose_cmds(Sim *s) {
    for (int64_t l = 0; l < N_NODES; l++) {
        int64_t lb = l * NODE_STRIDE;
        if (s->nodes[lb + F_CRASH] != 0 || s->nodes[lb + F_ROLE] != ROLE_LEADER) continue;
        int64_t l_term = s->nodes[lb + F_TERM];
        for (int64_t k = 0; k < CMDS_PER_TICK; k++) {
            int64_t last_idx = s->nodes[lb + F_LAST_IDX];
            int64_t snap_idx = s->nodes[lb + F_SNAP_IDX];
            if (last_idx - snap_idx >= LOG_CAP - 16) break;
            int64_t r = lcg_next(s->meta[M_RNG]);
            s->meta[M_RNG] = r;
            int64_t seq = s->meta[M_CMD_SEQ];
            s->meta[M_CMD_SEQ] = seq + 1;
            int64_t op = r & 3;
            int64_t key = (r >> 2) & 63;
            int64_t val = ((r >> 8) & 65535) + (seq % 997);
            int64_t idx = last_idx + 1;
            int64_t off = ((l * LOG_CAP) + (idx & LOG_MASK)) * LOG_STRIDE;
            s->logs[off] = l_term;
            s->logs[off + 1] = op;
            s->logs[off + 2] = key;
            s->logs[off + 3] = val;
            s->nodes[lb + F_LAST_IDX] = idx;
            s->nodes[lb + F_MATCH0 + l] = idx;
        }
    }
}

static void send_install_snapshot(Sim *s, int64_t l, int64_t p) {
    int64_t lb = l * NODE_STRIDE;
    int64_t pb = p * NODE_STRIDE;
    s->meta[M_SNAP]++;
    int64_t l_term = s->nodes[lb + F_TERM];
    int64_t p_term = s->nodes[pb + F_TERM];
    if (l_term < p_term) {
        step_down(s, l, p_term, -1);
        return;
    }
    if (l_term > p_term || s->nodes[pb + F_ROLE] != ROLE_FOLLOWER) {
        step_down(s, p, l_term, l);
    } else {
        s->nodes[pb + F_LEADER] = l;
    }
    reset_timer(s, p);
    int64_t l_snap = s->nodes[lb + F_SNAP_IDX];
    int64_t l_sterm = s->nodes[lb + F_SNAP_TERM];
    if (l_snap > s->nodes[pb + F_SNAP_IDX]) {
        for (int64_t k = 0; k < KV_SIZE; k++) {
            s->kv[p * KV_SIZE + k] = s->kv[l * KV_SIZE + k];
        }
        s->nodes[pb + F_SNAP_IDX] = l_snap;
        s->nodes[pb + F_SNAP_TERM] = l_sterm;
        if (s->nodes[pb + F_LAST_IDX] < l_snap) s->nodes[pb + F_LAST_IDX] = l_snap;
        if (s->nodes[pb + F_COMMIT] < l_snap) s->nodes[pb + F_COMMIT] = l_snap;
        if (s->nodes[pb + F_APPLIED] < l_snap) s->nodes[pb + F_APPLIED] = l_snap;
    }
    s->nodes[lb + F_MATCH0 + p] = l_snap;
    s->nodes[lb + F_NEXT0 + p] = l_snap + 1;
}

static void send_append_entries(Sim *s, int64_t l, int64_t p) {
    int64_t lb = l * NODE_STRIDE;
    int64_t pb = p * NODE_STRIDE;
    s->meta[M_AE]++;
    int64_t l_term = s->nodes[lb + F_TERM];
    int64_t p_term = s->nodes[pb + F_TERM];
    if (l_term < p_term) {
        step_down(s, l, p_term, -1);
        return;
    }
    if (l_term > p_term || s->nodes[pb + F_ROLE] != ROLE_FOLLOWER) {
        step_down(s, p, l_term, l);
    } else {
        s->nodes[pb + F_LEADER] = l;
    }
    reset_timer(s, p);

    int64_t nxt = s->nodes[lb + F_NEXT0 + p];
    int64_t prev_idx = nxt - 1;
    int64_t prev_term = log_term_at(s, l, prev_idx);
    int64_t p_last = s->nodes[pb + F_LAST_IDX];
    int64_t p_prev_term = log_term_at(s, p, prev_idx);

    if (prev_idx > p_last || p_prev_term != prev_term) {
        int64_t new_nxt = (prev_idx > p_last) ? (p_last + 1) : ((nxt > 1) ? (nxt - 1) : 1);
        s->nodes[lb + F_NEXT0 + p] = new_nxt;
        return;
    }

    int64_t l_last = s->nodes[lb + F_LAST_IDX];
    int64_t end_idx = nxt + APPEND_BATCH - 1;
    if (end_idx > l_last) end_idx = l_last;

    for (int64_t idx = nxt; idx <= end_idx; idx++) {
        int64_t loff = ((l * LOG_CAP) + (idx & LOG_MASK)) * LOG_STRIDE;
        int64_t poff = ((p * LOG_CAP) + (idx & LOG_MASK)) * LOG_STRIDE;
        int64_t eterm = s->logs[loff];
        if (idx <= s->nodes[pb + F_LAST_IDX] && log_term_at(s, p, idx) != eterm) {
            s->nodes[pb + F_LAST_IDX] = idx - 1;
        }
        s->logs[poff] = eterm;
        s->logs[poff + 1] = s->logs[loff + 1];
        s->logs[poff + 2] = s->logs[loff + 2];
        s->logs[poff + 3] = s->logs[loff + 3];
        if (idx > s->nodes[pb + F_LAST_IDX]) {
            s->nodes[pb + F_LAST_IDX] = idx;
        }
    }

    int64_t last_sent = (end_idx >= nxt) ? end_idx : prev_idx;
    int64_t l_commit = s->nodes[lb + F_COMMIT];
    if (l_commit > s->nodes[pb + F_COMMIT]) {
        int64_t nc = (l_commit < last_sent) ? l_commit : last_sent;
        if (nc > s->nodes[pb + F_COMMIT]) {
            s->nodes[pb + F_COMMIT] = nc;
        }
    }
    s->nodes[lb + F_MATCH0 + p] = last_sent;
    s->nodes[lb + F_NEXT0 + p] = last_sent + 1;
}

static void replicate_and_commit(Sim *s) {
    for (int64_t l = 0; l < N_NODES; l++) {
        int64_t lb = l * NODE_STRIDE;
        if (s->nodes[lb + F_CRASH] != 0 || s->nodes[lb + F_ROLE] != ROLE_LEADER) continue;
        for (int64_t p = 0; p < N_NODES; p++) {
            if (p == l) continue;
            if (s->nodes[lb + F_CRASH] != 0 || s->nodes[lb + F_ROLE] != ROLE_LEADER) break;
            if (!reachable(s, l, p)) continue;
            int64_t nxt = s->nodes[lb + F_NEXT0 + p];
            if (nxt <= s->nodes[lb + F_SNAP_IDX]) {
                send_install_snapshot(s, l, p);
            } else {
                send_append_entries(s, l, p);
            }
        }
        if (s->nodes[lb + F_CRASH] != 0 || s->nodes[lb + F_ROLE] != ROLE_LEADER) continue;
        int64_t old_c = s->nodes[lb + F_COMMIT];
        int64_t hi = s->nodes[lb + F_LAST_IDX];
        int64_t l_term = s->nodes[lb + F_TERM];
        for (int64_t idx = hi; idx > old_c; idx--) {
            if (log_term_at(s, l, idx) != l_term) continue;
            int64_t cnt = 0;
            for (int64_t p = 0; p < N_NODES; p++) {
                if (s->nodes[lb + F_MATCH0 + p] >= idx) cnt++;
            }
            if (cnt >= QUORUM) {
                s->nodes[lb + F_COMMIT] = idx;
                s->meta[M_COMMITS] += (idx - old_c);
                fnv_fold(s->meta, l);
                fnv_fold(s->meta, l_term);
                fnv_fold(s->meta, idx);
                break;
            }
        }
    }
}

static void apply_and_compact(Sim *s) {
    for (int64_t n = 0; n < N_NODES; n++) {
        int64_t nb = n * NODE_STRIDE;
        if (s->nodes[nb + F_CRASH] != 0) continue;
        int64_t applied = s->nodes[nb + F_APPLIED];
        int64_t commit = s->nodes[nb + F_COMMIT];
        while (applied < commit) {
            applied++;
            int64_t off = ((n * LOG_CAP) + (applied & LOG_MASK)) * LOG_STRIDE;
            int64_t op = s->logs[off + 1];
            int64_t key = s->logs[off + 2];
            int64_t val = s->logs[off + 3];
            int64_t kidx = n * KV_SIZE + key;
            int64_t cur = s->kv[kidx];
            int64_t nv = 0;
            if (op == 0) {
                nv = val;
            } else if (op == 1) {
                nv = (cur + val) & 2147483647LL;
            } else if (op == 2) {
                nv = cur ^ val;
            } else {
                nv = 0;
            }
            s->kv[kidx] = nv;
            s->meta[M_APPLIES]++;
            fnv_fold(s->meta, nv);
        }
        s->nodes[nb + F_APPLIED] = applied;

        if (applied - s->nodes[nb + F_SNAP_IDX] >= COMPACT_THRESH) {
            int64_t sterm = log_term_at(s, n, applied);
            s->nodes[nb + F_SNAP_IDX] = applied;
            s->nodes[nb + F_SNAP_TERM] = sterm;
            s->meta[M_COMPACTS]++;
            for (int64_t k = 0; k < KV_SIZE; k++) {
                fnv_fold(s->meta, s->kv[n * KV_SIZE + k]);
            }
        }
    }
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        acc = acc * 10 + (*p - '0');
        if (acc > 1000000) return def_val;
    }
    return (acc > 0) ? (int)acc : def_val;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t ticks = (int64_t)scale * TICKS_BASE;

    Sim *s = (Sim *)calloc(1, sizeof(Sim));
    if (!s) return 1;

    for (int64_t n = 0; n < N_NODES; n++) {
        int64_t nb = n * NODE_STRIDE;
        s->nodes[nb + F_VOTED] = -1;
        s->nodes[nb + F_LEADER] = -1;
        s->nodes[nb + F_TIMER] = 2 + n * 2;
        for (int64_t p = 0; p < N_NODES; p++) {
            s->nodes[nb + F_NEXT0 + p] = 1;
        }
    }
    s->meta[M_RNG] = 123456789LL;
    s->meta[M_H_HI] = (int64_t)FNV64_OFF_HI;
    s->meta[M_H_LO] = (int64_t)FNV64_OFF_LO;

    for (int64_t t = 0; t < ticks; t++) {
        inject_faults(s, t);
        tick_timers_and_elections(s);
        propose_cmds(s);
        replicate_and_commit(s);
        apply_and_compact(s);
    }

    int64_t max_term = 0;
    for (int64_t n = 0; n < N_NODES; n++) {
        int64_t tm = s->nodes[n * NODE_STRIDE + F_TERM];
        if (tm > max_term) max_term = tm;
    }

    int64_t kv_meta[META_LEN] = {0};
    kv_meta[M_H_HI] = (int64_t)FNV64_OFF_HI;
    kv_meta[M_H_LO] = (int64_t)FNV64_OFF_LO;
    for (int64_t i = 0; i < N_NODES * KV_SIZE; i++) {
        fnv_fold(kv_meta, s->kv[i]);
    }

    printf("raft_consensus scale=%d nodes=%d ticks=%lld cmds_per_tick=%d\n",
           scale, N_NODES, (long long)ticks, CMDS_PER_TICK);
    printf("result max_term=%lld elections=%lld rv_rpcs=%lld ae_rpcs=%lld snap_rpcs=%lld "
           "commits=%lld applies=%lld compactions=%lld faults=%lld "
           "kv_fnv64=%08llx%08llx fnv64=%08llx%08llx\n",
           (long long)max_term,
           (long long)s->meta[M_ELECTIONS],
           (long long)s->meta[M_RV],
           (long long)s->meta[M_AE],
           (long long)s->meta[M_SNAP],
           (long long)s->meta[M_COMMITS],
           (long long)s->meta[M_APPLIES],
           (long long)s->meta[M_COMPACTS],
           (long long)s->meta[M_FAULTS],
           (unsigned long long)(uint32_t)kv_meta[M_H_HI],
           (unsigned long long)(uint32_t)kv_meta[M_H_LO],
           (unsigned long long)(uint32_t)s->meta[M_H_HI],
           (unsigned long long)(uint32_t)s->meta[M_H_LO]);

    free(s);
    return 0;
}
