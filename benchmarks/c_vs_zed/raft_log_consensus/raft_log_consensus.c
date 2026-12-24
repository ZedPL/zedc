/*
 * Deterministic 7-Node Raft Log Consensus Simulator (C99 Reference).
 *
 * Runs `scale` independent rounds (each 240 ticks: 216 active ticks with client
 * proposals + scheduled minority-partition / single-node-isolation / heal fault
 * injection, followed by a 24-tick healed convergence window). Verifies leader
 * election, RequestVote log up-to-date checks, AppendEntries log replication with
 * conflict backtracking & uncommitted suffix truncation, majority commit-index
 * advancement, 128-key KV state-machine application, and 64-bit FNV-1a digests.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N_NODES = 7,
    QUORUM = 4,
    LOG_CAP = 1024,
    LOG_STRIDE = 4,
    KV_SIZE = 128,
    NODE_STRIDE = 26,
    TICKS_PER_ROUND = 240,
    ACTIVE_TICKS = 216,
    CMDS_PER_TICK = 4,
    APPEND_BATCH = 24,
    ST_LEN = 13
};

static const int64_t U32_MASK = 4294967295LL;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t FNV_INIT_HI = 3421674724LL;
static const int64_t FNV_INIT_LO = 2216829733LL;

typedef struct {
    int64_t nodes[N_NODES * NODE_STRIDE];
    int64_t logs[N_NODES * LOG_CAP * LOG_STRIDE];
    int64_t kv[N_NODES * KV_SIZE];
    int64_t st[ST_LEN];
} RaftSim;

static int64_t lcg_next(int64_t s) {
    return (s * 1103515245LL + 12345LL) & LCG_MASK;
}

static void fnv_u32(int64_t *hi, int64_t *lo, int64_t v) {
    int64_t h = *hi;
    int64_t l = *lo;
    for (int k = 0; k < 4; k++) {
        int64_t x = l ^ ((v >> (k * 8)) & 255LL);
        int64_t p = x * 435LL;
        h = (h * 435LL + (p >> 32) + ((x & 16777215LL) * 256LL)) & U32_MASK;
        l = p & U32_MASK;
    }
    *hi = h;
    *lo = l;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || s[0] == '\0') {
        return def_val;
    }
    int64_t acc = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p != '\0'; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(*p - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : def_val;
}

static int64_t log_term(const RaftSim *sim, int n, int64_t idx) {
    int64_t last = sim->nodes[n * NODE_STRIDE + 5];
    if (idx <= 0) {
        return 0;
    }
    if (idx > last) {
        return -1;
    }
    return sim->logs[(n * LOG_CAP + (int)idx) * LOG_STRIDE];
}

static int reachable(const RaftSim *sim, int a, int b) {
    if (a == b) {
        return 1;
    }
    int64_t pa = sim->nodes[a * NODE_STRIDE + 8];
    int64_t pb = sim->nodes[b * NODE_STRIDE + 8];
    return (pa == pb) && (pa != 2);
}

static void step_down(RaftSim *sim, int n, int64_t nt, int64_t ldr) {
    int nb = n * NODE_STRIDE;
    sim->nodes[nb + 0] = nt;
    sim->nodes[nb + 1] = 0;
    sim->nodes[nb + 2] = -1;
    sim->nodes[nb + 3] = ldr;
}

static void reset_timer(RaftSim *sim, int n) {
    int64_t r = lcg_next(sim->st[11]);
    sim->st[11] = r;
    sim->nodes[n * NODE_STRIDE + 4] = 4 + (r % 6);
}

static int find_leader(const RaftSim *sim, int fallback) {
    int best = fallback;
    int64_t best_term = -1;
    for (int n = 0; n < N_NODES; n++) {
        int nb = n * NODE_STRIDE;
        if (sim->nodes[nb + 1] == 2 && sim->nodes[nb + 0] > best_term) {
            best_term = sim->nodes[nb + 0];
            best = n;
        }
    }
    return best;
}

static void inject_faults(RaftSim *sim, int tick) {
    if (tick == 24 || tick == 60 || tick == 96 || tick == 132 || tick == 168 || tick == 204) {
        int ldr = find_leader(sim, (tick / 12) % N_NODES);
        int m1 = (ldr + 1) % N_NODES;
        int m2 = (ldr + 2) % N_NODES;
        for (int i = 0; i < N_NODES; i++) {
            int in_min = (i == ldr || i == m1 || i == m2);
            sim->nodes[i * NODE_STRIDE + 8] = in_min ? 1 : 0;
        }
        sim->st[9] += 1;
    } else if (tick == 12 || tick == 84 || tick == 156) {
        int ldr = find_leader(sim, 0);
        int iso = (ldr + 3) % N_NODES;
        sim->nodes[iso * NODE_STRIDE + 8] = 2;
        sim->st[9] += 1;
    } else if (tick == 38 || tick == 74 || tick == 110 || tick == 146 || tick == 182 || tick == ACTIVE_TICKS) {
        for (int i = 0; i < N_NODES; i++) {
            sim->nodes[i * NODE_STRIDE + 8] = 0;
        }
        sim->st[9] += 1;
    }
}

static void start_election(RaftSim *sim, int n) {
    int nb = n * NODE_STRIDE;
    int64_t nt = sim->nodes[nb + 0] + 1;
    sim->nodes[nb + 0] = nt;
    sim->nodes[nb + 1] = 1;
    sim->nodes[nb + 2] = n;
    sim->nodes[nb + 3] = -1;
    sim->nodes[nb + 9] = 1;
    reset_timer(sim, n);
    sim->st[0] += 1;

    int64_t c_idx = sim->nodes[nb + 5];
    int64_t c_term = log_term(sim, n, c_idx);

    for (int p = 0; p < N_NODES; p++) {
        if (p == n || !reachable(sim, n, p) || sim->nodes[nb + 1] != 1) {
            continue;
        }
        sim->st[2] += 1;
        int pb = p * NODE_STRIDE;
        int64_t pt = sim->nodes[pb + 0];
        if (pt > nt) {
            step_down(sim, n, pt, -1);
            continue;
        }
        if (pt < nt) {
            step_down(sim, p, nt, -1);
        }
        int64_t p_idx = sim->nodes[pb + 5];
        int64_t p_term = log_term(sim, p, p_idx);
        int up_to_date = (c_term > p_term) || (c_term == p_term && c_idx >= p_idx);
        int64_t vf = sim->nodes[pb + 2];
        if ((vf == -1 || vf == n) && up_to_date) {
            sim->nodes[pb + 2] = n;
            reset_timer(sim, p);
            sim->nodes[nb + 9] += 1;
        }
    }

    if (sim->nodes[nb + 1] == 1 && sim->nodes[nb + 9] >= QUORUM) {
        sim->nodes[nb + 1] = 2;
        sim->nodes[nb + 3] = n;
        sim->st[1] += 1;
        int64_t l_idx = sim->nodes[nb + 5];
        for (int p = 0; p < N_NODES; p++) {
            sim->nodes[nb + 12 + p] = l_idx + 1;
            sim->nodes[nb + 19 + p] = (p == n) ? l_idx : 0;
        }
    }
}

static void step_elections(RaftSim *sim) {
    for (int n = 0; n < N_NODES; n++) {
        int nb = n * NODE_STRIDE;
        if (sim->nodes[nb + 1] != 2) {
            int64_t t = sim->nodes[nb + 4] - 1;
            sim->nodes[nb + 4] = t;
            if (t <= 0) {
                start_election(sim, n);
            }
        }
    }
}

static void propose_commands(RaftSim *sim, int tick) {
    if (tick >= ACTIVE_TICKS) {
        return;
    }
    for (int l = 0; l < N_NODES; l++) {
        int lb = l * NODE_STRIDE;
        if (sim->nodes[lb + 1] != 2) {
            continue;
        }
        for (int c = 0; c < CMDS_PER_TICK; c++) {
            int64_t idx = sim->nodes[lb + 5] + 1;
            if (idx >= LOG_CAP) {
                break;
            }
            int64_t r1 = lcg_next(sim->st[11]);
            int64_t r2 = lcg_next(r1);
            sim->st[11] = r2;
            int64_t op = r1 & 3LL;
            int64_t key = (r1 >> 4) & 127LL;
            int64_t val = ((r2 >> 4) & 65535LL) + 1;
            int base = (l * LOG_CAP + (int)idx) * LOG_STRIDE;
            sim->logs[base + 0] = sim->nodes[lb + 0];
            sim->logs[base + 1] = op;
            sim->logs[base + 2] = key;
            sim->logs[base + 3] = val;
            sim->nodes[lb + 5] = idx;
            sim->nodes[lb + 19 + l] = idx;
            sim->nodes[lb + 12 + l] = idx + 1;
            sim->st[12] += 1;
        }
    }
}

static int64_t ae_backtrack(const RaftSim *sim, int p, int64_t ni, int64_t prev_idx, int64_t p_prev_term) {
    int64_t p_last = sim->nodes[p * NODE_STRIDE + 5];
    if (prev_idx > p_last) {
        return p_last + 1;
    }
    int64_t cur = prev_idx;
    while (cur > 1 && log_term(sim, p, cur - 1) == p_prev_term) {
        cur -= 1;
    }
    int64_t next_ni = (cur < ni) ? cur : (ni - 1);
    return (next_ni >= 1) ? next_ni : 1;
}

static void ae_peer(RaftSim *sim, int l, int p) {
    int lb = l * NODE_STRIDE;
    int pb = p * NODE_STRIDE;
    sim->st[3] += 1;
    int64_t lt = sim->nodes[lb + 0];
    int64_t pt = sim->nodes[pb + 0];
    if (pt > lt) {
        step_down(sim, l, pt, -1);
        return;
    }
    if (pt < lt || sim->nodes[pb + 1] != 0) {
        step_down(sim, p, lt, l);
    } else {
        sim->nodes[pb + 3] = l;
    }
    reset_timer(sim, p);

    int64_t ni = sim->nodes[lb + 12 + p];
    if (ni < 1) {
        ni = 1;
    }
    int64_t prev_idx = ni - 1;
    int64_t prev_term = log_term(sim, l, prev_idx);
    int64_t p_prev_term = log_term(sim, p, prev_idx);
    if (p_prev_term != prev_term) {
        sim->st[4] += 1;
        sim->nodes[lb + 12 + p] = ae_backtrack(sim, p, ni, prev_idx, p_prev_term);
        return;
    }

    int64_t l_last = sim->nodes[lb + 5];
    int64_t end_idx = ni + APPEND_BATCH - 1;
    if (end_idx > l_last) {
        end_idx = l_last;
    }
    for (int64_t idx = ni; idx <= end_idx; idx++) {
        int64_t p_last = sim->nodes[pb + 5];
        if (idx <= p_last && log_term(sim, p, idx) != log_term(sim, l, idx)) {
            sim->st[6] += (p_last - idx + 1);
            sim->nodes[pb + 5] = idx - 1;
            p_last = idx - 1;
        }
        if (idx > p_last) {
            int l_off = (l * LOG_CAP + (int)idx) * LOG_STRIDE;
            int p_off = (p * LOG_CAP + (int)idx) * LOG_STRIDE;
            sim->logs[p_off + 0] = sim->logs[l_off + 0];
            sim->logs[p_off + 1] = sim->logs[l_off + 1];
            sim->logs[p_off + 2] = sim->logs[l_off + 2];
            sim->logs[p_off + 3] = sim->logs[l_off + 3];
            sim->nodes[pb + 5] = idx;
            sim->st[5] += 1;
        }
    }
    if (end_idx > sim->nodes[lb + 19 + p]) {
        sim->nodes[lb + 19 + p] = end_idx;
    }
    sim->nodes[lb + 12 + p] = end_idx + 1;
    int64_t lc = sim->nodes[lb + 6];
    int64_t pc = sim->nodes[pb + 6];
    if (lc > pc) {
        int64_t p_last = sim->nodes[pb + 5];
        sim->nodes[pb + 6] = (lc < p_last) ? lc : p_last;
    }
}

static void advance_commit(RaftSim *sim, int l) {
    int lb = l * NODE_STRIDE;
    int64_t lt = sim->nodes[lb + 0];
    int64_t l_last = sim->nodes[lb + 5];
    int64_t l_comm = sim->nodes[lb + 6];
    for (int64_t idx = l_last; idx > l_comm; idx--) {
        if (log_term(sim, l, idx) != lt) {
            continue;
        }
        int cnt = 0;
        for (int q = 0; q < N_NODES; q++) {
            if (sim->nodes[lb + 19 + q] >= idx) {
                cnt += 1;
            }
        }
        if (cnt >= QUORUM) {
            sim->nodes[lb + 6] = idx;
            break;
        }
    }
}

static void step_replicate(RaftSim *sim) {
    for (int l = 0; l < N_NODES; l++) {
        int lb = l * NODE_STRIDE;
        if (sim->nodes[lb + 1] != 2) {
            continue;
        }
        for (int p = 0; p < N_NODES; p++) {
            if (p != l && sim->nodes[lb + 1] == 2 && reachable(sim, l, p)) {
                ae_peer(sim, l, p);
            }
        }
        if (sim->nodes[lb + 1] == 2) {
            advance_commit(sim, l);
        }
    }
}

static void step_apply(RaftSim *sim) {
    for (int n = 0; n < N_NODES; n++) {
        int nb = n * NODE_STRIDE;
        int64_t comm = sim->nodes[nb + 6];
        int64_t app = sim->nodes[nb + 7];
        while (app < comm) {
            app += 1;
            int loff = (n * LOG_CAP + (int)app) * LOG_STRIDE;
            int64_t op = sim->logs[loff + 1];
            int64_t key = sim->logs[loff + 2];
            int64_t val = sim->logs[loff + 3];
            int kidx = n * KV_SIZE + (int)key;
            int64_t cur = sim->kv[kidx];
            int64_t nv = 0;
            if (op == 0) {
                nv = val;
            } else if (op == 1) {
                nv = (cur + val) & U32_MASK;
            } else if (op == 2) {
                nv = cur ^ ((val * 40503LL + app) & U32_MASK);
            } else {
                nv = 0;
            }
            sim->kv[kidx] = nv;
            sim->st[8] += 1;
        }
        sim->nodes[nb + 7] = app;
    }
}

static void kv_hash(const RaftSim *sim, int n, int64_t *hi_out, int64_t *lo_out) {
    int64_t hi = FNV_INIT_HI;
    int64_t lo = FNV_INIT_LO;
    for (int k = 0; k < KV_SIZE; k++) {
        fnv_u32(&hi, &lo, sim->kv[n * KV_SIZE + k]);
    }
    *hi_out = hi;
    *lo_out = lo;
}

static void run_round(int r, int64_t tot[13]) {
    RaftSim sim;
    memset(&sim, 0, sizeof(sim));
    sim.st[11] = (135792468LL + (int64_t)r * 2654435761LL) & LCG_MASK;
    for (int n = 0; n < N_NODES; n++) {
        int nb = n * NODE_STRIDE;
        sim.nodes[nb + 2] = -1;
        sim.nodes[nb + 3] = -1;
        sim.nodes[nb + 4] = 3 + ((n * 2 + r) % 5);
        for (int p = 0; p < N_NODES; p++) {
            sim.nodes[nb + 12 + p] = 1;
        }
    }

    for (int tick = 0; tick < TICKS_PER_ROUND; tick++) {
        inject_faults(&sim, tick);
        step_elections(&sim);
        propose_commands(&sim, tick);
        step_replicate(&sim);
        step_apply(&sim);
    }

    int64_t h0_hi = 0, h0_lo = 0;
    kv_hash(&sim, 0, &h0_hi, &h0_lo);
    int64_t c0 = sim.nodes[6];
    int conv = (sim.nodes[7] == c0) && (c0 > 0);
    for (int n = 1; n < N_NODES; n++) {
        int64_t hn_hi = 0, hn_lo = 0;
        kv_hash(&sim, n, &hn_hi, &hn_lo);
        int nb = n * NODE_STRIDE;
        if (hn_hi != h0_hi || hn_lo != h0_lo || sim.nodes[nb + 6] != c0 || sim.nodes[nb + 7] != c0) {
            conv = 0;
        }
    }
    sim.st[7] = c0;
    sim.st[10] = conv ? 1 : 0;

    for (int i = 0; i < 11; i++) {
        tot[i] += sim.st[i];
    }
    fnv_u32(&tot[11], &tot[12], h0_hi);
    fnv_u32(&tot[11], &tot[12], h0_lo);
    fnv_u32(&tot[11], &tot[12], c0);
    fnv_u32(&tot[11], &tot[12], sim.st[0]);
    fnv_u32(&tot[11], &tot[12], sim.st[4]);
    fnv_u32(&tot[11], &tot[12], sim.st[6]);
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t tot[13];
    memset(tot, 0, sizeof(tot));
    tot[11] = FNV_INIT_HI;
    tot[12] = FNV_INIT_LO;

    for (int r = 0; r < (int)scale; r++) {
        run_round(r, tot);
    }

    printf("raft_log_consensus scale=%lld nodes=%d quorum=%d ticks=%lld converged=%lld/%lld\n",
           (long long)scale, N_NODES, QUORUM, (long long)(scale * TICKS_PER_ROUND),
           (long long)tot[10], (long long)scale);
    printf("consensus elections=%lld leaders=%lld rv_rpcs=%lld ae_rpcs=%lld faults=%lld\n",
           (long long)tot[0], (long long)tot[1], (long long)tot[2], (long long)tot[3], (long long)tot[9]);
    printf("replication entries=%lld rejects=%lld truncated=%lld commits=%lld applies=%lld\n",
           (long long)tot[5], (long long)tot[4], (long long)tot[6], (long long)tot[7], (long long)tot[8]);
    printf("state_machine fnv64=%08llx%08llx\n",
           (unsigned long long)tot[11], (unsigned long long)tot[12]);
    return 0;
}
