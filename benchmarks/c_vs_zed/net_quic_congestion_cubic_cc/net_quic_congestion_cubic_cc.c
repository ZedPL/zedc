/*
 * QUIC RFC 9002 Loss Recovery + Smoothed RTT/PTO + RFC 9438 CUBIC + RFC 9406 HyStart++
 * Multi-Profile Discrete-Event Transport Benchmark (C99 reference).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MSS = 1200,
    INIT_CWND = 12000,
    MIN_CWND = 2400,
    MAX_CWND = 2400000,
    GRANULARITY_US = 1000,
    INIT_RTT_US = 333000,
    MAX_ACK_DELAY_US = 25000,
    PKT_THRESHOLD = 3,
    HYSTART_MIN_SAMPLES = 4,
    HYSTART_MIN_ETA_US = 4000,
    HYSTART_MAX_ETA_US = 16000,
    HYSTART_CSS_ROUNDS = 2,
    HYSTART_CSS_GROWTH_DIV = 4,
    NUM_SPACES = 3,
    SP_INIT = 0,
    SP_HS = 1,
    SP_APP = 2,
    RING_SIZE = 512,
    RING_MASK = 511,
    ACK_POOL_SIZE = 512,
    ACK_POOL_MASK = 511,
    HEAP_CAP = 2048,
    FLOWS_PER_SCALE = 4,

    EV_PKT_ARRIVE = 1,
    EV_ACK_ARRIVE = 2,
    EV_TIMER = 3,
    EV_PACE_WAKE = 4,

    S_NOW = 0,
    S_RNG = 1,
    S_HEAP_SZ = 2,
    S_EV_SEQ = 3,
    S_TIMER_GEN = 4,
    S_PACE_GEN = 5,
    S_IN_FLIGHT = 6,
    S_DELIVERED_BYTES = 7,
    S_DELIVERED_PKTS = 8,
    S_SENT_PKTS = 9,
    S_LOST_PKTS = 10,
    S_PKT_LOSSES = 11,
    S_TIME_LOSSES = 12,
    S_Q_DROPS = 13,
    S_RAND_DROPS = 14,
    S_ECN_MARKS = 15,
    S_PTOS = 16,
    S_PTO_COUNT = 17,
    S_PERSIST_CONG = 18,
    S_ACKS_RX = 19,
    S_REORDERED = 20,
    S_HAS_RTT = 21,
    S_RECOV_START = 22,
    S_LAST_ACK_ELIC_US = 23,
    S_LINK_FREE_US = 24,
    S_GE_BAD = 25,
    S_HYSTART_MODE = 26,
    S_HYSTART_END_PN = 27,
    S_HYSTART_SAMPLES = 28,
    S_HYSTART_CSS_ROUNDS = 29,
    S_HYSTART_EXITS = 30,
    S_ACK_POOL_NEXT = 31,
    S_ECN_CE_SEEN = 32,
    S_ECN_CE_ACKED = 33,
    S_HS_STAGE = 34,
    S_NEXT_PACE_US = 35,
    S_TARGET_PKTS = 36,
    S_PROF_BASE_RTT = 37,
    S_PROF_JITTER = 38,
    S_PROF_BW = 39,
    S_PROF_QLIM = 40,
    S_PROF_LGOOD = 41,
    S_PROF_LBAD = 42,
    S_PROF_PGB = 43,
    S_PROF_PBG = 44,
    S_PROF_REORD = 45,
    S_PROF_BPER = 46,
    S_PROF_BDUR = 47,

    SP_BASE = 48,
    SP_STRIDE = 8,
    SENT_BASE = 72,
    SENT_STRIDE = 5,
    ACK_BASE = 7752,
    ACK_STRIDE = 5,
    HEAP_BASE = 10312,
    HEAP_STRIDE = 5,
    MEM_LEN = 20552,

    F_CWND = 0,
    F_SSTHRESH = 1,
    F_W_MAX = 2,
    F_W_LAST_MAX = 3,
    F_K = 4,
    F_EPOCH_START = 5,
    F_W_EST = 6,
    F_SRTT = 7,
    F_RTTVAR = 8,
    F_MIN_RTT = 9,
    F_LATEST_RTT = 10,
    F_CURR_ROUND_MIN_RTT = 11,
    F_LAST_ROUND_MIN_RTT = 12,
    F_CSS_BASELINE_MIN_RTT = 13,
    F_ACKED_BYTES_ACC = 14,
    FL_LEN = 16
};

static const uint64_t M32 = 4294967295ULL;
static const uint32_t FNV_INIT_HI = 3421674724U;
static const uint32_t FNV_INIT_LO = 2216829733U;
static const double CUBIC_C = 0.4;
static const double CUBIC_BETA = 0.7;
static const double CUBIC_ALPHA = 0.5294117647058824;

typedef struct {
    int64_t delivered_bytes;
    int64_t delivered_pkts;
    int64_t sent_pkts;
    int64_t lost_pkts;
    int64_t pkt_losses;
    int64_t time_losses;
    int64_t q_drops;
    int64_t rand_drops;
    int64_t ecn_marks;
    int64_t ptos;
    int64_t persist_cong;
    int64_t hystart_exits;
    int64_t acks_rx;
    int64_t reordered;
    int64_t events;
    int64_t cwnd;
    int64_t srtt_us;
    int64_t rttvar_us;
    int64_t min_rtt_us;
    int64_t ok;
} FlowRes;

static inline int64_t min_i64(int64_t a, int64_t b) { return a < b ? a : b; }
static inline int64_t max_i64(int64_t a, int64_t b) { return a > b ? a : b; }
static inline double min_f64(double a, double b) { return a < b ? a : b; }
static inline double max_f64(double a, double b) { return a > b ? a : b; }

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static double cbrt_det(double x) {
    if (x <= 0.0) return 0.0;
    double m = x;
    double s = 1.0;
    while (m >= 1.0 || m < 0.125) {
        if (m >= 1.0) {
            m *= 0.125;
            s *= 2.0;
        } else {
            m *= 8.0;
            s *= 0.5;
        }
    }
    double y = 0.5 + 0.5 * m;
    for (int i = 0; i < 8; i++) {
        y = (2.0 * y + m / (y * y)) / 3.0;
    }
    return y * s;
}

static inline int64_t xorshift32(int64_t s0) {
    uint64_t x = (uint64_t)s0 & M32;
    x = (x ^ ((x << 13) & M32)) & M32;
    x = (x ^ (x >> 17)) & M32;
    x = (x ^ ((x << 5) & M32)) & M32;
    return (int64_t)x;
}

static void fnv_mix_u32(uint32_t *hi, uint32_t *lo, int64_t v) {
    uint64_t u = (uint64_t)v & M32;
    uint64_t h = *hi;
    uint64_t l = *lo;
    for (int k = 0; k < 4; k++) {
        uint64_t b = (u >> (k * 8)) & 255ULL;
        l ^= b;
        uint64_t lo_mul = l * 435ULL;
        uint64_t hi_mul = (h * 435ULL + (lo_mul >> 32) + ((l << 8) & M32)) & M32;
        l = lo_mul & M32;
        h = hi_mul;
    }
    *hi = (uint32_t)h;
    *lo = (uint32_t)l;
}

static inline int sp_off(int sp) { return SP_BASE + sp * SP_STRIDE; }
static inline int sent_off(int sp, int64_t pn) {
    return SENT_BASE + (sp * RING_SIZE + (int)(pn & RING_MASK)) * SENT_STRIDE;
}
static inline int ack_off(int slot) { return ACK_BASE + (slot & ACK_POOL_MASK) * ACK_STRIDE; }
static inline int heap_off(int idx) { return HEAP_BASE + idx * HEAP_STRIDE; }

static inline int heap_less(const int64_t *mem, int a, int b) {
    int oa = heap_off(a);
    int ob = heap_off(b);
    if (mem[oa] != mem[ob]) return mem[oa] < mem[ob];
    return mem[oa + 1] < mem[ob + 1];
}

static void heap_swap(int64_t *mem, int a, int b) {
    int oa = heap_off(a);
    int ob = heap_off(b);
    for (int k = 0; k < HEAP_STRIDE; k++) {
        int64_t tmp = mem[oa + k];
        mem[oa + k] = mem[ob + k];
        mem[ob + k] = tmp;
    }
}

static void heap_push(int64_t *mem, int64_t ts, int64_t kind, int64_t sp, int64_t arg) {
    int sz = (int)mem[S_HEAP_SZ];
    if (sz >= HEAP_CAP) return;
    int64_t seq = mem[S_EV_SEQ];
    mem[S_EV_SEQ] = seq + 1;
    int o = heap_off(sz);
    mem[o] = ts;
    mem[o + 1] = seq;
    mem[o + 2] = kind;
    mem[o + 3] = sp;
    mem[o + 4] = arg;
    mem[S_HEAP_SZ] = sz + 1;
    int idx = sz;
    while (idx > 0) {
        int p = (idx - 1) >> 1;
        if (heap_less(mem, idx, p)) {
            heap_swap(mem, idx, p);
            idx = p;
        } else {
            break;
        }
    }
}

static void heap_pop(int64_t *mem, int64_t *ts, int64_t *kind, int64_t *sp, int64_t *arg) {
    int o0 = heap_off(0);
    *ts = mem[o0];
    *kind = mem[o0 + 2];
    *sp = mem[o0 + 3];
    *arg = mem[o0 + 4];
    int sz = (int)mem[S_HEAP_SZ] - 1;
    mem[S_HEAP_SZ] = sz;
    if (sz > 0) {
        int ol = heap_off(sz);
        for (int k = 0; k < HEAP_STRIDE; k++) mem[o0 + k] = mem[ol + k];
        int idx = 0;
        while (1) {
            int l = idx * 2 + 1;
            int r = l + 1;
            int sm = idx;
            if (l < sz && heap_less(mem, l, sm)) sm = l;
            if (r < sz && heap_less(mem, r, sm)) sm = r;
            if (sm != idx) {
                heap_swap(mem, idx, sm);
                idx = sm;
            } else {
                break;
            }
        }
    }
}

static int64_t pto_base_us(const double *fl) {
    int64_t srtt = round_i64(fl[F_SRTT]);
    int64_t rv4 = round_i64(4.0 * fl[F_RTTVAR]);
    return srtt + max_i64(rv4, GRANULARITY_US) + MAX_ACK_DELAY_US;
}

static void arm_loss_or_pto_timer(int64_t *mem, const double *fl) {
    int64_t earliest_loss = -1;
    for (int sp = 0; sp < NUM_SPACES; sp++) {
        int64_t lt = mem[sp_off(sp) + 2];
        if (lt >= 0 && (earliest_loss < 0 || lt < earliest_loss)) {
            earliest_loss = lt;
        }
    }
    int64_t target_us = -1;
    if (earliest_loss >= 0) {
        target_us = earliest_loss;
    } else if (mem[S_IN_FLIGHT] > 0) {
        int64_t base = pto_base_us(fl);
        int64_t shift = min_i64(mem[S_PTO_COUNT], 6);
        int64_t pto = base << shift;
        target_us = mem[S_LAST_ACK_ELIC_US] + pto;
    }
    if (target_us >= 0) {
        int64_t gen = mem[S_TIMER_GEN] + 1;
        mem[S_TIMER_GEN] = gen;
        heap_push(mem, max_i64(target_us, mem[S_NOW] + 1), EV_TIMER, 0, gen);
    }
}

static void on_congestion_event(int64_t *mem, double *fl, int64_t sent_time_us) {
    if (mem[S_RECOV_START] >= 0 && sent_time_us <= mem[S_RECOV_START]) {
        return;
    }
    mem[S_RECOV_START] = mem[S_NOW];
    double w_cur = fl[F_CWND] / (double)MSS;
    if (w_cur < fl[F_W_LAST_MAX]) {
        fl[F_W_LAST_MAX] = w_cur;
        fl[F_W_MAX] = w_cur * (1.0 + CUBIC_BETA) * 0.5;
    } else {
        fl[F_W_LAST_MAX] = w_cur;
        fl[F_W_MAX] = w_cur;
    }
    double new_cwnd = max_f64((double)MIN_CWND, fl[F_CWND] * CUBIC_BETA);
    fl[F_CWND] = new_cwnd;
    fl[F_SSTHRESH] = new_cwnd;
    fl[F_EPOCH_START] = -1.0;
    fl[F_W_EST] = new_cwnd / (double)MSS;
    fl[F_K] = cbrt_det(fl[F_W_MAX] * (1.0 - CUBIC_BETA) / CUBIC_C);
    mem[S_HYSTART_MODE] = 2;
    mem[S_HYSTART_CSS_ROUNDS] = 0;
}

static void update_rtt(int64_t *mem, double *fl, int64_t latest_us, int64_t ack_delay_us) {
    double latest = (double)max_i64(latest_us, 1);
    fl[F_LATEST_RTT] = latest;
    if (mem[S_HAS_RTT] == 0) {
        mem[S_HAS_RTT] = 1;
        fl[F_MIN_RTT] = latest;
        fl[F_SRTT] = latest;
        fl[F_RTTVAR] = latest * 0.5;
    } else {
        if (latest < fl[F_MIN_RTT]) fl[F_MIN_RTT] = latest;
        double adj = latest;
        double capped_delay = (double)min_i64(ack_delay_us, MAX_ACK_DELAY_US);
        if (latest >= fl[F_MIN_RTT] + capped_delay) {
            adj = latest - capped_delay;
        }
        double diff = fl[F_SRTT] - adj;
        if (diff < 0.0) diff = -diff;
        fl[F_RTTVAR] = 0.75 * fl[F_RTTVAR] + 0.25 * diff;
        fl[F_SRTT] = 0.875 * fl[F_SRTT] + 0.125 * adj;
    }
    if (mem[S_HYSTART_MODE] < 2) {
        if (latest < fl[F_CURR_ROUND_MIN_RTT]) {
            fl[F_CURR_ROUND_MIN_RTT] = latest;
        }
        mem[S_HYSTART_SAMPLES] += 1;
        if (mem[S_HYSTART_MODE] == 0 && mem[S_HYSTART_SAMPLES] >= HYSTART_MIN_SAMPLES &&
            fl[F_LAST_ROUND_MIN_RTT] < 1.0e17) {
            double eta = min_f64((double)HYSTART_MAX_ETA_US,
                                 max_f64((double)HYSTART_MIN_ETA_US, fl[F_LAST_ROUND_MIN_RTT] * 0.125));
            if (fl[F_CURR_ROUND_MIN_RTT] >= fl[F_LAST_ROUND_MIN_RTT] + eta) {
                mem[S_HYSTART_MODE] = 1;
                mem[S_HYSTART_CSS_ROUNDS] = 0;
                fl[F_CSS_BASELINE_MIN_RTT] = fl[F_CURR_ROUND_MIN_RTT];
            }
        } else if (mem[S_HYSTART_MODE] == 1 && fl[F_CURR_ROUND_MIN_RTT] < fl[F_CSS_BASELINE_MIN_RTT]) {
            mem[S_HYSTART_MODE] = 0;
            mem[S_HYSTART_CSS_ROUNDS] = 0;
        }
    }
}

static void on_packet_acked_cc(int64_t *mem, double *fl, int64_t bytes, int64_t sent_us, int64_t acked_pn) {
    if (mem[S_RECOV_START] >= 0 && sent_us <= mem[S_RECOV_START]) {
        return;
    }
    if (fl[F_CWND] < fl[F_SSTHRESH]) {
        if (mem[S_HYSTART_MODE] == 1) {
            fl[F_CWND] = min_f64((double)MAX_CWND, fl[F_CWND] + (double)bytes / (double)HYSTART_CSS_GROWTH_DIV);
        } else {
            fl[F_CWND] = min_f64((double)MAX_CWND, fl[F_CWND] + (double)bytes);
        }
        if (acked_pn >= mem[S_HYSTART_END_PN]) {
            fl[F_LAST_ROUND_MIN_RTT] = fl[F_CURR_ROUND_MIN_RTT];
            fl[F_CURR_ROUND_MIN_RTT] = 1.0e18;
            mem[S_HYSTART_SAMPLES] = 0;
            mem[S_HYSTART_END_PN] = mem[sp_off(SP_APP)];
            if (mem[S_HYSTART_MODE] == 1) {
                mem[S_HYSTART_CSS_ROUNDS] += 1;
                if (mem[S_HYSTART_CSS_ROUNDS] >= HYSTART_CSS_ROUNDS) {
                    mem[S_HYSTART_MODE] = 2;
                    mem[S_HYSTART_EXITS] += 1;
                    fl[F_SSTHRESH] = fl[F_CWND];
                    fl[F_W_MAX] = fl[F_CWND] / (double)MSS;
                    fl[F_W_LAST_MAX] = fl[F_W_MAX];
                    fl[F_EPOCH_START] = -1.0;
                }
            }
        }
        return;
    }
    if (fl[F_EPOCH_START] < 0.0) {
        fl[F_EPOCH_START] = (double)mem[S_NOW];
        double w_cur = fl[F_CWND] / (double)MSS;
        if (w_cur < fl[F_W_MAX]) {
            fl[F_K] = cbrt_det((fl[F_W_MAX] - w_cur) / CUBIC_C);
        } else {
            fl[F_K] = 0.0;
            fl[F_W_MAX] = w_cur;
        }
        fl[F_W_EST] = w_cur;
    }
    double t_sec = ((double)mem[S_NOW] - fl[F_EPOCH_START]) * 1.0e-6;
    double rtt_sec = max_f64(fl[F_MIN_RTT], (double)GRANULARITY_US) * 1.0e-6;
    double dt = (t_sec + rtt_sec) - fl[F_K];
    double w_cubic = CUBIC_C * dt * dt * dt + fl[F_W_MAX];
    double w_est = fl[F_W_MAX] * CUBIC_BETA + CUBIC_ALPHA * (t_sec / rtt_sec);
    if (w_est > fl[F_W_EST]) fl[F_W_EST] = w_est;
    double target = max_f64(w_cubic, fl[F_W_EST]);
    double w_cur = fl[F_CWND] / (double)MSS;
    double inc_pkts = target > w_cur ? (target - w_cur) / w_cur : 0.01 / w_cur;
    double add_bytes = inc_pkts * (double)bytes;
    fl[F_CWND] = min_f64((double)MAX_CWND, fl[F_CWND] + max_f64(add_bytes, 1.0));
}

static void detect_lost_packets(int64_t *mem, double *fl, int sp) {
    int so = sp_off(sp);
    int64_t largest_acked = mem[so + 1];
    if (largest_acked < 0) return;
    double max_rtt = max_f64(fl[F_LATEST_RTT], fl[F_SRTT]);
    int64_t loss_delay = max_i64(round_i64(1.125 * max_rtt), GRANULARITY_US);
    int64_t lost_send_time = mem[S_NOW] - loss_delay;
    int64_t earliest_loss_time = -1;
    int64_t largest_lost_sent = -1;
    int64_t first_lost_sent = -1;
    int64_t last_lost_sent = -1;
    int64_t lost_cnt = 0;

    int64_t next_pn = mem[so];
    int64_t start_pn = max_i64(0, next_pn - RING_SIZE);
    for (int64_t pn = start_pn; pn < largest_acked; pn++) {
        int po = sent_off(sp, pn);
        if (mem[po] != pn) continue;
        int64_t sent_us = mem[po + 1];
        int64_t bytes = mem[po + 2];
        int64_t flags = mem[po + 3];
        int by_pkt = (pn + PKT_THRESHOLD <= largest_acked);
        int by_time = (sent_us <= lost_send_time);
        if (by_pkt || by_time) {
            mem[po] = -1;
            if ((flags & 2) != 0) {
                mem[S_IN_FLIGHT] = max_i64(0, mem[S_IN_FLIGHT] - bytes);
            }
            if ((flags & 1) != 0) {
                mem[so + 7] = max_i64(0, mem[so + 7] - 1);
            }
            mem[S_LOST_PKTS] += 1;
            if (by_time) {
                mem[S_TIME_LOSSES] += 1;
            } else {
                mem[S_PKT_LOSSES] += 1;
            }
            lost_cnt += 1;
            if (sent_us > largest_lost_sent) largest_lost_sent = sent_us;
            if (first_lost_sent < 0 || sent_us < first_lost_sent) first_lost_sent = sent_us;
            if (sent_us > last_lost_sent) last_lost_sent = sent_us;
        } else {
            int64_t lt = sent_us + loss_delay;
            if (earliest_loss_time < 0 || lt < earliest_loss_time) {
                earliest_loss_time = lt;
            }
        }
    }
    mem[so + 2] = earliest_loss_time;
    if (lost_cnt > 0) {
        on_congestion_event(mem, fl, largest_lost_sent);
        if (mem[S_HAS_RTT] == 1 && first_lost_sent >= 0 && last_lost_sent > first_lost_sent) {
            int64_t pc_dur = 3 * pto_base_us(fl);
            if (last_lost_sent - first_lost_sent >= pc_dur) {
                fl[F_CWND] = (double)MIN_CWND;
                fl[F_SSTHRESH] = (double)MIN_CWND;
                mem[S_RECOV_START] = -1;
                mem[S_PERSIST_CONG] += 1;
                fl[F_EPOCH_START] = -1.0;
            }
        }
    }
}

static void transmit_packet(int64_t *mem, const double *fl, int sp, int is_pto) {
    int so = sp_off(sp);
    int64_t pn = mem[so];
    mem[so] = pn + 1;
    int64_t bytes = MSS;
    int po = sent_off(sp, pn);
    if (mem[po] >= 0) {
        int64_t old_bytes = mem[po + 2];
        int64_t old_flags = mem[po + 3];
        if ((old_flags & 2) != 0) mem[S_IN_FLIGHT] = max_i64(0, mem[S_IN_FLIGHT] - old_bytes);
        if ((old_flags & 1) != 0) mem[so + 7] = max_i64(0, mem[so + 7] - 1);
    }
    int64_t now = mem[S_NOW];
    mem[po] = pn;
    mem[po + 1] = now;
    mem[po + 2] = bytes;
    mem[po + 3] = 3 | (is_pto ? 4 : 0);
    mem[po + 4] = 0;

    mem[S_IN_FLIGHT] += bytes;
    mem[so + 7] += 1;
    mem[so + 3] = now;
    mem[S_LAST_ACK_ELIC_US] = now;
    mem[S_SENT_PKTS] += 1;

    int64_t bw_mbps = mem[S_PROF_BW];
    int64_t ser_us = max_i64(1, (bytes * 8) / bw_mbps);
    int64_t q_start = max_i64(now, mem[S_LINK_FREE_US]);
    int64_t q_delay_us = q_start - now;
    int64_t max_q_us = mem[S_PROF_QLIM] * ser_us;

    int64_t bper = mem[S_PROF_BPER];
    int64_t bdur = mem[S_PROF_BDUR];
    int in_blackout = (bper > 0 && ((now % bper) >= (bper - bdur)));

    if (q_delay_us + ser_us > max_q_us) {
        mem[S_Q_DROPS] += 1;
        return;
    }
    mem[S_LINK_FREE_US] = q_start + ser_us;

    int64_t r1 = xorshift32(mem[S_RNG]);
    int64_t r2 = xorshift32(r1);
    int64_t r3 = xorshift32(r2);
    int64_t r4 = xorshift32(r3);
    mem[S_RNG] = r4;

    int64_t ge = mem[S_GE_BAD];
    int64_t trans_ppm = ge == 0 ? mem[S_PROF_PGB] : mem[S_PROF_PBG];
    if ((r1 % 1000000) < trans_ppm) {
        ge = 1 - ge;
        mem[S_GE_BAD] = ge;
    }
    int64_t loss_ppm = ge == 0 ? mem[S_PROF_LGOOD] : mem[S_PROF_LBAD];
    if (in_blackout || (r2 % 1000000) < loss_ppm) {
        mem[S_RAND_DROPS] += 1;
        return;
    }

    int ecn = 0;
    if ((q_delay_us * 100) >= (max_q_us * 85)) {
        ecn = 1;
    }

    int64_t one_way = mem[S_PROF_BASE_RTT] / 2;
    int64_t jit = (r3 % (mem[S_PROF_JITTER] + 1));
    int64_t reord_add = 0;
    if ((r4 % 1000000) < mem[S_PROF_REORD]) {
        reord_add = (2 + (r4 % 4)) * ser_us + jit;
    }
    int64_t arrive_us = q_start + ser_us + one_way + jit + reord_add;
    int64_t arg = (pn << 1) | (int64_t)ecn;
    heap_push(mem, arrive_us, EV_PKT_ARRIVE, sp, arg);

    double pace_gain = fl[F_CWND] < fl[F_SSTHRESH] ? 2.0 : 1.25;
    double srtt_use = max_f64(fl[F_SRTT], (double)GRANULARITY_US);
    double interval = ((double)bytes * srtt_use) / max_f64(pace_gain * fl[F_CWND], (double)MSS);
    mem[S_NEXT_PACE_US] = now + max_i64(1, round_i64(interval));
}

static void pump_sender(int64_t *mem, const double *fl) {
    int sp = (int)mem[S_HS_STAGE];
    int burst = 0;
    while (mem[S_DELIVERED_PKTS] < mem[S_TARGET_PKTS] &&
           mem[S_IN_FLIGHT] + MSS <= round_i64(fl[F_CWND]) && burst < 4) {
        if (mem[S_NOW] < mem[S_NEXT_PACE_US]) {
            int64_t gen = mem[S_PACE_GEN] + 1;
            mem[S_PACE_GEN] = gen;
            heap_push(mem, mem[S_NEXT_PACE_US], EV_PACE_WAKE, 0, gen);
            break;
        }
        transmit_packet(mem, fl, sp, 0);
        burst += 1;
        if (sp == SP_INIT && mem[sp_off(SP_INIT)] >= 4) {
            sp = SP_HS;
            mem[S_HS_STAGE] = sp;
        } else if (sp == SP_HS && mem[sp_off(SP_HS)] >= 8) {
            sp = SP_APP;
            mem[S_HS_STAGE] = sp;
        }
    }
    arm_loss_or_pto_timer(mem, fl);
}

static void handle_pkt_arrive(int64_t *mem, int sp, int64_t arg) {
    int64_t pn = arg >> 1;
    int64_t ecn = arg & 1;
    int so = sp_off(sp);
    int64_t now = mem[S_NOW];
    int po_cur = sent_off(sp, pn);
    if (mem[po_cur] == pn) {
        mem[po_cur + 4] = 1;
    }
    if (ecn != 0) {
        mem[S_ECN_CE_SEEN] += 1;
    }
    int64_t prev_largest = mem[so + 4];
    int reord = (prev_largest >= 0 && pn < prev_largest);
    if (reord) {
        mem[S_REORDERED] += 1;
    }
    if (pn > prev_largest) {
        mem[so + 4] = pn;
    }
    int64_t unacked = mem[so + 5] + 1;
    mem[so + 5] = unacked;
    if (mem[so + 6] < 0) mem[so + 6] = now;

    if (unacked >= 2 || reord || sp != SP_APP || (now - mem[so + 6]) >= MAX_ACK_DELAY_US) {
        int slot = (int)(mem[S_ACK_POOL_NEXT] & ACK_POOL_MASK);
        mem[S_ACK_POOL_NEXT] += 1;
        int ao = ack_off(slot);
        int64_t la = mem[so + 4];
        int64_t ack_delay = min_i64(MAX_ACK_DELAY_US, max_i64(0, now - mem[so + 6]));
        int64_t bmap = 0;
        for (int64_t d = 0; d < 24; d++) {
            int64_t cand = la - d;
            if (cand >= 0) {
                int po = sent_off(sp, cand);
                if (mem[po] == cand && mem[po + 4] == 1) {
                    bmap |= (1LL << d);
                }
            }
        }
        mem[ao] = la;
        mem[ao + 1] = ack_delay;
        mem[ao + 2] = mem[S_ECN_CE_SEEN];
        mem[ao + 3] = bmap;
        mem[ao + 4] = max_i64(0, la - 23);
        mem[so + 5] = 0;
        mem[so + 6] = -1;

        int64_t r = xorshift32(mem[S_RNG]);
        mem[S_RNG] = r;
        int64_t back_us = mem[S_PROF_BASE_RTT] / 2 + (r % (mem[S_PROF_JITTER] / 2 + 1));
        heap_push(mem, now + max_i64(1, back_us), EV_ACK_ARRIVE, sp, slot);
    }
}

static void handle_ack_arrive(int64_t *mem, double *fl, int sp, int64_t slot) {
    int ao = ack_off((int)slot);
    int64_t la = mem[ao];
    int64_t ack_delay = mem[ao + 1];
    int64_t ecn_ce = mem[ao + 2];
    int64_t bmap = mem[ao + 3];
    int so = sp_off(sp);
    mem[S_ACKS_RX] += 1;

    int64_t prev_la = mem[so + 1];
    int newly_acked_la = 0;
    int64_t la_sent_us = -1;
    int64_t newly_acked_cnt = 0;

    if (la > prev_la) {
        mem[so + 1] = la;
    }

    for (int64_t d = 23; d >= 0; d--) {
        if (((bmap >> d) & 1LL) == 0) continue;
        int64_t pn = la - d;
        if (pn < 0) continue;
        int po = sent_off(sp, pn);
        if (mem[po] != pn) continue;
        int64_t sent_us = mem[po + 1];
        int64_t bytes = mem[po + 2];
        int64_t flags = mem[po + 3];
        mem[po] = -1;
        if ((flags & 2) != 0) {
            mem[S_IN_FLIGHT] = max_i64(0, mem[S_IN_FLIGHT] - bytes);
        }
        if ((flags & 1) != 0) {
            mem[so + 7] = max_i64(0, mem[so + 7] - 1);
        }
        mem[S_DELIVERED_BYTES] += bytes;
        mem[S_DELIVERED_PKTS] += 1;
        newly_acked_cnt += 1;
        if (pn == la) {
            newly_acked_la = 1;
            la_sent_us = sent_us;
        }
        on_packet_acked_cc(mem, fl, bytes, sent_us, pn);
    }

    if (newly_acked_la && la_sent_us >= 0) {
        update_rtt(mem, fl, mem[S_NOW] - la_sent_us, ack_delay);
    }
    if (ecn_ce > mem[S_ECN_CE_ACKED]) {
        mem[S_ECN_MARKS] += (ecn_ce - mem[S_ECN_CE_ACKED]);
        mem[S_ECN_CE_ACKED] = ecn_ce;
        on_congestion_event(mem, fl, la_sent_us >= 0 ? la_sent_us : mem[S_NOW]);
    }
    if (newly_acked_cnt > 0) {
        mem[S_PTO_COUNT] = 0;
        detect_lost_packets(mem, fl, sp);
    }
    pump_sender(mem, fl);
}

static void handle_timer(int64_t *mem, double *fl, int64_t gen) {
    if (gen != mem[S_TIMER_GEN]) return;
    int fired_loss = 0;
    for (int sp = 0; sp < NUM_SPACES; sp++) {
        int64_t lt = mem[sp_off(sp) + 2];
        if (lt >= 0 && lt <= mem[S_NOW]) {
            detect_lost_packets(mem, fl, sp);
            fired_loss = 1;
        }
    }
    if (!fired_loss && mem[S_IN_FLIGHT] > 0) {
        mem[S_PTOS] += 1;
        mem[S_PTO_COUNT] += 1;
        int sp = (int)mem[S_HS_STAGE];
        transmit_packet(mem, fl, sp, 1);
    }
    pump_sender(mem, fl);
}

static FlowRes run_flow(int flow_id) {
    int64_t mem[MEM_LEN];
    double fl[FL_LEN];
    memset(mem, 0, sizeof(mem));
    for (int sp = 0; sp < NUM_SPACES; sp++) {
        int so = sp_off(sp);
        mem[so + 1] = -1;
        mem[so + 2] = -1;
        mem[so + 3] = -1;
        mem[so + 4] = -1;
        mem[so + 6] = -1;
        for (int s = 0; s < RING_SIZE; s++) {
            mem[sent_off(sp, s)] = -1;
        }
    }
    int prof = flow_id & 3;
    uint64_t seed = (2463534242ULL ^ ((uint64_t)(flow_id + 1) * 2654435761ULL)) & M32;
    if (seed == 0) seed = 1;
    mem[S_RNG] = (int64_t)seed;
    mem[S_RECOV_START] = -1;
    mem[S_HYSTART_END_PN] = 10;

    if (prof == 0) {
        mem[S_PROF_BASE_RTT] = 4000;
        mem[S_PROF_JITTER] = 600;
        mem[S_PROF_BW] = 400;
        mem[S_PROF_QLIM] = 48;
        mem[S_PROF_LGOOD] = 1500;
        mem[S_PROF_LBAD] = 45000;
        mem[S_PROF_PGB] = 4000;
        mem[S_PROF_PBG] = 200000;
        mem[S_PROF_REORD] = 25000;
        mem[S_PROF_BPER] = 0;
        mem[S_PROF_BDUR] = 0;
        mem[S_TARGET_PKTS] = 2200;
    } else if (prof == 1) {
        mem[S_PROF_BASE_RTT] = 24000;
        mem[S_PROF_JITTER] = 1500;
        mem[S_PROF_BW] = 16;
        mem[S_PROF_QLIM] = 32;
        mem[S_PROF_LGOOD] = 100;
        mem[S_PROF_LBAD] = 12000;
        mem[S_PROF_PGB] = 400;
        mem[S_PROF_PBG] = 300000;
        mem[S_PROF_REORD] = 5000;
        mem[S_PROF_BPER] = 0;
        mem[S_PROF_BDUR] = 0;
        mem[S_TARGET_PKTS] = 2000;
    } else if (prof == 2) {
        mem[S_PROF_BASE_RTT] = 36000;
        mem[S_PROF_JITTER] = 8000;
        mem[S_PROF_BW] = 50;
        mem[S_PROF_QLIM] = 64;
        mem[S_PROF_LGOOD] = 3500;
        mem[S_PROF_LBAD] = 85000;
        mem[S_PROF_PGB] = 7000;
        mem[S_PROF_PBG] = 160000;
        mem[S_PROF_REORD] = 75000;
        mem[S_PROF_BPER] = 950000;
        mem[S_PROF_BDUR] = 340000;
        mem[S_TARGET_PKTS] = 1800;
    } else {
        mem[S_PROF_BASE_RTT] = 136000;
        mem[S_PROF_JITTER] = 4000;
        mem[S_PROF_BW] = 150;
        mem[S_PROF_QLIM] = 44;
        mem[S_PROF_LGOOD] = 1200;
        mem[S_PROF_LBAD] = 35000;
        mem[S_PROF_PGB] = 3500;
        mem[S_PROF_PBG] = 220000;
        mem[S_PROF_REORD] = 10000;
        mem[S_PROF_BPER] = 0;
        mem[S_PROF_BDUR] = 0;
        mem[S_TARGET_PKTS] = 2000;
    }

    fl[F_CWND] = (double)INIT_CWND;
    fl[F_SSTHRESH] = 1.0e18;
    fl[F_W_MAX] = 10.0;
    fl[F_W_LAST_MAX] = 10.0;
    fl[F_K] = 0.0;
    fl[F_EPOCH_START] = -1.0;
    fl[F_W_EST] = 10.0;
    fl[F_SRTT] = (double)INIT_RTT_US;
    fl[F_RTTVAR] = (double)INIT_RTT_US * 0.5;
    fl[F_MIN_RTT] = 1.0e18;
    fl[F_LATEST_RTT] = (double)INIT_RTT_US;
    fl[F_CURR_ROUND_MIN_RTT] = 1.0e18;
    fl[F_LAST_ROUND_MIN_RTT] = 1.0e18;
    fl[F_CSS_BASELINE_MIN_RTT] = 1.0e18;
    fl[F_ACKED_BYTES_ACC] = 0.0;
    fl[15] = 0.0;

    pump_sender(mem, fl);
    int64_t evp = 0;
    int64_t max_ev = mem[S_TARGET_PKTS] * 18;
    while (mem[S_HEAP_SZ] > 0 && mem[S_DELIVERED_PKTS] < mem[S_TARGET_PKTS] && evp < max_ev) {
        int64_t ts = 0, kind = 0, sp = 0, arg = 0;
        heap_pop(mem, &ts, &kind, &sp, &arg);
        mem[S_NOW] = ts;
        if (kind == EV_PKT_ARRIVE) {
            handle_pkt_arrive(mem, (int)sp, arg);
        } else if (kind == EV_ACK_ARRIVE) {
            handle_ack_arrive(mem, fl, (int)sp, arg);
        } else if (kind == EV_TIMER) {
            handle_timer(mem, fl, arg);
        } else if (kind == EV_PACE_WAKE) {
            if (arg == mem[S_PACE_GEN]) {
                pump_sender(mem, fl);
            }
        }
        evp += 1;
    }

    FlowRes r;
    r.delivered_bytes = mem[S_DELIVERED_BYTES];
    r.delivered_pkts = mem[S_DELIVERED_PKTS];
    r.sent_pkts = mem[S_SENT_PKTS];
    r.lost_pkts = mem[S_LOST_PKTS];
    r.pkt_losses = mem[S_PKT_LOSSES];
    r.time_losses = mem[S_TIME_LOSSES];
    r.q_drops = mem[S_Q_DROPS];
    r.rand_drops = mem[S_RAND_DROPS];
    r.ecn_marks = mem[S_ECN_MARKS];
    r.ptos = mem[S_PTOS];
    r.persist_cong = mem[S_PERSIST_CONG];
    r.hystart_exits = mem[S_HYSTART_EXITS];
    r.acks_rx = mem[S_ACKS_RX];
    r.reordered = mem[S_REORDERED];
    r.events = evp;
    r.cwnd = round_i64(fl[F_CWND]);
    r.srtt_us = round_i64(fl[F_SRTT]);
    r.rttvar_us = round_i64(fl[F_RTTVAR]);
    r.min_rtt_us = mem[S_HAS_RTT] == 1 ? round_i64(fl[F_MIN_RTT]) : 0;
    r.ok = (r.delivered_pkts > 0 && r.sent_pkts >= r.delivered_pkts && r.cwnd >= MIN_CWND &&
            r.srtt_us > 0 && r.min_rtt_us > 0)
               ? 1
               : 0;
    return r;
}

static int parse_pos_int(const char *s, int def_val) {
    if (!s || !s[0]) return def_val;
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || acc >= 1000000) return def_val;
        acc = acc * 10 + (s[i] - '0');
    }
    return acc > 0 ? (int)acc : def_val;
}

static int parse_scale_args(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (strncmp(argv[i], "--scale=", 8) == 0) {
            return parse_pos_int(argv[i] + 8, 1);
        }
    }
    if (argc > 1) {
        return parse_pos_int(argv[1], 1);
    }
    return 1;
}

int main(int argc, char **argv) {
    int scale = parse_scale_args(argc, argv);
    int flows = scale * FLOWS_PER_SCALE;
    int64_t tot_dbytes = 0, tot_dpkts = 0, tot_spkts = 0, tot_lpkts = 0;
    int64_t tot_ploss = 0, tot_tloss = 0, tot_qdrop = 0, tot_rdrop = 0;
    int64_t tot_ecn = 0, tot_pto = 0, tot_pcong = 0, tot_hy = 0;
    int64_t tot_acks = 0, tot_reord = 0, tot_ev = 0;
    int64_t sum_cwnd = 0, sum_srtt = 0, sum_rttvar = 0, sum_minrtt = 0;
    int64_t all_ok = 1;
    uint32_t hi = FNV_INIT_HI;
    uint32_t lo = FNV_INIT_LO;

    for (int f = 0; f < flows; f++) {
        FlowRes r = run_flow(f);
        tot_dbytes += r.delivered_bytes;
        tot_dpkts += r.delivered_pkts;
        tot_spkts += r.sent_pkts;
        tot_lpkts += r.lost_pkts;
        tot_ploss += r.pkt_losses;
        tot_tloss += r.time_losses;
        tot_qdrop += r.q_drops;
        tot_rdrop += r.rand_drops;
        tot_ecn += r.ecn_marks;
        tot_pto += r.ptos;
        tot_pcong += r.persist_cong;
        tot_hy += r.hystart_exits;
        tot_acks += r.acks_rx;
        tot_reord += r.reordered;
        tot_ev += r.events;
        sum_cwnd += r.cwnd;
        sum_srtt += r.srtt_us;
        sum_rttvar += r.rttvar_us;
        sum_minrtt += r.min_rtt_us;
        if (r.ok == 0) all_ok = 0;
        fnv_mix_u32(&hi, &lo, r.delivered_bytes);
        fnv_mix_u32(&hi, &lo, r.sent_pkts);
        fnv_mix_u32(&hi, &lo, r.lost_pkts);
        fnv_mix_u32(&hi, &lo, r.ptos);
        fnv_mix_u32(&hi, &lo, r.ecn_marks);
        fnv_mix_u32(&hi, &lo, r.cwnd);
        fnv_mix_u32(&hi, &lo, r.srtt_us);
        fnv_mix_u32(&hi, &lo, r.rttvar_us);
        fnv_mix_u32(&hi, &lo, r.min_rtt_us);
    }

    printf("bench=net_quic_congestion_cubic_cc scale=%d flows=%d events=%" PRId64 " check=%s\n",
           scale, flows, tot_ev, all_ok ? "PASS" : "FAIL");
    printf("traffic delivered_bytes=%" PRId64 " delivered_pkts=%" PRId64 " sent_pkts=%" PRId64
           " lost_pkts=%" PRId64 " pkt_losses=%" PRId64 " time_losses=%" PRId64
           " q_drops=%" PRId64 " rand_drops=%" PRId64 "\n",
           tot_dbytes, tot_dpkts, tot_spkts, tot_lpkts, tot_ploss, tot_tloss, tot_qdrop, tot_rdrop);
    printf("cc_rtt ecn_marks=%" PRId64 " ptos=%" PRId64 " persist_cong=%" PRId64
           " hystart_exits=%" PRId64 " acks=%" PRId64 " reordered=%" PRId64
           " avg_cwnd=%" PRId64 " avg_srtt_us=%" PRId64 " avg_rttvar_us=%" PRId64
           " avg_min_rtt_us=%" PRId64 " fnv64=%08x%08x\n",
           tot_ecn, tot_pto, tot_pcong, tot_hy, tot_acks, tot_reord,
           sum_cwnd / flows, sum_srtt / flows, sum_rttvar / flows, sum_minrtt / flows, hi, lo);
    return all_ok ? 0 : 1;
}
