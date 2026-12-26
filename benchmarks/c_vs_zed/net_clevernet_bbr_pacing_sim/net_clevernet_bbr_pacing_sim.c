/*
 * CleverNet BBRv3 Congestion Control & Windowed Min-RTT / Max-Bandwidth
 * Pacing Simulator over Packet ACK/Loss Event Streams (C99).
 *
 * Complexity: O(n) in total packet events (n = scale * 8 * 32768), using:
 *   1. O(1) Kathleen Nichols 3-entry windowed max-bandwidth (`minmax`) filter.
 *   2. O(1)-amortized 128-slot ring monotonic deque for sliding-window min-RTT.
 *   3. Full BBRv3 state machine (STARTUP, DRAIN, PROBE_BW DOWN/CRUISE/REFILL/UP,
 *      PROBE_RTT), loss/ECN inflight_hi/bw_lo bounds, and token-bucket pacing.
 *
 * Bit-exact parity with Pure Zed (`net_clevernet_bbr_pacing_sim.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    EPOCHS_PER_SCALE = 8,
    EVENTS_PER_EPOCH = 32768,
    MSS = 1200,
    INIT_CWND = 12000,
    MIN_CWND = 4800,
    MAX_CWND = 4800000,
    MIN_PACING_RATE = 64000,
    MAX_PACING_RATE = 250000000,
    BW_WIN_ROUNDS = 10,
    MIN_RTT_WIN_US = 500000,
    PROBE_RTT_DUR_US = 50000,
    RTT_DEQUE_CAP = 128,
    RTT_DEQUE_MASK = 127,
    MILLION = 1000000,

    ST_STARTUP = 0,
    ST_DRAIN = 1,
    ST_PROBE_BW_DOWN = 2,
    ST_PROBE_BW_CRUISE = 3,
    ST_PROBE_BW_REFILL = 4,
    ST_PROBE_BW_UP = 5,
    ST_PROBE_RTT = 6,

    GAIN_STARTUP_PACE = 277,
    GAIN_STARTUP_CWND = 200,
    GAIN_DRAIN_PACE = 35,
    GAIN_DRAIN_CWND = 200,
    GAIN_DOWN_PACE = 90,
    GAIN_CRUISE_PACE = 100,
    GAIN_REFILL_PACE = 100,
    GAIN_UP_PACE = 125,
    GAIN_PROBE_BW_CWND = 200,
    GAIN_PROBE_RTT_PACE = 100,
    GAIN_PROBE_RTT_CWND = 50
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static Hash64 hash64_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t xlo = ((uint64_t)h.lo) ^ (uv & 4294967295ULL);
    uint64_t xhi = ((uint64_t)h.hi) ^ ((uv >> 32) & 4294967295ULL);
    uint64_t plo = xlo * 435ULL;
    Hash64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 4294967295ULL);
    out.lo = (uint32_t)(plo & 4294967295ULL);
    return out;
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static int64_t i64_min(int64_t a, int64_t b) {
    return a < b ? a : b;
}

static int64_t i64_max(int64_t a, int64_t b) {
    return a > b ? a : b;
}

static int64_t i64_clamp(int64_t v, int64_t lo, int64_t hi) {
    return i64_min(hi, i64_max(lo, v));
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    int ok = 1;
    for (size_t i = 0; s[i] != '\0' && ok; ++i) {
        int b = (unsigned char)s[i];
        int64_t next = acc * 10 + (b - 48);
        if (b >= 48 && b <= 57 && next <= 1000000) {
            acc = next;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0) ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t val = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            val = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '\0' && argv[i][0] != '-') {
            val = parse_pos_int(argv[i], 1);
            break;
        }
    }
    return val;
}

typedef struct {
    int64_t base_bw;
    int64_t base_rtt;
    int64_t buf_cap;
    int64_t loss_permil;
    int64_t ecn_thresh;
    int64_t shift_bw;
} LinkProfile;

static LinkProfile get_profile(int64_t ep) {
    int64_t idx = ep & 7;
    LinkProfile p;
    if (idx == 0) {
        p.base_bw = 50000000; p.base_rtt = 18000; p.buf_cap = 960000;
        p.loss_permil = 2; p.ecn_thresh = 480000; p.shift_bw = 50000000;
    } else if (idx == 1) {
        p.base_bw = 20000000; p.base_rtt = 25000; p.buf_cap = 600000;
        p.loss_permil = 3; p.ecn_thresh = 300000; p.shift_bw = 60000000;
    } else if (idx == 2) {
        p.base_bw = 80000000; p.base_rtt = 15000; p.buf_cap = 800000;
        p.loss_permil = 5; p.ecn_thresh = 400000; p.shift_bw = 25000000;
    } else if (idx == 3) {
        p.base_bw = 15000000; p.base_rtt = 35000; p.buf_cap = 450000;
        p.loss_permil = 18; p.ecn_thresh = 220000; p.shift_bw = 22000000;
    } else if (idx == 4) {
        p.base_bw = 100000000; p.base_rtt = 65000; p.buf_cap = 2400000;
        p.loss_permil = 4; p.ecn_thresh = 1200000; p.shift_bw = 75000000;
    } else if (idx == 5) {
        p.base_bw = 30000000; p.base_rtt = 12000; p.buf_cap = 240000;
        p.loss_permil = 6; p.ecn_thresh = 96000; p.shift_bw = 45000000;
    } else if (idx == 6) {
        p.base_bw = 10000000; p.base_rtt = 120000; p.buf_cap = 1200000;
        p.loss_permil = 8; p.ecn_thresh = 600000; p.shift_bw = 14000000;
    } else {
        p.base_bw = 8000000; p.base_rtt = 45000; p.buf_cap = 360000;
        p.loss_permil = 15; p.ecn_thresh = 160000; p.shift_bw = 18000000;
    }
    return p;
}

typedef struct {
    int64_t v0;
    int64_t t0;
    int64_t v1;
    int64_t t1;
    int64_t v2;
    int64_t t2;
} MinMax3;

/* Kathleen Nichols 3-entry windowed max filter (O(1) per sample). */
static MinMax3 minmax_update(MinMax3 m, int64_t t, int64_t meas) {
    if (meas >= m.v0 || t - m.t2 > BW_WIN_ROUNDS) {
        m.v0 = meas; m.t0 = t;
        m.v1 = meas; m.t1 = t;
        m.v2 = meas; m.t2 = t;
        return m;
    }
    if (meas >= m.v1) {
        m.v1 = meas; m.t1 = t;
        m.v2 = meas; m.t2 = t;
    } else if (meas >= m.v2) {
        m.v2 = meas; m.t2 = t;
    }
    int64_t dt = t - m.t0;
    if (dt > BW_WIN_ROUNDS) {
        m.v0 = m.v1; m.t0 = m.t1;
        m.v1 = m.v2; m.t1 = m.t2;
        m.v2 = meas; m.t2 = t;
        if (t - m.t0 > BW_WIN_ROUNDS) {
            m.v0 = m.v1; m.t0 = m.t1;
            m.v1 = m.v2; m.t1 = m.t2;
            m.v2 = meas; m.t2 = t;
        }
    } else if (m.v1 == m.v0 && dt > BW_WIN_ROUNDS / 4) {
        m.v2 = meas; m.t2 = t;
        m.v1 = meas; m.t1 = t;
    } else if (m.v2 == m.v1 && dt > BW_WIN_ROUNDS / 2) {
        m.v2 = meas; m.t2 = t;
    }
    return m;
}

typedef struct {
    int64_t state;
    int64_t cwnd;
    int64_t pacing_rate;
    int64_t pacing_gain;
    int64_t cwnd_gain;
    int64_t inflight;
    int64_t inflight_hi;
    int64_t inflight_lo;
    int64_t bw_lo;
    int64_t bw_latest;
    int64_t full_bw;
    int64_t full_bw_cnt;
    int64_t min_rtt_us;
    int64_t min_rtt_stamp;
    int64_t probe_rtt_last;
    int64_t probe_rtt_done;
    int64_t cycle_stamp_round;
    int64_t bw_probe_wait;
    int64_t delivered;
    int64_t next_round_delivered;
    int64_t round_count;
    int64_t round_delivered;
    int64_t round_lost;
    int64_t round_ecn;
    int64_t now_us;
    int64_t prev_delivered_us;
    int64_t queue_bytes;
    int64_t rng;
    MinMax3 bw_hi;

    /* Sliding-window min-RTT monotonic deque */
    int64_t rtt_ts[RTT_DEQUE_CAP];
    int64_t rtt_val[RTT_DEQUE_CAP];
    int64_t dq_head;
    int64_t dq_tail;

    /* Aggregate telemetry */
    int64_t total_events;
    int64_t acked_pkts;
    int64_t lost_pkts;
    int64_t ecn_pkts;
    int64_t total_rounds;
    int64_t probe_bw_cycles;
    int64_t probe_rtt_entries;
    int64_t bw_sum_kbps;
    int64_t pacing_sum_kbps;
    int64_t cwnd_sum;
    int64_t verify_ok;
    int64_t err_count;
    Hash64 h;
} BbrSim;

static void bbr_reset_epoch(BbrSim *b, int64_t ep, LinkProfile prof) {
    b->state = ST_STARTUP;
    b->cwnd = INIT_CWND;
    b->pacing_gain = GAIN_STARTUP_PACE;
    b->cwnd_gain = GAIN_STARTUP_CWND;
    int64_t init_bw = i64_clamp(((int64_t)INIT_CWND * (int64_t)MILLION) / prof.base_rtt, MIN_PACING_RATE, MAX_PACING_RATE);
    b->pacing_rate = i64_clamp((init_bw * GAIN_STARTUP_PACE * 99) / 10000, MIN_PACING_RATE, MAX_PACING_RATE);
    b->inflight = INIT_CWND / 2;
    b->inflight_hi = MAX_CWND;
    b->inflight_lo = MAX_CWND;
    b->bw_lo = MAX_PACING_RATE;
    b->bw_latest = init_bw;
    b->full_bw = init_bw;
    b->full_bw_cnt = 0;
    b->min_rtt_us = prof.base_rtt;
    b->min_rtt_stamp = 0;
    b->probe_rtt_last = 0;
    b->probe_rtt_done = 0;
    b->cycle_stamp_round = 0;
    b->bw_probe_wait = 2 + (ep & 3);
    b->delivered = 0;
    b->next_round_delivered = INIT_CWND;
    b->round_count = 0;
    b->round_delivered = 0;
    b->round_lost = 0;
    b->round_ecn = 0;
    b->now_us = 0;
    b->prev_delivered_us = 0;
    b->queue_bytes = 0;
    b->rng = (135792468LL + ep * 104729LL) & 2147483647LL;
    b->bw_hi.v0 = init_bw; b->bw_hi.t0 = 0;
    b->bw_hi.v1 = init_bw; b->bw_hi.t1 = 0;
    b->bw_hi.v2 = init_bw; b->bw_hi.t2 = 0;
    b->dq_head = 0;
    b->dq_tail = 0;
}

static void rtt_deque_push(BbrSim *b, int64_t ts, int64_t rtt) {
    while (b->dq_head < b->dq_tail) {
        int64_t head_slot = b->dq_head & RTT_DEQUE_MASK;
        if (ts - b->rtt_ts[head_slot] > MIN_RTT_WIN_US) {
            b->dq_head += 1;
        } else {
            break;
        }
    }
    while (b->dq_head < b->dq_tail) {
        int64_t back_slot = (b->dq_tail - 1) & RTT_DEQUE_MASK;
        if (b->rtt_val[back_slot] >= rtt) {
            b->dq_tail -= 1;
        } else {
            break;
        }
    }
    if (b->dq_tail - b->dq_head >= RTT_DEQUE_CAP) {
        b->dq_head += 1;
    }
    int64_t push_slot = b->dq_tail & RTT_DEQUE_MASK;
    b->rtt_ts[push_slot] = ts;
    b->rtt_val[push_slot] = rtt;
    b->dq_tail += 1;
}

static void run_epoch(BbrSim *b, int64_t ep) {
    LinkProfile prof = get_profile(ep);
    bbr_reset_epoch(b, ep, prof);

    for (int64_t ev = 0; ev < EVENTS_PER_EPOCH; ++ev) {
        int64_t link_bw = (ev < EVENTS_PER_EPOCH / 2) ? prof.base_bw : prof.shift_bw;
        int64_t r1 = lcg_next(b->rng);
        int64_t r2 = lcg_next(r1);
        b->rng = r2;

        /* Pacing scheduler advances timestamp strictly forward */
        int64_t pace_dt = ((int64_t)MSS * (int64_t)MILLION) / b->pacing_rate;
        int64_t step_us = i64_max(pace_dt, 100) + (r1 & 127);
        b->now_us += step_us;
        int64_t dt = b->now_us - b->prev_delivered_us;
        if (dt <= 0) {
            b->err_count += 1;
            break;
        }
        b->prev_delivered_us = b->now_us;

        /* Packet burst & synthetic bottleneck queue */
        int64_t burst_pkts = 1 + (r1 & 3);
        int64_t headroom = i64_max(MSS, b->cwnd - b->inflight);
        int64_t sent_bytes = i64_min(MSS * burst_pkts, headroom);
        b->inflight += sent_bytes;

        int64_t service_bytes = (link_bw * dt) / MILLION;
        int64_t q_next = b->queue_bytes + sent_bytes - service_bytes;
        int64_t overflow_loss = 0;
        if (q_next < 0) {
            q_next = 0;
        } else if (q_next > prof.buf_cap) {
            q_next = prof.buf_cap;
            overflow_loss = 1;
        }
        b->queue_bytes = q_next;

        int64_t rand_loss = ((r2 >> 4) % 1000) < prof.loss_permil ? 1 : 0;
        int64_t is_loss = (overflow_loss || rand_loss) ? 1 : 0;
        int64_t is_ecn = (!is_loss && b->queue_bytes >= prof.ecn_thresh) ? 1 : 0;

        int64_t q_delay_us = (b->queue_bytes * MILLION) / link_bw;
        int64_t sample_rtt = prof.base_rtt + q_delay_us + (r2 & 511);

        /* Sliding-window min-RTT monotonic deque */
        rtt_deque_push(b, b->now_us, sample_rtt);
        int64_t win_min_rtt = b->rtt_val[b->dq_head & RTT_DEQUE_MASK];
        if (win_min_rtt < b->min_rtt_us || b->now_us - b->min_rtt_stamp >= MIN_RTT_WIN_US) {
            b->min_rtt_us = win_min_rtt;
            b->min_rtt_stamp = b->now_us;
        }

        int64_t round_start = 0;
        if (is_loss) {
            b->lost_pkts += 1;
            b->round_lost += MSS;
            b->inflight = i64_max(0, b->inflight - MSS);
            if (b->round_lost * 50 > i64_max(b->round_delivered, MSS)) {
                b->bw_lo = i64_max(MIN_PACING_RATE, i64_min(b->bw_lo, (b->bw_hi.v0 * 70) / 100));
                b->inflight_hi = i64_max(MIN_CWND, (b->inflight_hi * 85) / 100);
            }
        } else {
            int64_t acked_bytes = i64_min(sent_bytes, b->inflight);
            b->acked_pkts += 1;
            b->delivered += acked_bytes;
            b->round_delivered += acked_bytes;
            b->inflight = i64_max(0, b->inflight - acked_bytes);
            if (is_ecn) {
                b->ecn_pkts += 1;
                b->round_ecn += 1;
                b->inflight_lo = i64_max(MIN_CWND, (b->inflight_lo * 92) / 100);
            }
            int64_t rs_bw = i64_clamp((acked_bytes * MILLION) / dt, MIN_PACING_RATE, MAX_PACING_RATE);
            if (b->delivered >= b->next_round_delivered) {
                b->round_count += 1;
                b->total_rounds += 1;
                b->next_round_delivered = b->delivered + i64_max(b->cwnd, MSS);
                b->round_delivered = 0;
                b->round_lost = 0;
                b->round_ecn = 0;
                round_start = 1;
            }
            b->bw_hi = minmax_update(b->bw_hi, b->round_count, rs_bw);
            b->bw_latest = i64_max(b->bw_latest, rs_bw);
        }

        /* BBRv3 effective bandwidth & BDP */
        int64_t eff_bw = i64_max(MIN_PACING_RATE, i64_min(b->bw_hi.v0, b->bw_lo));
        int64_t bdp = (eff_bw * b->min_rtt_us) / MILLION;

        /* BBRv3 state transitions */
        if (b->state != ST_PROBE_RTT && b->now_us - b->probe_rtt_last >= MIN_RTT_WIN_US) {
            b->state = ST_PROBE_RTT;
            b->probe_rtt_done = b->now_us + PROBE_RTT_DUR_US;
            b->probe_rtt_entries += 1;
        } else if (b->state == ST_STARTUP) {
            if (round_start) {
                if (b->bw_hi.v0 * 4 >= b->full_bw * 5) {
                    b->full_bw = b->bw_hi.v0;
                    b->full_bw_cnt = 0;
                } else {
                    b->full_bw_cnt += 1;
                }
            }
            if (b->full_bw_cnt >= 3 || b->round_lost * 50 > i64_max(b->round_delivered, MSS)) {
                b->state = ST_DRAIN;
            }
        } else if (b->state == ST_DRAIN) {
            if (b->inflight <= bdp) {
                b->state = ST_PROBE_BW_CRUISE;
                b->cycle_stamp_round = b->round_count;
            }
        } else if (b->state == ST_PROBE_BW_DOWN) {
            if (b->inflight <= bdp || b->round_count - b->cycle_stamp_round >= 1) {
                b->state = ST_PROBE_BW_CRUISE;
                b->cycle_stamp_round = b->round_count;
            }
        } else if (b->state == ST_PROBE_BW_CRUISE) {
            if (b->round_count - b->cycle_stamp_round >= b->bw_probe_wait) {
                b->state = ST_PROBE_BW_REFILL;
                b->cycle_stamp_round = b->round_count;
                b->bw_lo = MAX_PACING_RATE;
                b->inflight_lo = MAX_CWND;
            }
        } else if (b->state == ST_PROBE_BW_REFILL) {
            if (b->round_count - b->cycle_stamp_round >= 1) {
                b->state = ST_PROBE_BW_UP;
                b->cycle_stamp_round = b->round_count;
                b->bw_latest = eff_bw;
            }
        } else if (b->state == ST_PROBE_BW_UP) {
            int64_t up_limit = bdp + 2 * MSS;
            if (is_loss || is_ecn || b->inflight > up_limit || b->round_count - b->cycle_stamp_round >= 2) {
                b->state = ST_PROBE_BW_DOWN;
                b->cycle_stamp_round = b->round_count;
                b->probe_bw_cycles += 1;
                b->bw_probe_wait = 2 + (b->round_count & 3);
            } else {
                b->inflight_hi = i64_min(MAX_CWND, b->inflight_hi + MSS);
            }
        } else if (b->state == ST_PROBE_RTT) {
            if (b->now_us >= b->probe_rtt_done) {
                b->probe_rtt_last = b->now_us;
                b->state = ST_PROBE_BW_CRUISE;
                b->cycle_stamp_round = b->round_count;
                b->inflight_hi = MAX_CWND;
            }
        }

        /* Gains, pacing rate, and congestion window */
        if (b->state == ST_STARTUP) {
            b->pacing_gain = GAIN_STARTUP_PACE;
            b->cwnd_gain = GAIN_STARTUP_CWND;
        } else if (b->state == ST_DRAIN) {
            b->pacing_gain = GAIN_DRAIN_PACE;
            b->cwnd_gain = GAIN_DRAIN_CWND;
        } else if (b->state == ST_PROBE_BW_DOWN) {
            b->pacing_gain = GAIN_DOWN_PACE;
            b->cwnd_gain = GAIN_PROBE_BW_CWND;
        } else if (b->state == ST_PROBE_BW_CRUISE) {
            b->pacing_gain = GAIN_CRUISE_PACE;
            b->cwnd_gain = GAIN_PROBE_BW_CWND;
        } else if (b->state == ST_PROBE_BW_REFILL) {
            b->pacing_gain = GAIN_REFILL_PACE;
            b->cwnd_gain = GAIN_PROBE_BW_CWND;
        } else if (b->state == ST_PROBE_BW_UP) {
            b->pacing_gain = GAIN_UP_PACE;
            b->cwnd_gain = GAIN_PROBE_BW_CWND;
        } else {
            b->pacing_gain = GAIN_PROBE_RTT_PACE;
            b->cwnd_gain = GAIN_PROBE_RTT_CWND;
        }

        b->pacing_rate = i64_clamp(
            (eff_bw * b->pacing_gain * 99) / 10000,
            MIN_PACING_RATE,
            MAX_PACING_RATE
        );
        int64_t target_cwnd = (bdp * b->cwnd_gain) / 100 + 3 * MSS;
        if (b->state != ST_STARTUP) {
            int64_t bound = i64_min(b->inflight_hi, b->inflight_lo);
            target_cwnd = i64_min(target_cwnd, bound);
        }
        b->cwnd = i64_clamp(target_cwnd, MIN_CWND, MAX_CWND);

        /* Telemetry & invariants */
        b->total_events += 1;
        b->bw_sum_kbps += eff_bw / 1000;
        b->pacing_sum_kbps += b->pacing_rate / 1000;
        b->cwnd_sum += b->cwnd;

        int64_t inv_ok = (b->cwnd >= MIN_CWND && b->cwnd <= MAX_CWND
            && b->pacing_rate >= MIN_PACING_RATE
            && b->min_rtt_us > 0
            && b->bw_hi.v0 >= b->bw_hi.v1
            && b->bw_hi.v1 >= b->bw_hi.v2
            && b->bw_hi.v2 >= 0
            && b->dq_head < b->dq_tail) ? 1 : 0;
        b->verify_ok += inv_ok;

        if ((ev & 63) == 63) {
            b->h = fnv_step(b->h, b->state);
            b->h = fnv_step(b->h, eff_bw);
            b->h = fnv_step(b->h, b->pacing_rate);
            b->h = fnv_step(b->h, b->cwnd);
            b->h = fnv_step(b->h, b->min_rtt_us);
        }
    }

    b->h = fnv_step(b->h, b->bw_hi.v0);
    b->h = fnv_step(b->h, b->min_rtt_us);
    b->h = fnv_step(b->h, b->round_count);
    b->h = fnv_step(b->h, b->cwnd);
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_epochs = scale * EPOCHS_PER_SCALE;

    BbrSim *b = (BbrSim *)calloc(1, sizeof(BbrSim));
    if (!b) {
        return 1;
    }
    b->h = hash64_init();

    for (int64_t ep = 0; ep < n_epochs; ++ep) {
        run_epoch(b, ep);
    }

    b->h = fnv_step(b->h, b->total_events);
    b->h = fnv_step(b->h, b->acked_pkts);
    b->h = fnv_step(b->h, b->lost_pkts);
    b->h = fnv_step(b->h, b->ecn_pkts);
    b->h = fnv_step(b->h, b->total_rounds);
    b->h = fnv_step(b->h, b->probe_bw_cycles);
    b->h = fnv_step(b->h, b->probe_rtt_entries);
    b->h = fnv_step(b->h, b->bw_sum_kbps);
    b->h = fnv_step(b->h, b->pacing_sum_kbps);
    b->h = fnv_step(b->h, b->cwnd_sum);

    int64_t expected_events = n_epochs * EVENTS_PER_EPOCH;
    int64_t ok = (b->err_count == 0 && b->total_events == expected_events && b->verify_ok == expected_events) ? 1 : 0;

    printf(
        "net_clevernet_bbr_pacing_sim scale=%" PRId64 " epochs=%" PRId64
        " events=%" PRId64 " acked=%" PRId64 " lost=%" PRId64 " ecn=%" PRId64
        " rounds=%" PRId64 " probe_bw_cycles=%" PRId64 " probe_rtt_entries=%" PRId64
        " bw_sum_kbps=%" PRId64 " pacing_sum_kbps=%" PRId64 " cwnd_sum=%" PRId64
        " min_rtt_us=%" PRId64 " verify_ok=%" PRId64 "/%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        n_epochs,
        b->total_events,
        b->acked_pkts,
        b->lost_pkts,
        b->ecn_pkts,
        b->total_rounds,
        b->probe_bw_cycles,
        b->probe_rtt_entries,
        b->bw_sum_kbps,
        b->pacing_sum_kbps,
        b->cwnd_sum,
        b->min_rtt_us,
        b->verify_ok,
        expected_events,
        b->h.hi,
        b->h.lo
    );

    free(b);
    return ok ? 0 : 1;
}
