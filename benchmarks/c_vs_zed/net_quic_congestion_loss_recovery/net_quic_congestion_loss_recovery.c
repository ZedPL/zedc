/*
 * QUIC RFC 9002 Congestion Control, Loss Detection, PTO/RTT EWMA Estimator,
 * Packet-Number Spaces, and ACK-Frame Range Coalescing Benchmark (C99).
 *
 * Implements 3 RFC 9000 packet-number spaces (Initial, Handshake, Application
 * Data), per-space sent-packet rings, receiver-side sorted ACK-range coalescing
 * with merge/extend tracking, RFC 9002 §5.3 integer EWMA RTT estimator, §6.1
 * packet-threshold (k=3) and time-threshold (9/8 * max_rtt) loss detection,
 * §6.2 PTO timer with exponential backoff, and §7 NewReno congestion control
 * with persistent congestion detection.
 *
 * Bit-exact parity with Pure-Zed (`net_quic_congestion_loss_recovery.zed`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    CONNS_PER_SCALE = 8,
    TICKS_PER_CONN = 512,
    TICK_US = 2000,

    NUM_SPACES = 3,
    SP_INIT = 0,
    SP_HS = 1,
    SP_APP = 2,

    RING_CAP = 256,
    RING_MASK = 255,
    RING_TOTAL = 768, /* NUM_SPACES * RING_CAP */

    MAX_ACK_RANGES = 32,
    ACK_TOTAL = 96, /* NUM_SPACES * MAX_ACK_RANGES */

    CHAN_CAP = 256,
    CHAN_MASK = 255,

    MSS = 1200,
    INIT_CWND = 12000,
    MIN_CWND = 2400,
    MAX_CWND = 2400000,

    INIT_RTT_US = 333000,
    GRANULARITY_US = 1000,
    MAX_ACK_DELAY_US = 25000,
    PKT_THRESHOLD = 3,

    PKT_EMPTY = 0,
    PKT_IN_FLIGHT = 1,
    PKT_ACKED = 2,
    PKT_LOST = 3
};

static const int64_t U32_MASK = 4294967295LL;
static const int64_t LCG_MASK = 2147483647LL;
static const int64_t FNV_INIT_HI = 3421674724LL;
static const int64_t FNV_INIT_LO = 2216829733LL;

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t pkt_pn[RING_TOTAL];
    int64_t pkt_time[RING_TOTAL];
    int64_t pkt_bytes[RING_TOTAL];
    int64_t pkt_ae[RING_TOTAL];
    int64_t pkt_state[RING_TOTAL];

    int64_t next_pn[NUM_SPACES];
    int64_t head_pn[NUM_SPACES];
    int64_t largest_acked[NUM_SPACES];
    int64_t loss_time[NUM_SPACES];
    int64_t last_ae_time[NUM_SPACES];
    int64_t ae_in_flight[NUM_SPACES];

    int64_t ack_lo[ACK_TOTAL];
    int64_t ack_hi[ACK_TOTAL];
    int64_t ack_cnt[NUM_SPACES];
    int64_t ack_dirty[NUM_SPACES];

    int64_t ch_space[CHAN_CAP];
    int64_t ch_pn[CHAN_CAP];
    int64_t ch_arrive[CHAN_CAP];
    int64_t ch_ecn[CHAN_CAP];
    int64_t ch_active[CHAN_CAP];

    int64_t now_us;
    int64_t base_rtt_us;
    int64_t min_rtt_us;
    int64_t srtt_us;
    int64_t rttvar_us;
    int64_t latest_rtt_us;
    int64_t first_rtt_sample;

    int64_t cwnd;
    int64_t ssthresh;
    int64_t bytes_in_flight;
    int64_t recovery_start;
    int64_t pto_count;
    int64_t timer_deadline;
    int64_t timer_is_loss;
    int64_t timer_space;
    int64_t hs_confirmed;
    int64_t rng;
} QuicConn;

typedef struct {
    int64_t sent_pkts;
    int64_t acked_pkts;
    int64_t lost_pkts;
    int64_t pkt_losses;
    int64_t time_losses;
    int64_t pto_events;
    int64_t pto_probes;
    int64_t cc_events;
    int64_t persist_cong;
    int64_t ack_frames;
    int64_t ack_merges;
    int64_t ack_extends;
    int64_t max_ranges;
    int64_t delivered_bytes;
    int64_t sum_srtt_us;
    int64_t sum_rttvar_us;
    int64_t sum_min_rtt_us;
    int64_t sum_cwnd;
    int64_t err_count;
    Hash64 h;
} BenchStats;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * 1103515245LL + 12345LL) & LCG_MASK;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    int64_t xlo = h.lo ^ (v & U32_MASK);
    int64_t xhi = h.hi ^ ((v >> 32) & U32_MASK);
    int64_t plo = xlo * 435LL;
    int64_t nhi = (xhi * 435LL + xlo * 256LL + (plo >> 32)) & U32_MASK;
    int64_t nlo = plo & U32_MASK;
    Hash64 out = {nhi, nlo};
    return out;
}

static int64_t i64_min(int64_t a, int64_t b) { return a < b ? a : b; }
static int64_t i64_max(int64_t a, int64_t b) { return a > b ? a : b; }
static int64_t i64_abs(int64_t a) { return a < 0 ? -a : a; }

static void init_conn(QuicConn *c, int64_t conn_id) {
    memset(c, 0, sizeof(*c));
    for (int i = 0; i < RING_TOTAL; i++) {
        c->pkt_pn[i] = -1;
    }
    for (int sp = 0; sp < NUM_SPACES; sp++) {
        c->largest_acked[sp] = -1;
    }
    c->base_rtt_us = 18000LL + (conn_id % 4) * 14000LL;
    c->srtt_us = INIT_RTT_US;
    c->rttvar_us = INIT_RTT_US / 2;
    c->min_rtt_us = 0;
    c->latest_rtt_us = 0;
    c->first_rtt_sample = 0;
    c->cwnd = INIT_CWND;
    c->ssthresh = MAX_CWND;
    c->rng = ((conn_id + 1) * 2654435761LL + 135792468LL) & LCG_MASK;
}

static int64_t get_pto_duration(const QuicConn *c, int64_t sp) {
    int64_t mad = (sp == SP_APP && c->hs_confirmed == 1) ? MAX_ACK_DELAY_US : 0;
    int64_t base = c->srtt_us + i64_max(4 * c->rttvar_us, GRANULARITY_US) + mad;
    int64_t shift = i64_min(c->pto_count, 6);
    return base << shift;
}

static void update_loss_timer(QuicConn *c) {
    int64_t best_lt = 0;
    int64_t best_sp = -1;
    for (int sp = 0; sp < NUM_SPACES; sp++) {
        int64_t lt = c->loss_time[sp];
        if (lt > 0 && (best_lt == 0 || lt < best_lt)) {
            best_lt = lt;
            best_sp = sp;
        }
    }
    if (best_lt > 0) {
        c->timer_deadline = best_lt;
        c->timer_is_loss = 1;
        c->timer_space = best_sp;
        return;
    }
    int64_t best_pto = 0;
    int64_t pto_sp = -1;
    for (int sp = 0; sp < NUM_SPACES; sp++) {
        if (c->ae_in_flight[sp] > 0) {
            int64_t dl = c->last_ae_time[sp] + get_pto_duration(c, sp);
            if (best_pto == 0 || dl < best_pto) {
                best_pto = dl;
                pto_sp = sp;
            }
        }
    }
    c->timer_deadline = best_pto;
    c->timer_is_loss = 0;
    c->timer_space = pto_sp;
}

static void on_congestion_event(QuicConn *c, BenchStats *st, int64_t sent_time) {
    if (sent_time <= c->recovery_start) {
        return;
    }
    c->recovery_start = c->now_us;
    c->cwnd = i64_max(c->cwnd / 2, MIN_CWND);
    c->ssthresh = c->cwnd;
    st->cc_events += 1;
}

static void update_rtt(QuicConn *c, int64_t latest_rtt, int64_t ack_delay, int64_t sp) {
    c->latest_rtt_us = latest_rtt;
    if (c->first_rtt_sample == 0) {
        c->min_rtt_us = latest_rtt;
        c->srtt_us = latest_rtt;
        c->rttvar_us = latest_rtt / 2;
        c->first_rtt_sample = c->now_us;
        return;
    }
    if (latest_rtt < c->min_rtt_us) {
        c->min_rtt_us = latest_rtt;
    }
    int64_t capped_delay = (sp == SP_APP && c->hs_confirmed == 1)
        ? i64_min(ack_delay, MAX_ACK_DELAY_US)
        : 0;
    int64_t adj_rtt = latest_rtt;
    if (latest_rtt >= c->min_rtt_us + capped_delay) {
        adj_rtt = latest_rtt - capped_delay;
    }
    int64_t diff = i64_abs(c->srtt_us - adj_rtt);
    c->rttvar_us = (3 * c->rttvar_us + diff) / 4;
    c->srtt_us = (7 * c->srtt_us + adj_rtt) / 8;
}

static void advance_head_pn(QuicConn *c, int64_t sp) {
    int64_t base = sp * RING_CAP;
    int64_t hp = c->head_pn[sp];
    int64_t np = c->next_pn[sp];
    while (hp < np) {
        int64_t idx = base + (hp & RING_MASK);
        if (c->pkt_pn[idx] == hp && c->pkt_state[idx] == PKT_IN_FLIGHT) {
            break;
        }
        hp += 1;
    }
    c->head_pn[sp] = hp;
}

static void detect_lost_packets(QuicConn *c, BenchStats *st, int64_t sp) {
    c->loss_time[sp] = 0;
    int64_t la = c->largest_acked[sp];
    if (la < 0) {
        return;
    }
    int64_t max_rtt = i64_max(c->latest_rtt_us, c->srtt_us);
    int64_t loss_delay = i64_max((max_rtt * 9) / 8, GRANULARITY_US);
    int64_t lost_send_time = c->now_us - loss_delay;
    int64_t base = sp * RING_CAP;
    int64_t min_lost_t = -1;
    int64_t max_lost_t = -1;
    int64_t lost_now = 0;

    for (int64_t pn = c->head_pn[sp]; pn < la; pn++) {
        int64_t idx = base + (pn & RING_MASK);
        if (c->pkt_pn[idx] != pn || c->pkt_state[idx] != PKT_IN_FLIGHT) {
            continue;
        }
        int64_t t_sent = c->pkt_time[idx];
        int64_t by_pkt = (la - pn >= PKT_THRESHOLD) ? 1 : 0;
        int64_t by_time = (t_sent <= lost_send_time) ? 1 : 0;
        if (by_pkt == 1 || by_time == 1) {
            c->pkt_state[idx] = PKT_LOST;
            c->bytes_in_flight -= c->pkt_bytes[idx];
            if (c->pkt_ae[idx] == 1) {
                c->ae_in_flight[sp] -= 1;
            }
            st->lost_pkts += 1;
            if (by_pkt == 1) {
                st->pkt_losses += 1;
            } else {
                st->time_losses += 1;
            }
            if (min_lost_t < 0 || t_sent < min_lost_t) {
                min_lost_t = t_sent;
            }
            if (t_sent > max_lost_t) {
                max_lost_t = t_sent;
            }
            lost_now += 1;
        } else {
            int64_t dl = t_sent + loss_delay;
            if (c->loss_time[sp] == 0 || dl < c->loss_time[sp]) {
                c->loss_time[sp] = dl;
            }
        }
    }

    if (lost_now > 0) {
        on_congestion_event(c, st, max_lost_t);
        if (c->first_rtt_sample > 0 && min_lost_t >= c->first_rtt_sample) {
            int64_t pc_dur = (c->srtt_us + i64_max(4 * c->rttvar_us, GRANULARITY_US)
                + MAX_ACK_DELAY_US) * 3;
            if (max_lost_t - min_lost_t > pc_dur) {
                c->cwnd = MIN_CWND;
                c->recovery_start = 0;
                st->persist_cong += 1;
            }
        }
    }
    advance_head_pn(c, sp);
}

static void ack_range_insert(QuicConn *c, BenchStats *st, int64_t sp, int64_t pn) {
    int64_t base = sp * MAX_ACK_RANGES;
    int64_t cnt = c->ack_cnt[sp];
    int64_t pos = 0;
    while (pos < cnt && c->ack_hi[base + pos] + 1 < pn) {
        pos += 1;
    }
    if (pos < cnt && c->ack_lo[base + pos] <= pn && pn <= c->ack_hi[base + pos]) {
        return;
    }
    int64_t ext_left = (pos < cnt && c->ack_hi[base + pos] + 1 == pn) ? 1 : 0;
    int64_t ext_right = (pos < cnt && pn + 1 == c->ack_lo[base + pos]) ? 1 : 0;
    if (ext_left == 1) {
        if (pos + 1 < cnt && pn + 1 == c->ack_lo[base + pos + 1]) {
            c->ack_hi[base + pos] = c->ack_hi[base + pos + 1];
            for (int64_t j = pos + 1; j + 1 < cnt; j++) {
                c->ack_lo[base + j] = c->ack_lo[base + j + 1];
                c->ack_hi[base + j] = c->ack_hi[base + j + 1];
            }
            c->ack_cnt[sp] = cnt - 1;
            st->ack_merges += 1;
        } else {
            c->ack_hi[base + pos] = pn;
            st->ack_extends += 1;
        }
        c->ack_dirty[sp] = 1;
        return;
    }
    if (ext_right == 1) {
        c->ack_lo[base + pos] = pn;
        st->ack_extends += 1;
        c->ack_dirty[sp] = 1;
        return;
    }
    if (cnt == MAX_ACK_RANGES) {
        if (pos == 0) {
            return;
        }
        for (int64_t j = 0; j + 1 < cnt; j++) {
            c->ack_lo[base + j] = c->ack_lo[base + j + 1];
            c->ack_hi[base + j] = c->ack_hi[base + j + 1];
        }
        cnt -= 1;
        pos -= 1;
    }
    for (int64_t j = cnt; j > pos; j--) {
        c->ack_lo[base + j] = c->ack_lo[base + j - 1];
        c->ack_hi[base + j] = c->ack_hi[base + j - 1];
    }
    c->ack_lo[base + pos] = pn;
    c->ack_hi[base + pos] = pn;
    c->ack_cnt[sp] = cnt + 1;
    if (cnt + 1 > st->max_ranges) {
        st->max_ranges = cnt + 1;
    }
    c->ack_dirty[sp] = 1;
}

static void verify_ack_ranges(const QuicConn *c, BenchStats *st, int64_t sp) {
    int64_t base = sp * MAX_ACK_RANGES;
    int64_t cnt = c->ack_cnt[sp];
    for (int64_t i = 0; i < cnt; i++) {
        if (c->ack_lo[base + i] > c->ack_hi[base + i]) {
            st->err_count += 1;
        }
        if (i + 1 < cnt && c->ack_hi[base + i] + 1 >= c->ack_lo[base + i + 1]) {
            st->err_count += 1;
        }
    }
}

static void send_packet(QuicConn *c, BenchStats *st, int64_t sp, int64_t bytes,
                        int64_t tick, int64_t conn_id, int64_t is_probe) {
    int64_t pn = c->next_pn[sp];
    if (pn - c->head_pn[sp] >= RING_CAP - 4) {
        return;
    }
    c->next_pn[sp] = pn + 1;
    int64_t idx = sp * RING_CAP + (pn & RING_MASK);
    c->pkt_pn[idx] = pn;
    c->pkt_time[idx] = c->now_us;
    c->pkt_bytes[idx] = bytes;
    c->pkt_ae[idx] = 1;
    c->pkt_state[idx] = PKT_IN_FLIGHT;
    c->bytes_in_flight += bytes;
    c->ae_in_flight[sp] += 1;
    c->last_ae_time[sp] = c->now_us;
    st->sent_pkts += 1;
    if (is_probe == 1) {
        st->pto_probes += 1;
    }

    c->rng = lcg_next(c->rng);
    int64_t r1 = (c->rng >> 8) & 1023;
    c->rng = lcg_next(c->rng);
    int64_t r2 = (c->rng >> 8) & 1023;

    int64_t in_blackout = (sp == SP_APP && tick >= 200 && tick <= 325) ? 1 : 0;
    int64_t in_burst = (sp == SP_APP && ((tick >= 120 && tick <= 127)
        || (tick >= 400 && tick <= 407))) ? 1 : 0;
    int64_t drop_thresh = (sp == SP_APP) ? (in_burst == 1 ? 420 : 28) : 14;
    if (in_blackout == 1) {
        drop_thresh = 1024;
    } else if (is_probe == 1) {
        drop_thresh = 0;
    }
    if (r1 >= drop_thresh) {
        int64_t slot = -1;
        for (int64_t k = 0; k < CHAN_CAP; k++) {
            int64_t s = (pn + k) & CHAN_MASK;
            if (c->ch_active[s] == 0) {
                slot = s;
                break;
            }
        }
        if (slot >= 0) {
            int64_t jitter = (r2 & 15) * 400LL;
            int64_t reorder = ((r2 >> 4) & 7) == 0 ? (c->base_rtt_us / 4) : 0;
            int64_t ecn = (sp == SP_APP && ((r2 >> 7) & 63) == 0 && conn_id % 2 == 1) ? 1 : 0;
            c->ch_active[slot] = 1;
            c->ch_space[slot] = sp;
            c->ch_pn[slot] = pn;
            c->ch_arrive[slot] = c->now_us + c->base_rtt_us + jitter + reorder;
            c->ch_ecn[slot] = ecn;
        }
    }
    update_loss_timer(c);
}

static void process_ack_frame(QuicConn *c, BenchStats *st, int64_t sp,
                              int64_t ack_delay, int64_t has_ecn) {
    int64_t abase = sp * MAX_ACK_RANGES;
    int64_t cnt = c->ack_cnt[sp];
    if (cnt <= 0) {
        return;
    }
    st->ack_frames += 1;
    int64_t frame_la = c->ack_hi[abase + cnt - 1];
    int64_t newly_acked_la = 0;
    int64_t la_sent_time = 0;
    int64_t newly_acked_ae = 0;
    int64_t acked_bytes_total = 0;
    int64_t rbase = sp * RING_CAP;

    for (int64_t r = 0; r < cnt; r++) {
        int64_t lo = i64_max(c->ack_lo[abase + r], c->head_pn[sp]);
        int64_t hi = c->ack_hi[abase + r];
        for (int64_t pn = lo; pn <= hi; pn++) {
            int64_t idx = rbase + (pn & RING_MASK);
            if (c->pkt_pn[idx] != pn || c->pkt_state[idx] != PKT_IN_FLIGHT) {
                continue;
            }
            c->pkt_state[idx] = PKT_ACKED;
            int64_t pb = c->pkt_bytes[idx];
            c->bytes_in_flight -= pb;
            st->acked_pkts += 1;
            st->delivered_bytes += pb;
            acked_bytes_total += pb;
            if (c->pkt_ae[idx] == 1) {
                c->ae_in_flight[sp] -= 1;
                newly_acked_ae = 1;
            }
            if (pn == frame_la) {
                newly_acked_la = 1;
                la_sent_time = c->pkt_time[idx];
            }
            if (c->pkt_time[idx] > c->recovery_start) {
                if (c->cwnd < c->ssthresh) {
                    c->cwnd = i64_min(c->cwnd + pb, MAX_CWND);
                } else {
                    c->cwnd = i64_min(c->cwnd + (MSS * pb) / c->cwnd, MAX_CWND);
                }
            }
        }
    }

    if (frame_la > c->largest_acked[sp]) {
        c->largest_acked[sp] = frame_la;
    }
    if (newly_acked_la == 1 && newly_acked_ae == 1) {
        int64_t latest = i64_max(c->now_us - la_sent_time, GRANULARITY_US);
        update_rtt(c, latest, ack_delay, sp);
    }
    if (has_ecn == 1 && newly_acked_la == 1) {
        on_congestion_event(c, st, la_sent_time);
    }
    if (acked_bytes_total > 0) {
        c->pto_count = 0;
    }
    detect_lost_packets(c, st, sp);
    update_loss_timer(c);
}

static void deliver_channel_and_acks(QuicConn *c, BenchStats *st) {
    int64_t ecn_sp[NUM_SPACES] = {0, 0, 0};
    for (int64_t s = 0; s < CHAN_CAP; s++) {
        if (c->ch_active[s] == 1 && c->ch_arrive[s] <= c->now_us) {
            int64_t sp = c->ch_space[s];
            int64_t pn = c->ch_pn[s];
            if (c->ch_ecn[s] == 1) {
                ecn_sp[sp] = 1;
            }
            c->ch_active[s] = 0;
            ack_range_insert(c, st, sp, pn);
        }
    }
    for (int64_t sp = 0; sp < NUM_SPACES; sp++) {
        if (c->ack_dirty[sp] == 1) {
            c->ack_dirty[sp] = 0;
            verify_ack_ranges(c, st, sp);
            int64_t delay = (sp == SP_APP) ? 4000LL : 0LL;
            process_ack_frame(c, st, sp, delay, ecn_sp[sp]);
        }
    }
}

static void handle_timer_if_expired(QuicConn *c, BenchStats *st, int64_t tick, int64_t conn_id) {
    if (c->timer_deadline <= 0 || c->now_us < c->timer_deadline) {
        return;
    }
    int64_t sp = c->timer_space;
    if (c->timer_is_loss == 1) {
        detect_lost_packets(c, st, sp);
        update_loss_timer(c);
        return;
    }
    st->pto_events += 1;
    c->pto_count += 1;
    send_packet(c, st, sp, MSS, tick, conn_id, 1);
    send_packet(c, st, sp, MSS, tick, conn_id, 1);
}

static void run_connection(BenchStats *st, int64_t conn_id) {
    QuicConn c;
    init_conn(&c, conn_id);

    for (int64_t tick = 0; tick < TICKS_PER_CONN; tick++) {
        c.now_us = tick * TICK_US;
        if (tick == 24) {
            c.hs_confirmed = 1;
        }
        deliver_channel_and_acks(&c, st);
        handle_timer_if_expired(&c, st, tick, conn_id);

        if (tick < 8) {
            if ((tick & 1) == 0) {
                send_packet(&c, st, SP_INIT, MSS, tick, conn_id, 0);
            }
        } else if (tick < 24) {
            if ((tick & 1) == 0) {
                send_packet(&c, st, SP_HS, MSS, tick, conn_id, 0);
            }
        } else {
            int64_t burst = 0;
            while (burst < 4 && c.bytes_in_flight + MSS <= c.cwnd) {
                send_packet(&c, st, SP_APP, MSS, tick, conn_id, 0);
                burst += 1;
            }
        }

        if (c.bytes_in_flight < 0 || c.cwnd < MIN_CWND || c.cwnd > MAX_CWND) {
            st->err_count += 1;
        }
    }

    st->sum_srtt_us += c.srtt_us;
    st->sum_rttvar_us += c.rttvar_us;
    st->sum_min_rtt_us += c.min_rtt_us;
    st->sum_cwnd += c.cwnd;
    st->h = fnv_step(st->h, c.srtt_us);
    st->h = fnv_step(st->h, c.rttvar_us);
    st->h = fnv_step(st->h, c.min_rtt_us);
    st->h = fnv_step(st->h, c.cwnd);
    st->h = fnv_step(st->h, c.bytes_in_flight);
    for (int64_t sp = 0; sp < NUM_SPACES; sp++) {
        st->h = fnv_step(st->h, c.largest_acked[sp]);
        st->h = fnv_step(st->h, c.ack_cnt[sp]);
    }
}

static int64_t parse_pos_int(const char *s, int64_t fallback) {
    if (!s || !s[0]) {
        return fallback;
    }
    int64_t val = 0;
    for (int i = 0; s[i]; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return fallback;
        }
        val = val * 10 + (s[i] - '0');
    }
    return val > 0 ? val : fallback;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            return parse_pos_int(argv[i + 1], 1);
        }
        if (argv[i][0] != '-') {
            return parse_pos_int(argv[i], 1);
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_conns = scale * CONNS_PER_SCALE;
    BenchStats st;
    memset(&st, 0, sizeof(st));
    st.h.hi = FNV_INIT_HI;
    st.h.lo = FNV_INIT_LO;

    for (int64_t cid = 0; cid < n_conns; cid++) {
        run_connection(&st, cid);
    }

    Hash64 hf = st.h;
    hf = fnv_step(hf, st.sent_pkts);
    hf = fnv_step(hf, st.acked_pkts);
    hf = fnv_step(hf, st.lost_pkts);
    hf = fnv_step(hf, st.pkt_losses);
    hf = fnv_step(hf, st.time_losses);
    hf = fnv_step(hf, st.pto_events);
    hf = fnv_step(hf, st.cc_events);
    hf = fnv_step(hf, st.ack_frames);
    hf = fnv_step(hf, st.ack_merges);
    hf = fnv_step(hf, st.delivered_bytes);

    int ok = (st.err_count == 0
        && st.sent_pkts > 0
        && st.acked_pkts > 0
        && st.lost_pkts > 0
        && st.acked_pkts + st.lost_pkts <= st.sent_pkts
        && st.ack_merges > 0
        && st.pto_events > 0
        && st.cc_events > 0) ? 1 : 0;

    printf("net_quic_congestion_loss_recovery scale=%lld conns=%lld sent=%lld acked=%lld"
           " lost=%lld pkt_loss=%lld time_loss=%lld pto=%lld probes=%lld cc=%lld"
           " pcong=%lld ack_frames=%lld ack_merges=%lld ack_ext=%lld max_ranges=%lld"
           " avg_srtt_us=%lld avg_rttvar_us=%lld avg_cwnd=%lld ok=%d checksum=%08llx%08llx\n",
           (long long)scale,
           (long long)n_conns,
           (long long)st.sent_pkts,
           (long long)st.acked_pkts,
           (long long)st.lost_pkts,
           (long long)st.pkt_losses,
           (long long)st.time_losses,
           (long long)st.pto_events,
           (long long)st.pto_probes,
           (long long)st.cc_events,
           (long long)st.persist_cong,
           (long long)st.ack_frames,
           (long long)st.ack_merges,
           (long long)st.ack_extends,
           (long long)st.max_ranges,
           (long long)(st.sum_srtt_us / n_conns),
           (long long)(st.sum_rttvar_us / n_conns),
           (long long)(st.sum_cwnd / n_conns),
           ok,
           (unsigned long long)(hf.hi & U32_MASK),
           (unsigned long long)(hf.lo & U32_MASK));
    return ok == 1 ? 0 : 1;
}
