/* QUIC RFC 9002 Loss Recovery + RFC 9438 CUBIC Congestion Control + RFC 9406 HyStart++
 * Packet-level discrete-event simulator over bursty lossy links (ISO C99 reference). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define SMSS 1200
#define MAX_CWND_BYTES 460800.0
#define INIT_CWND 12000.0
#define MIN_CWND 2400.0
#define K_PKT_THRESH 3
#define K_GRANULARITY 1000
#define K_INIT_RTT 333000.0
#define MAX_ACK_DELAY 25000
#define CUBIC_C 0.4
#define CUBIC_BETA 0.7
#define CUBIC_ALPHA (9.0 / 17.0)
#define HY_MIN_THRESH 4000.0
#define HY_MAX_THRESH 16000.0
#define HY_N_SAMPLES 8
#define HY_CSS_DIV 4.0
#define HY_CSS_ROUNDS 5

#define SENT_CAP 512
#define MAX_RANGES 8
#define RX_STRIDE (1 + 2 * MAX_RANGES)
#define ACK_CAP 256
#define ACK_STRIDE (2 + 2 * MAX_RANGES)
#define HEAP_CAP 2048
#define FNV_HI0 3421674724u
#define FNV_LO0 2216829733u

enum {
    ST_NOW = 0, ST_RNG = 1, ST_EV_SEQ = 2, ST_HEAP_LEN = 3, ST_ACK_NEXT = 4,
    ST_TIMER_GEN = 5, ST_PTO_CNT = 6, ST_HS_CONF = 7, ST_IN_FLIGHT = 8,
    ST_DELIV_BYTES = 9, ST_DELIV_PKTS = 10, ST_SENT_PKTS = 11, ST_LOST_PKTS = 12,
    ST_PKT_LOSSES = 13, ST_TIME_LOSSES = 14, ST_PTO_FIRES = 15, ST_PERSIST_CONG = 16,
    ST_ACK_RX = 17, ST_REORDERED = 18, ST_GE_BAD = 19, ST_Q_DRAIN = 20, ST_Q_DROPS = 21,
    ST_HY_CSS = 22, ST_HY_CSS_RNDS = 23, ST_HY_SAMPLES = 24, ST_HY_WIN_END = 25,
    ST_HY_EXITS = 26, ST_CONG_REC_START = 27, ST_CUBIC_EPOCH = 28,
    ST_FNV_HI = 29, ST_FNV_LO = 30, ST_TARGET_PKTS = 31, ST_SP_BASE = 32
};

enum {
    FL_CWND = 0, FL_SSTHRESH = 1, FL_W_MAX = 2, FL_W_EST = 3, FL_CUBIC_K = 4,
    FL_CUBIC_ORIG = 5, FL_SRTT = 6, FL_RTTVAR = 7, FL_MIN_RTT = 8, FL_LATEST_RTT = 9,
    FL_HAS_RTT = 10, FL_HY_LAST_MIN = 11, FL_HY_CUR_MIN = 12, FL_HY_CSS_BASE = 13
};

typedef struct {
    int64_t st[64];
    double fl[16];
    int64_t sent[3 * SENT_CAP * 4];
    int64_t rx[3 * RX_STRIDE];
    int64_t acks[ACK_CAP * ACK_STRIDE];
    int64_t heap[HEAP_CAP * 5];
} Sim;

static int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static double min_f(double a, double b) { return a < b ? a : b; }
static double max_f(double a, double b) { return a > b ? a : b; }
static int64_t min_i(int64_t a, int64_t b) { return a < b ? a : b; }
static int64_t max_i(int64_t a, int64_t b) { return a > b ? a : b; }

static double cbrt_f64(double x) {
    if (x <= 0.0) return 0.0;
    double m = x, s = 1.0;
    while (m >= 1.0) { m *= 0.125; s *= 2.0; }
    while (m < 0.125) { m *= 8.0; s *= 0.5; }
    double y = 0.5 + 0.5 * m;
    for (int i = 0; i < 8; i++) {
        y = (2.0 * y + m / (y * y)) / 3.0;
    }
    return y * s;
}

static uint32_t xorshift32(uint32_t s) {
    s ^= (s << 13);
    s ^= (s >> 17);
    s ^= (s << 5);
    return s;
}

static int64_t next_rand(Sim *sim) {
    uint32_t r = xorshift32((uint32_t)sim->st[ST_RNG]);
    sim->st[ST_RNG] = (int64_t)r;
    return (int64_t)r;
}

static void fnv_mix_u32(Sim *sim, int64_t v) {
    uint64_t hi = (uint64_t)sim->st[ST_FNV_HI];
    uint64_t lo = (uint64_t)sim->st[ST_FNV_LO];
    uint32_t u = (uint32_t)v;
    for (int k = 0; k < 4; k++) {
        uint64_t lo1 = lo ^ ((u >> (k * 8)) & 255u);
        uint64_t tlo = lo1 * 435u;
        hi = (hi * 435u + lo1 * 256u + (tlo >> 32)) & 0xFFFFFFFFu;
        lo = tlo & 0xFFFFFFFFu;
    }
    sim->st[ST_FNV_HI] = (int64_t)hi;
    sim->st[ST_FNV_LO] = (int64_t)lo;
}

static int heap_less(const Sim *sim, int i, int j) {
    int64_t ti = sim->heap[i * 5], tj = sim->heap[j * 5];
    if (ti != tj) return ti < tj;
    return sim->heap[i * 5 + 1] < sim->heap[j * 5 + 1];
}

static void heap_swap(Sim *sim, int i, int j) {
    for (int k = 0; k < 5; k++) {
        int64_t tmp = sim->heap[i * 5 + k];
        sim->heap[i * 5 + k] = sim->heap[j * 5 + k];
        sim->heap[j * 5 + k] = tmp;
    }
}

static void heap_push(Sim *sim, int64_t ts, int64_t kind, int64_t sp, int64_t arg) {
    int n = (int)sim->st[ST_HEAP_LEN];
    if (n >= HEAP_CAP) return;
    int64_t seq = sim->st[ST_EV_SEQ] + 1;
    sim->st[ST_EV_SEQ] = seq;
    sim->heap[n * 5 + 0] = ts;
    sim->heap[n * 5 + 1] = seq;
    sim->heap[n * 5 + 2] = kind;
    sim->heap[n * 5 + 3] = sp;
    sim->heap[n * 5 + 4] = arg;
    sim->st[ST_HEAP_LEN] = n + 1;
    int idx = n;
    while (idx > 0) {
        int p = (idx - 1) / 2;
        if (heap_less(sim, idx, p)) {
            heap_swap(sim, idx, p);
            idx = p;
        } else {
            break;
        }
    }
}

static void heap_pop(Sim *sim, int64_t out[5]) {
    int n = (int)sim->st[ST_HEAP_LEN] - 1;
    for (int k = 0; k < 5; k++) out[k] = sim->heap[k];
    sim->st[ST_HEAP_LEN] = n;
    if (n <= 0) return;
    for (int k = 0; k < 5; k++) sim->heap[k] = sim->heap[n * 5 + k];
    int idx = 0;
    for (;;) {
        int l = idx * 2 + 1, r = l + 1, best = idx;
        if (l < n && heap_less(sim, l, best)) best = l;
        if (r < n && heap_less(sim, r, best)) best = r;
        if (best != idx) {
            heap_swap(sim, idx, best);
            idx = best;
        } else {
            break;
        }
    }
}

static int sp_off(int sp) { return ST_SP_BASE + sp * 7; }
static int sent_idx(int sp, int64_t pn) { return (sp * SENT_CAP + (int)(pn % SENT_CAP)) * 4; }

static int64_t pto_base_us(const Sim *sim) {
    double rv4 = max_f(4.0 * sim->fl[FL_RTTVAR], (double)K_GRANULARITY);
    int64_t mad = sim->st[ST_HS_CONF] ? MAX_ACK_DELAY : 0;
    return round_i64(sim->fl[FL_SRTT] + rv4) + mad;
}

static void set_loss_detection_timer(Sim *sim) {
    int64_t earliest_loss = -1;
    for (int sp = 0; sp < 3; sp++) {
        int64_t lt = sim->st[sp_off(sp) + 2];
        if (lt >= 0 && (earliest_loss < 0 || lt < earliest_loss)) earliest_loss = lt;
    }
    int64_t deadline = -1;
    if (earliest_loss >= 0) {
        deadline = earliest_loss;
    } else {
        int64_t last_ae = -1;
        for (int sp = 0; sp < 3; sp++) {
            int o = sp_off(sp);
            if (sim->st[o + 4] > 0) {
                int64_t t = sim->st[o + 3];
                if (t >= 0 && (last_ae < 0 || t < last_ae)) last_ae = t;
            }
        }
        if (last_ae >= 0) {
            int64_t shift = min_i(sim->st[ST_PTO_CNT], 6);
            int64_t pto = pto_base_us(sim) * ((int64_t)1 << shift);
            deadline = last_ae + pto;
        }
    }
    int64_t gen = sim->st[ST_TIMER_GEN] + 1;
    sim->st[ST_TIMER_GEN] = gen;
    if (deadline >= 0) {
        int64_t fire_ts = max_i(deadline, sim->st[ST_NOW] + 1);
        heap_push(sim, fire_ts, 3, 0, gen);
    }
}

static void update_rtt(Sim *sim, int sp, int64_t latest_rtt, int64_t ack_delay) {
    double lr = (double)latest_rtt;
    sim->fl[FL_LATEST_RTT] = lr;
    if (sim->fl[FL_HAS_RTT] == 0.0) {
        sim->fl[FL_HAS_RTT] = 1.0;
        sim->fl[FL_MIN_RTT] = lr;
        sim->fl[FL_SRTT] = lr;
        sim->fl[FL_RTTVAR] = lr * 0.5;
    } else {
        if (lr < sim->fl[FL_MIN_RTT]) sim->fl[FL_MIN_RTT] = lr;
        double ad = 0.0;
        if (sp == 2 && sim->st[ST_HS_CONF]) ad = (double)min_i(ack_delay, MAX_ACK_DELAY);
        double adj = lr;
        if (lr >= sim->fl[FL_MIN_RTT] + ad) adj = lr - ad;
        double diff = sim->fl[FL_SRTT] - adj;
        if (diff < 0.0) diff = -diff;
        sim->fl[FL_RTTVAR] = (3.0 * sim->fl[FL_RTTVAR] + diff) * 0.25;
        sim->fl[FL_SRTT] = (7.0 * sim->fl[FL_SRTT] + adj) * 0.125;
    }
}

static void on_congestion_event(Sim *sim, int64_t sent_time) {
    if (sim->st[ST_CONG_REC_START] >= 0 && sent_time <= sim->st[ST_CONG_REC_START]) return;
    sim->st[ST_CONG_REC_START] = sim->st[ST_NOW];
    sim->st[ST_CUBIC_EPOCH] = 0;
    sim->st[ST_HY_CSS] = 0;
    double cwnd = sim->fl[FL_CWND];
    if (cwnd < sim->fl[FL_W_MAX]) {
        sim->fl[FL_W_MAX] = cwnd * (1.0 + CUBIC_BETA) * 0.5;
    } else {
        sim->fl[FL_W_MAX] = cwnd;
    }
    double ss = max_f(cwnd * CUBIC_BETA, MIN_CWND);
    sim->fl[FL_SSTHRESH] = ss;
    sim->fl[FL_CWND] = ss;
}

static void on_packet_acked_cc(Sim *sim, int sp, int64_t pn, int64_t sent_time, int64_t acked_bytes) {
    if (sim->st[ST_CONG_REC_START] >= 0 && sent_time <= sim->st[ST_CONG_REC_START]) return;
    double cwnd = sim->fl[FL_CWND];
    double ssthresh = sim->fl[FL_SSTHRESH];
    if (cwnd < ssthresh) {
        if (sp == 2) {
            double lr = sim->fl[FL_LATEST_RTT];
            if (lr < sim->fl[FL_HY_CUR_MIN]) sim->fl[FL_HY_CUR_MIN] = lr;
            sim->st[ST_HY_SAMPLES] += 1;
            if (sim->st[ST_HY_CSS] == 0 && sim->st[ST_HY_SAMPLES] >= HY_N_SAMPLES &&
                sim->fl[FL_HY_LAST_MIN] < 1.0e17) {
                double thr = max_f(HY_MIN_THRESH, min_f(sim->fl[FL_HY_LAST_MIN] * 0.125, HY_MAX_THRESH));
                if (sim->fl[FL_HY_CUR_MIN] >= sim->fl[FL_HY_LAST_MIN] + thr) {
                    sim->st[ST_HY_CSS] = 1;
                    sim->fl[FL_HY_CSS_BASE] = sim->fl[FL_HY_CUR_MIN];
                    sim->st[ST_HY_CSS_RNDS] = 0;
                }
            }
            if (pn >= sim->st[ST_HY_WIN_END]) {
                if (sim->st[ST_HY_CSS] != 0) {
                    if (sim->fl[FL_HY_CUR_MIN] < sim->fl[FL_HY_CSS_BASE]) {
                        sim->st[ST_HY_CSS] = 0;
                        sim->st[ST_HY_CSS_RNDS] = 0;
                    } else {
                        sim->st[ST_HY_CSS_RNDS] += 1;
                        if (sim->st[ST_HY_CSS_RNDS] >= HY_CSS_ROUNDS) {
                            sim->st[ST_HY_CSS] = 0;
                            sim->st[ST_HY_EXITS] += 1;
                            sim->fl[FL_SSTHRESH] = cwnd;
                            sim->fl[FL_W_MAX] = cwnd;
                            sim->st[ST_CUBIC_EPOCH] = 0;
                        }
                    }
                }
                sim->fl[FL_HY_LAST_MIN] = sim->fl[FL_HY_CUR_MIN];
                sim->fl[FL_HY_CUR_MIN] = 1.0e18;
                sim->st[ST_HY_SAMPLES] = 0;
                sim->st[ST_HY_WIN_END] = sim->st[sp_off(2) + 0];
            }
        }
        double inc = (sim->st[ST_HY_CSS] != 0) ? ((double)acked_bytes / HY_CSS_DIV) : (double)acked_bytes;
        sim->fl[FL_CWND] = min_f(cwnd + inc, MAX_CWND_BYTES);
    } else {
        double cwnd_seg = cwnd / (double)SMSS;
        if (sim->st[ST_CUBIC_EPOCH] == 0) {
            sim->st[ST_CUBIC_EPOCH] = sim->st[ST_NOW];
            sim->fl[FL_W_EST] = cwnd_seg;
            double wmax_seg = sim->fl[FL_W_MAX] / (double)SMSS;
            if (cwnd_seg < wmax_seg) {
                sim->fl[FL_CUBIC_K] = cbrt_f64((wmax_seg - cwnd_seg) / CUBIC_C);
                sim->fl[FL_CUBIC_ORIG] = wmax_seg;
            } else {
                sim->fl[FL_CUBIC_K] = 0.0;
                sim->fl[FL_CUBIC_ORIG] = cwnd_seg;
            }
        }
        double t_sec = (double)(sim->st[ST_NOW] - sim->st[ST_CUBIC_EPOCH]) * 1.0e-6;
        double srtt_sec = sim->fl[FL_SRTT] * 1.0e-6;
        double dt = t_sec + srtt_sec - sim->fl[FL_CUBIC_K];
        double w_cubic = CUBIC_C * dt * dt * dt + sim->fl[FL_CUBIC_ORIG];
        double w_est = sim->fl[FL_W_EST] + CUBIC_ALPHA * ((double)acked_bytes / cwnd);
        sim->fl[FL_W_EST] = w_est;
        double target = max_f(w_cubic, w_est);
        if (target > cwnd_seg) {
            double delta_seg = min_f((target - cwnd_seg) / cwnd_seg, 0.5);
            sim->fl[FL_CWND] = min_f(cwnd + delta_seg * (double)SMSS, MAX_CWND_BYTES);
        }
    }
}

static void detect_and_remove_lost(Sim *sim, int sp) {
    int o = sp_off(sp);
    int64_t la = sim->st[o + 1];
    sim->st[o + 2] = -1;
    if (la < 0) return;
    double max_rtt = max_f(sim->fl[FL_LATEST_RTT], sim->fl[FL_SRTT]);
    int64_t loss_delay = max_i(round_i64(max_rtt * 1.125), K_GRANULARITY);
    int64_t lost_send_time = sim->st[ST_NOW] - loss_delay;
    int64_t first_lost_ts = -1, last_lost_ts = -1;
    int64_t next_pn = sim->st[o + 0];
    int64_t scan_lo = max_i(0, next_pn - SENT_CAP);
    for (int64_t pn = scan_lo; pn < la; pn++) {
        int si = sent_idx(sp, pn);
        if (sim->sent[si] != pn) continue;
        int64_t ts = sim->sent[si + 1];
        int64_t sz = sim->sent[si + 2];
        int64_t fl = sim->sent[si + 3];
        int by_time = (ts <= lost_send_time);
        int by_pkt = (la >= pn + K_PKT_THRESH);
        if (by_time || by_pkt) {
            sim->sent[si] = -1;
            if (fl & 2) sim->st[ST_IN_FLIGHT] = max_i(0, sim->st[ST_IN_FLIGHT] - sz);
            if (fl & 1) sim->st[o + 4] = max_i(0, sim->st[o + 4] - 1);
            sim->st[ST_LOST_PKTS] += 1;
            if (by_pkt) sim->st[ST_PKT_LOSSES] += 1;
            else sim->st[ST_TIME_LOSSES] += 1;
            if (first_lost_ts < 0 || ts < first_lost_ts) first_lost_ts = ts;
            if (ts > last_lost_ts) last_lost_ts = ts;
            fnv_mix_u32(sim, (sp << 24) ^ (pn & 0xFFFFFF));
        } else {
            int64_t lt = ts + loss_delay;
            if (sim->st[o + 2] < 0 || lt < sim->st[o + 2]) sim->st[o + 2] = lt;
        }
    }
    if (last_lost_ts >= 0) {
        on_congestion_event(sim, last_lost_ts);
        if (sim->fl[FL_HAS_RTT] != 0.0 && last_lost_ts - first_lost_ts >= 3 * pto_base_us(sim)) {
            sim->fl[FL_CWND] = MIN_CWND;
            sim->st[ST_CONG_REC_START] = -1;
            sim->st[ST_CUBIC_EPOCH] = 0;
            sim->st[ST_PERSIST_CONG] += 1;
        }
    }
}

static void send_packet(Sim *sim, int sp, int is_probe) {
    int o = sp_off(sp);
    int64_t pn = sim->st[o + 0];
    sim->st[o + 0] = pn + 1;
    int64_t now = sim->st[ST_NOW];
    int si = sent_idx(sp, pn);
    if (sim->sent[si] >= 0) {
        int64_t old_sz = sim->sent[si + 2];
        int64_t old_fl = sim->sent[si + 3];
        if (old_fl & 2) sim->st[ST_IN_FLIGHT] = max_i(0, sim->st[ST_IN_FLIGHT] - old_sz);
        if (old_fl & 1) sim->st[o + 4] = max_i(0, sim->st[o + 4] - 1);
    }
    sim->sent[si + 0] = pn;
    sim->sent[si + 1] = now;
    sim->sent[si + 2] = SMSS;
    sim->sent[si + 3] = 3 | (is_probe ? 4 : 0);
    sim->st[ST_IN_FLIGHT] += SMSS;
    sim->st[o + 4] += 1;
    sim->st[o + 3] = now;
    sim->st[ST_SENT_PKTS] += 1;

    int64_t phase = (sim->st[ST_DELIV_PKTS] / 600) % 3;
    int64_t ser_us = (phase == 0) ? 1800 : (phase == 1 ? 2200 : 1100);
    int64_t base_owd = (phase == 0) ? 18000 : (phase == 1 ? 24000 : 14000);
    int64_t max_q_us = ((phase == 0) ? 140 : (phase == 1 ? 12 : 24)) * ser_us;

    int64_t r1 = next_rand(sim) % 1000;
    int64_t r2 = next_rand(sim) % 1000;
    int64_t r3 = next_rand(sim);
    int dropped = 0;
    if (sp == 2 && sim->st[ST_DELIV_PKTS] > 500) {
        int bad = (int)sim->st[ST_GE_BAD];
        if (bad == 0) {
            if (r1 < 8) bad = 1;
        } else {
            if (r1 < 220) bad = 0;
        }
        sim->st[ST_GE_BAD] = bad;
        dropped = (bad == 0) ? (r2 < 2) : (r2 < 450);
    }
    int64_t q_start = max_i(now, sim->st[ST_Q_DRAIN]);
    if (!dropped && (q_start - now) > max_q_us) {
        dropped = 1;
        sim->st[ST_Q_DROPS] += 1;
    }
    if (!dropped) {
        int64_t depart = q_start + ser_us;
        sim->st[ST_Q_DRAIN] = depart;
        int64_t jitter = 0;
        if (sp == 2 && sim->st[ST_DELIV_PKTS] > 500 && (r3 % 100) < 3) {
            jitter = 3000 + ((r3 / 100) % 5000);
            sim->st[ST_REORDERED] += 1;
        }
        heap_push(sim, depart + base_owd + jitter, 1, sp, pn);
    }
}

static void pump_sender(Sim *sim) {
    if (sim->st[ST_DELIV_PKTS] >= sim->st[ST_TARGET_PKTS]) return;
    int sp = 2;
    if (sim->st[sp_off(0) + 5] < 4) sp = 0;
    else if (sim->st[sp_off(1) + 5] < 8) sp = 1;
    else sim->st[ST_HS_CONF] = 1;

    int64_t cwnd_i = round_i64(sim->fl[FL_CWND]);
    int sent_burst = 0;
    while (sim->st[ST_IN_FLIGHT] + SMSS <= cwnd_i && sent_burst < 8) {
        if (sp == 0 && sim->st[sp_off(0) + 5] + sim->st[sp_off(0) + 4] >= 4) break;
        if (sp == 1 && sim->st[sp_off(1) + 5] + sim->st[sp_off(1) + 4] >= 8) break;
        send_packet(sim, sp, 0);
        sent_burst++;
    }
    set_loss_detection_timer(sim);
}

static void rx_insert_pn(Sim *sim, int sp, int64_t pn) {
    int base = sp * RX_STRIDE;
    int n = (int)sim->rx[base];
    int64_t lo[MAX_RANGES + 1], hi[MAX_RANGES + 1];
    int m = 0, inserted = 0;
    for (int i = 0; i < n; i++) {
        int64_t rlo = sim->rx[base + 1 + i * 2];
        int64_t rhi = sim->rx[base + 2 + i * 2];
        if (!inserted && pn > rhi + 1) {
            lo[m] = pn; hi[m] = pn; m++; inserted = 1;
        }
        if (!inserted && pn >= rlo - 1 && pn <= rhi + 1) {
            if (pn < rlo) rlo = pn;
            if (pn > rhi) rhi = pn;
            inserted = 1;
        }
        if (m > 0 && rhi >= lo[m - 1] - 1) {
            if (rlo < lo[m - 1]) lo[m - 1] = rlo;
        } else {
            lo[m] = rlo; hi[m] = rhi; m++;
        }
    }
    if (!inserted) {
        if (m > 0 && pn >= lo[m - 1] - 1) {
            if (pn < lo[m - 1]) lo[m - 1] = pn;
        } else {
            lo[m] = pn; hi[m] = pn; m++;
        }
    }
    if (m > MAX_RANGES) m = MAX_RANGES;
    sim->rx[base] = m;
    for (int i = 0; i < m; i++) {
        sim->rx[base + 1 + i * 2] = lo[i];
        sim->rx[base + 2 + i * 2] = hi[i];
    }
}

static void handle_pkt_arrive(Sim *sim, int sp, int64_t pn) {
    rx_insert_pn(sim, sp, pn);
    int o = sp_off(sp);
    sim->st[o + 6] += 1;
    int base = sp * RX_STRIDE;
    int need_ack = (sp < 2) || (sim->st[o + 6] >= 2) || (sim->rx[base] > 1);
    if (!need_ack) return;
    int64_t ack_delay = (sim->st[o + 6] >= 2) ? 200 : 1200;
    sim->st[o + 6] = 0;
    int aid = (int)(sim->st[ST_ACK_NEXT] % ACK_CAP);
    sim->st[ST_ACK_NEXT] += 1;
    int ab = aid * ACK_STRIDE;
    int nr = (int)sim->rx[base];
    sim->acks[ab + 0] = ack_delay;
    sim->acks[ab + 1] = nr;
    for (int i = 0; i < nr; i++) {
        sim->acks[ab + 2 + i * 2] = sim->rx[base + 1 + i * 2];
        sim->acks[ab + 3 + i * 2] = sim->rx[base + 2 + i * 2];
    }
    int64_t phase = (sim->st[ST_DELIV_PKTS] / 600) % 3;
    int64_t base_owd = (phase == 0) ? 18000 : (phase == 1 ? 24000 : 14000);
    int64_t rev_jit = next_rand(sim) % 1500;
    heap_push(sim, sim->st[ST_NOW] + ack_delay + base_owd + rev_jit, 2, sp, aid);
}

static void handle_ack_arrive(Sim *sim, int sp, int64_t aid) {
    sim->st[ST_ACK_RX] += 1;
    int ab = (int)aid * ACK_STRIDE;
    int64_t ack_delay = sim->acks[ab + 0];
    int nr = (int)sim->acks[ab + 1];
    if (nr <= 0) return;
    int o = sp_off(sp);
    int64_t largest_in_ack = sim->acks[ab + 3];
    int64_t prev_la = sim->st[o + 1];
    if (largest_in_ack > prev_la) sim->st[o + 1] = largest_in_ack;

    int la_si = sent_idx(sp, largest_in_ack);
    if (sim->sent[la_si] == largest_in_ack && (sim->sent[la_si + 3] & 1) &&
        sim->st[ST_NOW] >= sim->sent[la_si + 1]) {
        update_rtt(sim, sp, sim->st[ST_NOW] - sim->sent[la_si + 1], ack_delay);
    }
    int newly_acked_ae = 0;
    for (int i = 0; i < nr; i++) {
        int64_t rlo = sim->acks[ab + 2 + i * 2];
        int64_t rhi = sim->acks[ab + 3 + i * 2];
        for (int64_t pn = rlo; pn <= rhi; pn++) {
            int si = sent_idx(sp, pn);
            if (sim->sent[si] != pn) continue;
            int64_t ts = sim->sent[si + 1];
            int64_t sz = sim->sent[si + 2];
            int64_t fl = sim->sent[si + 3];
            sim->sent[si] = -1;
            if (fl & 2) sim->st[ST_IN_FLIGHT] = max_i(0, sim->st[ST_IN_FLIGHT] - sz);
            if (fl & 1) {
                sim->st[o + 4] = max_i(0, sim->st[o + 4] - 1);
                newly_acked_ae = 1;
            }
            sim->st[o + 5] += 1;
            sim->st[ST_DELIV_PKTS] += 1;
            sim->st[ST_DELIV_BYTES] += sz;
            on_packet_acked_cc(sim, sp, pn, ts, sz);
        }
    }
    if (newly_acked_ae) {
        sim->st[ST_PTO_CNT] = 0;
        detect_and_remove_lost(sim, sp);
        fnv_mix_u32(sim, round_i64(sim->fl[FL_CWND]));
        fnv_mix_u32(sim, round_i64(sim->fl[FL_SRTT]));
    }
    pump_sender(sim);
}

static void handle_timer(Sim *sim, int64_t gen) {
    if (gen != sim->st[ST_TIMER_GEN]) return;
    int fired_loss = 0;
    for (int sp = 0; sp < 3; sp++) {
        int64_t lt = sim->st[sp_off(sp) + 2];
        if (lt >= 0 && lt <= sim->st[ST_NOW]) {
            detect_and_remove_lost(sim, sp);
            fired_loss = 1;
        }
    }
    if (!fired_loss) {
        sim->st[ST_PTO_CNT] += 1;
        sim->st[ST_PTO_FIRES] += 1;
        int target_sp = 2;
        if (sim->st[sp_off(0) + 4] > 0) target_sp = 0;
        else if (sim->st[sp_off(1) + 4] > 0) target_sp = 1;
        send_packet(sim, target_sp, 1);
        send_packet(sim, target_sp, 1);
        fnv_mix_u32(sim, (int64_t)0x50544F00 ^ sim->st[ST_PTO_FIRES]);
    }
    pump_sender(sim);
}

static int parse_pos_int(const char *s, int def_v) {
    int acc = 0, ok = (s && s[0] != '\0');
    for (int i = 0; s && s[i] != '\0'; i++) {
        if (s[i] >= '0' && s[i] <= '9' && acc < 1000000) {
            acc = acc * 10 + (s[i] - '0');
        } else {
            ok = 0;
            break;
        }
    }
    return (ok && acc > 0) ? acc : def_v;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    static Sim sim;
    for (int i = 0; i < 64; i++) sim.st[i] = 0;
    for (int i = 0; i < 16; i++) sim.fl[i] = 0.0;
    for (int i = 0; i < 3 * SENT_CAP * 4; i++) sim.sent[i] = -1;
    for (int i = 0; i < 3 * RX_STRIDE; i++) sim.rx[i] = 0;
    for (int i = 0; i < ACK_CAP * ACK_STRIDE; i++) sim.acks[i] = 0;
    for (int i = 0; i < HEAP_CAP * 5; i++) sim.heap[i] = 0;

    sim.st[ST_RNG] = 2463534242u;
    sim.st[ST_CONG_REC_START] = -1;
    sim.st[ST_FNV_HI] = FNV_HI0;
    sim.st[ST_FNV_LO] = FNV_LO0;
    sim.st[ST_TARGET_PKTS] = (int64_t)scale * 2000;
    for (int sp = 0; sp < 3; sp++) {
        sim.st[sp_off(sp) + 1] = -1;
        sim.st[sp_off(sp) + 2] = -1;
        sim.st[sp_off(sp) + 3] = -1;
    }
    sim.fl[FL_CWND] = INIT_CWND;
    sim.fl[FL_SSTHRESH] = 1.0e18;
    sim.fl[FL_W_EST] = INIT_CWND / (double)SMSS;
    sim.fl[FL_CUBIC_ORIG] = INIT_CWND / (double)SMSS;
    sim.fl[FL_SRTT] = K_INIT_RTT;
    sim.fl[FL_RTTVAR] = K_INIT_RTT * 0.5;
    sim.fl[FL_MIN_RTT] = 1.0e18;
    sim.fl[FL_LATEST_RTT] = K_INIT_RTT;
    sim.fl[FL_HY_LAST_MIN] = 1.0e18;
    sim.fl[FL_HY_CUR_MIN] = 1.0e18;
    sim.fl[FL_HY_CSS_BASE] = 1.0e18;

    pump_sender(&sim);
    int64_t ev_budget = (int64_t)scale * 40000;
    int64_t ev_proc = 0;
    while (sim.st[ST_HEAP_LEN] > 0 && sim.st[ST_DELIV_PKTS] < sim.st[ST_TARGET_PKTS] &&
           ev_proc < ev_budget) {
        int64_t ev[5];
        heap_pop(&sim, ev);
        sim.st[ST_NOW] = ev[0];
        ev_proc++;
        if (ev[2] == 1) handle_pkt_arrive(&sim, (int)ev[3], ev[4]);
        else if (ev[2] == 2) handle_ack_arrive(&sim, (int)ev[3], ev[4]);
        else if (ev[2] == 3) handle_timer(&sim, ev[4]);
    }

    int64_t fin_cwnd = round_i64(sim.fl[FL_CWND]);
    int64_t fin_srtt = round_i64(sim.fl[FL_SRTT]);
    int64_t fin_rttvar = round_i64(sim.fl[FL_RTTVAR]);
    int64_t fin_minrtt = round_i64(sim.fl[FL_MIN_RTT]);
    fnv_mix_u32(&sim, sim.st[ST_DELIV_BYTES]);
    fnv_mix_u32(&sim, fin_cwnd);
    fnv_mix_u32(&sim, fin_srtt);
    fnv_mix_u32(&sim, sim.st[ST_LOST_PKTS]);
    fnv_mix_u32(&sim, sim.st[ST_PTO_FIRES]);

    printf("quic_cubic_cc scale=%d target_pkts=%lld events=%lld sim_ms=%lld\n",
           scale, (long long)sim.st[ST_TARGET_PKTS], (long long)ev_proc,
           (long long)(sim.st[ST_NOW] / 1000));
    printf("result delivered_bytes=%lld delivered_pkts=%lld sent_pkts=%lld lost_pkts=%lld"
           " pkt_losses=%lld time_losses=%lld q_drops=%lld ptos=%lld persist_cong=%lld"
           " hystart_exits=%lld reordered=%lld acks=%lld\n",
           (long long)sim.st[ST_DELIV_BYTES], (long long)sim.st[ST_DELIV_PKTS],
           (long long)sim.st[ST_SENT_PKTS], (long long)sim.st[ST_LOST_PKTS],
           (long long)sim.st[ST_PKT_LOSSES], (long long)sim.st[ST_TIME_LOSSES],
           (long long)sim.st[ST_Q_DROPS], (long long)sim.st[ST_PTO_FIRES],
           (long long)sim.st[ST_PERSIST_CONG], (long long)sim.st[ST_HY_EXITS],
           (long long)sim.st[ST_REORDERED], (long long)sim.st[ST_ACK_RX]);
    printf("final cwnd=%lld srtt_us=%lld rttvar_us=%lld min_rtt_us=%lld fnv64=%08x%08x\n",
           (long long)fin_cwnd, (long long)fin_srtt, (long long)fin_rttvar,
           (long long)fin_minrtt, (unsigned)sim.st[ST_FNV_HI], (unsigned)sim.st[ST_FNV_LO]);
    return 0;
}
