/*
 * CleverNet QUIC RFC 9002 Packet-Number Spaces, ACK Range Frame Codec,
 * EWMA SRTT/RTTVAR Estimator, Packet+Time Threshold Loss Detection,
 * and NewReno/CUBIC Congestion Window Simulation (C99).
 *
 * Bit-exact parity with Pure Zed (`net_clevernet_quic_ack_loss_recovery.zed`).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    EPOCHS_PER_SCALE = 8,
    PKTS_PER_EPOCH = 8192,
    INIT_PKTS = 64,
    HS_PKTS = 256,
    N_SPACES = 3,
    WIN_CAP = 256,
    WIN_MASK = 255,
    TOT_SLOTS = N_SPACES * WIN_CAP,
    MAX_ACK_RANGES = 8,
    WIRE_CAP = 256,
    MSS = 1200,
    INIT_CWND = 12000,
    MIN_CWND = 2400,
    MAX_CWND = 1920000,
    INIT_RTT_US = 333000,
    GRANULARITY_US = 1000,
    MAX_ACK_DELAY_US = 25000,
    PKT_THRESHOLD = 3,
    CC_NEWRENO = 0,
    CC_CUBIC = 1,
    PS_EMPTY = 0,
    PS_IN_FLIGHT = 1,
    PS_ACKED = 2,
    PS_LOST = 3,
    RX_NONE = 0,
    RX_RECVD = 1,
    RX_DROPPED = 2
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

static int64_t i64_abs(int64_t a) {
    return a < 0 ? -a : a;
}

static int64_t icbrt(int64_t n) {
    if (n <= 0) {
        return 0;
    }
    int64_t lo = 0;
    int64_t hi = 200000;
    for (int i = 0; i < 20; ++i) {
        int64_t mid = (lo + hi) >> 1;
        int64_t cube = mid * mid * mid;
        if (cube <= n) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return lo;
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

/* RFC 9000 Section 16 variable-length integer encoder */
static int64_t varint_encode(int64_t *buf, int64_t pos, int64_t val) {
    if (val < 64) {
        buf[pos] = val & 63;
        return pos + 1;
    }
    if (val < 16384) {
        buf[pos] = 64 | ((val >> 8) & 63);
        buf[pos + 1] = val & 255;
        return pos + 2;
    }
    if (val < 1073741824LL) {
        buf[pos] = 128 | ((val >> 24) & 63);
        buf[pos + 1] = (val >> 16) & 255;
        buf[pos + 2] = (val >> 8) & 255;
        buf[pos + 3] = val & 255;
        return pos + 4;
    }
    buf[pos] = 192 | ((val >> 56) & 63);
    buf[pos + 1] = (val >> 48) & 255;
    buf[pos + 2] = (val >> 40) & 255;
    buf[pos + 3] = (val >> 32) & 255;
    buf[pos + 4] = (val >> 24) & 255;
    buf[pos + 5] = (val >> 16) & 255;
    buf[pos + 6] = (val >> 8) & 255;
    buf[pos + 7] = val & 255;
    return pos + 8;
}

typedef struct {
    int64_t val;
    int64_t pos;
    int64_t ok;
} VarintDec;

static VarintDec varint_decode(const int64_t *buf, int64_t len, int64_t pos) {
    VarintDec r;
    r.val = 0;
    r.pos = pos;
    r.ok = 0;
    if (pos < 0 || pos >= len) {
        return r;
    }
    int64_t b0 = buf[pos] & 255;
    int64_t tag = (b0 >> 6) & 3;
    if (tag == 0) {
        r.val = b0 & 63;
        r.pos = pos + 1;
        r.ok = 1;
        return r;
    }
    if (tag == 1) {
        if (pos + 2 > len) {
            return r;
        }
        r.val = ((b0 & 63) << 8) | (buf[pos + 1] & 255);
        r.pos = pos + 2;
        r.ok = 1;
        return r;
    }
    if (tag == 2) {
        if (pos + 4 > len) {
            return r;
        }
        r.val = ((b0 & 63) << 24) | ((buf[pos + 1] & 255) << 16) |
                ((buf[pos + 2] & 255) << 8) | (buf[pos + 3] & 255);
        r.pos = pos + 4;
        r.ok = 1;
        return r;
    }
    if (pos + 8 > len) {
        return r;
    }
    r.val = ((b0 & 63) << 56) | ((buf[pos + 1] & 255) << 48) |
            ((buf[pos + 2] & 255) << 40) | ((buf[pos + 3] & 255) << 32) |
            ((buf[pos + 4] & 255) << 24) | ((buf[pos + 5] & 255) << 16) |
            ((buf[pos + 6] & 255) << 8) | (buf[pos + 7] & 255);
    r.pos = pos + 8;
    r.ok = 1;
    return r;
}

typedef struct {
    int64_t frame_type;
    int64_t largest_acked;
    int64_t ack_delay_enc;
    int64_t n_ranges;
    int64_t lo[MAX_ACK_RANGES];
    int64_t hi[MAX_ACK_RANGES];
    int64_t ect0;
    int64_t ect1;
    int64_t ecn_ce;
    int64_t ok;
} DecodedAck;

static DecodedAck decode_ack_frame(const int64_t *wire, int64_t wlen) {
    DecodedAck d;
    memset(&d, 0, sizeof(d));
    VarintDec v_ft = varint_decode(wire, wlen, 0);
    if (!v_ft.ok || (v_ft.val != 2 && v_ft.val != 3)) {
        return d;
    }
    VarintDec v_la = varint_decode(wire, wlen, v_ft.pos);
    VarintDec v_ad = varint_decode(wire, wlen, v_la.pos);
    VarintDec v_rc = varint_decode(wire, wlen, v_ad.pos);
    VarintDec v_fr = varint_decode(wire, wlen, v_rc.pos);
    if (!v_la.ok || !v_ad.ok || !v_rc.ok || !v_fr.ok) {
        return d;
    }
    int64_t largest = v_la.val;
    int64_t first_len = v_fr.val;
    if (first_len > largest) {
        return d;
    }
    int64_t extra = v_rc.val;
    if (extra < 0 || extra + 1 > MAX_ACK_RANGES) {
        return d;
    }
    d.frame_type = v_ft.val;
    d.largest_acked = largest;
    d.ack_delay_enc = v_ad.val;
    d.n_ranges = extra + 1;
    d.hi[0] = largest;
    d.lo[0] = largest - first_len;
    int64_t cur_lo = d.lo[0];
    int64_t pos = v_fr.pos;
    int64_t ok = 1;
    for (int64_t r = 1; r <= extra && ok; ++r) {
        VarintDec v_gap = varint_decode(wire, wlen, pos);
        VarintDec v_rl = varint_decode(wire, wlen, v_gap.pos);
        if (!v_gap.ok || !v_rl.ok) {
            ok = 0;
            break;
        }
        int64_t hi_r = cur_lo - v_gap.val - 2;
        int64_t lo_r = hi_r - v_rl.val;
        if (hi_r < 0 || lo_r < 0 || hi_r >= cur_lo) {
            ok = 0;
            break;
        }
        d.hi[r] = hi_r;
        d.lo[r] = lo_r;
        cur_lo = lo_r;
        pos = v_rl.pos;
    }
    if (!ok) {
        return d;
    }
    if (d.frame_type == 3) {
        VarintDec v_e0 = varint_decode(wire, wlen, pos);
        VarintDec v_e1 = varint_decode(wire, wlen, v_e0.pos);
        VarintDec v_ce = varint_decode(wire, wlen, v_e1.pos);
        if (!v_e0.ok || !v_e1.ok || !v_ce.ok) {
            return d;
        }
        d.ect0 = v_e0.val;
        d.ect1 = v_e1.val;
        d.ecn_ce = v_ce.val;
        pos = v_ce.pos;
    }
    d.ok = (pos == wlen) ? 1 : 0;
    return d;
}

typedef struct {
    int64_t pkt_pn[TOT_SLOTS];
    int64_t pkt_sent_us[TOT_SLOTS];
    int64_t pkt_bytes[TOT_SLOTS];
    int64_t pkt_state[TOT_SLOTS];
    int64_t pkt_rx[TOT_SLOTS];
    int64_t sp_next_pn[N_SPACES];
    int64_t sp_oldest_unacked[N_SPACES];
    int64_t sp_largest_acked[N_SPACES];
    int64_t sp_last_ack_elicit_us[N_SPACES];
    int64_t sp_loss_time[N_SPACES];
    int64_t sp_in_flight[N_SPACES];
    int64_t sp_peer_largest_rx[N_SPACES];
    int64_t wire[WIRE_CAP];
    int64_t enc_lo[MAX_ACK_RANGES];
    int64_t enc_hi[MAX_ACK_RANGES];

    int64_t now_us;
    int64_t rng;
    int64_t cc_mode;
    int64_t has_rtt;
    int64_t latest_rtt;
    int64_t smoothed_rtt;
    int64_t rttvar;
    int64_t min_rtt;

    int64_t cwnd;
    int64_t ssthresh;
    int64_t bytes_in_flight;
    int64_t recovery_start_us;
    int64_t cubic_epoch_start_us;
    int64_t cubic_w_last_max;
    int64_t cubic_k_ms;

    int64_t ect0_cnt;
    int64_t ect1_cnt;
    int64_t ecn_ce_cnt;
    int64_t last_ecn_ce;

    int64_t total_pkts;
    int64_t ack_frames;
    int64_t ack_ranges;
    int64_t ack_wire_bytes;
    int64_t ack_decode_ok;
    int64_t acked_pkts;
    int64_t pkt_thresh_losses;
    int64_t time_thresh_losses;
    int64_t pto_probes;
    int64_t cong_events;
    int64_t newreno_cwnd_sum;
    int64_t cubic_cwnd_sum;
    Hash64 h;
} QuicSim;

static void quic_reset_epoch(QuicSim *q, int64_t cc_mode, int64_t seed) {
    for (int64_t i = 0; i < TOT_SLOTS; ++i) {
        q->pkt_pn[i] = -1;
        q->pkt_sent_us[i] = 0;
        q->pkt_bytes[i] = 0;
        q->pkt_state[i] = PS_EMPTY;
        q->pkt_rx[i] = RX_NONE;
    }
    for (int64_t s = 0; s < N_SPACES; ++s) {
        q->sp_next_pn[s] = 0;
        q->sp_oldest_unacked[s] = 0;
        q->sp_largest_acked[s] = -1;
        q->sp_last_ack_elicit_us[s] = 0;
        q->sp_loss_time[s] = 0;
        q->sp_in_flight[s] = 0;
        q->sp_peer_largest_rx[s] = -1;
    }
    q->now_us = 10000;
    q->rng = seed;
    q->cc_mode = cc_mode;
    q->has_rtt = 0;
    q->latest_rtt = INIT_RTT_US;
    q->smoothed_rtt = INIT_RTT_US;
    q->rttvar = INIT_RTT_US >> 1;
    q->min_rtt = INIT_RTT_US;
    q->cwnd = INIT_CWND;
    q->ssthresh = MAX_CWND;
    q->bytes_in_flight = 0;
    q->recovery_start_us = 0;
    q->cubic_epoch_start_us = 0;
    q->cubic_w_last_max = INIT_CWND;
    q->cubic_k_ms = 0;
    q->ect0_cnt = 0;
    q->ect1_cnt = 0;
    q->ecn_ce_cnt = 0;
    q->last_ecn_ce = 0;
}

static void on_congestion_event(QuicSim *q, int64_t sent_time_us) {
    if (sent_time_us <= q->recovery_start_us) {
        return;
    }
    q->recovery_start_us = q->now_us;
    q->cong_events += 1;
    if (q->cc_mode == CC_NEWRENO) {
        q->cwnd = i64_max(q->cwnd >> 1, MIN_CWND);
        q->ssthresh = q->cwnd;
    } else {
        if (q->cwnd < q->cubic_w_last_max) {
            q->cubic_w_last_max = (q->cwnd * 17) / 20;
        } else {
            q->cubic_w_last_max = q->cwnd;
        }
        q->cwnd = i64_max((q->cwnd * 7) / 10, MIN_CWND);
        q->ssthresh = q->cwnd;
        q->cubic_epoch_start_us = q->now_us;
        int64_t w_max_pkts = i64_max(q->cubic_w_last_max / MSS, 1);
        q->cubic_k_ms = icbrt(w_max_pkts * 750000000LL);
    }
}

static void on_packets_acked_cc(QuicSim *q, int64_t acked_bytes, int64_t largest_acked_sent_us) {
    if (acked_bytes <= 0 || largest_acked_sent_us <= q->recovery_start_us) {
        return;
    }
    if (q->cwnd < q->ssthresh) {
        q->cwnd = i64_min(q->cwnd + acked_bytes, MAX_CWND);
        return;
    }
    int64_t cwnd_div = q->cwnd > 0 ? q->cwnd : 1;
    if (q->cc_mode == CC_NEWRENO) {
        int64_t inc = (MSS * acked_bytes) / cwnd_div;
        q->cwnd = i64_min(q->cwnd + i64_max(inc, 1), MAX_CWND);
    } else {
        if (q->cubic_epoch_start_us == 0) {
            q->cubic_epoch_start_us = q->now_us;
            q->cubic_w_last_max = i64_max(q->cubic_w_last_max, q->cwnd);
            int64_t w_max_pkts = i64_max(q->cubic_w_last_max / MSS, 1);
            q->cubic_k_ms = icbrt(w_max_pkts * 750000000LL);
        }
        int64_t elapsed_us = q->now_us - q->cubic_epoch_start_us + q->smoothed_rtt;
        int64_t t_ms = i64_min(i64_max(elapsed_us / 1000, 0), 16384);
        int64_t w_cubic;
        if (t_ms >= q->cubic_k_ms) {
            int64_t d = (t_ms - q->cubic_k_ms) / 10;
            int64_t delta = (4 * d * d * d * MSS) / 10000000LL;
            w_cubic = q->cubic_w_last_max + delta;
        } else {
            int64_t d = (q->cubic_k_ms - t_ms) / 10;
            int64_t delta = (4 * d * d * d * MSS) / 10000000LL;
            w_cubic = q->cubic_w_last_max > delta ? (q->cubic_w_last_max - delta) : MIN_CWND;
        }
        int64_t srtt_ms = i64_max(q->smoothed_rtt / 1000, 1);
        int64_t w_est = (q->cubic_w_last_max * 7) / 10 + (3 * ((t_ms * MSS) / srtt_ms)) / 10;
        int64_t target = i64_max(w_cubic, w_est);
        if (target > q->cwnd) {
            int64_t inc = ((target - q->cwnd) * MSS) / cwnd_div;
            q->cwnd = i64_min(q->cwnd + i64_max(inc, 1), MAX_CWND);
        } else {
            int64_t inc = (MSS * acked_bytes) / (100 * cwnd_div);
            q->cwnd = i64_min(q->cwnd + i64_max(inc, 1), MAX_CWND);
        }
    }
}

static void update_rtt(QuicSim *q, int64_t sp, int64_t latest_rtt, int64_t ack_delay_us) {
    int64_t rtt = i64_max(latest_rtt, GRANULARITY_US);
    q->latest_rtt = rtt;
    if (!q->has_rtt) {
        q->min_rtt = rtt;
        q->smoothed_rtt = rtt;
        q->rttvar = rtt >> 1;
        q->has_rtt = 1;
        return;
    }
    q->min_rtt = i64_min(q->min_rtt, rtt);
    int64_t clamped_delay = (sp == 2) ? i64_min(ack_delay_us, MAX_ACK_DELAY_US) : 0;
    int64_t adj_rtt = (rtt >= q->min_rtt + clamped_delay) ? (rtt - clamped_delay) : rtt;
    int64_t sample = i64_abs(q->smoothed_rtt - adj_rtt);
    q->rttvar = (3 * q->rttvar + sample) >> 2;
    q->smoothed_rtt = (7 * q->smoothed_rtt + adj_rtt) >> 3;
}

static void process_ack_for_space(QuicSim *q, int64_t sp) {
    /* PTO timer check before delayed ACK arrives (RFC 9002 Section 6.2.1) */
    int64_t pto_us = q->smoothed_rtt + i64_max(4 * q->rttvar, GRANULARITY_US) +
                     (sp == 2 ? MAX_ACK_DELAY_US : 0);
    if (q->sp_in_flight[sp] > 0 && q->now_us >= q->sp_last_ack_elicit_us[sp] + pto_us) {
        q->pto_probes += 1;
        q->sp_last_ack_elicit_us[sp] = q->now_us;
    }
    int64_t peer_hi = q->sp_peer_largest_rx[sp];
    if (peer_hi < 0) {
        return;
    }
    int64_t base = sp * WIN_CAP;
    int64_t scan_min = i64_max(0, peer_hi - 127);

    int64_t n_ranges = 0;
    int64_t in_run = 0;
    int64_t run_hi = -1;
    for (int64_t pn = peer_hi; pn >= scan_min && n_ranges < MAX_ACK_RANGES; --pn) {
        int64_t idx = base + (pn & WIN_MASK);
        int64_t recvd = (q->pkt_pn[idx] == pn && q->pkt_rx[idx] == RX_RECVD) ? 1 : 0;
        if (recvd) {
            if (!in_run) {
                in_run = 1;
                run_hi = pn;
            }
        } else if (in_run) {
            q->enc_hi[n_ranges] = run_hi;
            q->enc_lo[n_ranges] = pn + 1;
            n_ranges += 1;
            in_run = 0;
        }
    }
    if (in_run && n_ranges < MAX_ACK_RANGES) {
        q->enc_hi[n_ranges] = run_hi;
        q->enc_lo[n_ranges] = scan_min;
        n_ranges += 1;
    }
    if (n_ranges == 0) {
        return;
    }

    int64_t ft = ((q->ack_frames & 3) == 0) ? 3 : 2;
    int64_t ack_delay_us = 400 + ((q->rng >> 4) & 8191);
    int64_t ack_delay_enc = ack_delay_us >> 3;
    int64_t wpos = 0;
    wpos = varint_encode(q->wire, wpos, ft);
    wpos = varint_encode(q->wire, wpos, q->enc_hi[0]);
    wpos = varint_encode(q->wire, wpos, ack_delay_enc);
    wpos = varint_encode(q->wire, wpos, n_ranges - 1);
    wpos = varint_encode(q->wire, wpos, q->enc_hi[0] - q->enc_lo[0]);
    for (int64_t r = 1; r < n_ranges; ++r) {
        int64_t gap = q->enc_lo[r - 1] - q->enc_hi[r] - 2;
        int64_t rlen = q->enc_hi[r] - q->enc_lo[r];
        wpos = varint_encode(q->wire, wpos, gap);
        wpos = varint_encode(q->wire, wpos, rlen);
    }
    if (ft == 3) {
        wpos = varint_encode(q->wire, wpos, q->ect0_cnt);
        wpos = varint_encode(q->wire, wpos, q->ect1_cnt);
        wpos = varint_encode(q->wire, wpos, q->ecn_ce_cnt);
    }

    q->ack_frames += 1;
    q->ack_ranges += n_ranges;
    q->ack_wire_bytes += wpos;
    for (int64_t b = 0; b < wpos; ++b) {
        q->h = fnv_step(q->h, q->wire[b]);
    }

    DecodedAck d = decode_ack_frame(q->wire, wpos);
    int64_t match = (d.ok && d.frame_type == ft && d.n_ranges == n_ranges &&
                     d.largest_acked == q->enc_hi[0] && d.ack_delay_enc == ack_delay_enc)
                        ? 1
                        : 0;
    for (int64_t r = 0; r < n_ranges && match; ++r) {
        if (d.lo[r] != q->enc_lo[r] || d.hi[r] != q->enc_hi[r]) {
            match = 0;
        }
    }
    q->ack_decode_ok += match;
    if (!d.ok) {
        return;
    }

    int64_t newly_acked_largest = 0;
    int64_t largest_sent_us = 0;
    int64_t acked_bytes = 0;
    if (d.largest_acked > q->sp_largest_acked[sp]) {
        q->sp_largest_acked[sp] = d.largest_acked;
    }
    for (int64_t r = 0; r < d.n_ranges; ++r) {
        for (int64_t pn = d.hi[r]; pn >= d.lo[r]; --pn) {
            int64_t idx = base + (pn & WIN_MASK);
            if (q->pkt_pn[idx] == pn && q->pkt_state[idx] == PS_IN_FLIGHT) {
                q->pkt_state[idx] = PS_ACKED;
                int64_t pbytes = q->pkt_bytes[idx];
                q->bytes_in_flight = i64_max(q->bytes_in_flight - pbytes, 0);
                q->sp_in_flight[sp] = i64_max(q->sp_in_flight[sp] - 1, 0);
                acked_bytes += pbytes;
                q->acked_pkts += 1;
                if (pn == d.largest_acked) {
                    newly_acked_largest = 1;
                    largest_sent_us = q->pkt_sent_us[idx];
                }
            }
        }
    }

    if (newly_acked_largest) {
        update_rtt(q, sp, q->now_us - largest_sent_us, d.ack_delay_enc * 8);
    }

    if (d.frame_type == 3 && d.ecn_ce > q->last_ecn_ce) {
        q->last_ecn_ce = d.ecn_ce;
        on_congestion_event(q, largest_sent_us > 0 ? largest_sent_us : q->now_us);
    }

    /* RFC 9002 Section 6.1: Packet-threshold + Time-threshold loss detection */
    int64_t max_rtt = i64_max(q->latest_rtt, q->smoothed_rtt);
    int64_t loss_delay = i64_max((max_rtt * 9) >> 3, GRANULARITY_US);
    int64_t lost_send_time = q->now_us - loss_delay;
    int64_t largest_lost_sent_us = 0;
    int64_t new_loss_time = 0;
    int64_t scan_lo = q->sp_oldest_unacked[sp];
    int64_t scan_hi = q->sp_largest_acked[sp];

    for (int64_t pn = scan_lo; pn <= scan_hi; ++pn) {
        int64_t idx = base + (pn & WIN_MASK);
        if (q->pkt_pn[idx] == pn && q->pkt_state[idx] == PS_IN_FLIGHT) {
            if (scan_hi >= pn + PKT_THRESHOLD) {
                q->pkt_state[idx] = PS_LOST;
                q->bytes_in_flight = i64_max(q->bytes_in_flight - q->pkt_bytes[idx], 0);
                q->sp_in_flight[sp] = i64_max(q->sp_in_flight[sp] - 1, 0);
                q->pkt_thresh_losses += 1;
                largest_lost_sent_us = i64_max(largest_lost_sent_us, q->pkt_sent_us[idx]);
            } else if (q->pkt_sent_us[idx] <= lost_send_time) {
                q->pkt_state[idx] = PS_LOST;
                q->bytes_in_flight = i64_max(q->bytes_in_flight - q->pkt_bytes[idx], 0);
                q->sp_in_flight[sp] = i64_max(q->sp_in_flight[sp] - 1, 0);
                q->time_thresh_losses += 1;
                largest_lost_sent_us = i64_max(largest_lost_sent_us, q->pkt_sent_us[idx]);
            } else {
                int64_t cand = q->pkt_sent_us[idx] + loss_delay;
                if (new_loss_time == 0 || cand < new_loss_time) {
                    new_loss_time = cand;
                }
            }
        }
    }
    q->sp_loss_time[sp] = new_loss_time;

    while (q->sp_oldest_unacked[sp] < q->sp_next_pn[sp]) {
        int64_t pn = q->sp_oldest_unacked[sp];
        int64_t idx = base + (pn & WIN_MASK);
        if (q->pkt_pn[idx] == pn && q->pkt_state[idx] == PS_IN_FLIGHT) {
            break;
        }
        q->sp_oldest_unacked[sp] += 1;
    }

    if (largest_lost_sent_us > 0) {
        on_congestion_event(q, largest_lost_sent_us);
    }
    if (acked_bytes > 0) {
        on_packets_acked_cc(q, acked_bytes, largest_sent_us > 0 ? largest_sent_us : q->now_us);
    }


}

static void run_epoch(QuicSim *q, int64_t epoch_idx) {
    int64_t cc_mode = (epoch_idx & 1) == 0 ? CC_NEWRENO : CC_CUBIC;
    int64_t seed = (135792468 + epoch_idx * 2654435761LL) & 2147483647LL;
    quic_reset_epoch(q, cc_mode, seed);

    for (int64_t p = 0; p < PKTS_PER_EPOCH; ++p) {
        q->rng = lcg_next(q->rng);
        int64_t sp = (p < INIT_PKTS) ? 0 : ((p < HS_PKTS) ? 1 : 2);
        int64_t base = sp * WIN_CAP;
        int64_t pn = q->sp_next_pn[sp];
        int64_t slot = base + (pn & WIN_MASK);

        /* Advance simulated clock: normal pacing + periodic delay spikes to trigger time-threshold & PTO */
        int64_t dt_us = 180 + (q->rng & 511);
        if ((p & 255) == 251) {
            dt_us += 95000;
        } else if ((p & 63) == 61) {
            dt_us += 18000;
        }
        q->now_us += dt_us;

        /* Evict stale ring slot if wrapping around */
        if (q->pkt_pn[slot] >= 0 && q->pkt_state[slot] == PS_IN_FLIGHT) {
            q->pkt_state[slot] = PS_LOST;
            q->bytes_in_flight = i64_max(q->bytes_in_flight - q->pkt_bytes[slot], 0);
            q->sp_in_flight[sp] = i64_max(q->sp_in_flight[sp] - 1, 0);
            q->time_thresh_losses += 1;
            if (q->sp_oldest_unacked[sp] <= q->pkt_pn[slot]) {
                q->sp_oldest_unacked[sp] = q->pkt_pn[slot] + 1;
            }
        }

        int64_t pbytes = 900 + ((q->rng >> 9) & 300);
        q->pkt_pn[slot] = pn;
        q->pkt_sent_us[slot] = q->now_us;
        q->pkt_bytes[slot] = pbytes;
        q->pkt_state[slot] = PS_IN_FLIGHT;
        q->sp_next_pn[sp] = pn + 1;
        q->sp_in_flight[sp] += 1;
        q->sp_last_ack_elicit_us[sp] = q->now_us;
        q->bytes_in_flight += pbytes;
        q->total_pkts += 1;

        /* Simulate channel: ~5% packet loss, occasional burst loss, ECN-CE marking */
        int64_t r2 = lcg_next(q->rng);
        q->rng = r2;
        int64_t drop_roll = r2 & 127;
        int64_t burst_drop = ((p & 511) >= 400 && (p & 511) <= 403) ? 1 : 0;
        if (drop_roll < 6 || burst_drop) {
            q->pkt_rx[slot] = RX_DROPPED;
        } else {
            q->pkt_rx[slot] = RX_RECVD;
            if (pn > q->sp_peer_largest_rx[sp]) {
                q->sp_peer_largest_rx[sp] = pn;
            }
            if ((r2 & 255) == 13) {
                q->ecn_ce_cnt += 1;
            } else if ((r2 & 1) == 0) {
                q->ect0_cnt += 1;
            } else {
                q->ect1_cnt += 1;
            }
        }

        /* Trigger ACK generation and loss recovery every 3 packets or at space boundaries */
        int64_t at_boundary = (p == INIT_PKTS - 1 || p == HS_PKTS - 1 || p == PKTS_PER_EPOCH - 1) ? 1 : 0;
        if ((p % 3) == 2 || at_boundary) {
            int64_t ack_lat = 22000 + ((q->rng >> 5) & 16383);
            if ((p & 127) == 125) {
                ack_lat += 160000;
            }
            q->now_us += ack_lat;
            process_ack_for_space(q, sp);
        }
    }

    if (cc_mode == CC_NEWRENO) {
        q->newreno_cwnd_sum += q->cwnd;
    } else {
        q->cubic_cwnd_sum += q->cwnd;
    }
    q->h = fnv_step(q->h, q->cwnd);
    q->h = fnv_step(q->h, q->ssthresh);
    q->h = fnv_step(q->h, q->smoothed_rtt);
    q->h = fnv_step(q->h, q->rttvar);
    q->h = fnv_step(q->h, q->min_rtt);
    q->h = fnv_step(q->h, q->pkt_thresh_losses);
    q->h = fnv_step(q->h, q->time_thresh_losses);
    q->h = fnv_step(q->h, q->pto_probes);
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_epochs = scale * EPOCHS_PER_SCALE;

    QuicSim *q = (QuicSim *)calloc(1, sizeof(QuicSim));
    if (!q) {
        return 1;
    }
    q->h = hash64_init();

    for (int64_t ep = 0; ep < n_epochs; ++ep) {
        run_epoch(q, ep);
    }

    q->h = fnv_step(q->h, q->total_pkts);
    q->h = fnv_step(q->h, q->ack_frames);
    q->h = fnv_step(q->h, q->ack_ranges);
    q->h = fnv_step(q->h, q->ack_wire_bytes);
    q->h = fnv_step(q->h, q->acked_pkts);
    q->h = fnv_step(q->h, q->cong_events);
    q->h = fnv_step(q->h, q->newreno_cwnd_sum);
    q->h = fnv_step(q->h, q->cubic_cwnd_sum);

    int64_t ok = (q->ack_decode_ok == q->ack_frames && q->total_pkts == n_epochs * PKTS_PER_EPOCH) ? 1 : 0;
    printf(
        "net_clevernet_quic_ack_loss_recovery scale=%" PRId64 " epochs=%" PRId64
        " packets=%" PRId64 " ack_frames=%" PRId64 " ack_ranges=%" PRId64
        " wire_bytes=%" PRId64 " acked=%" PRId64 " pkt_losses=%" PRId64
        " time_losses=%" PRId64 " pto_probes=%" PRId64 " cong_events=%" PRId64
        " newreno_cwnd_sum=%" PRId64 " cubic_cwnd_sum=%" PRId64
        " srtt_us=%" PRId64 " rttvar_us=%" PRId64 " verify_ok=%" PRId64 "/%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        n_epochs,
        q->total_pkts,
        q->ack_frames,
        q->ack_ranges,
        q->ack_wire_bytes,
        q->acked_pkts,
        q->pkt_thresh_losses,
        q->time_thresh_losses,
        q->pto_probes,
        q->cong_events,
        q->newreno_cwnd_sum,
        q->cubic_cwnd_sum,
        q->smoothed_rtt,
        q->rttvar,
        q->ack_decode_ok,
        q->ack_frames,
        q->h.hi,
        q->h.lo
    );

    free(q);
    return ok ? 0 : 1;
}
