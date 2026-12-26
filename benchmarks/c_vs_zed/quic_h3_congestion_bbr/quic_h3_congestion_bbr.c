/* QUIC RFC 9002 Loss Recovery + BBRv2 Max-BW/Min-RTT Pacing + HTTP/3 QPACK Dynamic Table Benchmark (C99).
 *
 * Deterministic, pure 64-bit integer fixed-point simulation with bit-exact 64-bit FNV-1a checksums
 * matching quic_h3_congestion_bbr.zed.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    EPOCHS_PER_SCALE = 32,
    STEPS_PER_EPOCH = 2400,
    MSS = 1200,
    INITIAL_CWND = 12000,
    MIN_CWND = 4800,
    SENT_RING = 256,
    SENT_MASK = 255,
    QPACK_SLOTS = 64,
    QPACK_MASK = 63,
    QPACK_MAX_BYTES = 2048,
    QPACK_OVERHEAD = 32,
    MAX_ACK_DELAY_US = 25000,
    GRANULARITY_US = 1000,
    PROBE_RTT_INT_US = 2000000,
    PROBE_RTT_DUR_US = 200000,
    BBR_GAIN_UNIT = 256,
    MODE_STARTUP = 0,
    MODE_DRAIN = 1,
    MODE_PROBE_BW = 2,
    MODE_PROBE_RTT = 3,
    PHASE_DOWN = 0,
    PHASE_CRUISE = 1,
    PHASE_REFILL = 2,
    PHASE_UP = 3
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

static Hash64 fnv_init(void) {
    Hash64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    uint64_t u = (uint64_t)v;
    uint64_t hi = (uint64_t)h.hi;
    uint64_t lo = (uint64_t)h.lo;
    for (int k = 0; k < 8; k++) {
        uint64_t x = lo ^ ((u >> (k * 8)) & 255ULL);
        uint64_t p = x * 435ULL;
        uint64_t nhi = (hi * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & 4294967295ULL;
        hi = nhi;
        lo = p & 4294967295ULL;
    }
    Hash64 out;
    out.hi = (uint32_t)hi;
    out.lo = (uint32_t)lo;
    return out;
}

static int64_t i64_min(int64_t a, int64_t b) { return a < b ? a : b; }
static int64_t i64_max(int64_t a, int64_t b) { return a > b ? a : b; }
static int64_t i64_abs(int64_t a) { return a < 0 ? -a : a; }

/* Deterministic 31-bit LCG (exact match across C99 and Zed). */
static int64_t rng_next(int64_t *seed) {
    int64_t s = (*seed * 1103515245LL + 12345LL) & 2147483647LL;
    *seed = s;
    return s;
}

typedef struct {
    /* RFC 9002 sent-packet ring */
    int64_t sp_pn[SENT_RING];
    int64_t sp_time[SENT_RING];
    int64_t sp_size[SENT_RING];
    int64_t sp_deliv[SENT_RING];
    int64_t sp_deliv_t[SENT_RING];
    int64_t sp_ric[SENT_RING];
    int64_t sp_state[SENT_RING]; /* 0=empty, 1=in-flight, 2=acked, 3=lost */

    /* QPACK dynamic table ring */
    int64_t qt_abs[QPACK_SLOTS];
    int64_t qt_name[QPACK_SLOTS];
    int64_t qt_val[QPACK_SLOTS];
    int64_t qt_sz[QPACK_SLOTS];
    int64_t qt_ref[QPACK_SLOTS];

    /* QPACK frame scratch buffer */
    int64_t fbuf[64];

    /* RFC 9002 state */
    int64_t now_us;
    int64_t next_pn;
    int64_t oldest_unacked;
    int64_t largest_acked;
    int64_t bytes_in_flight;
    int64_t last_ack_eliciting_us;
    int64_t latest_rtt;
    int64_t srtt;
    int64_t rttvar;
    int64_t min_rtt;
    int64_t min_rtt_stamp;
    int64_t pto_count;

    /* BBRv2 state */
    int64_t mode;
    int64_t bw_phase;
    int64_t cwnd;
    int64_t pacing_rate;
    int64_t next_send_us;
    int64_t delivered;
    int64_t delivered_us;
    int64_t round_count;
    int64_t next_round_deliv;
    int64_t full_bw;
    int64_t full_bw_cnt;
    int64_t inflight_hi;
    int64_t inflight_lo;
    int64_t probe_rtt_done_us;
    int64_t cycle_stamp_us;
    int64_t bw0, bw0_r;
    int64_t bw1, bw1_r;
    int64_t bw2, bw2_r;

    /* QPACK state */
    int64_t q_ins_cnt;
    int64_t q_drop_cnt;
    int64_t q_known_rcvd;
    int64_t q_bytes;

    /* Bottleneck channel state */
    int64_t link_bw_bps;
    int64_t base_rtt_us;
    int64_t q_cap_bytes;
    int64_t q_occ_bytes;
    int64_t burst_loss;
    int64_t rng;

    /* Aggregate telemetry */
    int64_t sent_pkts;
    int64_t acked_pkts;
    int64_t lost_pkts;
    int64_t pto_probes;
    int64_t bbr_transitions;
    int64_t qpack_inserts;
    int64_t qpack_evicts;
    int64_t qpack_hits;
    int64_t qpack_bytes;
    int64_t verify_ok;
    int64_t verify_total;
    Hash64 h;
} Sim;

/* Encode a QUIC RFC 9000 Section 16 variable-length integer into buf[pos..]. */
static int64_t encode_quic_varint(int64_t *buf, int64_t pos, int64_t val) {
    if (val < 64) {
        buf[pos] = val & 63;
        return pos + 1;
    } else if (val < 16384) {
        buf[pos] = 64 | ((val >> 8) & 63);
        buf[pos + 1] = val & 255;
        return pos + 2;
    } else {
        buf[pos] = 128 | ((val >> 24) & 63);
        buf[pos + 1] = (val >> 16) & 255;
        buf[pos + 2] = (val >> 8) & 255;
        buf[pos + 3] = val & 255;
        return pos + 4;
    }
}

/* Decode a QUIC variable-length integer from buf[pos..]. */
static int64_t decode_quic_varint(const int64_t *buf, int64_t pos, int64_t *out_pos) {
    int64_t b0 = buf[pos];
    int64_t tag = (b0 >> 6) & 3;
    if (tag == 0) {
        *out_pos = pos + 1;
        return b0 & 63;
    } else if (tag == 1) {
        *out_pos = pos + 2;
        return ((b0 & 63) << 8) | buf[pos + 1];
    } else {
        *out_pos = pos + 4;
        return ((b0 & 63) << 24) | (buf[pos + 1] << 16) | (buf[pos + 2] << 8) | buf[pos + 3];
    }
}

/* Encode a QPACK RFC 9204 prefix integer with prefix width N (6, 7, or 8). */
static int64_t encode_prefix_int(int64_t *buf, int64_t pos, int64_t flags, int64_t prefix_max, int64_t val) {
    if (val < prefix_max) {
        buf[pos] = flags | val;
        return pos + 1;
    }
    buf[pos] = flags | prefix_max;
    int64_t rem = val - prefix_max;
    int64_t p = pos + 1;
    while (rem >= 128 && p < 62) {
        buf[p] = 128 | (rem & 127);
        rem >>= 7;
        p++;
    }
    buf[p] = rem & 127;
    return p + 1;
}

static int64_t decode_prefix_int(const int64_t *buf, int64_t pos, int64_t prefix_max, int64_t *out_pos) {
    int64_t v = buf[pos] & prefix_max;
    if (v < prefix_max) {
        *out_pos = pos + 1;
        return v;
    }
    int64_t p = pos + 1;
    int64_t m = 0;
    int64_t acc = v;
    while (p < 63) {
        int64_t b = buf[p];
        acc += (b & 127) << m;
        p++;
        if ((b & 128) == 0) break;
        m += 7;
    }
    *out_pos = p;
    return acc;
}

/* Update 3-slot windowed max-BW filter (window = 10 BBR rounds). */
static void bw_filter_update(Sim *s, int64_t bw) {
    int64_t r = s->round_count;
    if (bw >= s->bw0 || r - s->bw0_r > 10) {
        s->bw0 = bw; s->bw0_r = r;
        s->bw1 = bw; s->bw1_r = r;
        s->bw2 = bw; s->bw2_r = r;
        return;
    }
    if (bw >= s->bw1) {
        s->bw1 = bw; s->bw1_r = r;
        s->bw2 = bw; s->bw2_r = r;
    } else if (bw >= s->bw2) {
        s->bw2 = bw; s->bw2_r = r;
    }
    if (r - s->bw0_r > 10) {
        s->bw0 = s->bw1; s->bw0_r = s->bw1_r;
        s->bw1 = s->bw2; s->bw1_r = s->bw2_r;
        s->bw2 = bw; s->bw2_r = r;
    } else if (s->bw1_r == s->bw0_r && r - s->bw0_r > 3) {
        s->bw1 = bw; s->bw1_r = r;
        s->bw2 = bw; s->bw2_r = r;
    } else if (s->bw2_r == s->bw1_r && r - s->bw1_r > 5) {
        s->bw2 = bw; s->bw2_r = r;
    }
}

/* QPACK dynamic table lookup + insert + frame encode/decode verification. */
static int64_t qpack_encode_headers(Sim *s) {
    int64_t pos = 0;
    int64_t req_ic = 0;
    int64_t base_ic = s->q_ins_cnt;
    int64_t hdr_hashes[6];

    /* Encode 6 HTTP/3 headers per stream with realistic hot-header locality */
    for (int64_t hi = 0; hi < 6; hi++) {
        int64_t r = rng_next(&s->rng);
        int64_t nh = r & 7;
        int64_t vh = (r >> 3) & 15;
        int64_t entry_sz = 12 + ((r >> 9) & 31) + QPACK_OVERHEAD;
        hdr_hashes[hi] = (nh << 8) | vh;

        /* Search active dynamic table entries */
        int64_t found_abs = -1;
        int64_t active = s->q_ins_cnt - s->q_drop_cnt;
        if (active > QPACK_SLOTS) active = QPACK_SLOTS;
        for (int64_t k = 0; k < active; k++) {
            int64_t idx = (s->q_ins_cnt - 1 - k) & QPACK_MASK;
            if (s->qt_abs[idx] >= s->q_drop_cnt && s->qt_name[idx] == nh && s->qt_val[idx] == vh) {
                found_abs = s->qt_abs[idx];
                s->qt_ref[idx]++;
                s->qpack_hits++;
                break;
            }
        }

        if (found_abs >= 0) {
            if (found_abs + 1 > req_ic) req_ic = found_abs + 1;
            int64_t rel = (base_ic > found_abs) ? (base_ic - 1 - found_abs) : 0;
            pos = encode_prefix_int(s->fbuf, pos, 128, 63, rel);
        } else {
            /* Evict unreferenced oldest entries to make space */
            while (s->q_bytes + entry_sz > QPACK_MAX_BYTES && s->q_drop_cnt < s->q_ins_cnt) {
                int64_t didx = s->q_drop_cnt & QPACK_MASK;
                if (s->qt_ref[didx] > 0) break;
                s->q_bytes -= s->qt_sz[didx];
                s->q_drop_cnt++;
                s->qpack_evicts++;
            }
            if (s->q_bytes + entry_sz <= QPACK_MAX_BYTES && (s->q_ins_cnt - s->q_drop_cnt) < QPACK_SLOTS) {
                int64_t nidx = s->q_ins_cnt & QPACK_MASK;
                s->qt_abs[nidx] = s->q_ins_cnt;
                s->qt_name[nidx] = nh;
                s->qt_val[nidx] = vh;
                s->qt_sz[nidx] = entry_sz;
                s->qt_ref[nidx] = 1;
                s->q_bytes += entry_sz;
                s->q_ins_cnt++;
                s->qpack_inserts++;
                if (s->q_ins_cnt > req_ic) req_ic = s->q_ins_cnt;
                pos = encode_prefix_int(s->fbuf, pos, 192, 31, s->q_ins_cnt - 1);
            } else {
                /* Literal field line without dynamic insert */
                pos = encode_prefix_int(s->fbuf, pos, 32, 15, nh);
                pos = encode_prefix_int(s->fbuf, pos, 0, 127, vh);
            }
        }
    }

    /* Encode HTTP/3 HEADERS frame length + QPACK RIC varint and round-trip verify */
    int64_t vpos = pos;
    int64_t end_pos = encode_quic_varint(s->fbuf, vpos, req_ic);
    int64_t dec_pos = 0;
    int64_t dec_ric = decode_quic_varint(s->fbuf, vpos, &dec_pos);

    int64_t p0_out = 0;
    int64_t p0_max = ((s->fbuf[0] & 192) == 192) ? 31 : (((s->fbuf[0] & 128) != 0) ? 63 : 15);
    int64_t p0_val = decode_prefix_int(s->fbuf, 0, p0_max, &p0_out);
    s->verify_total++;
    if (dec_ric == req_ic && dec_pos == end_pos && p0_out > 0 && p0_val >= 0) {
        s->verify_ok++;
    }
    s->qpack_bytes += end_pos;

    int64_t mix = end_pos * 131 + req_ic * 17 + hdr_hashes[0] + hdr_hashes[5];
    s->h = fnv_step(s->h, mix);
    return req_ic;
}

/* Release QPACK dynamic table references when QUIC acknowledges packets up to max_ric. */
static void qpack_ack_ric(Sim *s, int64_t max_ric) {
    if (max_ric <= s->q_known_rcvd) return;
    int64_t lo = s->q_drop_cnt;
    int64_t hi = i64_min(max_ric, s->q_ins_cnt);
    for (int64_t a = lo; a < hi; a++) {
        int64_t idx = a & QPACK_MASK;
        if (s->qt_abs[idx] == a && s->qt_ref[idx] > 0) {
            s->qt_ref[idx]--;
        }
    }
    s->q_known_rcvd = max_ric;
}

/* BBRv2 pacing & cwnd gain helper + state transitions. */
static void bbrv2_update_model(Sim *s, int64_t newly_acked, int64_t newly_lost, int64_t round_start) {
    int64_t max_bw = i64_max(s->bw0, 120000);
    int64_t bdp = (max_bw * s->min_rtt) / 1000000;
    if (bdp < MIN_CWND) bdp = MIN_CWND;

    /* Check loss rate threshold (2%) */
    int64_t loss_event = (newly_lost > 0 && newly_lost * 50 >= i64_max(newly_acked + newly_lost, MSS));
    if (loss_event) {
        int64_t new_lo = (s->inflight_lo * 7) / 10;
        if (new_lo < MIN_CWND) new_lo = MIN_CWND;
        s->inflight_lo = new_lo;
        if (s->mode == MODE_STARTUP || (s->mode == MODE_PROBE_BW && s->bw_phase == PHASE_UP)) {
            s->inflight_hi = i64_max(MIN_CWND, (s->bytes_in_flight * 85) / 100);
        }
    }

    /* Mode transitions */
    if (s->mode == MODE_STARTUP) {
        if (round_start) {
            if (max_bw * 100 >= s->full_bw * 125) {
                s->full_bw = max_bw;
                s->full_bw_cnt = 0;
            } else {
                s->full_bw_cnt++;
            }
            if (s->full_bw_cnt >= 3 || loss_event) {
                s->mode = MODE_DRAIN;
                s->bbr_transitions++;
            }
        }
    } else if (s->mode == MODE_DRAIN) {
        if (s->bytes_in_flight <= bdp) {
            s->mode = MODE_PROBE_BW;
            s->bw_phase = PHASE_CRUISE;
            s->cycle_stamp_us = s->now_us;
            s->bbr_transitions++;
        }
    } else if (s->mode == MODE_PROBE_BW) {
        if (s->now_us - s->min_rtt_stamp >= PROBE_RTT_INT_US) {
            s->mode = MODE_PROBE_RTT;
            s->probe_rtt_done_us = s->now_us + PROBE_RTT_DUR_US;
            s->bbr_transitions++;
        } else if (s->bw_phase == PHASE_DOWN) {
            if (s->bytes_in_flight <= bdp || round_start) {
                s->bw_phase = PHASE_CRUISE;
                s->cycle_stamp_us = s->now_us;
                s->bbr_transitions++;
            }
        } else if (s->bw_phase == PHASE_CRUISE) {
            if (s->now_us - s->cycle_stamp_us >= i64_max(s->min_rtt * 4, 40000)) {
                s->bw_phase = PHASE_REFILL;
                s->cycle_stamp_us = s->now_us;
                s->bbr_transitions++;
            }
        } else if (s->bw_phase == PHASE_REFILL) {
            if (round_start) {
                s->bw_phase = PHASE_UP;
                s->cycle_stamp_us = s->now_us;
                s->bbr_transitions++;
            }
        } else {
            /* PHASE_UP */
            if (loss_event || s->bytes_in_flight >= (bdp * 5) / 4) {
                s->bw_phase = PHASE_DOWN;
                s->cycle_stamp_us = s->now_us;
                s->bbr_transitions++;
            }
        }
    } else {
        /* MODE_PROBE_RTT */
        if (s->now_us >= s->probe_rtt_done_us) {
            s->min_rtt_stamp = s->now_us;
            s->mode = MODE_PROBE_BW;
            s->bw_phase = PHASE_CRUISE;
            s->cycle_stamp_us = s->now_us;
            s->bbr_transitions++;
        }
    }

    /* Compute pacing_gain and cwnd_gain (fixed-point / 256) */
    int64_t pg = BBR_GAIN_UNIT;
    int64_t cg = 512;
    if (s->mode == MODE_STARTUP) {
        pg = 710;
        cg = 512;
    } else if (s->mode == MODE_DRAIN) {
        pg = 90;
        cg = 512;
    } else if (s->mode == MODE_PROBE_RTT) {
        pg = 256;
        cg = 128;
    } else {
        if (s->bw_phase == PHASE_DOWN) pg = 230;
        else if (s->bw_phase == PHASE_UP) pg = 320;
        else pg = 256;
        cg = 512;
    }

    int64_t pr = (max_bw * pg) / BBR_GAIN_UNIT;
    pr = (pr * 99) / 100;
    if (pr < 64000) pr = 64000;
    s->pacing_rate = pr;

    int64_t target_cwnd = (bdp * cg) / BBR_GAIN_UNIT;
    if (s->mode == MODE_PROBE_RTT) {
        target_cwnd = i64_max(MIN_CWND, bdp / 2);
    } else {
        int64_t hi_cap = (s->inflight_hi * 85) / 100;
        if (s->inflight_hi < 100000000 && s->bw_phase != PHASE_UP) {
            target_cwnd = i64_min(target_cwnd, i64_max(MIN_CWND, hi_cap));
        }
        if (s->inflight_lo < 100000000) {
            target_cwnd = i64_min(target_cwnd, i64_max(MIN_CWND, s->inflight_lo));
        }
    }
    if (target_cwnd < MIN_CWND) target_cwnd = MIN_CWND;
    if (target_cwnd > 2097152) target_cwnd = 2097152;
    s->cwnd = target_cwnd;

    /* Slowly relax inflight_lo during clean cruise/up */
    if (!loss_event && round_start && s->inflight_lo < 100000000) {
        s->inflight_lo = i64_min(100000000, s->inflight_lo + MSS * 2);
    }
}

/* Process an ACK arrival + RFC 9002 loss detection. */
static void on_ack_and_loss(Sim *s, int64_t step) {
    int64_t ack_delay = rng_next(&s->rng) & 4095;
    int64_t newly_acked = 0;
    int64_t newly_lost = 0;
    int64_t max_ric = 0;
    int64_t round_start = 0;
    int64_t acked_largest_now = 0;

    /* Periodic brief path blackout triggers RFC 9002 PTO probes */
    int64_t blackout = ((step & 511) >= 448) ? 1 : 0;

    /* Drain bottleneck queue according to elapsed time */
    int64_t q_delay_us = (s->q_occ_bytes * 1000000) / i64_max(s->link_bw_bps, 64000);
    int64_t eff_rtt = s->base_rtt_us + q_delay_us + ack_delay;

    int64_t scan_end = s->next_pn;
    int64_t scan_start = s->oldest_unacked;
    if (scan_end - scan_start > SENT_RING - 1) {
        scan_start = scan_end - (SENT_RING - 1);
    }

    /* 1. Deliver packets whose flight time has elapsed (with Gilbert-Elliott burst drop) */
    if (!blackout) {
        for (int64_t pn = scan_start; pn < scan_end; pn++) {
            int64_t idx = pn & SENT_MASK;
            if (s->sp_state[idx] != 1 || s->sp_pn[idx] != pn) continue;
            if (s->now_us - s->sp_time[idx] < eff_rtt) continue;

            int64_t r = rng_next(&s->rng) & 1023;
            int64_t drop_thresh = s->burst_loss ? 420 : (s->q_occ_bytes > (s->q_cap_bytes * 3) / 4 ? 180 : 32);
            if (r < drop_thresh) {
                s->burst_loss = (r & 3) != 0 ? 1 : 0;
                continue;
            }
            s->burst_loss = 0;

            /* Acknowledge packet */
            s->sp_state[idx] = 2;
            int64_t sz = s->sp_size[idx];
            s->bytes_in_flight = i64_max(0, s->bytes_in_flight - sz);
            s->q_occ_bytes = i64_max(0, s->q_occ_bytes - sz);
            s->delivered += sz;
            s->delivered_us = s->now_us;
            newly_acked += sz;
            s->acked_pkts++;
            if (s->sp_ric[idx] > max_ric) max_ric = s->sp_ric[idx];

            if (pn > s->largest_acked) {
                s->largest_acked = pn;
                acked_largest_now = 1;
                int64_t sample_rtt = i64_max(1000, s->now_us - s->sp_time[idx]);
                s->latest_rtt = sample_rtt;
                if (sample_rtt < s->min_rtt) {
                    s->min_rtt = sample_rtt;
                    s->min_rtt_stamp = s->now_us;
                }
                int64_t adj_rtt = sample_rtt;
                if (sample_rtt >= s->min_rtt + ack_delay) {
                    adj_rtt = sample_rtt - i64_min(ack_delay, MAX_ACK_DELAY_US);
                }
                if (s->srtt == 0) {
                    s->srtt = sample_rtt;
                    s->rttvar = sample_rtt / 2;
                } else {
                    int64_t diff = i64_abs(s->srtt - adj_rtt);
                    s->rttvar = (3 * s->rttvar + diff) / 4;
                    s->srtt = (7 * s->srtt + adj_rtt) / 8;
                }
            }

            /* Delivery rate sample for BBRv2 */
            int64_t dt = i64_max(1000, s->now_us - s->sp_deliv_t[idx]);
            int64_t dd = i64_max(sz, s->delivered - s->sp_deliv[idx]);
            int64_t bw_sample = (dd * 1000000) / dt;
            bw_filter_update(s, bw_sample);

            if (s->sp_deliv[idx] >= s->next_round_deliv) {
                s->next_round_deliv = s->delivered;
                s->round_count++;
                round_start = 1;
            }
        }
    }

    /* 2. RFC 9002 Loss Detection (kPacketThreshold = 3, kTimeThreshold = 9/8) */
    int64_t loss_delay = i64_max((9 * i64_max(s->latest_rtt, s->srtt)) / 8, GRANULARITY_US);
    for (int64_t pn = scan_start; pn < s->largest_acked; pn++) {
        int64_t idx = pn & SENT_MASK;
        if (s->sp_state[idx] != 1 || s->sp_pn[idx] != pn) continue;
        int64_t pkt_thresh = (s->largest_acked - pn) >= 3;
        int64_t time_thresh = (s->now_us - s->sp_time[idx]) >= loss_delay;
        if (pkt_thresh || time_thresh) {
            s->sp_state[idx] = 3;
            int64_t sz = s->sp_size[idx];
            s->bytes_in_flight = i64_max(0, s->bytes_in_flight - sz);
            s->q_occ_bytes = i64_max(0, s->q_occ_bytes - sz);
            newly_lost += sz;
            s->lost_pkts++;
        }
    }

    /* Advance oldest_unacked */
    while (s->oldest_unacked < s->next_pn) {
        int64_t idx = s->oldest_unacked & SENT_MASK;
        if (s->sp_state[idx] == 1 && s->sp_pn[idx] == s->oldest_unacked) break;
        s->oldest_unacked++;
    }

    if (max_ric > 0) {
        qpack_ack_ric(s, max_ric);
    }

    /* PTO check */
    int64_t pto = s->srtt + i64_max(4 * s->rttvar, GRANULARITY_US) + MAX_ACK_DELAY_US;
    if (s->bytes_in_flight > 0 && s->now_us - s->last_ack_eliciting_us >= pto) {
        s->pto_probes++;
        s->pto_count++;
        s->last_ack_eliciting_us = s->now_us;
    } else if (acked_largest_now) {
        s->pto_count = 0;
    }

    if (newly_acked > 0 || newly_lost > 0) {
        bbrv2_update_model(s, newly_acked, newly_lost, round_start);
    }
}

static void init_epoch(Sim *s, int64_t ep) {
    for (int64_t i = 0; i < SENT_RING; i++) {
        s->sp_pn[i] = -1;
        s->sp_time[i] = 0;
        s->sp_size[i] = 0;
        s->sp_deliv[i] = 0;
        s->sp_deliv_t[i] = 0;
        s->sp_ric[i] = 0;
        s->sp_state[i] = 0;
    }
    for (int64_t i = 0; i < QPACK_SLOTS; i++) {
        s->qt_abs[i] = -1;
        s->qt_name[i] = 0;
        s->qt_val[i] = 0;
        s->qt_sz[i] = 0;
        s->qt_ref[i] = 0;
    }
    s->now_us = 10000;
    s->next_pn = 1;
    s->oldest_unacked = 1;
    s->largest_acked = 0;
    s->bytes_in_flight = 0;
    s->last_ack_eliciting_us = 10000;
    s->latest_rtt = 20000 + (ep & 7) * 5000;
    s->srtt = s->latest_rtt;
    s->rttvar = s->latest_rtt / 2;
    s->min_rtt = s->latest_rtt;
    s->min_rtt_stamp = 10000;
    s->pto_count = 0;

    s->mode = MODE_STARTUP;
    s->bw_phase = PHASE_CRUISE;
    s->cwnd = INITIAL_CWND;
    s->pacing_rate = 1000000;
    s->next_send_us = 10000;
    s->delivered = 0;
    s->delivered_us = 10000;
    s->round_count = 0;
    s->next_round_deliv = 0;
    s->full_bw = 0;
    s->full_bw_cnt = 0;
    s->inflight_hi = 100000000;
    s->inflight_lo = 100000000;
    s->probe_rtt_done_us = 0;
    s->cycle_stamp_us = 10000;
    s->bw0 = 500000; s->bw0_r = 0;
    s->bw1 = 500000; s->bw1_r = 0;
    s->bw2 = 500000; s->bw2_r = 0;

    s->q_ins_cnt = 0;
    s->q_drop_cnt = 0;
    s->q_known_rcvd = 0;
    s->q_bytes = 0;

    s->link_bw_bps = 2500000 + ((ep * 7919) & 15) * 500000;
    s->base_rtt_us = 14000 + ((ep * 104729) & 7) * 6000;
    s->q_cap_bytes = 32768 + ((ep * 31) & 7) * 16384;
    s->q_occ_bytes = 0;
    s->burst_loss = 0;
    s->rng = (123456789LL + ep * 2654435761LL) & 2147483647LL;
}

static void run_epoch(Sim *s, int64_t ep) {
    init_epoch(s, ep);
    for (int64_t step = 0; step < STEPS_PER_EPOCH; step++) {
        /* Dynamic mid-epoch bandwidth shift */
        if (step == STEPS_PER_EPOCH / 2) {
            s->link_bw_bps = (ep & 1) == 0 ? (s->link_bw_bps * 3) / 2 : (s->link_bw_bps * 2) / 3;
        }
        s->now_us += 1500 + (rng_next(&s->rng) & 1023);

        /* Send up to 4 paced packets while cwnd allows */
        for (int64_t burst = 0; burst < 4; burst++) {
            if (s->bytes_in_flight + MSS > s->cwnd) break;
            if (s->now_us < s->next_send_us) break;
            if (s->next_pn - s->oldest_unacked >= SENT_RING - 2) break;

            int64_t ric = ((s->next_pn & 3) == 0) ? qpack_encode_headers(s) : 0;
            int64_t pkt_sz = MSS + (rng_next(&s->rng) & 255);
            int64_t pn = s->next_pn;
            int64_t idx = pn & SENT_MASK;
            s->sp_pn[idx] = pn;
            s->sp_time[idx] = s->now_us;
            s->sp_size[idx] = pkt_sz;
            s->sp_deliv[idx] = s->delivered;
            s->sp_deliv_t[idx] = s->delivered_us;
            s->sp_ric[idx] = ric;
            s->sp_state[idx] = 1;
            s->next_pn = pn + 1;
            s->bytes_in_flight += pkt_sz;
            s->q_occ_bytes = i64_min(s->q_cap_bytes, s->q_occ_bytes + pkt_sz);
            s->last_ack_eliciting_us = s->now_us;
            s->sent_pkts++;

            int64_t pace_dt = (pkt_sz * 1000000) / i64_max(s->pacing_rate, 64000);
            s->next_send_us = i64_max(s->now_us, s->next_send_us) + pace_dt;
        }

        on_ack_and_loss(s, step);

        if ((step & 63) == 63) {
            s->h = fnv_step(s->h, s->cwnd);
            s->h = fnv_step(s->h, s->pacing_rate);
            s->h = fnv_step(s->h, s->srtt);
            s->h = fnv_step(s->h, s->mode * 16 + s->bw_phase);
        }
    }
}

static int64_t parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            long v = strtol(argv[i + 1], NULL, 10);
            if (v > 0 && v <= 1000000) return (int64_t)v;
        } else if (argv[i][0] != '-') {
            long v = strtol(argv[i], NULL, 10);
            if (v > 0 && v <= 1000000) return (int64_t)v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t n_epochs = scale * EPOCHS_PER_SCALE;
    Sim *s = (Sim *)calloc(1, sizeof(Sim));
    if (!s) return 1;
    s->h = fnv_init();

    for (int64_t ep = 0; ep < n_epochs; ep++) {
        run_epoch(s, ep);
    }

    s->h = fnv_step(s->h, s->sent_pkts);
    s->h = fnv_step(s->h, s->acked_pkts);
    s->h = fnv_step(s->h, s->lost_pkts);
    s->h = fnv_step(s->h, s->pto_probes);
    s->h = fnv_step(s->h, s->bbr_transitions);
    s->h = fnv_step(s->h, s->qpack_inserts);
    s->h = fnv_step(s->h, s->qpack_evicts);
    s->h = fnv_step(s->h, s->qpack_hits);
    s->h = fnv_step(s->h, s->qpack_bytes);

    int ok = (s->verify_ok == s->verify_total && s->verify_total > 0);
    printf(
        "quic_h3_congestion_bbr scale=%" PRId64 " epochs=%" PRId64
        " sent=%" PRId64 " acked=%" PRId64 " lost=%" PRId64 " pto=%" PRId64
        " bbr_trans=%" PRId64 " qpack_ins=%" PRId64 " qpack_evict=%" PRId64
        " qpack_hits=%" PRId64 " qpack_bytes=%" PRId64
        " verify_ok=%" PRId64 "/%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        n_epochs,
        s->sent_pkts,
        s->acked_pkts,
        s->lost_pkts,
        s->pto_probes,
        s->bbr_transitions,
        s->qpack_inserts,
        s->qpack_evicts,
        s->qpack_hits,
        s->qpack_bytes,
        s->verify_ok,
        s->verify_total,
        s->h.hi,
        s->h.lo
    );

    free(s);
    return ok ? 0 : 1;
}
