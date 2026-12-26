/*
 * CleverNet Zero-Copy Stream Multiplexer, DRR Ring-Buffer Packet Scheduler,
 * Credit-Based Flow Control, and Castagnoli CRC32C Verification Benchmark (C99).
 *
 * Implements a zero-copy fixed-slot slab pool (256 x 512B slots = 128 KiB),
 * 16 concurrent prioritized streams with per-stream FIFO descriptor rings,
 * Deficit Round-Robin (DRR) scheduling under per-stream and connection-level
 * credit flow control, an egress wire ring, and zero-copy Castagnoli CRC32C
 * (0x82F63B78) verification with periodic 1-bit tamper detection.
 *
 * Bit-exact parity with Pure-Zed (net_clevernet_zero_copy_mux.zed).
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define EPOCHS_PER_SCALE     8
#define TICKS_PER_EPOCH      1024
#define NUM_STREAMS          16
#define STREAM_MASK          15
#define STREAM_Q_CAP         32
#define STREAM_Q_MASK        31
#define NUM_SLOTS            256
#define SLOT_MASK            255
#define SLOT_STRIDE          512
#define SLAB_BYTES           (NUM_SLOTS * SLOT_STRIDE)
#define WIRE_CAP             256
#define WIRE_MASK            255
#define MIN_FRAME_BYTES      32
#define QUANTUM_BYTES        256
#define MAX_DEFICIT          2048
#define INIT_STREAM_CREDIT   1024
#define STREAM_CREDIT_THRESH 512
#define INIT_CONN_CREDIT     4096
#define CONN_CREDIT_THRESH   2048
#define TICK_TX_BUDGET       1536
#define CRC32C_POLY          UINT32_C(0x82F63B78)
#define U32_MASK             INT64_C(0xFFFFFFFF)
#define LCG_MASK             INT64_C(0x7FFFFFFF)

typedef struct {
    int64_t hi;
    int64_t lo;
} Hash64;

typedef struct {
    int64_t frames_in;
    int64_t frames_tx;
    int64_t frames_rx;
    int64_t bytes_tx;
    int64_t bytes_rx;
    int64_t crc_ok;
    int64_t tamper_caught;
    int64_t credit_stalls;
    int64_t credit_grants;
    int64_t drops;
    int64_t err_count;
    Hash64 h;
} MuxStats;

typedef struct {
    int64_t slab[SLAB_BYTES];
    int64_t free_ring[NUM_SLOTS];
    int64_t free_head;
    int64_t free_tail;
    int64_t free_count;

    int64_t desc_stream[NUM_SLOTS];
    int64_t desc_seq[NUM_SLOTS];
    int64_t desc_len[NUM_SLOTS];
    int64_t desc_flags[NUM_SLOTS];
    int64_t desc_crc[NUM_SLOTS];

    int64_t stream_q[NUM_STREAMS * STREAM_Q_CAP];
    int64_t sq_head[NUM_STREAMS];
    int64_t sq_tail[NUM_STREAMS];
    int64_t sq_count[NUM_STREAMS];
    int64_t tx_seq[NUM_STREAMS];
    int64_t rx_seq[NUM_STREAMS];
    int64_t deficit[NUM_STREAMS];
    int64_t send_credit[NUM_STREAMS];
    int64_t recv_pending[NUM_STREAMS];

    int64_t wire_q[WIRE_CAP];
    int64_t wire_head;
    int64_t wire_tail;
    int64_t wire_count;

    int64_t conn_credit;
    int64_t conn_pending;
    int64_t rr_cursor;
    int64_t rng;
} MuxState;

static Hash64 hash64_init(void) {
    Hash64 h;
    h.hi = INT64_C(3421674724);
    h.lo = INT64_C(2216829733);
    return h;
}

static Hash64 fnv_step(Hash64 h, int64_t v) {
    int64_t xlo = h.lo ^ (v & U32_MASK);
    int64_t xhi = h.hi ^ ((v >> 32) & U32_MASK);
    int64_t plo = xlo * INT64_C(435);
    Hash64 r;
    r.hi = (xhi * INT64_C(435) + xlo * INT64_C(256) + (plo >> 32)) & U32_MASK;
    r.lo = plo & U32_MASK;
    return r;
}

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * INT64_C(1103515245) + INT64_C(12345)) & LCG_MASK;
}

static int64_t stream_weight(int64_t sid) {
    if (sid < 4) {
        return 4;
    }
    if (sid < 10) {
        return 2;
    }
    return 1;
}

static void build_crc32c_table(int64_t *tbl) {
    for (int64_t i = 0; i < 256; ++i) {
        int64_t c = i;
        for (int64_t k = 0; k < 8; ++k) {
            if ((c & 1) != 0) {
                c = ((c >> 1) ^ (int64_t)CRC32C_POLY) & U32_MASK;
            } else {
                c = (c >> 1) & U32_MASK;
            }
        }
        tbl[i] = c;
    }
}

static int64_t crc32c_u8(const int64_t *tbl, int64_t crc, int64_t b) {
    int64_t idx = (crc ^ (b & 255)) & 255;
    return ((crc >> 8) ^ tbl[idx]) & U32_MASK;
}

static int64_t crc32c_u32(const int64_t *tbl, int64_t crc, int64_t w) {
    int64_t c1 = crc32c_u8(tbl, crc, w & 255);
    int64_t c2 = crc32c_u8(tbl, c1, (w >> 8) & 255);
    int64_t c3 = crc32c_u8(tbl, c2, (w >> 16) & 255);
    return crc32c_u8(tbl, c3, (w >> 24) & 255);
}

static int64_t crc32c_frame(
    const int64_t *tbl,
    const int64_t *slab,
    int64_t base,
    int64_t sid,
    int64_t seq,
    int64_t len,
    int64_t flags,
    int64_t flip0
) {
    int64_t c = U32_MASK;
    c = crc32c_u32(tbl, c, sid);
    c = crc32c_u32(tbl, c, seq);
    c = crc32c_u32(tbl, c, len);
    c = crc32c_u32(tbl, c, flags);
    for (int64_t k = 0; k < len; ++k) {
        int64_t b = slab[base + k] & 255;
        if (k == 0 && flip0 != 0) {
            b = (b ^ 1) & 255;
        }
        c = crc32c_u8(tbl, c, b);
    }
    return (c ^ U32_MASK) & U32_MASK;
}

static void init_epoch(MuxState *m, int64_t ep) {
    memset(m, 0, sizeof(*m));
    for (int64_t i = 0; i < NUM_SLOTS; ++i) {
        m->free_ring[i] = i;
    }
    m->free_head = 0;
    m->free_tail = 0;
    m->free_count = NUM_SLOTS;
    for (int64_t s = 0; s < NUM_STREAMS; ++s) {
        m->send_credit[s] = INIT_STREAM_CREDIT;
    }
    m->conn_credit = INIT_CONN_CREDIT;
    m->rr_cursor = ep & STREAM_MASK;
    m->rng = lcg_next(INT64_C(135792468) + ep * INT64_C(104729) + 17);
}

static void ingress_tick(MuxState *m, const int64_t *tbl, MuxStats *st) {
    m->rng = lcg_next(m->rng);
    int64_t burst = 1 + ((m->rng >> 12) & 3);
    for (int64_t b = 0; b < burst; ++b) {
        m->rng = lcg_next(m->rng);
        int64_t sid = (m->rng >> 8) & STREAM_MASK;
        m->rng = lcg_next(m->rng);
        int64_t len = MIN_FRAME_BYTES + ((m->rng >> 7) & 255) + ((m->rng >> 15) & 63);
        int64_t flags = (m->rng >> 21) & 7;
        int64_t seed = (m->rng >> 4) & 65535;
        if (m->free_count > 0 && m->sq_count[sid] < STREAM_Q_CAP) {
            int64_t slot_id = m->free_ring[m->free_head & SLOT_MASK];
            m->free_head += 1;
            m->free_count -= 1;
            int64_t seq = m->tx_seq[sid];
            int64_t base = slot_id * SLOT_STRIDE;
            for (int64_t k = 0; k < len; ++k) {
                int64_t val = ((seed + k * 73 + sid * 19 + seq * 7) ^ (k >> 2)) & 255;
                m->slab[base + k] = val;
            }
            int64_t crc = crc32c_frame(tbl, m->slab, base, sid, seq, len, flags, 0);
            m->desc_stream[slot_id] = sid;
            m->desc_seq[slot_id] = seq;
            m->desc_len[slot_id] = len;
            m->desc_flags[slot_id] = flags;
            m->desc_crc[slot_id] = crc;
            m->tx_seq[sid] = seq + 1;

            int64_t qpos = sid * STREAM_Q_CAP + (m->sq_tail[sid] & STREAM_Q_MASK);
            m->stream_q[qpos] = slot_id;
            m->sq_tail[sid] += 1;
            m->sq_count[sid] += 1;
            st->frames_in += 1;
        } else {
            st->drops += 1;
        }
    }
}

static void schedule_drr_tick(MuxState *m, MuxStats *st) {
    int64_t budget = TICK_TX_BUDGET;
    for (int64_t k = 0; k < NUM_STREAMS; ++k) {
        int64_t sid = (m->rr_cursor + k) & STREAM_MASK;
        if (m->sq_count[sid] > 0 && budget > 0) {
            int64_t d = m->deficit[sid] + stream_weight(sid) * QUANTUM_BYTES;
            if (d > MAX_DEFICIT) {
                d = MAX_DEFICIT;
            }
            m->deficit[sid] = d;
            while (m->sq_count[sid] > 0 && budget > 0 && m->wire_count < WIRE_CAP) {
                int64_t qpos = sid * STREAM_Q_CAP + (m->sq_head[sid] & STREAM_Q_MASK);
                int64_t slot_id = m->stream_q[qpos];
                int64_t flen = m->desc_len[slot_id];
                if (m->deficit[sid] < flen || budget < flen) {
                    break;
                }
                if (m->send_credit[sid] < flen || m->conn_credit < flen) {
                    st->credit_stalls += 1;
                    break;
                }
                m->sq_head[sid] += 1;
                m->sq_count[sid] -= 1;
                m->deficit[sid] -= flen;
                m->send_credit[sid] -= flen;
                m->conn_credit -= flen;
                budget -= flen;
                m->wire_q[m->wire_tail & WIRE_MASK] = slot_id;
                m->wire_tail += 1;
                m->wire_count += 1;
                st->frames_tx += 1;
                st->bytes_tx += flen;
            }
            if (m->sq_count[sid] == 0) {
                m->deficit[sid] = 0;
            }
        }
    }
    m->rr_cursor = (m->rr_cursor + 1) & STREAM_MASK;
}

static void egress_verify_tick(MuxState *m, const int64_t *tbl, MuxStats *st) {
    while (m->wire_count > 0) {
        int64_t slot_id = m->wire_q[m->wire_head & WIRE_MASK];
        m->wire_head += 1;
        m->wire_count -= 1;
        int64_t sid = m->desc_stream[slot_id];
        int64_t seq = m->desc_seq[slot_id];
        int64_t flen = m->desc_len[slot_id];
        int64_t flags = m->desc_flags[slot_id];
        int64_t exp_crc = m->desc_crc[slot_id];
        int64_t base = slot_id * SLOT_STRIDE;

        int64_t got_crc = crc32c_frame(tbl, m->slab, base, sid, seq, flen, flags, 0);
        if (got_crc == exp_crc && seq == m->rx_seq[sid]) {
            st->crc_ok += 1;
        } else {
            st->err_count += 1;
        }
        if ((st->frames_rx & 31) == 0) {
            int64_t bad_crc = crc32c_frame(tbl, m->slab, base, sid, seq, flen, flags, 1);
            if (bad_crc != exp_crc) {
                st->tamper_caught += 1;
            } else {
                st->err_count += 1;
            }
        }
        m->rx_seq[sid] += 1;
        st->frames_rx += 1;
        st->bytes_rx += flen;
        m->recv_pending[sid] += flen;
        m->conn_pending += flen;

        m->free_ring[m->free_tail & SLOT_MASK] = slot_id;
        m->free_tail += 1;
        m->free_count += 1;

        st->h = fnv_step(st->h, (sid << 16) | flen);
        st->h = fnv_step(st->h, seq);
        st->h = fnv_step(st->h, got_crc);
    }
}

static void replenish_credits(MuxState *m, MuxStats *st, int64_t force_all) {
    int64_t s_thresh = force_all ? 1 : STREAM_CREDIT_THRESH;
    int64_t c_thresh = force_all ? 1 : CONN_CREDIT_THRESH;
    for (int64_t s = 0; s < NUM_STREAMS; ++s) {
        if (m->recv_pending[s] >= s_thresh) {
            m->send_credit[s] += m->recv_pending[s];
            m->recv_pending[s] = 0;
            st->credit_grants += 1;
        }
    }
    if (m->conn_pending >= c_thresh) {
        m->conn_credit += m->conn_pending;
        m->conn_pending = 0;
        st->credit_grants += 1;
    }
}

static void run_epoch(MuxState *m, const int64_t *tbl, int64_t ep, MuxStats *st) {
    init_epoch(m, ep);
    for (int64_t t = 0; t < TICKS_PER_EPOCH; ++t) {
        ingress_tick(m, tbl, st);
        schedule_drr_tick(m, st);
        egress_verify_tick(m, tbl, st);
        if ((t & 1) == 1) {
            replenish_credits(m, st, 0);
        }
    }
    for (int64_t d = 0; d < 128 && m->free_count < NUM_SLOTS; ++d) {
        replenish_credits(m, st, 1);
        schedule_drr_tick(m, st);
        egress_verify_tick(m, tbl, st);
    }
    if (m->free_count != NUM_SLOTS || m->wire_count != 0) {
        st->err_count += 1;
    }
    st->h = fnv_step(st->h, m->free_count);
    st->h = fnv_step(st->h, m->conn_credit);
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !s[0]) {
        return def_val;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        unsigned char b = (unsigned char)s[i];
        if (b < '0' || b > '9') {
            return def_val;
        }
        int64_t nxt = acc * 10 + (int64_t)(b - '0');
        if (nxt > 1000000) {
            return def_val;
        }
        acc = nxt;
    }
    return acc > 0 ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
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
    int64_t n_epochs = scale * EPOCHS_PER_SCALE;

    int64_t crc_tbl[256];
    build_crc32c_table(crc_tbl);

    MuxState *m = (MuxState *)calloc(1, sizeof(MuxState));
    if (!m) {
        return 1;
    }
    MuxStats st;
    memset(&st, 0, sizeof(st));
    st.h = hash64_init();

    for (int64_t ep = 0; ep < n_epochs; ++ep) {
        run_epoch(m, crc_tbl, ep, &st);
    }

    st.h = fnv_step(st.h, st.frames_tx);
    st.h = fnv_step(st.h, st.frames_rx);
    st.h = fnv_step(st.h, st.bytes_tx);
    st.h = fnv_step(st.h, st.crc_ok);
    st.h = fnv_step(st.h, st.tamper_caught);
    st.h = fnv_step(st.h, st.credit_stalls);
    st.h = fnv_step(st.h, st.credit_grants);
    st.h = fnv_step(st.h, st.drops);

    int64_t ok = (st.err_count == 0 && st.frames_tx == st.frames_rx &&
                  st.frames_tx == st.frames_in && st.bytes_tx == st.bytes_rx &&
                  st.crc_ok == st.frames_rx && st.frames_rx > 0)
                     ? 1
                     : 0;

    printf(
        "net_clevernet_zero_copy_mux scale=%" PRId64 " epochs=%" PRId64
        " streams=%d frames_tx=%" PRId64 " frames_rx=%" PRId64
        " bytes_tx=%" PRId64 " crc_ok=%" PRId64 " tamper_caught=%" PRId64
        " credit_stalls=%" PRId64 " credit_grants=%" PRId64
        " drops=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        n_epochs,
        NUM_STREAMS,
        st.frames_tx,
        st.frames_rx,
        st.bytes_tx,
        st.crc_ok,
        st.tamper_caught,
        st.credit_stalls,
        st.credit_grants,
        st.drops,
        ok,
        (uint32_t)st.h.hi,
        (uint32_t)st.h.lo
    );

    free(m);
    return ok ? 0 : 1;
}
