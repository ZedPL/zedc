/*
 * High-Frequency Financial Limit Order Book (LOB) Matching Engine Benchmark (C99).
 *
 * Flat-arena price-level queues (1024 ticks x 2 sides), intrusive FIFO doubly-linked
 * price-time priority matching, and deterministic limit/market/cancel/modify stream
 * of N * 16384 events (1x: N=1, 8x: N=8). Prints fills, traded volume, VWAP, spread,
 * cancels, modifies, resting order count, and 64-bit FNV-1a checksum.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    EVENTS_BASE = 16384,
    SEED_PER_SIDE = 64,
    NUM_TICKS = 1024,
    TICK_MASK = 1023,
    TICK_SHIFT = 10,
    BASE_PRICE = 10000,
    MID_INIT = 512,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    LCG_MOD = 2147483647
};

static const uint64_t FNV64_OFFSET = 0xcbf29ce484222325ULL;
static const uint64_t FNV64_PRIME = 0x00000100000001b3ULL;

typedef struct {
    int64_t *ord;
    int64_t *lvl;
    int64_t best_bid;
    int64_t best_ask;
    int64_t next_oid;
    int64_t fills;
    int64_t traded_vol;
    int64_t notional;
    int64_t cancels;
    int64_t modifies;
    uint64_t hash;
} LobBook;

static int64_t lcg_next(int64_t s) {
    return (s * (int64_t)LCG_MUL + (int64_t)LCG_INC) % (int64_t)LCG_MOD;
}

static int64_t clamp_tick(int64_t t, int64_t lo, int64_t hi) {
    if (t < lo) return lo;
    if (t > hi) return hi;
    return t;
}

static uint64_t fnv64_u32(uint64_t h, int64_t v) {
    h ^= (uint64_t)(uint32_t)v;
    return h * FNV64_PRIME;
}

static int64_t scan_best_bid(const int64_t *lvl, int64_t from_tick) {
    for (int64_t t = from_tick; t >= 0; t--) {
        if (lvl[t * 4] != -1) return t;
    }
    return -1;
}

static int64_t scan_best_ask(const int64_t *lvl, int64_t from_tick) {
    for (int64_t t = from_tick; t < NUM_TICKS; t++) {
        if (lvl[(NUM_TICKS + t) * 4] != -1) return t;
    }
    return NUM_TICKS;
}

static void unlink_order(LobBook *b, int64_t oid) {
    int64_t base = oid * 4;
    int64_t lidx = b->ord[base];
    int64_t qty = b->ord[base + 1];
    int64_t nxt = b->ord[base + 2];
    int64_t prv = b->ord[base + 3];
    int64_t lbase = lidx * 4;

    if (prv != -1) {
        b->ord[prv * 4 + 2] = nxt;
    } else {
        b->lvl[lbase] = nxt;
    }
    if (nxt != -1) {
        b->ord[nxt * 4 + 3] = prv;
    } else {
        b->lvl[lbase + 1] = prv;
    }

    b->lvl[lbase + 2] -= qty;
    b->lvl[lbase + 3] -= 1;
    b->ord[base + 1] = 0;
    b->ord[base + 2] = -1;
    b->ord[base + 3] = -1;

    if (b->lvl[lbase] == -1) {
        int64_t side = lidx >> TICK_SHIFT;
        int64_t tick = lidx & TICK_MASK;
        if (side == 0 && tick == b->best_bid) {
            b->best_bid = scan_best_bid(b->lvl, tick - 1);
        } else if (side == 1 && tick == b->best_ask) {
            b->best_ask = scan_best_ask(b->lvl, tick + 1);
        }
    }
}

static void enqueue_order(LobBook *b, int64_t oid, int64_t side, int64_t tick, int64_t qty) {
    int64_t lidx = side * NUM_TICKS + tick;
    int64_t lbase = lidx * 4;
    int64_t base = oid * 4;
    int64_t old_tail = b->lvl[lbase + 1];

    b->ord[base] = lidx;
    b->ord[base + 1] = qty;
    b->ord[base + 2] = -1;
    b->ord[base + 3] = old_tail;

    if (old_tail != -1) {
        b->ord[old_tail * 4 + 2] = oid;
    } else {
        b->lvl[lbase] = oid;
    }
    b->lvl[lbase + 1] = oid;
    b->lvl[lbase + 2] += qty;
    b->lvl[lbase + 3] += 1;

    if (side == 0 && tick > b->best_bid) {
        b->best_bid = tick;
    } else if (side == 1 && tick < b->best_ask) {
        b->best_ask = tick;
    }
}

static int64_t match_order(LobBook *b, int64_t side, int64_t limit_tick, int64_t qty, int is_market) {
    int64_t rem = qty;
    while (rem > 0) {
        int64_t match_tick = 0;
        int64_t lidx = 0;
        if (side == 0) {
            if (b->best_ask >= NUM_TICKS) break;
            if (!is_market && b->best_ask > limit_tick) break;
            match_tick = b->best_ask;
            lidx = NUM_TICKS + match_tick;
        } else {
            if (b->best_bid < 0) break;
            if (!is_market && b->best_bid < limit_tick) break;
            match_tick = b->best_bid;
            lidx = match_tick;
        }
        int64_t lbase = lidx * 4;
        int64_t maker = b->lvl[lbase];
        int64_t mbase = maker * 4;
        int64_t mqty = b->ord[mbase + 1];
        int64_t fqty = (rem < mqty) ? rem : mqty;

        b->fills += 1;
        b->traded_vol += fqty;
        b->notional += fqty * (BASE_PRICE + match_tick);
        b->hash = fnv64_u32(b->hash, maker * 65536 + match_tick * 64 + fqty);
        rem -= fqty;

        if (fqty == mqty) {
            int64_t nxt = b->ord[mbase + 2];
            b->ord[mbase + 1] = 0;
            b->ord[mbase + 2] = -1;
            b->ord[mbase + 3] = -1;
            b->lvl[lbase] = nxt;
            if (nxt != -1) {
                b->ord[nxt * 4 + 3] = -1;
            } else {
                b->lvl[lbase + 1] = -1;
            }
            b->lvl[lbase + 2] -= fqty;
            b->lvl[lbase + 3] -= 1;
            if (nxt == -1) {
                if (side == 0) {
                    b->best_ask = scan_best_ask(b->lvl, match_tick + 1);
                } else {
                    b->best_bid = scan_best_bid(b->lvl, match_tick - 1);
                }
            }
        } else {
            b->ord[mbase + 1] = mqty - fqty;
            b->lvl[lbase + 2] -= fqty;
        }
    }
    return rem;
}

static void seed_book(LobBook *b) {
    for (int64_t i = 0; i < SEED_PER_SIDE; i++) {
        int64_t btick = MID_INIT - 1 - (i % 16);
        int64_t bqty = 10 + ((i * 7) % 41);
        enqueue_order(b, i, 0, btick, bqty);
    }
    for (int64_t i = 0; i < SEED_PER_SIDE; i++) {
        int64_t atick = MID_INIT + 1 + (i % 16);
        int64_t aqty = 10 + ((i * 11) % 41);
        enqueue_order(b, SEED_PER_SIDE + i, 1, atick, aqty);
    }
    b->next_oid = SEED_PER_SIDE * 2;
}

static void process_events(LobBook *b, int64_t n_events, int64_t scale) {
    int64_t rng = 987654321 + scale * 104729;
    int64_t fair_tick = MID_INIT;

    for (int64_t e = 0; e < n_events; e++) {
        int64_t r1 = lcg_next(rng);
        int64_t r2 = lcg_next(r1);
        int64_t r3 = lcg_next(r2);
        rng = r3;

        if ((e & 7) == 0) {
            fair_tick = clamp_tick(fair_tick + (r1 % 3) - 1, 64, NUM_TICKS - 65);
        }

        int64_t kind = (r1 / 16) % 100;
        int64_t side = r1 & 1;

        if (kind < 55) {
            int64_t qty = 1 + (r2 % 50);
            int64_t raw_off = (r3 % 25) - 12;
            int64_t tick = (side == 0) ? (fair_tick - 2 + raw_off) : (fair_tick + 2 + raw_off);
            tick = clamp_tick(tick, 1, NUM_TICKS - 2);
            int64_t rem = match_order(b, side, tick, qty, 0);
            if (rem > 0) {
                enqueue_order(b, b->next_oid, side, tick, rem);
            }
            b->next_oid += 1;
        } else if (kind < 70) {
            int64_t qty = 1 + (r2 % 40);
            (void)match_order(b, side, 0, qty, 1);
        } else if (kind < 85) {
            int64_t win = (b->next_oid < 512) ? b->next_oid : 512;
            int64_t oid = b->next_oid - 1 - (r2 % win);
            int64_t oqty = b->ord[oid * 4 + 1];
            if (oqty > 0) {
                int64_t lidx = b->ord[oid * 4];
                unlink_order(b, oid);
                b->cancels += 1;
                b->hash = fnv64_u32(b->hash, oid * 4096 + lidx + oqty);
            }
        } else {
            int64_t win = (b->next_oid < 512) ? b->next_oid : 512;
            int64_t oid = b->next_oid - 1 - (r2 % win);
            int64_t oqty = b->ord[oid * 4 + 1];
            if (oqty > 0) {
                int64_t lidx = b->ord[oid * 4];
                int64_t oside = lidx >> TICK_SHIFT;
                int64_t otick = lidx & TICK_MASK;
                int64_t ntick = clamp_tick(otick + (r3 % 5) - 2, 1, NUM_TICKS - 2);
                int64_t nqty = 1 + ((r3 / 8) % 50);
                b->modifies += 1;
                b->hash = fnv64_u32(b->hash, oid * 4096 + ntick * 64 + nqty);
                if (ntick == otick && nqty <= oqty) {
                    b->ord[oid * 4 + 1] = nqty;
                    b->lvl[lidx * 4 + 2] -= (oqty - nqty);
                } else {
                    unlink_order(b, oid);
                    int64_t rem = match_order(b, oside, ntick, nqty, 0);
                    if (rem > 0) {
                        enqueue_order(b, oid, oside, ntick, rem);
                    }
                }
            }
        }
    }
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !*s) return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return def_val;
        acc = acc * 10 + (int64_t)(*p - '0');
    }
    return (acc > 0) ? acc : def_val;
}

int main(int argc, char **argv) {
    int64_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int64_t n_events = scale * EVENTS_BASE;
    int64_t max_orders = SEED_PER_SIDE * 2 + n_events;

    LobBook b;
    b.ord = (int64_t *)malloc((size_t)(max_orders * 4) * sizeof(int64_t));
    b.lvl = (int64_t *)malloc((size_t)(NUM_TICKS * 2 * 4) * sizeof(int64_t));
    if (!b.ord || !b.lvl) {
        free(b.ord);
        free(b.lvl);
        return 1;
    }

    for (int64_t i = 0; i < max_orders * 4; i++) {
        b.ord[i] = 0;
    }
    for (int64_t i = 0; i < NUM_TICKS * 2; i++) {
        b.lvl[i * 4] = -1;
        b.lvl[i * 4 + 1] = -1;
        b.lvl[i * 4 + 2] = 0;
        b.lvl[i * 4 + 3] = 0;
    }
    b.best_bid = -1;
    b.best_ask = NUM_TICKS;
    b.next_oid = 0;
    b.fills = 0;
    b.traded_vol = 0;
    b.notional = 0;
    b.cancels = 0;
    b.modifies = 0;
    b.hash = FNV64_OFFSET;

    seed_book(&b);
    process_events(&b, n_events, scale);

    b.hash = fnv64_u32(b.hash, b.best_bid + 1);
    b.hash = fnv64_u32(b.hash, b.best_ask);
    b.hash = fnv64_u32(b.hash, b.fills);
    b.hash = fnv64_u32(b.hash, b.cancels);
    b.hash = fnv64_u32(b.hash, b.modifies);

    int64_t resting_orders = 0;
    for (int64_t i = 0; i < NUM_TICKS * 2; i++) {
        int64_t tq = b.lvl[i * 4 + 2];
        if (tq > 0) {
            int64_t oc = b.lvl[i * 4 + 3];
            resting_orders += oc;
            b.hash = fnv64_u32(b.hash, i * 65536 + tq);
            b.hash = fnv64_u32(b.hash, oc);
        }
    }

    double vwap = (b.traded_vol > 0) ? ((double)b.notional / ((double)b.traded_vol * 100.0)) : 0.0;
    int64_t vwap_e6 = (int64_t)floor(vwap * 1000000.0 + 0.5);
    int64_t vwap_whole = vwap_e6 / 1000000;
    int64_t vwap_frac = vwap_e6 % 1000000;
    int64_t spread = (b.best_bid >= 0 && b.best_ask < NUM_TICKS) ? (b.best_ask - b.best_bid) : -1;

    printf("orderbook_lob scale=%lld events=%lld ticks=%d\n",
           (long long)scale, (long long)n_events, NUM_TICKS);
    printf("fills=%lld volume=%lld vwap=%lld.%06lld spread=%lld cancels=%lld modifies=%lld "
           "resting=%lld fnv64=%016llx\n",
           (long long)b.fills, (long long)b.traded_vol,
           (long long)vwap_whole, (long long)vwap_frac,
           (long long)spread, (long long)b.cancels, (long long)b.modifies,
           (long long)resting_orders, (unsigned long long)b.hash);

    free(b.ord);
    free(b.lvl);
    return 0;
}
