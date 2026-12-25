#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    NUM_ANCHORS = 512,
    PRIM_ANCHORS = 224,
    SEC_ANCHORS = 128,
    WINDOW_W = 64,
    MAX_DIST_R = 5000,
    MAX_DIST_Q = 5000,
    BAND_BW = 500,
    MAX_SKIP = 25,
    SCORE_MULT = 4,
    MIN_CHAIN_SCORE = 120,
    MAX_CHAINS = 4,
    READS_BASE = 64
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static uint32_t xorshift32(uint32_t s) {
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return s;
}

static Fnv64 fnv_u32(Fnv64 h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        uint64_t lo1 = (uint64_t)(h.lo ^ ((v >> (k * 8)) & 255u));
        uint64_t tlo = lo1 * 435ULL;
        uint64_t nhi = ((uint64_t)h.hi * 435ULL + lo1 * 256ULL + (tlo >> 32)) & 0xffffffffULL;
        h.hi = (uint32_t)nhi;
        h.lo = (uint32_t)(tlo & 0xffffffffULL);
    }
    return h;
}

static int ilog2_pos(int v) {
    int lg = 0;
    if (v >= 65536) { v >>= 16; lg += 16; }
    if (v >= 256)   { v >>= 8;  lg += 8; }
    if (v >= 16)    { v >>= 4;  lg += 4; }
    if (v >= 4)     { v >>= 2;  lg += 2; }
    if (v >= 2)     { lg += 1; }
    return lg;
}

static int gap_penalty(int dd) {
    if (dd == 0) return 0;
    return (dd * 3) / 16 + ilog2_pos(dd) * 3 + 2;
}

static int64_t anchor_key(int rid, int rpos, int qpos, int span) {
    return ((((int64_t)rid * 65536LL + (int64_t)rpos) * 65536LL + (int64_t)qpos) * 32LL) + (int64_t)span;
}

static uint32_t gen_track(int *rid, int *rpos, int *qpos, int *span, int start, int count,
                          int cid, int r0, int q0, int indel_mask, uint32_t s) {
    int r = r0;
    int q = q0;
    for (int k = 0; k < count; k++) {
        s = xorshift32(s);
        int step = 18 + (int)((s >> 4) & 31u);
        int dr = step;
        int dq = step;
        if (((s >> 10) & (uint32_t)indel_mask) == 0u) {
            int drift = (int)((s >> 15) & 31u) - 16;
            if (dr + drift > 4) dr += drift;
        }
        if (((s >> 20) & 63u) == 0u) {
            dr += 60 + (int)((s >> 26) & 63u) * 3;
        }
        r += dr;
        q += dq;
        int sp = 15 + (int)((s >> 2) & 3u);
        int idx = start + k;
        rid[idx] = cid;
        rpos[idx] = r;
        qpos[idx] = q;
        span[idx] = sp;
    }
    return s;
}

static uint32_t gen_anchors(int *rid, int *rpos, int *qpos, int *span, uint32_t s) {
    s = xorshift32(s);
    int p_rid = (int)((s >> 3) & 3u);
    int p_r0 = 1000 + (int)((s >> 5) & 4095u);
    int p_q0 = 20 + (int)((s >> 17) & 63u);
    s = gen_track(rid, rpos, qpos, span, 0, PRIM_ANCHORS, p_rid, p_r0, p_q0, 15, s);

    s = xorshift32(s);
    int s_rid = (p_rid + 1 + (int)((s >> 2) & 1u)) & 3;
    int s_r0 = 2000 + (int)((s >> 6) & 4095u);
    int s_q0 = 40 + (int)((s >> 18) & 127u);
    s = gen_track(rid, rpos, qpos, span, PRIM_ANCHORS, SEC_ANCHORS, s_rid, s_r0, s_q0, 7, s);

    int noise_start = PRIM_ANCHORS + SEC_ANCHORS;
    for (int i = noise_start; i < NUM_ANCHORS; i++) {
        s = xorshift32(s);
        rid[i] = (int)((s >> 2) & 3u);
        rpos[i] = 1000 + (int)((s >> 5) & 16383u);
        qpos[i] = 20 + (int)((s >> 19) & 8191u);
        span[i] = 15 + (int)((s >> 16) & 3u);
    }
    return s;
}

static void sort_anchors(int *rid, int *rpos, int *qpos, int *span) {
    static const int gaps[6] = {364, 121, 40, 13, 4, 1};
    for (int g = 0; g < 6; g++) {
        int gap = gaps[g];
        for (int i = gap; i < NUM_ANCHORS; i++) {
            int kr = rid[i];
            int krp = rpos[i];
            int kqp = qpos[i];
            int ksp = span[i];
            int64_t kval = anchor_key(kr, krp, kqp, ksp);
            int j = i;
            while (j >= gap) {
                int prev = j - gap;
                if (anchor_key(rid[prev], rpos[prev], qpos[prev], span[prev]) > kval) {
                    rid[j] = rid[prev];
                    rpos[j] = rpos[prev];
                    qpos[j] = qpos[prev];
                    span[j] = span[prev];
                    j = prev;
                } else {
                    break;
                }
            }
            rid[j] = kr;
            rpos[j] = krp;
            qpos[j] = kqp;
            span[j] = ksp;
        }
    }
}

static void chain_dp(const int *rid, const int *rpos, const int *qpos, const int *span,
                     int *dp_f, int *dp_p, int *dp_t) {
    for (int i = 0; i < NUM_ANCHORS; i++) {
        dp_t[i] = -1;
    }
    for (int i = 0; i < NUM_ANCHORS; i++) {
        int ri = rid[i];
        int rx = rpos[i];
        int qx = qpos[i];
        int sp = span[i];
        int max_f = sp * SCORE_MULT;
        int max_j = -1;
        int n_skip = 0;
        int j_min = (i > WINDOW_W) ? (i - WINDOW_W) : 0;

        for (int j = i - 1; j >= j_min; j--) {
            if (rid[j] != ri) break;
            int dr = rx - rpos[j];
            if (dr > MAX_DIST_R) break;
            int dq = qx - qpos[j];
            if (dr <= 0 || dq <= 0 || dq > MAX_DIST_Q) continue;
            int dd = (dr > dq) ? (dr - dq) : (dq - dr);
            if (dd > BAND_BW) continue;
            int min_d = (dr < dq) ? dr : dq;
            int ov = (min_d < sp) ? min_d : sp;
            int cand = dp_f[j] + ov * SCORE_MULT - gap_penalty(dd);
            if (cand > max_f) {
                max_f = cand;
                max_j = j;
                if (n_skip > 0) n_skip--;
            } else if (dp_t[j] == i) {
                n_skip++;
                if (n_skip > MAX_SKIP) break;
            }
            int pj = dp_p[j];
            if (pj >= 0) dp_t[pj] = i;
        }
        dp_f[i] = max_f;
        dp_p[i] = max_j;
    }
}

static int edge_gain(const int *rpos, const int *qpos, const int *span, int a, int b) {
    int dr = rpos[b] - rpos[a];
    int dq = qpos[b] - qpos[a];
    int dd = (dr > dq) ? (dr - dq) : (dq - dr);
    int min_d = (dr < dq) ? dr : dq;
    int sp = span[b];
    int ov = (min_d < sp) ? min_d : sp;
    return ov * SCORE_MULT - gap_penalty(dd);
}

static int verify_chain(const int *rid, const int *rpos, const int *qpos, const int *span,
                        const int *dp_f, const int *cfwd, int clen, int stopped_at, int expected) {
    if (clen <= 0) return 0;
    int first = cfwd[0];
    int sc = 0;
    if (stopped_at >= 0) {
        if (rid[stopped_at] != rid[first]) return 0;
        int dr = rpos[first] - rpos[stopped_at];
        int dq = qpos[first] - qpos[stopped_at];
        int dd = (dr > dq) ? (dr - dq) : (dq - dr);
        if (dr <= 0 || dq <= 0 || dr > MAX_DIST_R || dq > MAX_DIST_Q || dd > BAND_BW) return 0;
        sc = dp_f[stopped_at] + edge_gain(rpos, qpos, span, stopped_at, first);
    } else {
        sc = span[first] * SCORE_MULT;
    }
    for (int k = 1; k < clen; k++) {
        int a = cfwd[k - 1];
        int b = cfwd[k];
        if (rid[a] != rid[b]) return 0;
        int dr = rpos[b] - rpos[a];
        int dq = qpos[b] - qpos[a];
        int dd = (dr > dq) ? (dr - dq) : (dq - dr);
        if (dr <= 0 || dq <= 0 || dr > MAX_DIST_R || dq > MAX_DIST_Q || dd > BAND_BW) return 0;
        sc += edge_gain(rpos, qpos, span, a, b);
    }
    return (sc == expected) ? 1 : 0;
}

static int parse_scale(const char *s) {
    if (!s || !*s) return 1;
    int acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return 1;
        int d = *p - '0';
        if (acc * 10 + d > 1000000) return 1;
        acc = acc * 10 + d;
    }
    return acc > 0 ? acc : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int n_reads = READS_BASE * scale;

    int rid[NUM_ANCHORS];
    int rpos[NUM_ANCHORS];
    int qpos[NUM_ANCHORS];
    int span[NUM_ANCHORS];
    int dp_f[NUM_ANCHORS];
    int dp_p[NUM_ANCHORS];
    int dp_t[NUM_ANCHORS];
    int used[NUM_ANCHORS];
    int crev[NUM_ANCHORS];
    int cfwd[NUM_ANCHORS];

    uint32_t seed = 2654435769u;
    Fnv64 h = {0xcbf29ce4u, 0x84222325u};
    int64_t total_chains = 0;
    int64_t prim_score = 0;
    int64_t sec_score = 0;
    int64_t chain_anchors = 0;
    int64_t verified = 0;

    for (int r_id = 0; r_id < n_reads; r_id++) {
        seed = gen_anchors(rid, rpos, qpos, span, seed);
        sort_anchors(rid, rpos, qpos, span);
        chain_dp(rid, rpos, qpos, span, dp_f, dp_p, dp_t);

        for (int i = 0; i < NUM_ANCHORS; i++) used[i] = 0;

        for (int c_idx = 0; c_idx < MAX_CHAINS; c_idx++) {
            int best_i = -1;
            int best_sc = MIN_CHAIN_SCORE - 1;
            for (int i = 0; i < NUM_ANCHORS; i++) {
                if (used[i] == 0 && dp_f[i] > best_sc) {
                    best_sc = dp_f[i];
                    best_i = i;
                }
            }
            if (best_i < 0) break;

            int clen = 0;
            int cur = best_i;
            while (cur >= 0 && used[cur] == 0) {
                used[cur] = 1;
                crev[clen++] = cur;
                cur = dp_p[cur];
            }
            int stopped_at = cur;
            for (int k = 0; k < clen; k++) {
                cfwd[k] = crev[clen - 1 - k];
            }
            int ok = verify_chain(rid, rpos, qpos, span, dp_f, cfwd, clen, stopped_at, best_sc);

            total_chains++;
            if (c_idx == 0) prim_score += best_sc;
            else sec_score += best_sc;
            chain_anchors += clen;
            verified += ok;

            h = fnv_u32(h, (uint32_t)r_id);
            h = fnv_u32(h, (uint32_t)c_idx);
            h = fnv_u32(h, (uint32_t)best_sc);
            h = fnv_u32(h, (uint32_t)clen);
            h = fnv_u32(h, (uint32_t)rid[cfwd[0]]);
            h = fnv_u32(h, (uint32_t)rpos[cfwd[0]]);
            h = fnv_u32(h, (uint32_t)rpos[cfwd[clen - 1]]);
            h = fnv_u32(h, (uint32_t)qpos[cfwd[0]]);
            h = fnv_u32(h, (uint32_t)qpos[cfwd[clen - 1]]);
            for (int k = 0; k < clen; k++) {
                h = fnv_u32(h, (uint32_t)cfwd[k]);
            }
        }
    }

    printf("bio_minimap2_chaining scale=%d reads=%d anchors=%d window=%d bw=%d\n",
           scale, n_reads, NUM_ANCHORS, WINDOW_W, BAND_BW);
    printf("result chains=%lld prim_score=%lld sec_score=%lld chain_anchors=%lld "
           "verified=%lld/%lld fnv64=%08x%08x\n",
           (long long)total_chains, (long long)prim_score, (long long)sec_score,
           (long long)chain_anchors, (long long)verified, (long long)total_chains, h.hi, h.lo);
    return 0;
}
