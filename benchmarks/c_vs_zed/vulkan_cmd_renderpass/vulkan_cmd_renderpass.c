/*
 * Vulkan Command-Buffer Recorder + RenderPass Subpass DAG Hazard/Barrier
 * Topological Scheduler + 2D Tile-Binning Pass (VROOOM ICD stepping stone).
 *
 * Clean C99 reference implementation, bit-for-bit identical to
 * vulkan_cmd_renderpass.zed across all scales.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NUM_SUBPASSES 12
#define NUM_ATT       8
#define NUM_PIPES     6
#define TILE_DIM      16
#define NUM_TILES     (TILE_DIM * TILE_DIM)
#define MAX_CMD_WORDS 1024

#define CMD_BEGIN_RP  1
#define CMD_BIND_PIPE 2
#define CMD_VIEWPORT  3
#define CMD_BIND_DESC 4
#define CMD_DRAW_IDX  5
#define CMD_BARRIER   6
#define CMD_NEXT_SP   7
#define CMD_END_RP    8

typedef struct {
    int32_t rank;
    int32_t pipe_id;
    int32_t read_mask;
    int32_t write_mask;
    int32_t stage_mask;
    int32_t draw_cnt;
    int32_t tri_base;
    int32_t seed;
} SubpassDesc;

typedef struct {
    int64_t raw_words;
    int64_t sched_words;
    int64_t draws;
    int64_t pipe_switches;
    int64_t raw_haz;
    int64_t waw_haz;
    int64_t war_haz;
    int64_t barriers;
    int64_t transitions;
    int64_t coalesced;
    int64_t tris_in;
    int64_t tris_culled;
    int64_t bin_entries;
    int64_t tiles_rejected;
    int64_t active_tiles;
    int64_t max_load;
} Stats;

static inline uint32_t lcg_next(uint32_t s) {
    return (uint32_t)(((uint64_t)s * 1103515245ULL + 12345ULL) & 0x7fffffffULL);
}

static inline int32_t popcnt8(int32_t m) {
    int32_t c = 0;
    for (int i = 0; i < 8; i++) {
        if ((m >> i) & 1) {
            c++;
        }
    }
    return c;
}

static inline int32_t clamp_i32(int32_t v, int32_t lo, int32_t hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    for (int k = 0; k < 4; k++) {
        h ^= (uint64_t)((v >> (k * 8)) & 0xffu);
        h *= 0x00000100000001b3ULL;
    }
    return h;
}

static int32_t parse_pos_int(const char *s, int32_t def_val) {
    if (s == NULL || *s == '\0') return def_val;
    int64_t acc = 0;
    for (const char *p = s; *p != '\0'; p++) {
        if (*p < '0' || *p > '9' || acc > 100000) return def_val;
        acc = acc * 10 + (*p - '0');
    }
    if (acc > 0 && acc <= 1000000) return (int32_t)acc;
    return def_val;
}

static void gen_subpasses(int32_t frame_id, SubpassDesc sp[NUM_SUBPASSES]) {
    uint32_t r = lcg_next((uint32_t)(frame_id * 7919 + 104729));
    int32_t perm[NUM_SUBPASSES];
    for (int i = 0; i < NUM_SUBPASSES; i++) perm[i] = i;
    for (int i = NUM_SUBPASSES - 1; i > 0; i--) {
        r = lcg_next(r);
        int j = (int)(r % (uint32_t)(i + 1));
        int32_t tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }

    for (int slot = 0; slot < NUM_SUBPASSES; slot++) {
        int32_t rank = perm[slot];
        r = lcg_next(r);
        int32_t pid = (int32_t)((r >> 4) % NUM_PIPES);
        r = lcg_next(r);
        int32_t rbits = (int32_t)((r >> 8) & 255u);
        int32_t rm = 0;
        int32_t wm = 0;
        int32_t stg = 0;
        if (rank < 3) {
            wm = (1 << (rank & 3)) | (1 << 3);
            rm = (rank > 0) ? (1 << (rank - 1)) : 0;
            stg = 1 | 2 | 8;
        } else if (rank < 6) {
            rm = (1 << (rbits & 3)) | (1 << 3);
            wm = 1 << (4 + (rank & 1));
            stg = 4 | 8;
        } else if (rank < 9) {
            rm = (1 << (4 + (rbits & 1))) | (1 << 3);
            wm = 1 << (5 + ((rank + (rbits >> 2)) & 1));
            stg = 4 | 8 | 16;
        } else {
            rm = (1 << (5 + (rbits & 1))) | (1 << 4);
            wm = (1 << 7) | ((rank == 9) ? (1 << 6) : 0);
            stg = 4 | 8;
        }
        rm &= (~wm) & 255;
        r = lcg_next(r);
        int32_t draw_cnt = 2 + (int32_t)((r >> 12) & 1u);
        int32_t tri_base = 8 + (int32_t)((r >> 14) & 7u);
        int32_t seed = (int32_t)(r & 0x7ffffu);

        sp[slot].rank = rank;
        sp[slot].pipe_id = pid;
        sp[slot].read_mask = rm;
        sp[slot].write_mask = wm;
        sp[slot].stage_mask = stg;
        sp[slot].draw_cnt = draw_cnt;
        sp[slot].tri_base = tri_base;
        sp[slot].seed = seed;
    }
}

static int32_t record_raw_cmds(
    int32_t frame_id,
    const SubpassDesc sp[NUM_SUBPASSES],
    int32_t raw_cmds[MAX_CMD_WORDS],
    Stats *st
) {
    int32_t w = 0;
    int32_t clear_mask = 0;
    for (int i = 0; i < NUM_SUBPASSES; i++) clear_mask |= sp[i].write_mask;

    raw_cmds[w++] = CMD_BEGIN_RP;
    raw_cmds[w++] = frame_id;
    raw_cmds[w++] = 256;
    raw_cmds[w++] = 256;
    raw_cmds[w++] = clear_mask;

    for (int s = 0; s < NUM_SUBPASSES; s++) {
        raw_cmds[w++] = CMD_BIND_PIPE;
        raw_cmds[w++] = s;
        raw_cmds[w++] = sp[s].pipe_id;
        raw_cmds[w++] = sp[s].stage_mask;

        raw_cmds[w++] = CMD_VIEWPORT;
        raw_cmds[w++] = (s & 3) * 4;
        raw_cmds[w++] = (s >> 2) * 4;
        raw_cmds[w++] = 256;
        raw_cmds[w++] = 256;

        raw_cmds[w++] = CMD_BIND_DESC;
        raw_cmds[w++] = s;
        raw_cmds[w++] = sp[s].read_mask;
        raw_cmds[w++] = sp[s].write_mask;

        for (int d = 0; d < sp[s].draw_cnt; d++) {
            raw_cmds[w++] = CMD_DRAW_IDX;
            raw_cmds[w++] = s;
            raw_cmds[w++] = sp[s].pipe_id;
            raw_cmds[w++] = d;
            raw_cmds[w++] = sp[s].tri_base + (d & 3);
            raw_cmds[w++] = sp[s].seed + d * 97;
            st->draws++;
        }
        if (s + 1 < NUM_SUBPASSES) {
            raw_cmds[w++] = CMD_NEXT_SP;
            raw_cmds[w++] = s + 1;
            raw_cmds[w++] = 1;
        }
    }
    raw_cmds[w++] = CMD_END_RP;
    raw_cmds[w++] = frame_id;
    raw_cmds[w++] = NUM_SUBPASSES;

    st->raw_words += w;
    return w;
}

static int32_t schedule_renderpass(
    int32_t frame_id,
    const SubpassDesc sp[NUM_SUBPASSES],
    int32_t sched_cmds[MAX_CMD_WORDS],
    Stats *st
) {
    int32_t adj[NUM_SUBPASSES * NUM_SUBPASSES];
    int32_t in_deg[NUM_SUBPASSES];
    memset(adj, 0, sizeof(adj));
    memset(in_deg, 0, sizeof(in_deg));

    for (int u = 0; u < NUM_SUBPASSES; u++) {
        for (int v = 0; v < NUM_SUBPASSES; v++) {
            if (sp[u].rank < sp[v].rank) {
                int32_t raw = sp[u].write_mask & sp[v].read_mask;
                int32_t waw = sp[u].write_mask & sp[v].write_mask;
                int32_t war = sp[u].read_mask & sp[v].write_mask;
                if (raw != 0 || waw != 0 || war != 0) {
                    st->raw_haz += popcnt8(raw);
                    st->waw_haz += popcnt8(waw);
                    st->war_haz += popcnt8(war);
                    adj[u * NUM_SUBPASSES + v] = 1;
                    in_deg[v]++;
                }
            }
        }
    }

    int32_t done[NUM_SUBPASSES];
    int32_t order[NUM_SUBPASSES];
    memset(done, 0, sizeof(done));
    int32_t cur_pipe = -1;

    for (int step = 0; step < NUM_SUBPASSES; step++) {
        int32_t best = -1;
        int32_t best_key = 1000000;
        for (int u = 0; u < NUM_SUBPASSES; u++) {
            if (done[u] == 0 && in_deg[u] == 0) {
                int32_t sw_cost = (sp[u].pipe_id == cur_pipe) ? 0 : 1000;
                int32_t key = sw_cost + sp[u].pipe_id * 32 + u;
                if (key < best_key) {
                    best_key = key;
                    best = u;
                }
            }
        }
        done[best] = 1;
        order[step] = best;
        if (sp[best].pipe_id != cur_pipe) {
            st->pipe_switches++;
            cur_pipe = sp[best].pipe_id;
        }
        for (int v = 0; v < NUM_SUBPASSES; v++) {
            if (adj[best * NUM_SUBPASSES + v] != 0) {
                in_deg[v]--;
            }
        }
    }

    int32_t att_lay[NUM_ATT];
    int32_t att_stg[NUM_ATT];
    int32_t att_dirty[NUM_ATT];
    for (int a = 0; a < NUM_ATT; a++) {
        att_lay[a] = 0;
        att_stg[a] = 1;
        att_dirty[a] = 0;
    }

    int32_t clear_mask = 0;
    for (int i = 0; i < NUM_SUBPASSES; i++) clear_mask |= sp[i].write_mask;

    int32_t w = 0;
    sched_cmds[w++] = CMD_BEGIN_RP;
    sched_cmds[w++] = frame_id;
    sched_cmds[w++] = 256;
    sched_cmds[w++] = 256;
    sched_cmds[w++] = clear_mask;

    int32_t bound_pipe = -1;
    for (int step = 0; step < NUM_SUBPASSES; step++) {
        int32_t s = order[step];
        int32_t rm = sp[s].read_mask;
        int32_t wm = sp[s].write_mask;
        int32_t stg = sp[s].stage_mask;
        int32_t pid = sp[s].pipe_id;

        int32_t bar_src = 0;
        int32_t bar_mask = 0;
        int32_t bar_items = 0;

        for (int a = 0; a < NUM_ATT; a++) {
            int32_t bit = 1 << a;
            int32_t is_w = (wm & bit) != 0 ? 1 : 0;
            int32_t is_r = (rm & bit) != 0 ? 1 : 0;
            if (is_w != 0 || is_r != 0) {
                int32_t req_lay = (is_w != 0) ? ((a == 3) ? 2 : 1) : 3;
                int32_t lay_chg = (req_lay != att_lay[a]) ? 1 : 0;
                int32_t haz = (att_dirty[a] != 0 && (is_w != 0 || (att_dirty[a] & 1) != 0)) ? 1 : 0;
                if (lay_chg != 0) {
                    st->transitions++;
                    att_lay[a] = req_lay;
                }
                if (lay_chg != 0 || haz != 0) {
                    bar_src |= att_stg[a];
                    bar_mask |= bit;
                    bar_items++;
                }
                att_stg[a] = stg;
                att_dirty[a] = (is_w != 0) ? 1 : 2;
            }
        }

        if (bar_items > 0) {
            sched_cmds[w++] = CMD_BARRIER;
            sched_cmds[w++] = bar_src;
            sched_cmds[w++] = stg;
            sched_cmds[w++] = bar_mask;
            sched_cmds[w++] = bar_items;
            sched_cmds[w++] = s;
            st->barriers++;
            st->coalesced += (bar_items - 1);
        }

        if (pid != bound_pipe) {
            sched_cmds[w++] = CMD_BIND_PIPE;
            sched_cmds[w++] = s;
            sched_cmds[w++] = pid;
            sched_cmds[w++] = stg;
            bound_pipe = pid;
        }

        sched_cmds[w++] = CMD_VIEWPORT;
        sched_cmds[w++] = (s & 3) * 4;
        sched_cmds[w++] = (s >> 2) * 4;
        sched_cmds[w++] = 256;
        sched_cmds[w++] = 256;

        sched_cmds[w++] = CMD_BIND_DESC;
        sched_cmds[w++] = s;
        sched_cmds[w++] = rm;
        sched_cmds[w++] = wm;

        for (int d = 0; d < sp[s].draw_cnt; d++) {
            sched_cmds[w++] = CMD_DRAW_IDX;
            sched_cmds[w++] = s;
            sched_cmds[w++] = pid;
            sched_cmds[w++] = d;
            sched_cmds[w++] = sp[s].tri_base + (d & 3);
            sched_cmds[w++] = sp[s].seed + d * 97;
        }
        if (step + 1 < NUM_SUBPASSES) {
            sched_cmds[w++] = CMD_NEXT_SP;
            sched_cmds[w++] = s;
            sched_cmds[w++] = 1;
        }
    }

    if (att_lay[7] != 4) {
        sched_cmds[w++] = CMD_BARRIER;
        sched_cmds[w++] = att_stg[7];
        sched_cmds[w++] = 8;
        sched_cmds[w++] = 128;
        sched_cmds[w++] = 1;
        sched_cmds[w++] = NUM_SUBPASSES;
        st->barriers++;
        st->transitions++;
    }

    sched_cmds[w++] = CMD_END_RP;
    sched_cmds[w++] = frame_id;
    sched_cmds[w++] = NUM_SUBPASSES;

    st->sched_words += w;
    return w;
}

static uint64_t run_tile_binning(
    const int32_t sched_cmds[MAX_CMD_WORDS],
    int32_t n_words,
    uint64_t hash,
    Stats *st
) {
    int32_t tile_cnt[NUM_TILES];
    int32_t tile_cov[NUM_TILES];
    uint32_t tile_mix[NUM_TILES];
    memset(tile_cnt, 0, sizeof(tile_cnt));
    memset(tile_cov, 0, sizeof(tile_cov));
    memset(tile_mix, 0, sizeof(tile_mix));

    for (int i = 0; i < n_words; i++) {
        hash = fnv_u32(hash, (uint32_t)sched_cmds[i]);
    }

    int32_t pc = 0;
    while (pc < n_words) {
        int32_t op = sched_cmds[pc];
        if (op == CMD_BEGIN_RP || op == CMD_VIEWPORT) {
            pc += 5;
        } else if (op == CMD_BIND_PIPE || op == CMD_BIND_DESC) {
            pc += 4;
        } else if (op == CMD_BARRIER) {
            pc += 6;
        } else if (op == CMD_NEXT_SP || op == CMD_END_RP) {
            pc += 3;
        } else if (op == CMD_DRAW_IDX) {
            int32_t s = sched_cmds[pc + 1];
            int32_t pid = sched_cmds[pc + 2];
            int32_t tri_cnt = sched_cmds[pc + 4];
            uint32_t rng = (uint32_t)sched_cmds[pc + 5];
            pc += 6;

            for (int t = 0; t < tri_cnt; t++) {
                rng = lcg_next(rng);
                int32_t bx = 16 + (int32_t)((rng >> 4) % 224u);
                int32_t by = 16 + (int32_t)((rng >> 13) % 224u);
                rng = lcg_next(rng);
                int32_t x0 = clamp_i32(bx + (int32_t)((rng >> 4) & 31u) - 16, 0, 255);
                int32_t y0 = clamp_i32(by + (int32_t)((rng >> 10) & 31u) - 16, 0, 255);
                rng = lcg_next(rng);
                int32_t x1 = clamp_i32(bx + (int32_t)((rng >> 4) & 63u) - 24, 0, 255);
                int32_t y1 = clamp_i32(by + (int32_t)((rng >> 11) & 63u) - 24, 0, 255);
                rng = lcg_next(rng);
                int32_t x2 = clamp_i32(bx + (int32_t)((rng >> 4) & 63u) - 24, 0, 255);
                int32_t y2 = clamp_i32(by + (int32_t)((rng >> 11) & 63u) - 24, 0, 255);

                st->tris_in++;
                int32_t area2 = (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0);
                if (area2 <= 0) {
                    st->tris_culled++;
                    continue;
                }

                int32_t min_x = x0 < x1 ? x0 : x1;
                if (x2 < min_x) min_x = x2;
                int32_t max_x = x0 > x1 ? x0 : x1;
                if (x2 > max_x) max_x = x2;
                int32_t min_y = y0 < y1 ? y0 : y1;
                if (y2 < min_y) min_y = y2;
                int32_t max_y = y0 > y1 ? y0 : y1;
                if (y2 > max_y) max_y = y2;

                int32_t tx0 = min_x >> 4;
                int32_t tx1 = max_x >> 4;
                int32_t ty0 = min_y >> 4;
                int32_t ty1 = max_y >> 4;

                int32_t a0 = y0 - y1, b0 = x1 - x0, c0 = x0 * y1 - x1 * y0;
                int32_t a1 = y1 - y2, b1 = x2 - x1, c1 = x1 * y2 - x2 * y1;
                int32_t a2 = y2 - y0, b2 = x0 - x2, c2 = x2 * y0 - x0 * y2;

                int32_t ox0 = (a0 > 0) ? 15 : 0, oy0 = (b0 > 0) ? 15 : 0;
                int32_t ox1 = (a1 > 0) ? 15 : 0, oy1 = (b1 > 0) ? 15 : 0;
                int32_t ox2 = (a2 > 0) ? 15 : 0, oy2 = (b2 > 0) ? 15 : 0;

                for (int32_t ty = ty0; ty <= ty1; ty++) {
                    int32_t py = ty * 16;
                    for (int32_t tx = tx0; tx <= tx1; tx++) {
                        int32_t px = tx * 16;
                        int32_t e0 = a0 * (px + ox0) + b0 * (py + oy0) + c0;
                        int32_t e1 = a1 * (px + ox1) + b1 * (py + oy1) + c1;
                        int32_t e2 = a2 * (px + ox2) + b2 * (py + oy2) + c2;
                        if (e0 >= 0 && e1 >= 0 && e2 >= 0) {
                            int32_t ti = ty * TILE_DIM + tx;
                            tile_cnt[ti]++;
                            tile_cov[ti] += (area2 & 1023);
                            uint32_t m = tile_mix[ti] * 33u + (uint32_t)(s * 17 + pid * 7 + t);
                            tile_mix[ti] = m ^ (uint32_t)area2;
                            st->bin_entries++;
                        } else {
                            st->tiles_rejected++;
                        }
                    }
                }
            }
        } else {
            pc++;
        }
    }

    for (int ti = 0; ti < NUM_TILES; ti++) {
        if (tile_cnt[ti] > 0) {
            st->active_tiles++;
            if (tile_cnt[ti] > st->max_load) {
                st->max_load = tile_cnt[ti];
            }
        }
        hash = fnv_u32(hash, (uint32_t)tile_cnt[ti]);
        hash = fnv_u32(hash, (uint32_t)tile_cov[ti]);
        hash = fnv_u32(hash, tile_mix[ti]);
    }
    return hash;
}

int main(int argc, char **argv) {
    int32_t scale = (argc > 1) ? parse_pos_int(argv[1], 1) : 1;
    int32_t frames = scale * 64;
    Stats st;
    memset(&st, 0, sizeof(st));
    uint64_t hash = 0xcbf29ce484222325ULL;

    SubpassDesc sp[NUM_SUBPASSES];
    int32_t raw_cmds[MAX_CMD_WORDS];
    int32_t sched_cmds[MAX_CMD_WORDS];

    for (int32_t fi = 0; fi < frames; fi++) {
        gen_subpasses(fi, sp);
        (void)record_raw_cmds(fi, sp, raw_cmds, &st);
        int32_t sw = schedule_renderpass(fi, sp, sched_cmds, &st);
        hash = run_tile_binning(sched_cmds, sw, hash, &st);
    }

    printf("vulkan_cmd_renderpass scale=%d frames=%d subpasses=%d tiles=%d\n",
           scale, frames, NUM_SUBPASSES, NUM_TILES);
    printf("cmd raw_words=%lld sched_words=%lld draws=%lld pipe_switches=%lld\n",
           (long long)st.raw_words, (long long)st.sched_words,
           (long long)st.draws, (long long)st.pipe_switches);
    printf("dag raw=%lld waw=%lld war=%lld barriers=%lld transitions=%lld coalesced=%lld\n",
           (long long)st.raw_haz, (long long)st.waw_haz, (long long)st.war_haz,
           (long long)st.barriers, (long long)st.transitions, (long long)st.coalesced);
    printf("bin tris_in=%lld tris_culled=%lld bin_entries=%lld tiles_rejected=%lld"
           " active_tiles=%lld max_load=%lld\n",
           (long long)st.tris_in, (long long)st.tris_culled,
           (long long)st.bin_entries, (long long)st.tiles_rejected,
           (long long)st.active_tiles, (long long)st.max_load);
    printf("result fnv64=%016llx\n", (unsigned long long)hash);
    return 0;
}
