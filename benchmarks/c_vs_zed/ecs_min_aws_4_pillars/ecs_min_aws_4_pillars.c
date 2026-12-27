/*
 * ECS Four-Pillar Hot-Path Benchmark (C99 Reference).
 *
 * Exercises all four `@min_aws` game-engine hot paths parameterized by `scale = argv[1]` (default 1):
 *   1. Packed `f32` SoA physics/transform integration (`px/py/pz/vx/vy/vz`, SIMD-friendly),
 *   2. Generational `Handle(T)` / `Assets(T)` sparse-set lookup & despawn/respawn ABA safety,
 *   3. Chunked nested-array in-place mutation (`chunks[c]` style in-place updates, 0 unnecessary copies),
 *   4. Zero-copy transform buffer checksum / FFI-upload-shaped linear scan over contiguous `f32`/`f64` arrays.
 *
 * Compile: gcc -O3 -ffp-contract=off ecs_min_aws_4_pillars.c -lm -o ecs_min_aws_4_pillars_c
 * Bit-exact IEEE-754 parity with Pure Zed (`ecs_min_aws_4_pillars.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_ENTITIES 2048
#define BASE_PHYS_STEPS 16
#define ASSET_CAP 512
#define ASSET_MASK 511
#define BASE_ASSET_OPS 16384
#define N_CHUNKS 16
#define CHUNK_LEN 256
#define BASE_CHUNK_TICKS 48
#define BASE_UPLOAD_PASSES 16

#define LCG_SEED 13374219LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define LCG_MASK 2147483647LL

#define FNV_INIT_HI 3421674724ULL
#define FNV_INIT_LO 2216829733ULL
#define FNV_PRIME_LO 435ULL
#define FNV_PRIME_HI_SHIFT 256ULL
#define MASK32 0xFFFFFFFFULL

static const double DT = 0.015625;
static const double GRAV_DT = -0.15625;
static const double DAMP = 0.99609375;
static const double SPRING = -0.0078125;
static const double LIMIT = 16.0;
static const double NEG_LIMIT = -16.0;
static const double FLOOR_Y = 0.0;
static const double BOUNCE = -0.75;

typedef struct {
    int64_t slot;
    int64_t gen;
} HandleF64;

typedef struct {
    int64_t gens[ASSET_CAP];
    int64_t sparse[ASSET_CAP];
    int64_t dense_slots[ASSET_CAP];
    double dense_vals[ASSET_CAP];
    int64_t free_slots[ASSET_CAP];
    int64_t free_len;
    int64_t alive;
} AssetsF64;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

static inline int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static inline int64_t ri64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static inline Fnv64 fnv_mix_i64(Fnv64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t wlo = uv & MASK32;
    uint64_t whi = (uv >> 32) & MASK32;
    uint64_t xlo = (uint64_t)h.lo ^ wlo;
    uint64_t xhi = (uint64_t)h.hi ^ whi;
    uint64_t plo = xlo * FNV_PRIME_LO;
    Fnv64 out;
    out.hi = (uint32_t)((xhi * FNV_PRIME_LO + (xlo & 0xFFFFFFULL) * FNV_PRIME_HI_SHIFT + (plo >> 32)) & MASK32);
    out.lo = (uint32_t)(plo & MASK32);
    return out;
}

static int parse_scale(int argc, char **argv) {
    if (argc <= 1 || argv[1] == NULL || argv[1][0] == '\0') {
        return 1;
    }
    int64_t acc = 0;
    for (const char *p = argv[1]; *p != '\0'; ++p) {
        if (*p < '0' || *p > '9') {
            return 1;
        }
        acc = acc * 10 + (int64_t)(*p - '0');
        if (acc > 1000000) {
            return 1;
        }
    }
    return acc >= 1 ? (int)acc : 1;
}

static void step_vel_wall_f32(const float *restrict p, float *restrict v) {
    for (int i = 0; i < N_ENTITIES; ++i) {
        double pi = (double)p[i];
        double vi = ((double)v[i] + pi * SPRING) * DAMP;
        if ((pi >= LIMIT && vi > 0.0) || (pi <= NEG_LIMIT && vi < 0.0)) {
            vi = vi * BOUNCE;
        }
        v[i] = (float)vi;
    }
}

static int64_t step_pos_wall_f32(float *restrict p, const float *restrict v) {
    int64_t bounces = 0;
    for (int i = 0; i < N_ENTITIES; ++i) {
        double np = (double)p[i] + (double)v[i] * DT;
        if (np > LIMIT) {
            np = LIMIT;
            bounces += 1;
        } else if (np < NEG_LIMIT) {
            np = NEG_LIMIT;
            bounces += 1;
        }
        p[i] = (float)np;
    }
    return bounces;
}

static void step_vel_grav_f32(const float *restrict p, float *restrict v) {
    for (int i = 0; i < N_ENTITIES; ++i) {
        double pi = (double)p[i];
        double vi = ((double)v[i] + GRAV_DT) * DAMP;
        if (pi <= FLOOR_Y && vi < 0.0) {
            vi = vi * BOUNCE;
        }
        v[i] = (float)vi;
    }
}

static int64_t step_pos_grav_f32(float *restrict p, const float *restrict v) {
    int64_t bounces = 0;
    for (int i = 0; i < N_ENTITIES; ++i) {
        double np = (double)p[i] + (double)v[i] * DT;
        if (np < FLOOR_Y) {
            np = FLOOR_Y;
            bounces += 1;
        }
        p[i] = (float)np;
    }
    return bounces;
}

static void update_chunk_inplace(double *restrict ch, double drive) {
    for (int i = 0; i < CHUNK_LEN; ++i) {
        double nv = ch[i] * 0.9921875 + (drive + (double)(i & 15) * 0.00390625);
        if (nv > 8.0) {
            nv = nv - 4.0;
        } else if (nv < -8.0) {
            nv = nv + 4.0;
        }
        ch[i] = nv;
    }
}

int main(int argc, char **argv) {
    int scale = parse_scale(argc, argv);
    int phys_steps = BASE_PHYS_STEPS * scale;
    int asset_ops = BASE_ASSET_OPS * scale;
    int chunk_ticks = BASE_CHUNK_TICKS * scale;
    int upload_passes = BASE_UPLOAD_PASSES * scale;

    /* Pillar 1: Packed f32 SoA physics/transform arrays */
    float *px = (float *)malloc((size_t)N_ENTITIES * sizeof(float));
    float *py = (float *)malloc((size_t)N_ENTITIES * sizeof(float));
    float *pz = (float *)malloc((size_t)N_ENTITIES * sizeof(float));
    float *vx = (float *)malloc((size_t)N_ENTITIES * sizeof(float));
    float *vy = (float *)malloc((size_t)N_ENTITIES * sizeof(float));
    float *vz = (float *)malloc((size_t)N_ENTITIES * sizeof(float));
    if (!px || !py || !pz || !vx || !vy || !vz) {
        return 1;
    }

    int64_t seed = LCG_SEED;
    for (int i = 0; i < N_ENTITIES; ++i) {
        seed = lcg_next(seed);
        px[i] = (float)((double)((seed & 1023LL) - 512LL) * 0.015625);
        seed = lcg_next(seed);
        py[i] = (float)((double)((seed & 1023LL) + 64LL) * 0.015625);
        seed = lcg_next(seed);
        pz[i] = (float)((double)((seed & 1023LL) - 512LL) * 0.015625);
        seed = lcg_next(seed);
        vx[i] = (float)((double)((seed & 511LL) - 256LL) * 0.0078125);
        seed = lcg_next(seed);
        vy[i] = (float)((double)((seed & 511LL) - 256LL) * 0.0078125);
        seed = lcg_next(seed);
        vz[i] = (float)((double)((seed & 511LL) - 256LL) * 0.0078125);
    }

    int64_t bounces = 0;
    for (int t = 0; t < phys_steps; ++t) {
        step_vel_wall_f32(px, vx);
        bounces += step_pos_wall_f32(px, vx);
        step_vel_grav_f32(py, vy);
        bounces += step_pos_grav_f32(py, vy);
        step_vel_wall_f32(pz, vz);
        bounces += step_pos_wall_f32(pz, vz);
    }
    double pos_sum = 0.0;
    double vel_sum = 0.0;
    for (int i = 0; i < N_ENTITIES; ++i) {
        pos_sum += (double)px[i] + (double)py[i] + (double)pz[i];
        vel_sum += (double)vx[i] + (double)vy[i] + (double)vz[i];
    }

    /* Pillar 2: Generational Handle(T) / Assets(T) sparse-set lookup & ABA safety */
    AssetsF64 assets;
    HandleF64 tracked[ASSET_CAP];
    for (int i = 0; i < ASSET_CAP; ++i) {
        assets.gens[i] = 1;
        assets.sparse[i] = -1;
        assets.dense_slots[i] = 0;
        assets.dense_vals[i] = 0.0;
        assets.free_slots[i] = 0;
        tracked[i].slot = -1;
        tracked[i].gen = 0;
    }
    assets.alive = 256;
    for (int i = 0; i < 256; ++i) {
        assets.sparse[i] = i;
        assets.dense_slots[i] = i;
        assets.dense_vals[i] = (double)((i * 29 + 11) & 255) * 0.0625 + 0.5;
        tracked[i].slot = i;
        tracked[i].gen = 1;
    }
    assets.free_len = 256;
    for (int i = 0; i < 256; ++i) {
        assets.free_slots[i] = 511 - i;
    }

    int64_t hits = 0;
    int64_t aba_rejects = 0;
    int64_t misses = 0;
    int64_t despawns = 0;
    int64_t respawns = 0;
    int64_t stale_cursor = 256;
    int64_t live_cursor = 0;
    double asset_acc = 0.0;

    for (int op_i = 0; op_i < asset_ops; ++op_i) {
        seed = lcg_next(seed);
        int64_t kind = seed & 7LL;
        int64_t arg = (seed >> 3) & ASSET_MASK;
        if (kind < 4) {
            HandleF64 h = tracked[arg];
            if (h.slot >= 0 && h.slot < ASSET_CAP) {
                if (assets.gens[h.slot] == h.gen) {
                    int64_t d = assets.sparse[h.slot];
                    if (d >= 0 && d < assets.alive) {
                        hits += 1;
                        asset_acc += assets.dense_vals[d];
                    } else {
                        misses += 1;
                    }
                } else {
                    aba_rejects += 1;
                }
            } else {
                misses += 1;
            }
        } else if (kind < 6) {
            if (assets.alive > 64) {
                int64_t d = arg % assets.alive;
                int64_t slot = assets.dense_slots[d];
                int64_t old_gen = assets.gens[slot];
                tracked[stale_cursor].slot = slot;
                tracked[stale_cursor].gen = old_gen;
                stale_cursor = 256 + ((stale_cursor - 255) & 255);
                int64_t last = assets.alive - 1;
                int64_t moved_slot = assets.dense_slots[last];
                double moved_val = assets.dense_vals[last];
                assets.dense_slots[d] = moved_slot;
                assets.dense_vals[d] = moved_val;
                assets.sparse[moved_slot] = d;
                assets.sparse[slot] = -1;
                assets.gens[slot] = old_gen + 1;
                assets.free_slots[assets.free_len] = slot;
                assets.free_len += 1;
                assets.alive = last;
                despawns += 1;
            }
        } else {
            if (assets.free_len > 0 && assets.alive < ASSET_CAP - 16) {
                int64_t fl = assets.free_len - 1;
                int64_t slot = assets.free_slots[fl];
                int64_t d = assets.alive;
                double nv = (double)(((arg * 13 + op_i * 5) & 255) + 8) * 0.0625;
                assets.sparse[slot] = d;
                assets.dense_slots[d] = slot;
                assets.dense_vals[d] = nv;
                assets.free_len = fl;
                assets.alive = d + 1;
                tracked[live_cursor].slot = slot;
                tracked[live_cursor].gen = assets.gens[slot];
                live_cursor = (live_cursor + 1) & 255;
                respawns += 1;
            }
        }
    }

    /* Pillar 3: Chunked nested-array in-place mutation (`chunks[c]`, 0 copies) */
    double *chunks[N_CHUNKS];
    for (int c = 0; c < N_CHUNKS; ++c) {
        chunks[c] = (double *)malloc((size_t)CHUNK_LEN * sizeof(double));
        if (!chunks[c]) {
            return 1;
        }
        for (int i = 0; i < CHUNK_LEN; ++i) {
            chunks[c][i] = (double)((c * 31 + i * 17) & 255) * 0.0625 + 1.0;
        }
    }
    int64_t chunk_updates = 0;
    for (int t = 0; t < chunk_ticks; ++t) {
        for (int c = 0; c < N_CHUNKS; ++c) {
            double drive = (double)(((t * 13 + c * 7) & 31) - 16) * 0.0078125;
            update_chunk_inplace(chunks[c], drive);
            chunk_updates += CHUNK_LEN;
        }
    }
    double chunk_sum = 0.0;
    for (int c = 0; c < N_CHUNKS; ++c) {
        for (int i = 0; i < CHUNK_LEN; ++i) {
            chunk_sum += chunks[c][i];
        }
    }

    /* Pillar 4: Zero-copy transform buffer checksum / FFI-upload linear scan (per-16-elem tile digest) */
    Fnv64 h;
    h.hi = (uint32_t)FNV_INIT_HI;
    h.lo = (uint32_t)FNV_INIT_LO;
    int64_t bytes_scanned = 0;
    for (int pass = 0; pass < upload_passes; ++pass) {
        int64_t salt = (int64_t)(pass + 1) * 131LL;
        for (int b = 0; b < N_ENTITIES; b += 16) {
            double sp = 0.0;
            double sv = 0.0;
            for (int k = 0; k < 16; ++k) {
                int i = b + k;
                sp += (double)px[i] + (double)py[i] * 1.5 + (double)pz[i] * 2.25;
                sv += (double)vx[i] + (double)vy[i] * 1.25 + (double)vz[i] * 1.75;
            }
            int64_t qp = ri64(sp * 4096.0);
            int64_t qv = ri64(sv * 4096.0);
            h = fnv_mix_i64(h, qp ^ (qv * 31LL) ^ salt);
        }
        bytes_scanned += (int64_t)N_ENTITIES * 6LL * (int64_t)sizeof(float);
        for (int c = 0; c < N_CHUNKS; ++c) {
            const double *ch = chunks[c];
            for (int b = 0; b < CHUNK_LEN; b += 16) {
                double sc = 0.0;
                for (int k = 0; k < 16; ++k) {
                    sc += ch[b + k];
                }
                h = fnv_mix_i64(h, ri64(sc * 4096.0) ^ salt);
            }
            bytes_scanned += (int64_t)CHUNK_LEN * (int64_t)sizeof(double);
        }
        double sa = 0.0;
        for (int d = 0; d < assets.alive; ++d) {
            sa += assets.dense_vals[d];
        }
        h = fnv_mix_i64(h, ri64(sa * 4096.0) ^ salt);
        bytes_scanned += assets.alive * (int64_t)sizeof(double);
    }

    printf("ecs_min_aws_4_pillars scale=%d entities=%d phys_steps=%d asset_ops=%d chunks=%dx%d chunk_ticks=%d upload_passes=%d\n",
           scale, N_ENTITIES, phys_steps, asset_ops, N_CHUNKS, CHUNK_LEN, chunk_ticks, upload_passes);
    printf("p1_f32_soa pos_e4=%" PRId64 " vel_e4=%" PRId64 " bounces=%" PRId64 "\n",
           ri64(pos_sum * 10000.0), ri64(vel_sum * 10000.0), bounces);
    printf("p2_handles hits=%" PRId64 " aba_rejects=%" PRId64 " misses=%" PRId64 " despawns=%" PRId64
           " respawns=%" PRId64 " alive=%" PRId64 " asset_e4=%" PRId64 "\n",
           hits, aba_rejects, misses, despawns, respawns, assets.alive, ri64(asset_acc * 10000.0));
    printf("p3_chunks chunk_e4=%" PRId64 " chunk_updates=%" PRId64 "\n",
           ri64(chunk_sum * 10000.0), chunk_updates);
    printf("p4_upload bytes_scanned=%" PRId64 " fnv64=%08x%08x\n",
           bytes_scanned, h.hi, h.lo);

    for (int c = 0; c < N_CHUNKS; ++c) {
        free(chunks[c]);
    }
    free(px);
    free(py);
    free(pz);
    free(vx);
    free(vy);
    free(vz);
    return 0;
}
