/* Progressive Refinement Radiosity Solver with Analytic Finite-Area Form Factors and
 * 2x2 Stratified Ray-AABB Occlusion over a Subdivided 3D Cornell Box (608 patches).
 * C99 reference implementation matching render_radiosity_hemicube.zed bit-for-bit.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>

#define N_PATCHES 608
#define STRIDE_G 16
#define GEOM_LEN (N_PATCHES * STRIDE_G)

#define OFF_BR 0
#define OFF_BG 608
#define OFF_BB 1216
#define OFF_DR 1824
#define OFF_DG 2432
#define OFF_DB 3040
#define OFF_FF 3648
#define STATE_LEN 4256

#define PI_VAL 3.14159265358979323846
#define RAY_EPS 1.0e-4
#define COS_EPS 1.0e-6
#define CONV_EPS 1.0e-9

static inline double fmin2(double a, double b) { return a < b ? a : b; }
static inline double fmax2(double a, double b) { return a > b ? a : b; }
static inline double clamp_d(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static inline double sinv(double d) {
    if (d > -1.0e-12 && d < 1.0e-12) return d < 0.0 ? -1.0e12 : 1.0e12;
    return 1.0 / d;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int add_face(
    double *g, double *st, int base,
    double ox, double oy, double oz,
    double ux, double uy, double uz,
    double vx, double vy, double vz,
    double nx, double ny, double nz,
    int nu, int nv,
    double rr, double rg, double rb,
    int emit_mode
) {
    double du = 1.0 / (double)nu;
    double dv = 1.0 / (double)nv;
    double u_len = sqrt(ux * ux + uy * uy + uz * uz);
    double v_len = sqrt(vx * vx + vy * vy + vz * vz);
    double area = (u_len * du) * (v_len * dv);
    double hux = 0.5 * du * ux, huy = 0.5 * du * uy, huz = 0.5 * du * uz;
    double hvx = 0.5 * dv * vx, hvy = 0.5 * dv * vy, hvz = 0.5 * dv * vz;
    int idx = base;
    for (int iv = 0; iv < nv; iv++) {
        double tv = ((double)iv + 0.5) * dv;
        for (int iu = 0; iu < nu; iu++) {
            double tu = ((double)iu + 0.5) * du;
            int o = idx * STRIDE_G;
            g[o + 0] = ox + tu * ux + tv * vx;
            g[o + 1] = oy + tu * uy + tv * vy;
            g[o + 2] = oz + tu * uz + tv * vz;
            g[o + 3] = nx;
            g[o + 4] = ny;
            g[o + 5] = nz;
            g[o + 6] = hux;
            g[o + 7] = huy;
            g[o + 8] = huz;
            g[o + 9] = hvx;
            g[o + 10] = hvy;
            g[o + 11] = hvz;
            g[o + 12] = area;
            g[o + 13] = rr;
            g[o + 14] = rg;
            g[o + 15] = rb;
            if (emit_mode == 1 && iu >= 2 && iu <= 5 && iv >= 2 && iv <= 5) {
                st[OFF_BR + idx] = 18.0;
                st[OFF_BG + idx] = 14.4;
                st[OFF_BB + idx] = 9.6;
                st[OFF_DR + idx] = 18.0;
                st[OFF_DG + idx] = 14.4;
                st[OFF_DB + idx] = 9.6;
            }
            idx++;
        }
    }
    return idx;
}

static int add_block(
    double *g, double *st, int base,
    double x0, double z0, double w, double h, int nu, int nv_side,
    double rr, double rg, double rb
) {
    int i = base;
    i = add_face(g, st, i, x0, h, z0, w, 0.0, 0.0, 0.0, 0.0, w, 0.0, 1.0, 0.0, nu, nu, rr, rg, rb, 0);
    i = add_face(g, st, i, x0, 0.0, z0, w, 0.0, 0.0, 0.0, h, 0.0, 0.0, 0.0, -1.0, nu, nv_side, rr, rg, rb, 0);
    i = add_face(g, st, i, x0, 0.0, z0 + w, w, 0.0, 0.0, 0.0, h, 0.0, 0.0, 0.0, 1.0, nu, nv_side, rr, rg, rb, 0);
    i = add_face(g, st, i, x0, 0.0, z0, 0.0, 0.0, w, 0.0, h, 0.0, -1.0, 0.0, 0.0, nu, nv_side, rr, rg, rb, 0);
    i = add_face(g, st, i, x0 + w, 0.0, z0, 0.0, 0.0, w, 0.0, h, 0.0, 1.0, 0.0, 0.0, nu, nv_side, rr, rg, rb, 0);
    return i;
}

static void build_scene(double *g, double *st) {
    int i = 0;
    /* Outer Cornell box [0, 1]^3: floor, ceiling (with 4x4 central area light), back, left, right, front */
    i = add_face(g, st, i, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 1.0, 0.0, 8, 8, 0.73, 0.73, 0.73, 0);
    i = add_face(g, st, i, 0.0, 1.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, -1.0, 0.0, 8, 8, 0.73, 0.73, 0.73, 1);
    i = add_face(g, st, i, 0.0, 0.0, 1.0, 1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, -1.0, 8, 8, 0.73, 0.73, 0.73, 0);
    i = add_face(g, st, i, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.0, 0.0, 8, 8, 0.65, 0.05, 0.05, 0);
    i = add_face(g, st, i, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 1.0, 0.0, -1.0, 0.0, 0.0, 8, 8, 0.12, 0.45, 0.15, 0);
    i = add_face(g, st, i, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0, 8, 8, 0.28, 0.28, 0.28, 0);
    /* Short block [0.55, 0.85] x [0, 0.30] x [0.20, 0.50] and Tall block [0.15, 0.45] x [0, 0.60] x [0.55, 0.85] */
    i = add_block(g, st, i, 0.55, 0.20, 0.30, 0.30, 4, 4, 0.72, 0.68, 0.60);
    i = add_block(g, st, i, 0.15, 0.55, 0.30, 0.60, 4, 8, 0.68, 0.72, 0.76);
    (void)i;
}

static inline int ray_hits_box(
    double ox, double oy, double oz,
    double dx, double dy, double dz,
    double bx0, double by0, double bz0,
    double bx1, double by1, double bz1
) {
    double ix = sinv(dx);
    double iy = sinv(dy);
    double iz = sinv(dz);
    double tx0 = (bx0 - ox) * ix;
    double tx1 = (bx1 - ox) * ix;
    double ty0 = (by0 - oy) * iy;
    double ty1 = (by1 - oy) * iy;
    double tz0 = (bz0 - oz) * iz;
    double tz1 = (bz1 - oz) * iz;
    double tmin = fmax2(fmax2(fmin2(tx0, tx1), fmin2(ty0, ty1)), fmin2(tz0, tz1));
    double tmax = fmin2(fmin2(fmax2(tx0, tx1), fmax2(ty0, ty1)), fmax2(tz0, tz1));
    return tmax >= fmax2(tmin, RAY_EPS) && tmin <= 1.0 - RAY_EPS;
}

static inline int seg_visible(double ox, double oy, double oz, double tx, double ty, double tz) {
    double dx = tx - ox;
    double dy = ty - oy;
    double dz = tz - oz;
    if (ray_hits_box(ox, oy, oz, dx, dy, dz, 0.55, 0.00, 0.20, 0.85, 0.30, 0.50)) return 0;
    if (ray_hits_box(ox, oy, oz, dx, dy, dz, 0.15, 0.00, 0.55, 0.45, 0.60, 0.85)) return 0;
    return 1;
}

static int patch_visibility(double ox, double oy, double oz, const double *g, int jo) {
    double bx = g[jo + 0] + RAY_EPS * g[jo + 3];
    double by = g[jo + 1] + RAY_EPS * g[jo + 4];
    double bz = g[jo + 2] + RAY_EPS * g[jo + 5];
    double hux = 0.5 * g[jo + 6];
    double huy = 0.5 * g[jo + 7];
    double huz = 0.5 * g[jo + 8];
    double hvx = 0.5 * g[jo + 9];
    double hvy = 0.5 * g[jo + 10];
    double hvz = 0.5 * g[jo + 11];
    int v0 = seg_visible(ox, oy, oz, bx - hux - hvx, by - huy - hvy, bz - huz - hvz);
    int v1 = seg_visible(ox, oy, oz, bx + hux - hvx, by + huy - hvy, bz + huz - hvz);
    int v2 = seg_visible(ox, oy, oz, bx - hux + hvx, by - huy + hvy, bz - huz + hvz);
    int v3 = seg_visible(ox, oy, oz, bx + hux + hvx, by + huy + hvy, bz + huz + hvz);
    return v0 + v1 + v2 + v3;
}

static int pick_shooter(const double *g, const double *st, double *out_flux) {
    int best = -1;
    double best_flux = 0.0;
    for (int i = 0; i < N_PATCHES; i++) {
        double area = g[i * STRIDE_G + 12];
        double flux = area * (st[OFF_DR + i] + st[OFF_DG + i] + st[OFF_DB + i]);
        if (flux > best_flux) {
            best_flux = flux;
            best = i;
        }
    }
    *out_flux = best_flux;
    return best;
}

static double compute_form_factors(
    const double *g, double *st, int si,
    int64_t *ff_evals, int64_t *vis_rays, int64_t *vis_occ
) {
    int io = si * STRIDE_G;
    double px = g[io + 0], py = g[io + 1], pz = g[io + 2];
    double nx = g[io + 3], ny = g[io + 4], nz = g[io + 5];
    double ox = px + RAY_EPS * nx, oy = py + RAY_EPS * ny, oz = pz + RAY_EPS * nz;
    double row_sum = 0.0;
    int64_t ev = 0, vr = 0, vo = 0;
    for (int j = 0; j < N_PATCHES; j++) {
        if (j == si) {
            st[OFF_FF + j] = 0.0;
        } else {
            int jo = j * STRIDE_G;
            double dx = g[jo + 0] - px;
            double dy = g[jo + 1] - py;
            double dz = g[jo + 2] - pz;
            double r2 = dx * dx + dy * dy + dz * dz;
            double inv_r = r2 > 1.0e-12 ? 1.0 / sqrt(r2) : 0.0;
            double cos_i = (nx * dx + ny * dy + nz * dz) * inv_r;
            double cos_j = (0.0 - (g[jo + 3] * dx + g[jo + 4] * dy + g[jo + 5] * dz)) * inv_r;
            if (cos_i > COS_EPS && cos_j > COS_EPS) {
                int vis_hits = patch_visibility(ox, oy, oz, g, jo);
                vr += 4;
                vo += (int64_t)(4 - vis_hits);
                ev += 1;
                if (vis_hits > 0) {
                    double area_j = g[jo + 12];
                    double ff = (double)vis_hits * 0.25 * (cos_i * cos_j) / (PI_VAL * r2 + area_j) * area_j;
                    st[OFF_FF + j] = ff;
                    row_sum += ff;
                } else {
                    st[OFF_FF + j] = 0.0;
                }
            } else {
                st[OFF_FF + j] = 0.0;
            }
        }
    }
    *ff_evals += ev;
    *vis_rays += vr;
    *vis_occ += vo;
    return row_sum;
}

static void shoot_from(const double *g, double *st, int si, double row_sum) {
    double ff_scale = row_sum > 1.0 ? 1.0 / row_sum : 1.0;
    double area_i = g[si * STRIDE_G + 12];
    double dbr = st[OFF_DR + si];
    double dbg = st[OFF_DG + si];
    double dbb = st[OFF_DB + si];
    for (int j = 0; j < N_PATCHES; j++) {
        double ff = st[OFF_FF + j];
        if (ff > 0.0) {
            int jo = j * STRIDE_G;
            double w = ff * ff_scale * area_i / g[jo + 12];
            double dr = g[jo + 13] * dbr * w;
            double dg = g[jo + 14] * dbg * w;
            double db = g[jo + 15] * dbb * w;
            st[OFF_BR + j] += dr;
            st[OFF_BG + j] += dg;
            st[OFF_BB + j] += db;
            st[OFF_DR + j] += dr;
            st[OFF_DG + j] += dg;
            st[OFF_DB + j] += db;
        }
    }
    st[OFF_DR + si] = 0.0;
    st[OFF_DG + si] = 0.0;
    st[OFF_DB + si] = 0.0;
}

static inline int to_u8(double x) {
    double c = fmax2(0.0, x);
    double mapped = clamp_d(c * (2.51 * c + 0.03) / (c * (2.43 * c + 0.59) + 0.14), 0.0, 1.0);
    int v = (int)(sqrt(mapped) * 255.0 + 0.5);
    return v < 0 ? 0 : (v > 255 ? 255 : v);
}

static inline uint64_t fnv_b(uint64_t h, int b) {
    return (h ^ (uint64_t)(b & 255)) * 1099511628211ULL;
}

static inline uint64_t fnv_u32(uint64_t h, uint32_t v) {
    h = fnv_b(h, (int)(v & 255U));
    h = fnv_b(h, (int)((v >> 8) & 255U));
    h = fnv_b(h, (int)((v >> 16) & 255U));
    h = fnv_b(h, (int)((v >> 24) & 255U));
    return h;
}

static int parse_scale(const char *s) {
    int acc = 0;
    int ok = s != NULL && s[0] != '\0';
    for (int i = 0; ok && s[i] != '\0'; i++) {
        int d = (int)(unsigned char)s[i] - 48;
        if (d >= 0 && d <= 9 && acc * 10 + d <= 1000000) {
            acc = acc * 10 + d;
        } else {
            ok = 0;
        }
    }
    return (ok && acc > 0) ? acc : 1;
}

int main(int argc, char **argv) {
    static double geom[GEOM_LEN];
    static double st[STATE_LEN];
    int scale = argc > 1 ? parse_scale(argv[1]) : 1;
    int max_shots = 128 * scale;
    for (int i = 0; i < GEOM_LEN; i++) geom[i] = 0.0;
    for (int i = 0; i < STATE_LEN; i++) st[i] = 0.0;
    build_scene(geom, st);

    double init_energy = 0.0;
    for (int i = 0; i < N_PATCHES; i++) {
        double area = geom[i * STRIDE_G + 12];
        init_energy += area * (st[OFF_BR + i] + st[OFF_BG + i] + st[OFF_BB + i]);
    }

    int shots_done = 0;
    int64_t ff_evals = 0, vis_rays = 0, vis_occ = 0;
    for (int s = 0; s < max_shots; s++) {
        double flux = 0.0;
        int si = pick_shooter(geom, st, &flux);
        if (si < 0 || flux < CONV_EPS) break;
        double row_sum = compute_form_factors(geom, st, si, &ff_evals, &vis_rays, &vis_occ);
        shoot_from(geom, st, si, row_sum);
        shots_done++;
    }

    double tot_rad = 0.0, tot_unshot = 0.0;
    double sum_r = 0.0, sum_g = 0.0, sum_b = 0.0;
    double red_bleed = 0.0, green_bleed = 0.0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N_PATCHES; i++) {
        double area = geom[i * STRIDE_G + 12];
        double br = st[OFF_BR + i];
        double bg = st[OFF_BG + i];
        double bb = st[OFF_BB + i];
        tot_rad += area * (br + bg + bb);
        tot_unshot += area * (st[OFF_DR + i] + st[OFF_DG + i] + st[OFF_DB + i]);
        sum_r += br;
        sum_g += bg;
        sum_b += bb;
        if (i >= 128 && i < 192) {
            int iu = (i - 128) % 8;
            if (iu < 4) red_bleed += br - bb;
            else green_bleed += bg - bb;
        }
        int r8 = to_u8(br);
        int g8 = to_u8(bg);
        int b8 = to_u8(bb);
        h = fnv_b(fnv_b(fnv_b(h, r8), g8), b8);
        uint32_t qr = (uint32_t)round_i64(clamp_d(br, 0.0, 1000.0) * 10000.0);
        uint32_t qg = (uint32_t)round_i64(clamp_d(bg, 0.0, 1000.0) * 10000.0);
        uint32_t qb = (uint32_t)round_i64(clamp_d(bb, 0.0, 1000.0) * 10000.0);
        h = fnv_u32(fnv_u32(fnv_u32(h, qr), qg), qb);
    }

    double inv_n = 1.0 / (double)N_PATCHES;
    double conv_pct = (1.0 - tot_unshot / init_energy) * 100.0;
    printf(
        "render_radiosity_hemicube scale=%d patches=%d shots=%d/%d subsamples=4\n"
        "energy init_e6=%lld final_radiosity_e6=%lld unshot_e6=%lld conv_pct_e4=%lld "
        "ff_evals=%lld vis_rays=%lld vis_occluded=%lld\n"
        "color mean_r_e6=%lld mean_g_e6=%lld mean_b_e6=%lld red_bleed_e6=%lld "
        "green_bleed_e6=%lld fnv64=%016llx\n",
        scale, N_PATCHES, shots_done, max_shots,
        (long long)round_i64(init_energy * 1.0e6),
        (long long)round_i64(tot_rad * 1.0e6),
        (long long)round_i64(tot_unshot * 1.0e6),
        (long long)round_i64(conv_pct * 1.0e4),
        (long long)ff_evals, (long long)vis_rays, (long long)vis_occ,
        (long long)round_i64(sum_r * inv_n * 1.0e6),
        (long long)round_i64(sum_g * inv_n * 1.0e6),
        (long long)round_i64(sum_b * inv_n * 1.0e6),
        (long long)round_i64(red_bleed / 32.0 * 1.0e6),
        (long long)round_i64(green_bleed / 32.0 * 1.0e6),
        (unsigned long long)h
    );
    return 0;
}
