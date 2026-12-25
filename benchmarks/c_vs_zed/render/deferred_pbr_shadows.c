/*
 * Deferred PBR Metallic-Roughness Cook-Torrance BRDF + 3x3 PCF Shadow-Map Rasterizer:
 *   - 96x96 G-buffer framebuffer (depth, world pos, world normal, albedo, metallic, roughness)
 *   - 4 orbiting shadow-casting lights, each with a 96x96 depth shadow map
 *   - Procedural 3D triangle-mesh scene: subdivided ground & studio walls, 3 hero PBR spheres
 *     (brushed gold, glossy ceramic crimson, satin titanium), 8 architectural pillars/boxes,
 *     and a rotating copper torus casting curved shadows across the scene
 *   - Perspective-correct barycentric rasterizer for both shadow passes and G-buffer pass
 *   - Deferred Cook-Torrance GGX microfacet specular + energy-conserving Lambertian diffuse
 *     with Schlick Fresnel, 3x3 PCF slope-biased shadow filtering, Reinhard tone mapping,
 *     and Rec.709 luminance sum + exact 64-bit FNV-1a pixel hash
 *
 * Strict IEEE-754 double + hardware sqrt() only (zero libm trig/pow/exp) for
 * 100% bit-identical parity with benchmarks/c_vs_zed/render/deferred_pbr_shadows.zed.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define FB_W 96
#define FB_H 96
#define FB_PIXELS (FB_W * FB_H)
#define SM_W 96
#define SM_H 96
#define SM_PIXELS (SM_W * SM_H)
#define N_LIGHTS 4
#define N_FRAMES 36
#define GBUF_STRIDE 12
#define VERT_STRIDE 11

#define MAX_VERTS 4096
#define MAX_TRIS 4096

#define M32 0xffffffffULL
#define PI_D 3.14159265358979323846
#define INV_PI_D 0.31830988618379067154
#define HALF_PI_D 1.57079632679489661923

typedef struct {
    double x, y, z;
} Vec3;

typedef struct {
    double x, y, z, w;
} Vec4;

typedef struct {
    double m[16];
} Mat4;

typedef struct {
    double c, s;
} SinCos;

typedef struct {
    Vec3 pos;
    Vec3 col;
    Mat4 vp;
} Light;

typedef struct {
    double *verts;
    int64_t *tris;
    int64_t n_verts;
    int64_t n_tris;
} Mesh;

static double fmin2(double a, double b) {
    return a < b ? a : b;
}

static double fmax2(double a, double b) {
    return a > b ? a : b;
}

static double clamp_d(double x, double lo, double hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static double clamp01(double x) {
    return clamp_d(x, 0.0, 1.0);
}

static int64_t imin2(int64_t a, int64_t b) {
    return a < b ? a : b;
}

static int64_t imax2(int64_t a, int64_t b) {
    return a > b ? a : b;
}

static double pow5(double x) {
    double x2 = x * x;
    return x2 * x2 * x;
}

static int64_t to_int_floor(double x) {
    int64_t i = (int64_t)x;
    if ((double)i > x) return i - 1;
    return i;
}

static int64_t to_q(double x, double scale_f) {
    return (int64_t)(x * scale_f + 0.5);
}

static Vec3 v3(double x, double y, double z) {
    Vec3 r = {x, y, z};
    return r;
}

static Vec3 v3_add(Vec3 a, Vec3 b) {
    return v3(a.x + b.x, a.y + b.y, a.z + b.z);
}

static Vec3 v3_sub(Vec3 a, Vec3 b) {
    return v3(a.x - b.x, a.y - b.y, a.z - b.z);
}

static Vec3 v3_mul(Vec3 a, Vec3 b) {
    return v3(a.x * b.x, a.y * b.y, a.z * b.z);
}

static Vec3 v3_scale(Vec3 a, double s) {
    return v3(a.x * s, a.y * s, a.z * s);
}

static double v3_dot(Vec3 a, Vec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static Vec3 v3_cross(Vec3 a, Vec3 b) {
    return v3(
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    );
}

static Vec3 v3_norm(Vec3 a) {
    double l = sqrt(v3_dot(a, a));
    if (l > 1.0e-12) return v3_scale(a, 1.0 / l);
    return v3(0.0, 1.0, 0.0);
}

static SinCos sincos_unit(double u) {
    double u_wrap = u - (double)to_int_floor(u);
    double q = u_wrap * 4.0;
    int64_t quad = (int64_t)q;
    double frac = q - (double)quad;
    double t = (frac - 0.5) * HALF_PI_D;
    double t2 = t * t;
    double st = t * (1.0 + t2 * (-1.0 / 6.0 + t2 * (1.0 / 120.0 + t2 * (-1.0 / 5040.0 + t2 * (1.0 / 362880.0)))));
    double ct = 1.0 + t2 * (-0.5 + t2 * (1.0 / 24.0 + t2 * (-1.0 / 720.0 + t2 * (1.0 / 40320.0))));
    double inv_s2 = 0.70710678118654752440;
    double c0 = (ct - st) * inv_s2;
    double s0 = (st + ct) * inv_s2;
    double inv_l = 1.0 / sqrt(c0 * c0 + s0 * s0);
    double c1 = c0 * inv_l;
    double s1 = s0 * inv_l;
    int64_t qm = quad & 3;
    SinCos sc;
    if (qm == 0) {
        sc.c = c1; sc.s = s1;
    } else if (qm == 1) {
        sc.c = -s1; sc.s = c1;
    } else if (qm == 2) {
        sc.c = -c1; sc.s = -s1;
    } else {
        sc.c = s1; sc.s = -c1;
    }
    return sc;
}

static Mat4 mat4_mul(Mat4 a, Mat4 b) {
    Mat4 r;
    for (int64_t row = 0; row < 4; row++) {
        for (int64_t col = 0; col < 4; col++) {
            double s = 0.0;
            for (int64_t k = 0; k < 4; k++) {
                s += a.m[row * 4 + k] * b.m[k * 4 + col];
            }
            r.m[row * 4 + col] = s;
        }
    }
    return r;
}

static Vec4 mat4_mul_v3(Mat4 m, Vec3 p) {
    Vec4 r;
    r.x = m.m[0] * p.x + m.m[1] * p.y + m.m[2] * p.z + m.m[3];
    r.y = m.m[4] * p.x + m.m[5] * p.y + m.m[6] * p.z + m.m[7];
    r.z = m.m[8] * p.x + m.m[9] * p.y + m.m[10] * p.z + m.m[11];
    r.w = m.m[12] * p.x + m.m[13] * p.y + m.m[14] * p.z + m.m[15];
    return r;
}

static Mat4 mat4_look_at(Vec3 eye, Vec3 target, Vec3 up) {
    Vec3 f = v3_norm(v3_sub(target, eye));
    Vec3 r = v3_norm(v3_cross(f, up));
    Vec3 u = v3_cross(r, f);
    Mat4 m;
    m.m[0] = r.x;  m.m[1] = r.y;  m.m[2] = r.z;  m.m[3] = -v3_dot(r, eye);
    m.m[4] = u.x;  m.m[5] = u.y;  m.m[6] = u.z;  m.m[7] = -v3_dot(u, eye);
    m.m[8] = -f.x; m.m[9] = -f.y; m.m[10] = -f.z; m.m[11] = v3_dot(f, eye);
    m.m[12] = 0.0; m.m[13] = 0.0; m.m[14] = 0.0; m.m[15] = 1.0;
    return m;
}

static Mat4 mat4_persp(double focal, double znear, double zfar) {
    Mat4 m;
    for (int64_t i = 0; i < 16; i++) m.m[i] = 0.0;
    double inv_range = 1.0 / (zfar - znear);
    m.m[0] = focal;
    m.m[5] = focal;
    m.m[10] = -(zfar + znear) * inv_range;
    m.m[11] = -2.0 * zfar * znear * inv_range;
    m.m[14] = -1.0;
    return m;
}

static int64_t mesh_add_vert(
    Mesh *mesh, Vec3 p, Vec3 n, Vec3 alb, double met, double rough
) {
    int64_t id = mesh->n_verts;
    int64_t base = id * VERT_STRIDE;
    mesh->verts[base + 0] = p.x;
    mesh->verts[base + 1] = p.y;
    mesh->verts[base + 2] = p.z;
    mesh->verts[base + 3] = n.x;
    mesh->verts[base + 4] = n.y;
    mesh->verts[base + 5] = n.z;
    mesh->verts[base + 6] = alb.x;
    mesh->verts[base + 7] = alb.y;
    mesh->verts[base + 8] = alb.z;
    mesh->verts[base + 9] = met;
    mesh->verts[base + 10] = rough;
    mesh->n_verts = id + 1;
    return id;
}

static void mesh_add_tri(Mesh *mesh, int64_t a, int64_t b, int64_t c) {
    int64_t base = mesh->n_tris * 3;
    mesh->tris[base + 0] = a;
    mesh->tris[base + 1] = b;
    mesh->tris[base + 2] = c;
    mesh->n_tris = mesh->n_tris + 1;
}

static void mesh_add_quad(
    Mesh *mesh, Vec3 p0, Vec3 p1, Vec3 p2, Vec3 p3, Vec3 n, Vec3 alb, double met, double rough
) {
    int64_t i0 = mesh_add_vert(mesh, p0, n, alb, met, rough);
    int64_t i1 = mesh_add_vert(mesh, p1, n, alb, met, rough);
    int64_t i2 = mesh_add_vert(mesh, p2, n, alb, met, rough);
    int64_t i3 = mesh_add_vert(mesh, p3, n, alb, met, rough);
    mesh_add_tri(mesh, i0, i1, i2);
    mesh_add_tri(mesh, i0, i2, i3);
}

static void mesh_add_box(
    Mesh *mesh, Vec3 c, Vec3 h, Vec3 alb, double met, double rough
) {
    double x0 = c.x - h.x, x1 = c.x + h.x;
    double y0 = c.y - h.y, y1 = c.y + h.y;
    double z0 = c.z - h.z, z1 = c.z + h.z;
    mesh_add_quad(mesh, v3(x0, y0, z1), v3(x1, y0, z1), v3(x1, y1, z1), v3(x0, y1, z1), v3(0, 0, 1), alb, met, rough);
    mesh_add_quad(mesh, v3(x1, y0, z0), v3(x0, y0, z0), v3(x0, y1, z0), v3(x1, y1, z0), v3(0, 0, -1), alb, met, rough);
    mesh_add_quad(mesh, v3(x1, y0, z1), v3(x1, y0, z0), v3(x1, y1, z0), v3(x1, y1, z1), v3(1, 0, 0), alb, met, rough);
    mesh_add_quad(mesh, v3(x0, y0, z0), v3(x0, y0, z1), v3(x0, y1, z1), v3(x0, y1, z0), v3(-1, 0, 0), alb, met, rough);
    mesh_add_quad(mesh, v3(x0, y1, z1), v3(x1, y1, z1), v3(x1, y1, z0), v3(x0, y1, z0), v3(0, 1, 0), alb, met, rough);
    mesh_add_quad(mesh, v3(x0, y0, z0), v3(x1, y0, z0), v3(x1, y0, z1), v3(x0, y0, z1), v3(0, -1, 0), alb, met, rough);
}

static void mesh_add_sphere(
    Mesh *mesh, Vec3 center, double radius, int64_t stacks, int64_t slices,
    Vec3 alb, double met, double rough
) {
    int64_t v_start = mesh->n_verts;
    for (int64_t i = 0; i <= stacks; i++) {
        double v_t = (double)i / (double)stacks;
        SinCos sc_lat = sincos_unit(v_t * 0.5);
        double cy = sc_lat.c;
        double sy = sc_lat.s;
        for (int64_t j = 0; j <= slices; j++) {
            double u_t = (double)j / (double)slices;
            SinCos sc_lon = sincos_unit(u_t);
            Vec3 n = v3(sy * sc_lon.c, cy, sy * sc_lon.s);
            Vec3 p = v3_add(center, v3_scale(n, radius));
            mesh_add_vert(mesh, p, n, alb, met, rough);
        }
    }
    int64_t ring = slices + 1;
    for (int64_t i = 0; i < stacks; i++) {
        for (int64_t j = 0; j < slices; j++) {
            int64_t a = v_start + i * ring + j;
            int64_t b = a + ring;
            int64_t c = b + 1;
            int64_t d = a + 1;
            mesh_add_tri(mesh, a, c, b);
            mesh_add_tri(mesh, a, d, c);
        }
    }
}

static void mesh_add_torus(
    Mesh *mesh, Vec3 center, double r_maj, double r_min, int64_t seg_u, int64_t seg_v,
    double rot_u, Vec3 alb, double met, double rough
) {
    SinCos sc_rot = sincos_unit(rot_u);
    int64_t v_start = mesh->n_verts;
    for (int64_t i = 0; i <= seg_u; i++) {
        SinCos scu = sincos_unit((double)i / (double)seg_u);
        for (int64_t j = 0; j <= seg_v; j++) {
            SinCos scv = sincos_unit((double)j / (double)seg_v);
            double rad = r_maj + r_min * scv.c;
            double lx = rad * scu.c;
            double ly = r_min * scv.s;
            double lz = rad * scu.s;
            double nx0 = scv.c * scu.c;
            double ny0 = scv.s;
            double nz0 = scv.c * scu.s;
            /* Tilt around X by 0.55 rad (~31.5 deg), then spin around Y by rot_u */
            double ct = 0.8525245220595057;
            double st = 0.5226872289306592;
            double tx = lx;
            double ty = ly * ct - lz * st;
            double tz = ly * st + lz * ct;
            double tnx = nx0;
            double tny = ny0 * ct - nz0 * st;
            double tnz = ny0 * st + nz0 * ct;
            Vec3 p = v3(
                center.x + tx * sc_rot.c + tz * sc_rot.s,
                center.y + ty,
                center.z - tx * sc_rot.s + tz * sc_rot.c
            );
            Vec3 n = v3_norm(v3(
                tnx * sc_rot.c + tnz * sc_rot.s,
                tny,
                -tnx * sc_rot.s + tnz * sc_rot.c
            ));
            mesh_add_vert(mesh, p, n, alb, met, rough);
        }
    }
    int64_t ring = seg_v + 1;
    for (int64_t i = 0; i < seg_u; i++) {
        for (int64_t j = 0; j < seg_v; j++) {
            int64_t a = v_start + i * ring + j;
            int64_t b = a + ring;
            int64_t c = b + 1;
            int64_t d = a + 1;
            mesh_add_tri(mesh, a, b, c);
            mesh_add_tri(mesh, a, c, d);
        }
    }
}

static void build_scene(Mesh *mesh, double frame_u) {
    mesh->n_verts = 0;
    mesh->n_tris = 0;

    /* 1. Subdivided 8x8 ground plane with subtle checkerboard material variation */
    for (int64_t gz = 0; gz < 8; gz++) {
        for (int64_t gx = 0; gx < 8; gx++) {
            double x0 = -3.6 + (double)gx * 0.9;
            double x1 = x0 + 0.9;
            double z0 = -3.6 + (double)gz * 0.9;
            double z1 = z0 + 0.9;
            int64_t chk = (gx + gz) & 1;
            Vec3 alb = chk == 0 ? v3(0.42, 0.44, 0.47) : v3(0.28, 0.30, 0.33);
            double rough = chk == 0 ? 0.58 : 0.72;
            mesh_add_quad(
                mesh,
                v3(x0, 0.0, z1), v3(x1, 0.0, z1), v3(x1, 0.0, z0), v3(x0, 0.0, z0),
                v3(0.0, 1.0, 0.0), alb, 0.06, rough
            );
        }
    }

    /* 2. Back studio wall (4x3 grid) */
    for (int64_t wy = 0; wy < 3; wy++) {
        for (int64_t wx = 0; wx < 4; wx++) {
            double x0 = -3.6 + (double)wx * 1.8;
            double x1 = x0 + 1.8;
            double y0 = (double)wy * 1.2;
            double y1 = y0 + 1.2;
            mesh_add_quad(
                mesh,
                v3(x0, y0, -3.2), v3(x1, y0, -3.2), v3(x1, y1, -3.2), v3(x0, y1, -3.2),
                v3(0.0, 0.0, 1.0), v3(0.54, 0.52, 0.49), 0.02, 0.82
            );
        }
    }

    /* 3. Three hero PBR spheres */
    mesh_add_sphere(mesh, v3(-1.12, 0.78, -0.35), 0.78, 10, 16, v3(0.95, 0.77, 0.34), 0.92, 0.22);
    mesh_add_sphere(mesh, v3(1.02, 0.68, 0.08), 0.68, 10, 16, v3(0.84, 0.16, 0.15), 0.05, 0.15);
    mesh_add_sphere(mesh, v3(-0.08, 0.56, 1.02), 0.56, 10, 16, v3(0.36, 0.62, 0.88), 0.76, 0.34);

    /* 4. Architectural pillars & plinths casting crisp shadows */
    mesh_add_box(mesh, v3(-2.35, 1.05, -1.65), v3(0.32, 1.05, 0.32), v3(0.72, 0.70, 0.66), 0.08, 0.64);
    mesh_add_box(mesh, v3(2.25, 0.90, -1.55), v3(0.30, 0.90, 0.30), v3(0.68, 0.72, 0.75), 0.12, 0.52);
    mesh_add_box(mesh, v3(0.05, 0.24, -1.75), v3(1.15, 0.24, 0.36), v3(0.32, 0.36, 0.40), 0.45, 0.40);
    mesh_add_box(mesh, v3(1.85, 0.42, 1.15), v3(0.26, 0.42, 0.26), v3(0.82, 0.60, 0.26), 0.82, 0.28);
    mesh_add_box(mesh, v3(-1.95, 0.36, 0.95), v3(0.28, 0.36, 0.28), v3(0.24, 0.68, 0.56), 0.18, 0.42);
    mesh_add_box(mesh, v3(-0.95, 0.18, -1.55), v3(0.22, 0.18, 0.22), v3(0.76, 0.36, 0.28), 0.15, 0.48);

    /* 5. Rotating copper torus hovering over the scene */
    mesh_add_torus(
        mesh, v3(0.02, 1.88, -0.22), 0.66, 0.18, 14, 10,
        frame_u, v3(0.92, 0.52, 0.36), 0.86, 0.24
    );
}

static void build_lights(Light lights[N_LIGHTS], double frame_u) {
    Mat4 proj = mat4_persp(1.35, 0.4, 18.0);
    Vec3 target = v3(0.0, 0.55, -0.15);
    Vec3 up = v3(0.0, 1.0, 0.0);

    SinCos s0 = sincos_unit(0.11 + frame_u * 0.25);
    lights[0].pos = v3(4.1 * s0.c, 4.8, 4.1 * s0.s);
    lights[0].col = v3(11.5, 10.6, 9.2);
    lights[0].vp = mat4_mul(proj, mat4_look_at(lights[0].pos, target, up));

    SinCos s1 = sincos_unit(0.38 - frame_u * 0.20);
    lights[1].pos = v3(3.8 * s1.c, 4.2, 3.8 * s1.s);
    lights[1].col = v3(4.8, 7.2, 11.2);
    lights[1].vp = mat4_mul(proj, mat4_look_at(lights[1].pos, target, up));

    SinCos s2 = sincos_unit(0.67 + frame_u * 0.15);
    lights[2].pos = v3(3.6 * s2.c, 3.6, 3.6 * s2.s);
    lights[2].col = v3(10.2, 5.4, 4.2);
    lights[2].vp = mat4_mul(proj, mat4_look_at(lights[2].pos, target, up));

    SinCos s3 = sincos_unit(0.89 - frame_u * 0.30);
    lights[3].pos = v3(3.2 * s3.c, 5.2, 3.2 * s3.s);
    lights[3].col = v3(5.6, 8.8, 6.2);
    lights[3].vp = mat4_mul(proj, mat4_look_at(lights[3].pos, target, up));
}

static double edge_fn(double ax, double ay, double bx, double by, double px, double py) {
    return (px - ax) * (by - ay) - (py - ay) * (bx - ax);
}

static int64_t rasterize_shadow_map(const Mesh *mesh, Mat4 vp, double *smap) {
    for (int64_t i = 0; i < SM_PIXELS; i++) smap[i] = 1.0;
    int64_t frags = 0;
    double half_w = 0.5 * (double)SM_W;
    double half_h = 0.5 * (double)SM_H;

    for (int64_t ti = 0; ti < mesh->n_tris; ti++) {
        int64_t i0 = mesh->tris[ti * 3 + 0] * VERT_STRIDE;
        int64_t i1 = mesh->tris[ti * 3 + 1] * VERT_STRIDE;
        int64_t i2 = mesh->tris[ti * 3 + 2] * VERT_STRIDE;

        Vec4 c0 = mat4_mul_v3(vp, v3(mesh->verts[i0], mesh->verts[i0 + 1], mesh->verts[i0 + 2]));
        Vec4 c1 = mat4_mul_v3(vp, v3(mesh->verts[i1], mesh->verts[i1 + 1], mesh->verts[i1 + 2]));
        Vec4 c2 = mat4_mul_v3(vp, v3(mesh->verts[i2], mesh->verts[i2 + 1], mesh->verts[i2 + 2]));
        if (c0.w <= 0.05 || c1.w <= 0.05 || c2.w <= 0.05) continue;

        double iw0 = 1.0 / c0.w, iw1 = 1.0 / c1.w, iw2 = 1.0 / c2.w;
        double sx0 = (c0.x * iw0 + 1.0) * half_w;
        double sy0 = (1.0 - c0.y * iw0) * half_h;
        double sz0 = c0.z * iw0 * 0.5 + 0.5;
        double sx1 = (c1.x * iw1 + 1.0) * half_w;
        double sy1 = (1.0 - c1.y * iw1) * half_h;
        double sz1 = c1.z * iw1 * 0.5 + 0.5;
        double sx2 = (c2.x * iw2 + 1.0) * half_w;
        double sy2 = (1.0 - c2.y * iw2) * half_h;
        double sz2 = c2.z * iw2 * 0.5 + 0.5;

        double area = edge_fn(sx0, sy0, sx1, sy1, sx2, sy2);
        if (area <= 1.0e-9) continue;
        double inv_area = 1.0 / area;

        int64_t min_x = imax2(0, to_int_floor(fmin2(sx0, fmin2(sx1, sx2))));
        int64_t max_x = imin2(SM_W - 1, to_int_floor(fmax2(sx0, fmax2(sx1, sx2))));
        int64_t min_y = imax2(0, to_int_floor(fmin2(sy0, fmin2(sy1, sy2))));
        int64_t max_y = imin2(SM_H - 1, to_int_floor(fmax2(sy0, fmax2(sy1, sy2))));

        for (int64_t py = min_y; py <= max_y; py++) {
            double pfy = (double)py + 0.5;
            for (int64_t px = min_x; px <= max_x; px++) {
                double pfx = (double)px + 0.5;
                double w0 = edge_fn(sx1, sy1, sx2, sy2, pfx, pfy);
                double w1 = edge_fn(sx2, sy2, sx0, sy0, pfx, pfy);
                double w2 = edge_fn(sx0, sy0, sx1, sy1, pfx, pfy);
                if (w0 >= 0.0 && w1 >= 0.0 && w2 >= 0.0) {
                    double b0 = w0 * inv_area;
                    double b1 = w1 * inv_area;
                    double b2 = w2 * inv_area;
                    double z = b0 * sz0 + b1 * sz1 + b2 * sz2;
                    int64_t idx = py * SM_W + px;
                    if (z >= 0.0 && z < smap[idx]) {
                        smap[idx] = z;
                        frags++;
                    }
                }
            }
        }
    }
    return frags;
}

static int64_t rasterize_gbuffer(const Mesh *mesh, Mat4 vp, double *gb) {
    for (int64_t i = 0; i < FB_PIXELS; i++) gb[i * GBUF_STRIDE] = 1.0;
    int64_t frags = 0;
    double half_w = 0.5 * (double)FB_W;
    double half_h = 0.5 * (double)FB_H;

    for (int64_t ti = 0; ti < mesh->n_tris; ti++) {
        int64_t i0 = mesh->tris[ti * 3 + 0] * VERT_STRIDE;
        int64_t i1 = mesh->tris[ti * 3 + 1] * VERT_STRIDE;
        int64_t i2 = mesh->tris[ti * 3 + 2] * VERT_STRIDE;

        Vec3 p0 = v3(mesh->verts[i0], mesh->verts[i0 + 1], mesh->verts[i0 + 2]);
        Vec3 p1 = v3(mesh->verts[i1], mesh->verts[i1 + 1], mesh->verts[i1 + 2]);
        Vec3 p2 = v3(mesh->verts[i2], mesh->verts[i2 + 1], mesh->verts[i2 + 2]);
        Vec4 c0 = mat4_mul_v3(vp, p0);
        Vec4 c1 = mat4_mul_v3(vp, p1);
        Vec4 c2 = mat4_mul_v3(vp, p2);
        if (c0.w <= 0.05 || c1.w <= 0.05 || c2.w <= 0.05) continue;

        double iw0 = 1.0 / c0.w, iw1 = 1.0 / c1.w, iw2 = 1.0 / c2.w;
        double sx0 = (c0.x * iw0 + 1.0) * half_w;
        double sy0 = (1.0 - c0.y * iw0) * half_h;
        double sz0 = c0.z * iw0 * 0.5 + 0.5;
        double sx1 = (c1.x * iw1 + 1.0) * half_w;
        double sy1 = (1.0 - c1.y * iw1) * half_h;
        double sz1 = c1.z * iw1 * 0.5 + 0.5;
        double sx2 = (c2.x * iw2 + 1.0) * half_w;
        double sy2 = (1.0 - c2.y * iw2) * half_h;
        double sz2 = c2.z * iw2 * 0.5 + 0.5;

        double area = edge_fn(sx0, sy0, sx1, sy1, sx2, sy2);
        if (area <= 1.0e-9) continue;
        double inv_area = 1.0 / area;

        int64_t min_x = imax2(0, to_int_floor(fmin2(sx0, fmin2(sx1, sx2))));
        int64_t max_x = imin2(FB_W - 1, to_int_floor(fmax2(sx0, fmax2(sx1, sx2))));
        int64_t min_y = imax2(0, to_int_floor(fmin2(sy0, fmin2(sy1, sy2))));
        int64_t max_y = imin2(FB_H - 1, to_int_floor(fmax2(sy0, fmax2(sy1, sy2))));

        for (int64_t py = min_y; py <= max_y; py++) {
            double pfy = (double)py + 0.5;
            for (int64_t px = min_x; px <= max_x; px++) {
                double pfx = (double)px + 0.5;
                double w0 = edge_fn(sx1, sy1, sx2, sy2, pfx, pfy);
                double w1 = edge_fn(sx2, sy2, sx0, sy0, pfx, pfy);
                double w2 = edge_fn(sx0, sy0, sx1, sy1, pfx, pfy);
                if (w0 >= 0.0 && w1 >= 0.0 && w2 >= 0.0) {
                    double b0 = w0 * inv_area;
                    double b1 = w1 * inv_area;
                    double b2 = w2 * inv_area;
                    double z = b0 * sz0 + b1 * sz1 + b2 * sz2;
                    int64_t base = (py * FB_W + px) * GBUF_STRIDE;
                    if (z >= 0.0 && z < gb[base]) {
                        double pc0 = b0 * iw0;
                        double pc1 = b1 * iw1;
                        double pc2 = b2 * iw2;
                        double inv_pc = 1.0 / (pc0 + pc1 + pc2);
                        double k0 = pc0 * inv_pc;
                        double k1 = pc1 * inv_pc;
                        double k2 = pc2 * inv_pc;

                        Vec3 nrm = v3_norm(v3(
                            k0 * mesh->verts[i0 + 3] + k1 * mesh->verts[i1 + 3] + k2 * mesh->verts[i2 + 3],
                            k0 * mesh->verts[i0 + 4] + k1 * mesh->verts[i1 + 4] + k2 * mesh->verts[i2 + 4],
                            k0 * mesh->verts[i0 + 5] + k1 * mesh->verts[i1 + 5] + k2 * mesh->verts[i2 + 5]
                        ));
                        gb[base + 0] = z;
                        gb[base + 1] = k0 * p0.x + k1 * p1.x + k2 * p2.x;
                        gb[base + 2] = k0 * p0.y + k1 * p1.y + k2 * p2.y;
                        gb[base + 3] = k0 * p0.z + k1 * p1.z + k2 * p2.z;
                        gb[base + 4] = nrm.x;
                        gb[base + 5] = nrm.y;
                        gb[base + 6] = nrm.z;
                        gb[base + 7] = k0 * mesh->verts[i0 + 6] + k1 * mesh->verts[i1 + 6] + k2 * mesh->verts[i2 + 6];
                        gb[base + 8] = k0 * mesh->verts[i0 + 7] + k1 * mesh->verts[i1 + 7] + k2 * mesh->verts[i2 + 7];
                        gb[base + 9] = k0 * mesh->verts[i0 + 8] + k1 * mesh->verts[i1 + 8] + k2 * mesh->verts[i2 + 8];
                        gb[base + 10] = k0 * mesh->verts[i0 + 9] + k1 * mesh->verts[i1 + 9] + k2 * mesh->verts[i2 + 9];
                        gb[base + 11] = k0 * mesh->verts[i0 + 10] + k1 * mesh->verts[i1 + 10] + k2 * mesh->verts[i2 + 10];
                        frags++;
                    }
                }
            }
        }
    }
    return frags;
}

static void fnv_byte(int64_t *hi, int64_t *lo, int64_t b) {
    uint64_t xlo = (uint64_t)(*lo) ^ (uint64_t)(b & 255);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(*hi) * 435ULL + (plo >> 32) + ((xlo & 0xffffffULL) << 8)) & M32;
    *hi = (int64_t)nhi;
    *lo = (int64_t)(plo & M32);
}

static double sample_pcf_3x3(
    const double *smap, Mat4 lvp, Vec3 pos, double ndotl, int64_t *taps_out
) {
    Vec4 lc = mat4_mul_v3(lvp, pos);
    if (lc.w <= 0.05) return 1.0;
    double iw = 1.0 / lc.w;
    double ndc_x = lc.x * iw;
    double ndc_y = lc.y * iw;
    double lz = lc.z * iw * 0.5 + 0.5;
    if (ndc_x < -1.0 || ndc_x > 1.0 || ndc_y < -1.0 || ndc_y > 1.0 || lz < 0.0 || lz > 1.0) {
        return 1.0;
    }
    double u = (ndc_x + 1.0) * 0.5 * (double)SM_W - 0.5;
    double v = (1.0 - ndc_y) * 0.5 * (double)SM_H - 0.5;
    int64_t cx = to_int_floor(u + 0.5);
    int64_t cy = to_int_floor(v + 0.5);
    double bias = fmax2(0.0028 * (1.0 - ndotl), 0.0009);
    int64_t lit = 0;
    for (int64_t oy = -1; oy <= 1; oy++) {
        int64_t sy = imin2(SM_H - 1, imax2(0, cy + oy));
        for (int64_t ox = -1; ox <= 1; ox++) {
            int64_t sx = imin2(SM_W - 1, imax2(0, cx + ox));
            double sm_d = smap[sy * SM_W + sx];
            if (lz - bias <= sm_d) lit++;
            *taps_out += 1;
        }
    }
    return (double)lit * (1.0 / 9.0);
}

static Vec3 eval_pbr_light(
    Vec3 pos, Vec3 nrm, Vec3 view_v, Vec3 alb, Vec3 f0,
    double met, double rough, double ndotv,
    const Light *light, const double *smap, int64_t *taps_out
) {
    Vec3 lvec = v3_sub(light->pos, pos);
    double dist2 = v3_dot(lvec, lvec);
    double dist = sqrt(dist2);
    if (dist <= 1.0e-9) return v3(0.0, 0.0, 0.0);
    Vec3 ldir = v3_scale(lvec, 1.0 / dist);
    double ndotl = fmax2(v3_dot(nrm, ldir), 0.0);
    if (ndotl <= 0.0) return v3(0.0, 0.0, 0.0);

    double vis = sample_pcf_3x3(smap, light->vp, pos, ndotl, taps_out);
    Vec3 hdir = v3_norm(v3_add(view_v, ldir));
    double ndoth = fmax2(v3_dot(nrm, hdir), 0.0);
    double vdoth = fmax2(v3_dot(view_v, hdir), 0.0);

    double a = rough * rough;
    double a2 = a * a;
    double dn = ndoth * ndoth * (a2 - 1.0) + 1.0;
    double d_term = a2 / (PI_D * dn * dn + 1.0e-12);

    double r1 = rough + 1.0;
    double k = (r1 * r1) * 0.125;
    double gv = ndotv / (ndotv * (1.0 - k) + k);
    double gl = ndotl / (ndotl * (1.0 - k) + k);
    double g_term = gv * gl;

    double fp = pow5(clamp01(1.0 - vdoth));
    Vec3 fres = v3(
        f0.x + (1.0 - f0.x) * fp,
        f0.y + (1.0 - f0.y) * fp,
        f0.z + (1.0 - f0.z) * fp
    );

    double spec_s = (d_term * g_term) / (4.0 * ndotv * ndotl + 1.0e-7);
    Vec3 spec = v3_scale(fres, spec_s);
    double one_m = 1.0 - met;
    Vec3 kd = v3((1.0 - fres.x) * one_m, (1.0 - fres.y) * one_m, (1.0 - fres.z) * one_m);
    Vec3 diff = v3_scale(v3_mul(kd, alb), INV_PI_D);

    double att = 1.0 / (1.0 + 0.12 * dist + 0.04 * dist2);
    double scale = att * ndotl * vis;
    return v3_scale(v3_mul(v3_add(diff, spec), light->col), scale);
}

int main(void) {
    Mesh mesh;
    mesh.verts = (double *)malloc((size_t)(MAX_VERTS * VERT_STRIDE) * sizeof(double));
    mesh.tris = (int64_t *)malloc((size_t)(MAX_TRIS * 3) * sizeof(int64_t));
    double *gb = (double *)malloc((size_t)(FB_PIXELS * GBUF_STRIDE) * sizeof(double));
    double *smaps = (double *)malloc((size_t)(N_LIGHTS * SM_PIXELS) * sizeof(double));
    if (!mesh.verts || !mesh.tris || !gb || !smaps) return 1;

    Vec3 cam_pos = v3(0.35, 2.35, 4.45);
    Vec3 cam_tgt = v3(0.0, 0.72, -0.25);
    Mat4 cam_vp = mat4_mul(mat4_persp(1.75, 0.25, 22.0), mat4_look_at(cam_pos, cam_tgt, v3(0.0, 1.0, 0.0)));

    int64_t total_gbuf_frags = 0;
    int64_t total_shadow_frags = 0;
    int64_t total_pcf_taps = 0;
    int64_t lum_sum = 0;
    int64_t fhi = 3421674724LL;
    int64_t flo = 2216829733LL;
    int64_t scene_tris = 0;

    for (int64_t fi = 0; fi < N_FRAMES; fi++) {
        double frame_u = (double)fi / (double)N_FRAMES;
        build_scene(&mesh, frame_u);
        scene_tris = mesh.n_tris;

        Light lights[N_LIGHTS];
        build_lights(lights, frame_u);

        for (int64_t li = 0; li < N_LIGHTS; li++) {
            total_shadow_frags += rasterize_shadow_map(&mesh, lights[li].vp, smaps + li * SM_PIXELS);
        }
        total_gbuf_frags += rasterize_gbuffer(&mesh, cam_vp, gb);

        for (int64_t py = 0; py < FB_H; py++) {
            double sky_t = (double)py / (double)(FB_H - 1);
            for (int64_t px = 0; px < FB_W; px++) {
                int64_t base = (py * FB_W + px) * GBUF_STRIDE;
                double depth = gb[base];
                Vec3 col;
                if (depth >= 1.0) {
                    col = v3(
                        0.06 + 0.09 * (1.0 - sky_t),
                        0.09 + 0.14 * (1.0 - sky_t),
                        0.15 + 0.22 * (1.0 - sky_t)
                    );
                } else {
                    Vec3 pos = v3(gb[base + 1], gb[base + 2], gb[base + 3]);
                    Vec3 nrm = v3(gb[base + 4], gb[base + 5], gb[base + 6]);
                    Vec3 alb = v3(gb[base + 7], gb[base + 8], gb[base + 9]);
                    double met = gb[base + 10];
                    double rough = clamp_d(gb[base + 11], 0.06, 1.0);
                    Vec3 view_v = v3_norm(v3_sub(cam_pos, pos));
                    double ndotv = fmax2(v3_dot(nrm, view_v), 1.0e-4);
                    Vec3 f0 = v3(
                        0.04 + (alb.x - 0.04) * met,
                        0.04 + (alb.y - 0.04) * met,
                        0.04 + (alb.z - 0.04) * met
                    );
                    double hemi = 0.5 + 0.5 * nrm.y;
                    double amb_k = (1.0 - 0.5 * met) * 0.14;
                    col = v3(
                        alb.x * (0.38 + 0.42 * hemi) * amb_k,
                        alb.y * (0.42 + 0.46 * hemi) * amb_k,
                        alb.z * (0.50 + 0.52 * hemi) * amb_k
                    );
                    for (int64_t li = 0; li < N_LIGHTS; li++) {
                        Vec3 lc = eval_pbr_light(
                            pos, nrm, view_v, alb, f0, met, rough, ndotv,
                            &lights[li], smaps + li * SM_PIXELS, &total_pcf_taps
                        );
                        col = v3_add(col, lc);
                    }
                }
                double tr = sqrt(clamp01(col.x / (col.x + 1.0)));
                double tg = sqrt(clamp01(col.y / (col.y + 1.0)));
                double tb = sqrt(clamp01(col.z / (col.z + 1.0)));
                double lum = 0.2126 * tr + 0.7152 * tg + 0.0722 * tb;
                lum_sum += to_q(lum, 10000.0);
                fnv_byte(&fhi, &flo, to_q(tr, 255.0));
                fnv_byte(&fhi, &flo, to_q(tg, 255.0));
                fnv_byte(&fhi, &flo, to_q(tb, 255.0));
            }
        }
    }

    printf(
        "deferred_pbr_shadows frames=%lld res=%dx%d lights=%d tris=%lld "
        "gbuf_frags=%lld shadow_frags=%lld pcf_taps=%lld lum_sum=%lld fnv64=%08x%08x\n",
        (long long)N_FRAMES, FB_W, FB_H, N_LIGHTS, (long long)scene_tris,
        (long long)total_gbuf_frags, (long long)total_shadow_frags, (long long)total_pcf_taps,
        (long long)lum_sum, (unsigned)fhi, (unsigned)flo
    );

    free(mesh.verts);
    free(mesh.tris);
    free(gb);
    free(smaps);
    return 0;
}
