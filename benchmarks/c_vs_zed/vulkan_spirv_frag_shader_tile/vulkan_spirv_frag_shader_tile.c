#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    TILES_X = 8,
    TILES_Y = 8,
    TILE_DIM = 8,
    TILE_PIX = 64,
    FB_RES = 64,
    MAX_REGS = 160,
    MAX_INS = 160,
    MAX_CONSTS = 64,
    MIP0_DIM = 32,
    MIP1_DIM = 16
};

enum {
    OP_CONST = 0,
    OP_FADD = 1,
    OP_FSUB = 2,
    OP_FMUL = 3,
    OP_FDIV = 4,
    OP_FFMA = 5,
    OP_FABS = 6,
    OP_FSQRT = 7,
    OP_FMIN = 8,
    OP_FMAX = 9,
    OP_FCLAMP = 10,
    OP_FRACT = 11,
    OP_MIX = 12,
    OP_DDX = 13,
    OP_DDY = 14,
    OP_TEX = 15,
    OP_SELECT_GT = 16,
    OP_DEMOTE_LT = 17
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

typedef struct {
    double mip0[MIP0_DIM * MIP0_DIM];
    double mip1[MIP1_DIM * MIP1_DIM];
} TexMip;

typedef struct {
    int ops[MAX_INS];
    int dst[MAX_INS];
    int s0[MAX_INS];
    int s1[MAX_INS];
    int s2[MAX_INS];
    double consts[MAX_CONSTS];
    int n_ins;
    int n_consts;
    int next_reg;
    int out_r;
    int out_g;
    int out_b;
    int out_a;
} ShaderProg;

typedef struct {
    double reg[MAX_REGS * 4];
    int alive[4];
    double tile_r[TILE_PIX];
    double tile_g[TILE_PIX];
    double tile_b[TILE_PIX];
    double tile_z[TILE_PIX];
    int64_t quads;
    int64_t ssa_ops;
    int64_t tex_ops;
    int64_t deriv_ops;
    int64_t written;
    int64_t demoted;
    int64_t z_culled;
} VmCtx;

static double dmin(double a, double b) { return a < b ? a : b; }
static double dmax(double a, double b) { return a > b ? a : b; }
static double clamp_f(double v, double lo, double hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}
static double fabs_f(double v) { return v < 0.0 ? -v : v; }

static int64_t floor_i(double x) {
    int64_t t = (int64_t)x;
    return (x < (double)t) ? (t - 1) : t;
}

static int64_t round_i64(double v) {
    return (int64_t)(v >= 0.0 ? (v + 0.5) : (v - 0.5));
}

static int to_u8(double c) {
    int64_t q = round_i64(sqrt(clamp_f(c, 0.0, 1.0)) * 255.0);
    if (q < 0) return 0;
    if (q > 255) return 255;
    return (int)q;
}

static U64 fnv64_byte(U64 h, uint8_t b) {
    uint64_t xlo = (uint64_t)(h.lo ^ (uint32_t)b);
    uint64_t plo = xlo * 435ULL;
    uint64_t hi = ((uint64_t)h.hi * 435ULL + (xlo & 16777215ULL) * 256ULL + (plo >> 32)) &
                  0xffffffffULL;
    U64 out = {(uint32_t)hi, (uint32_t)(plo & 0xffffffffULL)};
    return out;
}

static void build_texture(TexMip *tex) {
    for (int y = 0; y < MIP0_DIM; y++) {
        for (int x = 0; x < MIP0_DIM; x++) {
            uint32_t h = (uint32_t)x * 374761393U + (uint32_t)y * 668265263U + 1442695041U;
            h = (h ^ (h >> 13)) * 1274126177U;
            h = h ^ (h >> 16);
            double n = (double)(h & 1023U) / 1023.0;
            double dx = ((double)x + 0.5) / (double)MIP0_DIM - 0.5;
            double dy = ((double)y + 0.5) / (double)MIP0_DIM - 0.5;
            double ring = 1.0 - clamp_f(sqrt(dx * dx + dy * dy) * 2.4, 0.0, 1.0);
            double chk = (((x >> 2) ^ (y >> 2)) & 1) ? 0.72 : 0.28;
            tex->mip0[y * MIP0_DIM + x] = clamp_f(0.45 * ring + 0.35 * chk + 0.20 * n, 0.0, 1.0);
        }
    }
    for (int y = 0; y < MIP1_DIM; y++) {
        for (int x = 0; x < MIP1_DIM; x++) {
            int x2 = x * 2;
            int y2 = y * 2;
            double s = tex->mip0[y2 * MIP0_DIM + x2] + tex->mip0[y2 * MIP0_DIM + x2 + 1] +
                       tex->mip0[(y2 + 1) * MIP0_DIM + x2] +
                       tex->mip0[(y2 + 1) * MIP0_DIM + x2 + 1];
            tex->mip1[y * MIP1_DIM + x] = s * 0.25;
        }
    }
}

static double sample_mip(const double *m, int dim, double u, double v) {
    double uw = u - (double)floor_i(u);
    double vw = v - (double)floor_i(v);
    double fx = uw * (double)dim;
    double fy = vw * (double)dim;
    int64_t ix = floor_i(fx);
    int64_t iy = floor_i(fy);
    double tx = fx - (double)ix;
    double ty = fy - (double)iy;
    int mask = dim - 1;
    int x0 = (int)(ix & mask);
    int y0 = (int)(iy & mask);
    int x1 = (x0 + 1) & mask;
    int y1 = (y0 + 1) & mask;
    double c00 = m[y0 * dim + x0];
    double c10 = m[y0 * dim + x1];
    double c01 = m[y1 * dim + x0];
    double c11 = m[y1 * dim + x1];
    double a = c00 + (c10 - c00) * tx;
    double b = c01 + (c11 - c01) * tx;
    return a + (b - a) * ty;
}

static double sample_tri(const TexMip *tex, double u, double v, double lod) {
    double t = clamp_f(lod, 0.0, 1.0);
    double m0 = sample_mip(tex->mip0, MIP0_DIM, u, v);
    double m1 = sample_mip(tex->mip1, MIP1_DIM, u, v);
    return m0 + (m1 - m0) * t;
}

static int emit_op(ShaderProg *p, int op, int s0, int s1, int s2) {
    int id = p->next_reg;
    int idx = p->n_ins;
    p->ops[idx] = op;
    p->dst[idx] = id;
    p->s0[idx] = s0;
    p->s1[idx] = s1;
    p->s2[idx] = s2;
    p->n_ins = idx + 1;
    p->next_reg = id + 1;
    return id;
}

static int emit_c(ShaderProg *p, double v) {
    int ci = p->n_consts;
    p->consts[ci] = v;
    p->n_consts = ci + 1;
    return emit_op(p, OP_CONST, ci, 0, 0);
}

static void build_shader(ShaderProg *p) {
    p->n_ins = 0;
    p->n_consts = 0;
    p->next_reg = 8;

    int c0 = emit_c(p, 0.0);
    int c1 = emit_c(p, 1.0);
    int c_half = emit_c(p, 0.5);
    int c_four = emit_c(p, 4.0);
    int c_warp = emit_c(p, 0.14);
    int c_32 = emit_c(p, 32.0);
    int c_offu = emit_c(p, 0.37);
    int c_offv = emit_c(p, 0.61);
    int c_bump = emit_c(p, -6.0);
    int c_tilt = emit_c(p, 0.4);
    int c_cut = emit_c(p, 0.35);
    int c_cthr = emit_c(p, 0.34);

    int t_u = emit_op(p, OP_FADD, 0, 3, 0);
    int f_u = emit_op(p, OP_FRACT, t_u, 0, 0);
    int om_u = emit_op(p, OP_FSUB, c1, f_u, 0);
    int w_u = emit_op(p, OP_FMUL, f_u, om_u, 0);
    int w_u4 = emit_op(p, OP_FMUL, w_u, c_four, 0);
    int tu = emit_op(p, OP_FFMA, w_u4, c_warp, 0);

    int t_v = emit_op(p, OP_FADD, 1, 3, 0);
    int f_v = emit_op(p, OP_FRACT, t_v, 0, 0);
    int om_v = emit_op(p, OP_FSUB, c1, f_v, 0);
    int w_v = emit_op(p, OP_FMUL, f_v, om_v, 0);
    int w_v4 = emit_op(p, OP_FMUL, w_v, c_four, 0);
    int tv = emit_op(p, OP_FFMA, w_v4, c_warp, 1);

    int dudx = emit_op(p, OP_DDX, tu, 0, 0);
    int dudy = emit_op(p, OP_DDY, tu, 0, 0);
    int dvdx = emit_op(p, OP_DDX, tv, 0, 0);
    int dvdy = emit_op(p, OP_DDY, tv, 0, 0);
    int dx2 = emit_op(p, OP_FFMA, dudx, dudx, emit_op(p, OP_FMUL, dvdx, dvdx, 0));
    int dy2 = emit_op(p, OP_FFMA, dudy, dudy, emit_op(p, OP_FMUL, dvdy, dvdy, 0));
    int rho = emit_op(p, OP_FSQRT, emit_op(p, OP_FMAX, dx2, dy2, 0), 0, 0);
    int lod = emit_op(p, OP_FCLAMP, emit_op(p, OP_FMUL, rho, c_32, 0), c0, c1);

    int h0 = emit_op(p, OP_TEX, tu, tv, lod);
    int h1 = emit_op(p, OP_TEX, emit_op(p, OP_FADD, tu, c_offu, 0),
                     emit_op(p, OP_FADD, tv, c_offv, 0), lod);

    int dhx = emit_op(p, OP_DDX, h0, 0, 0);
    int dhy = emit_op(p, OP_DDY, h0, 0, 0);
    int cu = emit_op(p, OP_FSUB, 0, c_half, 0);
    int cv = emit_op(p, OP_FSUB, 1, c_half, 0);
    int nx0 = emit_op(p, OP_FFMA, dhx, c_bump, emit_op(p, OP_FMUL, cu, c_tilt, 0));
    int ny0 = emit_op(p, OP_FFMA, dhy, c_bump, emit_op(p, OP_FMUL, cv, c_tilt, 0));
    int nlen2 = emit_op(p, OP_FFMA, nx0, nx0, emit_op(p, OP_FFMA, ny0, ny0, c1));
    int invn = emit_op(p, OP_FDIV, c1, emit_op(p, OP_FSQRT, nlen2, 0, 0), 0);
    int nx = emit_op(p, OP_FMUL, nx0, invn, 0);
    int ny = emit_op(p, OP_FMUL, ny0, invn, 0);
    int nz = emit_op(p, OP_FMUL, c1, invn, 0);

    int uv = emit_op(p, OP_FMUL, 0, 1, 0);
    int mask = emit_op(p, OP_FSUB, emit_op(p, OP_FFMA, uv, c_cut, h0), c_cthr, 0);
    (void)emit_op(p, OP_DEMOTE_LT, mask, 0, 0);

    int ndl_raw = emit_op(p, OP_FFMA, nx, 4,
                          emit_op(p, OP_FFMA, ny, 5, emit_op(p, OP_FMUL, nz, 6, 0)));
    int ndl = emit_op(p, OP_FCLAMP, ndl_raw, c0, c1);

    int hz0 = emit_op(p, OP_FADD, 6, c1, 0);
    int hlen2 = emit_op(p, OP_FFMA, 4, 4, emit_op(p, OP_FFMA, 5, 5, emit_op(p, OP_FMUL, hz0, hz0, 0)));
    int invh = emit_op(p, OP_FDIV, c1, emit_op(p, OP_FSQRT, hlen2, 0, 0), 0);
    int hx = emit_op(p, OP_FMUL, 4, invh, 0);
    int hy = emit_op(p, OP_FMUL, 5, invh, 0);
    int hz = emit_op(p, OP_FMUL, hz0, invh, 0);
    int ndh_raw = emit_op(p, OP_FFMA, nx, hx,
                          emit_op(p, OP_FFMA, ny, hy, emit_op(p, OP_FMUL, nz, hz, 0)));
    int ndh = emit_op(p, OP_FCLAMP, ndh_raw, c0, c1);
    int ndh2 = emit_op(p, OP_FMUL, ndh, ndh, 0);
    int ndh4 = emit_op(p, OP_FMUL, ndh2, ndh2, 0);

    int c_f0 = emit_c(p, 0.04);
    int c_f1 = emit_c(p, 0.96);
    int c_r65 = emit_c(p, 0.65);
    int c_qtr = emit_c(p, 0.25);
    int c_amb = emit_c(p, 0.12);
    int c_mth = emit_c(p, 0.52);
    int c_r_hi = emit_c(p, 0.88);
    int c_r_lo = emit_c(p, 0.22);
    int c_g_hi = emit_c(p, 0.62);
    int c_g_lo = emit_c(p, 0.74);
    int c_b_hi = emit_c(p, 0.26);
    int c_b_lo = emit_c(p, 0.90);

    int omv = emit_op(p, OP_FSUB, c1, emit_op(p, OP_FCLAMP, nz, c0, c1), 0);
    int omv2 = emit_op(p, OP_FMUL, omv, omv, 0);
    int omv5 = emit_op(p, OP_FMUL, emit_op(p, OP_FMUL, omv2, omv2, 0), omv, 0);
    int fres = emit_op(p, OP_FFMA, omv5, c_f1, c_f0);
    int gloss = emit_op(p, OP_FSUB, c1, emit_op(p, OP_FMUL, 7, c_r65, 0), 0);
    int spec = emit_op(p, OP_FMUL, emit_op(p, OP_FMUL, ndh4, gloss, 0),
                       emit_op(p, OP_FADD, fres, c_qtr, 0), 0);

    int mat_cond = emit_op(p, OP_FSUB, h1, c_mth, 0);
    int alb_r = emit_op(p, OP_SELECT_GT, mat_cond, c_r_hi, c_r_lo);
    int alb_g = emit_op(p, OP_SELECT_GT, mat_cond, c_g_hi, c_g_lo);
    int alb_b = emit_op(p, OP_SELECT_GT, mat_cond, c_b_hi, c_b_lo);

    int diff = emit_op(p, OP_FADD, ndl, c_amb, 0);
    int cr = emit_op(p, OP_FFMA, alb_r, diff, spec);
    int cg = emit_op(p, OP_FFMA, alb_g, diff, spec);
    int cb = emit_op(p, OP_FFMA, alb_b, diff, spec);

    p->out_r = emit_op(p, OP_FDIV, cr, emit_op(p, OP_FADD, cr, c1, 0), 0);
    p->out_g = emit_op(p, OP_FDIV, cg, emit_op(p, OP_FADD, cg, c1, 0), 0);
    p->out_b = emit_op(p, OP_FDIV, cb, emit_op(p, OP_FADD, cb, c1, 0), 0);
    p->out_a = emit_op(p, OP_FCLAMP, emit_op(p, OP_FFMA, h0, c_cut, c_r65), c0, c1);
}

static double exec_alu(int op, double a, double b, double c) {
    if (op == OP_FADD) return a + b;
    if (op == OP_FSUB) return a - b;
    if (op == OP_FMUL) return a * b;
    if (op == OP_FDIV) return a / (fabs_f(b) > 1.0e-9 ? b : 1.0);
    if (op == OP_FFMA) return (a * b) + c;
    if (op == OP_FABS) return fabs_f(a);
    if (op == OP_FSQRT) return sqrt(a > 0.0 ? a : 0.0);
    if (op == OP_FMIN) return dmin(a, b);
    if (op == OP_FMAX) return dmax(a, b);
    if (op == OP_FCLAMP) return clamp_f(a, b, c);
    if (op == OP_FRACT) return a - (double)floor_i(a);
    if (op == OP_MIX) return a + (b - a) * c;
    return (a > 0.0) ? b : c;
}

static void exec_quad_vm(const ShaderProg *prog, const TexMip *tex, VmCtx *ctx) {
    ctx->alive[0] = 1;
    ctx->alive[1] = 1;
    ctx->alive[2] = 1;
    ctx->alive[3] = 1;
    for (int i = 0; i < prog->n_ins; i++) {
        int op = prog->ops[i];
        int db = prog->dst[i] * 4;
        int b0 = prog->s0[i] * 4;
        int b1 = prog->s1[i] * 4;
        int b2 = prog->s2[i] * 4;
        if (op == OP_CONST) {
            double v = prog->consts[prog->s0[i]];
            ctx->reg[db + 0] = v;
            ctx->reg[db + 1] = v;
            ctx->reg[db + 2] = v;
            ctx->reg[db + 3] = v;
        } else if (op == OP_DDX) {
            double top = ctx->reg[b0 + 1] - ctx->reg[b0 + 0];
            double bot = ctx->reg[b0 + 3] - ctx->reg[b0 + 2];
            ctx->reg[db + 0] = top;
            ctx->reg[db + 1] = top;
            ctx->reg[db + 2] = bot;
            ctx->reg[db + 3] = bot;
            ctx->deriv_ops++;
        } else if (op == OP_DDY) {
            double lft = ctx->reg[b0 + 2] - ctx->reg[b0 + 0];
            double rgt = ctx->reg[b0 + 3] - ctx->reg[b0 + 1];
            ctx->reg[db + 0] = lft;
            ctx->reg[db + 1] = rgt;
            ctx->reg[db + 2] = lft;
            ctx->reg[db + 3] = rgt;
            ctx->deriv_ops++;
        } else if (op == OP_TEX) {
            for (int l = 0; l < 4; l++) {
                ctx->reg[db + l] =
                    sample_tri(tex, ctx->reg[b0 + l], ctx->reg[b1 + l], ctx->reg[b2 + l]);
            }
            ctx->tex_ops += 4;
        } else if (op == OP_DEMOTE_LT) {
            for (int l = 0; l < 4; l++) {
                if (ctx->reg[b0 + l] < 0.0) {
                    ctx->alive[l] = 0;
                }
            }
        } else {
            for (int l = 0; l < 4; l++) {
                ctx->reg[db + l] =
                    exec_alu(op, ctx->reg[b0 + l], ctx->reg[b1 + l], ctx->reg[b2 + l]);
            }
        }
        ctx->ssa_ops++;
    }
    ctx->quads++;
}

static void init_quad_regs(VmCtx *ctx, int tx, int ty, int qx, int qy, int pass) {
    double inv_res = 1.0 / (double)FB_RES;
    double ut = 0.25 + 0.17 * (double)pass;
    double frac_p = (double)((pass * 7 + 3) % 13) / 13.0;
    double base_z = 0.85 - 0.55 * frac_p;
    double lx0 = -0.55 + 1.10 * ((double)((pass * 5 + 1) % 11) / 10.0);
    double ly0 = -0.45 + 0.90 * ((double)((pass * 3 + 2) % 9) / 8.0);
    double lz0 = 1.15;
    double invl = 1.0 / sqrt(lx0 * lx0 + ly0 * ly0 + lz0 * lz0);
    double lx = lx0 * invl;
    double ly = ly0 * invl;
    double lz = lz0 * invl;
    double rough = 0.18 + 0.65 * ((double)((pass + tx + ty) % 7) / 6.0);
    int bx = tx * TILE_DIM + qx * 2;
    int by = ty * TILE_DIM + qy * 2;
    for (int l = 0; l < 4; l++) {
        int px = bx + (l & 1);
        int py = by + ((l >> 1) & 1);
        double u = ((double)px + 0.5) * inv_res;
        double v = ((double)py + 0.5) * inv_res;
        double z = base_z + (u - 0.5) * 0.12 + (v - 0.5) * 0.08;
        ctx->reg[0 * 4 + l] = u;
        ctx->reg[1 * 4 + l] = v;
        ctx->reg[2 * 4 + l] = z;
        ctx->reg[3 * 4 + l] = ut;
        ctx->reg[4 * 4 + l] = lx;
        ctx->reg[5 * 4 + l] = ly;
        ctx->reg[6 * 4 + l] = lz;
        ctx->reg[7 * 4 + l] = rough;
    }
}

static void run_tile(const ShaderProg *prog, const TexMip *tex, VmCtx *ctx, int tx, int ty,
                     int passes, double *lum_io, U64 *h_io) {
    for (int p = 0; p < TILE_PIX; p++) {
        ctx->tile_r[p] = 0.05;
        ctx->tile_g[p] = 0.07;
        ctx->tile_b[p] = 0.11;
        ctx->tile_z[p] = 1.0;
    }
    int or_b = prog->out_r * 4;
    int og_b = prog->out_g * 4;
    int ob_b = prog->out_b * 4;
    int oa_b = prog->out_a * 4;
    for (int pass = 0; pass < passes; pass++) {
        for (int qy = 0; qy < 4; qy++) {
            for (int qx = 0; qx < 4; qx++) {
                init_quad_regs(ctx, tx, ty, qx, qy, pass);
                exec_quad_vm(prog, tex, ctx);
                for (int l = 0; l < 4; l++) {
                    if (!ctx->alive[l]) {
                        ctx->demoted++;
                    } else {
                        int lx = qx * 2 + (l & 1);
                        int ly = qy * 2 + ((l >> 1) & 1);
                        int pi = ly * TILE_DIM + lx;
                        double z = ctx->reg[2 * 4 + l];
                        if (z <= ctx->tile_z[pi]) {
                            double a = ctx->reg[oa_b + l];
                            double oma = 1.0 - a;
                            ctx->tile_r[pi] = ctx->reg[or_b + l] * a + ctx->tile_r[pi] * oma;
                            ctx->tile_g[pi] = ctx->reg[og_b + l] * a + ctx->tile_g[pi] * oma;
                            ctx->tile_b[pi] = ctx->reg[ob_b + l] * a + ctx->tile_b[pi] * oma;
                            ctx->tile_z[pi] = z;
                            ctx->written++;
                        } else {
                            ctx->z_culled++;
                        }
                    }
                }
            }
        }
    }
    double lum = *lum_io;
    U64 h = *h_io;
    for (int p = 0; p < TILE_PIX; p++) {
        double cr = ctx->tile_r[p];
        double cg = ctx->tile_g[p];
        double cb = ctx->tile_b[p];
        lum += 0.2126 * cr + 0.7152 * cg + 0.0722 * cb;
        h = fnv64_byte(fnv64_byte(fnv64_byte(h, (uint8_t)to_u8(cr)), (uint8_t)to_u8(cg)),
                       (uint8_t)to_u8(cb));
    }
    *lum_io = lum;
    *h_io = h;
}

static int parse_scale(const char *s) {
    if (!s || !*s) return 1;
    int64_t a = 0;
    for (const char *p = s; *p; p++) {
        int b = (int)(unsigned char)(*p) - 48;
        if (b < 0 || b > 9 || a > 1000000) return 1;
        a = a * 10 + b;
    }
    return (a > 0 && a <= 1000000) ? (int)a : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int passes = 16 * scale;
    TexMip tex;
    ShaderProg prog;
    VmCtx ctx = {0};
    build_texture(&tex);
    build_shader(&prog);
    double lum = 0.0;
    U64 h = {3421674724U, 2216829733U};
    for (int ty = 0; ty < TILES_Y; ty++) {
        for (int tx = 0; tx < TILES_X; tx++) {
            run_tile(&prog, &tex, &ctx, tx, ty, passes, &lum, &h);
        }
    }
    printf("vulkan_spirv_frag_shader_tile scale=%d res=%dx%d tile=%dx%d passes=%d insns=%d\n",
           scale, FB_RES, FB_RES, TILE_DIM, TILE_DIM, passes, prog.n_ins);
    printf("result quads=%lld ssa_ops=%lld tex_ops=%lld deriv_ops=%lld written=%lld demoted=%lld "
           "z_culled=%lld lum_e4=%lld rgb_fnv64=%08x%08x\n",
           (long long)ctx.quads, (long long)ctx.ssa_ops, (long long)ctx.tex_ops,
           (long long)ctx.deriv_ops, (long long)ctx.written, (long long)ctx.demoted,
           (long long)ctx.z_culled, (long long)round_i64(lum * 10000.0), h.hi, h.lo);
    return 0;
}
