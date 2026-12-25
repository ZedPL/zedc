/*
 * Deterministic Mamba/SSM Selective Scan Forward + Reverse-Mode VJP Backward Pass (C99 Reference).
 *
 * Performs selective state-space discretization (softplus delta, ZOH exp(dt*A), dt*B),
 * recurrent scan with non-zero initial state h0, residual skip D, SiLU output gate z,
 * and full analytical reverse-mode VJP (du, ddelta_raw, ddelta_bias, dz, dA_log, dB, dC, dD, dh0).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define SEQ_L 128
#define D_CHAN 32
#define D_STATE 16
#define LD (SEQ_L * D_CHAN)
#define LN (SEQ_L * D_STATE)
#define DN (D_CHAN * D_STATE)
#define LDN (SEQ_L * D_CHAN * D_STATE)

#define OFF_U 0
#define OFF_DT_RAW 4096
#define OFF_Z 8192
#define OFF_DOUT 12288
#define OFF_B 16384
#define OFF_C 18432
#define OFF_ALOG 20480
#define OFF_A 20992
#define OFF_H0 21504
#define OFF_DT_BIAS 22016
#define OFF_D_SKIP 22048

#define OFF_DT 22080
#define OFF_DT_SIG 26176
#define OFF_Y_SSM 30272
#define OFF_Y_OUT 34368
#define OFF_H_HIST 38464
#define OFF_ABAR 104000

#define OFF_DU 169536
#define OFF_DDT_RAW 173632
#define OFF_DZ 177728
#define OFF_DB 181824
#define OFF_DC 183872
#define OFF_DA 185920
#define OFF_DH 186432
#define OFF_DDT_BIAS 186944
#define OFF_DD_SKIP 186976
#define ARENA_LEN 187008

typedef struct {
    double sy;
    double sh;
    double sdu;
    double sdz;
    double sddt;
    double sdalog;
    double sdb;
    double sdc;
    double sdh0;
    uint32_t hh;
    uint32_t hl;
} Stats;

static int64_t round_i64(double x) {
    if (!isfinite(x)) return 0;
    return (int64_t)(x >= 0.0 ? x + 0.5 : x - 0.5);
}

static int64_t lcg_next(int64_t s) {
    return ((s & 2147483647LL) * 1103515245LL + 12345LL) & 2147483647LL;
}

static void zero_range(double *m, int off, int len) {
    for (int i = 0; i < len; i++) {
        m[off + i] = 0.0;
    }
}

static int64_t fill_range(double *m, int off, int len, int64_t seed, double sc, double bias) {
    int64_t s = seed;
    for (int i = 0; i < len; i++) {
        s = lcg_next(s);
        m[off + i] = (double)((s % 2001LL) - 1000LL) * sc + bias;
    }
    return s;
}

static double fast_exp(double x) {
    if (x < -300.0) return 0.0;
    if (x > 300.0) return 1.0e130;
    int64_t k = round_i64(x * 1.4426950408889634);
    double r = x - (double)k * (2977044471.0 / 4294967296.0) - (double)k * 1.9082149292705877e-10;
    double p1 = 1.0 / 362880.0
        + r * (1.0 / 3628800.0 + r * (1.0 / 39916800.0 + r * (1.0 / 479001600.0)));
    double p2 = 1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * p1)));
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * p2))));
    int64_t e = k >= 0 ? k : -k;
    double base = k >= 0 ? 2.0 : 0.5;
    double acc = 1.0;
    while (e > 0) {
        if ((e & 1LL) != 0) acc = acc * base;
        e >>= 1;
        if (e > 0) base = base * base;
    }
    return p * acc;
}

static double fast_ln(double x) {
    if (x <= 0.0) return -1.0e30;
    double m = x;
    int64_t e = 0;
    while (m >= 1.4142135623730951) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m < 0.7071067811865476) {
        m = m * 2.0;
        e = e - 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p1 = 1.0 / 15.0 + u2 * (1.0 / 17.0 + u2 * (1.0 / 19.0));
    double p2 = 1.0 / 9.0 + u2 * (1.0 / 11.0 + u2 * (1.0 / 13.0 + u2 * p1));
    double p = 1.0 + u2 * (1.0 / 3.0 + u2 * (1.0 / 5.0 + u2 * (1.0 / 7.0 + u2 * p2)));
    return 2.0 * u * p + (double)e * 0.6931471805599453;
}

static double sigmoid_d(double x) {
    if (x >= 0.0) return 1.0 / (1.0 + fast_exp(0.0 - x));
    double ex = fast_exp(x);
    return ex / (1.0 + ex);
}

static double softplus_d(double x) {
    if (x > 20.0) return x;
    if (x < -20.0) return fast_exp(x);
    return fast_ln(1.0 + fast_exp(x));
}

static void fnv64_i64(uint32_t *hi, uint32_t *lo, int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint32_t h = *hi;
    uint32_t l = *lo;
    for (int k = 0; k < 8; k++) {
        uint64_t x = (uint64_t)(l ^ (uint32_t)((uv >> (k * 8)) & 255ULL));
        uint64_t p = x * 435ULL;
        h = (uint32_t)(((uint64_t)h * 435ULL + (x & 16777215ULL) * 256ULL + (p >> 32)) & 4294967295ULL);
        l = (uint32_t)(p & 4294967295ULL);
    }
    *hi = h;
    *lo = l;
}

static void fnv64_range(uint32_t *hi, uint32_t *lo, const double *m, int off, int len) {
    for (int i = 0; i < len; i++) {
        fnv64_i64(hi, lo, round_i64(m[off + i] * 1.0e6));
    }
}

static double l2_norm(const double *m, int off, int len) {
    double s = 0.0;
    for (int i = 0; i < len; i++) {
        double v = m[off + i];
        s = s + v * v;
    }
    return sqrt(s);
}

static void init_chunk(double *m, int64_t seed) {
    int64_t s = seed;
    s = fill_range(m, OFF_U, LD, s, 0.0005, 0.0);
    s = fill_range(m, OFF_DT_RAW, LD, s, 0.0006, -0.35);
    s = fill_range(m, OFF_Z, LD, s, 0.0007, 0.0);
    s = fill_range(m, OFF_DOUT, LD, s, 0.0004, 0.0);
    s = fill_range(m, OFF_B, LN, s, 0.0004, 0.0);
    s = fill_range(m, OFF_C, LN, s, 0.0004, 0.0);
    s = fill_range(m, OFF_H0, DN, s, 0.0002, 0.0);
    s = fill_range(m, OFF_DT_BIAS, D_CHAN, s, 0.0003, -0.25);
    s = fill_range(m, OFF_D_SKIP, D_CHAN, s, 0.0005, 0.8);
    for (int d = 0; d < D_CHAN; d++) {
        for (int n = 0; n < D_STATE; n++) {
            s = lcg_next(s);
            double jitter = (double)((s % 2001LL) - 1000LL) * 0.00015;
            double alog = fast_ln((double)(n + 1) * 0.22 + 0.1) + jitter;
            int dn = d * D_STATE + n;
            m[OFF_ALOG + dn] = alog;
            m[OFF_A + dn] = 0.0 - fast_exp(alog);
        }
    }
}

static void selective_scan_fwd(double *m) {
    for (int t = 0; t < SEQ_L; t++) {
        int tb = t * D_STATE;
        for (int d = 0; d < D_CHAN; d++) {
            int td = t * D_CHAN + d;
            double u_v = m[OFF_U + td];
            double dt_pre = m[OFF_DT_RAW + td] + m[OFF_DT_BIAS + d];
            double dt_v = softplus_d(dt_pre);
            double dt_sg = sigmoid_d(dt_pre);
            m[OFF_DT + td] = dt_v;
            m[OFF_DT_SIG + td] = dt_sg;

            double ya = m[OFF_D_SKIP + d] * u_v;
            int d_off = d * D_STATE;
            int t_base = t * DN + d_off;
            int prev_base = (t - 1) * DN + d_off;
            for (int n = 0; n < D_STATE; n++) {
                int dn = d_off + n;
                int tdn = t_base + n;
                double ab = fast_exp(dt_v * m[OFF_A + dn]);
                double hp = t > 0 ? m[OFF_H_HIST + prev_base + n] : m[OFF_H0 + dn];
                double hn = ab * hp + (dt_v * m[OFF_B + tb + n]) * u_v;
                m[OFF_ABAR + tdn] = ab;
                m[OFF_H_HIST + tdn] = hn;
                ya = ya + m[OFF_C + tb + n] * hn;
            }
            m[OFF_Y_SSM + td] = ya;
            double zv = m[OFF_Z + td];
            double gz = zv * sigmoid_d(zv);
            m[OFF_Y_OUT + td] = ya * gz;
        }
    }
}

static void selective_scan_bwd(double *m) {
    zero_range(m, OFF_DB, LN);
    zero_range(m, OFF_DC, LN);
    zero_range(m, OFF_DA, DN);
    zero_range(m, OFF_DH, DN);
    zero_range(m, OFF_DDT_BIAS, D_CHAN);
    zero_range(m, OFF_DD_SKIP, D_CHAN);

    for (int ti = 0; ti < SEQ_L; ti++) {
        int t = SEQ_L - 1 - ti;
        int tb = t * D_STATE;
        for (int d = 0; d < D_CHAN; d++) {
            int td = t * D_CHAN + d;
            double u_v = m[OFF_U + td];
            double dt_v = m[OFF_DT + td];
            double dout_v = m[OFF_DOUT + td];
            double zv = m[OFF_Z + td];
            double sz = sigmoid_d(zv);
            double gz = zv * sz;
            double dy_ssm = dout_v * gz;
            double dz_v = dout_v * m[OFF_Y_SSM + td] * (sz * (1.0 + zv * (1.0 - sz)));
            m[OFF_DZ + td] = dz_v;

            m[OFF_DD_SKIP + d] = m[OFF_DD_SKIP + d] + dy_ssm * u_v;
            double du_acc = dy_ssm * m[OFF_D_SKIP + d];
            double ddt_acc = 0.0;
            double dt_u = dt_v * u_v;

            int d_off = d * D_STATE;
            int t_base = t * DN + d_off;
            int prev_base = (t - 1) * DN + d_off;
            for (int n = 0; n < D_STATE; n++) {
                int dn = d_off + n;
                int tdn = t_base + n;
                double cv = m[OFF_C + tb + n];
                double bv = m[OFF_B + tb + n];
                double hn = m[OFF_H_HIST + tdn];
                double hp = t > 0 ? m[OFF_H_HIST + prev_base + n] : m[OFF_H0 + dn];
                double ab = m[OFF_ABAR + tdn];
                double a_v = m[OFF_A + dn];

                double dh_cur = m[OFF_DH + dn] + dy_ssm * cv;
                m[OFF_DC + tb + n] = m[OFF_DC + tb + n] + dy_ssm * hn;
                m[OFF_DB + tb + n] = m[OFF_DB + tb + n] + dh_cur * dt_u;
                double d_dta = (dh_cur * hp) * ab;
                m[OFF_DA + dn] = m[OFF_DA + dn] + d_dta * dt_v;
                m[OFF_DH + dn] = dh_cur * ab;

                du_acc = du_acc + dh_cur * (dt_v * bv);
                ddt_acc = ddt_acc + d_dta * a_v + dh_cur * (bv * u_v);
            }

            m[OFF_DU + td] = du_acc;
            double ddt_pre = ddt_acc * m[OFF_DT_SIG + td];
            m[OFF_DDT_RAW + td] = ddt_pre;
            m[OFF_DDT_BIAS + d] = m[OFF_DDT_BIAS + d] + ddt_pre;
        }
    }

    for (int dn = 0; dn < DN; dn++) {
        m[OFF_DA + dn] = m[OFF_DA + dn] * m[OFF_A + dn];
    }
}

static void run_chunk(double *m, Stats *st, int chunk) {
    init_chunk(m, 104729LL + (int64_t)chunk * 7919LL);
    selective_scan_fwd(m);
    selective_scan_bwd(m);

    int h_last_off = OFF_H_HIST + (SEQ_L - 1) * DN;
    fnv64_range(&st->hh, &st->hl, m, OFF_Y_OUT, LD);
    fnv64_range(&st->hh, &st->hl, m, h_last_off, DN);
    fnv64_range(&st->hh, &st->hl, m, OFF_DU, LD);
    fnv64_range(&st->hh, &st->hl, m, OFF_DDT_RAW, LD);
    fnv64_range(&st->hh, &st->hl, m, OFF_DZ, LD);
    fnv64_range(&st->hh, &st->hl, m, OFF_DB, LN);
    fnv64_range(&st->hh, &st->hl, m, OFF_DC, LN);
    fnv64_range(&st->hh, &st->hl, m, OFF_DA, DN);
    fnv64_range(&st->hh, &st->hl, m, OFF_DH, DN);
    fnv64_range(&st->hh, &st->hl, m, OFF_DDT_BIAS, D_CHAN);
    fnv64_range(&st->hh, &st->hl, m, OFF_DD_SKIP, D_CHAN);

    st->sy = st->sy + l2_norm(m, OFF_Y_OUT, LD);
    st->sh = st->sh + l2_norm(m, h_last_off, DN);
    st->sdu = st->sdu + l2_norm(m, OFF_DU, LD);
    st->sdz = st->sdz + l2_norm(m, OFF_DZ, LD);
    st->sddt = st->sddt + l2_norm(m, OFF_DDT_RAW, LD) + l2_norm(m, OFF_DDT_BIAS, D_CHAN);
    st->sdalog = st->sdalog + l2_norm(m, OFF_DA, DN);
    st->sdb = st->sdb + l2_norm(m, OFF_DB, LN);
    st->sdc = st->sdc + l2_norm(m, OFF_DC, LN);
    st->sdh0 = st->sdh0 + l2_norm(m, OFF_DH, DN) + l2_norm(m, OFF_DD_SKIP, D_CHAN);
}

static int parse_scale(const char *s) {
    if (!s || !s[0]) return 1;
    int64_t a = 0;
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9' || a > 1000000) return 1;
        a = a * 10 + (s[i] - '0');
    }
    return (a > 0 && a <= 1000000) ? (int)a : 1;
}

int main(int argc, char **argv) {
    int scale = (argc > 1) ? parse_scale(argv[1]) : 1;
    int chunks = 8 * scale;
    double *arena = (double *)calloc((size_t)ARENA_LEN, sizeof(double));
    if (!arena) return 1;
    Stats st = {0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 3421674724U, 2216829733U};
    for (int c = 0; c < chunks; c++) {
        run_chunk(arena, &st, c);
    }
    printf("neural_ssm_selective_scan_bwd scale=%d chunks=%d L=%d D=%d N=%d\n",
           scale, chunks, SEQ_L, D_CHAN, D_STATE);
    printf("fwd y_e6=%lld h_last_e6=%lld\n",
           (long long)round_i64(st.sy * 1.0e6),
           (long long)round_i64(st.sh * 1.0e6));
    printf("bwd du_e6=%lld dz_e6=%lld ddt_e6=%lld dalog_e6=%lld db_e6=%lld dc_e6=%lld dh0_e6=%lld fnv64=%08x%08x\n",
           (long long)round_i64(st.sdu * 1.0e6),
           (long long)round_i64(st.sdz * 1.0e6),
           (long long)round_i64(st.sddt * 1.0e6),
           (long long)round_i64(st.sdalog * 1.0e6),
           (long long)round_i64(st.sdb * 1.0e6),
           (long long)round_i64(st.sdc * 1.0e6),
           (long long)round_i64(st.sdh0 * 1.0e6),
           st.hh, st.hl);
    free(arena);
    return 0;
}
