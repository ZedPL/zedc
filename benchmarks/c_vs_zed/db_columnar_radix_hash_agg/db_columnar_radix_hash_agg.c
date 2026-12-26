/*
 * Columnar Radix-Partitioned Linear-Probe Hash Aggregation (TPC-H Q1/Q9 Style)
 * with Deterministic FNV-1a Bit-Exact IEEE-754 Checksum (C99).
 *
 * Bit-exact C99 counterpart to `db_columnar_radix_hash_agg.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    BASE_ROWS = 1048576,
    RADIX_BITS = 6,
    N_PARTS = 64,
    RADIX_MASK = 63,
    PART_HT_CAP = 2048,
    PART_HT_MASK = 2047,
    SHIPDATE_CUTOFF = 2380,
    LCG_MASK = 2147483647,
    SEED_DATA = 135792468
};

static const uint64_t U32_MASK = 4294967295ULL;
static const uint32_t FNV_INIT_HI = 3421674724U;
static const uint32_t FNV_INIT_LO = 2216829733U;

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Hash64;

typedef struct {
    int64_t *col_key;
    int64_t *col_shipdate;
    int64_t *col_qty;
    double *col_ext_price;
    double *col_disc;
    double *col_tax;
    double *col_supply_cost;
} InputCols;

typedef struct {
    int64_t *p_key;
    int64_t *p_qty;
    double *p_disc_price;
    double *p_charge;
    double *p_profit;
} PartCols;

typedef struct {
    int64_t total_groups;
    int64_t total_cnt;
    int64_t total_qty;
    int64_t probes;
    int64_t collisions;
    int64_t top_key;
    int64_t has_group;
    double total_dp;
    double total_chg;
    double total_prf;
    double global_min_prf;
    double global_max_prf;
    double top_prf;
    Hash64 h;
} AggSummary;

static inline double fabs_d(double x) {
    return x < 0.0 ? (0.0 - x) : x;
}

static inline int64_t round_i64(double x) {
    return (int64_t)(x >= 0.0 ? (x + 0.5) : (x - 0.5));
}

static inline int64_t lcg_next(int64_t s) {
    return ((s & (int64_t)LCG_MASK) * 1103515245LL + 12345LL) & (int64_t)LCG_MASK;
}

static inline int64_t mix31(int64_t x) {
    int64_t a = ((x ^ (x >> 7)) * 668265263LL) & (int64_t)LCG_MASK;
    int64_t b = ((a ^ (a >> 13)) * 374761393LL) & (int64_t)LCG_MASK;
    return b ^ (b >> 16);
}

static Hash64 hash64_init(void) {
    Hash64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static Hash64 fnv64_mix(Hash64 h, uint32_t whi, uint32_t wlo) {
    uint64_t xlo = (uint64_t)(h.lo ^ wlo);
    uint64_t plo = xlo * 435ULL;
    uint64_t nhi = ((uint64_t)(h.hi ^ whi) * 435ULL
                    + (xlo & 16777215ULL) * 256ULL
                    + (plo >> 32)) & U32_MASK;
    Hash64 out;
    out.hi = (uint32_t)nhi;
    out.lo = (uint32_t)(plo & U32_MASK);
    return out;
}

static Hash64 fnv64_i64(Hash64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    return fnv64_mix(h, (uint32_t)((uv >> 32) & U32_MASK), (uint32_t)(uv & U32_MASK));
}

static Hash64 fnv64_f64_bits(Hash64 h, double x) {
    double ax = fabs_d(x);
    int small = ax < 0.0009765625 && ax > 0.0;
    double m = small ? ax * 1024.0 : ax;
    int64_t e = small ? 1013 : 1023;
    while (m >= 2.0 && e < 2046) {
        m = m * 0.5;
        e = e + 1;
    }
    while (m > 0.0 && m < 1.0 && e > 0) {
        m = m * 2.0;
        e = e - 1;
    }
    double t = (e > 0 ? m - 1.0 : m * 0.5) * 1048576.0;
    uint32_t mhi = (uint32_t)((int64_t)t & 1048575LL);
    uint32_t whi = x == 0.0
        ? 0U
        : ((x < 0.0 ? 2147483648U : 0U) + (uint32_t)e * 1048576U + mhi);
    uint32_t wlo = x == 0.0
        ? 0U
        : (uint32_t)((int64_t)((t - (double)mhi) * 4294967296.0) & (int64_t)U32_MASK);
    return fnv64_mix(h, whi, wlo);
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (int i = 0; s[i] != '\0'; ++i) {
        int c = (unsigned char)s[i] - 48;
        if (c < 0 || c > 9 || acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + c;
    }
    if (acc > 0 && acc <= 1000000) {
        return acc;
    }
    return 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 0; i < argc; ++i) {
        if (argv[i][0] == '-' && argv[i][1] == '-' && argv[i][2] == 's' &&
            argv[i][3] == 'c' && argv[i][4] == 'a' && argv[i][5] == 'l' &&
            argv[i][6] == 'e' && argv[i][7] == '\0' && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

static int alloc_input_cols(InputCols *ic, int64_t n) {
    size_t sz = (size_t)n;
    ic->col_key = (int64_t *)calloc(sz, sizeof(int64_t));
    ic->col_shipdate = (int64_t *)calloc(sz, sizeof(int64_t));
    ic->col_qty = (int64_t *)calloc(sz, sizeof(int64_t));
    ic->col_ext_price = (double *)calloc(sz, sizeof(double));
    ic->col_disc = (double *)calloc(sz, sizeof(double));
    ic->col_tax = (double *)calloc(sz, sizeof(double));
    ic->col_supply_cost = (double *)calloc(sz, sizeof(double));
    return ic->col_key && ic->col_shipdate && ic->col_qty &&
           ic->col_ext_price && ic->col_disc && ic->col_tax && ic->col_supply_cost;
}

static void free_input_cols(InputCols *ic) {
    free(ic->col_key);
    free(ic->col_shipdate);
    free(ic->col_qty);
    free(ic->col_ext_price);
    free(ic->col_disc);
    free(ic->col_tax);
    free(ic->col_supply_cost);
}

static int alloc_part_cols(PartCols *pc, int64_t n) {
    size_t sz = (size_t)(n > 0 ? n : 1);
    pc->p_key = (int64_t *)calloc(sz, sizeof(int64_t));
    pc->p_qty = (int64_t *)calloc(sz, sizeof(int64_t));
    pc->p_disc_price = (double *)calloc(sz, sizeof(double));
    pc->p_charge = (double *)calloc(sz, sizeof(double));
    pc->p_profit = (double *)calloc(sz, sizeof(double));
    return pc->p_key && pc->p_qty && pc->p_disc_price && pc->p_charge && pc->p_profit;
}

static void free_part_cols(PartCols *pc) {
    free(pc->p_key);
    free(pc->p_qty);
    free(pc->p_disc_price);
    free(pc->p_charge);
    free(pc->p_profit);
}

static void generate_columns(InputCols *ic, int64_t n_rows) {
    int64_t s = SEED_DATA;
    for (int64_t i = 0; i < n_rows; ++i) {
        int64_t s1 = lcg_next(s);
        int64_t s2 = lcg_next(s1);
        int64_t s3 = lcg_next(s2);
        s = s3;

        int64_t nation = (s1 >> 8) % 25LL;
        int64_t year = (s1 >> 15) % 7LL;
        int64_t rflag = (s1 >> 20) % 3LL;
        int64_t lstat = (s1 >> 23) & 1LL;
        int64_t raw_seg = (s1 >> 24) & 31LL;
        int64_t seg = raw_seg < 16LL ? (raw_seg & 3LL) : (raw_seg - 16LL);
        int64_t key = (((nation * 7LL + year) * 3LL + rflag) * 2LL + lstat) * 16LL + seg;

        int64_t shipdate = (s2 >> 4) % 2556LL;
        int64_t qty = ((s2 >> 16) % 50LL) + 1LL;
        double unit_price = 10.0 + (double)((s2 >> 22) & 511LL) * 3.75
                            + (double)((s3 >> 4) & 63LL) * 0.125;
        double ext_price = (double)qty * unit_price;
        double disc = (double)((s3 >> 10) % 11LL) * 0.01;
        double tax = (double)((s3 >> 16) % 9LL) * 0.01;
        double cost_ratio = 0.45 + (double)((s3 >> 21) % 41LL) * 0.01;
        double supply_cost = unit_price * cost_ratio;

        ic->col_key[i] = key;
        ic->col_shipdate[i] = shipdate;
        ic->col_qty[i] = qty;
        ic->col_ext_price[i] = ext_price;
        ic->col_disc[i] = disc;
        ic->col_tax[i] = tax;
        ic->col_supply_cost[i] = supply_cost;
    }
}

static int64_t radix_histogram(const InputCols *ic, int64_t n_rows, int64_t *part_off) {
    int64_t hist[N_PARTS];
    for (int64_t p = 0; p < N_PARTS; ++p) {
        hist[p] = 0;
    }
    for (int64_t i = 0; i < n_rows; ++i) {
        if (ic->col_shipdate[i] <= SHIPDATE_CUTOFF) {
            int64_t p = mix31(ic->col_key[i] + 1337LL) & (int64_t)RADIX_MASK;
            hist[p] += 1;
        }
    }
    int64_t acc = 0;
    for (int64_t p = 0; p < N_PARTS; ++p) {
        part_off[p] = acc;
        acc += hist[p];
    }
    part_off[N_PARTS] = acc;
    return acc;
}

static void radix_scatter(
    const InputCols *ic,
    int64_t n_rows,
    const int64_t *part_off,
    PartCols *pc
) {
    int64_t cursor[N_PARTS];
    for (int64_t p = 0; p < N_PARTS; ++p) {
        cursor[p] = part_off[p];
    }
    for (int64_t i = 0; i < n_rows; ++i) {
        if (ic->col_shipdate[i] <= SHIPDATE_CUTOFF) {
            int64_t key = ic->col_key[i];
            int64_t p = mix31(key + 1337LL) & (int64_t)RADIX_MASK;
            int64_t dst = cursor[p];
            cursor[p] = dst + 1;

            int64_t qty = ic->col_qty[i];
            double ep = ic->col_ext_price[i];
            double dp = ep * (1.0 - ic->col_disc[i]);
            double chg = dp * (1.0 + ic->col_tax[i]);
            double cost_tot = ic->col_supply_cost[i] * (double)qty;
            double prf = dp - cost_tot;

            pc->p_key[dst] = key;
            pc->p_qty[dst] = qty;
            pc->p_disc_price[dst] = dp;
            pc->p_charge[dst] = chg;
            pc->p_profit[dst] = prf;
        }
    }
}

static AggSummary aggregate_partitions(const PartCols *pc, const int64_t *part_off) {
    int64_t ht_key[PART_HT_CAP];
    int64_t ht_gid[PART_HT_CAP];
    int64_t g_key[PART_HT_CAP];
    int64_t g_cnt[PART_HT_CAP];
    int64_t g_sum_qty[PART_HT_CAP];
    double g_sum_dp[PART_HT_CAP];
    double g_sum_chg[PART_HT_CAP];
    double g_sum_prf[PART_HT_CAP];
    double g_min_prf[PART_HT_CAP];
    double g_max_prf[PART_HT_CAP];

    AggSummary sum;
    sum.total_groups = 0;
    sum.total_cnt = 0;
    sum.total_qty = 0;
    sum.probes = 0;
    sum.collisions = 0;
    sum.top_key = -1;
    sum.has_group = 0;
    sum.total_dp = 0.0;
    sum.total_chg = 0.0;
    sum.total_prf = 0.0;
    sum.global_min_prf = 0.0;
    sum.global_max_prf = 0.0;
    sum.top_prf = 0.0;
    sum.h = hash64_init();

    for (int64_t p = 0; p < N_PARTS; ++p) {
        for (int64_t s = 0; s < PART_HT_CAP; ++s) {
            ht_key[s] = -1;
            ht_gid[s] = -1;
        }
        int64_t local_ng = 0;
        int64_t start = part_off[p];
        int64_t end = part_off[p + 1];

        for (int64_t idx = start; idx < end; ++idx) {
            int64_t key = pc->p_key[idx];
            int64_t qty = pc->p_qty[idx];
            double dp = pc->p_disc_price[idx];
            double chg = pc->p_charge[idx];
            double prf = pc->p_profit[idx];

            int64_t hv = mix31(key + 1337LL);
            int64_t slot = (hv >> RADIX_BITS) & (int64_t)PART_HT_MASK;
            for (;;) {
                sum.probes += 1;
                int64_t hk = ht_key[slot];
                if (hk == -1) {
                    int64_t gid = local_ng;
                    local_ng += 1;
                    ht_key[slot] = key;
                    ht_gid[slot] = gid;
                    g_key[gid] = key;
                    g_cnt[gid] = 1;
                    g_sum_qty[gid] = qty;
                    g_sum_dp[gid] = dp;
                    g_sum_chg[gid] = chg;
                    g_sum_prf[gid] = prf;
                    g_min_prf[gid] = prf;
                    g_max_prf[gid] = prf;
                    break;
                } else if (hk == key) {
                    int64_t gid = ht_gid[slot];
                    g_cnt[gid] += 1;
                    g_sum_qty[gid] += qty;
                    g_sum_dp[gid] += dp;
                    g_sum_chg[gid] += chg;
                    g_sum_prf[gid] += prf;
                    if (prf < g_min_prf[gid]) {
                        g_min_prf[gid] = prf;
                    }
                    if (prf > g_max_prf[gid]) {
                        g_max_prf[gid] = prf;
                    }
                    break;
                } else {
                    sum.collisions += 1;
                    slot = (slot + 1LL) & (int64_t)PART_HT_MASK;
                }
            }
        }

        sum.total_groups += local_ng;
        for (int64_t g = 0; g < local_ng; ++g) {
            int64_t gk = g_key[g];
            int64_t gc = g_cnt[g];
            int64_t gq = g_sum_qty[g];
            double gdp = g_sum_dp[g];
            double gchg = g_sum_chg[g];
            double gprf = g_sum_prf[g];
            double gmin = g_min_prf[g];
            double gmax = g_max_prf[g];

            sum.total_cnt += gc;
            sum.total_qty += gq;
            sum.total_dp += gdp;
            sum.total_chg += gchg;
            sum.total_prf += gprf;

            if (!sum.has_group) {
                sum.has_group = 1;
                sum.global_min_prf = gmin;
                sum.global_max_prf = gmax;
                sum.top_key = gk;
                sum.top_prf = gprf;
            } else {
                if (gmin < sum.global_min_prf) {
                    sum.global_min_prf = gmin;
                }
                if (gmax > sum.global_max_prf) {
                    sum.global_max_prf = gmax;
                }
                if (gprf > sum.top_prf || (gprf == sum.top_prf && gk < sum.top_key)) {
                    sum.top_prf = gprf;
                    sum.top_key = gk;
                }
            }

            sum.h = fnv64_i64(sum.h, gk);
            sum.h = fnv64_i64(sum.h, gc);
            sum.h = fnv64_i64(sum.h, gq);
            sum.h = fnv64_f64_bits(sum.h, gdp);
            sum.h = fnv64_f64_bits(sum.h, gchg);
            sum.h = fnv64_f64_bits(sum.h, gprf);
            sum.h = fnv64_f64_bits(sum.h, gmin);
            sum.h = fnv64_f64_bits(sum.h, gmax);
        }
    }

    return sum;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_rows = (int64_t)BASE_ROWS * scale;

    InputCols ic;
    if (!alloc_input_cols(&ic, total_rows)) {
        free_input_cols(&ic);
        return 2;
    }

    generate_columns(&ic, total_rows);

    int64_t part_off[N_PARTS + 1];
    int64_t n_pass = radix_histogram(&ic, total_rows, part_off);

    PartCols pc;
    if (!alloc_part_cols(&pc, n_pass)) {
        free_part_cols(&pc);
        free_input_cols(&ic);
        return 2;
    }

    radix_scatter(&ic, total_rows, part_off, &pc);
    free_input_cols(&ic);

    AggSummary sum = aggregate_partitions(&pc, part_off);
    free_part_cols(&pc);

    Hash64 hf = sum.h;
    hf = fnv64_i64(hf, scale);
    hf = fnv64_i64(hf, total_rows);
    hf = fnv64_i64(hf, n_pass);
    hf = fnv64_i64(hf, sum.total_groups);
    hf = fnv64_i64(hf, sum.total_cnt);
    hf = fnv64_i64(hf, sum.total_qty);
    hf = fnv64_i64(hf, sum.probes);
    hf = fnv64_i64(hf, sum.collisions);
    hf = fnv64_i64(hf, sum.top_key);
    hf = fnv64_f64_bits(hf, sum.total_dp);
    hf = fnv64_f64_bits(hf, sum.total_chg);
    hf = fnv64_f64_bits(hf, sum.total_prf);
    hf = fnv64_f64_bits(hf, sum.global_min_prf);
    hf = fnv64_f64_bits(hf, sum.global_max_prf);
    hf = fnv64_f64_bits(hf, sum.top_prf);

    int64_t sum_dp_e2 = round_i64(sum.total_dp * 100.0);
    int64_t sum_chg_e2 = round_i64(sum.total_chg * 100.0);
    int64_t sum_prf_e2 = round_i64(sum.total_prf * 100.0);
    int64_t min_prf_e2 = round_i64(sum.global_min_prf * 100.0);
    int64_t max_prf_e2 = round_i64(sum.global_max_prf * 100.0);
    int64_t top_prf_e2 = round_i64(sum.top_prf * 100.0);

    int64_t ok = (sum.total_cnt == n_pass && n_pass > 0 && n_pass < total_rows &&
                  sum.total_groups > 0 && sum.probes >= n_pass && sum.total_dp > 0.0 &&
                  sum.total_chg > sum.total_dp && sum.global_min_prf <= sum.global_max_prf &&
                  sum.top_key >= 0)
                     ? 1
                     : 0;

    printf(
        "db_columnar_radix_hash_agg scale=%" PRId64 " rows=%" PRId64 " passed=%" PRId64
        " parts=%d groups=%" PRId64 " probes=%" PRId64 " collisions=%" PRId64
        " sum_qty=%" PRId64 " sum_dp_e2=%" PRId64 " sum_chg_e2=%" PRId64
        " sum_prf_e2=%" PRId64 " min_prf_e2=%" PRId64 " max_prf_e2=%" PRId64
        " top_key=%" PRId64 " top_prf_e2=%" PRId64 " ok=%" PRId64
        " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        total_rows,
        n_pass,
        N_PARTS,
        sum.total_groups,
        sum.probes,
        sum.collisions,
        sum.total_qty,
        sum_dp_e2,
        sum_chg_e2,
        sum_prf_e2,
        min_prf_e2,
        max_prf_e2,
        sum.top_key,
        top_prf_e2,
        ok,
        hf.hi,
        hf.lo
    );

    return ok ? 0 : 1;
}
