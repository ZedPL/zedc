/*
 * Linear SVM Pegasos Stochastic Subgradient Trainer (d=64, N=4096, T=16 epochs) in C99.
 *
 * Implements the Primal Estimated sub-GrAdient SOlver for SVM (Shalev-Shwartz et al., 2011):
 *   min_w (lambda / 2) * ||w||_2^2 + (1 / N) * sum_i max(0, 1 - y_i * <w, x_i>)
 * with L2-ball projection onto {w : ||w||_2 <= 1 / sqrt(lambda)}, exact left-to-right
 * IEEE-754 f64 arithmetic (`-ffp-contract=off`), and bit-exact IEEE-754 hex checksums.
 *
 * Bit-exact IEEE-754 f64 parity with Pure Zed (`bench.zed`).
 */

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FEAT_D 64
#define NUM_SAMPLES 4096
#define DATA_LEN (NUM_SAMPLES * FEAT_D)
#define BASE_EPOCHS 16
#define LAMBDA_VAL (1.0 / 1024.0)
#define PROJ_R 32.0
#define PROJ_R2 1024.0

#define LCG_MASK 2147483647LL
#define LCG_MUL 1103515245LL
#define LCG_INC 12345LL
#define LCG_HALF 1073741824LL
#define LCG_INV (1.0 / 2147483648.0)

#define SEED_WSTAR 2654435761LL
#define SEED_DATA 1597334677LL
#define SEED_TRAIN 1013904223LL

typedef struct {
    uint32_t hi;
    uint32_t lo;
} U64;

static int64_t lcg_next(int64_t s) {
    return ((s & LCG_MASK) * LCG_MUL + LCG_INC) & LCG_MASK;
}

static U64 u64_from_f64_bits(double x) {
    U64 out;
    if (x == 0.0) {
        out.hi = 0U;
        out.lo = 0U;
        return out;
    }
    uint64_t bits = 0ULL;
    memcpy(&bits, &x, sizeof(bits));
    out.hi = (uint32_t)(bits >> 32);
    out.lo = (uint32_t)(bits & 0xFFFFFFFFULL);
    return out;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = 3421674724U;
    h.lo = 2216829733U;
    return h;
}

static U64 fnv_step_u64(U64 h, U64 w) {
    uint64_t xlo = (uint64_t)(h.lo ^ w.lo);
    uint64_t xhi = (uint64_t)(h.hi ^ w.hi);
    uint64_t plo = xlo * 435ULL;
    U64 out;
    out.hi = (uint32_t)((xhi * 435ULL + xlo * 256ULL + (plo >> 32)) & 0xFFFFFFFFULL);
    out.lo = (uint32_t)(plo & 0xFFFFFFFFULL);
    return out;
}

static U64 fnv_step_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    U64 w;
    w.hi = (uint32_t)((uv >> 32) & 0xFFFFFFFFULL);
    w.lo = (uint32_t)(uv & 0xFFFFFFFFULL);
    return fnv_step_u64(h, w);
}

static U64 fnv_f64_bits(U64 h, double x) {
    return fnv_step_u64(h, u64_from_f64_bits(x));
}

static double *alloc_f64(int64_t count) {
    double *p = (double *)malloc((size_t)count * sizeof(double));
    if (!p) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }
    return p;
}

static void generate_dataset(double *x, double *y) {
    double w_star[FEAT_D];
    int64_t sw = SEED_WSTAR & LCG_MASK;
    for (int64_t j = 0; j < FEAT_D; ++j) {
        sw = lcg_next(sw);
        w_star[j] = (double)(sw - LCG_HALF) * LCG_INV;
    }

    int64_t sd = SEED_DATA & LCG_MASK;
    for (int64_t i = 0; i < NUM_SAMPLES; ++i) {
        int64_t row = i * FEAT_D;
        double score = 0.0;
        for (int64_t j = 0; j < FEAT_D; ++j) {
            sd = lcg_next(sd);
            double xij = (double)(sd - LCG_HALF) * LCG_INV;
            x[row + j] = xij;
            score = score + w_star[j] * xij;
        }
        sd = lcg_next(sd);
        double noise = (double)(sd - LCG_HALF) * LCG_INV * 0.5;
        y[i] = (score + noise >= 0.0) ? 1.0 : -1.0;
    }
}

typedef struct {
    int64_t updates;
    int64_t active;
    int64_t projections;
} TrainStats;

static TrainStats pegasos_train(
    const double *restrict x,
    const double *restrict y,
    double *restrict w,
    int64_t epochs
) {
    for (int64_t j = 0; j < FEAT_D; ++j) {
        w[j] = 0.0;
    }

    int64_t total_steps = epochs * NUM_SAMPLES;
    int64_t rng = SEED_TRAIN & LCG_MASK;
    int64_t active = 0;
    int64_t projections = 0;

    for (int64_t step = 0; step < total_steps; ++step) {
        int64_t t = step + 1;
        rng = lcg_next(rng);
        int64_t idx = rng % NUM_SAMPLES;
        int64_t row = idx * FEAT_D;
        double yi = y[idx];

        double dot = 0.0;
        for (int64_t j = 0; j < FEAT_D; ++j) {
            dot = dot + w[j] * x[row + j];
        }

        double tf = (double)t;
        double decay = 1.0 - (1.0 / tf);
        double norm2 = 0.0;

        if (yi * dot < 1.0) {
            double eta = 1.0 / (LAMBDA_VAL * tf);
            double coeff = eta * yi;
            for (int64_t j = 0; j < FEAT_D; ++j) {
                double nw = decay * w[j] + coeff * x[row + j];
                w[j] = nw;
                norm2 = norm2 + nw * nw;
            }
            active += 1;
        } else {
            for (int64_t j = 0; j < FEAT_D; ++j) {
                double nw = decay * w[j];
                w[j] = nw;
                norm2 = norm2 + nw * nw;
            }
        }

        if (norm2 > PROJ_R2) {
            double proj = PROJ_R / sqrt(norm2);
            for (int64_t j = 0; j < FEAT_D; ++j) {
                w[j] = w[j] * proj;
            }
            projections += 1;
        }
    }

    TrainStats stats;
    stats.updates = total_steps;
    stats.active = active;
    stats.projections = projections;
    return stats;
}

typedef struct {
    int64_t correct;
    double w_norm2;
    double objective;
} EvalStats;

static EvalStats evaluate_svm(
    const double *restrict x,
    const double *restrict y,
    const double *restrict w
) {
    double w_norm2 = 0.0;
    for (int64_t j = 0; j < FEAT_D; ++j) {
        w_norm2 = w_norm2 + w[j] * w[j];
    }

    int64_t correct = 0;
    double hinge_sum = 0.0;
    for (int64_t i = 0; i < NUM_SAMPLES; ++i) {
        int64_t row = i * FEAT_D;
        double dot = 0.0;
        for (int64_t j = 0; j < FEAT_D; ++j) {
            dot = dot + w[j] * x[row + j];
        }
        double margin = y[i] * dot;
        if (margin > 0.0) {
            correct += 1;
        }
        if (margin < 1.0) {
            hinge_sum = hinge_sum + (1.0 - margin);
        }
    }

    EvalStats ev;
    ev.correct = correct;
    ev.w_norm2 = w_norm2;
    ev.objective = 0.5 * LAMBDA_VAL * w_norm2 + hinge_sum / (double)NUM_SAMPLES;
    return ev;
}

static int64_t parse_pos_int(const char *s, int64_t def_val) {
    if (!s || !*s) {
        return def_val;
    }
    int64_t acc = 0;
    int saw = 0;
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        if (*p < '0' || *p > '9') {
            return def_val;
        }
        acc = acc * 10 + (int64_t)(*p - '0');
        saw = 1;
    }
    return (saw && acc > 0) ? acc : def_val;
}

static int64_t parse_cli_scale(int argc, char **argv) {
    int64_t raw = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            raw = parse_pos_int(argv[i + 1], 1);
            break;
        }
        if (argv[i][0] != '-') {
            raw = parse_pos_int(argv[i], 1);
            break;
        }
    }
    if (raw < 1) {
        return 1;
    }
    if (raw > 8) {
        return 8;
    }
    return raw;
}

int main(int argc, char **argv) {
    int64_t scale = parse_cli_scale(argc, argv);
    int64_t epochs = scale * BASE_EPOCHS;

    double *x = alloc_f64(DATA_LEN);
    double *y = alloc_f64(NUM_SAMPLES);
    double *w = alloc_f64(FEAT_D);

    generate_dataset(x, y);
    TrainStats tr = pegasos_train(x, y, w, epochs);
    EvalStats ev = evaluate_svm(x, y, w);

    U64 h = fnv_init();
    h = fnv_step_i64(h, scale);
    h = fnv_step_i64(h, FEAT_D);
    h = fnv_step_i64(h, NUM_SAMPLES);
    h = fnv_step_i64(h, epochs);
    for (int64_t j = 0; j < FEAT_D; ++j) {
        h = fnv_f64_bits(h, w[j]);
    }
    h = fnv_f64_bits(h, ev.w_norm2);
    h = fnv_f64_bits(h, ev.objective);

    U64 norm2_w = u64_from_f64_bits(ev.w_norm2);
    U64 obj_w = u64_from_f64_bits(ev.objective);

    printf(
        "w97_svm_pegasos scale=%" PRId64 " d=%d n=%d epochs=%" PRId64
        " updates=%" PRId64 " active=%" PRId64 " proj=%" PRId64
        " correct=%" PRId64 " w_norm2_hex=%08x%08x obj_hex=%08x%08x"
        " w_fnv64=%08x%08x\n",
        scale,
        FEAT_D,
        NUM_SAMPLES,
        epochs,
        tr.updates,
        tr.active,
        tr.projections,
        ev.correct,
        norm2_w.hi,
        norm2_w.lo,
        obj_w.hi,
        obj_w.lo,
        h.hi,
        h.lo
    );

    free(x);
    free(y);
    free(w);
    return 0;
}
