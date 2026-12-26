# `chess_see_static_exchange` — 64-Bit Bitboard Chess Static Exchange Evaluation (SEE) + X-Ray Battery & Pin/Check Detector

Deterministic 64-bit bitboard chess tactical analysis benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against pure Zed (`PortCaps = []`) with **100% bit-exact score and checksum parity** and **zero memory leaks** (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`).

## Workload Overview

- **64-Bit Bitboard Representation & Precomputed Attack Tables**:
  - 12 piece bitboards (6 piece types `P/N/B/R/Q/K` × 2 colors) plus side and combined occupancy bitboards (`uint64_t` in C99, exact split-32 `BB(lo, hi)` in pure Zed).
  - Precomputed 8-direction ray tables (`N, NE, E, NW, S, SW, W, SE`), knight leaps, king steps, and color-specific pawn attack tables for all 64 squares.
  - Classical ray-casting sliding attacks (`LSB` for positive rays, `MSB` for negative rays) and SWAR 32-bit `popcnt` for exact cross-language bit-level parity.
- **Pin, Check & Discovered-Check Bitboard Detector**:
  - Direct checkers on side-to-move's king (`checks` and `dbl_checks` where `popcount(checkers) >= 2`).
  - Absolute pinned-piece bitboards for both colors (`pinned`) with per-square pin direction and pinner square tracking (`pin_dir`, `pin_pinner`).
  - Discovered-check blocker detection (`dc_blockers`) scanning rays from the enemy king through friendly pieces to friendly sliders.
- **Pin-Aware Static Exchange Evaluation (SEE) with X-Ray Battery Uncovering**:
  - Standard centipawn material table (`P=100, N=320, B=330, R=500, Q=900, K=20000`) plus pawn promotion capture bonus (`+800` cp on ranks 1/8).
  - Least-valuable-attacker (LVA) selection per swap ply that respects active absolute pins (`pin_blocks`) unless the pinner has already been removed from occupancy or the target lies on the pin ray.
  - Dynamic x-ray battery discovery (`xrays`) after every removal from `occ` (diagonal x-rays uncovered by pawns, bishops, queens, or kings; orthogonal x-rays uncovered by rooks, queens, or kings).
  - Standard negamax swap-list backward pass (`gain[k-1] = -max(-gain[k-1], gain[k])`).
- **4,096 Deterministic Capture Positions (`--scale 1`)**:
  - Procedurally generated via a deterministic LCG (`s' = (s * 1664525 + 1013904223) & 0xFFFFFFFF`) with non-adjacent kings, stacked orthogonal/diagonal x-ray batteries, opposing batteries, pawn/knight attackers, injected absolute pins, discovered-check blockers, direct checks, and midgame clutter.
  - Evaluates SEE on every legal capture onto enemy non-king pieces and folds every position's check/pin/DC counts, SEE sum, best SEE, and x-ray discoveries into a 64-bit FNV-1a checksum (`fnv64`).

## Input Scales, Expected Checksums & Timings

| Scale | CLI Flag | Positions | SEE Evals | Pos / Zero / Neg | SEE Sum | Min / Max | X-Rays | Pin Blocks | Checks (Dbl) | Pinned | DC Blockers | Expected `fnv64` |
| --- | --- | ---: | ---: | --- | ---: | --- | ---: | ---: | --- | ---: | ---: | --- |
| `1x` | `--scale 1` | `4096` | `47684` | `32153 / 2295 / 13236` | `-62421470` | `-20000 / 1700` | `49388` | `7322` | `2491 (833)` | `2593` | `2627` | `8caee4836cbc018e` |
| `4x` | `--scale 4` | `16384` | `191302` | `128908 / 9509 / 52885` | `-249004230` | `-20480 / 1700` | `197783` | `27294` | `9789 (3371)` | `10349` | `10364` | `7135cedd19ee2f56` |

Exact expected output lines:

```text
chess_see_static_exchange scale=1 positions=4096 evals=47684 pos=32153 zero=2295 neg=13236 sum=-62421470 min=-20000 max=1700 xrays=49388 pin_blocks=7322 checks=2491 dbl_checks=833 pinned=2593 dc_blockers=2627 fnv64=8caee4836cbc018e
chess_see_static_exchange scale=4 positions=16384 evals=191302 pos=128908 zero=9509 neg=52885 sum=-249004230 min=-20480 max=1700 xrays=197783 pin_blocks=27294 checks=9789 dbl_checks=3371 pinned=10349 dc_blockers=10364 fnv64=7135cedd19ee2f56
```

### Measured 5-Run Median Performance (`x86_64-linux`)

| Scale | C99 (`gcc -O3 -ffp-contract=off`) | Pure Zed (`stage2_o3`, `PortCaps = []`) | Ratio (Zed / C99) |
| --- | ---: | ---: | ---: |
| `--scale 1` (`4,096` positions) | `26.95 ms` | `83.00 ms` | `3.08x` |
| `--scale 4` (`16,384` positions) | `104.70 ms` | `339.51 ms` | `3.24x` |

## Build & Verify

```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
  benchmarks/c_vs_zed/chess_see_static_exchange/chess_see_static_exchange.c \
  -o /tmp/chess_see_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/chess_see_static_exchange/chess_see_static_exchange.zed
/tmp/zedc check benchmarks/c_vs_zed/chess_see_static_exchange/chess_see_static_exchange.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/chess_see_static_exchange/chess_see_static_exchange.zed /tmp/chess_see_zed.o
gcc -no-pie /tmp/chess_see_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/chess_see_zed -lpthread -ldl -lm

# Bit-exact parity & strict zero-leak verification
/tmp/chess_see_c --scale 1 > /tmp/c_out.txt
/tmp/chess_see_zed --scale 1 > /tmp/zed_out.txt
diff -u /tmp/c_out.txt /tmp/zed_out.txt
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/chess_see_zed --scale 1 > /tmp/zed_strict.txt
diff -u /tmp/c_out.txt /tmp/zed_strict.txt
```
