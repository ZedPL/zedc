# `chess_magic_bitboard_movegen` — 64-Bit Kindergarten-Bitboard Slider Move Generator + Perft Depth-4

Deterministic 64-bit sliding-piece attack table builder, full legal chess move generator, and Perft depth-4 benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against pure Zed (`PortCaps = []`) with **100% bit-exact node-count, move-category, and FNV-1a checksum parity**.

## Workload Overview

- **64-Bit Kindergarten Bitboard Sliding Attack Tables** (Rooks, Bishops, Queens):
  - `first_rank[512]` (8 files × 64 inner 6-bit occupancies) for `O(1)` rank, diagonal, and anti-diagonal attack lookups
  - `a_file[512]` (8 ranks × 64 inner 6-bit occupancies) with 64-bit file-to-rank magic compression for `O(1)` file attacks
  - `diag_mask[64]` and `anti_mask[64]` masks with `0x0101010101010101` broadcast/fold for `O(1)` bishop attacks
  - Precomputed leaper & pawn capture tables (`knight[64]`, `king[64]`, `wpawn_cap[64]`, `bpawn_cap[64]`) and De Bruijn 32-bit `lsb32` bit-scan
  - Startup self-verification compares Kindergarten rook & bishop attacks against an independent ray-caster across all `64 × 64` square/occupancy pairs (`table_ok=1`, `table_fnv64=12959a7b56a69b45`)
- **Full Legal Move Generator + Make/Unmake**:
  - Covers quiet moves, captures, double pawn pushes, en passant (including rank-pinned discovered-check legality), kingside/queenside castling (transit & destination check validation + castling rights updates), and 4-piece promotions (Q/R/B/N)
  - Pure Zed implementation uses split 32-bit `(lo, hi)` bitboard halves (avoiding BigInt heap promotion) and uniquely owned flat `[int]` board/move-stack/stats arrays for zero-allocation in-place COW updates
- **Canonical Perft Positions (Depths 1..4)**:
  - `startpos`: `rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1`
    - `d1=20`, `d2=400`, `d3=8902`, `d4=197281` (`caps=1576`, `ep=0`, `castles=0`, `promos=0`)
  - `kiwipete`: `r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1`
    - `d1=48`, `d2=2039`, `d3=97862`, `d4=4085603` (`caps=757163`, `ep=1929`, `castles=128013`, `promos=15172`)

## Scales, Expected Outputs & Measured Performance

| Scale | Rounds | Total Nodes | Captures | En Passant | Castles | Promotions | `fnv64` | C99 `-O3` (median) | Pure Zed (median) | Ratio |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `1` | `1` | `4392155` | `776234` | `1975` | `131268` | `15172` | `e0b902aae6b850a8` | `147.63 ms` | `869.35 ms` | `5.89x` |
| `2` | `2` | `8784310` | `1552468` | `3950` | `262536` | `30344` | `10c45fe6b46cb385` | `292.96 ms` | `1712.76 ms` | `5.85x` |

Exact expected output for `scale=1`:

```text
chess_magic_bitboard_movegen scale=1 table_ok=1 table_fnv64=12959a7b56a69b45
startpos d1=20 d2=400 d3=8902 d4=197281 caps=1576 ep=0 castles=0 promos=0
kiwipete d1=48 d2=2039 d3=97862 d4=4085603 caps=757163 ep=1929 castles=128013 promos=15172
summary total_nodes=4392155 caps=776234 ep=1975 castles=131268 promos=15172 check=PASS fnv64=e0b902aae6b850a8
```

## Build & Verify

```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
  benchmarks/c_vs_zed/chess_magic_bitboard_movegen/chess_magic_bitboard_movegen.c \
  -o /tmp/bench_chess_bb_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/chess_magic_bitboard_movegen/chess_magic_bitboard_movegen.zed
/tmp/zedc check benchmarks/c_vs_zed/chess_magic_bitboard_movegen/chess_magic_bitboard_movegen.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/chess_magic_bitboard_movegen/chess_magic_bitboard_movegen.zed /tmp/bench_chess_bb_zed.o
gcc -O3 /tmp/bench_chess_bb_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/bench_chess_bb_zed -lm -lpthread

# Bit-exact parity & strict zero-leak verification
diff -u <(/tmp/bench_chess_bb_c 1) <(/tmp/bench_chess_bb_zed 1)
diff -u <(/tmp/bench_chess_bb_c 1) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_chess_bb_zed 1)
```
