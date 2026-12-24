# C-vs-Zed Benchmark Suite (Track 2): Chess Engine

Head-to-head graph-search engine benchmark comparing a zero-warning C99 `-O3` reference (`chess.c`) against a modular pure-Zed implementation (`chess.zed` + 7 pure modules, compiled natively via `stage2_full emit-obj` + `rt_shim.o` with `ZED_S1_VERIFY_LIVE_ZERO=1`).

## Workloads

1. **Complete Legal Move Generator**: 64-square mailbox + attack-ray / step tables, pins, checks, castling (O-O / O-O-O), en passant (including discovered-check legality), 4-piece promotions, and incremental 56-bit Zobrist copy-make.
2. **Exact Perft Ground Truth**:
   - Standard Startpos (`d1..4`): `20`, `400`, `8902`, `197281`.
   - Kiwipete (`d1..3`): `48`, `2039`, `97862`.
3. **Iterative-Deepening Negamax Alpha-Beta + Quiescence + Zobrist TT**:
   - 65,536-entry direct-mapped transposition table (`TT_EXACT`, `TT_LOWER`, `TT_UPPER`).
   - MVV-LVA + TT-move insertion ordering, 6-ply capture quiescence, piece-square evaluation.
   - Startpos depth 4 (`best=b1c3`, `score=0`, `nodes=3697`, `tt_hits=24`).
   - Kiwipete depth 4 (`best=e2a6`, `score=50`, `nodes=28880`, `tt_hits=358`).
4. **Deterministic MCTS / UCB1**:
   - Flat arena-indexed tree with UCB1 selection, legal-move expansion, 12-ply capture-biased deterministic rollouts, and score backpropagation over 250 iterations on Kiwipete (`best=c3a4`, `visits=250`, `tree_nodes=2088`, `checksum=40459421118043288`).

## Files

- `chess.c` — C99 reference engine (`gcc -O3 -Wall -Wextra -Werror`).
- `zed.manifest` — Pure ZedPL package manifest (`grants = ""`).
- `zed_entry.c` — Minimal C99 entry shim forwarding `argc`/`argv` into `zed_main`.
- `types.zed` — Core constants, structs, move packing, and 56-bit XorShift PRNG.
- `zobrist.zed` — Deterministic 56-bit Zobrist key generation and position hashing.
- `board.zed` — FEN parser, attack detection, copy-make, and UCI formatter.
- `movegen.zed` — Complete legal move generator and Perft leaf counter.
- `eval.zed` — Material + Piece-Square Tables and MVV-LVA move ordering.
- `search.zed` — Iterative-deepening Negamax Alpha-Beta, Quiescence, and Zobrist TT.
- `mcts.zed` — Deterministic MCTS / UCB1 game-tree search.
- `chess.zed` — Benchmark driver emitting structured metrics and PASS/FAIL status.
- `run_bench.sh` — Reproducible build, bit-for-bit parity check, zero-leak check, and multi-run timing harness.

## Running

```bash
STAGE2=/tmp/s2/stage2_full RT_SHIM_O=/tmp/s2/rt_shim.o bash benchmarks/c_vs_zed/chess/run_bench.sh
```
