# `chess_alphabeta_tt` — 64-Bit Bitboard Chess Search Benchmark

Deterministic C99 vs pure-Zed (`PortCaps = []`) benchmark implementing a 64-bit bitboard chess move generator and search engine:

- **64-bit bitboard representation**: 12 piece bitboards, 2 color occupancy bitboards, precomputed 8-direction ray tables, knight/king/pawn attack masks, classical ray-blocker sliding attacks, and legal move validation (castling, en passant, promotions, pins, checks).
- **Perft verification**: Exact depth-3 perft across all 4 canonical tactical positions (`97862`, `2812`, `62379`, `48524` — matching published Chess Programming Wiki Perft(3) values on Kiwipete, Position 3, and Position 5).
- **Iterative-deepening Negamax Alpha-Beta**: Depth 1..4 search with incremental 64-bit Zobrist hashing, 16,384-entry Transposition Table (exact / lower / upper bounds + TT move ordering), MVV-LVA capture ordering, quiescence search (`Q_MAX_DEPTH = 3`), and material + piece-square + king-pawn-shield evaluation.

## Canonical Positions (4)

1. `pos0` (Kiwipete): `r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1`
2. `pos1` (Endgame EP/Pin): `8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1`
3. `pos2` (Complex Promotion): `rnbq1k1r/pp1Pbppp/2p5/8/2B5/8/PPP1NnPP/RNBQK2R w KQ - 1 8`
4. `pos3` (Tactical Middlegame): `r1b2rk1/pp1nqppp/2pbpn2/3p4/2PP4/2NBPN2/PPQ2PPP/R1B2RK1 w - - 0 1`

## Input Scales & Expected Checksums

CLI argument: `<scale>` (default `1`, positive integer number of rounds across all 4 positions; `perft_depth=3`, `search_depth=4`).

| Scale | Rounds | Perft Nodes | Search Nodes | TT Hits | `best_move_hash` | Exact `checksum` (FNV-1a 64-bit) |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `1x` (`1`) | 1 | `211577` | `67356` | `1269` | `c7bebf81a1f758bf` | `8412d6a392ce5cfa` |
| `4x` (`4`) | 4 | `846308` | `269424` | `5076` | `b01d4295cedc8965` | `acf768125dbfdf95` |

## Build & Verify

```sh
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native chess_alphabeta_tt.c -o chess_c -lm

# Pure Zed (PortCaps = [])
zedc fmt --check chess_alphabeta_tt.zed
zedc check chess_alphabeta_tt.zed
zedc emit-obj chess_alphabeta_tt.zed chess_zed.o
gcc -O2 -no-pie -fno-strict-aliasing main_shim.o rt_shim.o chess_zed.o -o chess_zed

# Bit-exact parity (1x and 4x) + strict zero-leak verification
./chess_c 1 > c_1x.out && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./chess_zed 1 > z_1x.out && diff -u c_1x.out z_1x.out
./chess_c 4 > c_4x.out && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./chess_zed 4 > z_4x.out && diff -u c_4x.out z_4x.out
```
