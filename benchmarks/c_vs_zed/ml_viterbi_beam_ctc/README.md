# `ml_viterbi_beam_ctc` — Speech ASR CTC Prefix Beam Search & Viterbi Forced Alignment (C99 vs Pure Zed)

Deterministic log-semiring Connectionist Temporal Classification (CTC) speech ASR decoding and forced-alignment benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic Pure Zed (`PortCaps = []`) with **100% bit-exact IEEE-754 path, score, and checksum parity** and **zero heap leaks** under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.

## Workload & Algorithms
- **Acoustic Matrix Dimensions**: `T_FRAMES = 256` frames x `V_SYMS = 40` output symbols (`0 = <blank>`, `1..39 = phonemes`), evaluated across `N_UTTS = 16` deterministic utterances (`163,840` frame-symbol log-posteriors total)
- **Synthetic Acoustic Log-Posteriors (`256 x 40`)**:
  - Generated per utterance from a fixed LCG seed (`INIT_SEED = 246813579`) and a `TARGET_LEN = 32` ground-truth phoneme sequence (expanded to `STATE_LEN = 2 * 32 + 1 = 65` CTC states `[blank, y_0, blank, ..., y_31, blank]`)
  - Structured temporal phoneme bumps, blank transitions, competing confusable phoneme peaks, and pseudo-random acoustic noise normalized per frame via exact `max`-shifted log-softmax
- **Four Log-Semiring CTC Kernels per Utterance**:
  1. **CTC Greedy Best-Path Decoding**: Per-frame argmax over 40 symbols with consecutive duplicate and `<blank>` collapse
  2. **CTC Prefix Beam Search (`BEAM_WIDTH = 16`, `TOP_K = 10`)**:
     - Exact log-semiring `(p_b, p_nb)` prefix accumulation using `logaddexp`
     - Compact prefix trie (`MAX_TRIE = 4200`) with generation-stamped O(1) open-addressed trie edge hash table (`TRIE_HT_CAP = 8192`) and per-frame candidate deduplication hash table (`CAND_HT_CAP = 512`)
     - Deterministic top-`16` beam pruning ordered by `(p_tot DESC, cand_key ASC)` and full parent-pointer prefix traceback
  3. **CTC Viterbi Forced Alignment (Max-Plus Semiring)**:
     - `256 x 65` dynamic program with legal CTC stay (`u`), step (`u - 1`), and non-blank skip (`u - 2` when `S[u] != 0 && S[u] != S[u - 2]`) transitions
     - Full `16,640`-entry backpointer table and 256-frame aligned state traceback
  4. **CTC Forward Log-Likelihood (Log-Sum-Exp Semiring)**:
     - Exact forward variable accumulation over the same `256 x 65` CTC topology via `logaddexp`, yielding exact sequence log-likelihood `logaddexp(alpha[U-1], alpha[U-2])`
- **Determinism & Bit-Exact Parity**:
  - Identical non-contracting IEEE-754 `f64` arithmetic and pure-arithmetic range-reduced `fast_exp`, `fast_log`, and `logaddexp`
  - Exact IEEE-754 bit-level FNV-1a 64-bit checksum across every greedy decoded symbol & score, every top beam prefix symbol & top-16 final beam scores, every 256-frame Viterbi alignment path & score, and every CTC forward log-likelihood

## Build & Run
```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
  ml_viterbi_beam_ctc.c -o c_bench -lm
./c_bench > c_out

# Pure Zed
/tmp/zedc fmt --check ml_viterbi_beam_ctc.zed
/tmp/zedc check ml_viterbi_beam_ctc.zed
/tmp/zedc emit-obj ml_viterbi_beam_ctc.zed zed_bench.o
gcc -no-pie zed_bench.o /tmp/rt_shim.o /tmp/main_shim.o -o zed_bench -lpthread -ldl -lm
./zed_bench > zed_out
diff -u c_out zed_out

# Strict zero-leak verification
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./zed_bench
```

## Expected Deterministic Output
```text
ml_viterbi_beam_ctc frames=256 syms=40 utts=16 beam=16 topk=10 target_len=32 greedy_syms=688 beam_syms=973 viterbi_bits=c0b4fe6ccfd121f2 beam_bits=c0b2a863a79f8d5c fwd_bits=c0b2de665f3ad270 checksum=b09937914c85438f
```

## Measured Performance (5 interleaved runs after 1 warmup)
| Implementation | Median (ms) | Min (ms) | Max (ms) | Ratio vs C99 |
| --- | ---: | ---: | ---: | ---: |
| C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) | 68.59 | 35.46 | 74.07 | 1.000x |
| Pure Zed (`stage2 emit-obj`, `PortCaps = []`) | 210.63 | 138.37 | 228.13 | 3.071x |
