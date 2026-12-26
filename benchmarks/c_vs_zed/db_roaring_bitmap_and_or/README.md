# Roaring Bitmap Array/Bitset/Run Container AND/OR/XOR Set Algebra (`db_roaring_bitmap_and_or`)

Deterministic 32-bit Roaring Bitmap compressed container engine benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic pure Zed (`PortCaps = []`, `stage2_o3` native AOT) with 100% bit-exact deterministic output parity and strict Perceus zero-leak verification.

## Workload Architecture

Deterministic workload (fixed LCG schedule `seed0 = (135792468 + bm_idx * 97531) & 0x7fffffff`, zero external inputs) parameterized by integer CLI `scale` (default `1`, `200` set-algebra queries per scale unit):

- **32-Bit Roaring Bitmap Container Engine (`16` Bitmaps x `32` 16-Bit Chunks = `2,097,152`-Element Universe)**:
  - **Sorted 16-Bit Array Containers (`KIND_ARRAY = 1`)**: Sorted `0..65535` element vectors used whenever container cardinality `<= 4,096` (`ARRAY_MAX_CARD`).
  - **8 KB Bitset Containers (`KIND_BITSET = 2`)**: Dense `2,048 x 32-bit` (`8,192` bytes, `65,536` bits) bitmaps using SWAR 32-bit popcount (`popcount32`) and word-aligned range operations (`bitset_set_range`, `bitset_count_range`).
  - **Run-Length Encoded Run Containers (`KIND_RUN = 3`)**: Sorted non-adjacent inclusive intervals `[start, len]` covering `[start, start + len]`, promoted by `container_run_optimize` whenever `n_runs <= 2,048` and `2 * n_runs < min(card, 4,096)`.
  - **Balanced Corpus (`205` Array / `120` Bitset / `138` Run containers across `16` bitmaps)**: Combines sparse scattered chunks, dense randomized bitsets, multi-interval bursty runs, and empty chunks.
- **Full Pairwise Set Algebra (`AND`, `OR`, `XOR`) & Zero-Alloc Cardinality**:
  - **Intersection (`AND`)**: Specialized pairwise kernels for `Array & Array`, `Array & Bitset`, `Array & Run`, `Bitset & Bitset`, `Bitset & Run`, and `Run & Run` with automatic canonicalization (down-converting sparse bitsets `<= 4,096` to arrays).
  - **Union (`OR`)**: Specialized pairwise kernels for `Array | Array` (auto-promoting `> 4,096` to bitset), `Array | Bitset`, `Array | Run`, `Bitset | Bitset`, `Bitset | Run`, and coalescing `Run | Run`.
  - **Symmetric Difference (`XOR`)**: Pairwise `Array ^ Array`, `Array ^ Bitset`, `Bitset ^ Bitset`, and canonicalized run-XOR with automatic empty-container pruning and array down-conversion.
  - **Zero-Alloc Cardinality Cross-Check**: Direct allocation-free `bitmap_and_card` across all 9 container-kind pairs verifies exact algebraic identities on every query:
    - `|A & B| == bitmap_and_card(A, B)`
    - `|A | B| == |A| + |B| - bitmap_and_card(A, B)`
    - `|A ^ B| == |A| + |B| - 2 * bitmap_and_card(A, B)`
    - Compound `(A | B) & C` / `(A ^ B) & C` + `bitmap_run_optimize` cardinality invariance
- **Deterministic Checksum**: Folds corpus and per-query container keys, kinds, cardinalities, boundary elements / bitset sample words, and global totals into a split-32 64-bit FNV-1a digest.

## Input Sizes & Exact Expected Output

| Scale | Queries | Corpus (`Arr/Bs/Run`) | Result (`Arr/Bs/Run`) | `and_card` | `or_card` | `xor_card` | `cmp_card` | Identities | Expected `fnv64` |
| :--- | ---: | :---: | :---: | ---: | ---: | ---: | ---: | :---: | :--- |
| `1x` (default) | 200 | `205/120/138` | `2516/2712/719` | 3,689,543 | 30,557,098 | 29,971,672 | 8,729,090 | `200/200` | `d4a4dc324a0360fb` |
| `4x` | 800 | `205/120/138` | `10100/10850/2850` | 14,744,400 | 122,274,050 | 119,736,250 | 34,515,250 | `800/800` | `3374e0101b5d3012` |

Exact stdout lines:

```text
db_roaring_bitmap_and_or scale=1 queries=200 corpus_containers=205/120/138 res_containers=2516/2712/719 and_card=3689543 or_card=30557098 xor_card=29971672 cmp_card=8729090 ident=200/200 ok=1 fnv64=d4a4dc324a0360fb
db_roaring_bitmap_and_or scale=4 queries=800 corpus_containers=205/120/138 res_containers=10100/10850/2850 and_card=14744400 or_card=122274050 xor_card=119736250 cmp_card=34515250 ident=800/800 ok=1 fnv64=3374e0101b5d3012
```

## Measured Performance (7-Run Median)

| Scale | C99 (`gcc -O3 -ffp-contract=off -lm`) | Pure Zed (`stage2_o3` AOT) | Zed / C99 Ratio |
| :--- | ---: | ---: | ---: |
| `1x` | 61.38 ms | 124.71 ms | 2.03x |
| `4x` | 253.62 ms | 587.47 ms | 2.32x |

## Build & Verify

```bash
# Strict C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/db_roaring_bitmap_and_or/db_roaring_bitmap_and_or.c \
    -o /tmp/roaring_c -lm

# Pure Zed (stage2_o3)
/tmp/zedc fmt --check benchmarks/c_vs_zed/db_roaring_bitmap_and_or/db_roaring_bitmap_and_or.zed
/tmp/zedc check benchmarks/c_vs_zed/db_roaring_bitmap_and_or/db_roaring_bitmap_and_or.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/db_roaring_bitmap_and_or/db_roaring_bitmap_and_or.zed /tmp/roaring_zed.o
gcc -no-pie /tmp/roaring_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/roaring_zed

# Bit-exact parity + strict zero-leak verification (1x and 4x)
for s in 1 4; do
  /tmp/roaring_c "$s" > /tmp/c_out.txt
  /tmp/roaring_zed "$s" > /tmp/zed_out.txt
  diff -u /tmp/c_out.txt /tmp/zed_out.txt
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/roaring_zed "$s" > /tmp/zed_strict.txt
  diff -u /tmp/c_out.txt /tmp/zed_strict.txt
done
```
