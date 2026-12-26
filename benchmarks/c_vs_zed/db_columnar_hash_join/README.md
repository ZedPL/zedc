# Columnar Vectorized Hash Join + Bitmap Predicate Filter (`db_columnar_hash_join`)

Columnar analytical database benchmark comparing strict C99 (`-O3 -ffp-contract=off -march=native`) against pure Zed (`PortCaps = []`) with 100% bit-exact deterministic output parity.

## Workload Architecture

Deterministic workload (fixed LCG seed `820713`, zero external inputs) parameterized by integer CLI `scale` (default `1`):

- **Dimension table** (`N_DIM = 32768 * scale` rows): 4 columnar arrays (`d_key`, `d_group` in `0..255`, `d_weight` in `1..16`, `d_tier` in `0..7`) with guaranteed-unique 30-bit keys via Knuth multiplicative permutation.
- **Hash table build**: Open-addressing linear-probing SoA hash table (`ht_key`, `ht_val`) sized to the smallest power of 2 `>= 2 * N_DIM` (50% load factor).
- **Fact table** (`N_FACT = 262144 * scale` rows): 6 columnar arrays (`f_key` with 75% hit / 25% guaranteed miss rate, `f_region`, `f_status`, `f_qty`, `f_price`, `f_disc`).
- **Phase 1 — Vectorized Bitmap Predicate Filter**: Evaluates 4 column predicates (`f_region in [2, 11]`, `f_status not in {0, 7}`, `f_qty >= 5`, `f_disc <= 11`) in 32-row chunks into a packed 32-bit selection bitmap (`N_FACT / 32` words).
- **Phase 2 — Bitmap-Driven Hash Join Probe + Grouped Aggregation**: Iterates bitmap words (fast-skipping `mask == 0`), probes the dimension hash table for set bits, computes exact integer revenue `qty * price * (100 - disc) * weight + tier * 17`, and updates per-group `COUNT`, `SUM`, `MIN`, and `MAX` across 256 groups.
- **Phase 3 — Deterministic Checksum**: Folds global counters and all active group aggregates into a split-u32 FNV-1a 64-bit checksum.

## Input Sizes & Exact Expected Output

| Scale | Dimension Rows | Fact Rows | Hash Table Capacity | Filtered Rows | Matched Rows | Active Groups | Probes | Expected Checksum |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `1x` (default) | 32,768 | 262,144 | 65,536 | 86,494 | 64,874 | 256 | 152,387 | `c1f196c490cba439` |
| `4x` | 131,072 | 1,048,576 | 262,144 | 346,139 | 259,797 | 256 | 601,690 | `673868d51a4c430f` |

Exact stdout lines:

```text
db_columnar_hash_join scale=1 dim=32768 fact=262144 ht_cap=65536 filtered=86494 matched=64874 groups=256 probes=152387 sum=3863357244499 min=71276 max=405574950 ok=1 checksum=c1f196c490cba439
db_columnar_hash_join scale=4 dim=131072 fact=1048576 ht_cap=262144 filtered=346139 matched=259797 groups=256 probes=601690 sum=15358325089885 min=48317 max=414694434 ok=1 checksum=673868d51a4c430f
```

## Build & Verify

```bash
# Strict C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native db_columnar_hash_join.c -o db_chj_c -lm

# Pure Zed (stage2_o3)
zedc fmt --check db_columnar_hash_join.zed
zedc check db_columnar_hash_join.zed
zedc emit-obj db_columnar_hash_join.zed db_chj_zed.o
gcc -no-pie db_chj_zed.o rt_shim.o main_shim.o -o db_chj_zed

# Parity + strict zero-leak verification (1x and 4x)
for s in 1 4; do
  ./db_chj_c "$s" > c_out.txt
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./db_chj_zed "$s" > zed_out.txt
  diff -u c_out.txt zed_out.txt
done
```
