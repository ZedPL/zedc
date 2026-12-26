# B+ Tree Bulk Load + Range Scan + Point Probe Index Engine (`db_bplus_bulk_load`)

Fanout-32 B+ tree database index benchmark comparing strict C99 (`gcc -O3 -ffp-contract=off -lm`) against pure Zed (`PortCaps = []`) with 100% bit-exact deterministic output parity.

## Workload Architecture

Deterministic workload (fixed LCG seed `840917`, zero external inputs) parameterized by integer CLI `scale` (default `1`):

- **Tree Geometry**: Flat-arena fanout-32 B+ tree (`LEAF_CAP = 32`, `INT_MAX_KEYS = 31`, `INT_MAX_CH = 32`, 32-slot strided SoA pools `lk`, `lv`, `lc`, `ln`, `ik`, `ic`, `in_cnt`).
- **Phase 1 — Bottom-Up Bulk Load** (`49,152 * scale` keys): Generates strictly increasing even keys, packs leaves 100% full (`32` keys/leaf) with forward `ln` leaf-chain links, and builds internal levels bottom-up at `24` children per internal node.
- **Phase 2 — Dynamic Split Insertions** (`16,384 * scale` keys): Generates guaranteed-disjoint odd keys (`bulk_keys[3*i] + 1`), applies a deterministic Fisher-Yates shuffle, and inserts each key dynamically through the tree, triggering real leaf splits (`16/17`), internal splits (`15/16` with median key promotion), and root growth up to `65,536 * scale` total unique keys.
- **Phase 3 — Leaf-Chain Integrity Verification**: Walks the full `ln` leaf linked list from leaf `0` to `-1`, verifying strict ascending key order and exact total key count (`65,536 * scale`).
- **Phase 4 — Point Probes** (`100,000 * scale` queries): Descends internal nodes via upper-bound binary search and leaves via lower-bound binary search (~75% guaranteed hits across bulk and dynamically inserted keys, ~25% guaranteed in-range misses).
- **Phase 5 — Leaf-Linked Range Scans** (`1,000 * scale` scans): Descends to `lower_bound(lo)` and traverses linked `ln` leaves across `[lo, lo + span]` (`span in [512, 4607]`), accumulating scanned rows, visited leaves, and value sums.
- **Phase 6 — Deterministic Checksum**: Folds all structural counters (`keys`, `leaves`, `internals`, `height`, `lsplits`, `isplits`) and query aggregates (`hits`, `misses`, `probe_sum`, `scan_rows`, `scan_leaves`, `scan_sum`) into a split-u32 FNV-1a 64-bit checksum.

## Input Sizes & Exact Expected Output

| Scale | Total Keys | Bulk / Dynamic | Leaves | Internals | Height | Leaf / Int Splits | Probes (Hits / Misses) | Range Scans (Rows / Leaves) | Expected Checksum |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `1x` (default) | 65,536 | 49,152 / 16,384 | 3,072 | 134 | 3 | 1,536 / 66 | 100,000 (74,965 / 25,035) | 1,000 (151,619 / 8,137) | `b16c4af3bc096cd5` |
| `4x` | 262,144 | 196,608 / 65,536 | 12,288 | 534 | 3 | 6,144 / 266 | 400,000 (300,196 / 99,804) | 4,000 (594,373 / 31,968) | `d0816251e5b4a98f` |

Exact stdout lines:

```text
db_bplus_bulk_load scale=1 keys=65536 bulk=49152 ins=16384 leaves=3072 internals=134 height=3 lsplits=1536 isplits=66 probes=100000 hits=74965 misses=25035 scans=1000 scan_rows=151619 scan_leaves=8137 sum=121556420339069 ok=1 checksum=b16c4af3bc096cd5
db_bplus_bulk_load scale=4 keys=262144 bulk=196608 ins=65536 leaves=12288 internals=534 height=3 lsplits=6144 isplits=266 probes=400000 hits=300196 misses=99804 scans=4000 scan_rows=594373 scan_leaves=31968 sum=480004271658964 ok=1 checksum=d0816251e5b4a98f
```

## Build & Verify

```bash
# Strict C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror db_bplus_bulk_load.c -o db_bplus_c -lm

# Pure Zed (stage2_o3)
zedc fmt --check db_bplus_bulk_load.zed
zedc check db_bplus_bulk_load.zed
zedc emit-obj db_bplus_bulk_load.zed db_bplus_zed.o
gcc -no-pie db_bplus_zed.o rt_shim.o main_shim.o -o db_bplus_zed

# Parity + strict zero-leak verification (1x and 4x)
for s in 1 4; do
  ./db_bplus_c "$s" > c_out.txt
  ./db_bplus_zed "$s" > zed_out.txt
  diff -u c_out.txt zed_out.txt
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./db_bplus_zed "$s" > zed_strict_out.txt
  diff -u c_out.txt zed_strict_out.txt
done
```
