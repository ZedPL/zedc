# libzed Audit: `src/core/`, `src/collections/`, and `src/math/` (`w223_13`)

- **Task ID**: `w223_13_libzed_audit_core_coll_math`
- **Target Repository**: `ZedPL/libzed` @ `6ba4047fbce886a7411fea016eaf037419ffe9a0`
- **Compiler Binary**: `s1_v25` (`zed-stage1 0.9.0 (commit unknown, pure-zed x86_64-linux-elf64)`, SHA-256 `f4f59a856d79918215739ae9d3b6d11b649821f2eb19b015d16f81a93b17e208`)
- **Scope**: 36 `.zed` files (9,178 total lines) across `src/core/`, `src/collections/`, and `src/math/`

## 1. `s1_v25 check` Verification Matrix

All 36 `.zed` files across the three target directories pass `s1_v25 check` with exit code `0` (`36 PASS / 0 FAIL`). Seven `W_UNCALLED_TEST_FN` warnings were emitted across the three test files under `src/core/tests/`; zero errors and zero warnings occurred in any production module.

| Directory | Files Checked | `s1_v25 check` PASS | `s1_v25 check` FAIL | Warnings | `s1_v25 fmt --check` PASS / FAIL |
| :--- | ---: | ---: | ---: | ---: | :---: |
| `src/core/` | 15 | 15 | 0 | 7 (`W_UNCALLED_TEST_FN`) | 12 / 3 |
| `src/collections/` | 12 | 12 | 0 | 0 | 11 / 1 |
| `src/math/` | 9 | 9 | 0 | 0 | 6 / 3 |
| **Total** | **36** | **36** | **0** | **7** | **29 / 7** |

### Per-File `s1_v25 check` Results

#### `src/core/` (15/15 PASS, 0 FAIL)
- `src/core/bench_pmu.zed`: PASS (`rc=0`, functions=413, structs=28, consts=85, blocks=3634, insts=20343; `fmt --check`: FAIL)
- `src/core/brand.zed`: PASS (`rc=0`, functions=37, structs=1, consts=0, blocks=89, insts=245)
- `src/core/ds.zed`: PASS (`rc=0`, functions=113, structs=8, consts=10, blocks=607, insts=3237)
- `src/core/ds/arrays.zed`: PASS (`rc=0`, functions=3, structs=0, consts=0, blocks=26, insts=111)
- `src/core/ds/bitset.zed`: PASS (`rc=0`, functions=13, structs=0, consts=5, blocks=170, insts=866; `fmt --check`: FAIL)
- `src/core/ds/radix.zed`: PASS (`rc=0`, functions=14, structs=0, consts=3, blocks=135, insts=721)
- `src/core/ds/union_find.zed`: PASS (`rc=0`, functions=7, structs=0, consts=0, blocks=55, insts=312)
- `src/core/hash.zed`: PASS (`rc=0`, functions=54, structs=3, consts=24, blocks=544, insts=3915)
- `src/core/hash/blake3.zed`: PASS (`rc=0`, functions=26, structs=0, consts=9, blocks=172, insts=1749)
- `src/core/intern.zed`: PASS (`rc=0`, functions=152, structs=15, consts=15, blocks=950, insts=5207; `fmt --check`: FAIL)
- `src/core/intern/spelling.zed`: PASS (`rc=0`, functions=14, structs=0, consts=5, blocks=196, insts=1061)
- `src/core/parity_driver.zed`: PASS (`rc=0`, functions=215, structs=18, consts=39, blocks=1593, insts=10165; `emit-obj`: PASS, 599,800 B)
- `src/core/tests/core_brand_ds_tests.zed`: PASS (`rc=0`, 3x `W_UNCALLED_TEST_FN`: `test_brand_all_wrappers`, `test_ds_arenas_map_undo`, `test_ds_bitset_uf_radix`)
- `src/core/tests/core_drivers_tests.zed`: PASS (`rc=0`, 2x `W_UNCALLED_TEST_FN`: `test_core_bench_pmu_helpers`, `test_core_parity_driver`)
- `src/core/tests/core_hash_intern_tests.zed`: PASS (`rc=0`, 2x `W_UNCALLED_TEST_FN`: `test_core_hash_and_blake3_full`, `test_core_intern_and_spelling_full`)

#### `src/collections/` (12/12 PASS, 0 FAIL)
- `src/collections/bench_pmu.zed`: PASS (`rc=0`, functions=270, structs=17, consts=94, blocks=2491, insts=13574)
- `src/collections/keyed_graph_backlinks.zed`: PASS (`rc=0`, functions=74, structs=8, consts=15, blocks=545, insts=4050)
- `src/collections/keyed_graph_backlinks_bench.zed`: PASS (`rc=0`, functions=277, structs=18, consts=76, blocks=2583, insts=14755)
- `src/collections/keyed_graph_backlinks_test.zed`: PASS (`rc=0`, functions=86, structs=8, consts=22, blocks=841, insts=5367)
- `src/collections/parity_driver.zed`: PASS (`rc=0`, functions=78, structs=7, consts=34, blocks=496, insts=3545; `emit-obj`: PASS, 181,592 B)
- `src/collections/robin_hood.zed`: PASS (`rc=0`, functions=22, structs=1, consts=13, blocks=178, insts=1328)
- `src/collections/robin_hood_rc1.zed`: PASS (`rc=0`, functions=23, structs=1, consts=13, blocks=149, insts=1204)
- `src/collections/robin_hood_test.zed`: PASS (`rc=0`, functions=32, structs=1, consts=24, blocks=402, insts=2312)
- `src/collections/robin_hood_unique.zed`: PASS (`rc=0`, functions=30, structs=1, consts=14, blocks=203, insts=1642)
- `src/collections/tests/collections_cover_tests.zed`: PASS (`rc=0`, functions=401, structs=26, consts=150, blocks=3597, insts=21767)
- `src/collections/tests/unique_arena_tests.zed`: PASS (`rc=0`, functions=51, structs=7, consts=2, blocks=773, insts=4509)
- `src/collections/unique_arena.zed`: PASS (`rc=0`, functions=40, structs=7, consts=2, blocks=315, insts=2163; `fmt --check`: FAIL)

#### `src/math/` (9/9 PASS, 0 FAIL)
- `src/math/math_audit_test.zed`: PASS (`rc=0`, functions=507, structs=35, consts=73, blocks=4557, insts=24518)
- `src/math/num.zed`: PASS (`rc=0`, functions=83, structs=6, consts=8, blocks=589, insts=3128)
- `src/math/num/number_theory.zed`: PASS (`rc=0`, functions=16, structs=0, consts=5, blocks=168, insts=974; `fmt --check`: FAIL)
- `src/math/num/tensor_ops.zed`: PASS (`rc=0`, functions=5, structs=0, consts=1, blocks=97, insts=429; `fmt --check`: FAIL)
- `src/math/parity_driver.zed`: PASS (`rc=0`, functions=500, structs=35, consts=70, blocks=4430, insts=23932; `emit-obj`: PASS, 965,136 B)
- `src/math/tensor_ad.zed`: PASS (`rc=0`, functions=125, structs=11, consts=23, blocks=932, insts=5265)
- `src/math/tensor_ad/vjp.zed`: PASS (`rc=0`, functions=97, structs=6, consts=12, blocks=795, insts=4192; `fmt --check`: FAIL)
- `src/math/tests/math_edge_branches_tests.zed`: PASS (`rc=0`, functions=501, structs=35, consts=70, blocks=4605, insts=25135)
- `src/math/tests/math_full_coverage_tests.zed`: PASS (`rc=0`, functions=505, structs=35, consts=70, blocks=5101, insts=27280)

---

## 2. Hash-Map Probe Termination & Collections Findings (`src/collections/`)

### [HIGH] C-01: Non-Terminating Insert Probe Loop & `maxCap` Rehash Spin in All Three Robin Hood Maps
- **Locations**:
  - `src/collections/robin_hood.zed:137-174` (`rh_insert_no_grow`), `197-203` (`rh_insert`)
  - `src/collections/robin_hood_rc1.zed:59-63` (`next_pow2`), `133-170` (`rh1_insert_no_grow`), `203-207` (`rh1_insert`)
  - `src/collections/robin_hood_unique.zed:63-70` (`next_pow2`), `166-203` (`insert_no_grow`), `236-240` (`rhu_insert`)
- **Mechanism**:
  1. In `robin_hood.zed:198-200`, `needs_grow` is gated by `m.cap < ROBIN_HOOD_CFG[#rhMaxCap]` (`1073741824`). Once `m.cap == rhMaxCap`, inserts continue past the `0.75` load factor until `m.len == m.cap` (zero `EMPTY_PSL` slots remain). On the next distinct key, `rh_insert_no_grow` (`lines 137-174`) runs `while !done` with no step bound; every Robin Hood displacement resets `cd' = sp + 1`, so the displaced entry circulates forever around the full ring without ever reaching an empty slot.
  2. In `robin_hood_rc1.zed:204-205` and `robin_hood_unique.zed:237-238`, `at_limit` does not check `m.cap < maxCap`. When `m.cap == 1073741824` and load exceeds `0.75`, `rh1_rehash(m, m.cap * 2)` / `rehash_table(m, m.cap * 2)` invokes `next_pow2`, which clamps the capacity back to `maxCap`. Every subsequent new-key insert triggers a full `O(cap)` rehash into the same capacity (`O(N^2)` DoS), and once `len == cap`, `rh1_insert_no_grow` / `insert_no_grow` enters an unbounded infinite loop.
  3. Backward-shift deletion loops (`robin_hood.zed:218-238`, `robin_hood_rc1.zed:214-238`, `robin_hood_unique.zed:267-291`) also omit a `steps < cap` termination guard (safe while `len < cap`, but non-terminating if all slots ever have `psl > 0`).
  4. Lookup loops (`robin_hood.zed:100-116`, `robin_hood_rc1.zed:102-118`, `robin_hood_unique.zed:131-147`) terminate in `<= max_psl + 1 <= cap` steps under valid invariants (`sp < cap`) because `dist` increments strictly by `1` per step until `dist > sp`; adding an explicit `dist < m.cap` guard makes termination invariant-independent.
- **Note**: `rh1_verify_invariants` (`src/collections/robin_hood_rc1.zed:268-295`) omits the Robin Hood monotonicity check (`psl[prev] >= psl[i] - 1`), `rh1_find_slot(m, k) == i` roundtrip check, and `occ < m.cap` check present in `robin_hood.zed:285-315` and `robin_hood_unique.zed:367-397`.
- **Remediation**: Fail closed with `#mapFull` (or refuse insertion) when `m.cap == maxCap` and `(m.len + 1) * 4 > m.cap * 3` for a new key; add an explicit `steps < m.cap` loop bound in all insert, lookup, and backward-shift delete loops.

### [MEDIUM] C-02: Security — Unkeyed Hash Mixer with Trivial $2^{30}$-Way Zero-Collision Family (Hash-Flooding DoS)
- **Locations**:
  - `src/collections/robin_hood.zed:44-53` (`rh_hash`)
  - `src/collections/robin_hood_rc1.zed:40-49` (`rh1_hash`)
  - `src/collections/robin_hood_unique.zed:44-53` (`rhu_hash`)
- **Mechanism**: All three maps use an unseeded public hash mixer folding 64-bit keys into 30 bits via `folded = bitXor(bitXor(lo, hi_mix), top_mix)` where `hi_mix = bitAnd(hi * 2246822519, 1073741823)`. Any attacker who controls integer keys can choose any 30-bit `hi in 0..<2^30`, set `lo = (hi * 2246822519) & 0x3FFFFFFF` and `top = 0`, and emit `key = (hi << 30) | lo`. All $2^{30}$ distinct keys produce `folded == 0` and exact hash `0`, degrading insert/lookup to `O(N)` per op (`O(N^2)` total). (Note: arithmetic inside `rh_hash` itself is overflow-free for signed `i64`, since `folded * goldenPrime < 2^62`.)
- **Remediation**: Support an optional per-map random/domain seed mixed into `lo`/`hi`/`top`, or document that `RobinHood*` maps are non-cryptographic and must not accept untrusted keys without external keying.

### [MEDIUM] C-03: RC / Perceus Uniqueness — Live Parent Struct Across In-Place Array Mutation Loops
- **Locations**:
  - `src/collections/robin_hood_rc1.zed:134-179` (`rh1_insert_no_grow`), `215-247` (`rh1_remove`)
  - `src/collections/robin_hood_unique.zed:167-212` (`insert_no_grow`), `268-300` (`rhu_remove`), `316-332` (`rhu_clear`)
- **Mechanism**: Unlike `src/collections/robin_hood.zed:130-136, 208-213` and `src/core/ds.zed:112-114, 154-156`, which hoist all scalar fields (`cap`, `len`, `mask`) before mutating `keys`/`vals`/`psl` so the input struct `m` dies before the loop, `robin_hood_rc1.zed` and `robin_hood_unique.zed` read `m.mask` inside the loop and `m.cap`, `m.len`, `m.shifts` after the loop. If SROA does not scalar-replace `m`, keeping `m` live across the mutation loop holds a second reference to `m.keys`, `m.vals`, `m.psl` (`RC == 2`), forcing copy-on-write clones instead of `RC == 1` in-place updates.
- **Remediation**: Unpack all scalar fields (`cap = m.cap; len = m.len; mask = m.mask; shifts = m.shifts;`) and arrays (`ks0 = m.keys; ...`) before the loop so `m` is dead at loop entry.

### [MEDIUM] C-04: `KeyedGraph` Silent Corrupt `NodeView` on OOB, Loop Non-Termination Fallback, and `cap * 2` Overflow
- **Locations**:
  - `src/collections/keyed_graph_backlinks.zed:378-387` (`nv_backlink`, `nv_neighbor`)
  - `src/collections/keyed_graph_backlinks.zed:334-347` (`kg_remove_node`)
  - `src/collections/keyed_graph_backlinks.zed:143-152` (`kg_with_capacity`)
- **Mechanism**:
  1. Passing an out-of-bounds `bl_idx` or `out_idx` to `nv_backlink` (`line 378`) or `nv_neighbor` (`line 384`) falls back to `EMPTY_BL`/`EMPTY_OUT` (`slot == -1`) and silently returns a corrupt `NodeView(slot: -1, key: 0)` rather than failing closed (`#outOfBounds`). Calling `nv_bfs` (`lines 409-439`) on this view enqueues `-1` and emits a fabricated `0` key.
  2. In `kg_remove_node` (`lines 338, 346`), `remove_edge_slots(...) else #outOfBounds -> @sentinel cur` leaves `out_edges.len` / `backlinks.len` unchanged if an invariant is ever violated, causing an infinite `while` loop.
  3. In `kg_with_capacity` (`line 147`), `rh_with_capacity(cap * 2)` overflows signed `i64` for `cap > 4611686018427387903`.
- **Remediation**: Return `NodeView | #outOfBounds` (or require refined index bounds) on `nv_backlink`/`nv_neighbor`; add a bounded fuel counter in `kg_remove_node`; clamp `cap` before `cap * 2`.

### [LOW] C-05: Unbounded Stale Edge Retention in `CyclicGraph.adj` Under Node Churn
- **Location**: `src/collections/unique_arena.zed:312-318` (`cg_remove_node`)
- **Mechanism**: Removing a vertex clears only its own outgoing adjacency row (`set_adj(g.adj, id.idx, [])`), leaving stale `ArenaId` targets in all incoming neighbors' adjacency rows. While `tarjan_explore` (`line 374`) safely ignores stale targets via `arena_is_live`, repeated add/remove churn causes unbounded memory retention in `g.adj`.

---

## 3. Core Data Structures, Hashing, and Interning Findings (`src/core/`)

### [HIGH] CR-01: Signed Overflow & Silent Unsorted Return in LSD Radix Sort
- **Locations**:
  - `src/core/ds/radix.zed:148-156` (`radix_sort_pairs_impl`)
  - `src/core/ds/radix.zed:178-186` (`radix_sort_keys_impl`)
- **Mechanism**: Both functions shift signed keys to non-negative values via `offset = if bounds[0] < 0 { 0 - bounds[0] } else { 0 };` and `span = bounds[1] + offset;`. Under 64-bit signed `s1_v25` `i64` lowering:
  1. `bounds[0] == -9223372036854775808` (`INT64_MIN`) overflows `0 - bounds[0]`.
  2. Any input where `max_key - min_key > INT64_MAX` (e.g., `[-10^18, 9*10^18]`) wraps `span` negative; the radix loop condition `while rem > 0;` (`lines 156, 185`) immediately exits after 0 passes, silently returning an **unsorted** array.
- **Remediation**: Flip the sign bit (`bitXor(k, INT64_MIN)`) for fixed-width 64-bit signed keys (requiring zero offset subtraction and zero span overflow), or run a fixed 8-pass unsigned-byte sort when `span` exceeds `i64` range.

### [MEDIUM] CR-02: Security / Taint — Unbounded Memory Amplification in `DenseIntMap` and `BitSet`
- **Locations**:
  - `src/core/ds.zed:111-125, 128-140` (`dense_ensure`, `dense_map_set`), `175-179` (`bitset_new`)
  - `src/core/ds/bitset.zed:44-50, 53-64` (`bs_grow_words`, `bs_words_set`)
- **Mechanism**: Passing an attacker-controlled or tainted large integer `key` to `dense_map_set` or `idx` to `bitset_set` directly drives an `O(key)` / `O(idx / 60)` allocation loop with no capacity cap, enabling trivial OOM DoS. Additionally, `bitset_new` (`ds.zed:177`) computes `(bits + 59) div 60` without guarding against `bits > INT64_MAX - 59`.
- **Remediation**: Document that `DenseIntMap` and `BitSet` require trusted dense indices (never tainted external keys), or add an explicit maximum capacity guard.

### [MEDIUM] CR-03: `src/core/hash.zed` — `prng_range` Modulo Bias & Signed Wrap, `prng_split(-1)` Collision, and `hasher_write_int(INT64_MIN)` Collision
- **Locations**:
  - `src/core/hash.zed:351, 356-359` (`prng_next`, `prng_range`)
  - `src/core/hash.zed:362-377` (`prng_split`)
  - `src/core/hash.zed:182-203` (`hasher_write_int`), `206-210` (`hasher_write_list_len`)
- **Mechanism**:
  1. `prng_range` (`line 358`) computes `step[1] mod bound`, which introduces modulo bias when `bound` does not divide `2^64`. Under 64-bit signed `s1_v25` `i64`, `bitOr(shl(x3[0], 32), x3[1])` (`line 351`) is negative whenever bit 63 is set, risking negative results if `mod` is truncating remainder rather than Euclidean modulo.
  2. `prng_split` (`line 363`) sets `sid = stream_id + 1`. When `stream_id == -1`, `sid == 0`, so `gamma_prod == 0` (`line 374`) and `prng_split(p, -1)` degenerates to `prng_next(p)`'s output, colliding with the parent stream.
  3. `hasher_write_int` (`line 186`) computes `mag = abs(v)`. Under 64-bit signed `i64`, `abs(INT64_MIN)` remains negative, so both `while cur > 0` loops (`lines 190, 198`) execute 0 times and `INT64_MIN` hashes with `sign_b = 1, mag_len = 0` (colliding with any negative-zero framing).
  4. `hasher_write_list_len` (`line 206`) accepts negative `n` and silently wraps it mod `2^64` via `push_u64_le`.
- **Positive Security Note**: `digest_eq` (`src/core/hash.zed:76-88`) performs constant-time 8-word XOR-OR comparison with no early exit, and `src/core/hash/blake3.zed` implements the full 7-round BLAKE3 compression and Merkle-tree collapse (`> 1024` B) with canonical test vectors (`hash.zed:380-383`).

### [LOW] CR-04: Incomplete Recall for `max_dist >= 2` and Unkeyed Rolling Hash in `SpellingIndex`
- **Locations**: `src/core/intern.zed:215-230, 303-342` (`spelling_insert`, `spelling_suggest`); `src/core/intern/spelling.zed:13-16`
- **Mechanism**: `spelling_insert` indexes only 0-delete and 1-delete neighborhoods, and `spelling_suggest` probes only 0-delete and 1-delete hashes of `query_bytes`. This guarantees 100% recall for `max_dist <= 1`, but silently misses 2-insertion and 2-deletion candidates when `max_dist >= 2`. Additionally, `SPELLING_HASH_BASE = 1315423911` (mod `2^61 - 1`) is a fixed public constant, permitting adversarial bucket collisions under untrusted dictionary/query input.

### [LOW] CR-05: Destructive `@sentinel []` Fallback Contradicting Docstrings
- **Locations**: `src/core/ds/radix.zed:21-22` (`rx_set`), `src/core/ds/union_find.zed:10-11` (`uf_set`), `src/core/intern/spelling.zed:60-61` (`sp_set`), `src/core/ds/bitset.zed:62` (`bs_words_set`)
- **Mechanism**: These helpers return `@sentinel []` on `#outOfBounds` (intentionally avoiding aliasing `xs` to preserve `RC == 1`), but their docstrings state "returning `xs` unchanged otherwise". If ever reached, `@sentinel []` wipes the backing array. Update docstrings to state the unreachable `RC == 1` sentinel contract accurately.

---

## 4. Exact Numeric Edge Cases & Autograd Findings (`src/math/`)

### [HIGH] M-01: `int_to_f64_impl` Infinite Recursion on `INT64_MIN` Under 64-Bit `s1_v25` `i64`
- **Location**: `src/math/num/number_theory.zed:166-182` (`int_to_f64_impl`)
- **Mechanism**: Line 166 handles negative inputs via `else if n < 0 { -int_to_f64_impl(-n) }`. Under unbounded BigInt semantics, `int_to_f64_impl` is exact IEEE 754 round-to-nearest-even (including `2^1024 - 2^970 - 1 -> DBL_MAX` and `2^1024 - 2^970 -> +Inf`, with `pow2_f64(971)` staying finite because `base' = 2^1024` occurs only on the terminating iteration). However, under 64-bit signed `s1_v25` `i64`, `-(-9223372036854775808)` wraps back to `-9223372036854775808 < 0`, triggering **infinite recursion and stack overflow**.
- **Remediation**: Guard `n == -9223372036854775808` explicitly (returning `-9223372036854775808.0`, exact `-2^63`) or compute on `abs` with explicit `INT64_MIN` handling.

### [HIGH] M-02: Unbounded-`int` Assumptions Silently Overflowing Under 64-Bit `s1_v25` `i64` Across `number_theory.zed` & `num.zed`
- **Locations**:
  - `src/math/num/number_theory.zed:45-54` (`egcd_raw`): `INT64_MIN div -1` and `-st.old_r` on `egcd(INT64_MIN, 0)`.
  - `src/math/num/number_theory.zed:78-84` (`crt_raw`): `r2 - r1`, `diff div g * e[1]`, `m1 * m2_red`, `r1 + m1 * k` overflow `i64` for moduli `> 2^31.5`.
  - `src/math/num/number_theory.zed:102, 104` (`pow_mod_impl`): `acc * b` and `b * b` overflow `i64` whenever `modulus > 3037000499` (`floor(sqrt(INT64_MAX))`).
  - `src/math/num/number_theory.zed:115-116` (`rat_reduce_raw`) and `src/math/num.zed:79, 82, 92-93, 104, 107, 110, 114`: `-INT64_MIN`, `abs(INT64_MIN)`, and cross-multiplications `a.num * b.den` overflow `i64`.
  - `src/math/num/number_theory.zed:197` (`revolve_max_steps_impl`): `acc * (n - k + i)` overflows `i64` at moderate sizes (e.g., `snaps = 34, reps = 34`, where `C(68, 34) > 2^63`).
  - `src/math/num.zed:348` (`quant_packed_bytes`): `elems * bits + 7` overflows `i64` for large `elems` or `#fixed(m, n)`.
- **Context**: `src/math/num/tensor_ops.zed:8-44` explicitly saturates at `9223372036854775807` (`#i64Max`) to prevent 64-bit `i64` wraparound in `s1_v25`, confirming that `s1_v25` lowers `int` to 64-bit `i64` without automatic BigInt promotion. The functions above lack equivalent guards or limb-based modular multiplication (`mul_mod`).

### [MEDIUM] M-03: IEEE 754 `f64` Edge Cases in `f64_total_cmp` and `f64_approx_eq`
- **Locations**: `src/math/num.zed:268-274` (`f64_total_cmp`), `278-282` (`f64_approx_eq`)
- **Mechanism**:
  1. `f64_total_cmp` documents IEEE 754 `totalOrder`, but collapses all NaNs (including `-NaN`) as `#eq` above `+Inf`. True IEEE 754-2019 §5.10 `totalOrder` places `-NaN < -Inf` and orders distinct NaN payloads. (`-0.0 < +0.0` via `1.0 / a` is exact.)
  2. `f64_approx_eq` checks `!f64_is_nan(eps) && eps >= 0.0` but does not reject `eps == +Inf`, so `f64_approx_eq(+Inf, -Inf, +Inf)` and `f64_approx_eq(0.0, 1e308, +Inf)` both return `true`.
- **Remediation**: Add `&& !f64_is_inf(eps)` in `f64_approx_eq`, and clarify `f64_total_cmp` documentation as "NaN-last canonical total order" (or inspect IEEE 754 bit patterns if full §5.10 parity is required).

### [MEDIUM] M-04: Autograd VJP Kink-Cancellation Bypass, Unvalidated Tape Builders, `RC` Pattern, and Layout/Swizzle Edge Cases
- **Locations**:
  - `src/math/tensor_ad/vjp.zed:167, 209-216` (`ad_vjp_step_node`)
  - `src/math/tensor_ad.zed:163-173` (`ad_tape_push`), `185-234` (`ad_tape_add`..`ad_tape_abs`)
  - `src/math/tensor_ad.zed:45-50` (`swizzle_eval_o1`)
  - `src/math/tensor_ad/vjp.zed:106-108` (`layout_coalesce_raw`)
- **Mechanism**:
  1. **VJP kink bypass**: `if g == 0.0 { (adj, false) }` (`vjp.zed:167`) short-circuits before checking `op == 7` (`Abs`). If two live paths through `Abs(0.0)` cancel to `g == 0.0` (e.g., `f(x) = |x| - |x|` at `x = 0.0`), the kink check is silently bypassed even though `Abs(0.0)` is reachable from `out_id`.
  2. **Unvalidated forward tape builders**: `ad_tape_add`/`sub`/`mul`/`scale`/`square`/`abs` (`tensor_ad.zed:185-234`) do not validate parent indices `a`/`b`, silently fabricating `0.0` primal values via `tad_get_f` until `ad_tape_vjp_reverse` rejects the tape.
  3. **Perceus RC**: `ad_tape_push` (`tensor_ad.zed:163-173`) reads `t.ops.push(...)`, `t.arg_a.push(...)`, etc. without unpacking `t`'s fields first, risking `RC == 2` COW clones if `AdTape` is not scalar-replaced.
  4. **`swizzle_eval_o1`**: Line 47 uses `a = abs(addr)`, silently folding negative inputs onto positive ones (breaking bijectivity, unlike `swizzle_eval` which returns `#invalidSwizzle`) and overflowing on `INT64_MIN` under `i64`.
  5. **`layout_coalesce_raw`**: Lines 106-108 multiply `cur_sh * cur_st` and `prev_sh * cur_sh` without `i64Max` overflow guards (inconsistent with `tensor_ops.zed`).

### [LOW] M-05: Non-Canonical Empty Interval from `iv_meet`
- **Location**: `src/math/num.zed:194-196` (`iv_meet`)
- **Mechanism**: Disjoint intervals return `IntInterval(lo: bound_max(a.lo, b.lo), hi: bound_min(a.hi, b.hi))` (e.g., `[5, 2]`) rather than normalizing to `iv_empty()` (`[1, 0]`). While `iv_is_empty` handles both correctly, structural equality `==` returns `false` between disjoint meet results and `iv_empty()`.

---

## 5. Summary of Findings by Severity

| Severity | Count | Finding IDs |
| :--- | ---: | :--- |
| **HIGH** | 4 | `C-01`, `CR-01`, `M-01`, `M-02` |
| **MEDIUM** | 7 | `C-02`, `C-03`, `C-04`, `CR-02`, `CR-03`, `M-03`, `M-04` |
| **LOW** | 4 | `C-05`, `CR-04`, `CR-05`, `M-05` |
| **Total** | **15** | All verified with exact file+line numbers; `0` `s1_v25 check` failures |
