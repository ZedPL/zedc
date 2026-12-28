# Wave 223 Shard 14: `libzed` Audit (`meta`, `compiler_ext`, `backlink`, `cache_abi`, `cluster`, `integration_tests`)

- **Audited repo**: `ZedPL/libzed` @ `6ba4047fbce886a7411fea016eaf037419ffe9a0`
- **Checker**: `s1_v25` (`zed-stage1 0.9.0`, `x86_64-linux-elf64`, SHA-256 `f4f59a856d79918215739ae9d3b6d11b649821f2eb19b015d16f81a93b17e208`, `ZED_S1_VERIFY_LIVE_ZERO` unset)
- **Scope**: 6 directories, 63 `.zed` files (`src/meta/`, `src/compiler_ext/`, `src/backlink/`, `src/cache_abi/`, `src/cluster/`, `src/integration_tests/`)

## 1. `s1_v25 check` & Hygiene Summary

| Directory | `.zed` Files | `s1_v25 check` PASS | `s1_v25 check` FAIL | `W_UNCALLED_TEST_FN` Warnings | `s1_v25 fmt --check` Drift | `LOC > 500` | `Cols > 110` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/meta/` | 13 | 13 | 0 | 9 (5 files) | 3 | 0 | 0 |
| `src/compiler_ext/` | 7 | 7 | 0 | 0 | 1 | 0 | 0 |
| `src/backlink/` | 12 | 12 | 0 | 5 (1 file) | 2 | 0 | 0 |
| `src/cache_abi/` | 7 | 7 | 0 | 4 (1 file) | 0 | 0 | 0 |
| `src/cluster/` | 9 | 9 | 0 | 0 | 5 | 0 | 0 |
| `src/integration_tests/` | 15 | 15 | 0 | 0 | 2 | 0 | 0 |
| **Total** | **63** | **63** | **0** | **18 (7 files)** | **13** | **0** | **0** |

All 63 `.zed` files pass `s1_v25 check` with exit code `0`, declare `PortCaps = []`, contain zero `float` type annotations, and stay within `<= 500` LOC and `<= 110` columns.

### `s1_v25 check` Warnings (`W_UNCALLED_TEST_FN`, 18 total)

- `src/meta/tests/analyzer_api_tests.zed`: `test_analyzer_api_sort_and_validate_edits`, `test_analyzer_api_report_and_fuel_runner` (2)
- `src/meta/tests/cert_check_tests.zed`: `test_cert_check_farkas_interval_relsim`, `test_cert_check_lrat_exhaustive` (2)
- `src/meta/tests/ffi_scope_tests.zed`: `test_ffi_scope_exhaustive` (1)
- `src/meta/tests/ir_view_sample_tests.zed`: `test_ir_view_exhaustive`, `test_sample_analyzers_exhaustive` (2)
- `src/meta/tests/meta_drivers_tests.zed`: `test_meta_bench_pmu_helpers`, `test_meta_parity_driver_main` (2)
- `src/backlink/tests/backlink_cov_tests.zed`: `test_slot_index_all_branches`, `test_bimap_view_all_edge_branches`, `test_dag_check_and_keyed_graph_branches`, `test_preimage_node_view_and_arena_branches`, `test_backlink_bench_and_parity_drivers` (5)
- `src/cache_abi/tests/cache_abi_cov_tests.zed`: `test_handle_table_all_branches`, `test_lru_cache_chain_and_edge_branches`, `test_zedi_cutoff_edge_branches`, `test_cache_abi_bench_and_parity_drivers` (4)

### `s1_v25 fmt --check` Drift (13 files)

`src/meta/analyzer_api.zed`, `src/meta/cert_check.zed`, `src/meta/ffi_scope.zed`, `src/compiler_ext/spec_budget.zed`, `src/backlink/dag_check.zed`, `src/backlink/preimage.zed`, `src/cluster/calm.zed`, `src/cluster/faults.zed`, `src/cluster/frontier.zed`, `src/cluster/hash_sync.zed`, `src/cluster/partition.zed`, `src/integration_tests/ds_pipeline_test.zed`, `src/integration_tests/systems_verify_test.zed`.

## 2. Concrete Security & Taint Findings

### SEC-01 (High): Stripped ELF64 Section-Header Bypass in `audit_elf64`
- **Location**: `src/compiler_ext/ctor_ban.zed:328-340`
- **Detail**: `audit_elf64` returns `BinaryAuditReport(status: #ok, sections_scanned: 0, waived_hits: 0)` whenever `shnum == 0 && shoff == 0` (lines 338-339) and never inspects ELF64 Program Headers (`PT_DYNAMIC`). A stripped ELF64 shared library or executable with no section header table still executes `DT_INIT`, `DT_INIT_ARRAY`, and `DT_PREINIT_ARRAY` via `PT_DYNAMIC`, completely bypassing the constructor ban. Additionally, `audit_macho64` (`src/compiler_ext/ctor_ban.zed:371-380`) checks `S_MOD_INIT_FUNC_POINTERS` (`0x09`) / `S_MOD_TERM_FUNC_POINTERS` (`0x0A`) but omits `S_INIT_FUNC_OFFSETS` (`0x16`, arm64e/dyld4 chained init offsets) and universal/fat Mach-O headers (`0xCAFEBABE`/`0xBEBAFECA`).
- **Remediation**: Parse `e_phoff`/`e_phnum`/`e_phentsize` and scan `PT_DYNAMIC` unconditionally in `audit_elf64` (failing closed on `shnum == 0` if `PT_DYNAMIC` is missing/truncated); add `S_INIT_FUNC_OFFSETS` (`0x16`) and fat-binary slice iteration to `audit_macho64`.

### SEC-02 (High): Unchecked 64-Bit Integer Overflow in Untrusted Rung-8 Proof Checkers (`verify_farkas`, `verify_interval`) & Unbounded `lrat_max_var` Allocation
- **Location**: `src/meta/cert_check.zed:141-142`, `src/meta/cert_check.zed:154-155`, `src/meta/cert_check.zed:333`
- **Detail**:
  1. `verify_farkas` computes `sum_coeff + r.mult * r.var_coeff` and `sum_rhs + r.mult * r.rhs` (lines 141-142) without overflow checks. An untrusted third-party analyzer can choose large `mult`/`var_coeff`/`rhs` values that wrap modulo `2^64` to `sum_coeff == 0` and `sum_rhs < 0`, forging a `#certValid` infeasibility proof for a satisfiable system.
  2. `verify_interval` computes `iv.scale * iv.input_lo + iv.offset` and `iv.scale * iv.input_hi + iv.offset` (lines 154-155) without overflow checks, allowing forged `#intervalBound` certificates via wraparound.
  3. `verify_lrat` allocates `fill_ints_raw(max_var + 1, ...)` (line 333) directly from untrusted `cert.lrat_max_var` with no upper cap, enabling memory-exhaustion DoS with a single-clause certificate.
- **Remediation**: Use checked multiply/add (or cap operands to `<= 2^30` / checked `i64` bounds) in `verify_farkas` and `verify_interval`, and enforce a strict upper bound on `lrat_max_var` (e.g., `<= total_lits` or a fixed constant cap) before allocating `assign`.

### SEC-03 (High): Non-Cryptographic 62-Bit FNV-1a Digest Used for ZIR Payload Integrity (`hash_sync`) and Build Cache Tamper Detection (`lru_cache`, `zedi_cutoff`)
- **Location**: `src/cluster/hash_sync.zed:32-45,168-169`, `src/cache_abi/lru_cache.zed:72-96,270,321`, `src/cache_abi/zedi_cutoff.zed:47-52`
- **Detail**:
  1. `compute_unit_digest` (`src/cluster/hash_sync.zed:32-45`) uses a 62-bit FNV-1a hash (`#posMask = 2^62 - 1`) to authenticate Phase-2 shipped ZIR payloads (`phase2_verify_and_install` at line 169). Because the FNV prime is odd (invertible mod `2^62`), a single trailing word can be solved algebraically in `O(1)` to forge any `expected_digest`, defeating `#digestMismatch` tamper protection.
  2. `digest256_bytes` (`src/cache_abi/lru_cache.zed:78-96`) is a custom 4-lane FNV-1a + shift-xor mixer rather than a cryptographic hash (such as `src.core.hash` BLAKE3), weakening content-addressed build cache integrity (`lru_put`/`lru_get`) and `.zedi` interface-hash cutoff security (`zedi_cutoff.zed:51`).
- **Remediation**: Replace both `compute_unit_digest` and `digest256_bytes` with domain-separated BLAKE3-256 (`src.core.hash`) for integrity verification.

### SEC-04 (Medium): Non-Transitive 1-Hop `@cryptosafe` Taint Audit & Incomplete Sink Coverage
- **Location**: `src/meta/sample_analyzers.zed:21-31,41-42`
- **Detail**: `node_uses_secret` (lines 21-31) only inspects direct `node.inputs[i]` `EdgeFactView.taint` tags without propagating `#taintSecret` transitively across intermediate ZIR operations (`#zirAdd`, `#zirSub`, `#zirMul`, `#zirCmp`). Any derived value whose node lacks a pre-populated `#taintSecret` fact silently bypasses `cryptosafe_taint_pass`. Additionally, line 41 only checks `node.is_branch_cond || node.is_mem_index`, omitting variable-time division/modulo and indirect call sinks.
- **Remediation**: Compute a fixed-point forward taint closure over `graph.nodes` from all `#taintSecret` roots before checking sinks, and extend sink classification to variable-time div/mod and indirect calls.

### SEC-05 (Medium): Unframed Separator Collision in BLAKE3 Cache Key (`analyzer_cache_key`)
- **Location**: `src/meta/analyzer_api.zed:258-264`
- **Detail**: `analyzer_cache_key` hashes `analyzer_hash || ":" || unit_interface_hash` (`#cacheKeySepByte = 58`) without length prefixes. Any input containing `:` allows boundary ambiguity (`("a:b", "c")` collides with `("a", "b:c")`), enabling cross-analyzer cache-key collisions.
- **Remediation**: Length-prefix both `analyzer_hash.byte_len` and `unit_interface_hash.byte_len` (8-byte LE) before hashing.

### SEC-06 (Medium): Overlapping Edge-Slice Amplification DoS & Unvalidated `parent`/`depth` in `arena_import`
- **Location**: `src/backlink/arena_export.zed:328-364`, `src/backlink/keyed_graph.zed:430-473`
- **Detail**:
  1. `arena_import` validates each node's `[o_off, o_off + o_len * 12)` against `[out_off, bl_off)` (line 341) and `[b_off, b_off + b_len * 12)` against `[bl_off, buf.len)` (line 345) independently, without enforcing monotonic cursor progression or slice disjointness. A crafted C-FFI buffer with `V` nodes all pointing to the same `E`-edge slice triggers `O(V * E)` allocations and CPU work before `graph_verify_invariants` rejects `out_seen != edge_count`.
  2. `parent` and `depth` (lines 332-333) are deserialized from untrusted bytes without validation in `graph_verify_invariants` (`keyed_graph.zed:430-473`), allowing dead/out-of-bounds `parent` links or cycles in `is_tree_ancestor` (capped only by `#maxAncestorHops = 65536`).
  3. Note also a minor magic doc/constant mismatch at `arena_export.zed:31-32`: the doc comment states `0x5A424C31` (`ZBL1` = `1514294321`), while `#magic` is `1514294347` (`0x5A424C4B`, `ZBLK`).
- **Remediation**: Track running `cur_out_off`/`cur_bl_off` cursors in `arena_import` to enforce disjoint sequential slices in `O(V + E)`, and validate `parent` liveness/acyclicity in `graph_verify_invariants`.

### SEC-07 (Medium): Cross-Function Digest Collision in `spec_budget_request` & Test-Only Corruption Hook Exported in Production
- **Location**: `src/compiler_ext/spec_budget.zed:215-216`, `src/cache_abi/lru_cache.zed:348-354`, `src/cache_abi/handle_table.zed:163-168`
- **Detail**:
  1. `spec_budget_request` (`spec_budget.zed:215-216`) deduplicates solely on `req.sig_digest` without keying on `req.fn_id`; two distinct functions sharing a `sig_digest` falsely return `#deduplicated`.
  2. `lru_corrupt_payload` (`lru_cache.zed:348-354`) is publicly exported in a production module, allowing callers to bypass `lru_put` digest verification and desynchronize `byte_len`/`used_bytes`. (`handle_table_seed_gen` at `handle_table.zed:163-168` is likewise a test-only helper exported publicly, though it guards `if s.live { t }`.)
- **Remediation**: Mix `req.fn_id` into the dedup key/entry comparison in `spec_budget.zed`; gate or move `lru_corrupt_payload` and `handle_table_seed_gen` into test modules.

### SEC-08 (Low): `sg_resolve` Distance Cap at `99` & Range-Partition Multiplication Overflow
- **Location**: `src/meta/ffi_scope.zed:59,201-202,216`, `src/cluster/partition.zed:35-38,82-86`
- **Detail**:
  1. `sg_resolve` initializes `best_dist` to `FFI_SCOPE_CFG[#scopeRankInf]` (`99`), causing valid scope paths of length `>= 99` to fail `dist < best_dist` and silently return `#notFound`.
  2. `route_key` (`partition.zed:37`) and `partition_deltas` (`partition.zed:85`) compute `(key - min_key) * workers / span` without overflow checks; for large key spans this can wrap negative and silently drop deltas via `set_shard`'s `#outOfBounds` sentinel fallback.
- **Remediation**: Initialize `best_dist` to `g.nodes.len + 1` in `sg_resolve`, and use overflow-safe scaling + explicit bounds checks in `partition.zed`.

## 3. Concrete Perceus RC=2 & CoW Aliasing Findings

Under Perceus reference counting, referencing a collection `xs` inside the `else #outOfBounds -> @sentinel xs` fallback of `xs.set(...)` — or mutating a struct field via `s with { arr = s.arr.set(...) }` while `s` remains live — pins `RC >= 2`, defeating in-place mutation and forcing `O(n)` array clones on every update.

### RC-01 (High): `RC=2` `.set(...) else #outOfBounds -> @sentinel xs` Fallbacks (13 sites across 12 files)

| File & Line | Expression / Helper | Impact |
| --- | --- | --- |
| `src/meta/cert_check.zed:246` | `assign.set(v, want) else #outOfBounds -> @sentinel assign` | Clones `assign` (`max_var + 1`) per RUP assignment -> `O(|C| * max_var)` |
| `src/meta/cert_check.zed:257` | `a.set(v, LRAT_ASSIGN[#unset]) else #outOfBounds -> @sentinel a` | Clones `assign` per trail undo step -> `O(|C| * max_var)` |
| `src/meta/ffi_scope.zed:209-210` | `best_seen.set(cur.scope_id, cur.max_rank) else #outOfBounds -> @sentinel best_seen` | Clones `best_seen` per BFS visit -> `O(|V|^2)` |
| `src/compiler_ext/labeled_uf.zed:30` | `local set_i(...) = xs.set(idx, val) else #outOfBounds -> @sentinel xs` | Defeats claimed `RC=1` union/path-compression (lines 108-109, 140-147) |
| `src/compiler_ext/spec_budget.zed:71` | `local set_i(...) = xs.set(idx, val) else #outOfBounds -> @sentinel xs` | Defeats claimed `RC=1` in `rehash_digests` (160-161) & `admit_request` (180, 192) |
| `src/compiler_ext/bench_pmu.zed:53` | `local set_b(...) = xs.set(idx, v) else #outOfBounds -> @sentinel xs` | Benchmark helper clones buffer per write |
| `src/compiler_ext/parity_driver.zed:43` | `local set_b(...) = xs.set(idx, v) else #outOfBounds -> @sentinel xs` | Parity driver clones buffer per write |
| `src/backlink/keyed_graph.zed:78` | `nodes.set(k, node) else #outOfBounds -> @sentinel nodes` | Defeats explicit `rc == 1` unpack in `set_node` (lines 70-79) on every graph mutation |
| `src/backlink/tests/backlink_cov_tests.zed:241` | `g.nodes.set(...) else #outOfBounds -> @sentinel g.nodes` | Test helper `RC=2` fallback |
| `src/cache_abi/zedi_cutoff.zed:69` | `a_rel.set(dep, cur.push(i)) else #outOfBounds -> @sentinel a_rel` | Defeats `a.set(dep, [])` RC-drop on line 68 |
| `src/cluster/calm.zed:57` | `local set_int(...) = xs.set(idx, val) else #outOfBounds -> @sentinel xs` | Clones `first_out`/`indeg`/`strata` per edge -> `O(V * (V + E))` |
| `src/cluster/hash_sync.zed:61` | `local set_bucket(...) = bs.set(idx, val) else #outOfBounds -> @sentinel bs` | Clones bucket table on every `buckets_insert` / `cache_grow` |
| `src/cluster/partition.zed:47-48` | `local set_shard(...) = shards.set(wid, val) else #outOfBounds -> @sentinel shards` | Defeats claimed `rc == 1` take-and-replace in `push_shard_delta` (lines 55-56) |

*(Note: `src/compiler_ext/spec_budget.zed:267` also uses `stack.pop() else #empty -> @sentinel (([], 0))` directly after `if stack.len == 0` on line 264; `stack` is not referenced in the fallback so it does not pin `RC=2`, though it is a redundant sentinel swallower.)*

**Remediation**: Replace `xs.set(i, v) else #outOfBounds -> @sentinel xs` with hoisted bounds guards (`if i >= 0 && i < xs.len { xs.set(i, v) } else { xs }`), matching the clean pattern already used in `src/backlink/slot_index.zed:84`.

### RC-02 (Medium): Struct-Update Aliasing Pinning `RC=2` During Field Array `.set(...)`
- **Locations**:
  - `src/backlink/keyed_graph.zed:111-124` (`graph_insert_node` reads `g.live_count`/`g.version` after `slot_alloc(g.live, g.free_list)` and `g.nodes.push`/`set_node(g, ...)`)
  - `src/backlink/bimap_view.zed:151-160,195-199,219-223` (`bm with { fwd_state = slot_set_int(bm.fwd_state, ...), ... }`)
  - `src/cache_abi/handle_table.zed:85-90,118,145-150` (`t with { slots = t.slots.set(...), ... }` while `t` stays live for sibling fields)
  - `src/cache_abi/lru_cache.zed:177-265,277-280,300-305` (`c with { slots = set_slot(c.slots, ...), buckets = ... }`)
  - `src/cluster/hash_sync.zed:173-182` (`buckets_insert(c0.buckets, ...)` while `c0` remains live for `c0.cap`, `c0.count`, `c0.verified_units`, `c0.bytes_received`)
- **Remediation**: Destructure/bind all scalar and array fields into local variables before mutating any array field, then reconstruct the struct from the locals (as intended in `keyed_graph.zed:70-79` once line 78 is fixed).
