# v0.9.1 Pre-Release Audit: `libzed::db` (`src/db/`) — SQL/Query Taint Sinks, `mustConsume` Transaction Handles, Perceus RC, and `s1_v25 check` Cleanliness

- **Task ID:** `w223_04_libzed_audit_db_sql_taint`
- **Target Scope:** `ZedPL/libzed` `src/db/` (distinct from `src/zedqlite/`)
- **Audited `libzed` Commit:** `6ba4047fbce886a7411fea016eaf037419ffe9a0`
- **Compiler Binary:** `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **Audit Scope Boundary:** `src/db/` contains 4 `.zed` files (1,026 LOC total) and `src/db/README.md` (175 LOC). All SQL lexing, parsing, planning, VDBE execution, linear `ZedqliteTxn` handles, and `ZedqliteMapStore` live separately in `src/zedqlite/`.

---

## 1. Executive Summary

| Audit Dimension | Status | Exact Counts / Summary |
|---|---|---|
| `s1_v25 check` (default) | **PASS (with warnings)** | **4 / 4 PASS** (`0` errors; `2` `W_UNCALLED_TEST_FN` warnings in `src/db/tests/db_mvcc_lsm_tests.zed`) |
| `s1_v25 check --deny-warnings` | **3 / 4 PASS, 1 / 4 FAIL** | `mvcc_bptree.zed`, `lsm_wal.zed`, `db_negative_controls_tests.zed` pass; `db_mvcc_lsm_tests.zed` fails on `W_UNCALLED_TEST_FN` |
| `s1_v25 emit-obj` (x86_64 ELF64) | **4 / 4 PASS** | All 4 `.zed` files emit relocatable `.o` objects cleanly (`0` errors) |
| `s1_v25 test` (pure evaluator) | **0 / 2 PASS, 2 / 2 FAIL** | Evaluator limitations (`EMPTY_LEAF` const lookup, unsupported expr kind) and legacy `test { fn() -> true }` syntax |
| SQL / Query-String Taint Sinks | **CLEAN (0 sinks)** | Pure integer-keyed KV storage (`int -> int`), `0` `Utf8String` parameters, `0` SQL parsers, `0` `++`/`"${...}"` sites, `PortCaps = []` |
| `mustConsume` / `onAbort` Handles | **0 handles (Design Gap)** | Value-threaded pure structs only (`MvccDb`, `LsmEngine`); no linear `MvccTxn`/`LsmTxn` handle; `mvcc_commit_batch` has a no-op `tx_id` bug |
| Security / Integrity / RC Findings | **7 concrete findings** | 2 Medium (WAL LCG checksum aliasing/forgery; B+-Tree delete underflow/bloat), 2 Low-Medium (unbounded WAL growth; `mustConsume` absence + `mvcc_commit_batch` `tx_id` bug), 3 Low (`i64::MAX` sentinel overflow, Perceus CoW amplification, `W_UNCALLED_TEST_FN` + evaluator drift) |

---

## 2. Exact `s1_v25` Compiler & Hygiene Matrix

All checks were executed from the `libzed` repository root with `ZED_S1_VERIFY_LIVE_ZERO` unset.

| File (`libzed`) | LOC | Max Col | `s1_v25 check` | `s1_v25 check --deny-warnings` | `s1_v25 emit-obj` | Functions / Structs / Consts / Blocks / Insts |
|---|---:|---:|---|---|---|---|
| `src/db/mvcc_bptree.zed` | 336 | 109 | **PASS** (0 err, 0 warn) | **PASS** | **PASS** (`102,992 B`) | `34 / 4 / 4 / 192 / 1452` |
| `src/db/lsm_wal.zed` | 447 | 110 | **PASS** (0 err, 0 warn) | **PASS** | **PASS** (`236,720 B`) | `64 / 8 / 23 / 614 / 3609` |
| `src/db/tests/db_mvcc_lsm_tests.zed` | 144 | 108 | **PASS** (0 err, **2 warn**) | **FAIL** (`W_UNCALLED_TEST_FN`) | **PASS** (`392,328 B`) | `66 / 8 / 23 / 817 / 4576` |
| `src/db/tests/db_negative_controls_tests.zed` | 99 | 109 | **PASS** (0 err, 0 warn) | **PASS** | **PASS** (`317,592 B`) | `67 / 8 / 23 / 753 / 4216` |

- **Hygiene:** All 4 files satisfy `<= 500` LOC/file and `<= 110` cols (`max_col` 108–110), declare `PortCaps = []` in module docs with zero ambient host capabilities, zero `unsafe`/`extern`/FFI calls, and `0` `cryptosafe` functions.

---

## 3. SQL & Query Taint Sink Audit

`libzed::db` (`src/db/`) is strictly an in-memory, persistent value-threaded `int -> int` storage engine package (`mvcc_bptree.zed` and `lsm_wal.zed`), independent of `src/zedqlite/`:

- **Zero SQL / Query-String Surface:** Neither `src/db/mvcc_bptree.zed` nor `src/db/lsm_wal.zed` accepts or constructs `Utf8String` values, parses SQL, formats query strings (`++` or `"${...}"`), invokes FFI, or declares `@sanitizer` functions.
- **Typed API Boundaries:** Every public entry point accepts primitive `int` values, `[int]` arrays, or closed sum types (`MvccWriteOp = #put(key: int, val: int) | #del(key: int)`).
- **Untrusted Binary/Stream Ingress Boundary:** The only external data-deserialization ingress in `src/db/` is the raw WAL stream `[int]` passed into `wal_decode_and_verify(wal: [int])` (`src/db/lsm_wal.zed:123`) and `lsm_recover_wal(wal: [int], ...)` (`src/db/lsm_wal.zed:432`). Neither function carries a `taint(#untrusted)` parameter boundary or `@sanitizer` contract, and both rely on `wal_compute_crc` for integrity (see **F-01** below).

---

## 4. `mustConsume` & Transaction Handle Audit

- **No `mustConsume` / `onAbort` Linear Handles Present:** None of the four public handle/snapshot structs in `src/db/` carry `with mustConsume(...)` or `with onAbort(...)`:
  - `MvccDb` (`src/db/mvcc_bptree.zed:32`)
  - `MvccSnapshot` (`src/db/mvcc_bptree.zed:35`)
  - `LsmEngine` (`src/db/lsm_wal.zed:70-80`)
  - `LsmSnapshot` (`src/db/lsm_wal.zed:83-89`)
- **Resource-Safety Assessment:** Because `src/db/` is pure (`PortCaps = []`) and value-threaded, dropping an `MvccDb`, `MvccSnapshot`, `LsmEngine`, or `LsmSnapshot` **cannot leak OS file descriptors, locks, or sockets**; Perceus RC reclaims unreachable nodes automatically.
- **Transactional Outcome Enforcement Gap (see F-03):** Unlike `src/zedqlite/zedqlite_txn.zed` (`with mustConsume(by: [commit, rollback], else: "rollback") with onAbort(onAbort)`), `src/db/` has no interactive transaction handle (`begin` -> writes -> `commit`/`rollback`). Dropping an updated `MvccDb` or `LsmEngine` silently discards writes without a compile-time diagnostic, and `lsm_wal.zed` has no atomic multi-op batch API at all (`lsm_put` and `lsm_delete` each emit an independent WAL record).

---

## 5. Concrete Security, Taint, Correctness, and RC Findings

### F-01 [Medium — Integrity / Untrusted WAL Ingress]: Non-Cryptographic 31-bit Affine LCG Checksum Allows Trivial Forgery and `2^31 - 1` Aliasing Collisions
- **Location:** `src/db/lsm_wal.zed:22-36` (`WAL_CFG`), `src/db/lsm_wal.zed:95-112` (`crc_fold`, `crc_mix`, `wal_compute_crc`), `src/db/lsm_wal.zed:123-156` (`wal_decode_and_verify`), `src/db/lsm_wal.zed:432-447` (`lsm_recover_wal`).
- **Mechanism:**
  1. `wal_compute_crc` computes a 31-bit Park-Miller affine LCG over `Z / (2^31 - 1)Z` (`#mixMul = 48271`, `#mixAdd = 17`, `#crcMod = 2147483647`, public `#seedCrc = 137941391`). Because `crc_mix` is strictly linear, altering `key` by `+\Delta` and `val` by `-48271 * \Delta (mod 2147483647)` leaves `crc` identical, bypassing `bad_crc` detection on line 143.
  2. `crc_fold(x)` (`src/db/lsm_wal.zed:95-99`) folds 64-bit signed `int` fields modulo `2147483647` (`2^31 - 1`). Any corruption or tampering that shifts `key` or `val` by any multiple of `2147483647` (e.g., `0` vs `2147483647`, or upper-33-bit flips congruent mod `2^31 - 1`) produces the exact same checksum and is accepted as `#ok` by `wal_decode_and_verify`.
  3. Whole-record tail truncation (dropping the final 6-int record) also passes `wal_decode_and_verify` silently because the WAL has no footer/checkpoint record-count commitment.
- **Note on Arithmetic Safety:** `acc * 48271 + crc_fold(x) + 17` (`src/db/lsm_wal.zed:102`) is bounded by `2147483646 * 48271 + 2147483646 + 17 < 1.04e14 << i64::MAX`, and `x mod 2147483647` uses a positive modulus, so `crc_fold`/`crc_mix` do not overflow 64-bit signed integers.
- **Remediation:** Replace `wal_compute_crc` with a full-width 64-bit/256-bit hash or CRC-32C/BLAKE3 over all 64 bits of each `int` field (splitting high/low 32-bit words), document that untrusted WAL streams require authenticated MAC/envelope verification at the I/O boundary, and add a `taint(#untrusted)` ingress contract if exposed to network/disk bytes.

### F-02 [Medium — DoS / Memory & Complexity]: `bp_node_delete` Never Rebalances, Merges Underflowing Nodes, or Collapses Single-Child Roots
- **Location:** `src/db/mvcc_bptree.zed:228-245` (`bp_node_delete`), `src/db/mvcc_bptree.zed:314-324` (`mvcc_delete`).
- **Mechanism:** Deleting keys removes elements from `#leaf(keys, vals)` (`src/db/mvcc_bptree.zed:232-234`) but never merges underflowing leaves, removes empty leaves from parent `#branch` nodes, or collapses a root `#branch` whose children are empty. After inserting `N` keys (raising height to `>= 3`) and deleting all `N` keys, `mvcc_len(db)` returns `0` while `mvcc_height(db)` remains `>= 3` and the entire internal-node skeleton plus empty `#leaf([], [])` arrays stay live on the heap.
- **Remediation:** Implement standard B+-Tree underflow handling (borrow from sibling or merge leaves/branches) and collapse single-child roots in `mvcc_delete` (or reset `root` to `EMPTY_LEAF` when `n - 1 == 0`).

### F-03 [Low-Medium — Transactional Semantics & `mustConsume`]: Absence of Linear `mustConsume` Txn Handles + `mvcc_commit_batch` Violates No-Op `tx_id` Invariant
- **Location:** `src/db/mvcc_bptree.zed:327-336` (`mvcc_commit_batch`), `src/db/mvcc_bptree.zed:314-324` (`mvcc_delete`), `src/db/README.md:12-13`, `src/db/lsm_wal.zed:70-80`.
- **Mechanism:**
  1. `mvcc_commit_batch(db, ops)` unconditionally returns `tx_id: base_tx + 1` at `src/db/mvcc_bptree.zed:335`, even when `ops` is empty (`[]`) or contains only `#del(missing_key)` operations that left `applied.tx_id == base_tx`. This contradicts the documented no-op `tx_id` invariant (`src/db/README.md:12-13`) enforced by `mvcc_delete` (`src/db/mvcc_bptree.zed:319-323`).
  2. Callers needing linear commit/rollback enforcement across control-flow branches have no `MvccTxn` / `LsmTxn` wrapper carrying `with mustConsume(by: [commit, rollback], else: "rollback") with onAbort(onAbort)`.
- **Remediation:** In `mvcc_commit_batch`, advance `tx_id` to `base_tx + 1` only when `applied.tx_id > base_tx` (otherwise keep `base_tx`). Optionally provide thin linear `MvccTxn` / `LsmTxn` facades with `mustConsume`/`onAbort` matching `src/zedqlite/zedqlite_txn.zed`.

### F-04 [Low-Medium — Memory Amplification / DoS]: Unbounded `eng.wal` Growth Across Flushes and Compactions
- **Location:** `src/db/lsm_wal.zed:324-348` (`lsm_compact`), `src/db/lsm_wal.zed:351-357` (`lsm_flush`), `src/db/lsm_wal.zed:360-383` (`lsm_put`, `lsm_delete`).
- **Mechanism:** Every `lsm_put` (line 361) and `lsm_delete` (line 374) appends 6 integers to `eng.wal`, while neither `lsm_flush` nor `lsm_compact` ever checkpoints, rotates, or truncates `eng.wal`. On long-lived engines with overwrite/delete churn, `eng.wal` grows monotonically `O(total_historical_writes)` even when live key count is small. Additionally, `lsm_compact` (`src/db/lsm_wal.zed:336-344`) folds `k` SSTable runs pairwise via `sst_merge_two`, which is `O(k * N)` if `compact_trigger` is configured large.
- **Remediation:** Add an explicit `lsm_checkpoint_wal` / WAL rotation API (recording a checkpoint sequence watermark) once SSTables are durably persisted, and document the `O(total_writes)` WAL retention behavior in `src/db/README.md`.

### F-05 [Low — Arithmetic Edge Case]: Eager `key + 1` / `target + 1` / `hi + 1` Sentinel Evaluation Overflows at `i64::MAX`
- **Location:** `src/db/mvcc_bptree.zed:66` (`bp_child_idx`), `src/db/mvcc_bptree.zed:126` (`bp_node_get`), `src/db/mvcc_bptree.zed:143` (`bp_node_range`), `src/db/mvcc_bptree.zed:183` (`bp_node_put`), `src/db/mvcc_bptree.zed:231` (`bp_node_delete`).
- **Mechanism:** Each call passes `target + 1`, `key + 1`, or `hi + 1` as the eager `d: int` fallback argument to `bp_get_i(keys, idx, ...)`. Although the `@sentinel` branch is unreachable when `idx < keys.len`, `key + 1` is evaluated before the call and overflows signed 64-bit `int` when `key == 9223372036854775807` (`i64::MAX`) or `hi == i64::MAX`.
- **Remediation:** Pass `0` as the unreachable `@sentinel` default (matching `bp_get_i(vals, idx, 0)`) since `idx < keys.len` / `mid < keys.len` already guards every call site.

### F-06 [Low — Perceus RC / CoW Amplification]: Unnecessary Spine CoW on Absent Deletes & Multi-Field `eng` Liveness in `lsm_put`/`lsm_delete`
- **Location:** `src/db/mvcc_bptree.zed:238-243` (`bp_node_delete`), `src/db/lsm_wal.zed:361-368` (`lsm_put`), `src/db/lsm_wal.zed:374-381` (`lsm_delete`).
- **Mechanism:**
  1. `bp_node_put` (`src/db/mvcc_bptree.zed:202-206`) and `bp_node_delete` (`src/db/mvcc_bptree.zed:239-242`) correctly clear `children[cidx]` with `EMPTY_LEAF` before recursing to preserve `RC == 1` in-place mutation. However, on `bp_node_delete` of an **absent** key when a snapshot shares the tree (`RC > 1`), swapping `EMPTY_LEAF` in and restoring `res.node` still triggers `O(height)` CoW array copies along the branch spine for a no-op delete.
  2. In `lsm_put` (`src/db/lsm_wal.zed:361-368`) and `lsm_delete` (`src/db/lsm_wal.zed:374-381`), `eng` remains live across `wal_append_raw(eng.wal, ...)`, `mvcc_put(eng.mem_vals, ...)`, and `eng with { ... }`. Unless field-projection last-use lowering splits `eng` up front, `eng.wal` can temporarily have `RC == 2` during `wal.push(...)`, causing a full CoW copy of the growing WAL array on every write.
- **Remediation:** In `lsm_put`/`lsm_delete`, destructure/bind `wal = eng.wal`, `mem_vals = eng.mem_vals`, `mem_tombs = eng.mem_tombs`, etc., or verify via Core-0 PMU `1x -> 8x` allocation scaling that `wal.push(...)` mutates in place (`RC == 1`) with `O(1)` amortized bytes per write.

### F-07 [Low — Compiler Hygiene / Test Runner Cleanliness]: `W_UNCALLED_TEST_FN` Warnings and `s1_v25 test` Pure-Evaluator Failures
- **Location:** `src/db/tests/db_mvcc_lsm_tests.zed:39, 81`; `src/db/tests/db_negative_controls_tests.zed:64, 99`.
- **Mechanism:**
  1. `s1_v25 check --deny-warnings` fails on `src/db/tests/db_mvcc_lsm_tests.zed` with 2 `W_UNCALLED_TEST_FN` warnings because `test_mvcc_bptree_full()` (line 39) and `test_lsm_wal_full()` (line 81) are not wrapped in `test "..." { ... }` blocks.
  2. `s1_v25 test` (pure evaluator) fails on `db_mvcc_lsm_tests.zed` (`unbound identifier EMPTY_LEAF` in `test_mvcc_bptree_full`; `unsupported expression kind in pure evaluator` in `test_lsm_wal_full`) and on `db_negative_controls_tests.zed` (lines 64 and 99 use legacy `test { fn() -> true }` syntax rejected by `s1_v25 test` with `parse error: display literal or bare lambda in body position must be parenthesized`).
- **Remediation:** Wrap `test_mvcc_bptree_full()` and `test_lsm_wal_full()` in explicit `test "..." { ... }` blocks so `s1_v25 check --deny-warnings` passes `4 / 4`, and align `db_negative_controls_tests.zed` test blocks with the v0.9.1 `test "..." { ... }` syntax.
