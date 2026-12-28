# `libzed` Audit: `src/vfs/` & `src/sys/fs.zed` — Path Traversal, `#untrusted` Taint Sinks, Capability Grants & `s1_v25 check` Cleanliness

- **Audit ID:** `w223_02_libzed_audit_vfs_fs_taint`
- **Target Repositories:**
  - `ZedPL/libzed` @ `6ba4047` (`src/vfs/**`, `src/sys/fs.zed`, plus adjacent `src/sys/fs/paths.zed`, `src/sys/tests/fs_tests.zed`, and `zed.manifest`)
  - `ZedPL/zedc` @ `e19afd00` (compiler taint sink/source configuration cross-reference)
- **Compiler / Checker:** `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **Overall Result:** `s1_v25 check` **24/24 PASS (0 FAIL, 4 `W_UNCALLED_TEST_FN` warnings on test suites)**; **10 concrete findings** (**3 HIGH**, **4 MEDIUM**, **3 LOW**).

---

## 1. Executive Summary

All 24 primary `.zed` files in `libzed/src/vfs/` (23 files) and `libzed/src/sys/fs.zed` (1 file) — plus the 2 adjacent companion files (`src/sys/fs/paths.zed` and `src/sys/tests/fs_tests.zed`) — pass `s1_v25 check` with zero errors (`24/24 PASS`, `26/26 PASS` including companions) and meet pure-Zed structural hygiene (`OVER_500 = 0`, max `495` LOC in `src/vfs/resource.zed`; `OVER_110 = 0`). Capability isolation in `libzed/zed.manifest` is clean: `src.vfs.*` and `src.sys.fs.paths` hold zero ambient capabilities (`PortCaps = []`, `0` OS port builtin calls), while `src.sys.fs` receives only the single least-privilege `fs` grant.

However, deep static security, taint, capability, and Perceus RC auditing uncovered **10 concrete findings**:
- **3 HIGH:** an unvalidated `denied_probe_path` passed directly to `readFile()` in a public `src.sys.fs` entrypoint (`F-01`); missing `#untrusted` filesystem path sink enforcement in both `zedc`'s `taint_config_standard()` and `libzed/src/sys/fs.zed` (`F-02`); and lexical-only validation that discards the normalized path and passes raw uncanonicalized paths directly to OS syscalls without symlink/TOCTOU protection (`F-03`).
- **4 MEDIUM:** relative allowlist prefix widening (`"a/.."` -> `"."`) and Windows drive-letter bypass (`C:/...`) under `"."` (`F-04`); `vfs_normalize_vfs_path` accepting ASCII control bytes `0x01..=0x1F` and `0x7F` contrary to its docstring (`F-05`); ZIP LFH-vs-CD filename mismatch acceptance and unflagged ZIP/RAR5 symlink entries (`F-06`); and a forgeable plain-`bool` `VfsCachePolicy.has_temp_dir_cap` field (`F-07`).
- **3 LOW (RC=2 & Bounds/Telemetry):** two `RC=2` fallback-capture traps in `vfs_walk_recursive` (`F-08`) and `ResPool` (`F-09`); plus `vfs_tracker_drop_spill` double-drop accounting, `VfsSlice` negative-bound hygiene, `rem < 0` pre-copy check in `vfs_open_compressed_tar`, and 4 `W_UNCALLED_TEST_FN` test-suite warnings (`F-10`).

---

## 2. `s1_v25 check` Cleanliness Matrix

Every file was checked individually with `unset ZED_S1_VERIFY_LIVE_ZERO` using `s1_v25 check <file>`.

### 2.1 Primary Scope (`libzed/src/vfs/**/*.zed` + `libzed/src/sys/fs.zed`)

| # | File | LOC | `>110` cols | `s1_v25 check` | Functions | Structs | Insts | Diagnostics / Notes |
|---:|---|---:|---:|---|---:|---:|---:|---|
| 1 | `src/vfs/cache.zed` | 466 | 0 | **PASS** | 131 | 10 | 7,999 | clean (0 warnings) |
| 2 | `src/vfs/cache/index.zed` | 202 | 0 | **PASS** | 89 | 4 | 5,682 | clean (0 warnings) |
| 3 | `src/vfs/container.zed` | 269 | 0 | **PASS** | 406 | 29 | 35,751 | clean (0 warnings) |
| 4 | `src/vfs/container/materialize.zed` | 197 | 0 | **PASS** | 277 | 20 | 22,274 | clean (0 warnings) |
| 5 | `src/vfs/core.zed` | 270 | 0 | **PASS** | 476 | 39 | 40,595 | clean (0 warnings) |
| 6 | `src/vfs/core/chain.zed` | 264 | 0 | **PASS** | 416 | 29 | 36,875 | clean (0 warnings) |
| 7 | `src/vfs/parity_driver.zed` | 33 | 0 | **PASS** | 289 | 20 | 23,127 | clean (`main=true`) |
| 8 | `src/vfs/policy.zed` | 318 | 0 | **PASS** | 27 | 4 | 850 | clean (0 warnings) |
| 9 | `src/vfs/rar_view.zed` | 291 | 0 | **PASS** | 131 | 7 | 11,010 | clean (0 warnings) |
| 10 | `src/vfs/rar_view/blocks.zed` | 167 | 0 | **PASS** | 83 | 4 | 5,688 | clean (0 warnings) |
| 11 | `src/vfs/resource.zed` | 495 | 0 | **PASS** | 91 | 6 | 6,221 | clean (0 warnings) |
| 12 | `src/vfs/resource/dag_drop.zed` | 142 | 0 | **PASS** | 45 | 1 | 3,658 | clean (0 warnings) |
| 13 | `src/vfs/resource/policy.zed` | 198 | 0 | **PASS** | 9 | 0 | 677 | clean (0 warnings) |
| 14 | `src/vfs/slice.zed` | 369 | 0 | **PASS** | 78 | 4 | 5,036 | clean (0 warnings) |
| 15 | `src/vfs/tar_view.zed` | 207 | 0 | **PASS** | 137 | 7 | 11,380 | clean (0 warnings) |
| 16 | `src/vfs/tar_view/header.zed` | 293 | 0 | **PASS** | 62 | 3 | 4,798 | clean (0 warnings) |
| 17 | `src/vfs/tests/vfs_base_suite.zed` | 336 | 0 | **PASS** | 135 | 10 | 11,431 | 1 warning: `W_UNCALLED_TEST_FN` |
| 18 | `src/vfs/tests/vfs_res_suite.zed` | 218 | 0 | **PASS** | 94 | 6 | 8,547 | 1 warning: `W_UNCALLED_TEST_FN` |
| 19 | `src/vfs/tests/vfs_tar_rar_suite.zed` | 381 | 0 | **PASS** | 229 | 14 | 26,740 | 1 warning: `W_UNCALLED_TEST_FN` |
| 20 | `src/vfs/tests/vfs_zip_suite.zed` | 410 | 0 | **PASS** | 186 | 12 | 18,792 | 1 warning: `W_UNCALLED_TEST_FN` |
| 21 | `src/vfs/vfs_test.zed` | 491 | 0 | **PASS** | 517 | 39 | 57,874 | clean (0 warnings) |
| 22 | `src/vfs/zip_view.zed` | 401 | 0 | **PASS** | 118 | 6 | 9,040 | clean (0 warnings) |
| 23 | `src/vfs/zip_view/headers.zed` | 259 | 0 | **PASS** | 87 | 4 | 6,446 | clean (0 warnings) |
| 24 | `src/sys/fs.zed` | 406 | 0 | **PASS** | 234 | 13 | 9,177 | clean (0 warnings) |
| **Total** | **24 files** | **7,083** | **0** | **24 PASS / 0 FAIL** | — | — | — | **0 errors, 4 warnings** |

### 2.2 Adjacent Companion Files (Delegated Path Helper & FS Tests)

| File | LOC | `>110` cols | `s1_v25 check` | Functions | Structs | Insts | Diagnostics |
|---|---:|---:|---|---:|---:|---:|---|
| `src/sys/fs/paths.zed` | 196 | 0 | **PASS** | 149 | 6 | 3,863 | clean (0 warnings) |
| `src/sys/tests/fs_tests.zed` | 246 | 0 | **PASS** | 238 | 13 | 11,257 | clean (0 warnings) |

---

## 3. Capability Grant Audit (`libzed/zed.manifest`)

`libzed/zed.manifest` declares:
```
grants = "src.sys.fs: fs; src.sys.proc: proc, env; src.text.log: stdio, clock, log; src.sys.pmu: pmu; src.fuzz_smt.zed_fuzz_cli: stdio; src.net.dns_live: net; src.net.socket: net; src.net.socket_rt: net; src.net.socket_unix: net;";
```

| Module Scope | Manifest Grant | OS Port Builtins Found | Assessment |
|---|---|---|---|
| `src/vfs/**` (23 files) | None (`PortCaps = []`) | **0** (`readFile`, `writeFile`, `fileExists`, `readDir`, `spawn`, `exec`, `getEnv`, `connect`, etc.) | **CLEAN** — strictly pure in-memory container/slice/cache/resource logic. Spill tier (`SLICE_BACKING_SPILL`) is simulated in memory. |
| `src/sys/fs/paths.zed` | None (`PortCaps = []`) | **0** | **CLEAN** — pure lexical path normalization and hex-key encoding. |
| `src/sys/fs.zed` | `src.sys.fs: fs` | **9 call sites** (`readFile` at `:269, :398, :401`; `writeFile` at `:280, :391`; `fileExists` at `:300, :397`; `readDir` at `:314, :400`) | **1 UNVALIDATED SINK** (`:401` `readFile(denied_probe_path)`), plus missing `#untrusted` taint sink annotations (`F-01`, `F-02`, `F-03`). |

---

## 4. Concrete Security, Taint, Capability & RC Findings

### F-01 [HIGH] Unvalidated `denied_probe_path` Reaches `readFile()` OS Port Sink
- **Location:** `libzed/src/sys/fs.zed:372-406` (sink at line `401`; reporter at lines `343-367`)
- **Details:** `os_fs_stage_write_verify` is a public exported function inside the `fs`-granted module `src.sys.fs`. It validates `dir_path` (`:379`) and `file_path` (`:385`) via `os_fs_validate_path`, then invokes `readFile(denied_probe_path)` directly at line `401` **without** calling `os_fs_validate_path(cap, denied_probe_path, false)`.
- **Impact:** Any caller forwarding an untrusted `denied_probe_path` bypasses both `FsCap` prefix allowlists and `fs_has_os_traversal_u8` (`..`, NUL, `\`). Although `os_fs_eval_stage_report` (`:353-357`) collapses the return value into `"#denied"` / `"#other"` / `"#ok"` (preventing direct file-content exfiltration), the raw OS `readFile` call still executes against arbitrary host paths, creating a file-existence/permission oracle outside `FsCap` and triggering side effects on special device/proc paths.
- **Remediation:** Remove the unvalidated `denied_probe_path` probe from production `src.sys.fs` (move sandbox-rejection verification into `src/sys/tests/fs_tests.zed`), or route it through `os_fs_read(cap, denied_probe_path)` if only `FsCap` denial is being tested.

### F-02 [HIGH] Missing `#untrusted` Path Taint Sink Enforcement Across `zedc` & `libzed/src/sys/fs.zed`
- **Location:**
  - `zedc/zed/selfhost/check/taint/sinks_a.zed:47, 190-204`
  - `zedc/zed/selfhost/check/taint/transfer_a.zed:436-438`
  - `libzed/src/sys/fs.zed:251-320, 372-406`
- **Details:** `zedc`'s taint transfer table (`transfer_a.zed:436-438`) marks `readFile` and `readDir` as external `#untrusted` **sources**, but `TaintSinkKind` (`sinks_a.zed:47`) and `taint_config_standard()` (`sinks_a.zed:190-204`) only enforce `#clean` sinks for `#sqlQuery`, `#commandExec`, `#markupTemplate`, and `#regexPattern`. Neither `readFile`, `writeFile`, `fileExists`, nor `readDir` is registered as a `#clean` path sink. In `libzed/src/sys/fs.zed`, zero functions annotate path parameters with `with taint(#clean)` and `os_fs_validate_path` (`:251`) is not marked `@sanitizer`.
- **Impact:** Values tagged `with taint(#untrusted)` (e.g., from CLI/network/socket/file inputs) can flow directly into `os_fs_read`, `os_fs_write`, `os_fs_exists`, `os_fs_read_dir`, `os_fs_stage_write_verify`, or raw `readFile`/`writeFile`/`fileExists`/`readDir` with zero compile-time `E_TAINT_SINK_VIOLATION` diagnostics.
- **Remediation:**
  1. Add `#fsPath` to `TaintSinkKind` and register `readFile`, `writeFile`, `fileExists`, and `readDir` (slot `0`) in `taint_config_standard()`.
  2. Refactor `os_fs_validate_path` into a `@sanitizer` returning `Utf8String with taint(#clean) | FsError` so that all `os_fs_*` entrypoints pass only the sanitized, normalized `#clean` path to OS port builtins.

### F-03 [HIGH] Lexical-Only Validation Discards Normalized Path & Lacks Symlink / TOCTOU Protection
- **Location:** `libzed/src/sys/fs.zed:251-261` (`os_fs_validate_path`), `:269`, `:280`, `:300`, `:314`, `:391`, `:397`, `:398`, `:400`
- **Details:** `os_fs_validate_path` computes `norm = normalize_path_u8(raw)` (`:254`), verifies `norm` against `cap.allowed_prefixes`, and returns `#ok` while discarding `norm`. Every caller (`os_fs_read`, `os_fs_write`, `os_fs_exists`, `os_fs_read_dir`, `os_fs_stage_write_verify`) then forwards the **unnormalized** `raw_path` directly to the OS port builtin. Moreover, validation is purely lexical and never resolves OS symlinks or binds operations to a capability directory descriptor.
- **Impact:** A symlink placed inside an allowed prefix pointing to a target outside `cap.allowed_prefixes` (or swapped concurrently via TOCTOU between check and syscall) passes `os_fs_validate_path` and escapes `FsCap` confinement.
- **Remediation:** Return the canonicalized path from `os_fs_validate_path` and pass that normalized path (not `raw_path`) to OS builtins; enforce `O_NOFOLLOW` / `openat2(..., RESOLVE_BENEATH)` (or canonical `realpath` prefix re-check inside the runtime `fs` port) so symlinks cannot escape allowed prefixes.

### F-04 [MEDIUM] Relative Prefix Widening (`"a/.."` -> `"."`) & Windows Drive-Letter Bypass (`C:/...`)
- **Location:** `libzed/src/sys/fs.zed:58-70, 237-247`; `libzed/src/sys/fs/paths.zed:26-47, 85-118, 177-196`
- **Details:**
  1. `fs_cap_new` (`fs.zed:65`) and `fs_cap_from_strings` (`fs.zed:243`) normalize each allowlist prefix via `normalize_path_u8` (`paths.zed:85-118`), which pops `"a/.."` to `[46]` (`"."`, line `116`) instead of failing closed. Because `fs_path_is_under_u8` (`paths.zed:184`) treats `"."` as matching **every** non-`/`-prefixed path (`norm_path[0] != 47`), a prefix containing `..` that collapses to `"."` silently widens a subdirectory allowlist to the entire working directory.
  2. `fs_has_os_traversal_u8` (`paths.zed:26-47`) rejects NUL (`0`), `\` (`92`), and `..`, but does **not** reject `:` (`58`). Under a `"."` relative allowlist, a Windows drive-qualified forward-slash path such as `C:/Windows/System32` passes `fs_has_os_traversal_u8` and `normalize_path_u8`, does not start with `/`, and satisfies `fs_path_is_under_u8(norm, ".") == true`.
- **Remediation:** Reject any prefix failing `fs_has_os_traversal_u8` inside `fs_cap_new` and `fs_cap_from_strings`, and reject `:` (`58`) inside `fs_has_os_traversal_u8` (consistent with `libzed/src/vfs/slice.zed:226-227`).

### F-05 [MEDIUM] `vfs_normalize_vfs_path` Accepts ASCII Control Characters Contrary to Docstring
- **Location:** `libzed/src/vfs/slice.zed:216-236, 291-326`
- **Details:** The doc comment at `slice.zed:291-292` states that `vfs_normalize_vfs_path` rejects *"absolute/UNC paths, `..`, and control characters with `#unsafeArchivePath`."* In implementation, line `308` only rejects NUL (`b == 0`), while `0x01..=0x1F` (`\n`, `\r`, `\t`, ESC `0x1B`) and `0x7F` (DEL) pass `vfs_valid_utf8` (`:246`, `b0 < 128`) and are appended verbatim by `vfs_append_seg` (`:207`).
- **Impact:** Crafted archive entries containing newline or ANSI escape sequences pass VFS normalization without error, enabling log/terminal injection when VFS paths are displayed or serialized.
- **Remediation:** Tighten `slice.zed:308` to reject `b < 32 || b == 127` with `#unsafeArchivePath`.

### F-06 [MEDIUM] ZIP LFH Filename Not Cross-Checked Against CD & Unflagged ZIP/RAR5 Symlinks
- **Location:**
  - `libzed/src/vfs/zip_view/headers.zed:213-259` (`vz_verify_lfh`)
  - `libzed/src/vfs/zip_view.zed:226-279, 286-322` (`vz_finish_entry`, `vz_parse_entry`)
  - `libzed/src/vfs/rar_view/blocks.zed:58-93` (`vr_extra_has_crypt`)
- **Details:**
  1. `vz_verify_lfh` (`headers.zed:234-257`) cross-verifies LFH flags, method, sizes, and CRC-32 against the Central Directory, and reads `ln = codec_u16_le(s.data, la + 26)` (`:238`), **but never compares LFH filename bytes (`data[la+30 .. la+30+ln]`) against CD `raw_p`**. A polyglot ZIP with divergent CD and LFH filenames (e.g., benign CD name vs. traversal LFH name) is accepted.
  2. Unlike `tar_view.zed:111-135` (which explicitly skips symlinks `'2'`, hardlinks `'1'`, and device nodes), `vz_parse_entry` never inspects CD `version_made_by` (`+4`) or `external_file_attributes` (`+38..+42`) for Unix `S_IFLNK` (`0o120000`), and `vr_extra_has_crypt` only checks RAR5 extra record type `1` (encryption) while ignoring type `5` (Redirection/Symlink). Pure in-memory `libzed::vfs` never dereferences symlinks, but any downstream extractor writing `VfsMount` entries to disk could misclassify symlink payloads as regular files.
- **Remediation:** Pass CD `raw_p` to `vz_verify_lfh` and require exact byte equality with the LFH filename (`#badZip` on mismatch). Detect and skip or reject Unix `S_IFLNK` entries in `zip_view.zed` and extra record type `5` in `rar_view/blocks.zed`.

### F-07 [MEDIUM] Forgeable `VfsCachePolicy.has_temp_dir_cap: bool` Field
- **Location:** `libzed/src/vfs/policy.zed:105-114, 148-151`
- **Details:** `VfsCachePolicy` models temp-directory spill authorization as a plain public boolean field (`has_temp_dir_cap: bool`). Any caller in `PortCaps = []` can construct `VfsCachePolicy(..., has_temp_dir_cap: true)` without possessing a real OS temp-dir capability.
- **Impact:** Currently low risk in `libzed/src/vfs/` because `src.vfs.*` holds `PortCaps = []` and `vfs_materialize_bytes` (`src/vfs/container/materialize.zed:176-187`) simulates `SLICE_BACKING_SPILL` purely in memory. However, if `VfsCachePolicy` is passed directly to a capability-bearing runtime spill driver, a public `bool` provides zero unforgeable capability enforcement.
- **Remediation:** Keep `libzed::vfs` pure (`PortCaps = []`), and gate any future OS-backed spill adapter on an opaque/private-tagged capability token rather than a plain `bool`.

### F-08 [LOW / RC=2] `stk.pop()` Captures `stk` in `#empty` Fallback of `vfs_walk_recursive`
- **Location:** `libzed/src/vfs/core.zed:227-232`
- **Details:** Despite the comment on line `227` (`// Strictly O(1) RC=1 stack pop via .pop() (never capture stk in #empty).`), lines `228-232` write:
  ```zed
  popped = stk.pop()
      else #empty -> @sentinel ((
          stk,
          VfsWalkFrame(slice: root_slice, prefix: codec_empty(), depth: 0),
      ));
  ```
  Capturing `stk` inside the `else #empty` branch keeps `stk` live across `stk.pop()`, bumping its Perceus refcount to `RC=2` and forcing an `O(n)` copy-on-write clone of the DFS work stack on every pop.
- **Remediation:** Replace `stk` in the `#empty` arm with `[]` (`else #empty -> @sentinel (([], VfsWalkFrame(...)))`).

### F-09 [LOW / RC=2] `ResPool` Fallback Capture in `res_acquire` & Un-unpacked `p with { ... }` Updates
- **Location:** `libzed/src/vfs/resource.zed:178-202, 209-210, 217, 230-238, 248, 257, 263, 354`
- **Details:**
  1. `res_acquire` (`:209-210`) writes `res_acquire_with_deps(p, spec, codec_empty()) else #invalidResource -> @sentinel ((p, -1))`, capturing `p` in the fallback branch and elevating `p` (and all 11 SoA vectors) to `RC=2` on every acquisition (`O(N^2)` COW churn across `N` acquisitions).
  2. `res_acquire_with_deps` (`:178-202`) keeps `p` live across `res_retain_deps(p.rc, p.dep_edges, deps)`, forcing `RC=2` clones of `rc` and `dep_edges` inside `res_retain_deps`. Similarly, `res_clone` (`:217`), `res_finalize_physical` (`:230-238`), `res_close_once` (`:248`), `res_begin_borrow` (`:257`), `res_end_borrow` (`:263`), and `res_release` (`:354`) mutate `p.vec` inside `p with { vec = codec_set_i(p.vec, ...) }` without unpacking fields first (contrast with `res_dag_finalize_zero` at `:283-349` and `cache.zed:92-142`, which unpack up front for `RC=1`).
- **Remediation:** Pre-check `spec.spill_bytes < 0` in `res_acquire` before calling `res_acquire_with_deps` (eliminating the fallback capture of `p`), and unpack `ResPool` fields before mutating SoA vectors.

### F-10 [LOW] Telemetry Double-Drop, Negative `VfsSlice` Bounds, `rem < 0` Pre-Copy & Test Warnings
- **Locations:**
  - `libzed/src/vfs/policy.zed:312-318` (`vfs_tracker_drop_spill`): unconditionally increments `total_fds_closed` and `total_spill_files_unlinked` even when `t.open_fds == 0`, breaking `vfs_tracker_is_clean` conservation on a double-drop.
  - `libzed/src/vfs/slice.zed:182-184` (`vfs_slice_read_all`): checks `s.len > max_bytes` without guarding `s.len < 0 || s.offset < 0 || max_bytes < 0` (fields of `VfsSlice` are public `int`).
  - `libzed/src/vfs/container.zed:85-87` (`vfs_open_compressed_tar`): copies `raw_comp = codec_slice_bytes(...)` before checking `rem < 0` (unlike `vfs_decompress_entry_raw` at `src/vfs/container/materialize.zed:123`).
  - `libzed/src/vfs/tests/{vfs_base_suite,vfs_res_suite,vfs_tar_rar_suite,vfs_zip_suite}.zed`: each emits 1 `W_UNCALLED_TEST_FN` warning under `s1_v25 check`; wrapping the entrypoints in `test "..." { ... }` blocks achieves zero-warning cleanliness.

---

## 5. Positive Security Controls Verified

- **Zero-copy bounds arithmetic:** `vfs_slice_subslice`, `vfs_slice_read_u8`, `vfs_slice_u16_le`, `vfs_slice_u32_le`, `vz_u64_checked`, `vz_z64_extra`, `vt_parse_num`, `vt_parse_pax_dec`, and `vr_read_vint` consistently use subtraction-form bounds checks (`sub_len > s.len - rel_off`, `hi >= 2^31`, `sh >= 63`) preventing 64-bit integer wraparound.
- **Anti-zip-bomb & fanout defenses:** `vfs_mount_zip` enforces `zip_spans_disjoint` (`zip_view.zed:385`, blocking `42.zip` overlapping-span bombs), `vfs_build_mount` rejects duplicate normalized paths (`zip_view.zed:187-203`, blocking path-shadowing attacks), `VfsAllowance` enforces cumulative inflation byte limits, 100x compression ratio caps (without multiplication overflow at `policy.zed:210`), and nesting depth caps (`policy.zed:197-199`), and `vfs_walk_recursive` enforces cumulative entry caps (`core.zed:180`).
- **TAR & RAR5 fail-closed framing:** `tar_view.zed` rejects dangling GNU `'L'` / PAX `'x'` metadata headers (`:144-153`), caps metadata payloads at 1 MiB (`:57`), and skips non-file/dir typeflags (`:111-135`); `rar_view.zed` verifies header CRC-32 before trusting fields (`:184-185`), rejects encrypted (`type == 1`, `htype == 4`), solid, and split-volume archives, and requires explicit EOA (`:278`).
- **Injective `VirtualFs` path keys & segment-boundary prefix checks:** `fs_u8_path_key` (`paths.zed:51-62`) hex-encodes normalized bytes to prevent non-ASCII UTF-8 collisions, and `fs_path_is_under_u8` (`paths.zed:192-195`) enforces strict `'/'` segment boundaries (`"/app"` never matches `"/app2/x"`).
