# `libzed` `src/sys/` Security, Taint, Capability & `s1_v25` Audit (`w223_06`)

- **Scope**: `libzed/src/sys/` (124 `.zed` files: 91 production modules, 33 test modules) plus `libzed/zed.manifest`
- **Audited `libzed` commit**: `406dda991c5f037c3546b7e60be1d6ab21d0787d`
- **Compiler**: `s1_v25` (`zed-stage1 0.9.0`, `x86_64-linux-elf64`)

## 1. `s1_v25 check` Cleanliness Summary

| Gate | Total Files | Pass | Fail | Notes |
| --- | ---: | ---: | ---: | --- |
| `s1_v25 check` (all `src/sys/**/*.zed`) | 124 | 124 | 0 | 91/91 production, 33/33 test; 0 warnings |
| `s1_v25 check --deny-warnings` (core sys/proc/cli/fs/arch) | 14 | 14 | 0 | Clean on all audited security-critical files |
| `s1_v25 fmt --check` (secondary hygiene) | 124 | 112 | 12 | Format drift in 12 files (listed below) |

Files with `s1_v25 fmt --check` drift (non-blocking for `s1_v25 check`, worth normalizing before v0.9.1):
`src/sys/arch/os/text16.zed`, `src/sys/cache.zed`, `src/sys/cache/evict_ops.zed`, `src/sys/cache/flat_ops.zed`,
`src/sys/cli/helpers.zed`, `src/sys/eop/cache_ops.zed`, `src/sys/eop/virtual_clock.zed`, `src/sys/eop/wire.zed`,
`src/sys/fs/paths.zed`, `src/sys/parallel/dag.zed`, `src/sys/proc.zed`, `src/sys/qsbr_epoch.zed`.

## 2. Findings Summary

| ID | Severity | Category | Primary Location(s) |
| --- | --- | --- | --- |
| `SYS-01` | Critical | Subprocess / Env | `src/sys/proc.zed:235-246`, `221-231` |
| `SYS-02` | High | Taint (`#untrusted`) | `src/sys/proc.zed`, `src/sys/cli.zed`, `src/sys/arch/os/*/console_args.zed`, `src/sys/eop/wire.zed`, `src/sys/fs.zed` |
| `SYS-03` | High | Capability Bypass | `src/sys/proc.zed:298-326`, `src/sys/fs.zed:372-406` |
| `SYS-04` | High | Capability Forgery & Grants | `src/sys/proc.zed:136-159`, `src/sys/fs.zed:54-70,237-247`, `src/sys/pmu.zed:62-68`, `src/sys/arch/os/contract.zed:57-90,193`, `zed.manifest:11` |
| `SYS-05` | Medium | Env / Proc Validation | `src/sys/proc.zed:41-87,168-174` |
| `SYS-06` | Medium | Untrusted Config Overflow | `src/sys/eop/wire.zed:352-391` |
| `SYS-07` | Medium | Sandbox / Symlink Hardening | `src/sys/arch/os/macos/proc.zed:60-67`, `src/sys/fs.zed:264-320` |
| `SYS-08` | Medium | Perceus RC=2 & Handle Parity | `src/sys/ffi_handle_kit.zed:109-263`, `src/sys/qsbr_epoch.zed:137-150` |

## 3. Detailed Findings

### `SYS-01` (Critical): `os_proc_run` and `os_proc_run_hermetic` silently drop `env`, `cwd`, `timeout_ms`, and `need_network`

- **Locations**: `libzed/src/sys/proc.zed:221-246` (and `zedc` port lowering `zed/selfhost/check/elab/lower_ports.zed:129`).
- **Details**: `os_proc_run` (`src/sys/proc.zed:235-238`) invokes `runProc(spec.program, spec.args)`, which only accepts 2 arguments `(program, args)`. `os_proc_run_hermetic` (`src/sys/proc.zed:242-246`) computes `filtered = env_filter_apply(filter, host_env)` and attaches it to `spec with { env = filtered }`, yet `os_proc_run` never passes `spec.env`, `spec.cwd`, `spec.timeout_ms`, or `spec.need_network` to the OS runtime—it only echoes `spec.env` back in `OsProcResult.env_applied` (`lines 230, 236`).
- **Impact**: Callers relying on `os_proc_run_hermetic` for *"without ambient environment leakage"* (`lines 240-241`), working-directory confinement, network isolation, or timeout enforcement receive no OS-level enforcement of those `ProcSpec` fields.
- **Remediation**: Extend the runtime process port builtin (e.g. `runProcEx(program, args, cwd, env, timeout_ms, need_network)`) to enforce all `ProcSpec` constraints in the child process, or fail closed (`#unsupported`) when non-default `env`/`cwd`/`timeout_ms` cannot be enforced by the runtime.

### `SYS-02` (High): Zero `#untrusted` / `#clean` taint annotations across all `src/sys/` ingress and sink boundaries

- **Locations**:
  - Subprocess sinks and outputs: `libzed/src/sys/proc.zed:22, 61, 90, 110-113, 179, 212, 235, 242, 253, 298`.
  - CLI parser ingress: `libzed/src/sys/cli.zed:31-37, 40-43, 52, 55, 232, 299`.
  - OS `argv` / `envp` decoders: `libzed/src/sys/arch/os/linux/console_args.zed:30, 33`, `libzed/src/sys/arch/os/macos/console_args.zed:30, 33`, `libzed/src/sys/arch/os/windows/console_args.zed:179, 184`, `libzed/src/sys/arch/os/wasi/console_args.zed:33, 36`.
  - External config/env binder: `libzed/src/sys/eop/wire.zed:322, 332, 395, 437`.
  - Filesystem path sinks and read outputs: `libzed/src/sys/fs.zed:251, 264, 278, 295, 309`.
- **Details**: Across all 124 files in `libzed/src/sys/`, there are **0** occurrences of `with taint(#untrusted)`, `with taint(#clean)`, or `@sanitizer`. Raw OS `argv`/`envp` decoders (`args_decode`, `env_decode`), CLI parsing (`parse_cli`, `cli_get_value`, `cli_get_multi`), external config binding (`parse_config_env`, `cfg_get_str`), and child-process outputs (`OsProcResult.{stdout,stderr}`, `ProcOutput.{stdout,stderr}`) return plain untainted `Utf8String`. Conversely, executable and path sinks (`ProcSpec.program`, `ProcSpec.cwd`, `os_proc_run`, `os_fs_read`, `os_fs_write`) do not require `with taint(#clean)` as specified in `docs/v091_features/NET_PERSISTENCE_AND_ZEDQLITE.md:207`.
- **Impact**: Tainted CLI flags, positionals, environment variables, or subprocess stdout can flow directly into `os_proc_run` or `os_fs_write` with zero compile-time taint diagnostics.
- **Remediation**:
  1. Annotate `args_decode`, `env_decode`, `parse_cli` inputs/outputs (`ParsedCli`), `env_lookup`, `cfg_get_str`, and `OsProcResult.{stdout,stderr}` with `with taint(#untrusted)`.
  2. Require `Utf8String with taint(#clean)` on `ProcSpec.program`, `ProcSpec.cwd`, `ProcRequest.program`, and `os_fs_*` path sinks.
  3. Expose explicit `@sanitizer` validation functions (e.g. allowlist-checked executable/path sanitizers) so taint lowering is auditable in compiler obligation reports.

### `SYS-03` (High): Capability-check bypasses in audit/verification entrypoints

- **Locations**: `libzed/src/sys/proc.zed:298-326` (line `323`) and `libzed/src/sys/fs.zed:372-406` (line `401`).
- **Details**:
  - `os_proc_audit_allowlist` (`src/sys/proc.zed:323`) calls `runProc(os_blocked_exe, [])` without validating `os_blocked_exe` against `cap` (`proc_cap_validate`). If an unprivileged caller passes an arbitrary executable that is permitted by the host OS sandbox, it executes outside `ProcCap`.
  - `os_fs_stage_write_verify` (`src/sys/fs.zed:401`) calls `readFile(denied_probe_path)` without validating `denied_probe_path` against `cap` (`os_fs_validate_path`). While file contents are discarded in `os_fs_eval_stage_report` (`lines 353-357`), this still performs an unvalidated OS `readFile` syscall and exposes an existence/permission oracle outside `FsCap`.
- **Remediation**: Move OS-sandbox negative-probe helpers into test-only modules (not public `src.sys.proc` / `src.sys.fs` APIs), or gate them behind an explicit separate audit capability.

### `SYS-04` (High): Forgeable capability tokens and unused manifest grants

- **Locations**: `libzed/src/sys/proc.zed:136-159`, `libzed/src/sys/fs.zed:54-70, 237-247`, `libzed/src/sys/pmu.zed:62-68`, `libzed/src/sys/arch/os/contract.zed:57-63, 84-90, 193`, `libzed/zed.manifest:11`.
- **Details**:
  - Capability structs (`ProcCap`, `FsCap`, `PmuCap`, `FsRoot`) use `local _tag` with a default value, but expose unconstrained public constructors (`proc_cap_new`, `proc_cap_allow_program`, `fs_cap_new`, `fs_cap_from_strings`, `pmu_cap_grant`, `fs_root_grant`). `ProcRequest` (`contract.zed:84-90`) and `PmuGrant` (`contract.zed:193`) do not even have `local _tag` and accept plain `granted: bool`. Any module importing `src.sys.proc` or `src.sys.fs` can mint a wildcard capability (e.g. `fs_cap_from_strings(["/"], false)` or `proc_cap_allow_program(..., "/bin/sh")`).
  - `libzed/zed.manifest:11` grants `src.sys.proc: proc, env`, yet `src/sys/proc.zed` invokes no `env` port builtin (only `runProc`, which maps to `proc`). Similarly, `src.sys.pmu: pmu` is granted even though `src/sys/pmu.zed` is currently a pure deterministic in-memory state machine with zero runtime PMU port calls.
- **Remediation**: Mint root capability tokens only at the host/entrypoint boundary (attenuation-only public APIs—allow shrinking/intersecting a `ProcCap`/`FsCap`, never expanding it from scratch). Drop unused `env` from `src.sys.proc` (until an OS env port is wired) and `pmu` from `src.sys.pmu` (until native PMU builtins are wired) to uphold least privilege.

### `SYS-05` (Medium): Environment filtering and `ProcSpec` validation gaps

- **Locations**: `libzed/src/sys/proc.zed:41-87, 90-104, 168-174`.
- **Details**:
  - `env_filter_apply` (`lines 66-76`) retains every duplicate key in `host_env` that appears in `allowed_keys`. `env_lookup` (`lines 90-104`) uses first-match semantics, whereas downstream OS loaders/runtimes may apply last-wins semantics on duplicate `envp` entries, creating a policy/runtime discrepancy.
  - `env_filter_allow` (`line 41`) and `env_filter_set` (`line 49`) do not reject empty keys, `=` in keys, or embedded NUL bytes in keys/values, and provide no guard against dynamic-linker injection keys (`LD_PRELOAD`, `LD_LIBRARY_PATH`, `DYLD_INSERT_LIBRARIES`).
  - `proc_cap_validate` (`lines 168-174`) does not reject embedded NUL bytes in `spec.program`, `spec.args`, or `spec.cwd`, nor empty/relative `spec.cwd`.
- **Remediation**: Deduplicate allowlisted keys deterministically in `env_filter_apply`, reject NUL/`=`/empty env keys and NUL-containing `program`/`args`/`cwd` in `proc_cap_validate`, and explicitly block or require opt-in for loader-injection env keys.

### `SYS-06` (Medium): Unchecked 64-bit integer overflow in untrusted config integer parser

- **Locations**: `libzed/src/sys/eop/wire.zed:352-391`.
- **Details**: `parse_dec_str_zero_alloc` (`line 366`) accumulates `acc' = acc * 10 + (b - 48)` without checking for 64-bit signed overflow. An attacker-controlled environment/config value with >19 digits can wrap around into the valid `[min_val, max_val]` range checked by `parse_config_field` (`lines 386-391`).
- **Remediation**: Enforce digit-count / pre-multiply overflow bounds (`acc > (INT64_MAX - digit) div 10`) and fail closed with `#invalidInt` or `#intOutOfRange`.

### `SYS-07` (Medium): macOS Seatbelt bare-program rule and lexical-only OS FS confinement

- **Locations**: `libzed/src/sys/arch/os/macos/proc.zed:60-67` and `libzed/src/sys/fs.zed:264-320`.
- **Details**:
  - In `src/sys/arch/os/macos/proc.zed:64`, `sandbox_rules` emits `(allow process-exec (literal "<program>"))` directly from `req.program`. When `req.program` is a bare name resolved via `req.path_dirs`, `literal` receives a non-absolute name (e.g. `"ls"` instead of `"/bin/ls"`), which Seatbelt does not match as an executable path.
  - In `src/sys/fs.zed:264-320`, `os_fs_read`, `os_fs_write`, `os_fs_exists`, and `os_fs_read_dir` validate paths lexically via `os_fs_validate_path` and then pass `raw_path` directly to `readFile`/`writeFile`. Unlike `src/sys/arch/os/*/fs.zed` (which models `O_NOFOLLOW | RESOLVE_BENEATH`), symlinks inside an allowed prefix are not blocked.
- **Remediation**: For macOS Seatbelt rules on bare names, emit `(literal "<dir>/<program>")` per validated `dir` in `dirs` (or resolve before profile generation). Route `src/sys/fs.zed` OS calls through `O_NOFOLLOW` / capability-confined directory handles once exposed by the runtime.

### `SYS-08` (Medium): Perceus `RC = 2` copy-on-write hazards and handle-free inconsistency

- **Locations**: `libzed/src/sys/ffi_handle_kit.zed:109-121, 128-136, 170-187, 206-263` and `libzed/src/sys/qsbr_epoch.zed:137-150`.
- **Details**:
  - In `src/sys/ffi_handle_kit.zed`, `ht_alloc` (`lines 111, 128`), `ht_update` (`line 179`), and `ht_free` (`line 255`) mutate `t.slots` while `t` remains live for subsequent field reads (`t.cap`, `t.live_count`, `t.max_cap`, etc.). Similarly, in `src/sys/qsbr_epoch.zed:137-150`, `set_worker_epoch` calls `q.worker_epochs.set(worker_id, epoch_val)` (`line 141`) while `dom` (`line 148`) and `q` (`lines 143-146`) remain live, contradicting its `RC=1, 0 heap allocations` doc contract (`line 136`). Contrast with `src/sys/pmu.zed:148-157`, which explicitly unpacks all struct fields prior to mutating slot arrays so Perceus preserves unique `RC = 1`.
  - Additionally, `ht_free` (`src/sys/ffi_handle_kit.zed:206-234`) omits the `gen < HT_CFG[#minGen]` check present in `ht_lookup` (`line 146`), returning `#staleGeneration` instead of `#nullHandle` for non-zero handles with `gen == 0` (e.g. `handle == 1`).
- **Remediation**: Unpack all struct fields into locals before `.set(...)` / `.push(...)` in `ffi_handle_kit.zed` and `qsbr_epoch.zed` so Perceus guarantees `RC = 1` in-place updates, and add `if gen < HT_CFG[#minGen]` to `ht_free` to match `ht_lookup`.

## 4. Positive Controls Verified

- **Windows CVE-2024-24576 / CVE-2024-43402 hardening**: `src/sys/arch/os/windows/proc.zed:119-240` properly rejects trailing `.`/space, C0/DEL/`"`, and NTFS ADS colons (`:`), and escapes `%` (`%%cd:~,%`) and `"` (`""`) under `cmd.exe /e:ON /v:OFF /d /c`.
- **Strict UTF-8 / UTF-16 decoding**: All four `src/sys/arch/os/*/console_args.zed` adapters fail closed with `#badEncoding` on ill-formed UTF-8 or lone UTF-16 surrogates instead of lossy replacement.
- **No implicit CWD in POSIX/Windows `PATH` resolution**: `src/sys/arch/os/posix.zed:46-62` and `src/sys/arch/os/windows/proc.zed:187-212` drop relative `PATH` entries and reject bare `.`/`..` and relative paths with separators.
- **Pure-Zed `s1_v25 check` cleanliness**: All 124 files in `libzed/src/sys/` type-check and lower cleanly (`124/124` PASS, `0` failures).
