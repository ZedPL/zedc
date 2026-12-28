# `w227_05_py_to_zed_tests_shard1` — Pure-Zed Migration Manifest

**Shard:** `w227_05_py_to_zed_tests_shard1` (Shard 1 of 4 — Zero-Python Repository Purge)
**Base Commit:** `e086a59e82986fc39f64bed341b79597bc5c0cc8`
**Compiler Verified:** `zed-stage1 0.9.0` (`s1_v25`, pure-Zed x86_64-linux-elf64)
**Legacy `.py` Deletion Policy:** Deferred to the atomic final cutover commit once all 8 shards pass; `0` `.py` files were added, modified, or deleted in this shard, and `.github/workflows/*` is untouched.

## 1. Original `.py` -> Pure-Zed `.zed` Mapping Table

| Original Python Script | New Pure-Zed Replacement Modules | Pure `PortCaps = []` Submodules | CLI Invocation |
| :--- | :--- | :--- | :--- |
| `scripts/build_all_4_standalone_bins.py` | `zed/selfhost/tooling/py_migrated/tests_s1/build_all_4_standalone_bins.zed` | `standalone_4bins_rules.zed`, `standalone_4bins_audit.zed`, `text_scan_util.zed` | `build_all_4_standalone_bins --verify-only` / `--build-bins --out-dir <prefix> [--bin-mode smoke\|full] [--zero-c-shim] [--skip-plugins\|--allow-c-plugins] [--dry-run] [--json-report <path>]` |
| `scripts/export_standalone_coreutils.py` | `zed/selfhost/tooling/py_migrated/tests_s1/export_standalone_coreutils.zed` | `coreutils_export_templates.zed`, `coreutils_export_plan.zed`, `text_scan_util.zed` | `export_standalone_coreutils [--out-dir <path>] [--source-root <path>] [--version 0.9.1] [--dry-run] [--json]` |
| `scripts/test_62g_all_types_perceus_rc_optimality.py` | `zed/selfhost/tooling/py_migrated/tests_s1/test_62g_all_types_perceus_rc_optimality.zed` | `perceus_rc_elf_analyzer.zed`, `perceus_rc_probe_catalog.zed`, `text_scan_util.zed` | `test_62g_all_types_perceus_rc_optimality [--quick] [--probe <id>] [--stage1 <path>] [--report-json <path>]` |
| `scripts/test_w192_64_macos_codesign_jit.py` | `zed/selfhost/tooling/py_migrated/tests_s1/test_w192_64_macos_codesign_jit.zed` | `macos_codesign_verifier.zed`, `text_scan_util.zed` | `test_w192_64_macos_codesign_jit [--repo-root <path>] [--tmp-dir <path>]` |
| *(New CI Gate — `w227_05`)* | `zed/selfhost/tooling/check_zero_python.zed` | `zero_python_logic.zed`, `text_scan_util.zed` | `check_zero_python [--root <path>] [--json] [--self-test]` |
| *(Unified Self-Test Suite)* | `zed/selfhost/tooling/py_migrated/tests_s1/run_all_tests.zed` | `run_all_tests.zed` (`PortCaps = []`) | `run_all_tests` (pure-Zed RTG self-test exercising all migrated validators and RED->GREEN controls) |

Shared OS/FS/process I/O boundary (thin `s1_gap_*` / `rt_os` wrapper used strictly by driver entrypoints):
- `zed/selfhost/tooling/py_migrated/tests_s1/s1_proc_fs_io.zed`

## 2. Preserved Assertions, Edge Cases & RED->GREEN Negative Controls

1. **`build_all_4_standalone_bins.zed` (`standalone_4bins_rules.zed` + `standalone_4bins_audit.zed`):**
   - Full 4-binary specification (`zedc`, `zedc-cross`, `zedi`, `zedsh`), 12 canonical ZABI v1 plugin stems (8 backend + 4 OS), and 3 required ZABI v1 export symbols (`__zed_zabi_v1_manifest`, `__zed_zabi_v1_init`, `__zed_zabi_v1_dispatch`).
   - Hard `--zero-c-shim` linker validation (`ld.lld` / `ld` only; rejects `gcc`, `clang`, `-lc`, `crt*.o`, `zed_rt_shim.o`, while allowing benign directory paths like `/work/x-libc/app.o`).
   - Static ELF64 audit (no `PT_INTERP`, no `NEEDED`, no undefined libc symbols, defined `_start` + pure-Zed runtime symbols, zero forbidden C-shim/libc symbols).
   - Strict `nm` defined-symbol separation per binary with inert `zedc_full_target_types__*` metadata allowlist and RED negative control on leaked forbidden symbols (e.g. `emit_kintex7_bitstream`).
   - Lexical Zed import scanner (comment-stripping S510), `@foreign("c", ...)` scanner, 13-channel installer `/bin/lib` path guard, `.zed` style checker, CLI flag mutual-exclusion checks, and `zedpl.build_all_4_standalone_bins.dry_run.v1` JSON schema renderer.
2. **`export_standalone_coreutils.zed` (`coreutils_export_templates.zed` + `coreutils_export_plan.zed`):**
   - Complete template generation (`zed.toml`, `zed.manifest`, `README.md`, `.gitignore`, `src/zed.manifest`, `src/vendor/zed.manifest`, `scripts/build_all.sh`, and 15 CLI bin wrappers).
   - Pure-Zed SHA-256 (`crypto.primitives.sha256`) file & deterministic plan digest calculation verified against NIST test vector (`sha256("abc")`).
   - Required `ZedPL` branding check + zero forbidden legacy-brand token scan (including RED->GREEN negative control).
   - Transitive `import` vendor-closure discovery, `--dry-run`, and `--json` summary emission.
3. **`test_62g_all_types_perceus_rc_optimality.zed` (`perceus_rc_elf_analyzer.zed` + `perceus_rc_probe_catalog.zed`):**
   - Complete 22-probe catalog (`P1`..`P22`), 7 `rt_core` runtime units, and 26 raw-intrinsic zero-box ABI units (`0` `s1_box_alloc` and `0` compiler `s1_rc_dup`).
   - ELF64 relocation parser (`readelf -r -W`) attributing relocations to defining functions (`readelf -s -W`), separating `__zed_portcaps_init` from non-init kernel relocations.
   - `objdump -d` loop-body `s1_rc_drop` analyzer distinguishing hot back-edge loop-body drops from post-loop epilogue drops.
   - `check_kernel_expectation` RED->GREEN verification for `max_s1_rc_dup`, `max_s1_rc_drop`, `max_s1_box_alloc`, `max_loop_rc_drop`, and `min_loop_count`.
4. **`test_w192_64_macos_codesign_jit.zed` (`macos_codesign_verifier.zed`):**
   - Full 64-bit LE Mach-O builder (`__TEXT` + `__LINKEDIT` + optional `LC_CODE_SIGNATURE`) and `LC_CODE_SIGNATURE` 16-byte alignment & bounds validator.
   - Pure-Zed `CSMAGIC_EMBEDDED_SIGNATURE` SuperBlob + `CodeDirectory` (v0x20400) + slot `-5` entitlements SHA-256 + 4096-byte code-page SHA-256 verifier (`crypto.primitives.sha256`).
   - `execSegFlags == 0x0001` (JIT-free AOT, `CS_EXECSEG_ALLOW_UNSIGNED` cleared) vs `0x0051` (full JIT `zedi`/`zedsh`), `cs_flags == 0x00020002` (adhoc + hardened runtime), and poisoned Apple/Xcode CLI tool list (`codesign`, `codesign_allocate`, `xcode-select`, `xcrun`, `clang`, `ld64`).
   - Negative-control tampered byte detection (RED->GREEN).
5. **`check_zero_python.zed` (`zero_python_logic.zed`):**
   - Walks repository tree (skipping `.git`, `target`, `build`, `node_modules`, `.venv`, `__pycache__`), classifies `.py` / `.pyi` / `.pyw` files, emits human or JSON report, returns exit code `0` iff `0` Python files exist, and includes `--self-test` RED->GREEN negative control.

## 3. Verification Log (`s1_v25`)

All 16 new `.zed` files passed `s1_v25 fmt --check`, `s1_v25 check`, and all code hygiene gates (`<= 500` lines, `<= 110` chars/line, `<= 80` lines/fn, `PortCaps = []` on all 10 pure submodules, `0` forbidden branding tokens, `0` machine-path leaks, `0` `.py` files added/modified):

```text
s1_v25 --version:
  zed-stage1 0.9.0 (commit unknown, pure-zed x86_64-linux-elf64)

[fmt_rc=0 check_rc=0] zed/selfhost/tooling/check_zero_python.zed
  ok: functions=861 structs=193 consts=946 blocks=10527 insts=55937 cryptosafe=0 main=true
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/text_scan_util.zed
  ok: functions=44 structs=1 consts=67 blocks=515 insts=2243 cryptosafe=0 main=false
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/s1_proc_fs_io.zed
  ok: functions=849 structs=191 consts=945 blocks=10367 insts=55046 cryptosafe=0 main=false
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/zero_python_logic.zed
  ok: functions=53 structs=3 consts=67 blocks=635 insts=2896 cryptosafe=0 main=false
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/standalone_4bins_rules.zed
  ok: functions=64 structs=3 consts=67 blocks=700 insts=3481 cryptosafe=0 main=false
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/standalone_4bins_audit.zed
  ok: functions=80 structs=5 consts=67 blocks=1191 insts=5575 cryptosafe=0 main=false
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/build_all_4_standalone_bins.zed
  ok: functions=892 structs=195 consts=946 blocks=11148 insts=59078 cryptosafe=0 main=true
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/coreutils_export_templates.zed
  ok: functions=56 structs=1 consts=67 blocks=583 insts=2830 cryptosafe=0 main=false
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/coreutils_export_plan.zed
  ok: functions=142 structs=6 consts=90 blocks=1115 insts=7153 cryptosafe=65 main=false
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/export_standalone_coreutils.zed
  ok: functions=955 structs=196 consts=969 blocks=11073 insts=60659 cryptosafe=65 main=true
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/perceus_rc_elf_analyzer.zed
  ok: functions=58 structs=8 consts=67 blocks=851 insts=3740 cryptosafe=0 main=false
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/perceus_rc_probe_catalog.zed
  ok: functions=57 structs=4 consts=67 blocks=580 insts=3126 cryptosafe=0 main=false
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/test_62g_all_types_perceus_rc_optimality.zed
  ok: functions=880 structs=201 consts=946 blocks=10810 insts=57884 cryptosafe=0 main=true
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/macos_codesign_verifier.zed
  ok: functions=136 structs=5 consts=104 blocks=1275 insts=7793 cryptosafe=65 main=false
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/test_w192_64_macos_codesign_jit.zed
  ok: functions=947 structs=195 consts=986 blocks=11198 insts=61115 cryptosafe=65 main=true
[fmt_rc=0 check_rc=0] zed/selfhost/tooling/py_migrated/tests_s1/run_all_tests.zed
  ok: functions=238 structs=23 consts=104 blocks=2957 insts=16592 cryptosafe=65 main=true

s1_v25 emit-obj:
  [emit-obj rc=0] run_all_tests.zed -> 708936 bytes x86_64 ELF64 object
  [emit-obj rc=0] check_zero_python.zed -> 2754968 bytes x86_64 ELF64 object
```
