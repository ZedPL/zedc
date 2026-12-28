# Wave 227.08 — Zero-Python Migration Manifest (Tests Shard 4 of 4)

**Shard:** `w227_08_py_to_zed_tests_shard4`
**Target Directory:** `zed/selfhost/tooling/py_migrated/tests_s4/`
**Compiler Gate:** `s1_v25 check` (`rc=0` on 13/13 `.zed` files) & `s1_v25 emit-obj` (`rc=0` on 5/5 entrypoints)
**Legacy `.py` Cutover Status:** Preserved untouched in this parallel shard (atomic final cutover commit will flip CI callers and `git rm` legacy `.py` files once all 8 shards pass).

## 1. Original Python -> Pure-Zed Replacement Mapping

| Original Legacy `.py` | Pure-Zed Replacement Modules (`tests_s4/`) | Pure `PortCaps = []` Submodules | CLI Invocation |
| --- | --- | --- | --- |
| `scripts/emit_cross_target_rt_objs.py` | `emit_cross_target_rt_objs.zed` | `cross_rt_obj_spec.zed`, `cross_rt_elf64.zed`, `cross_rt_coff64.zed`, `cross_rt_macho_coff.zed` | `emit_cross_target_rt_objs --target <target_id> --out-dir <dir> [--emit-sys-stubs]` |
| `scripts/test_62e_export_standalone_coreutils.py` | `test_62e_export_standalone_coreutils.zed` | `coreutils_export_gate.zed` | `test_62e_export_standalone_coreutils [--repo-root <dir>] [--exporter <bin>] [--compiler <bin>] [--self-test-only]` |
| `scripts/test_audit_57r_w10_w11_w21_l128.py` | `test_audit_57r_w10_w11_w21_l128.zed` | `audit_57r_w10_w11_w21.zed`, `audit_57r_l128_lean.zed` | `test_audit_57r_w10_w11_w21_l128 [--repo-root <dir>] [--compiler <bin>] [--suite all\|w10\|w11\|w21\|l128] [--self-test-only]` |
| `scripts/tests/test_w177_31_rt_perceus_rc_elision_gate.py` | `test_w177_31_rt_perceus_rc_elision_gate.zed` | `w177_31_perceus_rc_gate.zed` | `test_w177_31_rt_perceus_rc_elision_gate [--repo-root <dir>] [--compiler <bin>] [--readelf <bin>] [--self-test-only]` |
| *(Unified RTG Self-Test Runner)* | `run_all_tests.zed` | `run_all_tests.zed` (`PortCaps = []`) | `s1_v25 check zed/selfhost/tooling/py_migrated/tests_s4/run_all_tests.zed` & native `run_all_tests` (`rc=0`) |

## 2. Preserved Coverage & RED->GREEN Negative Controls

1. **`emit_cross_target_rt_objs`**:
   - Shared Z20a ABI constants (`ZEDBI_TAG_HI40`, `ST_ARGC_OFF`, `BSS_TOTAL_SIZE`), exact 72-byte `.data` (`g_z13_empty_arr` + `g_z13_empty_str`), 24 direct Linux `x86_64 -> asm-generic` syscall mappings, macOS `libSystem.B.tbd` v4 stub, Windows `kernel32.def`/`ws2_32.def`/`bcrypt.def` stubs.
   - ELF64 `ET_REL` (`aarch64-linux`, `riscv64-linux`), Mach-O 64 `MH_OBJECT` (`x86_64-macos`, `aarch64-macos`), and COFF64 `.obj` (`x86_64-windows`, `aarch64-windows`) emitters for `zed_start.o`, `z20a_prims.o`, and `z20a_bi_trampolines.o`.
   - Negative controls: corrupted ELF/Mach-O magic fails structural audit, unsupported target returns `#unsupportedTarget`, invalid CLI flags return non-empty error.
2. **`test_62e_export_standalone_coreutils`**:
   - Dry-run read-only/determinism (`plan_sha256`), all 12 `EXPECTED_BINS`, required exported files/dirs/vendor modules, `zed.toml` & `README.md` `ZedPL` branding validation, `build_all.sh --help` & `--check-only` validation, clobber protection without `--force` and `.git/HEAD` preservation + stale cleanup with `--force`.
   - Negative controls: dynamic case-insensitive forbidden legacy branding scanner detects line-numbered violation (`README.md:1`), clobber without `--force` fails closed, non-deterministic or incomplete dry-run plans fail closed.
3. **`test_audit_57r_w10_w11_w21_l128`**:
   - W10 slow-download (`>= 2800ms`, 1 download, 0 aborts, loading badge, no `E_TIMEOUT`, `Hello, Zed!`) & HTTP 503 + Retry recovery validation.
   - W11 strict CSP HTML & `firebase.json` validation (`<script src="api.js" defer></script>`, zero inline `<script>` / `on*=` handlers, no `'unsafe-inline'` in `script-src`) plus inline `<script>` negative control.
   - W21 `build_api_docs.sh` atomic swap, stale cleanup, zero `.stage.`/`.old.` leftovers, and negative controls for missing input & unwritable `--out` preserving sentinel.
   - L128/L141/L142 Lean 4 scanner: all 18 adversarial bypass fixtures (`//-`, `'α'`, `'😀'`, `dbg_trace`/`println!`/`throwError` bare & sandwich, `import Lean`/`«Lean»`/`«Init»`/`import all`/`meta import`, `«decide» +native`, L141 2000/500 deep nesting), L142 5000x `{"` linear-time fixture (`< 2000ms`), and clean `import Init` positive control.
4. **`test_w177_31_rt_perceus_rc_elision_gate`**:
   - Pure `readelf -r` relocation parser tracking `s1_rc_dup`, `s1_rc_drop`, `s1_int_drop`, `s1_box_alloc` (ignoring `s1_rc_drop_tagged` and stripping `@version`).
   - All 6 `RUNTIME_CASES` and 5 `USER_CASES` with exact `RelocBounds` and Zed program sources.
   - Negative controls: exact 6-entry `readelf -r` unit test passes `ok_bounds` (`0` violations) and fails `tight_bounds` with exact `3` violations.

## 3. Verification Summary

| File | LOC (`<=500`) | Max Col (`<=110`) | Max Fn (`<=80`) | `PortCaps = []` | `s1_v25 check` | `s1_v25 emit-obj` |
| --- | ---: | ---: | ---: | :---: | :---: | :---: |
| `audit_57r_l128_lean.zed` | 230 | 110 | 66 | Yes | PASS (`rc=0`) | library |
| `audit_57r_w10_w11_w21.zed` | 220 | 109 | 42 | Yes | PASS (`rc=0`) | library |
| `coreutils_export_gate.zed` | 308 | 107 | 43 | Yes | PASS (`rc=0`) | library |
| `cross_rt_coff64.zed` | 240 | 107 | 41 | Yes | PASS (`rc=0`) | library |
| `cross_rt_elf64.zed` | 446 | 109 | 51 | Yes | PASS (`rc=0`) | library |
| `cross_rt_macho_coff.zed` | 336 | 106 | 56 | Yes | PASS (`rc=0`) | library |
| `cross_rt_obj_spec.zed` | 318 | 100 | 56 | Yes | PASS (`rc=0`) | library |
| `emit_cross_target_rt_objs.zed` | 113 | 105 | 33 | Driver | PASS (`rc=0`) | PASS (459,088 B) |
| `run_all_tests.zed` | 173 | 98 | 67 | Yes | PASS (`rc=0`) | PASS (731,088 B) |
| `test_62e_export_standalone_coreutils.zed` | 125 | 106 | 41 | Driver | PASS (`rc=0`) | PASS (152,768 B) |
| `test_audit_57r_w10_w11_w21_l128.zed` | 160 | 108 | 49 | Driver | PASS (`rc=0`) | PASS (100,104 B) |
| `test_w177_31_rt_perceus_rc_elision_gate.zed` | 153 | 109 | 45 | Driver | PASS (`rc=0`) | PASS (209,496 B) |
| `w177_31_perceus_rc_gate.zed` | 318 | 102 | 42 | Yes | PASS (`rc=0`) | library |
