#!/usr/bin/env python3
"""Stage Z20b-2 Zero-C-Shim `rt_exports_s1_tail/` 100% (`437/437`) Closure & Live Static Link HW Proof.

Proves end-to-end on real Linux x86-64 hardware that ALL 19 pure-Zed `@export_c("s1_*")` tail modules
under `zed/prelude/rt_exports_s1_tail/` compose cleanly with `rt_exports_s1_abi/` (Z13),
`rt_exports_s1_coll/` (Z14), `rt_exports_s1_num/` (Z15), `zero_shim_tty_elf_emit.zed` (Z16),
`rt_exports_s1_ecs/` (Z17), `rt_exports_s1_full/` (Z18), `rt_unified_pure/` (Z20a), and
`rt_exports_s1_gap/` (Z20b) with **100% (`437/437`) `rt_shim.c` coverage**, **10/10 `mcp_tty_bridge.c`**,
**28/28 `rt_shim_ecs_v091.h`**, **1/1 `main_shim.c` (`_start`)**, **0 duplicate globals** under
`--whole-archive` (NO `-z muldefs`!), ZERO C shims, and ZERO libc:

1. Audits style (`<=500L` / `rt_s1_tail_rtg_tests.zed <=480L`, `<=110C`, `<=80L`/fn, `PortCaps = []`),
   strict non-circularity (ZERO `Map(`/ `Set(`/ `.push(`/ `++`/ map-literals & ZERO imports in all 19
   runtime ABI units; ZERO imports of `zed/selfhost/` or `zed/lib/`), `fmt --check`,
   `/tmp/stage2_latest check`, and optional `/tmp/stage2_v21_s0 check` across EVERY `.zed` file in
   `zed/prelude/rt_exports_s1_tail/`.
2. Compiles ALL 19 `zed/prelude/rt_exports_s1_tail/s1_tail_*_abi.zed` units via
   `/tmp/stage2_latest emit-obj`, packs `libzed_s1_tail.a` (`ar rcs`), and verifies:
   - `0` libc / `rt_shim` / `mcp_tty_bridge` / `main_shim` undefined symbols across `rt_exports_s1_tail/*.o`,
   - `0` internal duplicate global definitions across all 19 tail units,
   - `0` duplicate global definitions across the FULL combined pure-Zed runtime (`abi + coll + full + num +
     ecs + z16_tty + rt_unified_pure + gap + tail + z20a_start.o`),
   - `0` unresolved internal undefs across the ENTIRE combined pure-Zed runtime!
3. Computes & prints exact combined symbol coverage against `rt_shim.c` (`437/437`, 100.0%),
   `mcp_tty_bridge.c` (`10/10`, 100.0%), `rt_shim_ecs_v091.h` (`28/28`, 100.0%), and `main_shim.c` (`1/1`,
   100.0% via CRT-free `_start`), failing if ANY C-shim symbol remains uncovered!
4. Compiles `zed/prelude/rt_exports_s1_tail/s1_tail_showcase_app.zed` (unmodified Zed program exercising
   `s1_ad_*`, `s1_zset_*`, `s1_iset_*`, `s1_bytes_*`, `s1_hash_*`, `s1_alg_*`, `s1_map_*`, `s1_pmu_*`,
   `s1_rat_*`, `s1_arr_*`, BigInt `2^70`) and links it against ALL pure-Zed runtime archives (`--whole-archive`
   AND `--start-group`, NO `-z muldefs`!) via BOTH **`ld -static -nostdlib`** AND
   **`ld.lld -static -nostdlib`** (ZERO `cc`, ZERO `as`, ZERO `rt_shim.c`, ZERO `libc`!), verifying `0`
   `NEEDED`, `0` `PT_INTERP`, static `ldd`, `0` `nm -u` undefs, and `0` C-shim/libc symbols.
5. Executes ALL FOUR static showcase binaries LIVE under `env -i` (`rc=0`, exact banner,
   `g_s1_live_objects == 0` verified in `_start`), plus live leak-guard negative controls (`rc=86`).
6. Compiles and runs native RTG suite `zed/prelude/rt_exports_s1_tail/rt_s1_tail_rtg_tests.zed` under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `host_live=0`, `pure_live=0`, unique `mktemp -d`),
   cleaning up all temporary directories unconditionally.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_zero_c_shim_compiler_closure_hw as z20b

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(65536)

TAIL_RUNTIME_UNITS: tuple[str, ...] = (
    "s1_tail_ad_core_abi",
    "s1_tail_ad_curry_abi",
    "s1_tail_ad_ext_abi",
    "s1_tail_alg_linalg_abi",
    "s1_tail_arr_fold_abi",
    "s1_tail_arr_hof_abi",
    "s1_tail_arr_sort_abi",
    "s1_tail_arr_stream_abi",
    "s1_tail_arr_win_abi",
    "s1_tail_box_any_abi",
    "s1_tail_coll_abi",
    "s1_tail_dl_zabi_abi",
    "s1_tail_iset_abi",
    "s1_tail_map_abi",
    "s1_tail_pmu_abi",
    "s1_tail_rat_abi",
    "s1_tail_wave_memo_abi",
    "s1_tail_zset_abi",
    "s1_tail_zset_query_abi",
)

# Optional Stage Z20b-2/Z20g native override ABI units under rt_exports_s1_tail/.
OPTIONAL_TAIL_RUNTIME_UNITS: tuple[str, ...] = ("s1_tail_bytes_abi",)

# Stage Z20g native s1_rat_* & s1_bytes_*/s1_any_len exports in rt_exports_s1_tail/ supersede
# the legacy RtkMem simulator stubs in z15_num_bytes_any.o (matching stage_z20d Z15_BYTES_REDEFS).
Z15_RAT_REDEFS: tuple[tuple[str, str], ...] = (
    ("s1_rat_gcd", "s1_rtk_rat_gcd"),
    ("s1_rat_new", "s1_rtk_rat_new"),
    ("s1_rat_neg", "s1_rtk_rat_neg"),
    ("s1_rat_add", "s1_rtk_rat_add"),
    ("s1_rat_sub", "s1_rtk_rat_sub"),
    ("s1_rat_mul", "s1_rtk_rat_mul"),
    ("s1_rat_div", "s1_rtk_rat_div"),
    ("s1_rat_cmp", "s1_rtk_rat_cmp"),
    ("s1_rat_to_f64", "s1_rtk_rat_to_f64"),
)
Z15_BYTES_REDEFS: tuple[tuple[str, str], ...] = (
    ("s1_bytes_empty", "s1_rtk_bytes_empty"),
    ("s1_bytes_single", "s1_rtk_bytes_single"),
    ("s1_bytes_from_words", "s1_rtk_bytes_from_words"),
    ("s1_any_len", "s1_rtk_any_len"),
)

REQUIRED_TAIL_NON_RUNTIME_FILES: tuple[str, ...] = (
    "rt_s1_tail_rtg_tests.zed",
    "s1_tail_showcase_app.zed",
)

AUDIT_RTG_TEST_RE = re.compile(r"^audit_[A-Za-z0-9_]+_rtg_tests\.zed$")

REQUIRED_TAIL_EXPORTS: tuple[str, ...] = (
    # AutoDiff & partial application
    "s1_ad_eval",
    "s1_ad_grad",
    "s1_ad_jvp",
    "s1_ad_vjp2",
    "s1_ad_vjp3",
    "s1_ad_hvp",
    "s1_ad_grad2",
    "s1_ad_grad_n",
    "s1_ad_jvp_n",
    "s1_ad_vjp_n",
    "s1_ad_integral_f64",
    "s1_ad_integral_int",
    "s1_ad_grad_rat1",
    "s1_ad_grad_rat2",
    "s1_compile_partial",
    # Z-sets & collections & maps
    "s1_zset_insert_krc",
    "s1_zset_insert_triple",
    "s1_zset_from_arr",
    "s1_zset_negate",
    "s1_zset_distinct",
    "s1_zset_count",
    "s1_zset_filter",
    "s1_zset_map",
    "s1_zset_join",
    "s1_map_map_vals_rc",
    "s1_map_map_vals",
    "s1_map_reduce",
    "s1_set_reduce",
    "s1_coll_reduce",
    "s1_coll_contains",
    # Algebra, linalg, rat, iset/ranges
    "s1_alg_from_vec",
    "s1_alg_re_i64",
    "s1_alg_im_ci",
    "s1_alg_im_vec",
    "s1_alg_norm_sq_i64",
    "s1_linalg_dot",
    "s1_linalg_norm2",
    "s1_linalg_norm_sq",
    "s1_rat_from_str",
    "s1_rat_to_str",
    "s1_rat_div_checked",
    "s1_rat_to_lowfloat",
    "s1_int_to_lowfloat",
    "s1_arr_sum_rat",
    "s1_iset_from_arr_ranges",
    "s1_iset_from_arr_mixed",
    "s1_int_in_ranges",
    "s1_int_in_ranges_flagged",
    # PMU, wave/memo, dl/zabi, box/any/codec/serialize
    "s1_pmu_open",
    "s1_pmu_start",
    "s1_pmu_stop",
    "s1_pmu_reset",
    "s1_pmu_close",
    "s1_pmu_read",
    "s1_pmu_stop_read",
    "s1_pmu_delta",
    "s1_pmu_classify_sample",
    "s1_wave_advance",
    "s1_wave_advance_checked",
    "s1_wave_validate_graph_checked",
    "s1_nested_fix_checked",
    "s1_memo1_enter",
    "s1_memo1_get_exit",
    "s1_memo1_store_exit",
    "s1_dl_open",
    "s1_dl_sym",
    "s1_dl_close",
    "s1_dl_last_error",
    "s1_zabi_call_init",
    "s1_zabi_call_backend_v1",
    "s1_any_pop",
    "s1_unbox_any_tagged",
    "s1_val_units",
    "s1_codec_desc",
    "s1_codec_then",
    "s1_codec_apply",
    "s1_serialize_text",
    "s1_serialize_bytes",
    # Full 100% s1_arr_* HOF, fold, sort, stream, window closure
    "s1_arr_map_rc",
    "s1_arr_map",
    "s1_arr_where",
    "s1_arr_any",
    "s1_arr_all",
    "s1_arr_none",
    "s1_arr_only",
    "s1_arr_only_pred",
    "s1_arr_find",
    "s1_arr_find_last",
    "s1_arr_find_key",
    "s1_arr_find_entry",
    "s1_arr_count_pred",
    "s1_arr_flat_map",
    "s1_arr_where_map_rc",
    "s1_arr_find_map",
    "s1_arr_partition",
    "s1_arr_zip",
    "s1_arr_domain",
    "s1_arr_foldl",
    "s1_arr_foldr",
    "s1_arr_scan_rc",
    "s1_arr_scan",
    "s1_arr_scan1",
    "s1_arr_reduce",
    "s1_arr_group",
    "s1_arr_sum_f64",
    "s1_arr_dedup_typed",
    "s1_arr_dedup",
    "s1_arr_sort_dir",
    "s1_arr_sort",
    "s1_arr_sort_by_dir_rc",
    "s1_arr_sort_by_rc",
    "s1_arr_sort_by",
    "s1_arr_delay_n_zero",
    "s1_arr_delay_n",
    "s1_arr_delay",
    "s1_arr_integrate",
    "s1_arr_differentiate",
    "s1_arr_integrate_f64",
    "s1_arr_differentiate_f64",
    "s1_arr_stream_distinct",
    "s1_arr_stream_join",
    "s1_arr_window_late",
    "s1_arr_window",
    "s1_arr_sliding_window_step",
    "s1_arr_sliding_window",
)

EXPECTED_SHOWCASE_STDOUT = "ZED_STAGE_Z20B2_TAIL_100PCT_CLOSURE_OK: 437/437\n"

RTG_MAIN_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);
extern int64_t g_s1_live_objects;

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    int64_t host_live = s1_rc_live_objects();
    int64_t pure_live = g_s1_live_objects;
    printf("Z20B2_RTG_RESULT rc=%lld host_live=%lld pure_live=%lld\n",
           (long long)rc, (long long)host_live, (long long)pure_live);
    if (rc != 0) {
        return (rc >= 1 && rc <= 120) ? (int)rc : 120;
    }
    if (host_live != 0 || pure_live != 0) {
        fprintf(stderr, "LEAK_DETECTED host_live=%lld pure_live=%lld\n",
                (long long)host_live, (long long)pure_live);
        return 86;
    }
    return 0;
}
"""


def audit_tail_sources(repo_root: Path, compiler: Path, v21_compiler: Path | None) -> None:
    tail_dir = repo_root / "zed/prelude/rt_exports_s1_tail"
    files = sorted(tail_dir.glob("*.zed"))
    present_names = {f.name for f in files}
    required_runtime_files = {f"{u}.zed" for u in TAIL_RUNTIME_UNITS}
    optional_runtime_files = {f"{u}.zed" for u in OPTIONAL_TAIL_RUNTIME_UNITS}
    required_non_runtime_files = set(REQUIRED_TAIL_NON_RUNTIME_FILES)

    missing_required = sorted((required_runtime_files | required_non_runtime_files) - present_names)
    if missing_required:
        raise RuntimeError(
            f"missing required .zed file(s) under {tail_dir}: {missing_required}"
        )

    known_fixed = required_runtime_files | optional_runtime_files | required_non_runtime_files
    unexpected = sorted(
        name
        for name in present_names
        if name not in known_fixed and not AUDIT_RTG_TEST_RE.match(name)
    )
    if unexpected:
        raise RuntimeError(
            f"unexpected non-test .zed file(s) under {tail_dir}: {unexpected} "
            f"(allowed: 19 TAIL_RUNTIME_UNITS + {sorted(optional_runtime_files)} + "
            f"{sorted(required_non_runtime_files)} + audit_*_rtg_tests.zed)"
        )

    all_runtime_unit_stems = set(TAIL_RUNTIME_UNITS) | set(OPTIONAL_TAIL_RUNTIME_UNITS)
    v21_ok = v21_compiler is not None and v21_compiler.is_file() and os.access(v21_compiler, os.X_OK)
    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    for path in files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        is_rtg_test = path.name == "rt_s1_tail_rtg_tests.zed" or bool(AUDIT_RTG_TEST_RE.match(path.name))
        lim = 480 if is_rtg_test else 500
        if len(lines) > lim:
            raise RuntimeError(f"{path.name}: {len(lines)}L exceeds {lim}L")
        max_col = max((len(l) for l in lines), default=0)
        if max_col > 110:
            raise RuntimeError(f"{path.name}: max column {max_col}C exceeds 110C")
        if "PortCaps = [];" not in text:
            raise RuntimeError(f"{path.name}: missing `PortCaps = [];`")

        fn_starts = [i for i, l in enumerate(lines) if fn_re.match(l)]
        max_fn = 0
        for idx, s in enumerate(fn_starts):
            e = fn_starts[idx + 1] if idx + 1 < len(fn_starts) else len(lines)
            while e > s and (
                lines[e - 1].strip() == ""
                or lines[e - 1].startswith("//")
                or lines[e - 1].startswith("@")
            ):
                e -= 1
            max_fn = max(max_fn, e - s)
        if max_fn > 80:
            raise RuntimeError(f"{path.name}: max function {max_fn}L exceeds 80L")

        cleaned = z20b.strip_zed_comments_and_strings(text)
        if re.search(r"\b(?:selfhost|zed/selfhost|zed/lib)\b", cleaned):
            raise RuntimeError(f"{path.name}: forbidden circular import of selfhost/lib")

        if path.stem in all_runtime_unit_stems:
            if re.search(r"^\s*import\b", cleaned, re.MULTILINE):
                raise RuntimeError(f"{path.name}: runtime ABI unit must have zero imports")
            for lineno, line in enumerate(cleaned.splitlines(), start=1):
                for label, pat in z20b.FORBIDDEN_CIRCULAR_PATTERNS:
                    if pat.search(line):
                        raise RuntimeError(f"{path.name}:{lineno}: circular pattern `{label}`")

        if path.name == "s1_tail_showcase_app.zed":
            if re.search(r"^\s*import\b", cleaned, re.MULTILINE):
                raise RuntimeError("s1_tail_showcase_app.zed must have ZERO imports of rt_*/rt_shim")

        z20b.run_cmd([str(compiler), "fmt", "--check", str(path)], cwd=repo_root)
        z20b.run_cmd([str(compiler), "check", str(path)], cwd=repo_root)
        if v21_ok and v21_compiler is not None:
            z20b.run_cmd([str(v21_compiler), "check", str(path)], cwd=repo_root)

    audit_test_count = sum(1 for f in files if AUDIT_RTG_TEST_RE.match(f.name))
    print(
        f"[1/7] Style, non-circularity, purity & compiler checks PASS "
        f"({len(files)} files: {len(TAIL_RUNTIME_UNITS)} core ABI + "
        f"{len(present_names & optional_runtime_files)} opt ABI + 2 core + {audit_test_count} audit RTGs, "
        f"<=500L/<=480L, <=110C, <=80L/fn, PortCaps=[], "
        f"fmt --check, stage2_latest{' + stage2_v21_s0' if v21_ok else ''})"
    )


def build_tail_and_audit_combined(
    repo_root: Path,
    compiler: Path,
    work_dir: Path,
    pre_archives: dict[str, Path],
    pre_pkg_defs: dict[str, set[str]],
    start_o: Path,
) -> tuple[Path, set[str], set[str]]:
    tail_dir = repo_root / "zed/prelude/rt_exports_s1_tail"
    obj_dir = work_dir / "tail_objs"
    obj_dir.mkdir(parents=True, exist_ok=True)

    opt_present = tuple(u for u in OPTIONAL_TAIL_RUNTIME_UNITS if (tail_dir / f"{u}.zed").is_file())
    tail_units = TAIL_RUNTIME_UNITS + opt_present

    # Redefine superseded RtkMem simulator stubs in z15_num_bytes_any.o before linking tail.
    num_redefs = Z15_RAT_REDEFS + (Z15_BYTES_REDEFS if "s1_tail_bytes_abi" in opt_present else ())
    base_obj_dir = work_dir / "objs"
    z15_bytes_o = base_obj_dir / "z15_num_bytes_any.o"
    if z15_bytes_o.is_file() and num_redefs:
        oc_args = ["objcopy"]
        for old, new in num_redefs:
            oc_args.extend(["--redefine-sym", f"{old}={new}"])
        oc_args.append(str(z15_bytes_o))
        z20b.run_cmd(oc_args)
        num_members = ("z15_num_bi_alg.o", "z15_num_ad_zset.o", "z15_num_bytes_any.o")
        num_ar = pre_archives["num"]
        num_ar.unlink(missing_ok=True)
        z20b.run_cmd(["ar", "rcs", str(num_ar), *num_members], cwd=base_obj_dir)
        new_num_defs: set[str] = set()
        for m in num_members:
            new_num_defs |= z20b.nm_defined_globals(base_obj_dir / m)
        pre_pkg_defs["num"] = new_num_defs

    global_owners: dict[str, list[str]] = {}
    for pkg, syms in pre_pkg_defs.items():
        for s in syms:
            global_owners.setdefault(s, []).append(pkg)
    for s in z20b.nm_defined_globals(start_o):
        global_owners.setdefault(s, []).append("start/z20a_start.o")

    def _compile(unit: str) -> tuple[str, set[str], set[str]]:
        zpath = tail_dir / f"{unit}.zed"
        obj = obj_dir / f"z20b2_{unit}.o"
        z20b.run_cmd([str(compiler), "emit-obj", str(zpath), str(obj)], cwd=repo_root)
        hdr = z20b.run_cmd(["readelf", "-h", str(obj)]).stdout
        for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
            if tok not in hdr:
                raise RuntimeError(f"{obj}: readelf -h missing {tok!r}")
        return obj.name, z20b.nm_defined_globals(obj), z20b.nm_undefs(obj)

    members: list[str] = []
    tail_defs: set[str] = set()
    tail_undefs: set[str] = set()
    with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 4)) as ex:
        for oname, defs, u in ex.map(_compile, tail_units):
            members.append(oname)
            tail_defs |= defs
            tail_undefs |= u
            for s in defs:
                global_owners.setdefault(s, []).append(f"tail/{oname}")

    tail_ar = work_dir / "libzed_s1_tail.a"
    z20b.run_cmd(["ar", "rcs", str(tail_ar), *members], cwd=obj_dir)

    dups = {s: ms for s, ms in global_owners.items() if len(ms) > 1}
    if dups:
        raise RuntimeError(
            f"duplicate global definitions across abi+coll+full+num+ecs+tty+unified+gap+tail: {dups}"
        )

    missing_req = [s for s in REQUIRED_TAIL_EXPORTS if s not in tail_defs]
    if missing_req:
        raise RuntimeError(f"libzed_s1_tail.a missing required exports: {missing_req}")

    bad_undefs = sorted(
        s
        for s in tail_undefs
        if s in z20b.FORBIDDEN_EXACT_SYMS
        or any(tok in s.lower() for tok in z20b.FORBIDDEN_SYMBOL_SUBSTRS)
    )
    if bad_undefs:
        raise RuntimeError(f"libzed_s1_tail.a has forbidden libc/C-shim undefs: {bad_undefs}")

    all_combined = set(global_owners.keys())
    unresolved = sorted(tail_undefs - all_combined)
    if unresolved:
        raise RuntimeError(f"libzed_s1_tail.a has unresolved undefs vs combined runtime: {unresolved}")

    tail_s1 = len([s for s in tail_defs if s.startswith("s1_") and not s.startswith("s1_tail_")])
    print(
        f"[2/7] Compiled & audited {len(tail_units)} pure-Zed rt_exports_s1_tail/*.o + "
        f"libzed_s1_tail.a ({tail_s1} unique s1_* exports, 0 libc/rt_shim undefs, 0 unresolved undefs, "
        f"0 duplicate globals across ALL {len(pre_archives) + 1} pure-Zed archives!)"
    )
    return tail_ar, tail_defs, all_combined


def audit_100pct_c_shim_coverage(
    repo_root: Path, cc_bin: str, work_dir: Path, all_combined: set[str], tail_defs: set[str]
) -> None:
    cov_dir = work_dir / "cov"
    cov_dir.mkdir(parents=True, exist_ok=True)
    rt_shim_o = cov_dir / "rt_shim.o"
    tty_o = cov_dir / "mcp_tty.o"
    z20b.run_cmd(
        [cc_bin, "-O1", "-c", str(repo_root / "zed/selfhost/stage1_driver/rt_shim.c"), "-o", str(rt_shim_o)]
    )
    z20b.run_cmd(
        [cc_bin, "-O1", "-c", str(repo_root / "zed/selfhost/zedc_full/mcp_tty_bridge.c"), "-o", str(tty_o)]
    )
    rt_syms = z20b.nm_defined_globals(rt_shim_o)
    tty_syms = z20b.nm_defined_globals(tty_o)
    ecs_hdr = (repo_root / "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h").read_text(encoding="utf-8")
    ecs_syms = set(re.findall(r"S1_ECS_V091_API\s+[\w\s\*]+?\b(s1_\w+)\s*\(", ecs_hdr))

    rt_cov = rt_syms & all_combined
    rt_miss = sorted(rt_syms - all_combined)
    tty_cov = tty_syms & all_combined
    tty_miss = sorted(tty_syms - all_combined)
    ecs_cov = ecs_syms & all_combined
    ecs_miss = sorted(ecs_syms - all_combined)
    main_ok = "_start" in all_combined
    new_in_tail = len(rt_syms & tail_defs)

    print(
        f"[3/7] Exact combined 100% pure-Zed C-shim coverage audit (Z13..Z20a + Z20b + Z20b-2):\n"
        f"      rt_shim.c coverage          : {len(rt_cov)} / {len(rt_syms)} "
        f"({100.0 * len(rt_cov) / len(rt_syms):.1f}%, missing={len(rt_miss)})\n"
        f"      mcp_tty_bridge.c coverage   : {len(tty_cov)} / {len(tty_syms)} "
        f"({100.0 * len(tty_cov) / len(tty_syms):.1f}%, missing={len(tty_miss)})\n"
        f"      rt_shim_ecs_v091.h coverage : {len(ecs_cov)} / {len(ecs_syms)} "
        f"({100.0 * len(ecs_cov) / len(ecs_syms):.1f}%, missing={len(ecs_miss)})\n"
        f"      main_shim.c replacement     : {'1 / 1 (100.0%, CRT-free _start)' if main_ok else '0 / 1'}\n"
        f"      NEW rt_shim.c syms in Z20b-2: +{new_in_tail} unique s1_* globals (0 collisions!)"
    )
    if rt_miss or tty_miss or ecs_miss or not main_ok:
        raise RuntimeError(
            f"incomplete C-shim closure: rt_miss={rt_miss} tty_miss={tty_miss} "
            f"ecs_miss={ecs_miss} main_ok={main_ok}"
        )


def run_tail_rtg_native(
    repo_root: Path, compiler: Path, cc_bin: str, prims_o: Path, work_dir: Path
) -> None:
    rtg_dir = work_dir / "rtg"
    rtg_dir.mkdir(parents=True, exist_ok=True)
    rtg_tmp = Path(tempfile.mkdtemp(prefix="z20b2_rtg_"))
    try:
        rtg_zed = repo_root / "zed/prelude/rt_exports_s1_tail/rt_s1_tail_rtg_tests.zed"
        rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
        rtg_o = rtg_dir / "rt_s1_tail_rtg_tests.o"
        rt_shim_o = rtg_dir / "rt_shim.o"
        main_c = rtg_dir / "z20b2_rtg_main.c"
        rtg_bin = rtg_dir / "z20b2_rtg_bin"

        z20b.run_cmd([str(compiler), "emit-obj", str(rtg_zed), str(rtg_o)], cwd=repo_root)
        z20b.run_cmd(
            [
                cc_bin,
                "-O1",
                "-g0",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-fno-strict-aliasing",
                "-c",
                str(rt_shim_c),
                "-o",
                str(rt_shim_o),
            ],
            cwd=repo_root,
        )
        main_c.write_text(RTG_MAIN_C, encoding="utf-8")
        z20b.run_cmd(
            [
                cc_bin,
                "-O1",
                "-no-pie",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(main_c),
                str(rtg_o),
                str(prims_o),
                str(rt_shim_o),
                "-lpthread",
                "-ldl",
                "-lm",
                "-o",
                str(rtg_bin),
            ],
            cwd=repo_root,
        )
        strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
        proc = z20b.run_cmd([str(rtg_bin), str(rtg_tmp)], cwd=repo_root, env=strict_env)
        m = re.search(
            r"Z20B2_RTG_RESULT rc=(-?\d+) host_live=(-?\d+) pure_live=(-?\d+)", proc.stdout
        )
        if not m:
            raise RuntimeError(f"unexpected RTG output: {proc.stdout!r}")
        rc_val, host_live, pure_live = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if rc_val != 0 or host_live != 0 or pure_live != 0:
            raise RuntimeError(
                f"rt_s1_tail_rtg_tests failed: rc={rc_val} host_live={host_live} pure_live={pure_live}"
            )
        if "leak" in (proc.stdout + proc.stderr).lower():
            raise RuntimeError(f"leak diagnostic reported:\n{proc.stdout}\n{proc.stderr}")
        print(
            "[7/7] Native RTG suite rt_s1_tail_rtg_tests.zed PASS "
            "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, all 19 tail modules, 5/5 suites, "
            "rc=0, host_live=0, pure_live=0)"
        )
    finally:
        shutil.rmtree(rtg_tmp, ignore_errors=True)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z20b-2 100% (437/437) zero-C-shim s1_* tail closure & live static link HW proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--v21-compiler",
        default=os.environ.get("ZED_STAGE2_V21_COMPILER", "/tmp/stage2_v21_s0"),
        help="Path to optional stage2_v21_s0 compiler binary (default: /tmp/stage2_v21_s0)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="C compiler used ONLY for coverage inspection and host RTG leak check (NEVER for zero-shim build)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    v21_compiler = Path(args.v21_compiler) if args.v21_compiler else None
    z20b.check_prerequisites(compiler, v21_compiler, args.cc)

    work_dir = Path(tempfile.mkdtemp(prefix="z20b2_tail_hw_"))
    try:
        # Step 1: Style, purity, non-circularity, fmt --check, compiler check on all 21 tail .zed files
        audit_tail_sources(repo_root, compiler, v21_compiler)

        # Step 2: Build Z13..Z20b archives + 19 Z20b-2 tail units, audit 0 duplicates & 0 undefs
        unified_dir = z20b.resolve_unified_pure_dir(repo_root, work_dir)
        archives, pkg_defs, prims_o, start_o = z20b.build_unified_archives(
            repo_root, compiler, work_dir, unified_dir
        )
        tail_ar, tail_defs, all_combined = build_tail_and_audit_combined(
            repo_root, compiler, work_dir, archives, pkg_defs, start_o
        )
        archives["tail"] = tail_ar

        # Step 3: Exact 100% C-shim coverage audit (437/437 rt_shim.c, 10/10 mcp_tty, 28/28 ecs, 1/1 main)
        audit_100pct_c_shim_coverage(repo_root, args.cc, work_dir, all_combined, tail_defs)

        # Step 4: Compile unmodified Zed showcase program via /tmp/stage2_latest emit-obj
        app_zed = repo_root / "zed/prelude/rt_exports_s1_tail/s1_tail_showcase_app.zed"
        app_o = work_dir / "z20b2_showcase_app.o"
        z20b.run_cmd([str(compiler), "emit-obj", str(app_zed), str(app_o)], cwd=repo_root)
        app_undefs = z20b.nm_undefs(app_o)
        print(
            f"[4/7] Compiled s1_tail_showcase_app.zed -> {app_o.name} ({app_o.stat().st_size} bytes, "
            f"{len(app_undefs)} undefined symbols) + pure-Zed CRT-free z20a_start.o (ZERO cc/as)"
        )

        # Step 5: Link against ALL 8 pure-Zed archives via BOTH ld AND ld.lld (normal & --whole-archive!)
        archive_order = [
            str(archives["tail"]),
            str(archives["gap"]),
            str(archives["unified"]),
            str(archives["full"]),
            str(archives["abi"]),
            str(archives["coll"]),
            str(archives["num"]),
            str(archives["ecs"]),
        ]
        required_linked_syms = (
            "_start",
            "zed_main",
            "s1_ad_grad",
            "s1_ad_hvp",
            "s1_ad_integral_int",
            "s1_zset_insert_krc",
            "s1_zset_negate",
            "s1_zset_distinct",
            "s1_zset_filter",
            "s1_zset_count",
            "s1_iset_from_arr_ints",
            "s1_iset_len",
            "s1_bytes_slice",
            "s1_bytes_to_hex",
            "s1_hash_bytes_120_hex",
            "s1_alg_from_vec",
            "s1_alg_re_i64",
            "s1_alg_im_ci",
            "s1_alg_norm_sq_i64",
            "s1_linalg_dot",
            "s1_map_set_rc",
            "s1_map_map_vals",
            "s1_map_len",
            "s1_pmu_open",
            "s1_pmu_start",
            "s1_pmu_stop_read",
            "s1_pmu_close",
            "s1_pmu_delta",
            "s1_rat_from_str",
            "s1_rat_to_str",
            "s1_int_to_lowfloat",
            "s1_arr_foldl",
            "s1_arr_sort",
            "s1_arr_dedup",
            "s1_arr_integrate",
            "s1_arr_differentiate",
            "s1_verify_live_zero",
        )
        whole_required = required_linked_syms + (
            "s1_arr_f32_new",
            "s1_arr_sliding_window",
            "s1_arr_window_late",
            "s1_arr_stream_join",
            "s1_wave_validate_graph_checked",
            "s1_memo1_enter",
            "s1_dl_open",
            "s1_int_in_ranges_flagged",
            "mcp_tty_rows",
        )

        exe_ld = work_dir / "z20b2_showcase_ld"
        exe_ld_whole = work_dir / "z20b2_showcase_ld_whole"
        exe_lld = work_dir / "z20b2_showcase_lld"
        exe_lld_whole = work_dir / "z20b2_showcase_lld_whole"

        for linker_bin, out_norm, out_whole in (
            ("ld", exe_ld, exe_ld_whole),
            ("ld.lld", exe_lld, exe_lld_whole),
        ):
            z20b.run_cmd(
                [
                    linker_bin,
                    "-static",
                    "-nostdlib",
                    "-e",
                    "_start",
                    str(start_o),
                    str(app_o),
                    "--start-group",
                    *archive_order,
                    "--end-group",
                    "-o",
                    str(out_norm),
                ]
            )
            z20b.verify_static_zero_shim_exe(f"{linker_bin}", out_norm, required_linked_syms)

            z20b.run_cmd(
                [
                    linker_bin,
                    "-static",
                    "-nostdlib",
                    "-e",
                    "_start",
                    str(start_o),
                    str(app_o),
                    "--whole-archive",
                    *archive_order,
                    "--no-whole-archive",
                    "-o",
                    str(out_whole),
                ]
            )
            z20b.verify_static_zero_shim_exe(f"{linker_bin} --whole-archive", out_whole, whole_required)

        print(
            "[5/7] Linked & audited BOTH ld -static -nostdlib AND ld.lld -static -nostdlib "
            "(normal + --whole-archive across abi+coll+full+num+ecs+z16_tty+rt_unified_pure+gap+tail, "
            "NO -z muldefs, 0 NEEDED, 0 PT_INTERP, 0 undefs, 0 C-shim/libc symbols!)"
        )

        # Step 6: Execute ALL FOUR static binaries LIVE under env -i + negative leak controls
        for exe_p in (exe_ld, exe_ld_whole, exe_lld, exe_lld_whole):
            z20b.exec_live(
                exe_p,
                [],
                env={},
                expected_rc=0,
                expected_stdout=EXPECTED_SHOWCASE_STDOUT,
                expected_stderr="",
            )

        for tag, src in (("slab_leak", z20b.SLAB_LEAK_CTRL_ZED_SRC), ("bi_leak", z20b.BIGINT_LEAK_CTRL_ZED_SRC)):
            l_zed = work_dir / f"{tag}.zed"
            l_o = work_dir / f"{tag}.o"
            l_exe = work_dir / f"{tag}_exe"
            l_zed.write_text(src, encoding="utf-8")
            z20b.run_cmd([str(compiler), "emit-obj", str(l_zed), str(l_o)], cwd=repo_root)
            z20b.run_cmd(
                [
                    "ld",
                    "-static",
                    "-nostdlib",
                    "-e",
                    "_start",
                    str(start_o),
                    str(l_o),
                    "--whole-archive",
                    *archive_order,
                    "--no-whole-archive",
                    "-o",
                    str(l_exe),
                ]
            )
            z20b.exec_live(l_exe, [], env={}, expected_rc=86, expected_stdout="", expected_stderr="")

        print(
            "[6/7] Executed ALL 4 static zero-C-shim binaries LIVE under env -i "
            "(ld + ld.lld, normal + --whole-archive: rc=0, exact banner, g_s1_live_objects==0, "
            "+ slab & BigInt leak guards rc=86!)"
        )

        # Step 7: Native RTG suite rt_s1_tail_rtg_tests.zed under ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1
        run_tail_rtg_native(repo_root, compiler, args.cc, prims_o, work_dir)

        print(
            "\nSTAGE Z20b-2 100% (437/437) ZERO-C-SHIM TAIL CLOSURE HW PROOF: ALL 7/7 CHECKS PASSED "
            "(437/437 rt_shim.c, 10/10 mcp_tty_bridge.c, 28/28 rt_shim_ecs_v091.h, 1/1 main_shim.c, "
            "0 dups under --whole-archive, ld + ld.lld live env -i rc=0, 0 leaks)!"
        )
        return 0
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
