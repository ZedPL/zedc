#!/usr/bin/env python3
"""Stage Z20d Pre-BOOT-v27 (`agy61y`) Archive Builder Entry-Alias Verification Suite.

Verifies that `scripts/stage_z20d_zero_c_shim_cutover_gate.py`'s `build_full_unified_archive()`
and `plan_archive_unit_symbol_transforms()` cleanly normalize, localize, and deduplicate
compiler-generated `zed$entry$*`, `$`-mangled imported/const/overload/fuel helpers, and
`__s1_clo_*` symbols WITHOUT hiding any public `s1_*`/`g_s1_*`/`zed_rt_*`/`zed_tty_*`/
`mcp_tty_*`/`abort` exports:

1. Unit tests covering all 4 compiler symbol-naming generations:
   - Gen A (`stage2_latest` / v20): bare entry symbols + `__`-mangled helpers.
   - Gen B (`/tmp/s1_v25`): `zed$entry$<fn>` entry symbols + `$`-mangled imported/const/ov/fuel
     helpers + `__s1_clo_*` + `@export_c("custom")` alias mapping.
   - Gen C (`BOOT v27+` / `agy60w`): unmangled `@export_c` + `zed$entry$<fn>` non-`@export_c`
     helpers (`slab_alloc_raw`, `ba_fl`, `sys_retry`).
   - Gen D (dual-alias `.o` defining BOTH bare `<fn>` and `zed$entry$<fn>`): localizes the
     redundant `zed$entry$<fn>` alias while preserving bare `<fn>` without duplicate symbols.
2. Live dual-compiler builds of `libzed_rt_pure_full.a` + `z20a_start.o` using BOTH
   `/tmp/stage2_latest` AND `/tmp/s1_v25` in an isolated `/tmp` scratch dir (deleted in `finally:`):
   - 0 duplicate global symbols under `nm` AND under `ld.lld -static -nostdlib --whole-archive`
   - 0 remaining `zed$entry$*` or `$`-containing global symbols
   - 0 unresolved internal undefs
   - 0 forbidden C-shim/libc undefs or defs
   - Links & executes a non-trivial multi-feature Zed program natively via `ld.lld -static -nostdlib`
     (`0 NEEDED`, `0 PT_INTERP`, `0` Perceus leaks under both `env -i` and
     `ZED_S1_VERIFY_LIVE_ZERO=1`, bit-exact identical output between both compilers)
   - Live leak-trap negative control (`rc=86`) + fail-closed unresolved-symbol negative control
   - Exact `readelf -rW` relocation counts for `s1_box_alloc`, `s1_box_pair`, `s1_rc_dup`,
     and `s1_rc_drop` comparing `/tmp/s1_v25` vs `/tmp/stage2_latest` (optionally written via
     `--report-json`).
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import stage_z20d_zero_c_shim_cutover_gate as z20d  # noqa: E402

NONTRIVIAL_ZED_SRC = """PortCaps = [];

struct Ledger { label: Utf8String, nums: [int], bonus: int }

local fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };

local apply_twice(f: (int) -> int, x: int) -> int = f(f(x));

local check_collections_and_str() -> int {
    mp0: Utf8String ->? int = Map();
    mp1 = mp0.set("alpha", 11).set("beta", 31).set("alpha", 100).remove("alpha");
    st0: Set(int) = Set();
    st1 = st0.insert(3).insert(7).insert(11).remove(7);
    s_tr = "  zed:61y:pure  ".trim();
    parts = s_tr.split(":");
    b0 = s_tr.byte_at(0) else #outOfBounds -> -1;
    str_ok = s_tr.starts_with("zed:") && parts.len == 3 && b0 == 122;
    mv = mp1.get("be" ++ "ta") else #notFound -> -1;
    if mv == 31 && mp1.len == 1 && st1.len == 2 && st1.contains(11) && str_ok {
        mv
    } else { -1 }
}

local check_rat_and_bytes() -> bool {
    bs = Bytes(65, 66) ++ Bytes(67);
    r1: rat = 14r / 21r else #divByZero -> @sentinel 0r;
    r2: rat = 1r / 3r else #divByZero -> @sentinel 0r;
    rsum = r1 + r2;
    bs.len == 3 && rsum == 1r
}

local check_ledger_and_clo() -> (int, int, Utf8String) {
    k = 6;
    clo_val = apply_twice(x -> x + k, 30);
    l0 = Ledger(label: "boot27", nums: [10, 20], bonus: 12);
    l1 = l0 with { label = l0.label ++ "-ok", nums = l0.nums.push(30) };
    lsum = loop i {
        initial .acc = l1.bonus;
        while i < l1.nums.len;
        acc' = acc + (l1.nums[i] else #outOfBounds -> 0);
    }.acc;
    ok_lens = l0.nums.len == 2 && l1.nums.len == 3;
    if ok_lens { (clo_val, lsum, l1.label) } else { (-1, -1, "bad") }
}

main(m: MainArgs) -> int {
    f25 = fact(25);
    p70 = 2 ^ 70;
    mv = check_collections_and_str();
    rb_ok = check_rat_and_bytes();
    (clo_val, lsum, lbl) = check_ledger_and_clo();
    a1 = m.args[1] else #outOfBounds -> "none";
    ok = f25 == 15511210043330985984000000
        && p70 == 1180591620717411303424
        && mv == 31
        && rb_ok
        && clo_val == 42
        && lsum == 72
        && lbl == "boot27-ok";
    _w = writeStdout(
        "ZED_61Y_PURE_RT_OK: arg1="
            ++ a1
            ++ " fact25=${f25} pow70=${p70} mv=${mv} clo=${clo_val} lsum=${lsum} lbl="
            ++ lbl
            ++ "\\n",
    );
    if ok { 0 } else { 19 }
}
"""

EXPECTED_NONTRIVIAL_STDOUT = (
    "ZED_61Y_PURE_RT_OK: arg1=boot-v27 "
    "fact25=15511210043330985984000000 "
    "pow70=1180591620717411303424 "
    "mv=31 clo=42 lsum=72 lbl=boot27-ok\n"
)

LEAK_TRAP_ZED_SRC = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local raw_slab_alloc: (nbytes: int, meta: int) -> int;

main() -> int {
    p = raw_slab_alloc(48, 0);
    if p != 0 { 0 } else { 2 }
}
"""

BOGUS_UNDEF_ZED_SRC = """PortCaps = [];

@foreign("c", "__bogus_61y_missing_sym")
local bogus_call: (x: int) -> int;

main() -> int = bogus_call(1);
"""

REQUIRED_PUBLIC_ARCHIVE_EXPORTS: tuple[str, ...] = (
    "abort",
    "g_s1_bigint_active",
    "g_s1_live_objects",
    "mcp_tty_is_tty",
    "rtk_s1_arr_f32_new",
    "s1_argc",
    "s1_arr_empty",
    "s1_arr_f32_new",
    "s1_arr_from_words_rc",
    "s1_arr_unboxed_new",
    "s1_box_alloc",
    "s1_box_pair",
    "s1_box_pair_rc",
    "s1_box_pair_taglist",
    "s1_bytes_empty",
    "s1_bytes_single",
    "s1_clock_now",
    "s1_ecs_dense_new",
    "s1_ecs_gen_pool_new",
    "s1_ecs_mem_init",
    "s1_f64_sin",
    "s1_flush_stdout",
    "s1_init_argv",
    "s1_int_drop",
    "s1_int_dup",
    "s1_int_pow",
    "s1_int_return_main",
    "s1_map_get",
    "s1_map_len",
    "s1_map_set_rc",
    "s1_os_getenv",
    "s1_rat_add",
    "s1_rat_gcd",
    "s1_rc_drop",
    "s1_rc_dup",
    "s1_read_file",
    "s1_rtk_argc",
    "s1_rtk_bytes_empty",
    "s1_rtk_map_get",
    "s1_rtk_map_len",
    "s1_set_union",
    "s1_str_concat",
    "s1_tty_is_tty",
    "s1_verify_live_zero",
    "s1_z13_int_drop",
    "s1_z13_int_dup",
    "s1_z13_int_pow",
    "s1_z20b_box_pair_taglist",
    "slab_alloc_raw",
    "zed_tty_is_tty",
)

TRACKED_RELOC_SYMS: tuple[str, ...] = (
    "s1_box_alloc",
    "s1_box_pair",
    "s1_rc_dup",
    "s1_rc_drop",
)


class Test61ySymbolTransformPlanner(unittest.TestCase):
    """Deterministic unit tests for `plan_archive_unit_symbol_transforms()` across compiler gens."""

    def test_gen_a_stage2_latest_bare_symbols(self) -> None:
        defs = {
            "s1_argc",
            "s1_flush_stdout",
            "sys_retry",
            "rt_kernel_rtk_mem_slab__rtk_alloc",
            "__rt_load_u64",
            "abort",
        }
        ent_r, to_loc, bare_r = z20d.plan_archive_unit_symbol_transforms(
            defs,
            zed_src="PortCaps = [];\n",
            loc_mangled=True,
            redefs=(("s1_argc", "s1_rtk_argc"), ("s1_argc", "s1_rtk_argc")),
            loc_exact=("sys_retry",),
        )
        self.assertEqual(ent_r, [])
        self.assertEqual(to_loc, {"sys_retry", "rt_kernel_rtk_mem_slab__rtk_alloc"})
        self.assertEqual(bare_r, [("s1_argc", "s1_rtk_argc")])
        # Public exports & Tier-0 primitives are never localized
        self.assertNotIn("s1_flush_stdout", to_loc)
        self.assertNotIn("__rt_load_u64", to_loc)
        self.assertNotIn("abort", to_loc)

    def test_gen_b_s1_v25_entry_aliases_and_dollar_helpers(self) -> None:
        zed_src = (
            'PortCaps = [];\n'
            '@export_c("s1_rtk_alg_alloc_f64")\n'
            's1_alg_alloc_f64(x: int) -> int = x;\n'
            '@export_c("abort")\n'
            'abort() -> int = 0;\n'
            '@export_c("zed_rt_custom_hook")\n'
            'zed_rt_custom_hook() -> int = 1;\n'
        )
        defs = {
            "zed$entry$s1_alg_alloc_f64",
            "zed$entry$abort",
            "zed$entry$zed_rt_custom_hook",
            "zed$entry$s1_argc",
            "zed$entry$s1_int_drop",
            "zed$entry$ba_fl",
            "zed$entry$ba_fl$ov$1",
            "zed$entry$helper$fuel",
            "s1__abi__slab__aux$aux_grow_u64_tbl",
            "plainmod$const$PortCaps",
            "__s1_clo_0_421",
            "g_s1_live_objects",
        }
        ent_r, to_loc, bare_r = z20d.plan_archive_unit_symbol_transforms(
            defs,
            zed_src=zed_src,
            loc_mangled=False,
            redefs=(("s1_argc", "s1_rtk_argc"), ("s1_int_drop", "s1_z13_int_drop")),
            loc_exact=("ba_fl",),
        )
        self.assertEqual(
            dict(ent_r),
            {
                "zed$entry$abort": "abort",
                "zed$entry$s1_alg_alloc_f64": "s1_rtk_alg_alloc_f64",
                "zed$entry$s1_argc": "s1_rtk_argc",
                "zed$entry$s1_int_drop": "s1_z13_int_drop",
                "zed$entry$zed_rt_custom_hook": "zed_rt_custom_hook",
            },
        )
        # All internal `$` symbols, `$ov$`, `$fuel`, `$const$`, exact-localized entry alias, and
        # `__s1_clo_*` are localized even when loc_mangled=False.
        self.assertEqual(
            to_loc,
            {
                "zed$entry$ba_fl",
                "zed$entry$ba_fl$ov$1",
                "zed$entry$helper$fuel",
                "s1__abi__slab__aux$aux_grow_u64_tbl",
                "plainmod$const$PortCaps",
                "__s1_clo_0_421",
            },
        )
        # One-pass redefs already handled s1_argc & s1_int_drop directly without bare_redefs
        self.assertEqual(bare_r, [])

    def test_gen_c_boot_v27_mixed_unmangled_export_c_and_entry_helpers(self) -> None:
        zed_src = (
            'PortCaps = [];\n'
            '@export_c("s1_init_argv")\n'
            's1_init_argv(a: int, b: int) -> int = a;\n'
            '@export_c("s1_argc")\n'
            's1_argc() -> int = 0;\n'
        )
        defs = {
            "s1_init_argv",
            "s1_argc",
            "zed$entry$slab_alloc_raw",
            "zed$entry$sys_retry",
            "s1__abi__slab__rc$const$PortCaps",
        }
        ent_r, to_loc, bare_r = z20d.plan_archive_unit_symbol_transforms(
            defs,
            zed_src=zed_src,
            loc_mangled=True,
            redefs=(("s1_argc", "s1_rtk_argc"),),
            loc_exact=("sys_retry",),
        )
        self.assertEqual(ent_r, [("zed$entry$slab_alloc_raw", "slab_alloc_raw")])
        self.assertEqual(
            to_loc,
            {"zed$entry$sys_retry", "s1__abi__slab__rc$const$PortCaps"},
        )
        self.assertEqual(bare_r, [("s1_argc", "s1_rtk_argc")])

    def test_gen_d_dual_alias_same_object_avoids_duplicate_redef(self) -> None:
        defs = {
            "s1_argc",
            "zed$entry$s1_argc",
            "s1_box_alloc",
            "zed$entry$s1_box_alloc",
            "ba_fl",
            "zed$entry$ba_fl",
        }
        ent_r, to_loc, bare_r = z20d.plan_archive_unit_symbol_transforms(
            defs,
            zed_src="PortCaps = [];\n",
            loc_mangled=True,
            redefs=(("s1_argc", "s1_rtk_argc"),),
            loc_exact=("ba_fl",),
        )
        self.assertEqual(ent_r, [])
        self.assertEqual(
            to_loc,
            {"ba_fl", "zed$entry$ba_fl", "zed$entry$s1_argc", "zed$entry$s1_box_alloc"},
        )
        self.assertEqual(bare_r, [("s1_argc", "s1_rtk_argc")])


def measure_archive_relocs(archive_path: Path) -> dict[str, Any]:
    """Counts `readelf -rW` relocation references in `archive_path` for tracked RC/box symbols."""
    out = z20d.run_cmd(["readelf", "-rW", str(archive_path)]).stdout
    exact_counts: dict[str, int] = {sym: 0 for sym in TRACKED_RELOC_SYMS}
    family_counts: dict[str, int] = {sym: 0 for sym in TRACKED_RELOC_SYMS}
    per_member: dict[str, dict[str, int]] = {}
    cur_member = "<unknown>"
    total_relocs = 0

    for line in out.splitlines():
        s = line.strip()
        if s.startswith("File: "):
            # Format: File: .../libzed_rt_pure_full.a(member.o)
            lp = s.rfind("(")
            rp = s.rfind(")")
            cur_member = s[lp + 1 : rp] if lp != -1 and rp > lp else s
            continue
        parts = s.split()
        if len(parts) < 5 or not parts[2].startswith("R_X86_64_"):
            continue
        total_relocs += 1
        sym_tok = parts[4]
        if sym_tok in exact_counts:
            exact_counts[sym_tok] += 1
            per_member.setdefault(cur_member, {k: 0 for k in TRACKED_RELOC_SYMS})[sym_tok] += 1
        for key in TRACKED_RELOC_SYMS:
            if sym_tok == key or sym_tok.startswith(key + "_"):
                family_counts[key] += 1

    top_members = sorted(
        (
            {"member": m, "sum": sum(d.values()), **d}
            for m, d in per_member.items()
            if sum(d.values()) > 0
        ),
        key=lambda row: (-row["sum"], row["member"]),
    )
    return {
        "total_relocations": total_relocs,
        "exact_counts": exact_counts,
        "family_counts": family_counts,
        "top_10_members_by_tracked_relocs": top_members[:10],
    }


def audit_static_exe_strict(label: str, exe_path: Path) -> dict[str, Any]:
    """Verifies `0 NEEDED`, `0 PT_INTERP`, `0` undefs, and `0` forbidden C-shim/libc symbols."""
    hdr = z20d.run_cmd(["readelf", "-h", str(exe_path)]).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            raise AssertionError(f"[{label}] readelf -h missing {tok!r}")

    dyn = z20d.run_cmd(["readelf", "-d", str(exe_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise AssertionError(f"[{label}] dynamic dependencies found (expected 0 NEEDED):\n{dyn}")

    phdrs = z20d.run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise AssertionError(f"[{label}] unexpected PT_INTERP/PT_DYNAMIC:\n{phdrs}")

    undefs = z20d.nm_undefs(exe_path)
    if undefs:
        raise AssertionError(f"[{label}] unresolved symbols in static binary: {sorted(undefs)}")

    all_syms: set[str] = set()
    for line in z20d.run_cmd(["nm", str(exe_path)]).stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            all_syms.add(parts[2])
        elif len(parts) == 2:
            all_syms.add(parts[1])

    forbidden = sorted(
        s
        for s in all_syms
        if s not in z20d.PURE_ZED_AUDIT_PREDICATES
        and (
            s in z20d.FORBIDDEN_EXACT_SYMS
            or any(tok in s.lower() for tok in z20d.FORBIDDEN_SYMBOL_SUBSTRS)
        )
    )
    if forbidden:
        raise AssertionError(f"[{label}] forbidden C-shim/libc symbols found: {forbidden}")

    return {
        "bytes": exe_path.stat().st_size,
        "needed_count": 0,
        "pt_interp_count": 0,
        "undef_count": 0,
        "forbidden_sym_count": 0,
    }


def verify_compiler_archive_e2e(
    label: str,
    compiler: Path,
    work_dir: Path,
    *,
    jobs: int,
) -> dict[str, Any]:
    """Builds `libzed_rt_pure_full.a` with `compiler` and runs full static link + live proofs."""
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise AssertionError(f"[{label}] executable compiler not found: {compiler}")

    cdir = work_dir / label
    cdir.mkdir(parents=True, exist_ok=True)
    compiler_sha = z20d.sha256_file(compiler)
    ver_out = z20d.run_cmd([str(compiler), "--version"], cwd=REPO_ROOT).stdout.strip()

    archive_a, start_o, arch_defs, arch_info = z20d.build_full_unified_archive(
        REPO_ROOT, compiler, cdir, jobs=jobs, json_mode=False
    )
    if arch_info["duplicate_globals"] != 0:
        raise AssertionError(f"[{label}] duplicate_globals={arch_info['duplicate_globals']}")
    if arch_info["unresolved_internal_undefs"] != 0:
        raise AssertionError(
            f"[{label}] unresolved_internal_undefs={arch_info['unresolved_internal_undefs']}"
        )
    if arch_info["forbidden_c_shim_libc_undefs"] != 0:
        raise AssertionError(
            f"[{label}] forbidden_c_shim_libc_undefs={arch_info['forbidden_c_shim_libc_undefs']}"
        )

    # Assert 0 leaked compiler-generated `$` / `zed$entry$` global symbols in the archive
    dollar_globals = sorted(s for s in arch_defs if "$" in s)
    if dollar_globals:
        raise AssertionError(
            f"[{label}] archive leaked {len(dollar_globals)} global `$` symbol(s): {dollar_globals[:20]}"
        )

    # Assert all required public runtime ABI exports are preserved
    missing_pub = [s for s in REQUIRED_PUBLIC_ARCHIVE_EXPORTS if s not in arch_defs]
    if missing_pub:
        raise AssertionError(
            f"[{label}] archive missing required public export(s): {missing_pub}"
        )

    # Assert 0 forbidden C-shim/libc defined symbols
    start_defs = z20d.nm_defined_globals(start_o)
    forbidden_defs = sorted(
        s
        for s in (arch_defs | start_defs)
        if s not in z20d.PURE_ZED_AUDIT_PREDICATES
        and (
            s in z20d.FORBIDDEN_EXACT_SYMS
            or any(tok in s.lower() for tok in z20d.FORBIDDEN_SYMBOL_SUBSTRS)
        )
    )
    if forbidden_defs:
        raise AssertionError(
            f"[{label}] forbidden C-shim/libc defined symbols in archive/start: {forbidden_defs}"
        )

    # Measure readelf -rW relocation counts on libzed_rt_pure_full.a
    reloc_metrics = measure_archive_relocs(archive_a)

    # Compile non-trivial Zed program and link BOTH normal and --whole-archive with ld.lld
    app_zed = cdir / "app_61y.zed"
    app_o = cdir / "app_61y.o"
    app_zed.write_text(NONTRIVIAL_ZED_SRC, encoding="utf-8")
    z20d.run_cmd([str(compiler), "check", str(app_zed)], cwd=REPO_ROOT)
    z20d.run_cmd([str(compiler), "emit-obj", str(app_zed), str(app_o)], cwd=REPO_ROOT)

    app_undefs = z20d.nm_undefs(app_o)
    unresolved_app = sorted(app_undefs - (arch_defs | start_defs))
    if unresolved_app:
        raise AssertionError(
            f"[{label}] app_61y.o has unresolved symbols against archive: {unresolved_app}"
        )

    bin_audits: dict[str, Any] = {}
    for mode, extra in (
        ("normal", [str(archive_a)]),
        ("whole_archive", ["--whole-archive", str(archive_a), "--no-whole-archive"]),
    ):
        exe = cdir / f"app_61y_{mode}"
        z20d.run_cmd(
            [
                "ld.lld",
                "-static",
                "-nostdlib",
                str(start_o),
                str(app_o),
                *extra,
                "-o",
                str(exe),
            ],
            cwd=REPO_ROOT,
        )
        exe.chmod(exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        bin_audits[mode] = audit_static_exe_strict(f"{label}/{mode}", exe)

        # Execute live under BOTH clean env -i AND ZED_S1_VERIFY_LIVE_ZERO=1
        for env_lbl, run_env in (
            ("env_i", {}),
            ("verify_live_zero", {"ZED_S1_VERIFY_LIVE_ZERO": "1"}),
        ):
            proc = z20d.run_cmd([str(exe), "boot-v27"], env=run_env, check=False)
            if proc.returncode != 0 or proc.stdout != EXPECTED_NONTRIVIAL_STDOUT or proc.stderr != "":
                raise AssertionError(
                    f"[{label}/{mode}/{env_lbl}] live execution failed: rc={proc.returncode}\n"
                    f"stdout={proc.stdout!r}\nstderr={proc.stderr!r}"
                )

    # Negative control 1: slab leak trap MUST return rc=86 under ZED_S1_VERIFY_LIVE_ZERO=1
    leak_zed = cdir / "leak_61y.zed"
    leak_o = cdir / "leak_61y.o"
    leak_exe = cdir / "leak_61y"
    leak_zed.write_text(LEAK_TRAP_ZED_SRC, encoding="utf-8")
    z20d.run_cmd([str(compiler), "emit-obj", str(leak_zed), str(leak_o)], cwd=REPO_ROOT)
    z20d.run_cmd(
        [
            "ld.lld",
            "-static",
            "-nostdlib",
            str(start_o),
            str(leak_o),
            "--whole-archive",
            str(archive_a),
            "--no-whole-archive",
            "-o",
            str(leak_exe),
        ],
        cwd=REPO_ROOT,
    )
    leak_exe.chmod(0o755)
    leak_proc = z20d.run_cmd(
        [str(leak_exe)], env={"ZED_S1_VERIFY_LIVE_ZERO": "1"}, check=False
    )
    if leak_proc.returncode != 86:
        raise AssertionError(
            f"[{label}] leak-trap negative control expected rc=86, got rc={leak_proc.returncode}"
        )

    # Negative control 2: unresolved bogus symbol MUST fail closed under ld.lld --whole-archive
    bogus_zed = cdir / "bogus_61y.zed"
    bogus_o = cdir / "bogus_61y.o"
    bogus_exe = cdir / "bogus_61y"
    bogus_zed.write_text(BOGUS_UNDEF_ZED_SRC, encoding="utf-8")
    z20d.run_cmd([str(compiler), "emit-obj", str(bogus_zed), str(bogus_o)], cwd=REPO_ROOT)
    bogus_link = z20d.run_cmd(
        [
            "ld.lld",
            "-static",
            "-nostdlib",
            str(start_o),
            str(bogus_o),
            "--whole-archive",
            str(archive_a),
            "--no-whole-archive",
            "-o",
            str(bogus_exe),
        ],
        cwd=REPO_ROOT,
        check=False,
    )
    if bogus_link.returncode == 0 or "__bogus_61y_missing_sym" not in (
        bogus_link.stdout + bogus_link.stderr
    ):
        raise AssertionError(
            f"[{label}] bogus undef negative control did not fail closed: "
            f"rc={bogus_link.returncode}\n{bogus_link.stderr}"
        )

    return {
        "compiler_path": str(compiler),
        "compiler_version": ver_out,
        "compiler_sha256": compiler_sha,
        "archive": arch_info,
        "leaked_dollar_globals": 0,
        "required_public_exports_verified": len(REQUIRED_PUBLIC_ARCHIVE_EXPORTS),
        "nontrivial_app_undef_count": len(app_undefs),
        "ld_lld_static_audits": bin_audits,
        "live_exec_rc": 0,
        "live_exec_stdout": EXPECTED_NONTRIVIAL_STDOUT,
        "verify_live_zero_passed": True,
        "leak_trap_rc": leak_proc.returncode,
        "bogus_undef_rejected_rc": bogus_link.returncode,
        "readelf_r_metrics": reloc_metrics,
    }


def build_comparison_report(
    stage2_res: dict[str, Any], s1v25_res: dict[str, Any]
) -> dict[str, Any]:
    """Builds the structured dual-compiler comparison report + readelf -r deltas."""
    r20_exact = stage2_res["readelf_r_metrics"]["exact_counts"]
    r25_exact = s1v25_res["readelf_r_metrics"]["exact_counts"]
    r20_fam = stage2_res["readelf_r_metrics"]["family_counts"]
    r25_fam = s1v25_res["readelf_r_metrics"]["family_counts"]

    def _delta(old_v: int, new_v: int) -> dict[str, Any]:
        diff = new_v - old_v
        pct = round((100.0 * diff / old_v), 2) if old_v > 0 else 0.0
        return {
            "stage2_latest": old_v,
            "s1_v25": new_v,
            "delta": diff,
            "delta_pct": pct,
        }

    return {
        "task": "agy61y_p0_stage_z20d_s1v25_entry_alias_archive_builder",
        "status": "PASS",
        "host": f"{platform.system()} {platform.machine()}",
        "stage2_latest": stage2_res,
        "s1_v25": s1v25_res,
        "comparison": {
            "archive_bytes": _delta(
                stage2_res["archive"]["archive_bytes"],
                s1v25_res["archive"]["archive_bytes"],
            ),
            "total_relocations": _delta(
                stage2_res["readelf_r_metrics"]["total_relocations"],
                s1v25_res["readelf_r_metrics"]["total_relocations"],
            ),
            "readelf_r_exact": {
                sym: _delta(r20_exact[sym], r25_exact[sym]) for sym in TRACKED_RELOC_SYMS
            },
            "readelf_r_family": {
                sym: _delta(r20_fam[sym], r25_fam[sym]) for sym in TRACKED_RELOC_SYMS
            },
        },
        "notes": [
            "s1_v25 emits entry functions as zed$entry$<fn> and imported helpers as <mod>$<fn>; "
            "plan_archive_unit_symbol_transforms() normalizes entry symbols (honoring @export_c, "
            "redefs, and loc_exact in one pass) and localizes all remaining `$` and `__s1_clo_*` "
            "symbols with 0 duplicate globals and 0 hidden public exports.",
            "s1_v25 Perceus in-place struct reuse reuses RtkMem boxes in s1_ecs_gen_pool_new / "
            "s1_ecs_dense_new (m1 == m0 / m8 == m7, rc == 1); stage_z20d guards legacy manual "
            "z_rc_drop(m0)/z_rc_drop(m7) in its temp showcase copy without modifying zed/.",
        ],
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description=(
            "Verify agy61y Stage Z20d zed$entry$ archive builder fix across both "
            "/tmp/stage2_latest and /tmp/s1_v25."
        )
    )
    ap.add_argument(
        "--stage2-compiler",
        type=Path,
        default=Path("/tmp/stage2_latest"),
        help="Path to stage2_latest compiler (default: /tmp/stage2_latest)",
    )
    ap.add_argument(
        "--s1-v25-compiler",
        type=Path,
        default=Path("/tmp/s1_v25"),
        help="Path to s1_v25 compiler (default: /tmp/s1_v25)",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=min(8, os.cpu_count() or 4),
        help="Parallel emit-obj workers (default: min(8, cpus))",
    )
    ap.add_argument(
        "--report-json",
        type=Path,
        default=None,
        help="Optional output path to write JSON summary report",
    )
    args = ap.parse_args(argv)

    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(f"Linux x86_64 host required, got {platform.system()} {platform.machine()}")

    # 1. Run deterministic unit tests first
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Test61ySymbolTransformPlanner)
    runner = unittest.TextTestRunner(verbosity=2)
    ut_res = runner.run(suite)
    if not ut_res.wasSuccessful():
        return 1
    print("[1/3] Unit tests PASS (Gen A/B/C/D entry-alias & `$`-symbol planner verified)")

    # 2. Live dual-compiler archive builds, static links, executions, and readelf -r metrics
    work_dir = Path(tempfile.mkdtemp(prefix="test_61y_z20d_archive_"))
    try:
        stage2_res = verify_compiler_archive_e2e(
            "stage2_latest", args.stage2_compiler, work_dir, jobs=args.jobs
        )
        s1v25_res = verify_compiler_archive_e2e(
            "s1_v25", args.s1_v25_compiler, work_dir, jobs=args.jobs
        )
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)

    assert not work_dir.exists(), f"scratch dir not cleaned up: {work_dir}"
    print(
        "[2/3] Live dual-compiler builds + ld.lld -static -nostdlib (--whole-archive) + "
        "env -i / ZED_S1_VERIFY_LIVE_ZERO=1 execution PASS (0 dups, 0 internal undefs, "
        "0 C-shim/libc undefs, 0 NEEDED, 0 PT_INTERP, leak-trap rc=86, scratch dir deleted)"
    )

    # 3. Print readelf -r comparison summary and optionally write JSON report
    report = build_comparison_report(stage2_res, s1v25_res)
    cmp_ex = report["comparison"]["readelf_r_exact"]
    cmp_fam = report["comparison"]["readelf_r_family"]
    print("[3/3] readelf -r relocation comparison (s1_v25 vs stage2_latest on libzed_rt_pure_full.a):")
    for sym in TRACKED_RELOC_SYMS:
        ex_row = cmp_ex[sym]
        fm_row = cmp_fam[sym]
        print(
            f"      - {sym:14s}: exact {ex_row['stage2_latest']} -> {ex_row['s1_v25']} "
            f"({ex_row['delta']:+d}, {ex_row['delta_pct']:+.2f}%) | "
            f"family {fm_row['stage2_latest']} -> {fm_row['s1_v25']} "
            f"({fm_row['delta']:+d}, {fm_row['delta_pct']:+.2f}%)"
        )

    if args.report_json is not None:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote JSON report: {args.report_json}")

    print("TEST_61Y_Z20D_S1V25_ENTRY_ALIAS_ARCHIVE: ALL GATES PASS")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        raise SystemExit(1)
