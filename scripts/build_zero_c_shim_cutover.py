#!/usr/bin/env python3
"""Stage Z2c Zero-C-Shim Cutover Builder & Readiness Gate (`scripts/build_zero_c_shim_cutover.py`).

Performs three fail-closed verification gates and emits a machine-readable JSON readiness report:
1. Non-circularity gate: verifies ZERO circular runtime allocations (`Map(`, `Set(`, `.push(`, `++`,
   map literals `{ #k -> v }`, or `s1_*(` calls) in `zed/prelude/rt_kernel_ext/rtke_*_raw.zed` (and
   `zed/prelude/rt_kernel/` non-test `.zed` modules when present).
2. Exhaustive C-shim symbol audit: extracts all exported `s1_*` symbols from
   `zed/selfhost/stage1_driver/rt_shim.c` (plus `rt_shim_ecs_v091.h`) and audits them against
   `zed/selfhost/codegen/rt_zero_shim/rt_symbol_route*.zed` +
   `zed/prelude/{rt_core,rt_os,rt_kernel,rt_kernel_ext,rt_dropin}/`, plus live `x64_full` `IR_RT_*`
   wiring detection, emitting exact readiness flags (`mapped`, `tier0_ready`, `tier1_ready`,
   `codegen_wired`, `ready_to_delete_c_shim`).
3. Native compilation & strict 0-leak execution of `zed/prelude/rt_kernel_ext/rtke_kernel_ext_rtg_tests.zed`
   under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, plus style/fmt/check gates on all `rt_kernel_ext/*.zed`
   files with both `/tmp/stage2_latest` and `/tmp/stage2_v21_s0`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

LEAK_CHECK_MAIN_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    int64_t live = s1_rc_live_objects();
    printf("RTKE_RTG_RESULT rc=%lld live=%lld\n", (long long)rc, (long long)live);
    if (rc != 0) {
        return (rc >= 1 && rc <= 120) ? (int)rc : 120;
    }
    if (live != 0) {
        fprintf(stderr, "LEAK_DETECTED: live_objects=%lld\n", (long long)live);
        return 86;
    }
    return 0;
}
"""

FORBIDDEN_CIRCULAR_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Map(", re.compile(r"\bMap\s*\(")),
    ("Set(", re.compile(r"\bSet\s*\(")),
    (".push(", re.compile(r"\.push\s*\(")),
    ("++", re.compile(r"\+\+")),
    ("map_literal", re.compile(r"\{[^{}]*->")),
    ("s1_call", re.compile(r"\bs1_[a-zA-Z0-9_]+\s*\(")),
)

STYLE_LINE_LIMITS: dict[str, int] = {
    "rtke_packed_dense_raw.zed": 500,
    "rtke_os_portable_raw.zed": 450,
    "rtke_kernel_ext_rtg_tests.zed": 500,
}


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    check: bool = True,
) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def strip_zed_comments_and_strings(src: str) -> str:
    """Replaces comments and string literal bodies with spaces while preserving line numbers."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "*":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "*" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "/" and nxt == "/":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "/" and nxt == "*":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = True
                out.append('"')
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def audit_non_circular_files(repo_root: Path) -> dict[str, Any]:
    targets: list[Path] = sorted((repo_root / "zed/prelude/rt_kernel_ext").glob("rtke_*_raw.zed"))
    rt_kernel_dir = repo_root / "zed/prelude/rt_kernel"
    rt_kernel_files: list[Path] = []
    if rt_kernel_dir.is_dir():
        rt_kernel_files = [
            p
            for p in sorted(rt_kernel_dir.glob("*.zed"))
            if not p.name.endswith("_tests.zed") and not p.name.endswith("_test.zed")
        ]
        targets.extend(rt_kernel_files)

    defined_kernel_s1: set[str] = set()
    fn_def_re = re.compile(r"^(?:local\s+)?(s1_[a-zA-Z0-9_]+)\s*\(", re.M)
    for path in targets:
        defined_kernel_s1.update(fn_def_re.findall(path.read_text(encoding="utf-8")))

    violations: list[dict[str, Any]] = []
    scanned: list[str] = []
    for path in targets:
        rel = path.relative_to(repo_root).as_posix()
        scanned.append(rel)
        cleaned = strip_zed_comments_and_strings(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
                if label == "s1_call":
                    for m in pat.finditer(line):
                        sym = m.group(0).split("(", 1)[0].strip()
                        if sym not in defined_kernel_s1:
                            violations.append({"file": rel, "line": lineno, "pattern": f"s1_call:{sym}"})
                elif pat.search(line):
                    violations.append({"file": rel, "line": lineno, "pattern": label})

    rtke_raw_count = len(list((repo_root / "zed/prelude/rt_kernel_ext").glob("rtke_*_raw.zed")))
    ok = rtke_raw_count >= 2 and len(violations) == 0
    return {
        "ok": ok,
        "scanned_files": scanned,
        "rtke_raw_count": rtke_raw_count,
        "rt_kernel_present": len(rt_kernel_files) > 0,
        "rt_kernel_file_count": len(rt_kernel_files),
        "violation_count": len(violations),
        "violations": violations[:20],
    }


def extract_c_shim_s1_symbols(repo_root: Path, rt_shim_o: Path | None) -> dict[str, list[str]]:
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    ecs_h = repo_root / "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h"

    c_src = rt_shim_c.read_text(encoding="utf-8")
    ecs_src = ecs_h.read_text(encoding="utf-8")

    def_re = re.compile(
        r"^(?!\s*(?:static|extern|typedef|#|\*|/|//|S1_INLINE))"
        r"[A-Za-z_][A-Za-z0-9_\s\*]*\b(s1_[a-zA-Z0-9_]+)\s*\(",
        re.M,
    )
    c_s1 = sorted(set(def_re.findall(c_src)))
    ecs_s1 = sorted(
        set(re.findall(r"^S1_ECS_V091_API\s+[^\n]*\b(s1_[a-zA-Z0-9_]+)\s*\(", ecs_src, re.M))
    )

    nm_s1: list[str] = []
    nm_other: list[str] = []
    if rt_shim_o is not None and rt_shim_o.is_file() and shutil.which("nm"):
        out = run_cmd(["nm", "-g", "--defined-only", str(rt_shim_o)]).stdout
        for line in out.splitlines():
            parts = line.split()
            if len(parts) >= 3:
                sym = parts[2]
                if sym.startswith("s1_"):
                    nm_s1.append(sym)
                else:
                    nm_other.append(sym)
        nm_s1 = sorted(set(nm_s1))
        nm_other = sorted(set(nm_other))
    else:
        nm_s1 = sorted(set(c_s1) | set(ecs_s1))
        nm_other = ["g_s1_bigint_active", "zed_s1_alloc", "zed_s1_arr_push"]

    return {
        "rt_shim_c_s1": c_s1,
        "rt_shim_ecs_h_s1": ecs_s1,
        "nm_all_s1": nm_s1,
        "nm_other": nm_other,
    }


def scan_prelude_dir_fns(directory: Path) -> dict[str, set[str]]:
    mod_fns: dict[str, set[str]] = {}
    if not directory.is_dir():
        return mod_fns
    fn_re = re.compile(r"^([a-zA-Z_][a-zA-Z0-9_]*)\s*\(", re.M)
    for path in sorted(directory.glob("*.zed")):
        if path.name.endswith("_tests.zed") or path.name.endswith("_test.zed"):
            continue
        mod_fns[path.stem] = set(fn_re.findall(path.read_text(encoding="utf-8")))
    return mod_fns


def parse_route_tables(repo_root: Path) -> tuple[dict[str, tuple[str, str, str]], set[str]]:
    r1 = (repo_root / "zed/selfhost/codegen/rt_zero_shim/rt_symbol_route.zed").read_text(
        encoding="utf-8"
    )
    r2 = (repo_root / "zed/selfhost/codegen/rt_zero_shim/rt_symbol_route_ext.zed").read_text(
        encoding="utf-8"
    )
    combined = r1 + "\n" + r2

    wave0_set = set(re.findall(r'Wave0IntrinsicSpec\(\s*name:\s*"(__rt_[a-zA-Z0-9_]+)"', r1))
    routes: dict[str, tuple[str, str, str]] = {}

    for m in re.finditer(
        r'\b(?:prc|vm|bi|ut|ad|ec|mk_core|rc)\(\s*"([^"]+)"\s*,\s*"([^"]+)"\s*,\s*"([^"]+)"',
        combined,
    ):
        sym, mod, fn = m.groups()
        routes[sym] = ("rt_core", mod, fn)

    for m in re.finditer(
        r'\b(?:osr|mk_os|ro)\(\s*"([^"]+)"\s*,\s*"([^"]+)"\s*,\s*"([^"]+)"',
        combined,
    ):
        sym, mod, fn = m.groups()
        routes[sym] = ("rt_os", mod, fn)

    for m in re.finditer(r'\btty\(\s*"([^"]+)"\s*,\s*"([^"]+)"', combined):
        sym, fn = m.groups()
        routes[sym] = ("rt_os", "os_tty_raw", fn)

    for m in re.finditer(r'\b(?:mk_w0|w0)\(\s*"([^"]+)"\s*,\s*"([^"]+)"', combined):
        sym, intr = m.groups()
        routes[sym] = ("wave0", "wave0_backend", intr)

    return routes, wave0_set


def check_x64_ir_rt_wiring(repo_root: Path) -> dict[str, Any]:
    x64_dir = repo_root / "zed/backend/x64_full"
    ir_rt_ops: set[str] = set()
    if x64_dir.is_dir():
        for path in sorted(x64_dir.glob("*.zed")):
            if path.name.endswith("_test.zed") or path.name.endswith("_tests.zed"):
                continue
            text = path.read_text(encoding="utf-8")
            ir_rt_ops.update(re.findall(r"\bIR_RT_[A-Z0-9_]+\b", text))
    return {
        "wired": len(ir_rt_ops) >= 4,
        "ir_rt_opcode_count": len(ir_rt_ops),
        "ir_rt_opcodes": sorted(ir_rt_ops)[:20],
    }


def audit_style_and_checks(
    repo_root: Path, compiler: Path, v21_compiler: Path | None
) -> dict[str, Any]:
    ext_dir = repo_root / "zed/prelude/rt_kernel_ext"
    files = sorted(ext_dir.glob("*.zed"))
    if len(files) < 3:
        raise RuntimeError(f"expected >= 3 .zed files under {ext_dir}, found {len(files)}")

    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    per_file: list[dict[str, Any]] = []
    for path in files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        max_col = max((len(l) for l in lines), default=0)
        line_limit = STYLE_LINE_LIMITS.get(path.name, 500)
        has_pure_caps = "PortCaps = [];" in text

        fn_starts = [i for i, l in enumerate(lines) if fn_re.match(l)]
        max_fn = 0
        for idx, s in enumerate(fn_starts):
            e = fn_starts[idx + 1] if idx + 1 < len(fn_starts) else len(lines)
            while e > s and (lines[e - 1].strip() == "" or lines[e - 1].startswith("//")):
                e -= 1
            max_fn = max(max_fn, e - s)

        if len(lines) > line_limit:
            raise RuntimeError(f"{path.name}: {len(lines)}L exceeds limit {line_limit}L")
        if max_col > 110:
            raise RuntimeError(f"{path.name}: max column {max_col}C exceeds 110C")
        if max_fn > 80:
            raise RuntimeError(f"{path.name}: max function {max_fn}L exceeds 80L")
        if not has_pure_caps:
            raise RuntimeError(f"{path.name}: missing `PortCaps = [];`")

        run_cmd([str(compiler), "fmt", "--check", str(path)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(path)], cwd=repo_root)
        v21_ok = False
        if v21_compiler is not None and v21_compiler.is_file() and os.access(v21_compiler, os.X_OK):
            run_cmd([str(v21_compiler), "check", str(path)], cwd=repo_root)
            v21_ok = True

        per_file.append(
            {
                "file": path.relative_to(repo_root).as_posix(),
                "lines": len(lines),
                "line_limit": line_limit,
                "max_col": max_col,
                "max_fn_lines": max_fn,
                "port_caps_pure": has_pure_caps,
                "fmt_check": True,
                "stage2_latest_check": True,
                "stage2_v21_check": v21_ok,
            }
        )

    return {"ok": True, "files": per_file}


def compile_and_run_rtg_suite(
    repo_root: Path, compiler: Path, cc_bin: str, tmp_dir: Path
) -> tuple[dict[str, Any], Path]:
    rtg_zed = repo_root / "zed/prelude/rt_kernel_ext/rtke_kernel_ext_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"

    rtg_o = tmp_dir / "rtke_rtg.o"
    rt_shim_o = tmp_dir / "rt_shim.o"
    main_c = tmp_dir / "rtke_main.c"
    rtg_bin = tmp_dir / "rtke_rtg_bin"

    run_cmd([str(compiler), "emit-obj", str(rtg_zed), str(rtg_o)], cwd=repo_root)
    run_cmd(
        [
            cc_bin,
            "-O2",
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
    main_c.write_text(LEAK_CHECK_MAIN_C, encoding="utf-8")
    run_cmd(
        [
            cc_bin,
            "-O2",
            "-no-pie",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(main_c),
            str(rtg_o),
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
    proc = run_cmd([str(rtg_bin)], cwd=repo_root, env=strict_env)
    m = re.search(r"RTKE_RTG_RESULT rc=(-?\d+) live=(-?\d+)", proc.stdout)
    if not m:
        raise RuntimeError(f"unexpected RTG output: {proc.stdout!r}")
    rc_val, live_val = int(m.group(1)), int(m.group(2))
    if rc_val != 0 or live_val != 0:
        raise RuntimeError(f"RTG failed: rc={rc_val} live={live_val}")

    return (
        {
            "ok": True,
            "suite": rtg_zed.relative_to(repo_root).as_posix(),
            "rc": rc_val,
            "live_objects": live_val,
            "strict_env": {"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"},
        },
        rt_shim_o,
    )


def build_readiness_report(
    repo_root: Path,
    non_circ: dict[str, Any],
    style_rep: dict[str, Any],
    rtg_rep: dict[str, Any],
    rt_shim_o: Path,
) -> dict[str, Any]:
    sym_sets = extract_c_shim_s1_symbols(repo_root, rt_shim_o)
    routes, wave0_intrinsics = parse_route_tables(repo_root)

    prelude_dirs = {
        name: scan_prelude_dir_fns(repo_root / "zed/prelude" / name)
        for name in ("rt_core", "rt_os", "rt_kernel", "rt_kernel_ext", "rt_dropin")
    }

    rt_core_fns = prelude_dirs["rt_core"]
    rt_os_fns = prelude_dirs["rt_os"]
    all_s1 = sym_sets["nm_all_s1"]
    all_rt_shim_exports = sorted(set(all_s1) | set(sym_sets["nm_other"]))

    mapped_s1 = 0
    unmapped_s1: list[str] = []
    broken_s1: list[dict[str, str]] = []
    tier_counts = {"rt_core": 0, "rt_os": 0, "wave0": 0}

    for sym in all_s1:
        if sym not in routes:
            unmapped_s1.append(sym)
            continue
        tier, mod, fn = routes[sym]
        target_ok = (
            (tier == "rt_core" and mod in rt_core_fns and fn in rt_core_fns[mod])
            or (tier == "rt_os" and mod in rt_os_fns and fn in rt_os_fns[mod])
            or (tier == "wave0" and fn in wave0_intrinsics)
        )
        if not target_ok:
            broken_s1.append({"symbol": sym, "tier": tier, "module": mod, "fn": fn})
            continue
        mapped_s1 += 1
        tier_counts[tier] += 1

    # Check direct drop-in coverage across rt_kernel / rt_kernel_ext / rt_dropin.
    dropin_syms: set[str] = set()
    for layer in ("rt_kernel", "rt_kernel_ext", "rt_dropin"):
        for fns in prelude_dirs[layer].values():
            dropin_syms.update(fns)
    direct_dropin_s1 = sum(1 for sym in all_s1 if sym in dropin_syms)

    codegen_info = check_x64_ir_rt_wiring(repo_root)

    rt_kernel_ext_ready = non_circ["ok"] and style_rep["ok"] and rtg_rep["ok"]
    tier0_ready = rt_kernel_ext_ready and non_circ["rt_kernel_present"]
    tier1_ready = len(prelude_dirs["rt_dropin"]) > 0 and direct_dropin_s1 == len(all_s1)
    codegen_wired = bool(codegen_info["wired"])
    ready_to_delete_c_shim = (
        mapped_s1 == len(all_s1)
        and len(unmapped_s1) == 0
        and len(broken_s1) == 0
        and non_circ["ok"]
        and tier0_ready
        and tier1_ready
        and codegen_wired
        and rtg_rep["ok"]
    )

    return {
        "stage": "Z2c",
        "non_circular_check": non_circ,
        "style_and_compiler_gates": style_rep,
        "rtg_verification": rtg_rep,
        "symbol_audit": {
            "rt_shim_c_s1_count": len(sym_sets["rt_shim_c_s1"]),
            "rt_shim_ecs_h_s1_count": len(sym_sets["rt_shim_ecs_h_s1"]),
            "rt_shim_o_s1_total": len(all_s1),
            "rt_shim_o_all_exports": len(all_rt_shim_exports),
            "mapped": mapped_s1,
            "unmapped_count": len(unmapped_s1),
            "broken_target_count": len(broken_s1),
            "mapped_pct": round((100.0 * mapped_s1 / len(all_s1)), 2) if all_s1 else 0.0,
            "by_route_tier": tier_counts,
            "direct_dropin_s1_count": direct_dropin_s1,
            "unmapped_sample": unmapped_s1[:10],
            "broken_sample": broken_s1[:10],
        },
        "prelude_layers": {
            name: {
                "present": len(mods) > 0,
                "module_count": len(mods),
                "public_fn_count": sum(len(fs) for fs in mods.values()),
            }
            for name, mods in prelude_dirs.items()
        },
        "codegen_x64_full": codegen_info,
        "mapped": mapped_s1,
        "rt_kernel_ext_ready": rt_kernel_ext_ready,
        "tier0_ready": tier0_ready,
        "tier1_ready": tier1_ready,
        "codegen_wired": codegen_wired,
        "ready_to_delete_c_shim": ready_to_delete_c_shim,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Zero-C-Shim Stage Z2c cutover builder, non-circularity auditor & readiness gate."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to primary stage2 Zed compiler (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--v21-compiler",
        default=os.environ.get("ZED_STAGE2_V21_COMPILER", "/tmp/stage2_v21_s0"),
        help="Path to stage2_v21_s0 compiler for cross-check (default: /tmp/stage2_v21_s0)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="C99 compiler for native RTG linking & nm symbol audit (default: cc)",
    )
    parser.add_argument(
        "--require-ready-to-delete",
        action="store_true",
        help="Exit non-zero unless ready_to_delete_c_shim is true",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    v21_compiler = Path(args.v21_compiler) if args.v21_compiler else None
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    if shutil.which(args.cc) is None:
        raise RuntimeError(f"C compiler not found in PATH: {args.cc}")

    non_circ = audit_non_circular_files(repo_root)
    if not non_circ["ok"]:
        print(json.dumps({"non_circular_check": non_circ}, indent=2))
        raise RuntimeError(
            f"circular runtime allocation detected in raw kernel modules: {non_circ['violations']}"
        )

    style_rep = audit_style_and_checks(repo_root, compiler, v21_compiler)

    tmp_dir = Path(tempfile.mkdtemp(prefix="54f_cutover_"))
    try:
        rtg_rep, rt_shim_o = compile_and_run_rtg_suite(repo_root, compiler, args.cc, tmp_dir)
        report = build_readiness_report(repo_root, non_circ, style_rep, rtg_rep, rt_shim_o)
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    print(json.dumps(report, indent=2))

    sym = report["symbol_audit"]
    if sym["unmapped_count"] != 0 or sym["broken_target_count"] != 0:
        raise RuntimeError(
            f"C-shim symbol audit failed: unmapped={sym['unmapped_count']} "
            f"broken={sym['broken_target_count']}"
        )
    if args.require_ready_to_delete and not report["ready_to_delete_c_shim"]:
        raise RuntimeError("ready_to_delete_c_shim is false (remaining cutover stages not yet landed)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
