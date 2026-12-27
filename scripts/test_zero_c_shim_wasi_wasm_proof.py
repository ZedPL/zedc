#!/usr/bin/env python3
"""Stage Z14 Hand-Assembled WASI Preview 1 WASM32 Demonstration Proof.

End-to-end verification of `zed/prelude/rt_exports_wasi/`:
1. Audits style (`<=500L`, `<=110C`, `<=80L`/fn, `PortCaps = []`), `fmt --check`, and `check`
   across every `.zed` file in `zed/prelude/rt_exports_wasi/`.
2. Compiles `rt_exp_wasi_p1.zed` via `stage2 emit-obj` and audits `nm` for all 14 `wasi_model_*`
   reference-model symbols and ZERO ABI-incompatible `s1_*` C exports (Q426).
3. Compiles and runs standalone native RTG suite `rt_exp_wasi_rtg_tests.zed` under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` leaks).
4. Extracts all 4 hand-assembled WASM32 WASI Preview 1 demonstration `.wasm` binaries emitted by
   `rt_exp_wasi_wasm_emit.zed` (not compiler-emitted Zed programs) and validates with `wasm-validate`.
5. Audits `wasm2wat` disassembly: ONLY `wasi_snapshot_preview1` imports (`fd_read`, `fd_write`,
   `clock_time_get`, `proc_exit`, `args_sizes_get`, `args_get`), ZERO `env`/`wasi-libc`/`rt_shim`
   imports/exports, real `memory.grow` + `memory.size`, `"memory"` + `"_start"` + 12 `"s1_*"` exports.
6. Executes all 4 `.wasm` binaries LIVE under `wasmtime` (mode 0 happy path + slab reuse + stdout
   `rc=0`; mode 1 `rc=42`; mode 2 leak-trap `rc=86`; mode 3 70 KiB `memory.grow` + `fd_read` echo
   `rc=0`) and cleans up all temporary files unconditionally.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REQUIRED_WASI_MODEL_FUNCS: tuple[str, ...] = (
    "wasi_model_memory_size",
    "wasi_model_memory_grow",
    "wasi_model_heap_alloc",
    "wasi_model_heap_alloc_bytes",
    "wasi_model_rc_dup",
    "wasi_model_rc_drop",
    "wasi_model_heap_live_objects",
    "wasi_model_verify_live_zero",
    "wasi_model_stdout_write",
    "wasi_model_stdin_read",
    "wasi_model_clock_now",
    "wasi_model_argc",
    "wasi_model_argv",
    "wasi_model_proc_exit",
)

REQUIRED_WASI_IMPORTS: tuple[str, ...] = (
    "fd_read",
    "fd_write",
    "clock_time_get",
    "proc_exit",
    "args_sizes_get",
    "args_get",
)

REQUIRED_WASM_S1_EXPORTS: tuple[str, ...] = (
    "memory",
    "_start",
    "s1_heap_alloc",
    "s1_rc_dup",
    "s1_rc_drop",
    "s1_heap_live_objects",
    "s1_verify_live_zero",
    "s1_stdout_write",
    "s1_stdin_read",
    "s1_clock_now",
    "s1_argc",
    "s1_argv_buf_size",
    "s1_argv",
    "s1_proc_exit",
)

FORBIDDEN_WAT_TOKENS: tuple[str, ...] = (
    '(import "env"',
    "wasi-libc",
    "rt_shim",
    "__libc_start_main",
    "__wasm_call_ctors",
)

MAIN_SHIM_C = """
extern void s1_init_argv(int, char **);
extern long long zed_main(void);
int main(int c, char **v) { s1_init_argv(c, v); return (int)zed_main(); }
"""

DUMP_WASM_ZED = """PortCaps = [];
import rt_exp_wasi_wasm_emit.{emit_wasi_p1_bridge_wasm};

@foreign("c", "putchar")
local put_ch: (c: int) -> int;

local hex_nib(n: int) -> int = if n < 10 { 48 + n } else { 87 + n };

local dump_mode(mode: int) -> int {
    bs = emit_wasi_p1_bridge_wasm(mode);
    _ = loop {
        initial i = 0;
        while i < bs.len;
        b = bs[i] else #outOfBounds -> 0;
        _ = put_ch(hex_nib(b div 16));
        _ = put_ch(hex_nib(b mod 16));
        i' = i + 1;
    };
    _ = put_ch(10);
    0
}

main() -> int {
    _ = dump_mode(0);
    _ = dump_mode(1);
    _ = dump_mode(2);
    _ = dump_mode(3);
    0
}
"""


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    stdin_text: str | None = None,
    expect_rc: int | None = 0,
) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        input=stdin_text,
        capture_output=True,
        text=True,
    )
    if expect_rc is not None and proc.returncode != expect_rc:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}, expected {expect_rc}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def audit_style_fmt_and_check(repo_root: Path, compiler: Path) -> None:
    wasi_dir = repo_root / "zed/prelude/rt_exports_wasi"
    files = sorted(wasi_dir.glob("*.zed"))
    if len(files) < 4:
        raise RuntimeError(f"expected >= 4 .zed files in {wasi_dir}, got {len(files)}")

    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    for f in files:
        lines = f.read_text(encoding="utf-8").splitlines()
        if len(lines) > 500:
            raise RuntimeError(f"{f.name}: {len(lines)} lines exceeds 500-line limit")
        if "PortCaps = [];" not in lines:
            raise RuntimeError(f"{f.name}: missing `PortCaps = [];`")
        for idx, line in enumerate(lines, start=1):
            if len(line) > 110:
                raise RuntimeError(f"{f.name}:{idx}: {len(line)} cols exceeds 110-col limit")
        fn_starts = [i for i, ln in enumerate(lines) if fn_re.match(ln)]
        for k, start in enumerate(fn_starts):
            end = fn_starts[k + 1] if k + 1 < len(fn_starts) else len(lines)
            span = end - start
            if span > 80:
                raise RuntimeError(f"{f.name}:{start + 1}: function span {span} > 80 lines")
        run_cmd([str(compiler), "fmt", "--check", str(f)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(f)], cwd=repo_root)
    print(f"[1/6] Style/purity/fmt/check PASS ({len(files)} .zed files, <=500L, <=110C, <=80L/fn)")


def audit_c_exports(repo_root: Path, compiler: Path, tmp_dir: Path) -> None:
    obj = tmp_dir / "rt_exp_wasi_p1.o"
    src = repo_root / "zed/prelude/rt_exports_wasi/rt_exp_wasi_p1.zed"
    run_cmd([str(compiler), "emit-obj", str(src), str(obj)], cwd=repo_root)
    nm_out = run_cmd(["nm", str(obj)]).stdout
    defined = set(re.findall(r"\bT\s+([A-Za-z0-9_]+)", nm_out))
    bad_s1 = sorted(sym for sym in defined if sym.startswith("s1_"))
    if bad_s1:
        raise RuntimeError(f"rt_exp_wasi_p1.o must not export ABI-incompatible s1_* symbols (Q426): {bad_s1}")
    missing = [sym for sym in REQUIRED_WASI_MODEL_FUNCS if sym not in defined]
    if missing:
        raise RuntimeError(f"rt_exp_wasi_p1.o missing wasi_model_* symbols: {missing}")
    print(
        f"[2/6] Pure-Zed WasiRt reference-model audit PASS "
        f"({len(REQUIRED_WASI_MODEL_FUNCS)}/14 wasi_model_* funcs, 0 ABI-incompatible s1_* exports)"
    )


def build_native_shims(repo_root: Path, cc_bin: str, tmp_dir: Path) -> tuple[Path, Path]:
    rt_shim_o = tmp_dir / "rt_shim.o"
    main_shim_c = tmp_dir / "main_shim.c"
    main_shim_o = tmp_dir / "main_shim.o"
    main_shim_c.write_text(MAIN_SHIM_C, encoding="utf-8")
    run_cmd(
        [
            cc_bin,
            "-O2",
            "-ffp-contract=off",
            "-c",
            str(repo_root / "zed/selfhost/stage1_driver/rt_shim.c"),
            "-o",
            str(rt_shim_o),
        ],
        cwd=repo_root,
    )
    run_cmd([cc_bin, "-O2", "-c", str(main_shim_c), "-o", str(main_shim_o)], cwd=repo_root)
    return rt_shim_o, main_shim_o


def run_native_rtg(
    repo_root: Path, compiler: Path, cc_bin: str, rt_shim_o: Path, main_shim_o: Path, tmp_dir: Path
) -> None:
    rtg_zed = repo_root / "zed/prelude/rt_exports_wasi/rt_exp_wasi_rtg_tests.zed"
    rtg_o = tmp_dir / "rt_exp_wasi_rtg_tests.o"
    rtg_bin = tmp_dir / "rt_exp_wasi_rtg_bin"
    run_cmd([str(compiler), "emit-obj", str(rtg_zed), str(rtg_o)], cwd=repo_root)
    run_cmd(
        [cc_bin, "-O2", str(main_shim_o), str(rtg_o), str(rt_shim_o), "-lm", "-lpthread", "-o", str(rtg_bin)],
        cwd=repo_root,
    )
    env = dict(os.environ)
    env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
    env["ZED_RT_STRICT"] = "1"
    run_cmd([str(rtg_bin)], env=env, expect_rc=0)
    print("[3/6] Standalone native RTG PASS (ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, rc=0, 0 leaks)")


def extract_and_validate_wasms(
    repo_root: Path,
    compiler: Path,
    cc_bin: str,
    rt_shim_o: Path,
    main_shim_o: Path,
    wasm_validate: str,
    wasm2wat: str,
    tmp_dir: Path,
) -> dict[str, Path]:
    pkg_dir = tmp_dir / "dump_pkg"
    pkg_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(repo_root / "zed/prelude/rt_exports_wasi/zed.manifest", pkg_dir / "zed.manifest")
    shutil.copy2(
        repo_root / "zed/prelude/rt_exports_wasi/rt_exp_wasi_wasm_emit.zed",
        pkg_dir / "rt_exp_wasi_wasm_emit.zed",
    )
    dump_zed = pkg_dir / "dump_wasm.zed"
    dump_zed.write_text(DUMP_WASM_ZED, encoding="utf-8")
    dump_o = tmp_dir / "dump_wasm.o"
    dump_bin = tmp_dir / "dump_wasm_bin"
    run_cmd([str(compiler), "emit-obj", str(dump_zed), str(dump_o)], cwd=repo_root)
    run_cmd(
        [cc_bin, "-O2", str(main_shim_o), str(dump_o), str(rt_shim_o), "-lm", "-lpthread", "-o", str(dump_bin)],
        cwd=repo_root,
    )
    env = dict(os.environ)
    env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
    env["ZED_RT_STRICT"] = "1"
    hex_lines = run_cmd([str(dump_bin)], env=env, expect_rc=0).stdout.strip().splitlines()
    if len(hex_lines) != 4:
        raise RuntimeError(f"expected 4 wasm binaries from pure-Zed emitter, got {len(hex_lines)}")

    names = ("ok", "exit42", "leak86", "grow_echo")
    paths: dict[str, Path] = {}
    for name, hx in zip(names, hex_lines):
        raw = bytes.fromhex(hx.strip())
        out_p = tmp_dir / f"z14_wasi_{name}.wasm"
        out_p.write_bytes(raw)
        run_cmd([wasm_validate, str(out_p)], expect_rc=0)
        paths[name] = out_p
    print(f"[4/6] Pure-Zed WASM32 binary emission + wasm-validate PASS (4/4 modules valid)")

    wat = run_cmd([wasm2wat, str(paths["ok"])], expect_rc=0).stdout
    for tok in FORBIDDEN_WAT_TOKENS:
        if tok in wat:
            raise RuntimeError(f"forbidden CRT/libc/env token in WASM disassembly: {tok}")
    for imp in REQUIRED_WASI_IMPORTS:
        needle = f'(import "wasi_snapshot_preview1" "{imp}"'
        if needle not in wat:
            raise RuntimeError(f"missing WASI Preview 1 import in WAT: {needle}")
    for exp in REQUIRED_WASM_S1_EXPORTS:
        needle = f'(export "{exp}"'
        if needle not in wat:
            raise RuntimeError(f"missing WASM export in WAT: {needle}")
    if "memory.grow" not in wat or "memory.size" not in wat:
        raise RuntimeError("missing linear-memory `memory.grow` / `memory.size` in WASM allocator")
    print(
        "[5/6] wasm2wat zero-C-shim / zero-wasi-libc audit PASS "
        "(6/6 wasi_snapshot_preview1 imports, 13/13 exports, memory.grow present, 0 forbidden tokens)"
    )
    return paths


def run_live_wasmtime(wasmtime_bin: str, paths: dict[str, Path]) -> None:
    r0 = run_cmd([wasmtime_bin, str(paths["ok"]), "--", "--zero-shim", "stage-z14"], expect_rc=0)
    if r0.stdout != "WASI_P1_ZERO_SHIM_OK\n":
        raise RuntimeError(f"mode 0 stdout mismatch: {r0.stdout!r}")

    run_cmd([wasmtime_bin, str(paths["exit42"])], expect_rc=42)
    run_cmd([wasmtime_bin, str(paths["leak86"])], expect_rc=86)

    echo_in = "ZED_WASI_ECHO_OK\n"
    r3 = run_cmd([wasmtime_bin, str(paths["grow_echo"])], stdin_text=echo_in, expect_rc=0)
    if r3.stdout != echo_in:
        raise RuntimeError(f"mode 3 echo stdout mismatch: {r3.stdout!r}")
    print(
        "[6/6] LIVE wasmtime execution PASS "
        "(mode0 rc=0 + slab reuse + stdout, mode1 rc=42, mode2 leak-trap rc=86, mode3 70KiB grow+echo rc=0)"
    )



HOST_WASM_AUDIT_JS = """
const fs = require("fs");
const assert = (cond, msg) => {
  if (!cond) { console.error("HOST_WASM_AUDIT_FAIL:", msg); process.exit(1); }
};
(async () => {
  const bytes = fs.readFileSync(process.argv[2]);
  const imports = {
    wasi_snapshot_preview1: {
      fd_read: () => 0,
      fd_write: () => 0,
      clock_time_get: () => 0,
      proc_exit: () => {},
      args_sizes_get: () => 0,
      args_get: () => 0,
    },
  };
  const { instance } = await WebAssembly.instantiate(bytes, imports);
  const ex = instance.exports;
  const u32 = () => new Uint32Array(ex.memory.buffer);

  // 1. 16-byte alignment check across odd and 8-byte-odd sizes
  const a24 = ex.s1_heap_alloc(24);
  const a40 = ex.s1_heap_alloc(40);
  const a100 = ex.s1_heap_alloc(100);
  assert(a24 > 0 && a24 % 16 === 0, `a24 not 16-byte aligned: ${a24}`);
  assert(a40 > 0 && a40 % 16 === 0, `a40 not 16-byte aligned: ${a40}`);
  assert(a100 > 0 && a100 % 16 === 0, `a100 not 16-byte aligned: ${a100}`);
  assert(ex.s1_heap_live_objects() === 3, "live != 3 after 3 allocs");
  assert(ex.s1_rc_drop(a24) === 1, "drop a24");
  assert(ex.s1_rc_drop(a40) === 1, "drop a40");
  assert(ex.s1_rc_drop(a100) === 1, "drop a100");
  assert(ex.s1_heap_live_objects() === 0, "live != 0 after drops");

  // 2. s1_rc_dup must increment RC (catches no-op s1_rc_dup)
  const p = ex.s1_heap_alloc(32);
  u32()[p >>> 2] = 0xCAFEBABE;
  assert(ex.s1_rc_dup(p) === p, "dup 1 returned wrong ptr");
  assert(ex.s1_rc_dup(p) === p, "dup 2 returned wrong ptr");
  assert(ex.s1_rc_drop(p) === 0, "1st drop of rc=3 must not free");
  assert(ex.s1_heap_live_objects() === 1, "live must remain 1 after 1st drop");
  const probe = ex.s1_heap_alloc(32);
  assert(probe !== p, "still-live duped block was prematurely reused");
  assert(u32()[p >>> 2] === 0xCAFEBABE, "duped block payload corrupted");
  assert(ex.s1_rc_drop(probe) === 1, "drop probe");
  assert(ex.s1_rc_drop(p) === 0, "2nd drop of rc=3 must not free");
  assert(ex.s1_heap_live_objects() === 1, "live must remain 1 after 2nd drop");
  assert(ex.s1_rc_drop(p) === 1, "3rd drop of rc=3 must free");
  assert(ex.s1_heap_live_objects() === 0, "live must be 0 after 3rd drop");

  // 3. Multi-block LIFO free-list chaining + class-0 (<=48B) vs class-1 (49..240B) separation
  const s1 = ex.s1_heap_alloc(32);
  const s2 = ex.s1_heap_alloc(32);
  const m1 = ex.s1_heap_alloc(128);
  const m2 = ex.s1_heap_alloc(128);
  u32()[s1 >>> 2] = 0x11111111;
  u32()[s2 >>> 2] = 0x22222222;
  u32()[m1 >>> 2] = 0x33333333;
  u32()[m2 >>> 2] = 0x44444444;
  assert(ex.s1_rc_drop(s1) === 1 && ex.s1_rc_drop(s2) === 1, "drop small pair");
  assert(ex.s1_rc_drop(m1) === 1 && ex.s1_rc_drop(m2) === 1, "drop med pair");
  const rm1 = ex.s1_heap_alloc(128);
  const rm2 = ex.s1_heap_alloc(128);
  const rs1 = ex.s1_heap_alloc(32);
  const rs2 = ex.s1_heap_alloc(32);
  assert(rm1 === m2 && rm2 === m1, `med LIFO/class separation failed: ${rm1},${rm2} vs ${m2},${m1}`);
  assert(rs1 === s2 && rs2 === s1, `small LIFO/class separation failed: ${rs1},${rs2} vs ${s2},${s1}`);
  assert(ex.s1_rc_drop(rm1) === 1 && ex.s1_rc_drop(rm2) === 1, "drop reused med");
  assert(ex.s1_rc_drop(rs1) === 1 && ex.s1_rc_drop(rs2) === 1, "drop reused small");

  // 4. Second free-list upper limit = 256B total (payload <= 240B reused; > 240B NOT reused)
  const b240 = ex.s1_heap_alloc(240);
  assert(b240 % 16 === 0, "b240 aligned");
  assert(ex.s1_rc_drop(b240) === 1, "drop b240");
  const b240_r = ex.s1_heap_alloc(240);
  assert(b240_r === b240, "240B payload (total 256B) must reuse class-1 free list");
  assert(ex.s1_rc_drop(b240_r) === 1, "drop b240_r");

  const b241 = ex.s1_heap_alloc(241);
  assert(b241 % 16 === 0, "b241 aligned");
  assert(ex.s1_rc_drop(b241) === 1, "drop b241");
  const b241_n = ex.s1_heap_alloc(241);
  assert(b241_n > b241, `241B payload (total 272B > 256B) must NOT reuse free list: ${b241_n} vs ${b241}`);
  assert(ex.s1_rc_drop(b241_n) === 1, "drop b241_n");

  assert(ex.s1_heap_live_objects() === 0 && ex.s1_verify_live_zero() === 1, "final live_zero");
  console.log("HOST_WASM_AUDIT_OK");
})().catch((e) => { console.error(e); process.exit(1); });
"""


def run_host_wasm_export_audit(node_bin: str, wasm_path: Path, tmp_dir: Path) -> None:
    js_path = tmp_dir / "host_wasm_audit.js"
    js_path.write_text(HOST_WASM_AUDIT_JS, encoding="utf-8")
    out = run_cmd([node_bin, str(js_path), str(wasm_path)], expect_rc=0).stdout.strip()
    if out != "HOST_WASM_AUDIT_OK":
        raise RuntimeError(f"host WASM export audit unexpected output: {out!r}")
    print(
        "[7/7] LIVE host WASM export audit PASS "
        "(16B align, s1_rc_dup RC>1, multi-block LIFO, class-0/1 separation, 256B cap, 0 leaks)"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description="Stage Z14 WASI Preview 1 WASM32 zero-C-shim proof")
    ap.add_argument("--compiler", default=os.environ.get("ZEDC_BIN", "/working_dir/stage2_latest"))
    ap.add_argument("--cc", default=shutil.which("cc") or "cc")
    ap.add_argument("--wasmtime", default=shutil.which("wasmtime") or "wasmtime")
    ap.add_argument("--wasm-validate", default=shutil.which("wasm-validate") or "wasm-validate")
    ap.add_argument("--wasm2wat", default=shutil.which("wasm2wat") or "wasm2wat")
    ap.add_argument("--node", default=shutil.which("node") or "node")
    args = ap.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler).resolve()
    if not compiler.is_file():
        raise RuntimeError(f"compiler not found: {compiler}")

    tmp_dir = Path(tempfile.mkdtemp(prefix="z14_wasi_proof_"))
    try:
        audit_style_fmt_and_check(repo_root, compiler)
        audit_c_exports(repo_root, compiler, tmp_dir)
        rt_shim_o, main_shim_o = build_native_shims(repo_root, args.cc, tmp_dir)
        run_native_rtg(repo_root, compiler, args.cc, rt_shim_o, main_shim_o, tmp_dir)
        paths = extract_and_validate_wasms(
            repo_root,
            compiler,
            args.cc,
            rt_shim_o,
            main_shim_o,
            args.wasm_validate,
            args.wasm2wat,
            tmp_dir,
        )
        run_live_wasmtime(args.wasmtime, paths)
        run_host_wasm_export_audit(args.node, paths["ok"], tmp_dir)
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    print(
        "STAGE_Z14_WASI_P1_WASM32_CRT_FREE_PROOF: ALL 7/7 GATES PASS "
        "(ZERO rt_shim.c / ZERO wasi-libc / 0 leaks)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
