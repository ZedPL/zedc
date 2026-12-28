#!/usr/bin/env python3
"""Pre-v0.9.1 Mandatory Valgrind Complex Benchmarks Gate (`agy62x`).

Compiles and runs 20+ curated complex Zed benchmarks across `zed-impl/benchmarks` and
`zed-benchmarks` (plus an inline 5-level nested collection CoW/overwrite/remove stress workload
and optional `zedc check`/`emit-obj` self-check) under Valgrind Memcheck with
`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` in `--mode pure` (default, pure-Zed
`libzed_rt_pure_full.a + z20a_start.o` via `ld.lld -static -nostdlib`, ZERO `rt_shim.c`, ZERO `gcc`),
`--mode legacy` (pre-delete only), or `--mode both`, plus a mandatory fail-closed negative control.
"""

from __future__ import annotations

import argparse, dataclasses, datetime, json, os, re, shutil, stat, subprocess, sys, tempfile, time
from pathlib import Path
from typing import Any, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
RT_SHIM_C = REPO_ROOT / "zed/selfhost/stage1_driver/rt_shim.c"
MCP_TTY_C = REPO_ROOT / "zed/selfhost/zedc_full/mcp_tty_bridge.c"
DEFAULT_EXT_ROOT = Path("/home/luke/Work/zed-benchmarks")
VG_ERR_EXIT = 99
VG_BASE_FLAGS = (
    "--tool=memcheck", "--leak-check=full", "--show-leak-kinds=all", "--track-origins=yes",
    f"--error-exitcode={VG_ERR_EXIT}", "--errors-for-leak-kinds=definite,indirect,possible",
)
MAIN_SHIM_C = (
    "#include <stdint.h>\nextern void s1_init_argv(int, char **);\nextern int64_t zed_main(int64_t);\n"
    "int main(int c, char **v) { s1_init_argv(c, v); return (int)zed_main(0); }\n"
)
NEG_CTRL_C = (
    "#include <stdlib.h>\n#include <stdio.h>\nint main(void) {\n"
    "    unsigned char *b = (unsigned char *)malloc(64); if (!b) return 2;\n"
    '    b[0] = 42; volatile unsigned char oob = b[80]; printf("neg:%u\\n", (unsigned)oob); return 0;\n}\n'
)
NEG_CTRL_PURE_ZED = (
    'PortCaps = [];\n@foreign("c", "__rt_load_u64")\nlocal raw_ld: (addr: int) -> int;\n'
    "main() -> int = raw_ld(4096);\n"
)


def has_legacy_shims() -> bool:
    return RT_SHIM_C.is_file() and MCP_TTY_C.is_file()

INLINE_NESTED_5LEVEL_ZED = """\
PortCaps = [];
struct Quat { w: f64, x: f64, y: f64, z: f64 }
struct Bucket { label: Utf8String, nums: [int], rot: Quat }

local mk_bkt(k: int, tag: Utf8String) -> Bucket = Bucket(
    label: tag ++ "_${k}", nums: [k, k * 3 + 1, k * 7 + 11],
    rot: Quat(w: 1.0, x: f64(k), y: 0.5, z: -0.25),
);

local stress_3level() -> int {
    base_s: [Map(Utf8String, [Utf8String])] = for i in 0..<6 {
        Map().set("a_${i}", ["x_${i}", "y_${i}"]).set("b_${i}", ["z_${i}"])
    };
    base_i: [Map(int, [int])] = for i in 0..<4 { Map().set(i, [i, i + 10, i + 20]) };
    snap = base_s;
    m0 = snap[0] else #outOfBounds -> Map();
    v0 = (m0["a_0"] else #notFound -> []).push("extra_cow");
    sl = (snap.set(0, m0.set("a_0", v0).remove("b_0")) else #outOfBounds -> snap).slice(0, 4);
    n0 = ((snap[0] else #outOfBounds -> Map())["a_0"] else #notFound -> []).len;
    n1 = ((sl[0] else #outOfBounds -> Map())["a_0"] else #notFound -> []).len;
    if n0 == 2 && n1 == 3 && sl.len == 4 && base_i.len == 4 { n1 + snap.len } else { -1 }
}

local stress_5level() -> int {
    root: Map(Utf8String, [Map(int, [Bucket])]) = loop r {
        initial .rm: Map(Utf8String, [Map(int, [Bucket])]) = Map();
        while r < 4;
        arr: [Map(int, [Bucket])] = for i in 0..<4 {
            loop j {
                initial .m: Map(int, [Bucket]) = Map();
                while j < 4;
                m' = m.set(j, [mk_bkt(r * 16 + i * 4 + j, "r${r}"), mk_bkt(j + 100, "aux")]);
            }.m
        };
        rm' = rm.set("grp_${r}", arr);
    }.rm;
    snap = root;
    g0 = snap["grp_0"] else #notFound -> [];
    im0 = g0[0] else #outOfBounds -> Map();
    bs0 = im0[0] else #notFound -> [];
    b0 = bs0[0] else #outOfBounds -> mk_bkt(0, "d");
    b0u = b0 with { label = b0.label ++ "_mut", nums = b0.nums.push(999), rot = b0.rot with { w = 3.0 } };
    bs1 = (bs0.set(0, b0u) else #outOfBounds -> bs0).push(mk_bkt(77, "new"));
    g1 = g0.set(0, im0.set(0, bs1).remove(3)) else #outOfBounds -> g0;
    root2 = snap.set("grp_0", g1).remove("grp_3");
    ks: Set(Utf8String) = Set().insert("grp_0").insert("grp_1").insert("grp_2");
    o0 = (snap["grp_0"] else #notFound -> [])[0] else #outOfBounds -> Map();
    n0 = (root2["grp_0"] else #notFound -> [])[0] else #outOfBounds -> Map();
    (old_n, new_n) = ((o0[0] else #notFound -> []).len, (n0[0] else #notFound -> []).len);
    has3_old = match snap.get("grp_3") { #notFound -> false, _ -> true };
    has3_new = match root2.get("grp_3") { #notFound -> false, _ -> true };
    if old_n == 2 && new_n == 3 && has3_old && !has3_new && ks.contains("grp_0") {
        root2.len * 10 + new_n
    } else { -1 }
}

main() -> int {
    (r3, r5) = (stress_3level(), stress_5level());
    _w = writeStdout("INLINE_NESTED_5LEVEL: r3=${r3} r5=${r5}\\n");
    if r3 == 9 && r5 == 33 { 0 } else { 1 }
}
"""

ERR_SUM_RE = re.compile(r"ERROR SUMMARY:\s+(\d+)\s+errors?\s+from\s+(\d+)\s+contexts?")
LOST_KEYS = ("definitely_lost_bytes", "indirectly_lost_bytes", "possibly_lost_bytes")
LOST_RES = {
    k: re.compile(rf"{lbl}:\s+([0-9,]+)\s+bytes\s+in\s+([0-9,]+)\s+blocks")
    for k, lbl in (
        ("definitely_lost", "definitely lost"), ("indirectly_lost", "indirectly lost"),
        ("possibly_lost", "possibly lost"), ("still_reachable", "still reachable"),
    )
}
HEAP_RE = re.compile(r"total heap usage:\s+([0-9,]+)\s+allocs,\s+([0-9,]+)\s+frees,\s+([0-9,]+)\s+bytes")


@dataclasses.dataclass(frozen=True)
class BenchSpec:
    bench_id: str; domain: str; source_kind: str; rel_path: str
    args: tuple[str, ...] = (); env: tuple[tuple[str, str], ...] = ()
    smoke: bool = False; modes: tuple[str, ...] = ("legacy", "pure")
    needs_libzed: bool = False; req_stdout: bool = True


_T2 = (("ZED_THREADS", "2"), ("ZED_RT_WORKERS", "2"))
_T4 = (("ZED_THREADS", "4"), ("ZED_RT_WORKERS", "4"))
_E, _I, _B, _C = "external", "impl", "benchmarks/", "c_vs_zed/"
_M, _F = _B + "multicore_scaling_16c/zed/", "../zed/tests/v091_fuzz_suites/"
_LP = ("legacy", "pure")
_RAW_BATTERY: tuple[tuple[Any, ...], ...] = (
    ("inline_nested_5level_cow", "nested_coll", "inline", "", (), (), True),
    ("bimap_and_queries", "nested_coll", _E, _B + "bimap_and_queries/zed/bimap_and_queries.zed", ("--test",)),
    ("ump_record_tree_reuse", "nested_coll", _E, _B + "ump_record_tree_reuse/zed/main.zed", ("256",)),
    ("bigint_exact_math", "numeric_math", _E, _B + "bigint_exact_math/zed/main.zed", ("120",), (), True),
    ("exact_bigint_rat", "numeric_math", _E, _B + "lang_suite/exact_bigint_rat/exact_bigint_rat.zed", ("1",)),
    ("hurwitz_quat_rotate", "numeric_math", _E, _B + "hurwitz_quat_rotate/zed/main.zed", ("2000",)),
    ("hurwitz_ad_grad", "numeric_math", _E, _B + "lang_suite/hurwitz_ad_grad/hurwitz_ad_grad.zed", ("1",)),
    ("sedenion_zero_divisor_rc", "numeric_math", _I,
     _F + "w184_06_perceus_sedenion_zero_divisor_rc_rtg_tests.zed", (), (), False, _LP, False, False),
    ("subbyte_int_pack", "numeric_math", _E, _B + "subbyte_int_pack/zed/main.zed", ("1024",)),
    ("fft_lu", "numeric_math", _I, _C + "algorithms/fft_lu.zed", ("1",)),
    ("linalg_dense_matmul", "numeric_math", _E, _B + "linalg_dense_matmul/zed/main.zed", ("24",)),
    ("json_dom", "json_csv_regex", _I, _C + "json_dom/json_dom.zed", ("1",), (), True),
    ("rle_csv_structured", "json_csv_regex", _E, _B + "ump_codecs/rle_csv_structured/zed/main.zed", ("256",)),
    ("regex_nfa_dfa", "json_csv_regex", _E, _B + "regex_nfa_dfa/zed/main.zed", ("512",)),
    ("graph_dijkstra", "graph_sort_tree", _E, _B + "graph_dijkstra/zed/main.zed", ("128",), (), True),
    ("b_tree_ordered_set", "graph_sort_tree", _E, _B + "b_tree_ordered_set/zed/main.zed", ("512",)),
    ("lz4_block_codec", "comp_crypto", _E, _B + "lz4_block_codec/zed/main.zed", ("2048",), (), True),
    ("chacha_poly", "comp_crypto", _I, _C + "chacha_poly/chacha_poly.zed", ("1",)),
    ("ecs_4_pillars", "ecs_nbody_sql", _I, _C + "ecs_min_aws_4_pillars/ecs_min_aws_4_pillars.zed"),
    ("nbody", "ecs_nbody_sql", _I, _C + "nbody/nbody.zed", ("1",)),
    ("zedqlite_vs_sqlite", "ecs_nbody_sql", _E, _B + "zedqlite_vs_sqlite/zed/main.zed",
     ("--correctness",), (), False, _LP, True),
    ("par_worksteal_2t", "parallel_mt", _E, _B + "parallel_worksteal_reduce/zed/main.zed",
     ("4000",), _T2, True),
    ("par_mergesort_4t", "parallel_mt", _E, _M + "par_mergesort.zed", ("--test",), _T4),
    ("par_dijkstra_4t", "parallel_mt", _E, _M + "par_dijkstra.zed", ("--test",), _T4),
    ("par_mapreduce_hash_4t", "parallel_mt", _E, _M + "par_mapreduce_hash.zed", ("--test",), _T4),
    ("binary_trees_pthreads_2t", "parallel_mt", _I, _C + "binary_trees/binary_trees.zed",
     ("1",), _T2, False, ("legacy",)),
)


def build_benchmark_battery() -> tuple[BenchSpec, ...]:
    """Return 26 curated diverse complex benchmarks across both repos + inline 5-level workload."""
    return tuple(BenchSpec(*row) for row in _RAW_BATTERY)


def _vg_lost_bytes(vg: dict[str, Any]) -> int:
    return sum(vg.get(k, 0) for k in LOST_KEYS)


def parse_valgrind_log(log_text: str) -> dict[str, Any]:
    """Parse Valgrind Memcheck log text; fails closed if ERROR SUMMARY is missing."""
    m_err = ERR_SUM_RE.search(log_text)
    out: dict[str, Any] = {
        "summary_found": m_err is not None,
        "error_count": int(m_err.group(1)) if m_err else -1,
        "error_contexts": int(m_err.group(2)) if m_err else -1,
        "all_freed_banner": "All heap blocks were freed -- no leaks are possible" in log_text,
        "definitely_lost_bytes": 0, "indirectly_lost_bytes": 0,
        "possibly_lost_bytes": 0, "still_reachable_bytes": 0,
        "heap_allocs": 0, "heap_frees": 0, "heap_bytes": 0,
    }
    for key, pat in LOST_RES.items():
        if (m := pat.search(log_text)):
            out[f"{key}_bytes"] = int(m.group(1).replace(",", ""))
    if (mh := HEAP_RE.search(log_text)):
        out["heap_allocs"], out["heap_frees"], out["heap_bytes"] = (
            int(mh.group(i).replace(",", "")) for i in (1, 2, 3)
        )
    out["clean"] = out["summary_found"] and out["error_count"] == 0 and _vg_lost_bytes(out) == 0
    return out


def resolve_compiler(override: str | None) -> Path:
    for c in (override, os.environ.get("ZEDC"), "/tmp/s1_v25", "/tmp/stage2_latest", shutil.which("zedc")):
        if c and Path(c).is_file() and os.access(c, os.X_OK):
            return Path(c).resolve()
    raise RuntimeError("No executable Zed compiler found (pass --compiler or set ZEDC)")


def resolve_pure_rt(
    archive_arg: str | None, start_arg: str | None, compiler: Path, work_dir: Path
) -> tuple[Path, Path]:
    if str(REPO_ROOT / "scripts") not in sys.path:
        sys.path.insert(0, str(REPO_ROOT / "scripts"))
    import pure_zed_rt_link_helper as rt_h  # noqa: E402
    if not archive_arg and not os.environ.get("ZED_RT_PURE_ARCHIVE"):
        for arc in (Path("/tmp/agy61f_pure_rt/libzed_rt_pure_full.a"), Path("/tmp/agy60f_rt_pure_full.a")):
            if rt_h.is_valid_ar_archive(arc):
                for st in ([Path(start_arg)] if start_arg else [
                        arc.parent / "z20a_start.o", arc.parent / "agy60f_start.o",
                        arc.parent / "zed_start.o"]):
                    if rt_h.is_valid_elf_obj(st): return arc.resolve(), st.resolve()
    return rt_h.resolve_or_build_pure_rt(
        REPO_ROOT, compiler, work_dir, rt_archive=Path(archive_arg) if archive_arg else None,
        start_obj=Path(start_arg) if start_arg else None, jobs=4, json_mode=True)

def resolve_libzed(ext_root: Path) -> Path | None:
    env_p = os.environ.get("ZED_LIBZED_DIR")
    for cand in (Path(env_p) if env_p else None, ext_root.resolve().parent / "libzed",
                 Path("/home/luke/Work/libzed")):
        if cand and (cand / "src" / "zedqlite").is_dir(): return cand.resolve()
    return None

def compile_legacy_shims(cc_bin: str, work_dir: Path) -> tuple[Path, Path, Path]:
    rt_o, tty_o, ms_o = work_dir / "rt_shim.o", work_dir / "mcp_tty_bridge.o", work_dir / "main_shim.o"
    (work_dir / "main_shim.c").write_text(MAIN_SHIM_C, encoding="utf-8")
    for src, obj in ((RT_SHIM_C, rt_o), (MCP_TTY_C, tty_o), (work_dir / "main_shim.c", ms_o)):
        subprocess.run([cc_bin, "-O2", "-g", "-ffp-contract=off", "-c", str(src), "-o", str(obj)],
                       check=True, capture_output=True, text=True, timeout=120)
    return rt_o, tty_o, ms_o

def emit_zed_obj(compiler: Path, src: Path, obj: Path, cwd: Path, timeout: float) -> tuple[bool, str]:
    env = {k: v for k, v in os.environ.items() if k != "ZED_S1_VERIFY_LIVE_ZERO"}
    p = subprocess.run([str(compiler), "emit-obj", str(src), str(obj)],
                       cwd=str(cwd), env=env, capture_output=True, text=True, timeout=timeout)
    ok = p.returncode == 0 and obj.is_file() and obj.stat().st_size > 0
    return ok, (p.stdout + p.stderr).strip()[:400]

def _to_str(val: str | bytes | None) -> str:
    return val if isinstance(val, str) else (val or b"").decode("utf-8", "replace")


def run_under_valgrind(
    vg_bin: str, cmd: Sequence[str], log_path: Path, env_extra: dict[str, str],
    timeout: float, strict_zed_env: bool = True,
) -> dict[str, Any]:
    env = os.environ.copy()
    if strict_zed_env: env["ZED_S1_VERIFY_LIVE_ZERO"], env["ZED_RT_STRICT"] = "1", "1"
    else: env.pop("ZED_S1_VERIFY_LIVE_ZERO", None)
    env.update(env_extra)
    t0 = time.perf_counter()
    try:
        p = subprocess.run([vg_bin, *VG_BASE_FLAGS, f"--log-file={log_path}", *cmd],
                           env=env, capture_output=True, text=True, timeout=timeout)
        rc, out, err = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as exc:
        rc, out, err = 124, _to_str(exc.stdout), _to_str(exc.stderr) + "\nTIMEOUT"
    vg_text = log_path.read_text(encoding="utf-8", errors="replace") if log_path.is_file() else ""
    parsed = parse_valgrind_log(vg_text)
    return {
        "rc": rc, "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 1),
        "stdout_bytes": len(out.encode("utf-8", "replace")),
        "stdout_preview": out.strip().replace("\n", " | ")[:140],
        "stderr_preview": err.strip().replace("\n", " | ")[:200], "valgrind": parsed,
        "valgrind_excerpt": vg_text[:2500] if not parsed["clean"] or rc != 0 else "",
    }


def run_negative_control(
    vg_bin: str, cc_bin: str | None, work_dir: Path, timeout: float,
    compiler: Path | None = None, ld_bin: str | None = None, pure_rt: tuple[Path, Path] | None = None,
) -> dict[str, Any]:
    """Fail-closed negative control proving Valgrind catches invalid read (and leak when cc present)."""
    work_dir.mkdir(parents=True, exist_ok=True); exe, log_p = work_dir / "neg.bin", work_dir / "neg.vg"
    if cc_bin:
        c_src = work_dir / "neg_ctrl.c"; c_src.write_text(NEG_CTRL_C, encoding="utf-8")
        subprocess.run([cc_bin, "-O0", "-g", str(c_src), "-o", str(exe)], check=True, capture_output=True)
        res = run_under_valgrind(vg_bin, [str(exe)], log_p, {}, timeout, strict_zed_env=False)
        vg = res["valgrind"]
        ok = (res["rc"] == VG_ERR_EXIT and vg["summary_found"]
              and vg["error_count"] >= 2 and vg["definitely_lost_bytes"] >= 64)
    else:
        assert compiler is not None and ld_bin is not None and pure_rt is not None
        z_src, z_obj = work_dir / "neg_ctrl.zed", work_dir / "neg_ctrl.o"
        z_src.write_text(NEG_CTRL_PURE_ZED, encoding="utf-8")
        ok_e, err_e = emit_zed_obj(compiler, z_src, z_obj, work_dir, timeout)
        if not ok_e: raise RuntimeError(f"pure neg_ctrl emit-obj failed: {err_e}")
        ok_l, err_l = _link_bin("pure", z_obj, exe, None, ld_bin, None, pure_rt)
        if not ok_l: raise RuntimeError(f"pure neg_ctrl link failed: {err_l}")
        exe.chmod(exe.stat().st_mode | stat.S_IXUSR)
        res = run_under_valgrind(vg_bin, [str(exe)], log_p, {}, timeout, strict_zed_env=False)
        vg = res["valgrind"]
        ok = res["rc"] != 0 and vg["summary_found"] and vg["error_count"] >= 1
    return {
        "name": "neg_ctrl_invalid_read_and_leak", "passed": ok, "rc": res["rc"],
        "error_count": vg["error_count"], "definitely_lost_bytes": vg["definitely_lost_bytes"],
        "elapsed_ms": res["elapsed_ms"], "detail": "" if ok else f"unexpected neg_ctrl: {res}",
    }

def _link_bin(
    mode: str, obj: Path, exe: Path, cc_bin: str | None, ld_bin: str | None,
    shims: tuple[Path, Path, Path] | None, pure_rt: tuple[Path, Path] | None,
) -> tuple[bool, str]:
    if mode == "legacy":
        assert shims is not None and cc_bin is not None
        cmd = [cc_bin, "-O2", "-g", "-rdynamic", "-ffp-contract=off", str(obj),
               *(str(s) for s in shims), "-lm", "-lpthread", "-ldl", "-o", str(exe)]
    else:
        assert ld_bin is not None and pure_rt is not None
        cmd = [ld_bin, "-static", "-nostdlib", "--build-id=none", "-e", "_start",
               str(pure_rt[1]), str(obj), "--start-group", str(pure_rt[0]), "--end-group", "-o", str(exe)]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    return (p.returncode == 0 and exe.is_file()), (p.stdout + p.stderr).strip()[:300]

def run_bench_case(
    spec: BenchSpec, modes: Sequence[str], compiler: Path, vg_bin: str, cc_bin: str | None,
    ld_bin: str | None, shims: tuple[Path, Path, Path] | None, pure_rt: tuple[Path, Path] | None,
    impl_root: Path, ext_root: Path, libzed_root: Path | None, work_dir: Path, timeout: float,
) -> list[dict[str, Any]]:
    bdir = work_dir / f"b_{spec.bench_id}"
    bdir.mkdir(parents=True, exist_ok=True)
    if spec.source_kind == "inline":
        src, cwd = bdir / f"{spec.bench_id}.zed", bdir
        src.write_text(INLINE_NESTED_5LEVEL_ZED, encoding="utf-8")
    else:
        src = ((impl_root if spec.source_kind == "impl" else ext_root) / spec.rel_path).resolve()
        if not src.is_file():
            return [{"bench_id": spec.bench_id, "domain": spec.domain, "mode": "none",
                     "passed": False, "error": f"missing benchmark source: {src}"}]
        cwd = src.parent
    if spec.needs_libzed:
        if libzed_root is None:
            return [{"bench_id": spec.bench_id, "domain": spec.domain, "mode": "skip",
                     "passed": True, "skipped": True, "error": "libzed not found"}]
        sdir = bdir / "libzed_stage"
        sdir.mkdir(exist_ok=True)
        shutil.copy2(src, sdir / src.name)
        (sdir / "zed.manifest").write_text(
            f'version = "0.1.0";\ncompiler = "0.1.0";\ndependencies = "libzed={libzed_root};";\n'
            'grants = "main: stdio, fs, clock, foreign(c);";\n', encoding="utf-8",
        )
        src, cwd = sdir / src.name, sdir

    obj = bdir / f"{spec.bench_id}.o"
    ok_e, err_e = emit_zed_obj(compiler, src, obj, cwd, timeout)
    if not ok_e:
        return [{"bench_id": spec.bench_id, "domain": spec.domain, "mode": "emit",
                 "passed": False, "error": f"emit-obj failed: {err_e}"}]

    rows: list[dict[str, Any]] = []
    for mode in (m for m in modes if m in spec.modes):
        exe = bdir / f"{spec.bench_id}.{mode}.bin"
        ok_l, err_l = _link_bin(mode, obj, exe, cc_bin, ld_bin, shims, pure_rt)
        if not ok_l:
            rows.append({"bench_id": spec.bench_id, "domain": spec.domain, "mode": mode,
                         "passed": False, "error": f"link failed: {err_l}"})
            continue
        exe.chmod(exe.stat().st_mode | stat.S_IXUSR)
        r = run_under_valgrind(
            vg_bin, [str(exe), *spec.args], bdir / f"{spec.bench_id}.{mode}.vg", dict(spec.env), timeout
        )
        vg = r["valgrind"]
        passed = r["rc"] == 0 and (not spec.req_stdout or r["stdout_bytes"] > 0) and vg["clean"]
        err_m = "" if passed else (
            f"rc={r['rc']} vg_err={vg['error_count']} lost={_vg_lost_bytes(vg)}B "
            f"outB={r['stdout_bytes']} stderr={r['stderr_preview']}"
        )
        rows.append({
            "bench_id": spec.bench_id, "domain": spec.domain, "mode": mode, "passed": passed,
            "rc": r["rc"], "elapsed_ms": r["elapsed_ms"], "stdout_bytes": r["stdout_bytes"],
            "stdout_preview": r["stdout_preview"], "valgrind": vg, "error": err_m,
            "valgrind_excerpt": r["valgrind_excerpt"],
        })
    return rows


def render_markdown(rep: dict[str, Any]) -> str:
    """Render concise Markdown gate report including exact Valgrind traces on any failure."""
    s, nc = rep["summary"], rep["negative_control"]
    lines = [
        "# Pre-`v0.9.1` Valgrind Complex Benchmarks Gate (`agy62x`)", "",
        f"- **Timestamp (UTC):** `{rep['timestamp_utc']}` | **Valgrind:** `{rep['valgrind_version']}`",
        f"- **Compiler:** `{rep['compiler']}` | **Mode:** `{rep['mode']}` | **Subset:** `{rep['subset']}`",
        f"- **Gate:** **{'PASS (`rc=0`)' if rep['gate_passed'] else 'FAIL'}** | "
        f"`{s['runs_passed']}/{s['runs_total']}` passed (unique={s['unique_benchmarks']}, "
        f"vg_err={s['total_vg_errors']}, lost={s['total_leaked_bytes']}B)",
        f"- **Negative Control (`rc=99`):** `{'PASS' if nc['passed'] else 'FAIL'}` "
        f"(rc={nc['rc']}, err={nc['error_count']}, def_lost={nc['definitely_lost_bytes']}B)", "",
        "| Benchmark | Domain | Mode | Status | RC | VG Err | Lost (B) | Time (ms) | Output |",
        "|---|---|---|---|---:|---:|---:|---:|---|",
    ]
    for r in rep["results"]:
        vg = r.get("valgrind", {})
        st = "SKIP" if r.get("skipped") else ("PASS" if r["passed"] else "FAIL")
        prev = r.get("stdout_preview", "").replace("|", "\\|")[:50]
        lines.append(
            f"| `{r['bench_id']}` | `{r['domain']}` | `{r['mode']}` | **{st}** | {r.get('rc', -1)} | "
            f"{vg.get('error_count', -1)} | {_vg_lost_bytes(vg)} | {r.get('elapsed_ms', 0.0)} | `{prev}` |"
        )
    for f in (r for r in rep["results"] if not r["passed"]):
        lines.append(f"\n### FAIL `{f['bench_id']}` (`{f['mode']}`) — {f.get('error', '')}")
        if f.get("valgrind_excerpt"):
            lines.extend(["```text", f["valgrind_excerpt"].strip(), "```"])
    return "\n".join(lines) + "\n"


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="Pre-v0.9.1 Valgrind Complex Benchmarks Gate (agy62x)")
    p.add_argument("--compiler", default=None, help="Zed compiler binary (default: /tmp/s1_v25)")
    p.add_argument("--mode", choices=("pure", "legacy", "both"), default="pure")
    p.add_argument("--pure-archive", default=None, help="Path to libzed_rt_pure_full.a")
    p.add_argument("--start-obj", default=None, help="Path to z20a_start.o")
    p.add_argument("--benchmarks-root", default=str(REPO_ROOT / "benchmarks"))
    p.add_argument("--external-benchmarks-root", default=str(DEFAULT_EXT_ROOT))
    p.add_argument("--subset", choices=("smoke", "full"), default="full")
    p.add_argument("--report-json", default=None, help="Output JSON report path")
    p.add_argument("--report-md", default=None, help="Output Markdown report path")
    p.add_argument("--timeout", type=float, default=120.0, help="Per-run Valgrind timeout (s)")
    p.add_argument("--valgrind", default=shutil.which("valgrind") or "/usr/bin/valgrind")
    p.add_argument("--self-check", action="store_true", help="Also Valgrind zedc check on 5-level probe")
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    compiler, vg_bin = resolve_compiler(args.compiler), args.valgrind
    cc_bin, legacy_ok = shutil.which("gcc") or shutil.which("cc"), has_legacy_shims()
    if args.mode == "legacy" and not legacy_ok:
        print("ERROR: --mode legacy needs legacy C shims; use --mode pure", file=sys.stderr); return 2
    modes = ("legacy", "pure") if (args.mode == "both" and legacy_ok) else (
        ("pure",) if args.mode in ("pure", "both") else ("legacy",))
    ld_bin = (shutil.which("ld.lld") or shutil.which("ld")) if "pure" in modes else None
    if (not (vg_bin and Path(vg_bin).is_file() and os.access(vg_bin, os.X_OK))
            or ("legacy" in modes and not cc_bin) or ("pure" in modes and not ld_bin)):
        print(f"ERROR: missing tool (vg={vg_bin}, cc={cc_bin}, ld={ld_bin})", file=sys.stderr); return 2
    vg_ver = subprocess.run([vg_bin, "--version"], capture_output=True, text=True, check=True).stdout.strip()
    impl_root, ext_root = Path(args.benchmarks_root).resolve(), Path(args.external_benchmarks_root).resolve()
    libzed_root = resolve_libzed(ext_root)
    battery = [b for b in build_benchmark_battery() if args.subset == "full" or b.smoke]
    work_dir = Path(tempfile.mkdtemp(prefix="zed_v091_vg_"))
    try:
        shims = compile_legacy_shims(cc_bin, work_dir) if ("legacy" in modes and cc_bin) else None
        pure_rt = (resolve_pure_rt(args.pure_archive, args.start_obj, compiler, work_dir)
                   if "pure" in modes else None)
        nc = run_negative_control(vg_bin, cc_bin, work_dir, args.timeout, compiler, ld_bin, pure_rt)
        print(f"[agy62x] neg_ctrl={'PASS' if nc['passed'] else 'FAIL'} "
              f"(rc={nc['rc']} err={nc['error_count']} lost={nc['definitely_lost_bytes']}B)", flush=True)
        results: list[dict[str, Any]] = []
        for spec in battery:
            for row in run_bench_case(spec, modes, compiler, vg_bin, cc_bin, ld_bin, shims, pure_rt,
                                      impl_root, ext_root, libzed_root, work_dir, args.timeout):
                results.append(row); vg = row.get("valgrind", {})
                st = "SKIP" if row.get("skipped") else ("PASS" if row["passed"] else "FAIL")
                print(f"  [{st:4s}] {row['bench_id']:25s} {row['mode']:6s} rc={row.get('rc', -1):2d} "
                      f"err={vg.get('error_count', -1)} ms={row.get('elapsed_ms', 0.0):7.1f} | "
                      f"{row.get('stdout_preview', '')[:50]}", flush=True)
        if args.self_check:
            sc_src = work_dir / "self_check_nested.zed"
            sc_src.write_text(INLINE_NESTED_5LEVEL_ZED, encoding="utf-8")
            sc = run_under_valgrind(vg_bin, [str(compiler), "check", str(sc_src)],
                                    work_dir / "self_check.vg", {}, args.timeout, strict_zed_env=False)
            vg, sc_ok = sc["valgrind"], sc["rc"] == 0 and sc["valgrind"]["clean"]
            results.append({
                "bench_id": "zedc_self_check_5level", "domain": "compiler_self_check", "mode": "compiler",
                "passed": sc_ok, "rc": sc["rc"], "elapsed_ms": sc["elapsed_ms"], "valgrind": vg,
                "stdout_bytes": sc["stdout_bytes"], "stdout_preview": sc["stdout_preview"] or "zedc check ok",
                "error": "" if sc_ok else sc["stderr_preview"], "valgrind_excerpt": sc["valgrind_excerpt"],
            })
        active = [r for r in results if not r.get("skipped")]
        gate_ok = nc["passed"] and len(active) > 0 and all(r["passed"] for r in active)
        report = {
            "gate_id": "agy62x_v091_valgrind_benchmarks_gate", "compiler": str(compiler),
            "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "mode": args.mode, "subset": args.subset, "valgrind_version": vg_ver,
            "gate_passed": gate_ok, "negative_control": nc, "results": results,
            "summary": {
                "unique_benchmarks": len({r["bench_id"] for r in active}), "runs_total": len(active),
                "runs_passed": sum(1 for r in active if r["passed"]),
                "runs_failed": sum(1 for r in active if not r["passed"]),
                "total_vg_errors": sum(max(0, r.get("valgrind", {}).get("error_count", 0)) for r in active),
                "total_leaked_bytes": sum(_vg_lost_bytes(r.get("valgrind", {})) for r in active),
            },
        }
        for out_arg, text in ((args.report_json, json.dumps(report, indent=2) + "\n"),
                              (args.report_md, render_markdown(report))):
            if out_arg:
                p_out = Path(out_arg); p_out.parent.mkdir(parents=True, exist_ok=True)
                p_out.write_text(text, encoding="utf-8")
        return 0 if gate_ok else 1
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)
if __name__ == "__main__": raise SystemExit(main())
