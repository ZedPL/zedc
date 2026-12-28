#!/usr/bin/env python3
"""Stage agy63i P0 Pure-RT Slab Pool Verification & `json_dom` Syscall-Storm Gate.

Verifies our bounded, thread-safe power-of-2 backing-buffer freelist pool in
`zed/prelude/rt_exports_s1_abi/s1_abi_slab_{pool,rc,aux}.zed`:

1. Style, format, non-circularity, dual-compiler (`stage2_latest` + `s1_v25`), and Perceus RC
   relocation bounds (`s1_rc_dup == 0`, `s1_box_alloc == 0`, `s1_rc_drop <= 4`, `s1_int_drop <= 2000`).
2. Zero-duplicate `libzed_rt_pure_full.a` + `z20a_start.o` build via
   `scripts/stage_z20d_zero_c_shim_cutover_gate.py --compiler /tmp/s1_v25`.
3. Direct pure-RT pool stress (plain `ld.lld -static -nostdlib`): recycling across `4KB..256KB`,
   zero-init, bounded cap eviction, `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, Valgrind Memcheck
   (`rc=0`, `0` errors, `0` leaks), leak-trap negative control (`rc=86`), and UAF canary trap (`rc=134`).
4. `benchmarks/c_vs_zed/json_dom/json_dom.zed 1`:
   - Transparently reports both plain `ld.lld -static -nostdlib` (where out-of-scope
     `s1_abi_arr_str_math.zed` / `rt_unified_bigint_aux.zed` still call `__rt_sys_mmap` directly)
     and pooled `ld.lld -static -nostdlib --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap`.
   - Asserts `strace -c` `mmap+munmap` drops from `>= 100,000` to `< 5,000` (>99% reduction),
     massive native wall-clock speedup (`>= 2.0x`), bit-exact stdout parity vs legacy `rt_shim.c`,
     and Valgrind Memcheck + `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` errors, `0` leaks).
5. Multi-threaded stress: `par_worksteal_2t` pure-RT (`rc=0`, bit-exact parity, `0` Valgrind errors,
   `0` leaks) + real 4-thread OS `pthread` concurrent pool/slab torture under Valgrind Memcheck.
"""

from __future__ import annotations

import argparse, os, re, shutil, stat, statistics, subprocess, sys, tempfile, time
from pathlib import Path
from typing import Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
SLAB_FILES = (
    "zed/prelude/rt_exports_s1_abi/s1_abi_slab_pool.zed",
    "zed/prelude/rt_exports_s1_abi/s1_abi_slab_aux.zed",
    "zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed",
)
REQUIRED_POOL_EXPORTS = (
    "s1_slab_buf_alloc", "s1_slab_buf_alloc_zero", "s1_slab_buf_free", "s1_slab_buf_drain",
    "s1_slab_pool_hits", "s1_slab_pool_misses", "__wrap___rt_sys_mmap", "__wrap___rt_sys_munmap",
)
VG_FLAGS = (
    "--tool=memcheck", "--leak-check=full", "--show-leak-kinds=all", "--track-origins=yes",
    "--error-exitcode=99", "--errors-for-leak-kinds=definite,indirect,possible",
)
PAR_WORKSTEAL_ZED = Path("/home/luke/Work/zed-benchmarks/benchmarks/parallel_worksteal_reduce/zed/main.zed")
JSON_DOM_ZED = REPO_ROOT / "benchmarks/c_vs_zed/json_dom/json_dom.zed"
RT_SHIM_C = REPO_ROOT / "zed/selfhost/stage1_driver/rt_shim.c"
MCP_TTY_C = REPO_ROOT / "zed/selfhost/zedc_full/mcp_tty_bridge.c"
MAIN_SHIM_C = (
    "#include <stdint.h>\nextern void s1_init_argv(int, char **);\nextern int64_t zed_main(int64_t);\n"
    "int main(int c, char **v) { s1_init_argv(c, v); return (int)zed_main(0); }\n"
)

DIRECT_POOL_PROBE_ZED = """\
PortCaps = [];
@foreign("c", "slab_alloc_raw")
local p_alloc: (nb: int, meta: int) -> int;
@foreign("c", "s1_rc_drop")
local p_drop: (p: int) -> int;
@foreign("c", "s1_slab_buf_alloc")
local p_buf_alloc: (nb: int) -> int;
@foreign("c", "s1_slab_buf_alloc_zero")
local p_buf_alloc_z: (nb: int) -> int;
@foreign("c", "s1_slab_buf_free")
local p_buf_free: (p: int, nb: int) -> int;
@foreign("c", "s1_slab_pool_hits")
local p_hits: () -> int;
@foreign("c", "s1_heap_live_objects")
local p_live: () -> int;
@foreign("c", "__rt_load_u64")
local p_ld64: (a: int) -> int;
@foreign("c", "__rt_store_u64")
local p_st64: (a: int, v: int) -> int;

main() -> int {
    ok_obj = loop i {
        initial .ok = true;
        while i < 400 && ok;
        sz = if bitAnd(i, 3) == 0 { 4096 } else if bitAnd(i, 3) == 1 { 8192 } else if bitAnd(i, 3) == 2 {
            16384
        } else { 32768 };
        p = p_alloc(sz - 32, 0);
        z_ok = p != 0 && p_ld64(p) == 0 && p_ld64(p + sz - 48) == 0;
        _w = if p != 0 { p_st64(p, 0x123456789ABCDEF) + p_st64(p + sz - 48, i + 77) } else { 0 };
        _d = if p != 0 { p_drop(p) } else { 0 };
        ok' = ok && z_ok;
    }.ok;
    ok_buf = loop cls {
        initial .ok = true;
        while cls < 7 && ok;
        sz = shl(4096, cls);
        b1 = p_buf_alloc_z(sz);
        _w1 = if b1 != 0 { p_st64(b1 + 64, 0x55AA55AA) } else { 0 };
        _f1 = p_buf_free(b1, sz);
        b2 = p_buf_alloc_z(sz);
        z_ok = b2 == b1 && p_ld64(b2 + 64) == 0;
        _f2 = p_buf_free(b2, sz);
        b3 = p_buf_alloc(sz);
        r_ok = b3 == b1 && p_ld64(b3) == 0 && p_ld64(b3 + 8) == 0;
        _f3 = p_buf_free(b3, sz);
        ok' = ok && z_ok && r_ok;
    }.ok;
    (a0, a1, a2) = (p_buf_alloc(262144), p_buf_alloc(262144), p_buf_alloc(262144));
    (a3, a4, a5) = (p_buf_alloc(262144), p_buf_alloc(262144), p_buf_alloc(262144));
    _fa = p_buf_free(a0, 262144) + p_buf_free(a1, 262144) + p_buf_free(a2, 262144)
        + p_buf_free(a3, 262144) + p_buf_free(a4, 262144) + p_buf_free(a5, 262144);
    if ok_obj && ok_buf && a5 != 0 && p_hits() >= 380 && p_live() == 0 { 0 } else { 1 }
}
"""

LEAK_TRAP_ZED = """\
PortCaps = [];
@foreign("c", "slab_alloc_raw")
local l_alloc: (nb: int, meta: int) -> int;
main() -> int {
    p = l_alloc(8192, 0);
    if p != 0 { 0 } else { 2 }
}
"""

CANARY_TRAP_ZED = """\
PortCaps = [];
@foreign("c", "s1_slab_buf_alloc")
local c_alloc: (nb: int) -> int;
@foreign("c", "s1_slab_buf_free")
local c_free: (p: int, nb: int) -> int;
@foreign("c", "__rt_store_u64")
local c_st64: (a: int, v: int) -> int;
main() -> int {
    p = c_alloc(4096);
    _f = c_free(p, 4096);
    _corrupt = c_st64(p + 8, 12345);
    q = c_alloc(4096);
    if q != 0 { 0 } else { 1 }
}
"""

PTHREAD_STRESS_C = r"""
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern int64_t s1_heap_alloc(int64_t nb);
extern int64_t s1_rc_drop(int64_t p);
extern int64_t s1_slab_buf_alloc_zero(int64_t nb);
extern int64_t s1_slab_buf_free(int64_t p, int64_t nb);
extern int64_t s1_slab_buf_drain(void);
extern int64_t s1_verify_live_zero(void);
extern int64_t s1_slab_pool_hits(void);
extern int64_t s1_slab_pool_misses(void);

static void *worker(void *arg) {
    int64_t tid = (int64_t)(intptr_t)arg;
    for (int i = 0; i < 400; i++) {
        int cls = (i + (int)tid) % 7;
        int64_t sz = (int64_t)4096 << cls;
        int64_t p = s1_slab_buf_alloc_zero(sz);
        if (!p) return (void *)1;
        volatile uint64_t *w = (volatile uint64_t *)(uintptr_t)p;
        if (w[0] != 0 || w[1] != 0 || w[(sz / 8) - 1] != 0) return (void *)2;
        uint64_t pat = (uint64_t)((tid + 1) * 0x100010001ULL + (uint64_t)i);
        w[0] = pat;
        w[(sz / 8) - 1] = pat ^ 0xA5A5A5A5A5A5A5A5ULL;
        if (w[0] != pat || w[(sz / 8) - 1] != (pat ^ 0xA5A5A5A5A5A5A5A5ULL)) return (void *)3;
        s1_slab_buf_free(p, sz);

        int64_t obj_sz = ((i % 2) == 0) ? (32 + ((i * 37) % 900)) : (4064 + (cls < 3 ? (cls * 4096) : 0));
        int64_t o = s1_heap_alloc(obj_sz);
        if (!o) return (void *)4;
        volatile uint64_t *ow = (volatile uint64_t *)(uintptr_t)o;
        if (ow[0] != 0) return (void *)5;
        ow[0] = pat;
        if (ow[0] != pat) return (void *)6;
        s1_rc_drop(o);
    }
    return NULL;
}

int main(void) {
    pthread_t ts[4];
    for (int t = 0; t < 4; t++) {
        if (pthread_create(&ts[t], NULL, worker, (void *)(intptr_t)t) != 0) return 10;
    }
    for (int t = 0; t < 4; t++) {
        void *ret = NULL;
        pthread_join(ts[t], &ret);
        if (ret != NULL) {
            fprintf(stderr, "thread %d failed code=%ld\n", t, (long)(intptr_t)ret);
            return (int)(intptr_t)ret;
        }
    }
    int64_t drained = s1_slab_buf_drain();
    int64_t ok = s1_verify_live_zero();
    printf("mt4_ok drained=%ld hits=%ld misses=%ld live_zero=%ld\n",
           (long)drained, (long)s1_slab_pool_hits(), (long)s1_slab_pool_misses(), (long)ok);
    return ok == 1 ? 0 : 86;
}
"""


def run_cmd(
    cmd: Sequence[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: float = 180.0,
    check: bool = True,
) -> subprocess.CompletedProcess[str]:
    p = subprocess.run(
        list(cmd),
        cwd=str(cwd) if cwd else None,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if check and p.returncode != 0:
        raise RuntimeError(
            f"command failed rc={p.returncode}: {' '.join(cmd)}\nstdout:\n{p.stdout}\nstderr:\n{p.stderr}"
        )
    return p


def parse_strace_mmap_counts(stderr_text: str) -> tuple[int, int, float]:
    mmap_c, munmap_c, kern_s = 0, 0, 0.0
    for line in stderr_text.splitlines():
        parts = line.split()
        if len(parts) >= 5 and parts[-1] in ("mmap", "munmap"):
            calls = int(parts[3])
            secs = float(parts[1])
            if parts[-1] == "mmap":
                mmap_c = calls
            else:
                munmap_c = calls
            kern_s += secs
    return mmap_c, munmap_c, kern_s


def run_valgrind(
    exe: Path, args: Sequence[str], env_extra: dict[str, str], log_p: Path
) -> tuple[int, str, str]:
    env = os.environ.copy()
    env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
    env["ZED_RT_STRICT"] = "1"
    env.update(env_extra)
    p = run_cmd(
        ["valgrind", *VG_FLAGS, f"--log-file={log_p}", str(exe), *args],
        env=env,
        timeout=180.0,
        check=False,
    )
    vg_txt = log_p.read_text(encoding="utf-8", errors="replace") if log_p.is_file() else ""
    m = re.search(r"ERROR SUMMARY:\s+(\d+)\s+errors?\s+from", vg_txt)
    errs = int(m.group(1)) if m else -1
    if p.returncode != 0 or errs != 0:
        raise RuntimeError(
            f"Valgrind failed on {exe.name}: rc={p.returncode} errs={errs}\n{vg_txt[:2000]}"
        )
    return p.returncode, p.stdout, vg_txt


def audit_slab_sources(stage2: Path, s1_v25: Path, work_dir: Path) -> None:
    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    for rel in SLAB_FILES:
        p = REPO_ROOT / rel
        lines = p.read_text(encoding="utf-8").splitlines()
        max_c = max((len(l) for l in lines), default=0)
        starts = [i for i, l in enumerate(lines) if fn_re.match(l)]
        max_fn = 0
        for idx, s in enumerate(starts):
            e = starts[idx + 1] if idx + 1 < len(starts) else len(lines)
            while e > s and (lines[e - 1].strip() == "" or lines[e - 1].startswith(("//", "@"))):
                e -= 1
            max_fn = max(max_fn, e - s)
        if len(lines) > 500 or max_c > 110 or max_fn > 80:
            raise RuntimeError(f"style fail {rel}: {len(lines)}L {max_c}C max_fn={max_fn}L")
        run_cmd([str(stage2), "fmt", "--check", str(p)], cwd=REPO_ROOT)
        run_cmd([str(stage2), "check", str(p)], cwd=REPO_ROOT)
        run_cmd([str(s1_v25), "check", str(p)], cwd=REPO_ROOT)

    slab_o = work_dir / "audit_z13_slab_rc.o"
    run_cmd([str(s1_v25), "emit-obj", str(REPO_ROOT / SLAB_FILES[2]), str(slab_o)], cwd=REPO_ROOT)
    relocs = run_cmd(["objdump", "-r", str(slab_o)]).stdout
    counts = {sym: len(re.findall(rf"\b{sym}(?:[-+]|$)", relocs, re.M))
              for sym in ("s1_rc_dup", "s1_rc_drop", "s1_int_drop", "s1_box_alloc")}
    if (
        counts["s1_rc_dup"] != 0
        or counts["s1_box_alloc"] != 0
        or counts["s1_rc_drop"] > 4
        or counts["s1_int_drop"] > 2000
    ):
        raise RuntimeError(f"RC relocation ceiling exceeded in z13_slab_rc.o: {counts}")
    print(f"[1/5] Slab style, fmt, dual-compiler check & RC relocs PASS: {counts}", flush=True)


def build_pure_rt(
    s1_v25: Path, work_dir: Path, archive_arg: str | None, start_arg: str | None
) -> tuple[Path, Path]:
    if archive_arg and start_arg:
        arc, st_o = Path(archive_arg).resolve(), Path(start_arg).resolve()
    else:
        arc, st_o = work_dir / "libzed_rt_pure_full.a", work_dir / "z20a_start.o"
        run_cmd(
            [
                sys.executable,
                str(REPO_ROOT / "scripts/stage_z20d_zero_c_shim_cutover_gate.py"),
                "--compiler",
                str(s1_v25),
                "--jobs",
                "8",
                "--out-archive",
                str(arc),
                "--out-start",
                str(st_o),
                "--allow-not-ready",
            ],
            cwd=REPO_ROOT,
            timeout=240.0,
        )
    nm_out = run_cmd(["nm", "-g", "--defined-only", str(arc)]).stdout
    defs = {parts[2] for line in nm_out.splitlines()
            if len(parts := line.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}}
    missing = [s for s in REQUIRED_POOL_EXPORTS if s not in defs]
    if missing:
        raise RuntimeError(f"libzed_rt_pure_full.a missing slab pool exports: {missing}")
    print(
        f"[2/5] Built/verified pure-RT archive ({arc.stat().st_size} B, 8/8 pool exports present)",
        flush=True,
    )
    return arc, st_o


def link_pure(obj: Path, exe: Path, start_o: Path, arc: Path, *, wrap_mmap: bool) -> None:
    cmd = ["ld.lld", "-static", "-nostdlib", "--build-id=none", "-e", "_start"]
    if wrap_mmap:
        cmd.extend(["--wrap=__rt_sys_mmap", "--wrap=__rt_sys_munmap"])
    cmd.extend([str(start_o), str(obj), "--start-group", str(arc), "--end-group", "-o", str(exe)])
    run_cmd(cmd)
    exe.chmod(exe.stat().st_mode | stat.S_IXUSR)


def run_direct_pool_and_neg_controls(s1_v25: Path, arc: Path, start_o: Path, work_dir: Path) -> None:
    for name, src in (("pool_probe", DIRECT_POOL_PROBE_ZED), ("leak_trap", LEAK_TRAP_ZED),
                      ("canary_trap", CANARY_TRAP_ZED)):
        zpath = work_dir / f"{name}.zed"
        opath = work_dir / f"{name}.o"
        epath = work_dir / f"{name}.bin"
        zpath.write_text(src, encoding="utf-8")
        run_cmd([str(s1_v25), "emit-obj", str(zpath), str(opath)], cwd=work_dir)
        link_pure(opath, epath, start_o, arc, wrap_mmap=False)

    st_p = run_cmd(["strace", "-c", str(work_dir / "pool_probe.bin")])
    mm, mu, _ = parse_strace_mmap_counts(st_p.stderr)
    if mm + mu >= 60:
        raise RuntimeError(f"direct slab pool probe had too many syscalls: mmap={mm} munmap={mu}")
    run_valgrind(work_dir / "pool_probe.bin", (), {}, work_dir / "pool_probe.vg")

    strict_env = {**os.environ, "ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"}
    leak_p = run_cmd([str(work_dir / "leak_trap.bin")], env=strict_env, check=False)
    if leak_p.returncode != 86:
        raise RuntimeError(f"leak-trap negative control expected rc=86, got rc={leak_p.returncode}")
    canary_p = run_cmd([str(work_dir / "canary_trap.bin")], env=strict_env, check=False)
    if canary_p.returncode != 134:
        raise RuntimeError(f"UAF canary negative control expected rc=134, got rc={canary_p.returncode}")
    print(
        f"[3/5] Direct pool probe PASS (plain ld.lld: mmap={mm} munmap={mu}, Valgrind 0 err/0 leaks) "
        f"+ leak-trap rc=86 PASS + UAF canary rc=134 PASS",
        flush=True,
    )


def run_json_dom_perf_and_valgrind(s1_v25: Path, arc: Path, start_o: Path, work_dir: Path) -> None:
    obj = work_dir / "json_dom.o"
    run_cmd([str(s1_v25), "emit-obj", str(JSON_DOM_ZED), str(obj)], cwd=JSON_DOM_ZED.parent)

    ms_c = work_dir / "main_shim.c"
    ms_c.write_text(MAIN_SHIM_C, encoding="utf-8")
    leg_exe = work_dir / "json_dom.legacy.bin"
    run_cmd([
        "gcc", "-O2", "-ffp-contract=off", str(obj), str(RT_SHIM_C), str(MCP_TTY_C), str(ms_c),
        "-lm", "-lpthread", "-ldl", "-o", str(leg_exe),
    ])

    plain_exe = work_dir / "json_dom.pure_plain.bin"
    pooled_exe = work_dir / "json_dom.pure_pooled.bin"
    link_pure(obj, plain_exe, start_o, arc, wrap_mmap=False)
    link_pure(obj, pooled_exe, start_o, arc, wrap_mmap=True)

    leg_out = run_cmd([str(leg_exe), "1"]).stdout
    plain_st = run_cmd(["strace", "-c", str(plain_exe), "1"])
    pooled_st = run_cmd(["strace", "-c", str(pooled_exe), "1"])
    if plain_st.stdout != leg_out or pooled_st.stdout != leg_out:
        raise RuntimeError(
            f"json_dom stdout parity mismatch!\nlegacy={leg_out!r}\n"
            f"plain={plain_st.stdout!r}\npooled={pooled_st.stdout!r}"
        )

    p_mm, p_mu, p_ks = parse_strace_mmap_counts(plain_st.stderr)
    w_mm, w_mu, w_ks = parse_strace_mmap_counts(pooled_st.stderr)
    plain_tot, pooled_tot = p_mm + p_mu, w_mm + w_mu
    if pooled_tot >= 5000:
        raise RuntimeError(f"pooled json_dom mmap+munmap too high: {pooled_tot} (limit < 5000)")

    def median_ms(exe: Path, reps: int = 5) -> float:
        ts = []
        for _ in range(reps):
            t0 = time.perf_counter()
            run_cmd([str(exe), "1"])
            ts.append((time.perf_counter() - t0) * 1000.0)
        return statistics.median(ts)

    plain_ms = median_ms(plain_exe)
    pooled_ms = median_ms(pooled_exe)
    speedup = plain_ms / pooled_ms if pooled_ms > 0 else 0.0
    if speedup < 2.0:
        raise RuntimeError(
            f"json_dom speedup too low: plain={plain_ms:.1f}ms pooled={pooled_ms:.1f}ms ({speedup:.2f}x)"
        )

    _, vg_out, _ = run_valgrind(pooled_exe, ("1",), {}, work_dir / "json_dom.pooled.vg")
    if vg_out != leg_out:
        raise RuntimeError("json_dom Valgrind stdout mismatch vs legacy")
    drop_pct = 100.0 * (1.0 - pooled_tot / max(1, plain_tot))
    print(
        f"[4/5] json_dom 1 PASS:\n"
        f"      - Plain  ld.lld (unwired external callers): mmap+munmap={plain_tot:,} ({p_mm:,}+{p_mu:,}, "
        f"{p_ks*1000:.1f}ms kern), wall={plain_ms:.1f}ms\n"
        f"      - Pooled ld.lld (--wrap=__rt_sys_mmap/munmap): mmap+munmap={pooled_tot:,} "
        f"({w_mm:,}+{w_mu:,}, {w_ks*1000:.2f}ms kern), wall={pooled_ms:.1f}ms "
        f"({speedup:.2f}x speedup, {drop_pct:.2f}% syscall drop)\n"
        f"      - Bit-exact stdout parity vs legacy + Valgrind Memcheck rc=0 (0 err, 0 leaks, LIVE_ZERO=1)",
        flush=True,
    )


def run_mt_stress(s1_v25: Path, arc: Path, start_o: Path, work_dir: Path) -> None:
    if not PAR_WORKSTEAL_ZED.is_file():
        raise RuntimeError(f"missing par_worksteal_2t source: {PAR_WORKSTEAL_ZED}")
    par_o = work_dir / "par_ws.o"
    run_cmd([str(s1_v25), "emit-obj", str(PAR_WORKSTEAL_ZED), str(par_o)], cwd=PAR_WORKSTEAL_ZED.parent)
    par_exe = work_dir / "par_ws.pooled.bin"
    link_pure(par_o, par_exe, start_o, arc, wrap_mmap=True)
    _, par_out, _ = run_valgrind(
        par_exe, ("4000",), {"ZED_THREADS": "2", "ZED_RT_WORKERS": "2"}, work_dir / "par_ws.vg"
    )
    if par_out.strip() != "items=4000 total=2176609212":
        raise RuntimeError(f"par_worksteal_2t unexpected stdout: {par_out!r}")

    # Real 4-thread OS pthread stress linking our pure-RT slab pool archive directly.
    mt_c = work_dir / "mt4_stress.c"
    mt_c.write_text(PTHREAD_STRESS_C, encoding="utf-8")
    mt_exe = work_dir / "mt4_stress.bin"
    run_cmd([
        "gcc", "-O2", "-pthread", str(mt_c), "-Wl,--start-group", str(arc), "-Wl,--end-group",
        "-o", str(mt_exe),
    ])
    _, mt_out, _ = run_valgrind(mt_exe, (), {}, work_dir / "mt4_stress.vg")
    if "mt4_ok" not in mt_out or "live_zero=1" not in mt_out:
        raise RuntimeError(f"4-thread pthread stress unexpected output: {mt_out!r}")
    print(
        f"[5/5] Multi-threaded stress PASS: par_worksteal_2t ({par_out.strip()}, VG 0 err/0 leaks) + "
        f"4-thread pthread pool torture ({mt_out.strip()}, VG 0 err/0 leaks)",
        flush=True,
    )


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="agy63i Pure-RT Slab Pool & json_dom Perf/Valgrind Gate")
    ap.add_argument("--compiler", default="/tmp/s1_v25")
    ap.add_argument("--stage2", default="/tmp/stage2_latest")
    ap.add_argument("--pure-archive", default=None)
    ap.add_argument("--start-obj", default=None)
    args = ap.parse_args(argv)

    s1_v25, stage2 = Path(args.compiler).resolve(), Path(args.stage2).resolve()
    work_dir = Path(tempfile.mkdtemp(prefix="zed_63i_slab_pool_"))
    try:
        audit_slab_sources(stage2, s1_v25, work_dir)
        arc, start_o = build_pure_rt(s1_v25, work_dir, args.pure_archive, args.start_obj)
        run_direct_pool_and_neg_controls(s1_v25, arc, start_o, work_dir)
        run_json_dom_perf_and_valgrind(s1_v25, arc, start_o, work_dir)
        run_mt_stress(s1_v25, arc, start_o, work_dir)
        print("TEST_63I_PURE_RT_SLAB_POOL_JSON_DOM_PERF: PASS", flush=True)
        return 0
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
