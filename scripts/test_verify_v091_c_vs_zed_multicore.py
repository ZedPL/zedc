#!/usr/bin/env python3
"""Comprehensive end-to-end test suite for `scripts/verify_v091_c_vs_zed_multicore.py`.

Exercises the real Zed compiler (default `/tmp/stage2_latest`) and real C compiler (`cc`)
across all T265 (true 1/2/4/8-core parallel verification vs serial 1-core honesty) and
T266 (empty-stdout rejection, exit-code-only non-triviality, strict zero-leak RC enforcement,
and `MAX_RATIO` / `SLOW` status) positive and negative controls.

Usage:
    python3 scripts/test_verify_v091_c_vs_zed_multicore.py --compiler /tmp/stage2_latest
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Callable, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import verify_v091_c_vs_zed_multicore as harness  # noqa: E402


# Real Zed source verifying that ZED_S1_VERIFY_LIVE_ZERO=1 and ZED_RT_STRICT=1 are set in env.
ENV_CHECK_ZED = r"""
@foreign("c", "getenv")
c_getenv: (name: i64) -> i64 | #lost;

@foreign("c", "malloc")
c_malloc: (n: i64) -> i64 | #lost;

@foreign("c", "free")
c_free: (p: i64) -> () | #lost;

@foreign("c", "memset")
c_memset: (p: i64, v: i32, n: i64) -> i64 | #lost;

@foreign("c", "atoi")
c_atoi: (s: i64) -> i32 | #lost;

local to_i64(v: int) -> i64 = v;

local to_i32(v: int) -> i32 = v;

local cstr(s: Utf8String) -> i64 {
    bs = s.bytes();
    n = bs.len;
    p = c_malloc(to_i64(n + 1)) else #lost -> @sentinel 0;
    if p != 0 {
        _ = loop i {
            initial .d = 0;
            while i < n;
            b = bs[i] else #outOfBounds -> @sentinel 0;
            _ = c_memset(to_i64(p + i), to_i32(b), 1) else #lost -> @sentinel 0;
            d' = d + 1;
        };
        _ = c_memset(to_i64(p + n), 0, 1) else #lost -> @sentinel 0;
    };
    p
}

local env_eq_one(name: Utf8String) -> bool {
    k = cstr(name);
    v = c_getenv(k) else #lost -> @sentinel 0;
    _ = c_free(k) else #lost -> @sentinel ();
    if v == 0 {
        false
    } else {
        (c_atoi(v) else #lost -> @sentinel 0) == 1
    }
}

main(m: MainArgs) -> int {
    live_ok = env_eq_one("ZED_S1_VERIFY_LIVE_ZERO");
    strict_ok = env_eq_one("ZED_RT_STRICT");
    if live_ok && strict_ok {
        m.stdout <- "STRICT_ENV_OK=1\n";
        0
    } else {
        m.stdout <- "STRICT_ENV_MISSING\n";
        42
    }
}
"""

# Real multi-threaded C/Zed pair that introduces a 1-byte nondeterministic discrepancy at 4 cores.
NONDET_4C_C = r"""
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void *par_worker(void *arg) {
    int64_t sid = (int64_t)(intptr_t)arg;
    int64_t acc = 0;
    int64_t x = (sid + 1) * 1234567LL + 17LL;
    for (int64_t i = 0; i < 1500000LL; i++) {
        x = (x * 1103515245LL + 12345LL) % 2147483647LL;
        acc = (acc + (x % 65521LL)) % 1000000007LL;
    }
    return (void *)(intptr_t)acc;
}

int main(void) {
    const char *e = getenv("ZED_THREADS");
    int nt = (e && *e) ? atoi(e) : 1;
    if (nt < 1) nt = 1;
    if (nt > 8) nt = 8;
    int64_t total = 0;
    if (nt == 1) {
        for (int sid = 0; sid < 4; sid++) {
            total = (total + (int64_t)(intptr_t)par_worker((void *)(intptr_t)sid)) % 1000000007LL;
        }
    } else {
        pthread_t tids[8];
        for (int base = 0; base < 4; base += nt) {
            int batch = (base + nt <= 4) ? nt : (4 - base);
            for (int j = 0; j < batch; j++) {
                pthread_create(&tids[j], NULL, par_worker, (void *)(intptr_t)(base + j));
            }
            for (int j = 0; j < batch; j++) {
                void *ret = NULL;
                pthread_join(tids[j], &ret);
                total = (total + (int64_t)(intptr_t)ret) % 1000000007LL;
            }
        }
    }
    if (nt == 4) total += 1;
    printf("NONDET=%lld\n", (long long)total);
    return 0;
}
"""

NONDET_4C_ZED = r"""
@foreign("c", "pthread_create")
c_pthread_create: (tid: i64, attr: i64, start: i64, arg: i64) -> i32 | #lost;

@foreign("c", "pthread_join")
c_pthread_join: (tid: i64, retval: i64) -> i32 | #lost;

@foreign("c", "dlsym")
c_dlsym: (handle: i64, sym: i64) -> i64 | #lost;

@foreign("c", "malloc")
c_malloc: (n: i64) -> i64 | #lost;

@foreign("c", "free")
c_free: (p: i64) -> () | #lost;

@foreign("c", "getenv")
c_getenv: (name: i64) -> i64 | #lost;

@foreign("c", "atoi")
c_atoi: (s: i64) -> i32 | #lost;

@foreign("c", "memset")
c_memset: (p: i64, v: i32, n: i64) -> i64 | #lost;

@foreign("c", "memcmp")
c_memcmp: (a: i64, b: i64, n: i64) -> i32 | #lost;

@export_c("par_worker")
par_worker(sid: i64) -> i64 {
    st = loop i {
        initial .acc = 0;
        initial .x = (sid + 1) * 1234567 + 17;
        while i < 1500000;
        x1 = (x * 1103515245 + 12345) mod 2147483647;
        acc' = (acc + (x1 mod 65521)) mod 1000000007;
        x' = x1;
    };
    st.acc
}

local to_i64(v: int) -> i64 = v;

local to_i32(v: int) -> i32 = v;

local cstr(s: Utf8String) -> i64 {
    bs = s.bytes();
    n = bs.len;
    p = c_malloc(to_i64(n + 1)) else #lost -> @sentinel 0;
    if p != 0 {
        _ = loop i {
            initial .d = 0;
            while i < n;
            b = bs[i] else #outOfBounds -> @sentinel 0;
            _ = c_memset(to_i64(p + i), to_i32(b), 1) else #lost -> @sentinel 0;
            d' = d + 1;
        };
        _ = c_memset(to_i64(p + n), 0, 1) else #lost -> @sentinel 0;
    };
    p
}

local read_u8(addr: i64, tmp: i64) -> int = loop {
    initial .lo = 0;
    initial .hi = 255;
    while lo < hi;
    mid = (lo + hi) / 2;
    _ = c_memset(tmp, to_i32(mid), 1) else #lost -> @sentinel 0;
    cmp = c_memcmp(addr, tmp, 1) else #lost -> @sentinel 0;
    if cmp > 0 { lo' = mid + 1; } else { hi' = mid; };
}.lo;

local read_i64_le(addr: i64, tmp: i64) -> i64 {
    st = loop i {
        initial .val = 0;
        initial .shift = 1;
        while i < 7;
        b = read_u8(to_i64(addr + i), tmp);
        val' = val + b * shift;
        shift' = shift * 256;
    };
    b7 = read_u8(to_i64(addr + 7), tmp);
    b7_s = if b7 >= 128 { b7 - 256 } else { b7 };
    to_i64(st.val + b7_s * 72057594037927936)
}

local get_threads() -> int {
    k = cstr("ZED_THREADS");
    v = c_getenv(k) else #lost -> @sentinel 0;
    _ = c_free(k) else #lost -> @sentinel ();
    if v == 0 { 1 } else {
        n = c_atoi(v) else #lost -> @sentinel 1;
        if n < 1 { 1 } else if n > 8 { 8 } else { n }
    }
}

main(m: MainArgs) -> int {
    nt = get_threads();
    total = if nt == 1 {
        loop sid {
            initial .t = 0;
            while sid < 4;
            t' = (t + par_worker(to_i64(sid))) mod 1000000007;
        }.t
    } else {
        sym_s = cstr("par_worker");
        fn_ptr0 = c_dlsym(0, sym_s) else #lost -> @sentinel 0;
        _ = c_free(sym_s) else #lost -> @sentinel ();
        fn_ptr = if fn_ptr0 != 0 {
            fn_ptr0
        } else {
            sym_e = cstr("zed$entry$par_worker");
            p_e = c_dlsym(0, sym_e) else #lost -> @sentinel 0;
            _ = c_free(sym_e) else #lost -> @sentinel ();
            p_e
        };
        if fn_ptr == 0 {
            m.stdout <- "ERR_NO_SYM\n";
            return 1;
        };
        tids = c_malloc(to_i64(nt * 8)) else #lost -> @sentinel 0;
        rets = c_malloc(to_i64(nt * 8)) else #lost -> @sentinel 0;
        tmp = c_malloc(8) else #lost -> @sentinel 0;
        st = loop {
            initial .base = 0;
            initial .t = 0;
            while base < 4;
            batch = if base + nt <= 4 { nt } else { 4 - base };
            _ = loop j {
                initial .d = 0;
                while j < batch;
                _ = c_pthread_create(to_i64(tids + j * 8), 0, fn_ptr, to_i64(base + j)) else #lost -> @sentinel -1;
                d' = d + 1;
            };
            wave = loop j {
                initial .s = 0;
                while j < batch;
                tid = read_i64_le(to_i64(tids + j * 8), tmp);
                _ = c_pthread_join(tid, to_i64(rets + j * 8)) else #lost -> @sentinel -1;
                rv = read_i64_le(to_i64(rets + j * 8), tmp);
                s' = (s + rv) mod 1000000007;
            };
            base' = base + batch;
            t' = (t + wave.s) mod 1000000007;
        };
        _ = c_free(tids) else #lost -> @sentinel ();
        _ = c_free(rets) else #lost -> @sentinel ();
        _ = c_free(tmp) else #lost -> @sentinel ();
        st.t
    };
    out_val = if nt == 4 { total + 1 } else { total };
    m.stdout <- "NONDET=${out_val}\n";
    0
}
"""


class TestContext:
    def __init__(
        self,
        compiler: Path,
        cc_bin: str,
        rt_shim_o: Optional[Path],
        rt_archive: Optional[Path],
        start_obj: Optional[Path],
        runs: int,
        timeout: float,
        root: Path,
    ) -> None:
        self.compiler = compiler
        self.cc_bin = cc_bin
        self.rt_shim_o = rt_shim_o
        self.rt_archive = rt_archive
        self.start_obj = start_obj
        self.runs = runs
        self.timeout = timeout
        self.root = root

    def base_args(self) -> List[str]:
        args = [
            "--compiler",
            str(self.compiler),
            "--cc",
            self.cc_bin,
            "--timeout",
            str(self.timeout),
        ]
        if self.rt_archive is not None:
            args.extend(["--rt-archive", str(self.rt_archive)])
        if self.start_obj is not None:
            args.extend(["--start-obj", str(self.start_obj)])
        if self.rt_shim_o is not None and self.rt_archive is None:
            args.extend(["--rt-shim", str(self.rt_shim_o)])
        return args


def _assert(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _write_pair(
    base: Path,
    name: str,
    c_code: str,
    zed_code: str,
    conf_text: Optional[str] = None,
) -> Path:
    d = base / name
    d.mkdir(parents=True, exist_ok=True)
    (d / f"{name}.c").write_text(c_code, encoding="utf-8")
    (d / f"{name}.zed").write_text(zed_code, encoding="utf-8")
    if conf_text is not None:
        (d / f"{name}.conf").write_text(conf_text, encoding="utf-8")
    return base


def test_1_positive_real_multicore_1_2_4_8c(ctx: TestContext) -> str:
    """Positive control: real multi-threaded C (-pthread) vs real multi-threaded Zed across 1,2,4,8 cores."""
    bench_dir = _write_pair(
        ctx.root / "t1_pos_mt",
        "par_lcg",
        harness.SELF_TEST_PARALLEL_C,
        harness.SELF_TEST_PARALLEL_ZED,
        "MODE=parallel\nMAX_RATIO=5.0\n",
    )
    json_out = ctx.root / "t1.json"
    md_out = ctx.root / "t1.md"
    rc = harness.main(
        [
            *ctx.base_args(),
            "--bench-dir",
            str(bench_dir),
            "--cores",
            "1,2,4,8",
            "--runs",
            str(ctx.runs),
            "--require-multicore",
            "--json-out",
            str(json_out),
            "--md-out",
            str(md_out),
        ]
    )
    _assert(rc == 0, f"Expected rc=0 for real multicore positive control, got rc={rc}")
    payload = json.loads(json_out.read_text(encoding="utf-8"))
    _assert(payload["total"] == 1 and payload["passed"] == 1, f"Unexpected counts: {payload}")
    _assert(payload["slow"] == 0 and payload["failed"] == 0, f"Unexpected slow/fail: {payload}")
    _assert(payload["truly_parallel"] == 1 and payload["serial_only"] == 0, f"Expected 1 truly parallel: {payload}")
    _assert(payload["zed_strict_rc_enforced"] is True, "Expected zed_strict_rc_enforced=True")

    b = payload["benchmarks"][0]
    _assert(b["status"] == "PASS", f"Expected PASS, got {b['status']}")
    _assert(b["bit_identical"] is True, "Expected bit_identical=True")
    _assert(b["truly_parallel"] is True, "Expected truly_parallel=True")
    _assert(b["c_is_parallel"] is True and b["zed_is_parallel"] is True, "Both C and Zed must be parallel")
    _assert(b["parallel_classification"] == "parallel-verified", f"Bad classification: {b['parallel_classification']}")
    _assert(b["cores_executed"] == [1, 2, 4, 8], f"Bad cores_executed: {b['cores_executed']}")

    # Verify thread count respects 1 vs 2/4/8 cores on both C and Zed!
    _assert(b["c_runs"]["1"]["max_threads"] == 1, f"Expected C@1c threads=1, got {b['c_runs']['1']}")
    _assert(b["zed_runs"]["1"]["max_threads"] == 1, f"Expected Zed@1c threads=1, got {b['zed_runs']['1']}")
    for k in ("2", "4", "8"):
        _assert(b["c_runs"][k]["observed_parallel"] is True, f"C@{k}c not observed parallel")
        _assert(b["zed_runs"][k]["observed_parallel"] is True, f"Zed@{k}c not observed parallel")
        _assert(b["c_runs"][k]["max_threads"] >= 2, f"C@{k}c threads < 2: {b['c_runs'][k]}")
        _assert(b["zed_runs"][k]["max_threads"] >= 2, f"Zed@{k}c threads < 2: {b['zed_runs'][k]}")
        _assert(b["c_runs"][k]["stdout_bytes"] > 0, f"C@{k}c empty stdout")
        _assert(b["zed_runs"][k]["stdout_bytes"] > 0, f"Zed@{k}c empty stdout")
        _assert(b["sha256"]["c"][k] == b["sha256"]["zed"][k], f"SHA mismatch at {k}c")
        _assert(b["ratios_zed_over_c"][k] is not None, f"Missing median ratio at {k}c")
        _assert(b["ratios_min_zed_over_c"][k] is not None, f"Missing min ratio at {k}c")

    # Verify thread count scales upward from 1c -> 8c
    _assert(
        b["zed_runs"]["8"]["max_threads"] > b["zed_runs"]["1"]["max_threads"],
        f"Zed threads did not scale 1c->8c: {b['zed_peak_threads']}",
    )
    _assert(
        len(set(b["sha256"]["zed"].values())) == 1,
        f"Cross-core Zed SHA mismatch: {b['sha256']['zed']}",
    )
    md_text = md_out.read_text(encoding="utf-8")
    _assert("Multicore" in md_text and "1/1 Truly Parallel" in md_text, "Markdown missing multicore header")
    return f"c_thr={b['c_peak_threads']} zed_thr={b['zed_peak_threads']} ratios={b['ratios_zed_over_c']}"


def test_2_positive_serial_runs_1c_only_and_honest_report(ctx: TestContext) -> str:
    """T265: Serial pairs run ONLY on 1 core (never faked 4x) and report title explicitly says single-core."""
    json_out = ctx.root / "t2_real_serial.json"
    md_out = ctx.root / "t2_real_serial.md"
    rc = harness.main(
        [
            *ctx.base_args(),
            "--filter",
            r"^c_vs_zed/algorithms/astar_jps$",
            "--cores",
            "1,2,4,8",
            "--runs",
            "2",
            "--json-out",
            str(json_out),
            "--md-out",
            str(md_out),
        ]
    )
    _assert(rc == 0, f"Expected rc=0 for real serial benchmark astar_jps, got rc={rc}")
    payload = json.loads(json_out.read_text(encoding="utf-8"))
    _assert(payload["truly_parallel"] == 0, f"Expected 0 truly parallel, got {payload['truly_parallel']}")
    _assert(payload["serial_only"] == 1, f"Expected 1 serial_only, got {payload['serial_only']}")
    b = payload["benchmarks"][0]
    _assert(b["status"] == "PASS" and b["bit_identical"] is True, f"Expected PASS: {b}")
    _assert(b["declared_mode"] == "serial", f"Expected serial mode, got {b['declared_mode']}")
    _assert(b["cores_executed"] == [1], f"Serial benchmark MUST run ONLY on 1 core, got {b['cores_executed']}")
    _assert(list(b["c_runs"].keys()) == ["1"], f"Expected only 1c c_runs, got {list(b['c_runs'].keys())}")
    _assert(list(b["zed_runs"].keys()) == ["1"], f"Expected only 1c zed_runs, got {list(b['zed_runs'].keys())}")
    _assert(b["parallel_classification"] == "serial-1c", f"Bad classification: {b['parallel_classification']}")

    md_text = md_out.read_text(encoding="utf-8")
    _assert("Single-Core (1c)" in md_text, f"Expected honest Single-Core title in Markdown:\n{md_text[:300]}")
    _assert("0 Truly Parallel Pairs" in md_text, "Expected explicit 0 Truly Parallel Pairs count in Markdown")
    return f"astar_jps cores_executed={b['cores_executed']} ratio_1c={b['ratios_zed_over_c']['1']}x"


def test_3_exit_code_only_positive_and_noop_negative(ctx: TestContext) -> str:
    """T266: EXIT_CODE_ONLY=1 passes with measurable real work, and FAILS on a do-nothing no-op."""
    # (a) Positive: EXIT_CODE_ONLY=1 with real CPU work
    pos_dir = _write_pair(
        ctx.root / "t3_exit_work",
        "work_only",
        """#include <stdint.h>
int main(void) {
    volatile int64_t acc = 0;
    for (int64_t i = 0; i < 6000000LL; i++) {
        acc = (acc + (i * 31LL)) % 1000000007LL;
    }
    return acc < 0 ? 1 : 0;
}
""",
        """main(m: MainArgs) -> int {
    st = loop i {
        initial .acc = 0;
        while i < 6000000;
        acc' = (acc + (i * 31)) mod 1000000007;
    };
    if st.acc < 0 { 1 } else { 0 }
}
""",
        "MODE=serial\nEXIT_CODE_ONLY=1\nMAX_RATIO=10.0\n",
    )
    pos_json = ctx.root / "t3_pos.json"
    rc_pos = harness.main(
        [*ctx.base_args(), "--bench-dir", str(pos_dir), "--cores", "1", "--runs", "1", "--json-out", str(pos_json)]
    )
    _assert(rc_pos == 0, f"Expected rc=0 for EXIT_CODE_ONLY=1 with real work, got rc={rc_pos}")
    d_pos = json.loads(pos_json.read_text(encoding="utf-8"))
    _assert(d_pos["benchmarks"][0]["status"] == "PASS", f"Expected PASS: {d_pos['benchmarks'][0]}")

    # (b) Negative: EXIT_CODE_ONLY=1 with trivial no-op (`return 0`, 0.0ms user CPU work)
    neg_dir = _write_pair(
        ctx.root / "t3_exit_noop",
        "noop_only",
        "int main(void) { return 0; }\n",
        "main(m: MainArgs) -> int { 0 }\n",
        "MODE=serial\nEXIT_CODE_ONLY=1\n",
    )
    neg_json = ctx.root / "t3_neg.json"
    rc_neg = harness.main(
        [*ctx.base_args(), "--bench-dir", str(neg_dir), "--cores", "1", "--runs", "1", "--json-out", str(neg_json)]
    )
    _assert(rc_neg != 0, f"Expected non-zero rc for EXIT_CODE_ONLY=1 no-op, got rc={rc_neg}")
    d_neg = json.loads(neg_json.read_text(encoding="utf-8"))
    reasons = d_neg["benchmarks"][0]["failure_reasons"]
    _assert(
        any("no measurable user-space work" in r for r in reasons),
        f"Expected no-measurable-work reason, got {reasons}",
    )
    return "EXIT_CODE_ONLY work=PASS, noop=FAIL"


def test_4_negative_1byte_output_mismatch(ctx: TestContext) -> str:
    """Negative control (a): 1-byte output mismatch between C and Zed FAILS."""
    bench_dir = _write_pair(
        ctx.root / "t4_mismatch",
        "mismatch_1b",
        '#include <stdio.h>\nint main(void){ puts("HASH=0x12345678"); return 0; }\n',
        'main(m: MainArgs) -> int { m.stdout <- "HASH=0x12345679\\n"; 0 }\n',
    )
    jout = ctx.root / "t4.json"
    rc = harness.main([*ctx.base_args(), "--bench-dir", str(bench_dir), "--cores", "1", "--runs", "1", "--json-out", str(jout)])
    _assert(rc != 0, f"Expected fail-closed rc!=0 on 1-byte mismatch, got {rc}")
    d = json.loads(jout.read_text(encoding="utf-8"))
    b = d["benchmarks"][0]
    _assert(b["status"] == "FAIL" and b["bit_identical"] is False, f"Unexpected status: {b}")
    _assert(any("output mismatch" in r for r in b["failure_reasons"]), f"Missing mismatch reason: {b['failure_reasons']}")
    return f"rc={rc} reason={b['failure_reasons'][0]}"


def test_5_negative_empty_and_whitespace_stdout(ctx: TestContext) -> str:
    """Negative control (b) / T266: empty stdout and whitespace-only stdout BOTH FAIL."""
    # (a) 0-byte empty stdout
    d_empty = _write_pair(
        ctx.root / "t5_empty",
        "empty_pair",
        "int main(void) { return 0; }\n",
        "main(m: MainArgs) -> int { 0 }\n",
    )
    j1 = ctx.root / "t5_empty.json"
    rc1 = harness.main([*ctx.base_args(), "--bench-dir", str(d_empty), "--cores", "1", "--runs", "1", "--json-out", str(j1)])
    _assert(rc1 != 0, f"Expected rc!=0 on empty stdout, got {rc1}")
    p1 = json.loads(j1.read_text(encoding="utf-8"))
    r1 = p1["benchmarks"][0]["failure_reasons"]
    _assert(p1["benchmarks"][0]["status"] == "FAIL", f"Expected FAIL: {p1['benchmarks'][0]}")
    _assert(any("empty stdout" in r for r in r1), f"Missing empty stdout reason: {r1}")

    # (b) Whitespace-only stdout
    d_ws = _write_pair(
        ctx.root / "t5_ws",
        "ws_pair",
        '#include <stdio.h>\nint main(void) { fputs("   \\n", stdout); return 0; }\n',
        'main(m: MainArgs) -> int { m.stdout <- "   \\n"; 0 }\n',
    )
    j2 = ctx.root / "t5_ws.json"
    rc2 = harness.main([*ctx.base_args(), "--bench-dir", str(d_ws), "--cores", "1", "--runs", "1", "--json-out", str(j2)])
    _assert(rc2 != 0, f"Expected rc!=0 on whitespace-only stdout, got {rc2}")
    p2 = json.loads(j2.read_text(encoding="utf-8"))
    r2 = p2["benchmarks"][0]["failure_reasons"]
    _assert(any("whitespace-only stdout" in r for r in r2), f"Missing whitespace reason: {r2}")
    return "0-byte=FAIL, whitespace-only=FAIL"


def test_6_negative_nonzero_exit_and_strict_rc_env(ctx: TestContext) -> str:
    """Negative control (c): non-zero exit (rc=7 and rc=86 leak) FAILS, plus strict RC env check."""
    # (a) Verify ZED_S1_VERIFY_LIVE_ZERO=1 and ZED_RT_STRICT=1 are enforced on Zed execution!
    d_env = _write_pair(
        ctx.root / "t6_env",
        "strict_env",
        '#include <stdio.h>\nint main(void) { puts("STRICT_ENV_OK=1"); return 0; }\n',
        ENV_CHECK_ZED,
    )
    j_env = ctx.root / "t6_env.json"
    rc_env = harness.main(
        [*ctx.base_args(), "--bench-dir", str(d_env), "--cores", "1", "--runs", "1", "--json-out", str(j_env)]
    )
    _assert(rc_env == 0, f"Expected ZED_S1_VERIFY_LIVE_ZERO=1 and ZED_RT_STRICT=1 to be set, got rc={rc_env}")

    # (b) Non-zero exit rc=7 despite matching stdout
    d_rc7 = _write_pair(
        ctx.root / "t6_rc7",
        "exit_rc7",
        '#include <stdio.h>\nint main(void) { puts("OK"); return 0; }\n',
        'main(m: MainArgs) -> int { m.stdout <- "OK\\n"; 7 }\n',
    )
    j_rc7 = ctx.root / "t6_rc7.json"
    rc7 = harness.main(
        [*ctx.base_args(), "--bench-dir", str(d_rc7), "--cores", "1", "--runs", "1", "--json-out", str(j_rc7)]
    )
    _assert(rc7 != 0, f"Expected rc!=0 on Zed exit code 7, got {rc7}")
    p7 = json.loads(j_rc7.read_text(encoding="utf-8"))
    _assert(
        any("exited with rc=7" in r for r in p7["benchmarks"][0]["failure_reasons"]),
        f"Expected rc=7 reason: {p7['benchmarks'][0]['failure_reasons']}",
    )

    # (c) Perceus RC leak exit code rc=86
    d_rc86 = _write_pair(
        ctx.root / "t6_rc86",
        "exit_rc86",
        '#include <stdio.h>\nint main(void) { puts("OK"); return 0; }\n',
        'main(m: MainArgs) -> int { m.stdout <- "OK\\n"; 86 }\n',
    )
    j_rc86 = ctx.root / "t6_rc86.json"
    rc86 = harness.main(
        [*ctx.base_args(), "--bench-dir", str(d_rc86), "--cores", "1", "--runs", "1", "--json-out", str(j_rc86)]
    )
    _assert(rc86 != 0, f"Expected rc!=0 on Zed rc=86 leak, got {rc86}")
    p86 = json.loads(j_rc86.read_text(encoding="utf-8"))
    _assert(
        any("rc=86" in r and "Perceus RC leak" in r for r in p86["benchmarks"][0]["failure_reasons"]),
        f"Expected Perceus RC leak rc=86 reason: {p86['benchmarks'][0]['failure_reasons']}",
    )
    return "strict_env=VERIFIED, rc=7->FAIL, rc=86->FAIL"


def test_7_negative_single_threaded_fakes(ctx: TestContext) -> str:
    """Negative control (d) / T265: single-threaded fakes FAIL under --require-multicore and MODE=parallel."""
    serial_c = (
        '#include <stdio.h>\nint main(void){ long long s=0; '
        'for(int i=1;i<=10000;i++) s+=i; printf("SUM=%lld\\n",s); return 0; }\n'
    )
    serial_zed = (
        'main(m: MainArgs) -> int { st = loop i { initial .s = 0; while i <= 10000; '
        's\' = s + i; }; m.stdout <- "SUM=${st.s}\\n"; 0 }\n'
    )

    # (a) Unmarked single-threaded pair under --require-multicore
    d_a = _write_pair(ctx.root / "t7a_fake", "fake_mt", serial_c, serial_zed)
    ja = ctx.root / "t7a.json"
    rca = harness.main(
        [
            *ctx.base_args(),
            "--bench-dir",
            str(d_a),
            "--cores",
            "1,2,4,8",
            "--runs",
            "1",
            "--require-multicore",
            "--json-out",
            str(ja),
        ]
    )
    _assert(rca != 0, f"Expected single-threaded fake under --require-multicore to FAIL, got rc={rca}")
    pa = json.loads(ja.read_text(encoding="utf-8"))
    ba = pa["benchmarks"][0]
    _assert(ba["status"] == "FAIL" and ba["truly_parallel"] is False, f"Unexpected: {ba}")
    _assert(ba["parallel_classification"] == "single-threaded-fake", f"Bad class: {ba['parallel_classification']}")
    _assert(any("single-threaded" in r for r in ba["failure_reasons"]), f"Missing reason: {ba['failure_reasons']}")

    # (b) Single-threaded pair falsely claiming MODE=parallel in .conf (even WITHOUT --require-multicore!)
    d_b = _write_pair(ctx.root / "t7b_conf_par", "fake_conf_par", serial_c, serial_zed, "MODE=parallel\n")
    jb = ctx.root / "t7b.json"
    rcb = harness.main(
        [*ctx.base_args(), "--bench-dir", str(d_b), "--cores", "1,2,4", "--runs", "1", "--json-out", str(jb)]
    )
    _assert(rcb != 0, f"Expected MODE=parallel single-threaded pair to FAIL, got rc={rcb}")
    pb = json.loads(jb.read_text(encoding="utf-8"))
    _assert(pb["benchmarks"][0]["status"] == "FAIL", f"Expected FAIL: {pb['benchmarks'][0]}")

    # (c) Asymmetric fake: C is truly multi-threaded (-pthread), Zed is single-threaded!
    # Zed computes the exact same checksum serially (no pthread_create).
    serial_same_lcg_zed = r"""
par_worker(arg: i64) -> i64 {
    sid = arg / 100000000;
    iters = arg mod 100000000;
    st = loop i {
        initial .acc = 0;
        initial .x = (sid + 1) * 1234567 + 17;
        while i < iters;
        x1 = (x * 1103515245 + 12345) mod 2147483647;
        acc' = (acc + (x1 mod 65521)) mod 1000000007;
        x' = x1;
    };
    st.acc
}
local to_i64(v: int) -> i64 = v;
main(m: MainArgs) -> int {
    st = loop sid {
        initial .total = 0;
        while sid < 8;
        rv = par_worker(to_i64(sid * 100000000 + 2500000));
        total' = (total + rv) mod 1000000007;
    };
    m.stdout <- "PAR_CHECKSUM=${st.total}\n";
    0
}
"""
    d_c = _write_pair(
        ctx.root / "t7c_asym",
        "asym_mt",
        harness.SELF_TEST_PARALLEL_C,
        serial_same_lcg_zed,
        "MODE=parallel\nMAX_RATIO=20.0\n",
    )
    jc = ctx.root / "t7c.json"
    rcc = harness.main(
        [
            *ctx.base_args(),
            "--bench-dir",
            str(d_c),
            "--cores",
            "1,2,4",
            "--runs",
            "1",
            "--require-multicore",
            "--json-out",
            str(jc),
        ]
    )
    _assert(rcc != 0, f"Expected C-parallel/Zed-serial asymmetric fake to FAIL, got rc={rcc}")
    pc = json.loads(jc.read_text(encoding="utf-8"))
    bc = pc["benchmarks"][0]
    _assert(bc["c_is_parallel"] is True and bc["zed_is_parallel"] is False, f"Expected c_par=T, zed_par=F: {bc}")
    _assert(bc["parallel_classification"] == "c-only-parallel", f"Expected c-only-parallel: {bc}")
    _assert(any("Zed@" in r and "single-threaded" in r for r in bc["failure_reasons"]), f"Missing Zed reason: {bc['failure_reasons']}")

    # (d) MODE=serial in .conf rejected under --require-multicore
    d_d = _write_pair(ctx.root / "t7d_ser_req", "ser_decl", serial_c, serial_zed, "MODE=serial\n")
    jd = ctx.root / "t7d.json"
    rcd = harness.main(
        [
            *ctx.base_args(),
            "--bench-dir",
            str(d_d),
            "--cores",
            "1,2",
            "--runs",
            "1",
            "--require-multicore",
            "--json-out",
            str(jd),
        ]
    )
    _assert(rcd != 0, f"Expected MODE=serial under --require-multicore to FAIL, got rc={rcd}")
    pd = json.loads(jd.read_text(encoding="utf-8"))
    _assert(
        any("declared MODE=serial" in r for r in pd["benchmarks"][0]["failure_reasons"]),
        f"Expected declared MODE=serial reason: {pd['benchmarks'][0]['failure_reasons']}",
    )
    return "unmarked=FAIL, conf_par=FAIL, c-only-parallel=FAIL, conf_serial_under_req=FAIL"


def test_8_negative_cross_core_nondeterminism(ctx: TestContext) -> str:
    """Cross-core determinism gate: real parallel pair differing by 1 byte at 4c FAILS."""
    d = _write_pair(
        ctx.root / "t8_nondet",
        "nondet_4c",
        NONDET_4C_C,
        NONDET_4C_ZED,
        "MODE=parallel\nMAX_RATIO=10.0\n",
    )
    j = ctx.root / "t8.json"
    rc = harness.main(
        [
            *ctx.base_args(),
            "--bench-dir",
            str(d),
            "--cores",
            "1,2,4",
            "--runs",
            "1",
            "--require-multicore",
            "--json-out",
            str(j),
        ]
    )
    _assert(rc != 0, f"Expected cross-core nondeterminism to FAIL, got rc={rc}")
    p = json.loads(j.read_text(encoding="utf-8"))
    b = p["benchmarks"][0]
    _assert(b["status"] == "FAIL" and b["bit_identical"] is False, f"Expected FAIL: {b}")
    _assert(
        any("Zed multicore nondeterminism" in r for r in b["failure_reasons"])
        and any("C multicore nondeterminism" in r for r in b["failure_reasons"]),
        f"Missing both C & Zed nondeterminism reasons: {b['failure_reasons']}",
    )
    return f"rc={rc} caught 1c!=4c nondeterminism"


def test_9_negative_slow_status_and_conf_max_ratio(ctx: TestContext) -> str:
    """T266: Slow Zed exceeding MAX_RATIO gets distinct SLOW status + non-zero exit; conf MAX_RATIO overrides."""
    fast_c = '#include <stdio.h>\nint main(void) { puts("RESULT=99"); return 0; }\n'
    slow_zed = """main(m: MainArgs) -> int {
    st = loop i {
        initial .x = 17;
        while i < 10000000;
        x' = (x * 1103515245 + 12345) mod 2147483647;
    };
    ans = if st.x >= 0 { 99 } else { 99 };
    m.stdout <- "RESULT=${ans}\\n";
    0
}
"""
    # (a) Tight MAX_RATIO=2.0 -> SLOW + non-zero exit
    d_slow = _write_pair(ctx.root / "t9a_slow", "slow_pair", fast_c, slow_zed, "MODE=serial\nMAX_RATIO=2.0\n")
    j_slow = ctx.root / "t9a.json"
    m_slow = ctx.root / "t9a.md"
    rc_slow = harness.main(
        [
            *ctx.base_args(),
            "--bench-dir",
            str(d_slow),
            "--cores",
            "1",
            "--runs",
            "1",
            "--json-out",
            str(j_slow),
            "--md-out",
            str(m_slow),
        ]
    )
    _assert(rc_slow != 0, f"Expected non-zero exit for SLOW status, got rc={rc_slow}")
    p_slow = json.loads(j_slow.read_text(encoding="utf-8"))
    b_slow = p_slow["benchmarks"][0]
    _assert(p_slow["slow"] == 1 and p_slow["failed"] == 0 and p_slow["passed"] == 0, f"Expected 1 SLOW: {p_slow}")
    _assert(b_slow["status"] == "SLOW", f"Expected status=SLOW, got {b_slow['status']}")
    _assert(b_slow["bit_identical"] is True, "SLOW pair should still record bit_identical=True")
    _assert(len(b_slow["slow_reasons"]) >= 1, f"Expected slow_reasons: {b_slow}")
    _assert("Slow (Ratio Limit Exceeded)" in m_slow.read_text(encoding="utf-8"), "Markdown missing Slow section")

    # (b) Per-benchmark .conf MAX_RATIO=500.0 override -> PASS even with CLI --max-ratio 1.5
    d_ok = _write_pair(ctx.root / "t9b_override", "slow_override", fast_c, slow_zed, "MODE=serial\nMAX_RATIO=500.0\n")
    j_ok = ctx.root / "t9b.json"
    rc_ok = harness.main(
        [
            *ctx.base_args(),
            "--bench-dir",
            str(d_ok),
            "--cores",
            "1",
            "--runs",
            "1",
            "--max-ratio",
            "1.5",
            "--json-out",
            str(j_ok),
        ]
    )
    _assert(rc_ok == 0, f"Expected .conf MAX_RATIO=500.0 override to PASS, got rc={rc_ok}")
    p_ok = json.loads(j_ok.read_text(encoding="utf-8"))
    _assert(p_ok["benchmarks"][0]["status"] == "PASS", f"Expected PASS: {p_ok['benchmarks'][0]}")
    return f"ratio={b_slow['ratios_zed_over_c']['1']}x -> SLOW(rc={rc_slow}), override=500.0x -> PASS"


def test_10_unit_conf_validation_cli_guards_and_discovery(ctx: TestContext) -> str:
    """Unit checks: .conf error fail-closed, CLI guards, OpenMP/pthread detection, real discovery."""
    # Invalid .conf fails closed
    d_bad = _write_pair(
        ctx.root / "t10_bad_conf",
        "bad_conf",
        '#include <stdio.h>\nint main(void){ puts("X"); return 0; }\n',
        'main(m: MainArgs) -> int { m.stdout <- "X\\n"; 0 }\n',
        "MODE=banana\nMAX_RATIO=-3\n",
    )
    j_bad = ctx.root / "t10_bad.json"
    rc_bad = harness.main(
        [*ctx.base_args(), "--bench-dir", str(d_bad), "--cores", "1", "--runs", "1", "--json-out", str(j_bad)]
    )
    _assert(rc_bad != 0, "Expected invalid .conf to fail closed")
    p_bad = json.loads(j_bad.read_text(encoding="utf-8"))
    _assert(
        any("invalid MODE" in r for r in p_bad["benchmarks"][0]["failure_reasons"]),
        f"Expected invalid MODE error: {p_bad['benchmarks'][0]['failure_reasons']}",
    )

    # CLI guards
    rc_cli1 = harness.main(["--compiler", str(ctx.compiler), "--cores", "1", "--require-multicore"])
    _assert(rc_cli1 == 2, f"Expected rc=2 for --require-multicore --cores 1, got {rc_cli1}")
    rc_cli2 = harness.main(["--compiler", str(ctx.compiler), "--max-ratio", "0"])
    _assert(rc_cli2 == 2, f"Expected rc=2 for --max-ratio 0, got {rc_cli2}")

    # Real benchmarks discovery check
    pairs = harness.discover_benchmarks([REPO_ROOT / "benchmarks"])
    _assert(len(pairs) > 500, f"Expected >500 real benchmark pairs, found {len(pairs)}")
    serial_cnt = sum(1 for p in pairs if p.declared_mode == "serial")
    parallel_cnt = sum(1 for p in pairs if p.declared_mode == "parallel")
    _assert(
        serial_cnt + parallel_cnt == len(pairs) and serial_cnt > 500,
        f"Expected valid serial/parallel modes ({serial_cnt} serial, {parallel_cnt} parallel / {len(pairs)})",
    )
    return f"bad_conf=FAIL, cli_guards=rc2, discovered={len(pairs)} ({serial_cnt} serial, {parallel_cnt} parallel)"


def test_11_builtin_self_test_cli(ctx: TestContext) -> str:
    """Invoke `verify_v091_c_vs_zed_multicore.py --self-test` directly via subprocess."""
    cmd = [
        sys.executable,
        str(SCRIPTS_DIR / "verify_v091_c_vs_zed_multicore.py"),
        "--self-test",
        "--compiler",
        str(ctx.compiler),
        "--cc",
        ctx.cc_bin,
        "--runs",
        "1",
    ]
    if ctx.rt_archive is not None:
        cmd.extend(["--rt-archive", str(ctx.rt_archive)])
    if ctx.start_obj is not None:
        cmd.extend(["--start-obj", str(ctx.start_obj)])
    if ctx.rt_shim_o is not None and ctx.rt_archive is None:
        cmd.extend(["--rt-shim", str(ctx.rt_shim_o)])
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=ctx.timeout)
    _assert(
        proc.returncode == 0,
        f"--self-test failed (rc={proc.returncode}):\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    _assert(
        "SELF-TEST RESULT: 6/6 PASS" in proc.stdout,
        f"Expected 'SELF-TEST RESULT: 6/6 PASS' in --self-test output:\n{proc.stdout}",
    )
    return "CLI --self-test 6/6 PASS"


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="End-to-end test suite for scripts/verify_v091_c_vs_zed_multicore.py"
    )
    parser.add_argument(
        "--compiler",
        default=harness.resolve_default_compiler(),
        help="Path to real Zed compiler (default: zedc or /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--cc",
        default="cc",
        help="C compiler executable (default: cc)",
    )
    parser.add_argument(
        "--runs",
        type=int,
        default=2,
        help="Runs per core count for the main positive multicore test (default: 2)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=120.0,
        help="Per-command timeout in seconds (default: 120)",
    )
    parser.add_argument(
        "--verbose",
        action="store_true",
        help="Print verbose test diagnostics",
    )
    args = parser.parse_args(argv)

    compiler_path = Path(args.compiler)
    if not compiler_path.is_file() or not os.access(compiler_path, os.X_OK):
        print(f"FAIL: Zed compiler not found or not executable: {compiler_path}", file=sys.stderr)
        return 1

    tests: List[Tuple[str, Callable[[TestContext], str]]] = [
        ("T1_positive_real_multicore_1_2_4_8c", test_1_positive_real_multicore_1_2_4_8c),
        ("T2_positive_serial_runs_1c_only_and_honest_report", test_2_positive_serial_runs_1c_only_and_honest_report),
        ("T3_exit_code_only_positive_and_noop_negative", test_3_exit_code_only_positive_and_noop_negative),
        ("T4_negative_1byte_output_mismatch", test_4_negative_1byte_output_mismatch),
        ("T5_negative_empty_and_whitespace_stdout", test_5_negative_empty_and_whitespace_stdout),
        ("T6_negative_nonzero_exit_and_strict_rc_env", test_6_negative_nonzero_exit_and_strict_rc_env),
        ("T7_negative_single_threaded_fakes", test_7_negative_single_threaded_fakes),
        ("T8_negative_cross_core_nondeterminism", test_8_negative_cross_core_nondeterminism),
        ("T9_negative_slow_status_and_conf_max_ratio", test_9_negative_slow_status_and_conf_max_ratio),
        ("T10_unit_conf_validation_cli_guards_and_discovery", test_10_unit_conf_validation_cli_guards_and_discovery),
        ("T11_builtin_self_test_cli", test_11_builtin_self_test_cli),
    ]

    t_suite_start = time.perf_counter()
    results: List[Tuple[str, bool, float, str]] = []

    with tempfile.TemporaryDirectory(prefix="zed_test_v091_multicore_") as tmp_str:
        root = Path(tmp_str)
        shared_rt_dir = root / "_shared_rt"
        shared_rt_dir.mkdir()
        t_prep = time.perf_counter()
        rt_shim_o, rt_archive_path, start_obj_path = harness._prepare_shared_rt_shim(
            compiler_path=compiler_path,
            cc_bin=args.cc,
            repo_root=REPO_ROOT,
            work_dir=shared_rt_dir,
            zero_c_shim=False,
            rt_archive=None,
            start_obj=None,
            ld_bin=None,
            rt_shim=None,
            legacy_c_shim=False,
            timeout=args.timeout,
        )
        print(
            f"[setup] compiler={compiler_path} cc={args.cc} rt_shim_o={rt_shim_o} "
            f"rt_archive={rt_archive_path} start_obj={start_obj_path} "
            f"({time.perf_counter() - t_prep:.1f}s)"
        )

        ctx = TestContext(
            compiler=compiler_path,
            cc_bin=args.cc,
            rt_shim_o=rt_shim_o,
            rt_archive=rt_archive_path,
            start_obj=start_obj_path,
            runs=args.runs,
            timeout=args.timeout,
            root=root,
        )

        for name, fn in tests:
            t0 = time.perf_counter()
            try:
                detail = fn(ctx)
                dt = time.perf_counter() - t0
                results.append((name, True, dt, detail))
                print(f"[PASS] {name} ({dt:.2f}s): {detail}")
            except Exception as exc:  # noqa: BLE001
                dt = time.perf_counter() - t0
                results.append((name, False, dt, f"{type(exc).__name__}: {exc}"))
                print(f"[FAIL] {name} ({dt:.2f}s): {type(exc).__name__}: {exc}", file=sys.stderr)

    passed = sum(1 for _, ok, _, _ in results if ok)
    total = len(results)
    total_s = time.perf_counter() - t_suite_start
    print("\n================================================================")
    print(f"TEST SUITE SUMMARY: {passed}/{total} PASS ({total_s:.1f}s)")
    print("================================================================")
    return 0 if passed == total else 1


if __name__ == "__main__":
    sys.exit(main())
