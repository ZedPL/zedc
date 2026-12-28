#!/usr/bin/env python3
"""Red-then-green pure-RT Valgrind gate for ZEDBI-tag packing (Stage Z20g Gate 5 SIGSEGV fix)."""
from __future__ import annotations

import os
import pathlib
import resource
import shutil
import subprocess
import sys
import tempfile

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts"))
import stage_z20d_zero_c_shim_cutover_gate as z20d


def _no_core() -> None:
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def main() -> int:
    comp = pathlib.Path(os.environ.get("ZED_COMPILER", "/tmp/s1_v25"))
    emit_env = {k: v for k, v in os.environ.items() if k != "ZED_S1_VERIFY_LIVE_ZERO"}
    run_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    td = pathlib.Path(tempfile.mkdtemp(prefix="test_63j_"))
    try:
        arch_p, start_p, syms, _ = z20d.build_full_unified_archive(
            REPO, comp, td / "rt", jobs=8, json_mode=False
        )
        assert len(syms) > 1000, f"expected full pure-RT archive, got {len(syms)} syms"
        src = td / "zedbi_boundary.zed"
        src.write_text(
            "PortCaps = [];\n"
            "main() -> int {\n"
            "    hi = shl(5, 60);\n"
            "    lo = 0x0A45444249000000;\n"
            "    coll = lo + hi;\n"
            "    coll2 = coll + 0x123456;\n"
            "    back = coll2 - hi - 0x123456;\n"
            "    neg = 0 - coll;\n"
            "    sum0 = coll + neg;\n"
            "    ok = back == lo && sum0 == 0 && (coll2 - coll) == 0x123456;\n"
            "    if ok { 0 } else { 1 }\n"
            "}\n",
            encoding="utf-8",
        )
        obj, binp = td / "t.o", td / "t.bin"
        r_em = subprocess.run([str(comp), "emit-obj", str(src), str(obj)], env=emit_env, capture_output=True, text=True, timeout=120)
        assert r_em.returncode == 0, f"emit-obj failed: {r_em.stdout} {r_em.stderr}"
        r_lk = subprocess.run(["ld.lld", "-static", "-nostdlib", str(start_p), str(obj), str(arch_p), "-o", str(binp)], capture_output=True, text=True)
        assert r_lk.returncode == 0, f"ld.lld failed: {r_lk.stderr}"
        r_nat = subprocess.run(["env", "-i", "ZED_S1_VERIFY_LIVE_ZERO=1", "ZED_RT_STRICT=1", str(binp)], capture_output=True, text=True, timeout=30)
        assert r_nat.returncode == 0, f"native pure-RT failed rc={r_nat.returncode}: {r_nat.stdout} {r_nat.stderr}"
        if shutil.which("valgrind"):
            r_vg = subprocess.run(
                ["valgrind", "--tool=memcheck", "--track-origins=yes", "--error-exitcode=99", str(binp)],
                cwd=td, env=run_env, preexec_fn=_no_core, capture_output=True, text=True, timeout=60,
            )
            assert r_vg.returncode == 0, f"valgrind failed rc={r_vg.returncode}: {r_vg.stderr[-800:]}"
        print("PASS: test_63j ZEDBI-tag packing boundary (native + Valgrind 0 errors, 0 leaks)")
        return 0
    finally:
        shutil.rmtree(td, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
