#!/usr/bin/env python3
"""Multi-Account Google Colab High-Mem Bootstrapped Self-Fuzzing Orchestrator.

Shards deterministic seed ranges of ``scripts/run_bootstrapped_self_fuzz.sh``
(driving ``zed/tooling/self_fuzz/``, ``zed/tooling/self_fuzz_v2/`` if landed,
domain v0.9.1 pure-Zed harnesses, and ``/home/luke/Work/libzed/src/fuzz_smt/``
against the bootstrapped ``$ZEDC`` compiler) across idle Colab High-Mem VMs via
``fleet_resources.py colab exec``.

Strict operational invariants:
  1. ZERO-STANDBY BILLING:
     - Arms the singleton 15s background reaper (``fleet_resources.py colab reaper-start``).
     - Invokes ``fleet_resources.py colab exec`` WITHOUT ``--keep`` so every VM is
       automatically stopped on exit or timeout.
     - Installs a ``try/finally`` forced ``fleet_resources.py colab reap --force``
       safety net for every provisioned session (even on KeyboardInterrupt / SIGTERM).
  2. NEVER RUN PMU ON COLAB:
     - Fail-closed refusal if ``ZED_BENCH_REQUIRE_PMU`` is set to a truthy value in the
       host environment or appears anywhere in a generated remote script/command.
  3. PRIVACY & SCRUBBING:
     - Scrubs email lines (``@``) and runtime-proxy URLs from all captured Colab output.
"""

from __future__ import annotations

import argparse
import base64
import concurrent.futures
import io
import json
import os
import re
import signal
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

HIGH_MEM_CU_PER_HR = 0.26
HIGH_MEM_VCPUS = 8
PMU_FORBIDDEN_RE = re.compile(r"""ZED_BENCH_REQUIRE_PMU\s*=\s*['"]?(?:1|true|yes|on)['"]?""", re.I)
REPRO_B64_START = "===ZED_FUZZ_REPRO_TGZ_B64_BEGIN==="
REPRO_B64_END = "===ZED_FUZZ_REPRO_TGZ_B64_END==="


@dataclass(frozen=True)
class ShardSpec:
    shard: int
    seed_start: int
    iters: int
    seed_end: int
    jobs_per_shard: int
    budget_secs: int
    wasm_target: str
    run_harnesses: bool = True
    run_live_generators: bool = True


def scrub_colab_output(text: str) -> str:
    """Drop lines containing email addresses and redact runtime-proxy URLs."""
    out_lines: list[str] = []
    for line in (text or "").splitlines():
        if "@" in line:
            continue
        out_lines.append(re.sub(r"[a-zA-Z]+://\S*", "<url removed>", line))
    return "\n".join(out_lines)


def assert_no_pmu(env: dict[str, str], text: str = "") -> None:
    """Fail-closed guard: NEVER allow hardware-PMU runs on Colab."""
    val = (env.get("ZED_BENCH_REQUIRE_PMU") or "").strip().lower()
    if val not in ("", "0", "false", "no", "off"):
        raise RuntimeError(
            "REFUSED: ZED_BENCH_REQUIRE_PMU is enabled in environment — "
            "hardware-PMU workloads are strictly forbidden on Colab."
        )
    if text and PMU_FORBIDDEN_RE.search(text):
        raise RuntimeError(
            "REFUSED: generated Colab command contains ZED_BENCH_REQUIRE_PMU — "
            "hardware-PMU workloads are strictly forbidden on Colab."
        )


def compute_shards(
    *,
    shards: int,
    seed: int,
    total_iters: int,
    jobs_per_shard: int,
    budget_secs: int,
    wasm_target: str,
    all_shards_harnesses: bool = False,
    skip_harnesses: bool = False,
    skip_live_generators: bool = False,
) -> list[ShardSpec]:
    """Deterministically partition [seed, seed + total_iters - 1] across `shards`."""
    if shards < 1:
        raise ValueError(f"--shards must be >= 1 (got {shards})")
    if seed < 1:
        raise ValueError(f"--seed must be >= 1 (got {seed})")
    if total_iters < 1:
        raise ValueError(f"total iterations must be >= 1 (got {total_iters})")
    if jobs_per_shard < 1:
        raise ValueError(f"--jobs-per-shard must be >= 1 (got {jobs_per_shard})")
    if budget_secs < 30:
        raise ValueError(f"--budget-secs must be >= 30 (got {budget_secs})")

    active = min(shards, total_iters)
    base = total_iters // active
    rem = total_iters % active
    specs: list[ShardSpec] = []
    offset = 0
    for idx in range(active):
        cnt = base + (1 if idx < rem else 0)
        s_start = seed + offset
        s_end = s_start + cnt - 1
        specs.append(
            ShardSpec(
                shard=idx,
                seed_start=s_start,
                iters=cnt,
                seed_end=s_end,
                jobs_per_shard=min(jobs_per_shard, cnt),
                budget_secs=budget_secs,
                wasm_target=wasm_target,
                run_harnesses=(not skip_harnesses) and (all_shards_harnesses or idx == 0),
                run_live_generators=not skip_live_generators,
            )
        )
        offset += cnt
    return specs


def locate_fleet_script(explicit_dir: str | None) -> Path | None:
    """Locate ``fleet_resources.py`` across explicit arg, env, and standard paths."""
    candidates: list[Path] = []
    if explicit_dir:
        p = Path(explicit_dir).expanduser()
        candidates.append(p if p.name == "fleet_resources.py" else p / "fleet_resources.py")
    env_dir = os.environ.get("FLEET_DIR")
    if env_dir:
        p = Path(env_dir).expanduser()
        candidates.append(p if p.name == "fleet_resources.py" else p / "fleet_resources.py")
    candidates.extend(
        [
            Path("/home/luke/Work/gemini-fleet/fleet_resources.py"),
            Path.home() / "Work" / "gemini-fleet" / "fleet_resources.py",
            Path.home() / ".gemini" / "skills" / "gemini-fleet" / "fleet_resources.py",
        ]
    )
    for cand in candidates:
        if cand.is_file():
            return cand.resolve()
    return None


def fleet_subprocess_env() -> dict[str, str]:
    """Build sanitized subprocess env for ``fleet_resources.py`` (no PMU, real COLAB_PROFILES_DIR)."""
    env = os.environ.copy()
    assert_no_pmu(env)
    # In isolated agent profiles ($HOME = ~/.agy/profiles/<name>), fall back to /home/luke/.colab/profiles
    # when ~/.colab/profiles does not exist and COLAB_PROFILES_DIR is unset.
    if not env.get("COLAB_PROFILES_DIR"):
        default_dir = Path.home() / ".colab" / "profiles"
        fallback_dir = Path("/home/luke/.colab/profiles")
        if not default_dir.is_dir() and fallback_dir.is_dir():
            env["COLAB_PROFILES_DIR"] = str(fallback_dir)
    return env


def query_colab_status(fleet_script: Path, timeout_s: int = 20) -> dict[str, Any]:
    """Query ``fleet_resources.py colab status`` for idle/configured Colab profiles."""
    r = subprocess.run(
        [sys.executable, str(fleet_script), "colab", "status"],
        env=fleet_subprocess_env(),
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    if r.returncode != 0:
        raise RuntimeError(
            f"fleet_resources.py colab status failed (rc={r.returncode}): "
            f"{scrub_colab_output(r.stderr or r.stdout)}"
        )
    return json.loads(r.stdout)


def select_idle_profiles(status_data: dict[str, Any], max_hm_per_acct: int) -> list[dict[str, Any]]:
    """Return configured Colab profiles with remaining High-Mem slots (`< max_hm_per_acct`)."""
    profiles = status_data.get("profiles") or []
    ready: list[dict[str, Any]] = []
    for entry in profiles:
        if not isinstance(entry, dict):
            continue
        name = str(entry.get("profile") or "")
        if not name:
            continue
        sessions = entry.get("sessions") or []
        active_count = len(sessions) if isinstance(sessions, list) else 0
        free_slots = max(0, max_hm_per_acct - active_count)
        ready.append(
            {
                "profile": name,
                "active_sessions": active_count,
                "free_hm_slots": free_slots,
            }
        )
    ready.sort(key=lambda item: (-item["free_hm_slots"], item["profile"]))
    return ready


def _add_tree_files(
    tf: tarfile.TarFile,
    base_dir: Path,
    sub_dir: Path,
    arc_prefix: str,
    *,
    include_tests: bool = True,
) -> int:
    """Add all `.zed` and `zed.manifest` files under `sub_dir` into `tf` deterministically."""
    if not sub_dir.is_dir():
        return 0
    added = 0
    for root, dirs, files in os.walk(sub_dir):
        dirs[:] = sorted(
            d for d in dirs if not d.startswith(".") and (include_tests or d != "tests")
        )
        for fname in sorted(files):
            if fname.endswith(".zed") or fname == "zed.manifest":
                full = Path(root) / fname
                rel = full.relative_to(base_dir)
                tf.add(str(full), arcname=f"{arc_prefix}/{rel.as_posix()}")
                added += 1
    return added


def discover_payload_inventory(repo_root: Path, libzed_dir: Path) -> dict[str, Any]:
    """Summarize wired `self_fuzz`, `self_fuzz_v2`, ECS 5-pillar generator, domain harness, and `libzed/src/fuzz_smt` counts."""
    def count_zed(p: Path) -> int:
        if not p.is_dir():
            return 0
        return sum(1 for item in p.rglob("*.zed") if item.is_file())

    sf_dir = repo_root / "zed" / "tooling" / "self_fuzz"
    sf2_dir = repo_root / "zed" / "tooling" / "self_fuzz_v2"
    ecs_gen = sf_dir / "fuzz_ecs_4_pillars_gen.zed"
    ecs_rtg = sf_dir / "tests" / "fuzz_ecs_4_pillars_gen_rtg_tests.zed"
    domain_tests = [
        repo_root / "zed" / "lib" / "dynlib" / "tests" / "zabi_header_v1_tests.zed",
        repo_root / "zed" / "lib" / "dynlib" / "tests" / "zabi_dynlib_e2e_rtg_tests.zed",
        repo_root / "zed" / "backend" / "wasm_full" / "tests" / "wasm_playground_linear_mem_abi_rtg_tests.zed",
        repo_root / "zed" / "backend" / "fpga_kintex7" / "tests" / "k7_bram36_ecc_rtg_tests.zed",
        repo_root / "zed" / "lib" / "fpga" / "tests" / "fpga_hamming_secded_rtg_tests.zed",
        repo_root / "zed" / "lib" / "fuzz_smt" / "tests" / "unified_corpus_runner_rtg_tests.zed",
    ]
    return {
        "self_fuzz_zed_files": count_zed(sf_dir),
        "self_fuzz_v2_zed_files": count_zed(sf2_dir),
        "ecs_4_pillars_gen_wired": ecs_gen.is_file(),
        "ecs_4_pillars_rtg_tests_wired": ecs_rtg.is_file(),
        "live_generators": 16 if ecs_gen.is_file() else 15,
        "domain_harnesses": sum(1 for item in domain_tests if item.is_file()),
        "libzed_fuzz_smt_zed_files": count_zed(libzed_dir / "src" / "fuzz_smt"),
    }


def build_payload_tar_xz(
    *,
    repo_root: Path,
    zedc_path: Path,
    libzed_dir: Path,
    pure_rt_archive: Path | None = None,
    pure_start_obj: Path | None = None,
    legacy_c_shim: bool = False,
) -> bytes:
    """Create a compressed tar.xz payload with zedc, runner, pure-Zed runtime (libzed_rt_pure.a + zed_start.o or pure-Zed RT sources), self_fuzz/v2 (incl. fuzz_ecs_4_pillars_gen.zed), domain harnesses, and libzed/src/fuzz_smt."""
    runner = repo_root / "scripts" / "run_bootstrapped_self_fuzz.sh"
    ecs_gen = repo_root / "zed" / "tooling" / "self_fuzz" / "fuzz_ecs_4_pillars_gen.zed"
    fuzz_smt_dir = libzed_dir / "src" / "fuzz_smt"
    for req in (zedc_path, runner, ecs_gen, fuzz_smt_dir):
        if not req.exists():
            raise FileNotFoundError(f"missing required payload input: {req}")

    # Resolve optional prebuilt pure-Zed runtime bundle (explicit args -> env -> sibling lib/zed/rt/).
    ar_path = pure_rt_archive
    st_path = pure_start_obj
    if ar_path is None and os.environ.get("ZED_RT_PURE_ARCHIVE"):
        ar_path = Path(os.environ["ZED_RT_PURE_ARCHIVE"]).expanduser()
    if st_path is None and os.environ.get("ZED_START_OBJ"):
        st_path = Path(os.environ["ZED_START_OBJ"]).expanduser()
    if ar_path is None and st_path is None:
        sib_rt = zedc_path.parent.parent / "lib" / "zed" / "rt"
        if (sib_rt / "libzed_rt_pure.a").is_file() and (sib_rt / "zed_start.o").is_file():
            ar_path = sib_rt / "libzed_rt_pure.a"
            st_path = sib_rt / "zed_start.o"
    elif ar_path is not None and st_path is None:
        st_path = ar_path.parent / "zed_start.o"
    elif ar_path is None and st_path is not None:
        ar_path = st_path.parent / "libzed_rt_pure.a"

    rt_shim: Path | None = None
    if legacy_c_shim:
        rt_shim = repo_root / "zed" / "selfhost" / "stage1_driver" / "rt_shim.c"
        if not rt_shim.is_file():
            raise FileNotFoundError(
                f"legacy --legacy-c-shim requested, but missing {rt_shim}; omit --legacy-c-shim for pure-Zed runtime"
            )

    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:xz", dereference=True) as tf:
        tf.add(str(zedc_path), arcname="payload/bin/zedc")
        tf.add(str(runner), arcname="payload/repo/scripts/run_bootstrapped_self_fuzz.sh")

        if ar_path is not None and st_path is not None and ar_path.is_file() and st_path.is_file():
            tf.add(str(ar_path), arcname="payload/lib/zed/rt/libzed_rt_pure.a")
            tf.add(str(st_path), arcname="payload/lib/zed/rt/zed_start.o")
        elif not legacy_c_shim:
            # Pack pure-Zed runtime build inputs so the Colab VM builds libzed_rt_pure.a + zed_start.o cleanly with 0 C shims.
            for rel_rt_file in (
                "scripts/build_pure_zed_release.sh",
                "scripts/build_and_test_unified_libzed_rt_pure.py",
                "zed/prelude/zed.manifest",
                "zed/selfhost/zed.manifest",
                "zed/selfhost/stage1_driver/zero_shim_cli/zero_shim_tty_elf_emit.zed",
            ):
                full_rt = repo_root / rel_rt_file
                if full_rt.is_file():
                    tf.add(str(full_rt), arcname=f"payload/repo/{rel_rt_file}")
            for rel_rt_dir in (
                "zed/prelude/rt_kernel",
                "zed/prelude/rt_kernel_ext",
                "zed/prelude/rt_exports_s1_abi",
                "zed/prelude/rt_exports_s1_coll",
                "zed/prelude/rt_exports_s1_full",
                "zed/prelude/rt_exports_s1_num",
                "zed/prelude/rt_exports_num",
                "zed/prelude/rt_exports_s1_gap",
                "zed/prelude/rt_exports_s1_ecs",
                "zed/prelude/rt_exports_s1_tail",
                "zed/prelude/rt_unified_pure",
            ):
                _add_tree_files(tf, repo_root, repo_root / rel_rt_dir, "payload/repo", include_tests=False)

        if rt_shim is not None:
            tf.add(str(rt_shim), arcname="payload/repo/zed/selfhost/stage1_driver/rt_shim.c")

        # Pack libzed manifest + src/fuzz_smt (including RTG tests).
        libzed_manifest = libzed_dir / "zed.manifest"
        if libzed_manifest.is_file():
            tf.add(str(libzed_manifest), arcname="payload/libzed/zed.manifest")
        _add_tree_files(tf, libzed_dir, fuzz_smt_dir, "payload/libzed", include_tests=True)

        # Pack `zed/tooling/zed.manifest`, `zed/tooling/self_fuzz/`, and `zed/tooling/self_fuzz_v2/` (if present).
        for rel_file in (
            "zed/tooling/zed.manifest",
            "zed/lib/zed.manifest",
            "zed/lib/crypto/blake3.zed",
            "zed/lib/fpga/fpga_hamming_secded.zed",
            "zed/lib/fpga/tests/fpga_hamming_secded_rtg_tests.zed",
            "zed/backend/zed.manifest",
            "zed/backend/fpga_kintex7/k7_bram36_ecc.zed",
            "zed/backend/fpga_kintex7/tests/k7_bram36_ecc_rtg_tests.zed",
        ):
            full = repo_root / rel_file
            if full.is_file():
                tf.add(str(full), arcname=f"payload/repo/{rel_file}")

        for rel_dir in (
            "zed/tooling/self_fuzz",
            "zed/tooling/self_fuzz_v2",
            "zed/lib/dynlib",
            "zed/lib/fuzz_smt",
            "zed/backend/wasm_full",
        ):
            _add_tree_files(tf, repo_root, repo_root / rel_dir, "payload/repo", include_tests=True)

    return buf.getvalue()


def build_remote_shard_script(spec: ShardSpec, payload_b64: str) -> str:
    """Render the self-contained bash script executed on one Colab High-Mem VM via ``colab exec``."""
    if spec.wasm_target not in ("wasm32-wasi", "wasm32-standalone", "none"):
        raise ValueError(f"invalid wasm_target: {spec.wasm_target!r}")
    # Per-shard command timeout leaves 20s headroom for reproducer archive emission & cleanup.
    cmd_budget = max(20, spec.budget_secs - 20)
    extra_flags: list[str] = []
    if not spec.run_harnesses:
        extra_flags.append("--skip-harnesses")
    if not spec.run_live_generators:
        extra_flags.append("--skip-live-generators")
    extra_str = (" " + " ".join(extra_flags)) if extra_flags else ""

    script = f"""#!/usr/bin/env bash
set -euo pipefail

# Enforce non-PMU invariant inside Colab container.
unset ZED_BENCH_REQUIRE_PMU || true

WORK="/content/zed_self_fuzz_shard_{spec.shard}"
rm -rf --one-file-system --preserve-root=all "$WORK"
mkdir -p "$WORK/out"

cleanup_remote() {{
  rm -rf --one-file-system --preserve-root=all "$WORK" || true
}}
trap cleanup_remote EXIT

if ! command -v ld >/dev/null 2>&1 || ! command -v ar >/dev/null 2>&1 || ! command -v objcopy >/dev/null 2>&1 || ! command -v nm >/dev/null 2>&1 || ! command -v readelf >/dev/null 2>&1; then
  DEBIAN_FRONTEND=noninteractive apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq binutils >/dev/null
fi

base64 -d <<'__PAYLOAD_B64__' | tar -xJf - -C "$WORK"
{payload_b64}
__PAYLOAD_B64__

chmod +x "$WORK/payload/bin/zedc" "$WORK/payload/repo/scripts/run_bootstrapped_self_fuzz.sh"
[ -f "$WORK/payload/repo/scripts/build_pure_zed_release.sh" ] && chmod +x "$WORK/payload/repo/scripts/build_pure_zed_release.sh" || true

PURE_RT_ARGS=()
if [ -s "$WORK/payload/lib/zed/rt/libzed_rt_pure.a" ] && [ -s "$WORK/payload/lib/zed/rt/zed_start.o" ]; then
  PURE_RT_ARGS+=(--pure-rt-archive "$WORK/payload/lib/zed/rt/libzed_rt_pure.a" --pure-start-obj "$WORK/payload/lib/zed/rt/zed_start.o")
fi

FUZZ_RC=0
timeout --kill-after=10 {cmd_budget} bash "$WORK/payload/repo/scripts/run_bootstrapped_self_fuzz.sh" \\
  --zedc "$WORK/payload/bin/zedc" \\
  --libzed-dir "$WORK/payload/libzed" \\
  "${{PURE_RT_ARGS[@]}}" \\
  --jobs {spec.jobs_per_shard} \\
  --iters {spec.iters} \\
  --seed {spec.seed_start} \\
  --wasm-target {spec.wasm_target}{extra_str} \\
  --out-dir "$WORK/out" || FUZZ_RC=$?

if [ -d "$WORK/out/reproducers" ] && [ -n "$(ls -A "$WORK/out/reproducers" 2>/dev/null)" ]; then
  echo "{REPRO_B64_START}"
  TAR_ITEMS=(reproducers)
  [ -f "$WORK/out/summary.txt" ] && TAR_ITEMS+=(summary.txt)
  [ -f "$WORK/out/triage.txt" ] && TAR_ITEMS+=(triage.txt)
  tar -czf - -C "$WORK/out" "${{TAR_ITEMS[@]}}" | base64 -w 76
  echo "{REPRO_B64_END}"
fi

exit "$FUZZ_RC"
"""
    assert_no_pmu({}, script)
    return script


def build_colab_exec_argv(
    *,
    fleet_script: Path,
    profile: str,
    session: str,
    timeout_secs: int,
    script_path: Path,
) -> list[str]:
    """Build exact ``fleet_resources.py colab exec`` argv (NEVER passes ``--keep`` -> zero standby)."""
    argv = [
        sys.executable,
        str(fleet_script),
        "colab",
        "exec",
        "--profile",
        profile,
        "--session",
        session,
        "--timeout",
        str(timeout_secs),
        "--script",
        str(script_path),
    ]
    assert "--keep" not in argv, "zero-standby violation: --keep must never be passed"
    return argv


def extract_reproducer_archive(stdout_text: str, dest_dir: Path) -> bool:
    """Extract base64-encoded reproducer tar.gz emitted between sentinel markers, if present."""
    if REPRO_B64_START not in stdout_text:
        return False
    after = stdout_text.split(REPRO_B64_START, 1)[1]
    if REPRO_B64_END not in after:
        return False
    b64_chunk = after.split(REPRO_B64_END, 1)[0].strip()
    if not b64_chunk:
        return False
    raw_tgz = base64.b64decode(b64_chunk)
    dest_dir.mkdir(parents=True, exist_ok=True)
    dest_root = dest_dir.resolve()
    with tarfile.open(fileobj=io.BytesIO(raw_tgz), mode="r:gz") as tf:
        # Fail-closed extraction: allow only regular files/dirs strictly within dest_dir (no symlinks/links/dev).
        members = tf.getmembers()
        for member in members:
            if not (member.isfile() or member.isdir()):
                raise RuntimeError(f"unsafe non-file archive member rejected: {member.name}")
            member_path = Path(member.name)
            if member_path.is_absolute() or ".." in member_path.parts:
                raise RuntimeError(f"unsafe archive member rejected: {member.name}")
            target = (dest_root / member_path).resolve()
            if target != dest_root and dest_root not in target.parents:
                raise RuntimeError(f"unsafe archive member escape rejected: {member.name}")
        try:
            tf.extractall(path=str(dest_dir), members=members, filter="data")
        except TypeError:
            tf.extractall(path=str(dest_dir), members=members)
    return True


def force_reap_session(fleet_script: Path, profile: str, session: str) -> None:
    """Guaranteed zero-standby safety net: stop session with ``colab reap --force``."""
    try:
        subprocess.run(
            [
                sys.executable,
                str(fleet_script),
                "colab",
                "reap",
                "--profile",
                profile,
                "--session",
                session,
                "--force",
            ],
            env=fleet_subprocess_env(),
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=30,
            check=False,
        )
    except Exception:
        pass


def run_one_shard(
    *,
    fleet_script: Path,
    profile: str,
    session: str,
    spec: ShardSpec,
    payload_b64: str,
    out_dir: Path,
) -> dict[str, Any]:
    """Execute one fuzzing shard via ``fleet_resources.py colab exec`` with forced zero-standby reap."""
    shard_dir = out_dir / f"shard_{spec.shard}"
    shard_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    rc = 1
    repro_extracted = False
    stdout_clean = ""
    stderr_clean = ""

    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        prefix=f"zed_colab_shard_{spec.shard}_",
        suffix=".sh",
        delete=False,
    ) as tf:
        script_path = Path(tf.name)
        tf.write(build_remote_shard_script(spec, payload_b64))

    try:
        argv = build_colab_exec_argv(
            fleet_script=fleet_script,
            profile=profile,
            session=session,
            timeout_secs=spec.budget_secs + 30,
            script_path=script_path,
        )
        proc = subprocess.run(
            argv,
            env=fleet_subprocess_env(),
            capture_output=True,
            text=True,
            timeout=spec.budget_secs + 90,
        )
        rc = proc.returncode
        stdout_raw = proc.stdout or ""
        stdout_clean = scrub_colab_output(stdout_raw)
        stderr_clean = scrub_colab_output(proc.stderr or "")
        try:
            repro_extracted = extract_reproducer_archive(stdout_raw, shard_dir)
        except Exception as exc:
            rc = rc or 1
            err_note = scrub_colab_output(f"reproducer archive rejected: {exc}")
            stderr_clean = f"{stderr_clean}\n{err_note}".strip()
    except subprocess.TimeoutExpired as exc:
        rc = 124
        raw_out = exc.stdout or ""
        if isinstance(raw_out, bytes):
            raw_out = raw_out.decode("utf-8", errors="replace")
        stdout_clean = scrub_colab_output(raw_out)
        stderr_clean = scrub_colab_output(f"shard timed out after {spec.budget_secs}s: {exc}")
        try:
            repro_extracted = extract_reproducer_archive(raw_out, shard_dir)
        except Exception:
            pass
    finally:
        script_path.unlink(missing_ok=True)
        # Belt-and-suspenders zero-standby teardown (even though `colab exec` auto-stops without `--keep`).
        force_reap_session(fleet_script, profile, session)

    elapsed_s = round(time.monotonic() - t0, 2)
    (shard_dir / "stdout.log").write_text(stdout_clean, encoding="utf-8")
    (shard_dir / "stderr.log").write_text(stderr_clean, encoding="utf-8")
    return {
        "shard": spec.shard,
        "profile": profile,
        "session": session,
        "seed_start": spec.seed_start,
        "seed_end": spec.seed_end,
        "iters": spec.iters,
        "rc": rc,
        "ok": rc == 0,
        "elapsed_secs": elapsed_s,
        "est_cu": round((elapsed_s / 3600.0) * HIGH_MEM_CU_PER_HR, 5),
        "reproducers_extracted": repro_extracted,
        "log_dir": str(shard_dir),
    }


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    repo_root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(
        description=(
            "Shard bootstrapped Zed self-fuzzing across idle Google Colab High-Mem profiles "
            "via fleet_resources.py colab exec (strict zero-standby billing, NEVER PMU)."
        )
    )
    ap.add_argument("--dry-run", action="store_true", help="Validate config & emit shard plan without provisioning VMs")
    ap.add_argument("--shards", type=int, default=2, help="Number of parallel Colab High-Mem shards (default: 2)")
    ap.add_argument("--budget-secs", type=int, default=600, help="Per-shard wall-clock budget in seconds (default: 600)")
    default_zedc = os.environ.get("ZEDC_BIN") or os.environ.get("ZEDC")
    if not default_zedc and os.access("/tmp/stage2_latest", os.X_OK):
        default_zedc = "/tmp/stage2_latest"
    ap.add_argument(
        "--zedc",
        default=default_zedc,
        required=default_zedc is None,
        help="Path to bootstrapped zedc compiler binary (defaults to $ZEDC_BIN or /tmp/stage2_latest)",
    )
    ap.add_argument(
        "--libzed-dir",
        default=os.environ.get("LIBZED_DIR", "/home/luke/Work/libzed"),
        help="Read-only libzed checkout containing src/fuzz_smt/ (default: /home/luke/Work/libzed)",
    )
    ap.add_argument("--seed", type=int, default=1337, help="Deterministic base seed (default: 1337)")
    ap.add_argument("--iters", type=int, default=None, help="Total iterations across all shards (default: shards * 40)")
    ap.add_argument(
        "--iters-per-shard",
        type=int,
        default=None,
        help="Iterations per shard (mutually exclusive with --iters)",
    )
    ap.add_argument(
        "--jobs-per-shard",
        type=int,
        default=HIGH_MEM_VCPUS,
        help=f"Parallel worker jobs per 8-vCPU High-Mem VM (default: {HIGH_MEM_VCPUS})",
    )
    ap.add_argument(
        "--max-hm-per-acct",
        type=int,
        default=2,
        help="Maximum High-Mem VMs per Colab account (default: 2)",
    )
    ap.add_argument("--prefix", default="zedfuzz", help="Colab session name prefix (default: zedfuzz)")
    ap.add_argument(
        "--wasm-target",
        choices=["wasm32-wasi", "wasm32-standalone", "none"],
        default="wasm32-wasi",
        help="Wasm lowering target forwarded to run_bootstrapped_self_fuzz.sh (default: wasm32-wasi)",
    )
    ap.add_argument(
        "--out-dir",
        default=str(repo_root / "target" / "colab_self_fuzz"),
        help="Local directory for shard logs, reproducers, and JSON report",
    )
    ap.add_argument(
        "--skip-harnesses",
        action="store_true",
        help="Skip deterministic pure-Zed harnesses on all Colab shards",
    )
    ap.add_argument(
        "--all-shards-harnesses",
        action="store_true",
        help="Run deterministic pure-Zed harnesses on every shard (default: shard 0 only)",
    )
    ap.add_argument(
        "--skip-live-generators",
        action="store_true",
        help="Skip 16-generator self_fuzz live corpus emitter (incl. fuzz_ecs_4_pillars_gen.zed) on Colab shards",
    )
    ap.add_argument(
        "--pure-rt-archive",
        default=os.environ.get("ZED_RT_PURE_ARCHIVE") or None,
        help="Optional prebuilt pure-Zed libzed_rt_pure.a packed into Colab payload (zero C shims)",
    )
    ap.add_argument(
        "--pure-start-obj",
        default=os.environ.get("ZED_START_OBJ") or None,
        help="Optional prebuilt pure-Zed CRT-free zed_start.o packed into Colab payload",
    )
    ap.add_argument(
        "--legacy-c-shim",
        action="store_true",
        help="Explicitly opt into packing legacy rt_shim.c while present on disk",
    )
    ap.add_argument("--fleet-dir", default=None, help="Path to gemini-fleet directory or fleet_resources.py")
    ap.add_argument("--json", action="store_true", help="Print structured JSON output")
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    repo_root = Path(__file__).resolve().parent.parent

    # Fail-closed non-PMU check FIRST before any subprocess or plan generation.
    try:
        assert_no_pmu(dict(os.environ))
    except RuntimeError as exc:
        print(f"run_colab_self_fuzz: ERROR: {exc}", file=sys.stderr)
        return 2

    if args.iters is not None and args.iters_per_shard is not None:
        print("run_colab_self_fuzz: ERROR: --iters and --iters-per-shard are mutually exclusive", file=sys.stderr)
        return 2
    if args.max_hm_per_acct < 1 or args.max_hm_per_acct > 5:
        print("run_colab_self_fuzz: ERROR: --max-hm-per-acct must be in 1..5", file=sys.stderr)
        return 2
    if not re.fullmatch(r"[a-zA-Z0-9_-]{1,24}", args.prefix):
        print("run_colab_self_fuzz: ERROR: --prefix must match [a-zA-Z0-9_-]{1,24}", file=sys.stderr)
        return 2

    total_iters = (
        args.iters
        if args.iters is not None
        else (args.shards * args.iters_per_shard if args.iters_per_shard is not None else args.shards * 40)
    )

    zedc_path = Path(args.zedc).expanduser().resolve()
    if not zedc_path.is_file() or not os.access(zedc_path, os.X_OK):
        print(f"run_colab_self_fuzz: ERROR: --zedc not found or not executable: {zedc_path}", file=sys.stderr)
        return 2

    libzed_dir = Path(args.libzed_dir).expanduser().resolve()
    for rel in ("src/fuzz_smt/zed_fuzz_cli.zed", "src/fuzz_smt/unified_corpus_runner.zed"):
        if not (libzed_dir / rel).is_file():
            print(f"run_colab_self_fuzz: ERROR: missing {libzed_dir / rel}", file=sys.stderr)
            return 2

    runner_script = repo_root / "scripts" / "run_bootstrapped_self_fuzz.sh"
    if not runner_script.is_file():
        print(f"run_colab_self_fuzz: ERROR: missing {runner_script}", file=sys.stderr)
        return 2

    try:
        shard_specs = compute_shards(
            shards=args.shards,
            seed=args.seed,
            total_iters=total_iters,
            jobs_per_shard=args.jobs_per_shard,
            budget_secs=args.budget_secs,
            wasm_target=args.wasm_target,
            all_shards_harnesses=args.all_shards_harnesses,
            skip_harnesses=args.skip_harnesses,
            skip_live_generators=args.skip_live_generators,
        )
    except ValueError as exc:
        print(f"run_colab_self_fuzz: ERROR: {exc}", file=sys.stderr)
        return 2

    payload_inventory = discover_payload_inventory(repo_root, libzed_dir)

    fleet_script = locate_fleet_script(args.fleet_dir)
    if fleet_script is None and not args.dry_run:
        print(
            "run_colab_self_fuzz: ERROR: fleet_resources.py not found (pass --fleet-dir or set FLEET_DIR)",
            file=sys.stderr,
        )
        return 2

    effective_fleet = fleet_script or Path("/home/luke/Work/gemini-fleet/fleet_resources.py")
    max_est_cu = round(len(shard_specs) * (args.budget_secs / 3600.0) * HIGH_MEM_CU_PER_HR, 4)

    # Probe live idle Colab profiles when fleet_resources.py is available.
    idle_profiles: list[dict[str, Any]] = []
    status_warning: str | None = None
    if fleet_script is not None:
        try:
            st = query_colab_status(fleet_script)
            idle_profiles = select_idle_profiles(st, args.max_hm_per_acct)
        except Exception as exc:
            status_warning = scrub_colab_output(str(exc))
            if not args.dry_run:
                print(f"run_colab_self_fuzz: ERROR: {status_warning}", file=sys.stderr)
                return 1

    if args.dry_run:
        # Validate remote script rendering & zero-PMU / zero-standby invariants on a synthetic payload.
        planned_execs: list[dict[str, Any]] = []
        avail_names = [p["profile"] for p in idle_profiles if p["free_hm_slots"] > 0]
        for spec in shard_specs:
            prof = avail_names[spec.shard % len(avail_names)] if avail_names else f"colab-profile-{spec.shard}"
            sess = f"{args.prefix}-s{spec.shard}"
            sample_script = build_remote_shard_script(spec, "<base64-payload-tar-xz>")
            assert_no_pmu({}, sample_script)
            argv_preview = build_colab_exec_argv(
                fleet_script=effective_fleet,
                profile=prof,
                session=sess,
                timeout_secs=spec.budget_secs + 30,
                script_path=Path(f"/tmp/zed_colab_shard_{spec.shard}.sh"),
            )
            planned_execs.append(
                {
                    **asdict(spec),
                    "target_profile": prof,
                    "session_preview": sess,
                    "auto_stop_zero_standby": "--keep" not in argv_preview,
                    "pmu_forbidden_verified": not bool(PMU_FORBIDDEN_RE.search(sample_script)),
                    "exec_cmd": argv_preview,
                }
            )

        plan: dict[str, Any] = {
            "mode": "dry_run",
            "zedc": str(zedc_path),
            "libzed_dir": str(libzed_dir),
            "fleet_script": str(effective_fleet),
            "fleet_script_found": fleet_script is not None,
            "out_dir": str(Path(args.out_dir).resolve()),
            "shards": len(shard_specs),
            "total_iters": total_iters,
            "seed": args.seed,
            "budget_secs": args.budget_secs,
            "max_hm_per_acct": args.max_hm_per_acct,
            "max_estimated_cu": max_est_cu,
            "zero_standby_enforced": True,
            "pmu_disabled_enforced": True,
            "payload_inventory": payload_inventory,
            "discovered_profiles": idle_profiles,
            "status_warning": status_warning,
            "reaper_cmd": [
                sys.executable,
                str(effective_fleet),
                "colab",
                "reaper-start",
                "--idle-secs",
                "60",
                "--interval",
                "15",
            ],
            "provision_cmd": [
                sys.executable,
                str(effective_fleet),
                "colab",
                "provision",
                "--count",
                str(len(shard_specs)),
                "--max-hm-per-acct",
                str(args.max_hm_per_acct),
                "--prefix",
                args.prefix,
            ],
            "shard_plan": planned_execs,
        }
        if args.json:
            print(json.dumps(plan, indent=2))
        else:
            print("DRY_RUN: Colab High-Mem bootstrapped self-fuzz plan")
            print(f"  zedc: {plan['zedc']}")
            print(f"  libzed_dir: {plan['libzed_dir']}")
            print(f"  fleet_script: {plan['fleet_script']} (found={plan['fleet_script_found']})")
            print(f"  shards: {plan['shards']} (total_iters={total_iters}, seed={args.seed}, budget_secs={args.budget_secs})")
            print(f"  max_estimated_cu: {max_est_cu} CU (High-Mem {HIGH_MEM_CU_PER_HR} CU/hr, ZERO standby)")
            print("  guards: zero_standby=1 (auto-stop, no --keep, 15s reaper) pmu_forbidden=1")
            print(
                f"  payload_inventory: self_fuzz={payload_inventory['self_fuzz_zed_files']} "
                f"self_fuzz_v2={payload_inventory['self_fuzz_v2_zed_files']} "
                f"ecs_4_pillars_gen={int(bool(payload_inventory['ecs_4_pillars_gen_wired']))} "
                f"live_generators={payload_inventory['live_generators']} "
                f"domain_harnesses={payload_inventory['domain_harnesses']} "
                f"libzed_fuzz_smt={payload_inventory['libzed_fuzz_smt_zed_files']}"
            )
            if status_warning:
                print(f"  status_note: {status_warning}")
            print(f"  discovered_profiles: {len(idle_profiles)}")
            for item in planned_execs:
                print(
                    f"    shard={item['shard']} profile={item['target_profile']} "
                    f"seed_start={item['seed_start']} iters={item['iters']} seed_end={item['seed_end']} "
                    f"jobs={item['jobs_per_shard']} auto_stop={item['auto_stop_zero_standby']}"
                )
        return 0

    # Live execution path: arm 15s zero-standby reaper, pack payload, provision VMs, fan out, reap!
    assert fleet_script is not None
    out_dir = Path(args.out_dir).expanduser().resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    # 1. Arm singleton 15s zero-standby reaper BEFORE provisioning any VM.
    subprocess.run(
        [
            sys.executable,
            str(fleet_script),
            "colab",
            "reaper-start",
            "--idle-secs",
            "60",
            "--interval",
            "15",
        ],
        env=fleet_subprocess_env(),
        check=False,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        timeout=25,
    )

    # 2. Pack minimal compressed payload once for all shards.
    payload_bytes = build_payload_tar_xz(
        repo_root=repo_root,
        zedc_path=zedc_path,
        libzed_dir=libzed_dir,
        pure_rt_archive=Path(args.pure_rt_archive).expanduser().resolve() if args.pure_rt_archive else None,
        pure_start_obj=Path(args.pure_start_obj).expanduser().resolve() if args.pure_start_obj else None,
        legacy_c_shim=bool(args.legacy_c_shim),
    )
    payload_b64 = base64.b64encode(payload_bytes).decode("ascii")

    # Snapshot any pre-existing sessions with this prefix so failed/interrupted provisioning
    # can immediately force-reap only newly created VMs (strict zero-standby billing).
    pre_existing_sessions: set[tuple[str, str]] = set()
    try:
        pre_st = query_colab_status(fleet_script)
        for entry in pre_st.get("profiles") or []:
            if not isinstance(entry, dict):
                continue
            pname = str(entry.get("profile") or "")
            for s in entry.get("sessions") or []:
                sname = str(s.get("session") if isinstance(s, dict) else s)
                if pname and sname.startswith(f"{args.prefix}-"):
                    pre_existing_sessions.add((pname, sname))
    except Exception:
        pass

    def reap_partial_provision(stdout_text: str = "") -> None:
        to_reap: set[tuple[str, str]] = set()
        if stdout_text:
            try:
                parsed = json.loads(stdout_text)
                for item in parsed.get("created") or []:
                    if isinstance(item, dict) and item.get("profile") and item.get("session"):
                        to_reap.add((str(item["profile"]), str(item["session"])))
            except Exception:
                pass
        try:
            cur_st = query_colab_status(fleet_script)
            for entry in cur_st.get("profiles") or []:
                if not isinstance(entry, dict):
                    continue
                pname = str(entry.get("profile") or "")
                for s in entry.get("sessions") or []:
                    sname = str(s.get("session") if isinstance(s, dict) else s)
                    if pname and sname.startswith(f"{args.prefix}-") and (pname, sname) not in pre_existing_sessions:
                        to_reap.add((pname, sname))
        except Exception:
            pass
        for prof, sess in sorted(to_reap):
            force_reap_session(fleet_script, prof, sess)

    # 3. Provision High-Mem VMs (`--high-mem` is the default of `fleet_resources.py colab provision`).
    try:
        prov = subprocess.run(
            [
                sys.executable,
                str(fleet_script),
                "colab",
                "provision",
                "--count",
                str(len(shard_specs)),
                "--max-hm-per-acct",
                str(args.max_hm_per_acct),
                "--prefix",
                args.prefix,
            ],
            env=fleet_subprocess_env(),
            capture_output=True,
            text=True,
            timeout=180,
        )
    except (subprocess.TimeoutExpired, KeyboardInterrupt, Exception) as exc:
        reap_partial_provision(getattr(exc, "stdout", "") or "")
        print(
            f"run_colab_self_fuzz: ERROR: colab provision aborted (all partial VMs reaped): "
            f"{scrub_colab_output(str(exc))}",
            file=sys.stderr,
        )
        return 1

    if prov.returncode != 0:
        reap_partial_provision(prov.stdout or "")
        print(
            f"run_colab_self_fuzz: ERROR: colab provision failed (rc={prov.returncode}): "
            f"{scrub_colab_output(prov.stderr or prov.stdout)}",
            file=sys.stderr,
        )
        return 1

    try:
        prov_data = json.loads(prov.stdout)
    except Exception as exc:
        reap_partial_provision(prov.stdout or "")
        print(
            f"run_colab_self_fuzz: ERROR: invalid JSON from colab provision (partial VMs reaped): {exc}",
            file=sys.stderr,
        )
        return 1

    created: list[dict[str, Any]] = [
        item
        for item in (prov_data.get("created") or [])
        if isinstance(item, dict) and item.get("profile") and item.get("session")
    ]
    if not created:
        reap_partial_provision(prov.stdout or "")
        print("run_colab_self_fuzz: ERROR: zero Colab High-Mem VMs were provisioned", file=sys.stderr)
        return 1

    # Track all created sessions so SIGINT/SIGTERM/exceptions ALWAYS reap every single VM.
    reap_lock = threading.Lock()
    active_sessions: list[tuple[str, str]] = [
        (str(item["profile"]), str(item["session"])) for item in created
    ]

    def reap_all_remaining() -> None:
        with reap_lock:
            targets = list(active_sessions)
            active_sessions.clear()
        for prof, sess in targets:
            force_reap_session(fleet_script, prof, sess)

    def _sig_handler(signum: int, _frame: Any) -> None:
        reap_all_remaining()
        raise SystemExit(128 + signum)

    old_int = signal.signal(signal.SIGINT, _sig_handler)
    old_term = signal.signal(signal.SIGTERM, _sig_handler)

    results: list[dict[str, Any]] = []
    try:
        # If fewer VMs were allocated than requested shards, re-partition deterministically across live VMs.
        if len(created) < len(shard_specs):
            shard_specs = compute_shards(
                shards=len(created),
                seed=args.seed,
                total_iters=total_iters,
                jobs_per_shard=args.jobs_per_shard,
                budget_secs=args.budget_secs,
                wasm_target=args.wasm_target,
                all_shards_harnesses=args.all_shards_harnesses,
                skip_harnesses=args.skip_harnesses,
                skip_live_generators=args.skip_live_generators,
            )

        with concurrent.futures.ThreadPoolExecutor(max_workers=len(shard_specs)) as pool:
            futs = []
            for spec, vm in zip(shard_specs, created):
                prof = str(vm["profile"])
                sess = str(vm["session"])
                futs.append(
                    pool.submit(
                        run_one_shard,
                        fleet_script=fleet_script,
                        profile=prof,
                        session=sess,
                        spec=spec,
                        payload_b64=payload_b64,
                        out_dir=out_dir,
                    )
                )
            for fut in concurrent.futures.as_completed(futs):
                results.append(fut.result())
    finally:
        reap_all_remaining()
        signal.signal(signal.SIGINT, old_int)
        signal.signal(signal.SIGTERM, old_term)

    results.sort(key=lambda r: r["shard"])
    failures = sum(1 for r in results if not r["ok"])
    total_cu = round(sum(float(r["est_cu"]) for r in results), 5)
    report = {
        "mode": "live",
        "zedc": str(zedc_path),
        "shards": len(results),
        "total_iters": total_iters,
        "seed": args.seed,
        "failures": failures,
        "total_estimated_cu": total_cu,
        "zero_standby_enforced": True,
        "pmu_disabled_enforced": True,
        "results": results,
    }
    (out_dir / "colab_report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"COLAB_SELF_FUZZ_{'PASS' if failures == 0 else 'FAIL'} "
            f"(shards={len(results)}, iters={total_iters}, failures={failures}, est_cu={total_cu})"
        )
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
