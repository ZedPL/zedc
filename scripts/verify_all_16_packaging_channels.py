#!/usr/bin/env python3
"""Pre-v0.9.1 static + dry-run validator across all 16 ZedPL distribution channels.

Verifies:
  1. All 4 standalone binaries (zedc, zedc-cross, zedi, zedsh) are packaged (zero zedc aliasing).
  2. All 12 canonical ZABI v1 plugins install into non-bin/lib libdirs
     (~/.local/lib/zed/backends/, /usr/lib/zed/backends/, /usr/lib64/zed/backends/,
      /usr/local/lib/zed/backends/, $out/lib/zed/backends/, etc.) with normalized path checks (P54).
  3. WASI release job passes static/workflow validation (P48).
  4. Zero `zedlang` branding regressions across packaging/, .github/workflows/, flake.nix, INSTALL.md.
  5. macOS Hardened Runtime JIT ad-hoc signing requires zero xcode-tools (verified via live dry-run).
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import http.server
import json
import os
import re
import shutil
import socketserver
import stat
import struct
import subprocess
import sys
import tarfile
import tempfile
import threading
import xml.etree.ElementTree as ET
import shlex
import zipfile
try:
    import yaml
except ImportError:
    yaml = None  # type: ignore[assignment]
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable

BINS_4 = ("zedc", "zedc-cross", "zedi", "zedsh")

CANONICAL_BE_STEMS = (
    "libzed_be_x64",
    "libzed_be_arm64",
    "libzed_be_riscv64",
    "libzed_be_wasm",
    "libzed_be_kintex7",
    "libzed_be_ptx",
    "libzed_be_spirv",
    "libzed_be_mcu",
)
CANONICAL_OS_STEMS = (
    "libzed_os_linux",
    "libzed_os_macos",
    "libzed_os_windows",
    "libzed_os_wasi",
)
CANONICAL_12_STEMS = CANONICAL_BE_STEMS + CANONICAL_OS_STEMS

REQUIRED_MACOS_ENTITLEMENTS = (
    "com.apple.security.cs.allow-jit",
    "com.apple.security.cs.allow-unsigned-executable-memory",
    "com.apple.security.cs.disable-library-validation",
)

FORBIDDEN_BIN_LIB_RE = re.compile(
    r"(?:^|[^A-Za-z0-9_])(?:usr/)?bin[\\/]lib(?:64)?(?:[\\/]|$)|%\{_bindir\}/lib|\$out/bin/lib",
    re.IGNORECASE,
)
BINDIR_ALIAS_RE = re.compile(
    r"(?:\$\{(?:BINDIR|BIN_DIR|out_bin|ZED_INSTALL_DIR)\}|\$(?:BINDIR|BIN_DIR|out_bin|ZED_INSTALL_DIR)|%\{_bindir\})",
    re.IGNORECASE,
)
INSTALL_CMD_RE = re.compile(r"(?:^|[;&|]\s*|\bthen\s+|\bdo\s+)(?:cp|install|mv|mkdir|ln)\b")
ZEDLANG_RE = re.compile(r"zedlang", re.IGNORECASE)


@dataclass
class CheckResult:
    name: str
    passed: bool
    details: list[str] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 60,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
        timeout=timeout,
    )


def strip_hash_comment_line(line: str) -> str:
    """Strip `# ...` comments outside single/double quotes (preserving `${#...}` and `$#`)."""
    in_single = False
    in_double = False
    escaped = False
    for idx, ch in enumerate(line):
        if escaped:
            escaped = False
            continue
        if ch == "\\" and not in_single:
            escaped = True
            continue
        if ch == "'" and not in_double:
            in_single = not in_single
            continue
        if ch == '"' and not in_single:
            in_double = not in_double
            continue
        if ch == "#" and not in_single and not in_double:
            prev = line[idx - 1] if idx > 0 else ""
            if prev == "$" or (idx >= 2 and line[idx - 2 : idx] == "${"):
                continue
            return line[:idx]
    return line


def strip_hash_comments(text: str) -> str:
    return "\n".join(strip_hash_comment_line(ln) for ln in text.splitlines())


def strip_nix_comments(text: str) -> str:
    """Strip Nix `# ...` line comments and `/* ... */` block comments outside strings."""
    out: list[str] = []
    i = 0
    n = len(text)
    in_dq = False
    in_indented = False
    two_sq = "'" * 2
    three_sq = "'" * 3
    while i < n:
        if in_dq:
            ch = text[i]
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_dq = False
            i += 1
            continue
        if in_indented:
            if text[i : i + 3] == three_sq or text[i : i + 3] == two_sq + "$":
                out.append(text[i : i + 3])
                i += 3
                continue
            if text[i : i + 2] == two_sq:
                out.append(two_sq)
                in_indented = False
                i += 2
                continue
            out.append(text[i])
            i += 1
            continue
        if text[i] == '"':
            in_dq = True
            out.append('"')
            i += 1
            continue
        if text[i : i + 2] == two_sq:
            in_indented = True
            out.append(two_sq)
            i += 2
            continue
        if text[i : i + 2] == "/*":
            end = text.find("*/", i + 2)
            if end == -1:
                break
            out.append("\n" * text[i : end + 2].count("\n"))
            i = end + 2
            continue
        if text[i] == "#":
            nl = text.find("\n", i)
            if nl == -1:
                break
            i = nl
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def load_yaml_dict(path: Path, label: str, errors: list[str]) -> dict | None:
    if yaml is None:
        errors.append(f"{label}: PyYAML is required for structured YAML validation")
        return None
    try:
        doc = yaml.safe_load(read_text(path))
    except Exception as exc:  # noqa: BLE001
        errors.append(f"{label}: invalid YAML: {exc}")
        return None
    if not isinstance(doc, dict):
        errors.append(f"{label}: YAML document is empty or not a mapping (possibly commented out)")
        return None
    return doc


def is_disabled_if(cond: object) -> bool:
    if cond is None:
        return False
    if isinstance(cond, bool):
        return not cond
    s = str(cond).strip()
    if s.startswith("${{") and s.endswith("}}"):
        s = s[3:-2].strip()
    low = s.lower()
    if low in ("false", "0", "no"):
        return True
    if re.search(r"(?:^|&&)\s*false\b|\bfalse\s*&&", low):
        return True
    return False


def get_active_workflow_job(doc: dict, job_id: str, label: str, errors: list[str]) -> dict | None:
    jobs = doc.get("jobs")
    if not isinstance(jobs, dict):
        errors.append(f"{label}: missing top-level 'jobs' mapping")
        return None
    job = jobs.get(job_id)
    if not isinstance(job, dict):
        errors.append(f"{label}: missing required job {job_id!r}")
        return None
    if is_disabled_if(job.get("if")):
        errors.append(f"{label}: job {job_id!r} is disabled via if: {job.get('if')!r}")
        return None
    return job


def collect_active_step_runs(steps: object) -> str:
    if not isinstance(steps, list):
        return ""
    chunks: list[str] = []
    for step in steps:
        if not isinstance(step, dict) or is_disabled_if(step.get("if")):
            continue
        run_val = step.get("run")
        if isinstance(run_val, str):
            chunks.append(strip_hash_comments(run_val))
    return "\n".join(chunks)


def assert_wasm_validate_unbypassed(
    shell_text: str,
    required_targets: list[str],
    label: str,
    errors: list[str],
) -> None:
    """Verify `wasm-validate` runs on every target without `true || wasm-validate` or `|| true` bypasses."""
    valid_lines: list[str] = []
    for raw_line in strip_hash_comments(shell_text).splitlines():
        line = raw_line.strip()
        if not line or "wasm-validate" not in line:
            continue
        if re.search(r"\|\|\s*wasm-validate\b", line):
            errors.append(f"{label}: bypassed wasm-validate (preceded by '||'): {line}")
            continue
        if re.search(r"\bwasm-validate\b[^;\n]*\|\|\s*(?:true|:)\b", line):
            errors.append(f"{label}: bypassed wasm-validate (followed by '|| true'): {line}")
            continue
        valid_lines.append(line)
    joined = "\n".join(valid_lines)
    if not valid_lines:
        errors.append(f"{label}: missing active unbypassed 'wasm-validate' invocation")
        return
    for tgt in required_targets:
        if tgt not in joined:
            errors.append(f"{label}: missing unbypassed wasm-validate for {tgt!r}")


def assert_contains_all(text: str, needles: tuple[str, ...] | list[str], label: str, errors: list[str]) -> None:
    for needle in needles:
        if needle not in text:
            errors.append(f"{label}: missing expected token {needle!r}")


def normalize_posix_path(raw: str) -> str:
    """Mirror P54 POSIX normalization (collapse slashes, resolve `/./`, strip trailing slashes)."""
    s = raw.replace("\\", "/")
    collapsed = re.sub(r"/+", "/", s)
    while "/./" in collapsed:
        collapsed = collapsed.replace("/./", "/")
    if collapsed.endswith("/."):
        collapsed = collapsed[:-2] or "/"
    while collapsed != "/" and collapsed.endswith("/"):
        collapsed = collapsed[:-1]
    return collapsed or "/"


def is_forbidden_bin_lib_path(raw: str) -> bool:
    """Return True if a POSIX, Windows, or variable-prefixed path resolves into bin/lib or bin/lib64."""
    expanded = BINDIR_ALIAS_RE.sub("bin", raw)
    norm = normalize_posix_path(expanded).lower()
    parts = [p for p in norm.split("/") if p]
    for i in range(len(parts) - 1):
        if parts[i] == "bin" and parts[i + 1] in ("lib", "lib64"):
            return True
    return False


def assert_no_forbidden_bin_lib_install(text: str, label: str, errors: list[str]) -> None:
    """Ensure a manifest/template does not install into a forbidden bin/lib path.

    Drops comments BEFORE scanning, normalizes paths (collapsing `//`, `/./`, and `${BINDIR}`),
    and only skips explicit negative-guard statements (never install/copy commands).
    """
    guard_markers = (
        "test ! -e",
        "! -e ",
        "Test-Path",
        "-match ",
        "grep -Eq",
        "grep -Fq",
        "existsSync",
        ".Contains(",
        "*/bin/lib",
        'echo "ERROR:',
        "echo 'ERROR:",
        'printf "ERROR:',
        "printf 'ERROR:",
        "die ",
        "throw ",
    )
    for lineno, raw_line in enumerate(text.splitlines(), 1):
        code_line = strip_hash_comment_line(raw_line)
        if code_line.lstrip().startswith("//"):
            continue
        stripped = code_line.strip()
        if not stripped:
            continue
        is_install_cmd = bool(INSTALL_CMD_RE.search(stripped))
        if not is_install_cmd and any(m in stripped for m in guard_markers):
            continue
        norm_line = normalize_posix_path(BINDIR_ALIAS_RE.sub("bin", stripped))
        hit = bool(FORBIDDEN_BIN_LIB_RE.search(norm_line))
        if not hit:
            for tok in re.split(r"""[\s"'=;,()<>]+""", stripped):
                if tok and ("/" in tok or "\\" in tok) and is_forbidden_bin_lib_path(tok):
                    hit = True
                    break
        if hit:
            errors.append(f"{label}:{lineno}: forbidden bin/lib path reference: {stripped}")


def detect_host_target() -> tuple[str, str]:
    """Return (target_slug, dylib_ext) matching packaging/install.sh."""
    sysname = os.uname().sysname
    machine = os.uname().machine
    os_tag = {"Linux": "linux", "Darwin": "macos"}.get(sysname)
    if not os_tag:
        raise RuntimeError(f"unsupported host OS for dry-run: {sysname}")
    arch_tag = {
        "x86_64": "x86_64",
        "amd64": "x86_64",
        "aarch64": "aarch64",
        "arm64": "aarch64",
    }.get(machine)
    if not arch_tag:
        raise RuntimeError(f"unsupported host arch for dry-run: {machine}")
    dylib_ext = ".dylib" if os_tag == "macos" else ".so"
    return f"{arch_tag}-{os_tag}", dylib_ext


def build_synthetic_tarball(
    out_dir: Path,
    version: str,
    target: str,
    dylib_ext: str,
    *,
    poison_bin_lib: bool = False,
) -> tuple[Path, str]:
    """Create a synthetic zedpl-v<version>-<target>.tar.xz + SHA-256 hex digest."""
    top_name = f"zedpl-v{version}-{target}"
    stage = out_dir / f"_stage_{top_name}{'_poison' if poison_bin_lib else ''}"
    bin_dir = stage / top_name / "bin"
    rt_dir = stage / top_name / "lib" / "zed" / "rt"
    be_dir = stage / top_name / "lib" / "zed" / "backends"
    for d in (bin_dir, rt_dir, be_dir):
        d.mkdir(parents=True, exist_ok=True)

    for tool in BINS_4:
        p = bin_dir / tool
        p.write_text(
            f"#!/bin/sh\nif [ \"${{1:-}}\" = \"--version\" ]; then echo \"{tool} v{version}\"; exit 0; fi\nexit 0\n",
            encoding="utf-8",
        )
        p.chmod(0o755)

    (rt_dir / "libzed_rt_pure.a").write_bytes(b"!<arch>\n" + b"\x00" * 56)
    (rt_dir / "zed_start.o").write_bytes(b"\x7fELF" + b"\x00" * 60)
    (stage / top_name / "LICENSE").write_text("MIT\n", encoding="utf-8")

    for stem in CANONICAL_12_STEMS:
        be = be_dir / f"{stem}{dylib_ext}"
        be.write_bytes(b"\x7fELF" + stem.encode("utf-8"))
        be.chmod(0o755)

    if poison_bin_lib:
        bad = bin_dir / "lib" / "zed" / "backends"
        bad.mkdir(parents=True, exist_ok=True)
        (bad / f"libzed_be_x64{dylib_ext}").write_bytes(b"POISON")

    archive_name = f"{top_name}.tar.xz"
    archive_path = out_dir / archive_name
    with tarfile.open(archive_path, "w:xz") as tf:
        tf.add(stage / top_name, arcname=top_name)

    digest = hashlib.sha256(archive_path.read_bytes()).hexdigest()
    return archive_path, digest


class _QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: object) -> None:  # noqa: A002
        pass


def start_mock_http_server(root: Path) -> tuple[socketserver.TCPServer, str, threading.Thread]:
    handler = functools.partial(_QuietHandler, directory=str(root))
    socketserver.TCPServer.allow_reuse_address = True
    httpd = socketserver.TCPServer(("127.0.0.1", 0), handler)
    port = httpd.server_address[1]
    thread = threading.Thread(target=httpd.serve_forever, daemon=True)
    thread.start()
    return httpd, f"http://127.0.0.1:{port}", thread


def build_minimal_macho64(path: Path) -> None:
    """Create a minimal valid 64-bit little-endian Mach-O binary with __TEXT and __LINKEDIT."""
    page_size = 4096
    # Header (32B) + LC_SEGMENT_64 __TEXT (72 + 80 = 152B) + LC_SEGMENT_64 __LINKEDIT (72B) = 256B
    # Leave plenty of zero padding before __text section at offset 0x1000 so LC_CODE_SIGNATURE fits.
    text_sect_off = page_size
    text_filesize = page_size * 2
    le_fileoff = text_filesize
    le_filesize = 64

    buf = bytearray(le_fileoff + le_filesize)
    sizeofcmds = (72 + 80) + 72
    # mach_header_64: magic, cputype(ARM64), cpusubtype, filetype(MH_EXECUTE), ncmds, sizeofcmds, flags, reserved
    struct.pack_into("<IIIIIIII", buf, 0, 0xFEEDFACF, 0x0100000C, 0, 2, 2, sizeofcmds, 0, 0)

    # LC_SEGMENT_64 __TEXT (cmd=0x19, cmdsize=152)
    off = 32
    struct.pack_into("<II", buf, off, 0x19, 152)
    buf[off + 8 : off + 14] = b"__TEXT"
    struct.pack_into("<QQQQIIII", buf, off + 24, 0x100000000, text_filesize, 0, text_filesize, 5, 5, 1, 0)

    # section_64 __text inside __TEXT
    soff = off + 72
    buf[soff : soff + 6] = b"__text"
    buf[soff + 16 : soff + 22] = b"__TEXT"
    struct.pack_into("<QQIIIIIIII", buf, soff + 32, 0x100001000, 16, text_sect_off, 2, 0, 0, 0, 0, 0, 0)
    buf[text_sect_off : text_sect_off + 4] = b"\xc0\x03\x5f\xd6"  # ARM64 ret

    # LC_SEGMENT_64 __LINKEDIT (cmd=0x19, cmdsize=72)
    off += 152
    struct.pack_into("<II", buf, off, 0x19, 72)
    buf[off + 8 : off + 18] = b"__LINKEDIT"
    struct.pack_into("<QQQQIIII", buf, off + 24, 0x100002000, 16384, le_fileoff, le_filesize, 1, 1, 0, 0)

    path.write_bytes(buf)
    path.chmod(0o755)


def verify_macho64_hardened_jit_signature(path: Path) -> tuple[bool, list[str]]:
    """Parse LC_CODE_SIGNATURE and verify Hardened Runtime JIT ad-hoc signature + SHA-256 hashes."""
    errors: list[str] = []
    raw = path.read_bytes()
    if len(raw) < 32 or struct.unpack_from("<I", raw, 0)[0] != 0xFEEDFACF:
        return False, ["not a 64-bit little-endian Mach-O binary"]

    ncmds, sizeofcmds = struct.unpack_from("<II", raw, 16)
    end_cmds = 32 + sizeofcmds
    cs_off = None
    cs_size = None
    off = 32
    for _ in range(ncmds):
        if off + 8 > end_cmds:
            break
        cmd, csz = struct.unpack_from("<II", raw, off)
        if cmd == 0x1D and csz >= 16:
            cs_off, cs_size = struct.unpack_from("<II", raw, off + 8)
            break
        off += csz

    if cs_off is None or cs_size is None or cs_off + cs_size > len(raw):
        return False, ["missing or out-of-bounds LC_CODE_SIGNATURE"]

    sb = raw[cs_off : cs_off + cs_size]
    sb_magic, sb_len, sb_count = struct.unpack_from(">III", sb, 0)
    if sb_magic != 0xFADE0CC0:
        errors.append(f"bad SuperBlob magic: 0x{sb_magic:08x}")
    if sb_count < 2:
        errors.append(f"expected >=2 SuperBlob entries (CodeDirectory + Entitlements), got {sb_count}")
        return False, errors

    blobs: dict[int, int] = {}
    for i in range(sb_count):
        btype, boff = struct.unpack_from(">II", sb, 12 + i * 8)
        blobs[btype] = boff

    if 0 not in blobs or 5 not in blobs:
        return False, [f"SuperBlob missing CodeDirectory(0) or Entitlements(5): {list(blobs)}"]

    cd_off = blobs[0]
    (
        cd_magic,
        _cd_len,
        _cd_ver,
        cd_flags,
        hash_off,
        _ident_off,
        n_special,
        n_code,
        code_limit,
        hash_size,
        hash_type,
        _platform,
        page_shift,
        _s2,
        _scatter,
        _team,
        _s3,
        _cd_limit64,
        _exec_base,
        _exec_limit,
        execseg_flags,
    ) = struct.unpack_from(">IIIIIIIIIBBBBIIIIQQQQ", sb, cd_off)

    if cd_magic != 0xFADE0C02:
        errors.append(f"bad CodeDirectory magic: 0x{cd_magic:08x}")
    if (cd_flags & 0x00010002) != 0x00010002:
        errors.append(f"CodeDirectory flags missing CS_ADHOC|CS_RUNTIME: 0x{cd_flags:08x}")
    if (execseg_flags & 0x0051) != 0x0051:
        errors.append(f"execseg_flags missing MAIN_BINARY|JIT|ALLOW_UNSIGNED: 0x{execseg_flags:04x}")
    if hash_size != 32 or hash_type != 2 or page_shift != 12:
        errors.append(f"unexpected hash params: size={hash_size}, type={hash_type}, shift={page_shift}")
    if code_limit != cs_off:
        errors.append(f"code_limit ({code_limit}) != LC_CODE_SIGNATURE dataoff ({cs_off})")

    ent_off = blobs[5]
    ent_magic, ent_len = struct.unpack_from(">II", sb, ent_off)
    if ent_magic != 0xFADE7171:
        errors.append(f"bad Entitlements blob magic: 0x{ent_magic:08x}")
    ent_blob = sb[ent_off : ent_off + ent_len]
    ent_xml = ent_blob[8:].decode("utf-8", errors="replace")
    for key in REQUIRED_MACOS_ENTITLEMENTS:
        if f"<key>{key}</key>" not in ent_xml:
            errors.append(f"embedded entitlements XML missing {key}")

    # Verify special slot -5 (entitlements SHA-256)
    if n_special >= 5:
        slot5_off = cd_off + hash_off - 5 * 32
        got_ent_hash = sb[slot5_off : slot5_off + 32]
        want_ent_hash = hashlib.sha256(ent_blob).digest()
        if got_ent_hash != want_ent_hash:
            errors.append("CodeDirectory special slot -5 SHA-256 mismatch for entitlements blob")
    else:
        errors.append(f"nSpecialSlots too small for entitlements hash: {n_special}")

    # Verify every 4096-byte code page SHA-256
    page_size = 1 << page_shift
    for p in range(n_code):
        start = p * page_size
        chunk = raw[start : min(start + page_size, code_limit)]
        want = hashlib.sha256(chunk).digest()
        got = sb[cd_off + hash_off + p * 32 : cd_off + hash_off + (p + 1) * 32]
        if got != want:
            errors.append(f"code page {p} SHA-256 mismatch")
            break

    return len(errors) == 0, errors


def render_manifests_to_temp(repo_root: Path, version: str, tmp_dir: Path) -> tuple[Path, list[str]]:
    """Run packaging/render_channel_manifests.mjs into tmp_dir/rendered."""
    errors: list[str] = []
    sums_path = tmp_dir / "SHA256SUMS.txt"
    fake_hash = "a" * 64
    files = [
        f"zedpl-v{version}-x86_64-linux.tar.xz",
        f"zedpl-v{version}-aarch64-linux.tar.xz",
        f"zedpl-v{version}-x86_64-macos.tar.xz",
        f"zedpl-v{version}-aarch64-macos.tar.xz",
        f"zedpl-v{version}-x86_64-windows.zip",
        f"zedpl-v{version}-aarch64-windows.zip",
    ]
    sums_path.write_text("".join(f"{fake_hash}  {f}\n" for f in files), encoding="utf-8")
    out_dir = tmp_dir / "rendered"
    proc = run_cmd(
        ["node", "packaging/render_channel_manifests.mjs", version, str(sums_path), str(out_dir)],
        cwd=repo_root,
    )
    if proc.returncode != 0:
        errors.append(f"render_channel_manifests.mjs failed (rc={proc.returncode}): {proc.stderr.strip()}")
    return out_dir, errors


def check_ch01_github_release_deb_rpm(repo_root: Path, tmp_dir: Path) -> CheckResult:
    errors: list[str] = []
    details: list[str] = []
    nfpm_path = repo_root / "packaging/nfpm.yaml"
    nfpm = read_text(nfpm_path)
    nfpm_doc = load_yaml_dict(nfpm_path, "packaging/nfpm.yaml", errors)
    if nfpm_doc is not None:
        contents = nfpm_doc.get("contents")
        if not isinstance(contents, list):
            errors.append("packaging/nfpm.yaml: missing 'contents' list")
        else:
            dst_set = {str(c.get("dst", "")) for c in contents if isinstance(c, dict)}
            for tool in BINS_4:
                if f"/usr/bin/{tool}" not in dst_set:
                    errors.append(f"packaging/nfpm.yaml: missing contents dst '/usr/bin/{tool}'")
            for req_dst in ("/usr/lib/zed/rt/libzed_rt_pure.a", "/usr/lib/zed/rt/zed_start.o"):
                if req_dst not in dst_set:
                    errors.append(f"packaging/nfpm.yaml: missing contents dst {req_dst!r}")
            has_deb_be = any(
                isinstance(c, dict) and c.get("dst") == "/usr/lib/zed/backends/" and c.get("packager") == "deb"
                for c in contents
            )
            has_rpm_be = any(
                isinstance(c, dict) and c.get("dst") == "/usr/lib64/zed/backends/" and c.get("packager") == "rpm"
                for c in contents
            )
            if not has_deb_be:
                errors.append("packaging/nfpm.yaml: missing deb /usr/lib/zed/backends/ entry")
            if not has_rpm_be:
                errors.append("packaging/nfpm.yaml: missing rpm /usr/lib64/zed/backends/ entry")
    assert_no_forbidden_bin_lib_install(nfpm, "packaging/nfpm.yaml", errors)

    rel_doc = load_yaml_dict(repo_root / ".github/workflows/release.yml", "release.yml", errors)
    if rel_doc is not None:
        pub_job = get_active_workflow_job(rel_doc, "publish_github_release", "release.yml", errors)
        if pub_job is not None:
            steps = pub_job.get("steps") or []
            active_runs = collect_active_step_runs(steps)
            active_uses = "\n".join(
                str(s.get("uses", "")) for s in steps if isinstance(s, dict) and not is_disabled_if(s.get("if"))
            )
            if "SHA256SUMS.txt" not in active_runs:
                errors.append("release.yml:publish_github_release missing SHA256SUMS.txt in active steps")
            if "attest-build-provenance" not in active_uses:
                errors.append("release.yml:publish_github_release missing attest-build-provenance step")

    # Dry-run postinstall.sh + preremove.sh
    for script_rel in ("packaging/scripts/postinstall.sh", "packaging/scripts/preremove.sh"):
        p = run_cmd(["sh", "-n", str(repo_root / script_rel)])
        if p.returncode != 0:
            errors.append(f"sh -n failed for {script_rel}: {p.stderr.strip()}")

    shells_file = tmp_dir / "etc_shells"
    shells_file.write_text("/bin/sh\n/bin/bash", encoding="utf-8")  # intentionally missing trailing newline
    env = dict(os.environ, ZED_SHELLS_FILE=str(shells_file))
    p_post = run_cmd(["sh", str(repo_root / "packaging/scripts/postinstall.sh")], env=env)
    if p_post.returncode != 0:
        errors.append(f"postinstall.sh dry-run failed: {p_post.stderr.strip()}")
    elif "/usr/bin/zedsh\n" not in shells_file.read_text(encoding="utf-8"):
        errors.append("postinstall.sh dry-run did not append /usr/bin/zedsh")

    p_pre = run_cmd(["sh", str(repo_root / "packaging/scripts/preremove.sh"), "remove"], env=env)
    if p_pre.returncode != 0:
        errors.append(f"preremove.sh dry-run failed: {p_pre.stderr.strip()}")
    elif "/usr/bin/zedsh" in shells_file.read_text(encoding="utf-8"):
        errors.append("preremove.sh dry-run did not remove /usr/bin/zedsh")

    details.append("nfpm.yaml packages 4 bins + .deb(/usr/lib/zed/backends) + .rpm(/usr/lib64/zed/backends); postinstall/preremove dry-run passed")
    return CheckResult("ch01_github_release_deb_rpm", not errors, details, errors)


def _parse_dockerfile_instructions(text: str) -> list[tuple[str, str]]:
    """Parse non-comment Dockerfile instructions with backslash continuations joined."""
    instructions: list[tuple[str, str]] = []
    buf = ""
    for raw_line in text.splitlines():
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        if stripped.endswith("\\"):
            buf += stripped[:-1] + " "
            continue
        full = (buf + stripped).strip()
        buf = ""
        parts = full.split(None, 1)
        if parts:
            instructions.append((parts[0].upper(), parts[1].strip() if len(parts) > 1 else ""))
    if buf.strip():
        parts = buf.strip().split(None, 1)
        if parts:
            instructions.append((parts[0].upper(), parts[1].strip() if len(parts) > 1 else ""))
    return instructions


def _parse_copy_src_dst(args: str) -> tuple[list[str], str] | None:
    raw = args.strip()
    if raw.startswith("["):
        try:
            arr = json.loads(raw)
        except json.JSONDecodeError:
            return None
        if isinstance(arr, list) and len(arr) >= 2:
            return [str(x) for x in arr[:-1]], str(arr[-1])
        return None
    try:
        toks = shlex.split(raw)
    except ValueError:
        toks = raw.split()
    non_flags = [t for t in toks if not t.startswith("--")]
    if len(non_flags) < 2:
        return None
    return non_flags[:-1], non_flags[-1]


def check_ch02_oci_docker(repo_root: Path) -> CheckResult:
    errors: list[str] = []
    dockerfile = read_text(repo_root / "packaging/Dockerfile")
    instructions = _parse_dockerfile_instructions(dockerfile)

    copied_files: dict[str, str] = {}
    copied_dirs: list[tuple[str, str]] = []
    run_scripts: list[str] = []
    entrypoint_bins: list[str] = []

    for op, rest in instructions:
        if op == "COPY":
            parsed = _parse_copy_src_dst(rest)
            if not parsed:
                errors.append(f"packaging/Dockerfile: unparseable COPY instruction: {rest}")
                continue
            srcs, dst = parsed
            norm_dst = normalize_posix_path(dst)
            for s in srcs:
                norm_s = normalize_posix_path(s)
                if dst.endswith("/") or norm_s.endswith("/lib/zed") or norm_dst == "/usr/local/lib/zed":
                    copied_dirs.append((norm_s, norm_dst))
                else:
                    copied_files[norm_dst] = norm_s
        elif op == "RUN":
            run_scripts.append(strip_hash_comments(rest))
        elif op == "ENTRYPOINT":
            if rest.startswith("["):
                try:
                    ep = json.loads(rest)
                except json.JSONDecodeError:
                    errors.append(f"packaging/Dockerfile: invalid ENTRYPOINT JSON: {rest}")
                    ep = []
                if isinstance(ep, list) and ep:
                    entrypoint_bins.append(normalize_posix_path(str(ep[0])))
            elif rest:
                entrypoint_bins.append(normalize_posix_path(rest.split()[0]))

    for tool in BINS_4:
        dst = f"/usr/local/bin/{tool}"
        if dst not in copied_files:
            errors.append(f"packaging/Dockerfile: missing COPY for {dst}")
        else:
            src_base = copied_files[dst].rsplit("/", 1)[-1]
            if src_base != tool:
                errors.append(
                    f"packaging/Dockerfile: {dst} copied from {copied_files[dst]!r} (expected {tool!r}; aliasing forbidden)"
                )

    has_lib_zed_copy = any(
        d == "/usr/local/lib/zed" and (s.endswith("/lib/zed") or s == "lib/zed")
        for s, d in copied_dirs
    )
    if not has_lib_zed_copy:
        errors.append("packaging/Dockerfile: missing COPY of lib/zed/ (pure-Zed rt and plugins) into /usr/local/lib/zed/")

    for d, s in copied_files.items():
        if s.endswith(".c") or d.endswith(".c"):
            errors.append(f"packaging/Dockerfile: forbidden legacy C source COPY: {s} -> {d}")

    if not entrypoint_bins:
        errors.append("packaging/Dockerfile: missing ENTRYPOINT")
    else:
        ep_bin = entrypoint_bins[-1]
        if ep_bin not in copied_files:
            errors.append(f"packaging/Dockerfile: ENTRYPOINT {ep_bin!r} does not match any COPY destination")

    all_runs = "\n".join(run_scripts)
    assert_contains_all(
        all_runs,
        [
            "/usr/local/lib/zed/rt/libzed_rt_pure.a",
            "/usr/local/lib/zed/rt/zed_start.o",
            "/usr/local/lib/zed/backends",
            *CANONICAL_12_STEMS,
        ],
        "packaging/Dockerfile:RUN",
        errors,
    )
    for alias_target in ("zedc-cross", "zedi", "zedsh"):
        if re.search(rf"\b(?:cp|ln)\b[^\n;&|]*/zedc\b[^\n;&|]*/{alias_target}\b", all_runs):
            errors.append(f"packaging/Dockerfile: RUN aliases zedc to {alias_target}")

    assert_no_forbidden_bin_lib_install(strip_hash_comments(dockerfile), "packaging/Dockerfile", errors)
    return CheckResult(
        "ch02_oci_docker",
        not errors,
        ["Dockerfile COPY/ENTRYPOINT/RUN structurally verified: 4 standalone bins + pure-Zed rt + 12 plugins in canonical paths"],
        errors,
    )


def check_ch03_homebrew(rendered_dir: Path) -> CheckResult:
    errors: list[str] = []
    rb = read_text(rendered_dir / "homebrew/Formula/zedpl.rb")
    for tool in BINS_4:
        assert_contains_all(rb, [f'bin.install "bin/{tool}"'], "homebrew/Formula/zedpl.rb", errors)
    assert_contains_all(rb, ['(lib/"zed/backends").install', *CANONICAL_12_STEMS], "homebrew/Formula/zedpl.rb", errors)
    assert_no_forbidden_bin_lib_install(rb, "homebrew/Formula/zedpl.rb", errors)
    return CheckResult(
        "ch03_homebrew",
        not errors,
        ["Rendered Homebrew formula installs 4 standalone bins + 12 canonical plugins in lib/zed/backends"],
        errors,
    )


def check_ch04_scoop(rendered_dir: Path) -> CheckResult:
    errors: list[str] = []
    scoop_raw = read_text(rendered_dir / "scoop/bucket/zedpl.json")
    try:
        data = json.loads(scoop_raw)
    except json.JSONDecodeError as exc:
        return CheckResult("ch04_scoop", False, [], [f"invalid Scoop JSON: {exc}"])
    bins = data.get("bin", [])
    for tool in BINS_4:
        if f"bin\\{tool}.exe" not in bins:
            errors.append(f"Scoop manifest missing bin\\{tool}.exe")
    if "lib\\zed\\backends" not in data.get("notes", ""):
        errors.append("Scoop manifest notes missing lib\\zed\\backends")
    for arch in ("64bit", "arm64"):
        if arch not in data.get("architecture", {}):
            errors.append(f"Scoop manifest missing architecture.{arch}")
    assert_no_forbidden_bin_lib_install(scoop_raw, "scoop/bucket/zedpl.json", errors)
    return CheckResult(
        "ch04_scoop",
        not errors,
        ["Rendered Scoop JSON exposes all 4 .exe bins and preserves $dir\\lib\\zed\\backends"],
        errors,
    )


def check_ch05_universal_installers(repo_root: Path, tmp_dir: Path, version: str) -> CheckResult:
    errors: list[str] = []
    details: list[str] = []
    install_sh = repo_root / "packaging/install.sh"
    install_ps1 = repo_root / "packaging/install.ps1"

    sh_txt = read_text(install_sh)
    ps1_txt = read_text(install_ps1)

    p_syn = run_cmd(["sh", "-n", str(install_sh)])
    if p_syn.returncode != 0:
        errors.append(f"sh -n packaging/install.sh failed: {p_syn.stderr.strip()}")

    assert_contains_all(
        sh_txt,
        [
            "zedc",
            "zedc-cross",
            "zedi",
            "zedsh",
            "lib/zed/rt/libzed_rt_pure.a",
            "lib/zed/rt/zed_start.o",
            "lib/zed/backends",
            "tr -s '/'",
            "bin/lib64",
        ],
        "packaging/install.sh",
        errors,
    )
    assert_contains_all(
        ps1_txt,
        [
            "zedc.exe",
            "zedc-cross.exe",
            "zedi.exe",
            "zedsh.exe",
            r"lib\zed\rt\libzed_rt_pure.a",
            r"lib\zed\rt\zed_start.o",
            r"lib\zed\backends",
            "\\bin\\lib\\",
            "\\bin\\lib64\\",
        ],
        "packaging/install.ps1",
        errors,
    )
    assert_no_forbidden_bin_lib_install(sh_txt, "packaging/install.sh", errors)
    assert_no_forbidden_bin_lib_install(ps1_txt, "packaging/install.ps1", errors)

    # Live dry-run against mock HTTP server
    target, dylib_ext = detect_host_target()
    http_root = tmp_dir / "mock_http_install"
    http_root.mkdir(parents=True, exist_ok=True)
    archive_path, digest = build_synthetic_tarball(http_root, version, target, dylib_ext)
    (http_root / "SHA256SUMS.txt").write_text(f"{digest}  {archive_path.name}\n", encoding="utf-8")
    shutil.copy2(install_sh, http_root / "install.sh")

    poison_root = tmp_dir / "mock_http_poison"
    poison_root.mkdir(parents=True, exist_ok=True)
    p_arch, p_dig = build_synthetic_tarball(poison_root, version, target, dylib_ext, poison_bin_lib=True)
    (poison_root / "SHA256SUMS.txt").write_text(f"{p_dig}  {p_arch.name}\n", encoding="utf-8")

    httpd, base_url, _ = start_mock_http_server(http_root)
    httpd_p, poison_url, _ = start_mock_http_server(poison_root)
    try:
        # (a) Default HOME install
        home_a = tmp_dir / "home_default"
        home_a.mkdir()
        env_a = dict(
            os.environ,
            HOME=str(home_a),
            ZED_VERSION=f"v{version}",
            ZED_DOWNLOAD_BASE_URL=base_url,
            ZED_REQUIRE_CROSS="1",
            ZED_REQUIRE_BACKENDS="1",
            ZED_REQUIRE_PURE_RT="1",
        )
        env_a.pop("ZED_INSTALL_DIR", None)
        env_a.pop("ZED_LIB_DIR", None)
        r_a = run_cmd(["sh", str(install_sh)], env=env_a)
        if r_a.returncode != 0:
            errors.append(f"install.sh default HOME dry-run failed: {r_a.stderr.strip()}")
        else:
            for tool in BINS_4:
                if not (home_a / ".local/bin" / tool).is_file():
                    errors.append(f"install.sh default HOME missing .local/bin/{tool}")
            for rt_file in ("libzed_rt_pure.a", "zed_start.o"):
                if not (home_a / ".local/lib/zed/rt" / rt_file).is_file():
                    errors.append(f"install.sh default HOME missing .local/lib/zed/rt/{rt_file}")
            for stem in CANONICAL_12_STEMS:
                if not (home_a / ".local/lib/zed/backends" / f"{stem}{dylib_ext}").is_file():
                    errors.append(f"install.sh default HOME missing .local/lib/zed/backends/{stem}{dylib_ext}")
            if (home_a / ".local/bin/lib").exists():
                errors.append("install.sh default HOME created forbidden .local/bin/lib")

        # (b) Trailing-slash P54 normalization: custom/bin/// -> custom/lib/zed/backends
        home_b = tmp_dir / "home_slash"
        home_b.mkdir()
        env_b = dict(env_a, HOME=str(home_b), ZED_INSTALL_DIR=f"{home_b}/custom/bin///")
        r_b = run_cmd(["sh", str(install_sh)], env=env_b)
        if r_b.returncode != 0:
            errors.append(f"install.sh trailing-slash dry-run failed: {r_b.stderr.strip()}")
        else:
            if not (home_b / "custom/lib/zed/backends" / f"libzed_be_x64{dylib_ext}").is_file():
                errors.append("install.sh trailing-slash did not resolve to custom/lib/zed/backends")
            if (home_b / "custom/bin/lib").exists():
                errors.append("install.sh trailing-slash created forbidden custom/bin/lib")

        # (c) Negative P54: ZED_LIB_DIR with repeated slashes bin///lib
        home_c = tmp_dir / "home_neg_binlib"
        home_c.mkdir()
        env_c = dict(env_a, HOME=str(home_c), ZED_LIB_DIR=f"{home_c}/prefix/bin///lib/zed/backends")
        r_c = run_cmd(["sh", str(install_sh)], env=env_c)
        if r_c.returncode == 0:
            errors.append("install.sh FAILED TO REJECT forbidden ZED_LIB_DIR=.../bin///lib/zed/backends")

        # (d) Negative P54: ZED_LIB_DIR with bin/lib64
        home_d = tmp_dir / "home_neg_binlib64"
        home_d.mkdir()
        env_d = dict(env_a, HOME=str(home_d), ZED_LIB_DIR=f"{home_d}/prefix/bin/lib64/zed/backends")
        r_d = run_cmd(["sh", str(install_sh)], env=env_d)
        if r_d.returncode == 0:
            errors.append("install.sh FAILED TO REJECT forbidden ZED_LIB_DIR=.../bin/lib64/zed/backends")

        # (e) Negative: poisoned archive with bin/lib
        home_e = tmp_dir / "home_neg_poison"
        home_e.mkdir()
        env_e = dict(env_a, HOME=str(home_e), ZED_DOWNLOAD_BASE_URL=poison_url)
        r_e = run_cmd(["sh", str(install_sh)], env=env_e)
        if r_e.returncode == 0:
            errors.append("install.sh FAILED TO REJECT archive containing forbidden bin/lib")
    finally:
        httpd.shutdown()
        httpd.server_close()
        httpd_p.shutdown()
        httpd_p.server_close()

    details.append("install.sh & install.ps1 static+P54 checks + 5 live mock-HTTP dry-runs (2 positive, 3 negative) passed")
    return CheckResult("ch05_universal_installers", not errors, details, errors)


def check_ch06_setup_zed_action(repo_root: Path) -> CheckResult:
    errors: list[str] = []
    action_path = repo_root / "packaging/setup-zed/action.yml"
    doc = load_yaml_dict(action_path, "packaging/setup-zed/action.yml", errors)
    if doc is not None:
        runs = doc.get("runs")
        if not isinstance(runs, dict) or runs.get("using") != "composite":
            errors.append("packaging/setup-zed/action.yml: expected runs.using == 'composite'")
        else:
            steps = runs.get("steps")
            if not isinstance(steps, list) or not steps:
                errors.append("packaging/setup-zed/action.yml: missing active runs.steps")
            else:
                active_runs = collect_active_step_runs(steps)
                active_env = "\n".join(
                    f"{k}={v}"
                    for st in steps
                    if isinstance(st, dict) and not is_disabled_if(st.get("if")) and isinstance(st.get("env"), dict)
                    for k, v in st["env"].items()
                )
                combined = active_runs + "\n" + active_env
                assert_contains_all(
                    combined,
                    ["zedc", "zedc-cross", "zedi", "zedsh", "lib/zed/backends", r"lib\zed\backends", *CANONICAL_12_STEMS],
                    "packaging/setup-zed/action.yml",
                    errors,
                )
                assert_no_forbidden_bin_lib_install(combined, "packaging/setup-zed/action.yml", errors)
    return CheckResult(
        "ch06_setup_zed_action",
        not errors,
        ["setup-zed action YAML verified: 4 bins + 12 canonical plugins in lib/zed/backends on Unix & Windows"],
        errors,
    )


def check_ch07_mise_asdf(repo_root: Path, tmp_dir: Path, version: str) -> CheckResult:
    errors: list[str] = []
    install_script = repo_root / "packaging/mise-asdf/bin/install"
    list_all = repo_root / "packaging/mise-asdf/bin/list-all"
    for s in (install_script, list_all):
        p = run_cmd(["sh", "-n", str(s)])
        if p.returncode != 0:
            errors.append(f"sh -n failed for {s.name}: {p.stderr.strip()}")
    txt = read_text(install_script)
    assert_contains_all(txt, [*BINS_4, *CANONICAL_12_STEMS, "tr -s '/'", "bin/lib64"], "mise-asdf/bin/install", errors)
    assert_no_forbidden_bin_lib_install(txt, "mise-asdf/bin/install", errors)

    # Live dry-run via mock HTTP
    target, dylib_ext = detect_host_target()
    http_root = tmp_dir / "mock_http_mise"
    http_root.mkdir(parents=True, exist_ok=True)
    archive_path, digest = build_synthetic_tarball(http_root, version, target, dylib_ext)
    (http_root / "SHA256SUMS.txt").write_text(f"{digest}  {archive_path.name}\n", encoding="utf-8")
    shutil.copy2(repo_root / "packaging/install.sh", http_root / "install.sh")

    httpd, base_url, _ = start_mock_http_server(http_root)
    try:
        asdf_path = tmp_dir / "asdf_install"
        env = dict(
            os.environ,
            ASDF_INSTALL_VERSION=version,
            ASDF_INSTALL_PATH=f"{asdf_path}///",
            ZED_INSTALLER_URL=f"{base_url}/install.sh",
            ZED_DOWNLOAD_BASE_URL=base_url,
            ZED_REQUIRE_CROSS="1",
            ZED_REQUIRE_BACKENDS="1",
            ZED_VERIFY_INSTALLED_BINS="1",
        )
        env.pop("ZED_LIB_DIR", None)
        r_ok = run_cmd(["sh", str(install_script)], env=env)
        if r_ok.returncode != 0:
            errors.append(f"mise-asdf/bin/install dry-run failed: {r_ok.stderr.strip()}")
        else:
            for tool in BINS_4:
                if not (asdf_path / "bin" / tool).is_file():
                    errors.append(f"mise-asdf missing bin/{tool}")
            for stem in CANONICAL_12_STEMS:
                if not (asdf_path / "lib/zed/backends" / f"{stem}{dylib_ext}").is_file():
                    errors.append(f"mise-asdf missing lib/zed/backends/{stem}{dylib_ext}")
            if (asdf_path / "bin/lib").exists():
                errors.append("mise-asdf created forbidden bin/lib")

        # Negative P54 test
        env_bad = dict(env, ZED_LIB_DIR=f"{asdf_path}/bin//lib/zed/backends")
        r_bad = run_cmd(["sh", str(install_script)], env=env_bad)
        if r_bad.returncode == 0:
            errors.append("mise-asdf/bin/install FAILED TO REJECT forbidden ZED_LIB_DIR=.../bin//lib/zed/backends")
    finally:
        httpd.shutdown()
        httpd.server_close()

    return CheckResult(
        "ch07_mise_asdf",
        not errors,
        ["mise-asdf plugin live dry-run installed 4 bins + 12 plugins in lib/zed/backends and rejected bin//lib"],
        errors,
    )


def _check_winget_job_steps(job: dict, label: str, errors: list[str], require_zip_checks: bool) -> None:
    steps = job.get("steps")
    if not isinstance(steps, list) or not steps:
        errors.append(f"{label}: publish_winget has no steps")
        return
    found_releaser = False
    for step in steps:
        if not isinstance(step, dict) or is_disabled_if(step.get("if")):
            continue
        with_cfg = step.get("with")
        if isinstance(with_cfg, dict) and with_cfg.get("identifier") == "ZedPL.Zed":
            regex_val = str(with_cfg.get("installers-regex", ""))
            if regex_val == r"zedpl-v.*-windows\.zip$":
                found_releaser = True
    if not found_releaser:
        errors.append(
            f"{label}: publish_winget missing active step with identifier='ZedPL.Zed' and installers-regex='zedpl-v.*-windows\\.zip$'"
        )
    if require_zip_checks:
        active_runs = collect_active_step_runs(steps)
        assert_contains_all(
            active_runs,
            ["bin/zedc.exe", "bin/zedc-cross.exe", "lib/zed/backends/libzed_be_", "lib/zed/backends/libzed_os_"],
            f"{label}:publish_winget",
            errors,
        )


def check_ch08_winget(repo_root: Path) -> CheckResult:
    errors: list[str] = []
    rel_doc = load_yaml_dict(repo_root / ".github/workflows/release.yml", "release.yml", errors)
    if rel_doc is not None:
        job = get_active_workflow_job(rel_doc, "publish_winget", "release.yml", errors)
        if job is not None:
            _check_winget_job_steps(job, "release.yml", errors, require_zip_checks=True)

    single_doc = load_yaml_dict(
        repo_root / ".github/workflows/publish-single-channel.yml",
        "publish-single-channel.yml",
        errors,
    )
    if single_doc is not None:
        job = get_active_workflow_job(single_doc, "publish_winget", "publish-single-channel.yml", errors)
        if job is not None:
            _check_winget_job_steps(job, "publish-single-channel.yml", errors, require_zip_checks=False)

    return CheckResult(
        "ch08_winget",
        not errors,
        ["WinGet (ZedPL.Zed) YAML-validated in release.yml & publish-single-channel.yml with active jobs and DLL assertions"],
        errors,
    )


def check_ch09_omarchy_arch_aur(repo_root: Path, rendered_dir: Path, tmp_dir: Path, version: str) -> CheckResult:
    errors: list[str] = []
    for rel in ("aur/PKGBUILD", "omarchy/PKGBUILD"):
        txt = read_text(rendered_dir / rel)
        assert_contains_all(txt, [*BINS_4, *CANONICAL_12_STEMS, "/usr/lib/zed/backends"], rel, errors)
        assert_no_forbidden_bin_lib_install(txt, rel, errors)

    build_arch = read_text(repo_root / "packaging/omarchy/build_arch_packages.sh")
    assert_contains_all(build_arch, [*BINS_4, *CANONICAL_12_STEMS, "usr/lib/zed/backends"], "build_arch_packages.sh", errors)
    assert_no_forbidden_bin_lib_install(build_arch, "build_arch_packages.sh", errors)

    # Live dry-run of AUR PKGBUILD package() in temp srcdir/pkgdir
    srcdir = tmp_dir / "aur_src"
    pkgdir = tmp_dir / "aur_pkg"
    top = srcdir / f"zedpl-v{version}-x86_64-linux"
    (top / "bin").mkdir(parents=True, exist_ok=True)
    (top / "lib/zed/rt").mkdir(parents=True, exist_ok=True)
    (top / "lib/zed/backends").mkdir(parents=True, exist_ok=True)
    for tool in BINS_4:
        p = top / "bin" / tool
        p.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        p.chmod(0o755)
    (top / "lib/zed/rt/libzed_rt_pure.a").write_bytes(b"!<arch>\n")
    (top / "lib/zed/rt/zed_start.o").write_bytes(b"\x7fELF")
    (top / "LICENSE").write_text("MIT\n", encoding="utf-8")
    for stem in CANONICAL_12_STEMS:
        (top / "lib/zed/backends" / f"{stem}.so").write_bytes(b"\x7fELF")

    pkgdir.mkdir(parents=True, exist_ok=True)
    cmd = f"set -eu; CARCH=x86_64 srcdir='{srcdir}' pkgdir='{pkgdir}'; . '{rendered_dir / 'aur/PKGBUILD'}'; package"
    r = run_cmd(["bash", "-c", cmd])
    if r.returncode != 0:
        errors.append(f"AUR PKGBUILD package() dry-run failed: {r.stderr.strip()}")
    else:
        for tool in BINS_4:
            if not (pkgdir / "usr/bin" / tool).is_file():
                errors.append(f"AUR package() missing usr/bin/{tool}")
        for rt_file in ("libzed_rt_pure.a", "zed_start.o"):
            if not (pkgdir / "usr/lib/zed/rt" / rt_file).is_file():
                errors.append(f"AUR package() missing usr/lib/zed/rt/{rt_file}")
        for stem in CANONICAL_12_STEMS:
            if not (pkgdir / "usr/lib/zed/backends" / f"{stem}.so").is_file():
                errors.append(f"AUR package() missing usr/lib/zed/backends/{stem}.so")
        if (pkgdir / "usr/bin/lib").exists():
            errors.append("AUR package() created forbidden usr/bin/lib")

    return CheckResult(
        "ch09_omarchy_arch_aur",
        not errors,
        ["Omarchy/Arch/AUR PKGBUILDs + live package() dry-run installed 4 bins + 12 .so in usr/lib/zed/backends"],
        errors,
    )


def check_ch10_fedora_copr_rpm(rendered_dir: Path) -> CheckResult:
    errors: list[str] = []
    spec = read_text(rendered_dir / "copr/zedpl.spec")
    for tool in BINS_4:
        assert_contains_all(spec, [f"%{{_bindir}}/{tool}"], "copr/zedpl.spec", errors)
    assert_contains_all(spec, ["%{_libdir}/zed/backends", *CANONICAL_12_STEMS], "copr/zedpl.spec", errors)
    assert_no_forbidden_bin_lib_install(spec, "copr/zedpl.spec", errors)
    return CheckResult(
        "ch10_fedora_copr_rpm",
        not errors,
        ["Rendered Fedora COPR .spec installs 4 bins in %{_bindir} + 12 .so in %{_libdir}/zed/backends"],
        errors,
    )


def _stage_all_6_platforms(root: Path, *, poison_linux_x64: bool = False) -> None:
    platforms = (
        ("x86_64-linux", "", ".so"),
        ("aarch64-linux", "", ".so"),
        ("x86_64-macos", "", ".dylib"),
        ("aarch64-macos", "", ".dylib"),
        ("x86_64-windows", ".exe", ".dll"),
        ("aarch64-windows", ".exe", ".dll"),
    )
    for slug, ext, dext in platforms:
        bdir = root / slug / "bin"
        rdir = root / slug / "lib/zed/rt"
        ldir = root / slug / "lib/zed/backends"
        for d in (bdir, rdir, ldir):
            d.mkdir(parents=True, exist_ok=True)
        for tool in BINS_4:
            p = bdir / f"{tool}{ext}"
            p.write_bytes(b"\x7fELF" + tool.encode("utf-8"))
            p.chmod(0o755)
        (rdir / "libzed_rt_pure.a").write_bytes(b"!<arch>\n")
        (rdir / "zed_start.o").write_bytes(b"\x7fELF")
        for stem in CANONICAL_12_STEMS:
            bp = ldir / f"{stem}{dext}"
            bp.write_bytes(b"\x7fELF" + stem.encode("utf-8"))
            bp.chmod(0o755)
        if poison_linux_x64 and slug == "x86_64-linux":
            (bdir / "lib").mkdir(parents=True, exist_ok=True)


def check_ch11_npm(repo_root: Path, tmp_dir: Path, version: str) -> CheckResult:
    errors: list[str] = []
    stage = tmp_dir / "npm_stage"
    out_dir = tmp_dir / "npm_out"
    _stage_all_6_platforms(stage)

    r = run_cmd(
        [
            "node",
            "packaging/npm/build_npm_packages.mjs",
            version,
            str(stage),
            str(out_dir),
            "--require-pure-rt",
            "--require-cross",
            "--require-backends",
        ],
        cwd=repo_root,
    )
    if r.returncode != 0:
        errors.append(f"build_npm_packages.mjs failed: {r.stderr.strip()}")
    else:
        cli_pkg = json.loads((out_dir / "cli/package.json").read_text(encoding="utf-8"))
        for tool in BINS_4:
            if tool not in cli_pkg.get("bin", {}):
                errors.append(f"@zedpl/cli package.json missing bin.{tool}")
        for pkg_dir in sorted(out_dir.glob("pkg-cli-*")):
            if (pkg_dir / "bin/lib").exists():
                errors.append(f"{pkg_dir.name} contains forbidden bin/lib")
            for rt_file in ("libzed_rt_pure.a", "zed_start.o"):
                if not (pkg_dir / "lib/zed/rt" / rt_file).is_file():
                    errors.append(f"{pkg_dir.name} missing lib/zed/rt/{rt_file}")
            dext = ".dll" if "win32" in pkg_dir.name else (".dylib" if "darwin" in pkg_dir.name else ".so")
            for stem in CANONICAL_12_STEMS:
                if not (pkg_dir / "lib/zed/backends" / f"{stem}{dext}").is_file():
                    errors.append(f"{pkg_dir.name} missing lib/zed/backends/{stem}{dext}")

    # Negative test: poisoned bin/lib must fail closed
    poison_stage = tmp_dir / "npm_stage_poison"
    _stage_all_6_platforms(poison_stage, poison_linux_x64=True)
    r_bad = run_cmd(
        ["node", "packaging/npm/build_npm_packages.mjs", version, str(poison_stage), str(tmp_dir / "npm_out_bad")],
        cwd=repo_root,
    )
    if r_bad.returncode == 0:
        errors.append("build_npm_packages.mjs FAILED TO REJECT poisoned bin/lib directory")

    return CheckResult(
        "ch11_npm",
        not errors,
        ["npm build_npm_packages.mjs dry-run built @zedpl/cli (4 bins) + 6 platform pkgs (pure-Zed rt + 12 plugins each) and rejected bin/lib"],
        errors,
    )


def check_ch12_pypi_wheels(repo_root: Path, tmp_dir: Path, version: str) -> CheckResult:
    errors: list[str] = []
    stage = tmp_dir / "pypi_stage"
    out_dir = tmp_dir / "pypi_out"
    _stage_all_6_platforms(stage)

    r = run_cmd(
        [
            "node",
            "packaging/pypi/build_wheels.mjs",
            version,
            str(stage),
            str(out_dir),
            "--require-pure-rt",
            "--require-cross",
            "--require-backends",
        ],
        cwd=repo_root,
    )
    if r.returncode != 0:
        errors.append(f"build_wheels.mjs failed: {r.stderr.strip()}")
    else:
        wheels = sorted(out_dir.glob("*.whl"))
        if len(wheels) != 6:
            errors.append(f"expected 6 PyPI wheels, got {len(wheels)}")
        for whl in wheels:
            with zipfile.ZipFile(whl) as zf:
                names = set(zf.namelist())
            ext = ".exe" if "win_" in whl.name else ""
            dext = ".dll" if "win_" in whl.name else (".dylib" if "macosx_" in whl.name else ".so")
            for n in names:
                if "/bin/lib/" in n or "/scripts/lib/" in n:
                    errors.append(f"{whl.name} contains forbidden path: {n}")
            for tool in BINS_4:
                if f"zedpl-{version}.data/scripts/{tool}{ext}" not in names:
                    errors.append(f"{whl.name} missing scripts/{tool}{ext}")
            for rt_file in ("libzed_rt_pure.a", "zed_start.o"):
                if f"zedpl-{version}.data/data/lib/zed/rt/{rt_file}" not in names:
                    errors.append(f"{whl.name} missing data/lib/zed/rt/{rt_file}")
            for stem in CANONICAL_12_STEMS:
                if f"zedpl-{version}.data/data/lib/zed/backends/{stem}{dext}" not in names:
                    errors.append(f"{whl.name} missing data/lib/zed/backends/{stem}{dext}")

    return CheckResult(
        "ch12_pypi_wheels",
        not errors,
        ["PyPI build_wheels.mjs dry-run built 6 wheels with 4 bins + 12 canonical plugins in data/lib/zed/backends"],
        errors,
    )


def check_ch13_chocolatey(rendered_dir: Path) -> CheckResult:
    errors: list[str] = []
    nuspec_path = rendered_dir / "chocolatey/zedpl.nuspec"
    ps1_path = rendered_dir / "chocolatey/tools/chocolateyinstall.ps1"
    nuspec = read_text(nuspec_path)
    ps1 = read_text(ps1_path)
    try:
        ET.fromstring(nuspec)
    except ET.ParseError as exc:
        errors.append(f"invalid chocolatey zedpl.nuspec XML: {exc}")
    assert_contains_all(
        ps1,
        ["zedc.exe", "zedc-cross.exe", "zedi.exe", "zedsh.exe", r"lib\zed\backends", *CANONICAL_12_STEMS],
        "chocolateyinstall.ps1",
        errors,
    )
    assert_no_forbidden_bin_lib_install(ps1, "chocolateyinstall.ps1", errors)
    return CheckResult(
        "ch13_chocolatey",
        not errors,
        ["Rendered Chocolatey nuspec (valid XML) + chocolateyinstall.ps1 verify 4 .exe bins + 12 .dll plugins"],
        errors,
    )


def check_ch14_15_vscode_openvsx(repo_root: Path) -> CheckResult:
    errors: list[str] = []
    wf_doc = load_yaml_dict(
        repo_root / ".github/workflows/publish-vscode-extension.yml",
        "publish-vscode-extension.yml",
        errors,
    )
    rel_doc = load_yaml_dict(repo_root / ".github/workflows/release.yml", "release.yml", errors)
    pkg = json.loads(read_text(repo_root / "zed/tooling/vscode_ext/package.json"))
    if pkg.get("publisher") != "zedpl":
        errors.append(f"VS Code extension publisher expected 'zedpl', got {pkg.get('publisher')!r}")

    if wf_doc is not None:
        pub_job = get_active_workflow_job(wf_doc, "publish", "publish-vscode-extension.yml", errors)
        if pub_job is not None:
            steps = pub_job.get("steps") or []
            active_runs = collect_active_step_runs(steps)
            active_env_blob = json.dumps(
                [s.get("env", {}) for s in steps if isinstance(s, dict) and not is_disabled_if(s.get("if"))]
            )
            combined = str(pub_job.get("name", "")) + "\n" + active_runs + "\n" + active_env_blob
            assert_contains_all(
                combined,
                ["VSCE_PAT", "OVSX_PAT", "zedpl.zed-language-server"],
                "publish-vscode-extension.yml:publish",
                errors,
            )

    if rel_doc is not None:
        vsc_job = get_active_workflow_job(rel_doc, "publish_vscode_extension", "release.yml", errors)
        if vsc_job is not None:
            uses_val = str(vsc_job.get("uses", ""))
            if "publish-vscode-extension.yml" not in uses_val:
                errors.append(
                    f"release.yml:publish_vscode_extension expected uses referencing publish-vscode-extension.yml, got {uses_val!r}"
                )

    return CheckResult(
        "ch14_15_vscode_openvsx",
        not errors,
        ["Channels 14-15 (VS Code Marketplace & Open VSX) YAML-verified with publisher=zedpl"],
        errors,
    )


def check_ch16_docs_playground(repo_root: Path) -> CheckResult:
    errors: list[str] = []
    rel_doc = load_yaml_dict(repo_root / ".github/workflows/release.yml", "release.yml", errors)
    if rel_doc is not None:
        job = get_active_workflow_job(rel_doc, "publish_docs_playground", "release.yml", errors)
        if job is not None:
            active_runs = collect_active_step_runs(job.get("steps") or [])
            assert_contains_all(
                active_runs,
                [
                    "zedc-wasm32-wasi.wasm",
                    "zedc-cross-wasm32-wasi.wasm",
                    "scripts/update_docs_site_release.sh",
                ],
                "release.yml:publish_docs_playground",
                errors,
            )
            assert_wasm_validate_unbypassed(
                active_runs,
                ["zedc-wasm32-wasi.wasm", "zedc-cross-wasm32-wasi.wasm"],
                "release.yml:publish_docs_playground",
                errors,
            )
    if not (repo_root / "scripts/update_docs_site_release.sh").is_file():
        errors.append("missing scripts/update_docs_site_release.sh")
    return CheckResult(
        "ch16_docs_playground",
        not errors,
        ["Channel 16 (zedpl.org Playground WASM & API Docs) YAML-verified with unbypassed wasm-validate"],
        errors,
    )


def check_extra_nix_flake(repo_root: Path) -> CheckResult:
    errors: list[str] = []
    raw_txt = read_text(repo_root / "flake.nix")
    txt = strip_nix_comments(raw_txt)
    if not txt.strip():
        errors.append("flake.nix: empty after stripping comments")
    assert_contains_all(
        txt,
        [
            "outputs =",
            "installPhase =",
            "installCheckPhase =",
            "$out/bin/zedc",
            "$out/bin/zedc-cross",
            "for tool in zedi zedsh",
            "for tool in zedc zedc-cross zedi zedsh",
            "/bin/zedc",
            "/bin/zedc-cross",
            "/bin/zedi",
            "/bin/zedsh",
            "$out/lib/zed/rt/libzed_rt_pure.a",
            "$out/lib/zed/rt/zed_start.o",
            "$out/lib/zed/backends",
            'test ! -e "$out_bin/lib"',
            *CANONICAL_12_STEMS,
        ],
        "flake.nix",
        errors,
    )
    assert_no_forbidden_bin_lib_install(txt, "flake.nix", errors)
    return CheckResult(
        "extra_nix_flake",
        not errors,
        ["flake.nix (comment-stripped) installs & installCheck-verifies 4 standalone bins + 12 plugins in $out/lib/zed/backends"],
        errors,
    )


def check_extra_unregistered_channels(repo_root: Path) -> CheckResult:
    errors: list[str] = []
    details: list[str] = []
    stray_patterns = ("snapcraft.yaml", "*.flatpak*.json", "*.flatpak*.yml", "Cargo.toml")
    found: list[str] = []
    for pat in stray_patterns:
        for p in repo_root.glob(f"packaging/**/{pat}"):
            found.append(str(p.relative_to(repo_root)))
    if found:
        errors.append(f"unexpected unregistered channel manifest(s) under packaging/: {', '.join(found)}")
    else:
        details.append("Snap/Flatpak/Cargo confirmed absent from packaging/ (pure-Zed toolchain; 16 canonical channels in release.yml)")
    return CheckResult("extra_unregistered_channels_hygiene", not errors, details, errors)


def _append_wasm_custom_section(wasm_bytes: bytes, sec_name: str, payload: bytes) -> bytes:
    """Append a valid WebAssembly custom section (id=0) to produce a distinct valid `.wasm`."""
    def _uleb(val: int) -> bytes:
        out = bytearray()
        while True:
            b = val & 0x7F
            val >>= 7
            if val:
                out.append(b | 0x80)
            else:
                out.append(b)
                break
        return bytes(out)

    name_b = sec_name.encode("utf-8")
    body = _uleb(len(name_b)) + name_b + payload
    return wasm_bytes + b"\x00" + _uleb(len(body)) + body


def check_pillar3_wasi_release_job_p48(
    repo_root: Path,
    tmp_dir: Path | None = None,
    version: str = "0.9.1",
) -> CheckResult:
    errors: list[str] = []
    rel_doc = load_yaml_dict(repo_root / ".github/workflows/release.yml", "release.yml", errors)
    if rel_doc is not None:
        build_job = get_active_workflow_job(rel_doc, "build", "release.yml", errors)
        if build_job is not None:
            inc = build_job.get("strategy", {}).get("matrix", {}).get("include", [])
            has_wasi_matrix = any(
                isinstance(e, dict) and e.get("target_id") == "wasm32-wasi" and e.get("is_wasi") is True
                for e in inc
            )
            if not has_wasi_matrix:
                errors.append("release.yml:build missing matrix entry target_id='wasm32-wasi' with is_wasi: true")
            active_runs = collect_active_step_runs(build_job.get("steps") or [])
            assert_contains_all(
                active_runs,
                [
                    "build-wasi",
                    'wasmtime run "dist/out/zedc-wasm32-wasi.wasm" version',
                    'wasmtime run "dist/out/zedc-cross-wasm32-wasi.wasm" version',
                    "libzed_be_*.wasm",
                    "libzed_os_*.wasm",
                    'test ! -e "${WASI_STAGE}/bin/lib"',
                ],
                "release.yml:WASI(P48)",
                errors,
            )
            assert_wasm_validate_unbypassed(
                active_runs,
                ['"dist/out/zedc-wasm32-wasi.wasm"', '"dist/out/zedc-cross-wasm32-wasi.wasm"'],
                "release.yml:WASI(P48)",
                errors,
            )

    build_sh = repo_root / "scripts/build_pure_zed_release.sh"
    p_syn = run_cmd(["bash", "-n", str(build_sh)])
    if p_syn.returncode != 0:
        errors.append(f"bash -n scripts/build_pure_zed_release.sh failed: {p_syn.stderr.strip()}")
    if "cmd_build_wasi()" not in strip_hash_comments(read_text(build_sh)):
        errors.append("scripts/build_pure_zed_release.sh missing cmd_build_wasi()")

    required_wasi_files = (
        "zed/selfhost/stage1_driver/wasi_main.zed",
        "zed/selfhost/zedc/version_info.zed",
        "zed/selfhost/stage1_driver/cli_targets.zed",
        "zed/selfhost/zedc_full/cli_parse_flags.zed",
        "zed/tests/cross_os_isa/syscalls_and_intrinsics_test.zed",
        "zed/lib/arch/arch_test.zed",
        "LICENSE",
        "README.md",
    )
    for rel_f in required_wasi_files:
        if not (repo_root / rel_f).is_file():
            errors.append(f"WASI build missing required repo file: {rel_f}")

    wasi_cross_candidates = (
        repo_root / "zed/selfhost/stage1_driver/wasi_cross_main.zed",
        repo_root / "zed/selfhost/zedc_full/wasi_cross_main.zed",
    )
    wasi_cross_path = next((cand for cand in wasi_cross_candidates if cand.is_file()), None)
    if wasi_cross_path is None:
        errors.append(
            "WASI build missing required wasi_cross_main.zed entry file "
            "(expected zed/selfhost/stage1_driver/wasi_cross_main.zed or zed/selfhost/zedc_full/wasi_cross_main.zed)"
        )
    else:
        wasi_main_path = repo_root / "zed/selfhost/stage1_driver/wasi_main.zed"
        if wasi_main_path.is_file() and wasi_main_path.read_bytes() == wasi_cross_path.read_bytes():
            errors.append("wasi_cross_main.zed must not be byte-identical to wasi_main.zed")

    wasm_validate_bin = shutil.which("wasm-validate")
    if wasm_validate_bin is None:
        errors.append("wasm-validate not found on PATH; cannot validate built .wasm artifacts")
    else:
        playground_wasm = repo_root / "docs/site/wasm/zed_playground.wasm"
        if not playground_wasm.is_file():
            errors.append("missing built WASI/WASM artifact docs/site/wasm/zed_playground.wasm")
        else:
            rv = run_cmd([wasm_validate_bin, str(playground_wasm)])
            if rv.returncode != 0:
                errors.append(f"wasm-validate failed on {playground_wasm}: {rv.stderr.strip()}")

        rel_wasi = repo_root / "release-assets/zedc-wasm32-wasi.wasm"
        rel_cross = repo_root / "release-assets/zedc-cross-wasm32-wasi.wasm"
        if rel_wasi.is_file():
            rv1 = run_cmd([wasm_validate_bin, str(rel_wasi)])
            if rv1.returncode != 0:
                errors.append(f"wasm-validate failed on release-assets/zedc-wasm32-wasi.wasm: {rv1.stderr.strip()}")
        if rel_cross.is_file():
            rv2 = run_cmd([wasm_validate_bin, str(rel_cross)])
            if rv2.returncode != 0:
                errors.append(f"wasm-validate failed on release-assets/zedc-cross-wasm32-wasi.wasm: {rv2.stderr.strip()}")
            if rel_wasi.is_file() and rel_wasi.read_bytes() == rel_cross.read_bytes():
                errors.append("release-assets/zedc-cross-wasm32-wasi.wasm is byte-identical to zedc-wasm32-wasi.wasm")

        if playground_wasm.is_file() and not errors:
            own_td = None
            work_dir = tmp_dir
            if work_dir is None:
                own_td = tempfile.TemporaryDirectory(prefix="zed_wasi_p69_")
                work_dir = Path(own_td.name)
            try:
                wasi_tmp = work_dir / "p69_wasi_stage_test"
                wasi_tmp.mkdir(parents=True, exist_ok=True)
                z_wasm = wasi_tmp / "zedc.wasm"
                c_wasm = wasi_tmp / "zedc-cross.wasm"
                base_bytes = playground_wasm.read_bytes()
                z_wasm.write_bytes(base_bytes)
                c_wasm.write_bytes(_append_wasm_custom_section(base_bytes, "zed.cross.marker", b"wasi-cross"))
                stage_out = wasi_tmp / f"zedpl-v{version}-wasm32-wasi"
                r_stage = run_cmd(
                    [
                        "bash",
                        str(build_sh),
                        "stage-wasi-bundle",
                        "--tag",
                        f"v{version}",
                        "--zedc-wasm",
                        str(z_wasm),
                        "--cross-wasm",
                        str(c_wasm),
                        "--stage-dir",
                        str(stage_out),
                    ],
                    cwd=repo_root,
                )
                if r_stage.returncode != 0:
                    errors.append(f"stage-wasi-bundle dry-run failed: {r_stage.stderr.strip()}")
                else:
                    if (stage_out / "bin/lib").exists():
                        errors.append("stage-wasi-bundle created forbidden bin/lib")
                    for stem in CANONICAL_12_STEMS:
                        mod_p = stage_out / "lib/zed/backends" / f"{stem}.wasm"
                        if not mod_p.is_file():
                            errors.append(f"stage-wasi-bundle missing lib/zed/backends/{stem}.wasm")
                        else:
                            rm = run_cmd([wasm_validate_bin, str(mod_p)])
                            if rm.returncode != 0:
                                errors.append(f"wasm-validate failed on staged {stem}.wasm: {rm.stderr.strip()}")

                r_dup = run_cmd(
                    [
                        "bash",
                        str(build_sh),
                        "stage-wasi-bundle",
                        "--tag",
                        f"v{version}",
                        "--zedc-wasm",
                        str(z_wasm),
                        "--cross-wasm",
                        str(z_wasm),
                        "--stage-dir",
                        str(wasi_tmp / "dup_stage"),
                    ],
                    cwd=repo_root,
                )
                if r_dup.returncode == 0:
                    errors.append("stage-wasi-bundle FAILED TO REJECT byte-identical zedc.wasm and zedc-cross.wasm")
            finally:
                if own_td is not None:
                    own_td.cleanup()

    return CheckResult(
        "pillar3_wasi_release_job_p48",
        not errors,
        ["WASI release job (P48/P69) validated: YAML job + required files (incl. wasi_cross_main.zed) + wasm-validate on built .wasm & 12 staged WASI modules"],
        errors,
    )


def check_pillar4_zero_zedlang_branding(repo_root: Path) -> CheckResult:
    errors: list[str] = []
    targets: list[Path] = []
    for base in (repo_root / "packaging", repo_root / ".github/workflows"):
        if base.is_dir():
            for p in sorted(base.rglob("*")):
                if p.is_file() and "node_modules" not in p.parts:
                    targets.append(p)
    for single in (repo_root / "flake.nix", repo_root / "INSTALL.md"):
        if single.is_file():
            targets.append(single)

    scanned = 0
    for p in targets:
        try:
            txt = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        scanned += 1
        for lineno, line in enumerate(txt.splitlines(), 1):
            if ZEDLANG_RE.search(line):
                errors.append(f"{p.relative_to(repo_root)}:{lineno}: forbidden 'zedlang' branding: {line.strip()}")

    return CheckResult(
        "pillar4_zero_zedlang_branding",
        not errors,
        [f"Scanned {scanned} packaging/workflow/installer files: 0 'zedlang' branding regressions"],
        errors,
    )


def check_pillar5_macos_jit_adhoc_zero_xcode(repo_root: Path, tmp_dir: Path) -> CheckResult:
    errors: list[str] = []
    plist_path = repo_root / "packaging/macos/entitlements.plist"
    plist_txt = read_text(plist_path)
    try:
        ET.fromstring(plist_txt)
    except ET.ParseError as exc:
        errors.append(f"invalid entitlements.plist XML: {exc}")
    for key in REQUIRED_MACOS_ENTITLEMENTS:
        if f"<key>{key}</key>" not in plist_txt:
            errors.append(f"packaging/macos/entitlements.plist missing {key}")

    rel_doc = load_yaml_dict(repo_root / ".github/workflows/release.yml", "release.yml", errors)
    if rel_doc is not None:
        build_job = get_active_workflow_job(rel_doc, "build", "release.yml", errors)
        if build_job is not None:
            active_runs = collect_active_step_runs(build_job.get("steps") or [])
            assert_contains_all(
                active_runs,
                [
                    "packaging/macos/entitlements.plist",
                    "scripts/build_v091_4bins_and_zabi_plugins.sh --sign-macho",
                ],
                "release.yml:macOS",
                errors,
            )

    # Live dry-run of pure-zed ad-hoc Mach-O Hardened Runtime JIT signing with ZERO xcode-tools on PATH
    fake_bin = tmp_dir / "zero_xcode_bin"
    fake_bin.mkdir(parents=True, exist_ok=True)
    for tool in ("bash", "python3", "grep", "basename", "dirname", "pwd", "uname", "chmod", "cat", "rm"):
        found = shutil.which(tool)
        if found:
            dst = fake_bin / tool
            if not dst.exists():
                dst.symlink_to(found)

    test_macho = tmp_dir / "zedc_synthetic_arm64_macho"
    build_minimal_macho64(test_macho)
    clean_env = {"PATH": str(fake_bin), "LC_ALL": "C", "TZ": "UTC"}
    r = run_cmd(
        [
            "bash",
            str(repo_root / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
            "--macos-signer",
            "pure-zed",
            "--sign-macho",
            str(test_macho),
        ],
        cwd=repo_root,
        env=clean_env,
    )
    if r.returncode != 0:
        errors.append(f"zero-xcode --sign-macho dry-run failed (rc={r.returncode}): {r.stderr.strip()}")
    else:
        sig_ok, sig_errs = verify_macho64_hardened_jit_signature(test_macho)
        if not sig_ok:
            errors.extend(f"Mach-O signature verification: {e}" for e in sig_errs)

    return CheckResult(
        "pillar5_macos_jit_adhoc_zero_xcode",
        not errors,
        ["Zero-xcode pure-Zed Mach-O ad-hoc Hardened Runtime JIT signing live dry-run + SHA-256 SuperBlob verification passed"],
        errors,
    )


def run_self_tests() -> list[CheckResult]:
    """RED-then-GREEN self-tests proving our validator catches every class of packaging regression."""
    results: list[CheckResult] = []

    # 1. P54 path normalization detector
    p54_errs: list[str] = []
    bad_paths = (
        "/home/user/.local/bin/lib/zed/backends",
        "/home/user/.local/bin///lib/zed/backends",
        "/usr/bin/lib64/zed/backends",
        r"C:\Users\me\zed\bin\lib\zed\backends",
        r"C:\Users\me\zed\bin\lib64\zed\backends",
    )
    good_paths = (
        "/home/user/.local/lib/zed/backends",
        "/usr/local/lib64/zed/backends",
        "/usr/lib/zed/backends",
        r"C:\Users\me\zed\lib\zed\backends",
    )
    for bp in bad_paths:
        if not is_forbidden_bin_lib_path(bp):
            p54_errs.append(f"failed to reject forbidden path: {bp}")
    for gp in good_paths:
        if is_forbidden_bin_lib_path(gp):
            p54_errs.append(f"falsely rejected valid libdir path: {gp}")
    results.append(CheckResult("selftest_p54_path_normalization", not p54_errs, ["P54 detector rejects 5 bad paths & accepts 4 valid paths"], p54_errs))

    # 2. Branding detector catches zedlang
    brand_errs: list[str] = []
    if not ZEDLANG_RE.search("https://zedlang.org/install.sh"):
        brand_errs.append("failed to catch zedlang.org")
    if ZEDLANG_RE.search("zedpl.zed-language-server"):
        brand_errs.append("falsely flagged zedpl.zed-language-server")
    results.append(CheckResult("selftest_zedlang_branding_detector", not brand_errs, ["Branding detector catches zedlang and allows zed-language-server"], brand_errs))

    # 3. Forbidden bin/lib manifest scanner catches bad install line & ignores negative guard
    scan_errs: list[str] = []
    e1: list[str] = []
    assert_no_forbidden_bin_lib_install("install -Dm755 foo /usr/bin/lib/zed/backends/foo.so", "synthetic", e1)
    if not e1:
        scan_errs.append("failed to catch forbidden /usr/bin/lib install line")
    e2: list[str] = []
    assert_no_forbidden_bin_lib_install('test ! -e "$out/bin/lib"', "synthetic", e2)
    if e2:
        scan_errs.append(f"falsely flagged negative guard: {e2}")
    for label_case, bad_line in (
        ("comment_NEVER_bypass", "cp foo /usr/bin/lib/zed/x.so  # NEVER"),
        ("double_slash_bin_lib", "cp foo /usr/bin//lib/zed/x.so"),
        ("dot_segment_bin_lib", "cp foo /usr/bin/./lib/zed/x.so"),
        ("bindir_var_lib", "cp foo ${BINDIR}/lib/zed/x.so"),
        ("out_bin_double_slash_lib", 'cp foo "$out/bin//lib/zed/x.so"'),
    ):
        e_case: list[str] = []
        assert_no_forbidden_bin_lib_install(bad_line, label_case, e_case)
        if not e_case:
            scan_errs.append(f"failed to catch {label_case}: {bad_line}")
    results.append(CheckResult("selftest_bin_lib_manifest_scanner", not scan_errs, ["Manifest scanner catches bin/lib installs (incl. #NEVER, bin//lib, bin/./lib, ${BINDIR}/lib) and ignores negative guards"], scan_errs))

    p70_errs: list[str] = []
    if not is_disabled_if(False) or not is_disabled_if("false") or not is_disabled_if("${{ false }}"):
        p70_errs.append("is_disabled_if failed to detect false")
    wv_errs: list[str] = []
    assert_wasm_validate_unbypassed('true || wasm-validate "dist/out/zedc-wasm32-wasi.wasm"', ['"dist/out/zedc-wasm32-wasi.wasm"'], "selftest", wv_errs)
    if not wv_errs:
        p70_errs.append("assert_wasm_validate_unbypassed failed to reject 'true || wasm-validate'")
    if strip_nix_comments('# "$out/bin/zedc"\n/* "$out/lib/zed/backends" */\n').strip():
        p70_errs.append("strip_nix_comments failed to strip comments")
    results.append(CheckResult("selftest_p70_yaml_comment_wasm_guards", not p70_errs, ["P70 guards reject if:false, true||wasm-validate, and commented-out manifests"], p70_errs))

    return results


def run_all_checks(repo_root: Path, version: str, include_self_test: bool) -> list[CheckResult]:
    results: list[CheckResult] = []
    if include_self_test:
        results.extend(run_self_tests())

    with tempfile.TemporaryDirectory(prefix="zed_verify_16ch_") as td:
        tmp_dir = Path(td)
        rendered_dir, render_errs = render_manifests_to_temp(repo_root, version, tmp_dir)
        results.append(
            CheckResult(
                "render_channel_manifests",
                not render_errs,
                [f"Rendered all channel templates for v{version} with zero unexpanded placeholders"],
                render_errs,
            )
        )
        if render_errs:
            return results

        results.append(check_ch01_github_release_deb_rpm(repo_root, tmp_dir))
        results.append(check_ch02_oci_docker(repo_root))
        results.append(check_ch03_homebrew(rendered_dir))
        results.append(check_ch04_scoop(rendered_dir))
        results.append(check_ch05_universal_installers(repo_root, tmp_dir, version))
        results.append(check_ch06_setup_zed_action(repo_root))
        results.append(check_ch07_mise_asdf(repo_root, tmp_dir, version))
        results.append(check_ch08_winget(repo_root))
        results.append(check_ch09_omarchy_arch_aur(repo_root, rendered_dir, tmp_dir, version))
        results.append(check_ch10_fedora_copr_rpm(rendered_dir))
        results.append(check_ch11_npm(repo_root, tmp_dir, version))
        results.append(check_ch12_pypi_wheels(repo_root, tmp_dir, version))
        results.append(check_ch13_chocolatey(rendered_dir))
        results.append(check_ch14_15_vscode_openvsx(repo_root))
        results.append(check_ch16_docs_playground(repo_root))
        results.append(check_extra_nix_flake(repo_root))
        results.append(check_extra_unregistered_channels(repo_root))
        results.append(check_pillar3_wasi_release_job_p48(repo_root, tmp_dir, version))
        results.append(check_pillar4_zero_zedlang_branding(repo_root))
        results.append(check_pillar5_macos_jit_adhoc_zero_xcode(repo_root, tmp_dir))

    return results


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify all 16 ZedPL packaging channels (static + dry-run).")
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Path to ZedPL/zedc repository root",
    )
    parser.add_argument("--version", default="0.9.1", help="SemVer version for manifest rendering dry-runs")
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON report to stdout")
    parser.add_argument("--self-test", action="store_true", help="Include RED-then-GREEN validator self-tests")
    args = parser.parse_args(argv)

    results = run_all_checks(args.repo_root.resolve(), args.version, args.self_test)
    passed = sum(1 for r in results if r.passed)
    failed = len(results) - passed

    if args.as_json:
        payload = {
            "version": args.version,
            "passed": passed,
            "failed": failed,
            "total": len(results),
            "checks": [
                {"name": r.name, "passed": r.passed, "details": r.details, "errors": r.errors}
                for r in results
            ],
        }
        print(json.dumps(payload, indent=2))
    else:
        for r in results:
            status = "PASS" if r.passed else "FAIL"
            summary = "; ".join(r.details) if r.passed else "; ".join(r.errors)
            print(f"[{status}] {r.name}: {summary}")
        print(f"\nSUMMARY: {passed}/{len(results)} checks passed ({failed} failed)")

    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
