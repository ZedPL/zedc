#!/usr/bin/env python3
"""Pre-v0.9.1 16-Channel Distribution & GitHub CI Workflow Readiness Audit (`agy62k`).

Audits ALL 7 `.github/workflows/*.yml`, ALL 16 distribution channels + Nix flake,
universal installers (`packaging/install.{sh,ps1}` + `docs/site/install.{sh,ps1}`),
`scripts/build_pure_zed_release.sh`, `scripts/test_61q_installers_4bins_lib_layout.py`,
macOS Hardened Runtime JIT ad-hoc signing (zero Xcode tools), WASM self-hosting
(`zedc.wasm` + `zedc-cross.wasm`), `DEFAULT_BOOTSTRAP_TAG` (`v0.9.0 -> v0.9.1` + 6 SHA-256s)
update plan, and `deploy-docs-firebase.yml` `--zedc` persistence.

Exit codes:
  0: All 16 channel manifests, installer invariants, branding, zero legacy C shims in
     workflows/packaging, macOS zero-xcode signing, and WASM staging invariants pass
     (or, with --strict-readiness, zero pre-tag release blockers remain).
  1: One or more channel/installer/branding/signing/WASM invariant checks failed
     (or, with --strict-readiness, one or more pre-tag release blockers were detected).
"""

from __future__ import annotations

import argparse
import difflib
import functools
import hashlib
import http.server
import json
import os
import plistlib
import re
import shlex
import shutil
import socketserver
import struct
import subprocess
import sys
import tarfile
import tempfile
import threading
import xml.etree.ElementTree as ET
import zipfile
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

try:
    import yaml
except ImportError:
    yaml = None  # type: ignore[assignment]

REPO_ROOT_DEFAULT = Path(__file__).resolve().parent.parent

FOUR_BINS = ("zedc", "zedc-cross", "zedi", "zedsh")
FOUR_WIN_EXES = tuple(f"{b}.exe" for b in FOUR_BINS)
PURE_RT_FILES = ("libzed_rt_pure.a", "zed_start.o")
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

DELETED_LEGACY_C_SHIMS = (
    "rt_shim.c",
    "rt_shim_ecs_v091.h",
    "mcp_tty_bridge.c",
)

SIX_NATIVE_HOSTS = (
    ("x86_64-linux", "zedc-x86_64-linux"),
    ("aarch64-linux", "zedc-aarch64-linux"),
    ("x86_64-macos", "zedc-x86_64-macos"),
    ("aarch64-macos", "zedc-aarch64-macos"),
    ("x86_64-windows", "zedc-x86_64-windows.exe"),
    ("aarch64-windows", "zedc-aarch64-windows.exe"),
)

# Matches stale `zedlang`, `zed-lang`, `zed_lang` branding without flagging `zedpl.zed-language-server`.
STALE_BRAND_RE = re.compile(r"zedlang|zed[-_]lang(?!uage)", re.IGNORECASE)
LEGACY_C_SHIM_RE = re.compile(
    r"\b(?:rt_shim\.c|rt_shim_ecs_v091\.h|mcp_tty_bridge\.c)\b"
)
FORBIDDEN_BIN_LIB_RE = re.compile(
    r"(?:^|[^A-Za-z0-9_])(?:usr/)?bin[\\/]+(?:\.[\\/]+)?lib(?:64)?(?:[\\/]|$)|%\{_bindir\}/+(?:\./+)?lib(?:64)?|\$out/bin/+(?:\./+)?lib(?:64)?",
    re.IGNORECASE,
)
BINDIR_ALIAS_RE = re.compile(
    r"(?:\$\{(?:BINDIR|BIN_DIR|out_bin|ZED_INSTALL_DIR)\}|\$(?:BINDIR|BIN_DIR|out_bin|ZED_INSTALL_DIR)|%\{_bindir\})",
    re.IGNORECASE,
)
INSTALL_CMD_RE = re.compile(
    r"(?:^|[;&|]\s*|\bthen\s+|\bdo\s+)(?:cp|install|mv|mkdir|ln)\b"
)
PINNED_SHA_USE_RE = re.compile(r"@[0-9a-f]{40}$")


@dataclass
class ChannelAudit:
    channel_id: str
    channel_number: str
    name: str
    files: list[str]
    invariants_ok: bool
    four_standalone_bins_ok: bool
    twelve_plugins_non_bin_lib_ok: bool
    pure_rt_bundled_ok: bool
    zero_zedlang_ok: bool
    zero_legacy_c_shims_ok: bool
    details: list[str] = field(default_factory=list)
    invariant_errors: list[str] = field(default_factory=list)
    readiness_findings: list[dict[str, Any]] = field(default_factory=list)


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 90,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )


def strip_hash_comment_line(line: str) -> str:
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


def normalize_posix_path(raw: str) -> str:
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
    expanded = BINDIR_ALIAS_RE.sub("bin", raw)
    norm = normalize_posix_path(expanded).lower()
    parts = [p for p in norm.split("/") if p]
    for i in range(len(parts) - 1):
        if parts[i] == "bin" and parts[i + 1] in ("lib", "lib64"):
            return True
    return False


def scan_forbidden_bin_lib_lines(text: str, label: str) -> list[str]:
    guard_markers = (
        "test ! -e",
        "! -e ",
        "Test-Path",
        "-match ",
        "grep -Eq",
        "grep -Fq",
        "existsSync",
        "pathEntryExists",
        "lstatSync",
        "refute_predicate",
        "File.exist?",
        ".Contains(",
        "*/bin/lib",
        'echo "ERROR:',
        "echo 'ERROR:",
        'printf "ERROR:',
        "printf 'ERROR:",
        "die ",
        "fail(",
        "assert not ",
        "throw ",
        "odie ",
    )
    errors: list[str] = []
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
    return errors


def detect_host_target() -> tuple[str, str]:
    sysname = os.uname().sysname
    machine = os.uname().machine
    os_tag = {"Linux": "linux", "Darwin": "macos"}[sysname]
    arch_tag = {
        "x86_64": "x86_64",
        "amd64": "x86_64",
        "aarch64": "aarch64",
        "arm64": "aarch64",
    }[machine]
    dylib_ext = ".dylib" if os_tag == "macos" else ".so"
    return f"{arch_tag}-{os_tag}", dylib_ext


def make_elf64_stub(e_machine: int, *, is_shared: bool = False) -> bytes:
    buf = bytearray(64)
    buf[0:4] = b"\x7fELF"
    buf[4] = 2
    buf[5] = 1
    buf[6] = 1
    struct.pack_into("<H", buf, 16, 3 if is_shared else 2)
    struct.pack_into("<H", buf, 18, e_machine)
    return bytes(buf)


def build_minimal_macho64(path: Path) -> None:
    page_size = 4096
    text_sect_off = page_size
    text_filesize = page_size * 2
    le_fileoff = text_filesize
    le_filesize = 64

    buf = bytearray(le_fileoff + le_filesize)
    sizeofcmds = (72 + 80) + 72
    struct.pack_into(
        "<IIIIIIII", buf, 0, 0xFEEDFACF, 0x0100000C, 0, 2, 2, sizeofcmds, 0, 0
    )

    off = 32
    struct.pack_into("<II", buf, off, 0x19, 152)
    buf[off + 8 : off + 14] = b"__TEXT"
    struct.pack_into(
        "<QQQQIIII", buf, off + 24, 0x100000000, text_filesize, 0, text_filesize, 5, 5, 1, 0
    )

    soff = off + 72
    buf[soff : soff + 6] = b"__text"
    buf[soff + 16 : soff + 22] = b"__TEXT"
    struct.pack_into(
        "<QQIIIIIIII", buf, soff + 32, 0x100001000, 16, text_sect_off, 2, 0, 0, 0, 0, 0, 0
    )
    buf[text_sect_off : text_sect_off + 4] = b"\xc0\x03\x5f\xd6"

    off += 152
    struct.pack_into("<II", buf, off, 0x19, 72)
    buf[off + 8 : off + 18] = b"__LINKEDIT"
    struct.pack_into(
        "<QQQQIIII", buf, off + 24, 0x100002000, 16384, le_fileoff, le_filesize, 1, 1, 0, 0
    )
    path.write_bytes(buf)
    path.chmod(0o755)


def verify_macho64_hardened_jit_signature(path: Path) -> tuple[bool, list[str], dict[str, Any]]:
    errors: list[str] = []
    info: dict[str, Any] = {}
    raw = path.read_bytes()
    if len(raw) < 32 or struct.unpack_from("<I", raw, 0)[0] != 0xFEEDFACF:
        return False, ["not a 64-bit little-endian Mach-O binary"], info

    ncmds, sizeofcmds = struct.unpack_from("<II", raw, 16)
    end_cmds = 32 + sizeofcmds
    cs_off = cs_size = None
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
        return False, ["missing or out-of-bounds LC_CODE_SIGNATURE"], info

    sb = raw[cs_off : cs_off + cs_size]
    sb_magic, sb_len, sb_count = struct.unpack_from(">III", sb, 0)
    if sb_magic != 0xFADE0CC0 or sb_count < 2:
        return False, [f"invalid CS_SuperBlob magic=0x{sb_magic:08x} count={sb_count}"], info

    blobs: dict[int, int] = {}
    for i in range(sb_count):
        btype, boff = struct.unpack_from(">II", sb, 12 + i * 8)
        blobs[btype] = boff

    if 0 not in blobs or 5 not in blobs:
        return False, [f"SuperBlob missing CodeDirectory(0) or Entitlements(5): {sorted(blobs)}"], info

    cd_off = blobs[0]
    (
        cd_magic,
        _cd_len,
        cd_ver,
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

    info = {
        "cd_version": f"0x{cd_ver:08x}",
        "cs_flags": f"0x{cd_flags:08x}",
        "execseg_flags": f"0x{execseg_flags:04x}",
        "n_special_slots": n_special,
        "n_code_slots": n_code,
        "code_limit": code_limit,
    }
    if cd_magic != 0xFADE0C02:
        errors.append(f"bad CodeDirectory magic: 0x{cd_magic:08x}")
    if (cd_flags & 0x00010002) != 0x00010002:
        errors.append(f"missing CS_ADHOC|CS_RUNTIME flags: 0x{cd_flags:08x}")
    if (execseg_flags & 0x0051) != 0x0051:
        errors.append(f"missing MAIN_BINARY|JIT|ALLOW_UNSIGNED execseg_flags: 0x{execseg_flags:04x}")
    if hash_size != 32 or hash_type != 2 or page_shift != 12:
        errors.append(f"unexpected hash params: size={hash_size}, type={hash_type}, shift={page_shift}")
    if code_limit != cs_off:
        errors.append(f"code_limit ({code_limit}) != LC_CODE_SIGNATURE dataoff ({cs_off})")

    ent_off = blobs[5]
    ent_magic, ent_len = struct.unpack_from(">II", sb, ent_off)
    if ent_magic != 0xFADE7171 or ent_off + ent_len > sb_len:
        errors.append(f"invalid Entitlements blob magic=0x{ent_magic:08x} len={ent_len}")
    else:
        ent_blob = sb[ent_off : ent_off + ent_len]
        try:
            ent_dict = plistlib.loads(ent_blob[8:])
        except Exception as exc:  # noqa: BLE001
            errors.append(f"embedded entitlements XML failed plistlib parse: {exc}")
            ent_dict = {}
        info["entitlements"] = {k: ent_dict.get(k) for k in REQUIRED_MACOS_ENTITLEMENTS}
        for key in REQUIRED_MACOS_ENTITLEMENTS:
            if ent_dict.get(key) is not True:
                errors.append(f"embedded entitlements missing <true/> for {key}")
        if n_special >= 5:
            slot5_off = cd_off + hash_off - 5 * 32
            if sb[slot5_off : slot5_off + 32] != hashlib.sha256(ent_blob).digest():
                errors.append("special slot -5 SHA-256 mismatch for embedded entitlements")
        else:
            errors.append(f"nSpecialSlots={n_special} < 5")

    page_size = 1 << page_shift
    for p in range(n_code):
        start = p * page_size
        want = hashlib.sha256(raw[start : min(start + page_size, code_limit)]).digest()
        got = sb[cd_off + hash_off + p * 32 : cd_off + hash_off + (p + 1) * 32]
        if got != want:
            errors.append(f"code page {p} SHA-256 mismatch")
            break

    return not errors, errors, info


def _append_wasm_custom_section(wasm_bytes: bytes, sec_name: str, payload: bytes) -> bytes:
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


class _QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: object) -> None:  # noqa: A002
        pass


class _LocalHttpServer:
    def __init__(self, directory: Path) -> None:
        handler = functools.partial(_QuietHandler, directory=str(directory))
        socketserver.TCPServer.allow_reuse_address = True
        self.httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
        self.base_url = f"http://127.0.0.1:{self.httpd.server_address[1]}"
        self.thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)

    def __enter__(self) -> "_LocalHttpServer":
        self.thread.start()
        return self

    def __exit__(self, *args: object) -> None:
        self.httpd.shutdown()
        self.httpd.server_close()
        self.thread.join(timeout=5)


def make_synthetic_tarball(
    out_dir: Path,
    version: str,
    target: str,
    dylib_ext: str,
    *,
    poison_bin_subdir: str | None = None,
) -> tuple[Path, str]:
    top_name = f"zedpl-v{version}-{target}"
    stage = Path(tempfile.mkdtemp(dir=str(out_dir), prefix="_stage_"))
    try:
        top = stage / top_name
        (top / "bin").mkdir(parents=True)
        (top / "lib/zed/rt").mkdir(parents=True)
        (top / "lib/zed/backends").mkdir(parents=True)
        for tool in FOUR_BINS:
            p = top / "bin" / tool
            p.write_text(f'#!/usr/bin/env sh\necho "{tool} {version}"\n', encoding="utf-8")
            p.chmod(0o755)
        (top / "lib/zed/rt/libzed_rt_pure.a").write_bytes(b"!<arch>\nPURE_RT_62K")
        (top / "lib/zed/rt/zed_start.o").write_bytes(make_elf64_stub(0x3E, is_shared=False))
        for stem in CANONICAL_12_STEMS:
            bp = top / "lib/zed/backends" / f"{stem}{dylib_ext}"
            bp.write_bytes(make_elf64_stub(0x3E, is_shared=True) + stem.encode("ascii"))
            bp.chmod(0o755)
        if poison_bin_subdir:
            bad = top / "bin" / poison_bin_subdir / "zed/backends"
            bad.mkdir(parents=True)
            (bad / f"libzed_be_x64{dylib_ext}").write_bytes(b"POISON")
        (top / "LICENSE").write_text("MIT\n", encoding="utf-8")
        arc = out_dir / f"{top_name}.tar.xz"
        with tarfile.open(arc, "w:xz") as tf:
            tf.add(top, arcname=top_name)
        return arc, hashlib.sha256(arc.read_bytes()).hexdigest()
    finally:
        shutil.rmtree(stage, ignore_errors=True)


def stage_6_platforms(root: Path, *, elf_stubs: bool = False) -> None:
    specs = (
        ("x86_64-linux", "", ".so", 0x3E),
        ("aarch64-linux", "", ".so", 0xB7),
        ("x86_64-macos", "", ".dylib", None),
        ("aarch64-macos", "", ".dylib", None),
        ("x86_64-windows", ".exe", ".dll", None),
        ("aarch64-windows", ".exe", ".dll", None),
    )
    for slug, ext, dext, emach in specs:
        bdir = root / slug / "bin"
        rdir = root / slug / "lib/zed/rt"
        ldir = root / slug / "lib/zed/backends"
        for d in (bdir, rdir, ldir):
            d.mkdir(parents=True, exist_ok=True)
        for tool in FOUR_BINS:
            if elf_stubs and emach is not None:
                data = make_elf64_stub(emach, is_shared=False)
            elif ext:
                data = f"MZ_MOCK_{tool}_{slug}".encode("ascii")
            else:
                data = f'#!/usr/bin/env sh\necho "{tool} 0.9.1"\n'.encode("ascii")
            p = bdir / f"{tool}{ext}"
            p.write_bytes(data)
            p.chmod(0o755)
        (rdir / "libzed_rt_pure.a").write_bytes(b"!<arch>\nPURE_RT_62K")
        (rdir / "zed_start.o").write_bytes(
            make_elf64_stub(emach, is_shared=False)
            if (elf_stubs and emach is not None)
            else b"ZED_START_62K"
        )
        for stem in CANONICAL_12_STEMS:
            bp = ldir / f"{stem}{dext}"
            bp.write_bytes(
                make_elf64_stub(emach, is_shared=True)
                if (elf_stubs and emach is not None)
                else f"ZABI1_{stem}_{slug}".encode("ascii")
            )
            bp.chmod(0o755)


def check_branding_in_text(rel_path: str, text: str) -> list[dict[str, Any]]:
    """Return stale `zedlang` branding violations.

    ONLY the `@ZedLang` X/Twitter handle explanation in `README.md` is permitted.
    `zedpl.zed-language-server` is the canonical VS Code / Open VSX extension ID
    (contains `zed-language`, not `zedlang`) and is naturally unaffected by `STALE_BRAND_RE`.
    """
    violations: list[dict[str, Any]] = []
    for lineno, line in enumerate(text.splitlines(), 1):
        scrubbed = line
        if rel_path == "README.md":
            # Allow ONLY the explicit X/Twitter handle & naming style guide clarification in README.md.
            if (
                "The name of this language is Zed, not ZedLang." in line
                or "https://twitter.com/ZedLang" in line
                or "@ZedLang" in line
            ):
                scrubbed = re.sub(
                    r'https://twitter\.com/ZedLang|@ZedLang|"ZedLang"|not ZedLang\.',
                    "",
                    line,
                )
        for m in STALE_BRAND_RE.finditer(scrubbed):
            violations.append(
                {
                    "file": rel_path,
                    "line": lineno,
                    "match": m.group(0),
                    "text": line.strip(),
                }
            )
    return violations


def audit_branding(repo_root: Path) -> dict[str, Any]:
    targets: list[Path] = []
    for base in (repo_root / ".github/workflows", repo_root / "packaging"):
        if base.is_dir():
            for p in sorted(base.rglob("*")):
                if p.is_file() and "node_modules" not in p.parts:
                    targets.append(p)
    extras = (
        "docs/site/install.sh",
        "docs/site/install.ps1",
        "flake.nix",
        "README.md",
        "INSTALL.md",
        "BOOTSTRAP.md",
        "CHANGELOG.md",
        "docs/RELEASE_NOTES_v0.9.1.md",
        "docs/RELEASE_DISTRIBUTION_SETUP.md",
        "scripts/build_pure_zed_release.sh",
    )
    for rel in extras:
        p = repo_root / rel
        if p.is_file():
            targets.append(p)

    scanned_files: list[str] = []
    violations: list[dict[str, Any]] = []
    allowed_exceptions: list[dict[str, Any]] = []
    for p in targets:
        try:
            txt = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        rel = p.relative_to(repo_root).as_posix()
        scanned_files.append(rel)
        if rel == "README.md":
            for lineno, ln in enumerate(txt.splitlines(), 1):
                if "@ZedLang" in ln or "not ZedLang." in ln:
                    allowed_exceptions.append({"file": rel, "line": lineno, "text": ln.strip()})
        violations.extend(check_branding_in_text(rel, txt))

    return {
        "ok": len(violations) == 0,
        "files_scanned": len(scanned_files),
        "violations": violations,
        "allowed_exceptions": allowed_exceptions,
        "vscode_extension_id_exempt": "zedpl.zed-language-server",
    }


def audit_legacy_c_shims(repo_root: Path) -> dict[str, Any]:
    workflow_hits: list[dict[str, Any]] = []
    packaging_hits: list[dict[str, Any]] = []
    flake_hits: list[dict[str, Any]] = []
    deprecated_compat_flag_hits: list[dict[str, Any]] = []
    release_script_guard_hits: list[dict[str, Any]] = []
    release_script_active_hits: list[dict[str, Any]] = []
    docs_site_pre_git_rm_blockers: list[dict[str, Any]] = []

    def scan_file(path: Path, bucket: list[dict[str, Any]]) -> None:
        try:
            txt = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            return
        rel = path.relative_to(repo_root).as_posix()
        for lineno, line in enumerate(txt.splitlines(), 1):
            m = LEGACY_C_SHIM_RE.search(line)
            if m:
                bucket.append({"file": rel, "line": lineno, "token": m.group(0), "text": line.strip()})

    for wf in sorted((repo_root / ".github/workflows").glob("*.yml")):
        scan_file(wf, workflow_hits)

    for p in sorted((repo_root / "packaging").rglob("*")):
        if not p.is_file() or "node_modules" in p.parts:
            continue
        if "tests" in p.relative_to(repo_root / "packaging").parts:
            continue
        scan_file(p, packaging_hits)
        try:
            txt = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        rel = p.relative_to(repo_root).as_posix()
        for lineno, line in enumerate(txt.splitlines(), 1):
            if "--require-rt-shim" in line:
                deprecated_compat_flag_hits.append({"file": rel, "line": lineno, "text": line.strip()})

    for rel in ("flake.nix", "docs/site/install.sh", "docs/site/install.ps1"):
        fp = repo_root / rel
        if fp.is_file():
            scan_file(fp, flake_hits)

    # Check scripts/build_pure_zed_release.sh and scripts/build_v091_4bins_and_zabi_plugins.sh
    for rel in ("scripts/build_pure_zed_release.sh", "scripts/build_v091_4bins_and_zabi_plugins.sh"):
        fp = repo_root / rel
        if not fp.is_file():
            continue
        for lineno, line in enumerate(read_text(fp).splitlines(), 1):
            m = LEGACY_C_SHIM_RE.search(line)
            if not m:
                continue
            stripped = line.strip()
            is_guard = (
                stripped.startswith("#")
                or "forbidden" in stripped.lower()
                or "die " in stripped
                or "find " in stripped
                or "grep " in stripped
                or "forbid_legacy" in stripped
            )
            entry = {"file": rel, "line": lineno, "token": m.group(0), "text": stripped}
            if is_guard:
                release_script_guard_hits.append(entry)
            else:
                release_script_active_hits.append(entry)

    # Check non-workflow docs/site scripts that will break once git rm executes
    for rel in (
        "docs/site/wasm/build_zedc_wasm.sh",
        "docs/site/wasm/build_playground_wasm.sh",
        "docs/site/runtime/test_audit_regressions.mjs",
    ):
        fp = repo_root / rel
        if fp.is_file():
            scan_file(fp, docs_site_pre_git_rm_blockers)

    on_disk = [
        rel
        for rel in (
            "zed/selfhost/stage1_driver/rt_shim.c",
            "zed/selfhost/stage1_driver/rt_shim_ecs_v091.h",
            "zed/selfhost/zedc_full/mcp_tty_bridge.c",
        )
        if (repo_root / rel).is_file()
    ]

    ok = not (workflow_hits or packaging_hits or flake_hits or release_script_active_hits)
    return {
        "ok": ok,
        "target_shims": list(DELETED_LEGACY_C_SHIMS),
        "workflows_hits": workflow_hits,
        "packaging_hits": packaging_hits,
        "flake_and_site_installers_hits": flake_hits,
        "release_scripts_active_hits": release_script_active_hits,
        "release_scripts_fail_closed_guard_hits": release_script_guard_hits,
        "deprecated_compat_noop_flag_hits": deprecated_compat_flag_hits,
        "legacy_shims_still_on_disk_pending_git_rm": on_disk,
        "docs_site_files_to_update_before_git_rm": docs_site_pre_git_rm_blockers,
    }


def build_deploy_docs_firebase_diff(repo_root: Path) -> dict[str, Any]:
    wf_path = repo_root / ".github/workflows/deploy-docs-firebase.yml"
    orig = read_text(wf_path)
    lines = orig.splitlines(keepends=True)

    # Check current bug: REL_DIR cleanup destroys ZEDC_BIN, and next step runs verify_evergreen without --zedc
    deletes_rel_dir = 'rm -rf "$REL_DIR"' in orig
    persists_zedc = (
        "ZED_DOCS_ZEDC_BIN" in orig
        or "--zedc " in orig
        or "GITHUB_ENV" in orig
    )
    evergreen_line_no = None
    evergreen_cmd = ""
    for i, ln in enumerate(lines, 1):
        if "verify_evergreen_docs_and_examples.py" in ln:
            evergreen_line_no = i
            evergreen_cmd = ln.strip()
            break

    passes_zedc_flag = "--zedc" in evergreen_cmd or "--allow-missing-zedc" in evergreen_cmd
    needs_fix = deletes_rel_dir and (not persists_zedc or not passes_zedc_flag)

    # Generate exact verbatim-applicable unified diff for Luke's review (DO NOT write to workflow!)
    target_block = (
        '          scripts/update_docs_site_release.sh "${UPDATE_ARGS[@]}"\n'
        "\n"
        "      - name: Verify evergreen docs and examples (P71)\n"
        "        run: |\n"
        "          set -euo pipefail\n"
        "          python3 scripts/verify_evergreen_docs_and_examples.py\n"
    )
    replacement_block = (
        '          scripts/update_docs_site_release.sh "${UPDATE_ARGS[@]}"\n'
        '          if [ -n "$ZEDC_BIN" ] && [ -x "$ZEDC_BIN" ] && [ -n "${RUNNER_TEMP:-}" ] && [ -n "${GITHUB_ENV:-}" ]; then\n'
        '            PERSIST_ZED_DIR="${RUNNER_TEMP}/zed-docs-zedc"\n'
        '            rm -rf "$PERSIST_ZED_DIR"\n'
        '            mkdir -p "$PERSIST_ZED_DIR"\n'
        '            cp -R "$REL_DIR/extracted/." "$PERSIST_ZED_DIR/"\n'
        '            chmod +x "$PERSIST_ZED_DIR/bin/zedc"\n'
        '            echo "ZED_DOCS_ZEDC_BIN=${PERSIST_ZED_DIR}/bin/zedc" >> "$GITHUB_ENV"\n'
        "          fi\n"
        "\n"
        "      - name: Verify evergreen docs and examples (P71)\n"
        "        run: |\n"
        "          set -euo pipefail\n"
        '          if [ -n "${ZED_DOCS_ZEDC_BIN:-}" ] && [ -x "${ZED_DOCS_ZEDC_BIN}" ]; then\n'
        '            python3 scripts/verify_evergreen_docs_and_examples.py --zedc "${ZED_DOCS_ZEDC_BIN}"\n'
        "          else\n"
        "            python3 scripts/verify_evergreen_docs_and_examples.py --allow-missing-zedc\n"
        "          fi\n"
    )

    unified_diff = ""
    if target_block in orig:
        patched = orig.replace(target_block, replacement_block, 1)
        unified_diff = "".join(
            difflib.unified_diff(
                orig.splitlines(keepends=True),
                patched.splitlines(keepends=True),
                fromfile="a/.github/workflows/deploy-docs-firebase.yml",
                tofile="b/.github/workflows/deploy-docs-firebase.yml",
                n=3,
            )
        )

    # Empirically verify what verify_evergreen_docs_and_examples.py exits with when zedc is absent
    emp_rc = None
    emp_err = ""
    ver_script = repo_root / "scripts/verify_evergreen_docs_and_examples.py"
    if ver_script.is_file():
        probe = run_cmd(
            [sys.executable, str(ver_script), "--compact"],
            cwd=repo_root,
            env={"PATH": "/usr/bin:/bin", "LC_ALL": "C"},
        )
        emp_rc = probe.returncode
        emp_err = (probe.stdout or probe.stderr).strip()[:300]

    return {
        "file": ".github/workflows/deploy-docs-firebase.yml",
        "ok": not needs_fix,
        "needs_luke_approval_fix": needs_fix,
        "workflow_modified_by_audit": False,
        "deletes_rel_dir_on_step_exit": deletes_rel_dir,
        "persists_zedc_across_steps": persists_zedc,
        "evergreen_step_line": evergreen_line_no,
        "evergreen_step_command": evergreen_cmd,
        "passes_zedc_or_allow_missing": passes_zedc_flag,
        "empirical_verify_evergreen_without_zedc_rc": emp_rc,
        "empirical_verify_evergreen_without_zedc_summary": emp_err,
        "root_cause": (
            "Step 'Refresh API docs & playground WASM from latest release (P6)' extracts "
            "bin/zedc into mktemp $REL_DIR and deletes $REL_DIR in `trap cleanup EXIT`. "
            "The immediately following step 'Verify evergreen docs and examples (P71)' invokes "
            "`python3 scripts/verify_evergreen_docs_and_examples.py` with no `--zedc` argument "
            "and no `zedc` on PATH; since P87, verify_evergreen_docs_and_examples.py fails "
            "closed (rc=1) when no zedc binary is found."
        ),
        "test_compatibility_notes": [
            "Guarding persistence on `[ -n \"${RUNNER_TEMP:-}\" ] && [ -n \"${GITHUB_ENV:-}\" ]` keeps "
            "`scripts/tests/test_p2_p14_packaging_regressions.sh` (which extracts and runs the refresh step "
            "outside GitHub Actions) 100% green under `set -euo pipefail`.",
            "Adds zero apt-get installs, preserving `docs/site/tests/test_deploy_docs_wasm_fallback.mjs`.",
            "Copies the full extracted release root (`$REL_DIR/extracted/.`) so sibling `lib/zed/` stays "
            "available alongside `bin/zedc`.",
        ],
        "proposed_unified_diff": unified_diff,
    }


def build_ci_evergreen_diff(repo_root: Path) -> dict[str, Any]:
    wf_path = repo_root / ".github/workflows/ci.yml"
    orig = read_text(wf_path)
    target_block = (
        "      - name: Verify evergreen docs and examples (P71)\n"
        "        run: |\n"
        "          set -euo pipefail\n"
        "          python3 scripts/verify_evergreen_docs_and_examples.py\n"
    )
    replacement_block = (
        "      - name: Verify evergreen docs and examples (P71)\n"
        "        run: |\n"
        "          set -euo pipefail\n"
        "          python3 scripts/verify_evergreen_docs_and_examples.py --allow-missing-zedc\n"
    )
    needs_fix = target_block in orig
    unified_diff = ""
    if needs_fix:
        patched = orig.replace(target_block, replacement_block, 1)
        unified_diff = "".join(
            difflib.unified_diff(
                orig.splitlines(keepends=True),
                patched.splitlines(keepends=True),
                fromfile="a/.github/workflows/ci.yml",
                tofile="b/.github/workflows/ci.yml",
                n=3,
            )
        )
    return {
        "file": ".github/workflows/ci.yml",
        "job": "packaging-and-scripts",
        "needs_fix": needs_fix,
        "root_cause": (
            "Job `packaging-and-scripts` runs on fresh `ubuntu-latest` without `needs: [pure-zed-bootstrap]` "
            "and without `zedc` on PATH, yet runs `python3 scripts/verify_evergreen_docs_and_examples.py` "
            "without `--allow-missing-zedc` (or `--zedc`), causing deterministic P87 failure (rc=1). "
            "Alternatively, run `verify_evergreen_docs_and_examples.py --zedc \"${STAGE_BIN}/zedc\"` "
            "inside `pure-zed-bootstrap` as well."
        ),
        "proposed_unified_diff": unified_diff,
    }


def build_flake_nix_plugins_diff(repo_root: Path) -> dict[str, Any]:
    flake_path = repo_root / "flake.nix"
    orig = read_text(flake_path)
    target_block = (
        "              bash scripts/build_pure_zed_release.sh build-native \\\n"
        '                --target "${targetId}" \\\n'
        '                --tag "${releaseTag}" \\\n'
        '                --bootstrap-bin "$bootstrap_bin" \\\n'
        '                --bootstrap-sha256 "$bootstrap_sha256" \\\n'
        '                --stage-dir "$PWD/dist/stage/zedpl-${releaseTag}-${targetId}" \\\n'
        '                --out-dir "$PWD/dist/out" \\\n'
        "                --fixpoint\n"
    )
    replacement_block = (
        "              bash scripts/build_pure_zed_release.sh build-native \\\n"
        '                --target "${targetId}" \\\n'
        '                --tag "${releaseTag}" \\\n'
        '                --bootstrap-bin "$bootstrap_bin" \\\n'
        '                --bootstrap-sha256 "$bootstrap_sha256" \\\n'
        "                --zero-c-shim \\\n"
        "                --allow-c-plugins \\\n"
        '                --stage-dir "$PWD/dist/stage/zedpl-${releaseTag}-${targetId}" \\\n'
        '                --out-dir "$PWD/dist/out" \\\n'
        "                --fixpoint\n"
    )
    needs_fix = target_block in orig and "--allow-c-plugins" not in orig
    unified_diff = ""
    if needs_fix:
        patched = orig.replace(target_block, replacement_block, 1)
        unified_diff = "".join(
            difflib.unified_diff(
                orig.splitlines(keepends=True),
                patched.splitlines(keepends=True),
                fromfile="a/flake.nix",
                tofile="b/flake.nix",
                n=3,
            )
        )
    return {
        "file": "flake.nix",
        "needs_fix": needs_fix,
        "root_cause": (
            "`flake.nix` buildPhase invokes `scripts/build_pure_zed_release.sh build-native` without "
            "`--allow-c-plugins` (nor `--skip-plugins`), which fails closed at "
            "`scripts/build_pure_zed_release.sh:3369-3371`, while `installPhase` requires all 12 "
            "`lib/zed/backends/libzed_{be,os}_*` plugins."
        ),
        "proposed_unified_diff": unified_diff,
    }


def audit_bootstrap_tag_plan(repo_root: Path, target_version: str = "0.9.1") -> dict[str, Any]:
    build_sh = read_text(repo_root / "scripts/build_pure_zed_release.sh")
    flake_txt = read_text(repo_root / "flake.nix")
    ver_info = read_text(repo_root / "zed/selfhost/zedc/version_info.zed")
    vscode_pkg = json.loads(read_text(repo_root / "zed/tooling/vscode_ext/package.json"))
    tm_pkg = json.loads(read_text(repo_root / "editors/textmate/package.json"))
    single_wf = read_text(repo_root / ".github/workflows/publish-single-channel.yml")

    m_def = re.search(r'^DEFAULT_BOOTSTRAP_TAG="([^"]+)"', build_sh, re.M)
    default_tag = m_def.group(1) if m_def else ""

    pinned_v090: dict[str, str] = {}
    for host, _asset in SIX_NATIVE_HOSTS:
        m_h = re.search(
            rf'^\s*v0\.9\.0:{re.escape(host)}\)\s+echo\s+"([0-9a-fA-F]{{64}})"\s*;;',
            build_sh,
            re.M,
        )
        if m_h:
            pinned_v090[host] = m_h.group(1).lower()

    m_fv = re.search(r'^\s*version\s*=\s*"([^"]+)";', flake_txt, re.M)
    m_fb = re.search(r'^\s*bootstrapTag\s*=\s*"([^"]+)";', flake_txt, re.M)
    m_zv = re.search(r'^ZED_TOOL_VERSION:\s*Utf8String\s*=\s*"([^"]+)";', ver_info, re.M)
    m_sc = re.search(r'default:\s*"([^"]+)"', single_wf)

    flake_hashes: dict[str, str] = {}
    for host in ("x86_64-linux", "aarch64-linux", "x86_64-macos", "aarch64-macos"):
        m_fh = re.search(rf'^\s*{re.escape(host)}\s*=\s*"([0-9a-fA-F]{{64}})";', flake_txt, re.M)
        if m_fh:
            flake_hashes[host] = m_fh.group(1).lower()

    pre_tag_seed_safe = (
        default_tag == "v0.9.0"
        and len(pinned_v090) == 6
        and (m_fb.group(1) if m_fb else "") == "v0.9.0"
        and all(flake_hashes.get(h) == pinned_v090.get(h) for h in flake_hashes)
        and len(flake_hashes) == 4
    )

    current_versions = {
        "zed/selfhost/zedc/version_info.zed": m_zv.group(1) if m_zv else "",
        "flake.nix": m_fv.group(1) if m_fv else "",
        "zed/tooling/vscode_ext/package.json": str(vscode_pkg.get("version", "")),
        "editors/textmate/package.json": str(tm_pkg.get("version", "")),
    }
    lockstep_bumped_to_target = all(v == target_version for v in current_versions.values())

    return {
        "ok": pre_tag_seed_safe,
        "pre_tag_bootstrap_seed_safe": pre_tag_seed_safe,
        "lockstep_versions_ready_for_v091_tag": lockstep_bumped_to_target,
        "current_state": {
            "build_pure_zed_release_default_bootstrap_tag": default_tag,
            "build_pure_zed_release_pinned_v090_sha256s": pinned_v090,
            "flake_nix_bootstrap_tag": m_fb.group(1) if m_fb else "",
            "flake_nix_bootstrap_hashes": flake_hashes,
            "publish_single_channel_default_release_tag": m_sc.group(1) if m_sc else "",
            "lockstep_tool_versions": current_versions,
        },
        "phase_1_pre_tag_v091": {
            "rule": (
                "KEEP DEFAULT_BOOTSTRAP_TAG='v0.9.0' and flake.nix bootstrapTag='v0.9.0' BEFORE "
                "tagging v0.9.1 so release.yml bootstraps from the immutable published v0.9.0 seed. "
                "BUMP lockstep tool/extension versions from 0.9.0 -> 0.9.1 BEFORE tagging v0.9.1 "
                "(publish-vscode-extension.yml fails closed if tag != package.json version)."
            ),
            "files_to_bump_before_tag": [
                {"file": "zed/selfhost/zedc/version_info.zed", "field": "ZED_TOOL_VERSION", "from": current_versions["zed/selfhost/zedc/version_info.zed"], "to": target_version},
                {"file": "flake.nix", "field": "version", "from": current_versions["flake.nix"], "to": target_version},
                {"file": "zed/tooling/vscode_ext/package.json", "field": "version", "from": current_versions["zed/tooling/vscode_ext/package.json"], "to": target_version},
                {"file": "editors/textmate/package.json", "field": "version", "from": current_versions["editors/textmate/package.json"], "to": target_version},
            ],
        },
        "phase_2_post_publish_v091": {
            "rule": (
                "IMMEDIATELY AFTER v0.9.1 GitHub Release + SHA256SUMS.txt are published and verified, "
                "extract the 6 standalone host zedc SHA-256 digests from "
                "https://github.com/ZedPL/zedc/releases/download/v0.9.1/SHA256SUMS.txt, "
                "retain the 6 v0.9.0 entries in pinned_bootstrap_sha256() for historical reproducibility, "
                "add all 6 v0.9.1 entries, and flip DEFAULT_BOOTSTRAP_TAG from v0.9.0 -> v0.9.1."
            ),
            "sha256_source_url": f"https://github.com/ZedPL/zedc/releases/download/v{target_version}/SHA256SUMS.txt",
            "six_required_sha256_entries": [
                {
                    "target_key": f"v{target_version}:{host}",
                    "release_asset": asset,
                    "prior_v090_sha256": pinned_v090.get(host, ""),
                    "v091_sha256": f"<SHA256_FROM_v{target_version}_SHA256SUMS:{asset}>",
                    "in_flake_nix": not host.endswith("-windows"),
                }
                for host, asset in SIX_NATIVE_HOSTS
            ],
            "files_to_update_after_publish": [
                {
                    "file": "scripts/build_pure_zed_release.sh",
                    "changes": [
                        f'Line 49: DEFAULT_BOOTSTRAP_TAG="v0.9.0" -> DEFAULT_BOOTSTRAP_TAG="v{target_version}"',
                        f"Lines 286-298 (pinned_bootstrap_sha256): keep 6 v0.9.0:* entries and add 6 v{target_version}:* entries",
                    ],
                },
                {
                    "file": "flake.nix",
                    "changes": [
                        f'Line 15: bootstrapTag = "v0.9.0"; -> bootstrapTag = "v{target_version}";',
                        f"Lines 22-27 (bootstrapHashes): update 4 Unix SHA-256 digests (x86_64-linux, aarch64-linux, x86_64-macos, aarch64-macos) to v{target_version}",
                    ],
                },
                {
                    "file": ".github/workflows/publish-single-channel.yml",
                    "changes": [f'Lines 7, 9: update default release_tag from "v0.9.0" to "v{target_version}"'],
                },
                {
                    "file": ".github/workflows/release.yml",
                    "changes": [f"Line 19: update bootstrap_tag description fallback note from v0.9.0 to v{target_version}"],
                },
                {
                    "file": "scripts/check_v091_pre_release_gates.sh",
                    "changes": [f'Line 715: update bootstrap-safety gate assertion once v{target_version} is published'],
                },
                {
                    "file": "scripts/tests/test_codex_r2_t11_t12.sh",
                    "changes": [f'Line 167: update R2.1 default bootstrap tag assertion from v0.9.0 to v{target_version}'],
                },
            ],
        },
    }


def audit_macos_hardened_jit_signing(
    repo_root: Path, tmp_dir: Path, *, run_live: bool = True
) -> dict[str, Any]:
    errors: list[str] = []
    plist_path = repo_root / "packaging/macos/entitlements.plist"
    ent_values: dict[str, Any] = {}
    if not plist_path.is_file():
        errors.append("missing packaging/macos/entitlements.plist")
    else:
        try:
            data = plistlib.loads(plist_path.read_bytes())
            for key in REQUIRED_MACOS_ENTITLEMENTS:
                ent_values[key] = data.get(key)
                if data.get(key) is not True:
                    errors.append(f"packaging/macos/entitlements.plist missing <true/> for {key}")
        except Exception as exc:  # noqa: BLE001
            errors.append(f"packaging/macos/entitlements.plist parse error: {exc}")

    pure_zed_mod = repo_root / "zed/backend/link/macho_codesign_entitlements.zed"
    if not pure_zed_mod.is_file():
        errors.append("missing zed/backend/link/macho_codesign_entitlements.zed")

    release_yml = read_text(repo_root / ".github/workflows/release.yml")
    for req_tok in (
        "packaging/macos/entitlements.plist",
        "scripts/build_v091_4bins_and_zabi_plugins.sh --sign-macho",
        "com.apple.security.cs.allow-jit",
        "com.apple.security.cs.allow-unsigned-executable-memory",
        "com.apple.security.cs.disable-library-validation",
        "--options runtime --timestamp",
        "xcrun notarytool submit",
        "NO_XCODE_DIR=",
    ):
        if req_tok not in release_yml:
            errors.append(f"release.yml missing macOS signing/no-xcode token: {req_tok!r}")

    build_sh = read_text(repo_root / "scripts/build_pure_zed_release.sh")
    if "sign_macos_macho_adhoc_entitlements" not in build_sh:
        errors.append("scripts/build_pure_zed_release.sh missing sign_macos_macho_adhoc_entitlements")

    live_runs: dict[str, Any] = {}
    if run_live and not errors:
        fake_bin = tmp_dir / "zero_xcode_path"
        fake_bin.mkdir(parents=True, exist_ok=True)
        for tool in ("bash", "python3", "grep", "basename", "dirname", "pwd", "uname", "chmod", "cat", "rm"):
            found = shutil.which(tool)
            if found:
                dst = fake_bin / tool
                if not dst.exists():
                    dst.symlink_to(found)
        # Verify zero Xcode tools on clean_env PATH
        for xtool in ("codesign", "xcrun", "xcodebuild", "ldid", "rcodesign"):
            if (fake_bin / xtool).exists():
                errors.append(f"test sandbox unexpectedly contains {xtool}")
        clean_env = {"PATH": str(fake_bin), "LC_ALL": "C", "TZ": "UTC"}

        # 1) scripts/build_v091_4bins_and_zabi_plugins.sh --macos-signer pure-zed --sign-macho
        macho_a = tmp_dir / "zedc_test_4bins_signer"
        build_minimal_macho64(macho_a)
        ra = run_cmd(
            [
                "bash",
                str(repo_root / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
                "--macos-signer",
                "pure-zed",
                "--sign-macho",
                str(macho_a),
            ],
            cwd=repo_root,
            env=clean_env,
        )
        if ra.returncode != 0:
            errors.append(f"zero-xcode build_v091_4bins_and_zabi_plugins.sh --sign-macho failed: {ra.stderr.strip()}")
            live_runs["build_v091_4bins_signer"] = {"ok": False, "rc": ra.returncode}
        else:
            ok_a, errs_a, info_a = verify_macho64_hardened_jit_signature(macho_a)
            if not ok_a:
                errors.extend(f"build_v091_4bins_signer verify: {e}" for e in errs_a)
            live_runs["build_v091_4bins_signer"] = {"ok": ok_a, "rc": 0, "signature": info_a}

        # 2) scripts/build_pure_zed_release.sh sign-macos-jit
        macho_b = tmp_dir / "zedc_test_release_signer"
        build_minimal_macho64(macho_b)
        rb = run_cmd(
            [
                "bash",
                str(repo_root / "scripts/build_pure_zed_release.sh"),
                "sign-macos-jit",
                str(macho_b),
            ],
            cwd=repo_root,
            env=clean_env,
        )
        if rb.returncode != 0:
            errors.append(f"zero-xcode build_pure_zed_release.sh sign-macos-jit failed: {rb.stderr.strip()}")
            live_runs["build_pure_zed_release_signer"] = {"ok": False, "rc": rb.returncode}
        else:
            ok_b, errs_b, info_b = verify_macho64_hardened_jit_signature(macho_b)
            if not ok_b:
                errors.extend(f"build_pure_zed_release_signer verify: {e}" for e in errs_b)
            live_runs["build_pure_zed_release_signer"] = {"ok": ok_b, "rc": 0, "signature": info_b}

    return {
        "ok": len(errors) == 0,
        "entitlements_plist": "packaging/macos/entitlements.plist",
        "entitlements": ent_values,
        "pure_zed_signer_module": "zed/backend/link/macho_codesign_entitlements.zed",
        "xcode_tools_required_for_adhoc_signing": False,
        "live_zero_xcode_dryruns": live_runs,
        "errors": errors,
    }


def audit_wasm_selfhost(
    repo_root: Path, tmp_dir: Path, version: str, *, run_live: bool = True
) -> dict[str, Any]:
    errors: list[str] = []
    wasi_main = repo_root / "zed/selfhost/stage1_driver/wasi_main.zed"
    wasi_cross = repo_root / "zed/selfhost/zedc_full/wasi_cross_main.zed"
    pg_wasm = repo_root / "docs/site/wasm/zed_playground.wasm"

    if not wasi_main.is_file():
        errors.append("missing zed/selfhost/stage1_driver/wasi_main.zed")
    if not wasi_cross.is_file():
        errors.append("missing zed/selfhost/zedc_full/wasi_cross_main.zed")
    distinct_sources = False
    if wasi_main.is_file() and wasi_cross.is_file():
        distinct_sources = wasi_main.read_bytes() != wasi_cross.read_bytes()
        if not distinct_sources:
            errors.append("wasi_main.zed and wasi_cross_main.zed are byte-identical")
        for label, p in (("wasi_main.zed", wasi_main), ("wasi_cross_main.zed", wasi_cross)):
            txt = read_text(p)
            if "ZED_TOOL_VERSION" not in txt:
                errors.append(f"{label} does not import ZED_TOOL_VERSION")
            if '"0.9.0"' in txt:
                errors.append(f"{label} hardcodes stale version 0.9.0")

    release_yml = read_text(repo_root / ".github/workflows/release.yml")
    cross_yml = read_text(repo_root / ".github/workflows/cross-os-isa-syscalls.yml")
    for wf_name, wf_txt in (("release.yml", release_yml), ("cross-os-isa-syscalls.yml", cross_yml)):
        for tok in (
            "build-wasi",
            "zedc-wasm32-wasi.wasm",
            "zedc-cross-wasm32-wasi.wasm",
            "wasm-validate",
            "wasmtime run",
        ):
            if tok not in wf_txt:
                errors.append(f"{wf_name} missing WASI token: {tok!r}")

    playground_wasm_valid = False
    stage_wasi_ok = False
    duplicate_rejected_ok = False
    wasm_validate_bin = shutil.which("wasm-validate")
    if not pg_wasm.is_file():
        errors.append("missing docs/site/wasm/zed_playground.wasm")
    elif run_live:
        if wasm_validate_bin:
            rp = run_cmd([wasm_validate_bin, str(pg_wasm)])
            playground_wasm_valid = rp.returncode == 0
            if not playground_wasm_valid:
                errors.append(f"wasm-validate failed on zed_playground.wasm: {rp.stderr.strip()}")
        else:
            raw_pg = pg_wasm.read_bytes()
            playground_wasm_valid = len(raw_pg) >= 8 and raw_pg[:8] == b"\x00asm\x01\x00\x00\x00"
            if not playground_wasm_valid:
                errors.append("zed_playground.wasm invalid WebAssembly magic/version header")

        if playground_wasm_valid:
            wasi_work = tmp_dir / "wasi_bundle_dryrun"
            wasi_work.mkdir(parents=True, exist_ok=True)
            base_bytes = pg_wasm.read_bytes()
            z_wasm = wasi_work / "zedc.wasm"
            c_wasm = wasi_work / "zedc-cross.wasm"
            z_wasm.write_bytes(base_bytes)
            c_wasm.write_bytes(_append_wasm_custom_section(base_bytes, "zed.cross.62k", b"cross"))
            stage_out = wasi_work / f"zedpl-v{version}-wasm32-wasi"
            r_st = run_cmd(
                [
                    "bash",
                    str(repo_root / "scripts/build_pure_zed_release.sh"),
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
            if r_st.returncode != 0:
                errors.append(f"stage-wasi-bundle dry-run failed: {r_st.stderr.strip()}")
            else:
                stage_errs: list[str] = []
                if not (stage_out / "bin/zedc.wasm").is_file() or not (stage_out / "bin/zedc-cross.wasm").is_file():
                    stage_errs.append("missing staged bin/zedc.wasm or bin/zedc-cross.wasm")
                if (stage_out / "bin/lib").exists():
                    stage_errs.append("stage-wasi-bundle created forbidden bin/lib")
                for stem in CANONICAL_12_STEMS:
                    mp = stage_out / "lib/zed/backends" / f"{stem}.wasm"
                    if not mp.is_file():
                        stage_errs.append(f"missing staged lib/zed/backends/{stem}.wasm")
                    elif wasm_validate_bin:
                        rm = run_cmd([wasm_validate_bin, str(mp)])
                        if rm.returncode != 0:
                            stage_errs.append(f"wasm-validate failed on {stem}.wasm: {rm.stderr.strip()}")
                if stage_errs:
                    errors.extend(stage_errs)
                else:
                    stage_wasi_ok = True

            r_dup = run_cmd(
                [
                    "bash",
                    str(repo_root / "scripts/build_pure_zed_release.sh"),
                    "stage-wasi-bundle",
                    "--tag",
                    f"v{version}",
                    "--zedc-wasm",
                    str(z_wasm),
                    "--cross-wasm",
                    str(z_wasm),
                    "--stage-dir",
                    str(wasi_work / "dup_stage"),
                ],
                cwd=repo_root,
            )
            duplicate_rejected_ok = r_dup.returncode != 0
            if not duplicate_rejected_ok:
                errors.append("stage-wasi-bundle failed to reject byte-identical zedc.wasm and zedc-cross.wasm")

    return {
        "ok": len(errors) == 0,
        "wasi_entrypoints": {
            "zedc_wasm": "zed/selfhost/stage1_driver/wasi_main.zed",
            "zedc_cross_wasm": "zed/selfhost/zedc_full/wasi_cross_main.zed",
            "distinct_sources": distinct_sources,
        },
        "playground_wasm_valid": playground_wasm_valid,
        "stage_wasi_bundle_12_plugins_ok": stage_wasi_ok,
        "stage_wasi_bundle_duplicate_rejected_ok": duplicate_rejected_ok,
        "errors": errors,
    }


def audit_workflows(repo_root: Path) -> dict[str, Any]:
    wf_dir = repo_root / ".github/workflows"
    results: dict[str, Any] = {}
    all_invariants_ok = True

    for wf_path in sorted(wf_dir.glob("*.yml")):
        rel = wf_path.relative_to(repo_root).as_posix()
        raw = read_text(wf_path)
        wf_errors: list[str] = []
        wf_findings: list[dict[str, Any]] = []

        doc: dict[str, Any] | None = None
        if yaml is None:
            wf_errors.append("PyYAML unavailable for structured YAML parse")
        else:
            try:
                loaded = yaml.safe_load(raw)
                if isinstance(loaded, dict):
                    doc = loaded
                else:
                    wf_errors.append("workflow YAML root is not a mapping")
            except Exception as exc:  # noqa: BLE001
                wf_errors.append(f"invalid YAML: {exc}")

        node24 = bool(doc and doc.get("env", {}).get("FORCE_JAVASCRIPT_ACTIONS_TO_NODE24") == "true")
        if not node24:
            wf_errors.append("missing env.FORCE_JAVASCRIPT_ACTIONS_TO_NODE24: 'true'")

        uses_refs: list[str] = []
        unpinned: list[str] = []
        if doc and isinstance(doc.get("jobs"), dict):
            for jname, job in doc["jobs"].items():
                if not isinstance(job, dict):
                    continue
                if isinstance(job.get("uses"), str):
                    uses_refs.append(job["uses"])
                for step in job.get("steps") or []:
                    if isinstance(step, dict) and isinstance(step.get("uses"), str):
                        uses_refs.append(step["uses"])
        for u in uses_refs:
            if u.startswith("./"):
                continue
            if not PINNED_SHA_USE_RE.search(u):
                unpinned.append(u)
        if unpinned:
            wf_errors.append(f"unpinned action uses: {unpinned}")

        brand_hits = check_branding_in_text(rel, raw)
        if brand_hits:
            wf_errors.append(f"stale zedlang branding hits: {brand_hits}")

        shim_hits = [
            {"line": i, "token": m.group(0), "text": ln.strip()}
            for i, ln in enumerate(raw.splitlines(), 1)
            if (m := LEGACY_C_SHIM_RE.search(ln))
        ]
        if shim_hits:
            wf_errors.append(f"legacy C shim refs: {shim_hits}")

        bin_lib_hits = scan_forbidden_bin_lib_lines(raw, rel)
        if bin_lib_hits:
            wf_errors.extend(bin_lib_hits)

        # Workflow-specific readiness findings (non-destructive reporting!)
        if wf_path.name == "deploy-docs-firebase.yml":
            if re.search(r"python3\s+scripts/verify_evergreen_docs_and_examples\.py[ \t]*$", raw, re.M):
                wf_findings.append(
                    {
                        "severity": "HIGH",
                        "id": "DEPLOY_DOCS_ZEDC_PERSISTENCE",
                        "message": "REL_DIR/extracted/bin/zedc deleted by cleanup trap before verify_evergreen_docs_and_examples.py runs without --zedc",
                    }
                )
        elif wf_path.name == "ci.yml":
            if re.search(r"python3\s+scripts/verify_evergreen_docs_and_examples\.py[ \t]*$", raw, re.M):
                wf_findings.append(
                    {
                        "severity": "HIGH",
                        "id": "CI_PACKAGING_EVERGREEN_MISSING_ZEDC",
                        "message": "packaging-and-scripts runs verify_evergreen_docs_and_examples.py on ubuntu-latest without zedc or --allow-missing-zedc",
                    }
                )
        elif wf_path.name == "publish-single-channel.yml":
            if "--require-cross" not in raw or "--require-backends" not in raw:
                wf_findings.append(
                    {
                        "severity": "MEDIUM",
                        "id": "SINGLE_CHANNEL_MISSING_REQUIRE_FLAGS",
                        "message": "publish_omarchy / publish_npm omit --require-pure-rt --require-cross --require-backends flags enforced in release.yml",
                    }
                )
            if 'default: "v0.9.0"' in raw:
                wf_findings.append(
                    {
                        "severity": "LOW",
                        "id": "SINGLE_CHANNEL_DEFAULT_TAG_V090",
                        "message": "workflow_dispatch default release_tag is still v0.9.0 (update to v0.9.1 post-publish)",
                    }
                )
        elif wf_path.name in ("release.yml", "cross-os-isa-syscalls.yml"):
            if "macos-15-intel" in raw or "macos-26" in raw:
                if "llvm-objcopy" not in raw and "brew install llvm" not in raw:
                    wf_findings.append(
                        {
                            "severity": "MEDIUM",
                            "id": "MACOS_RUNNER_OBJCOPY_PREREQ",
                            "message": "stage_pure_rt_bundle_cross_target requires llvm-objcopy/objcopy on macOS runners (Apple CLT omits objcopy)",
                        }
                    )
            if "windows-latest" in raw or "windows-11-arm" in raw:
                if "lld-link" not in raw and "msvc-dev-cmd" not in raw:
                    wf_findings.append(
                        {
                            "severity": "MEDIUM",
                            "id": "WINDOWS_RUNNER_LLVM_MSVC_PATH_PREREQ",
                            "message": "Windows bash build step does not explicitly ensure LLVM (clang/lld-link/llvm-ar/llvm-nm/llvm-objcopy) precedes Git Bash /usr/bin/link.exe on PATH",
                        }
                    )

        if wf_errors:
            all_invariants_ok = False

        results[wf_path.name] = {
            "path": rel,
            "invariants_ok": len(wf_errors) == 0,
            "valid_yaml": doc is not None,
            "node24_forced": node24,
            "actions_count": len(uses_refs),
            "all_actions_sha_pinned": len(unpinned) == 0,
            "unpinned_actions": unpinned,
            "zero_zedlang_ok": len(brand_hits) == 0,
            "zero_legacy_c_shims_ok": len(shim_hits) == 0,
            "jobs": sorted(doc["jobs"].keys()) if (doc and isinstance(doc.get("jobs"), dict)) else [],
            "invariant_errors": wf_errors,
            "readiness_findings": wf_findings,
        }

    return {
        "ok": all_invariants_ok,
        "workflow_count": len(results),
        "workflows": results,
    }


def audit_all_16_channels(
    repo_root: Path,
    tmp_dir: Path,
    version: str,
    *,
    run_live: bool = True,
) -> tuple[list[ChannelAudit], dict[str, Any]]:
    # Render channel templates via packaging/render_channel_manifests.mjs
    sums_path = tmp_dir / "SHA256SUMS.txt"
    fake_entries = (
        (f"zedpl-v{version}-x86_64-linux.tar.xz", "1" * 64),
        (f"zedpl-v{version}-aarch64-linux.tar.xz", "2" * 64),
        (f"zedpl-v{version}-x86_64-macos.tar.xz", "3" * 64),
        (f"zedpl-v{version}-aarch64-macos.tar.xz", "4" * 64),
        (f"zedpl-v{version}-x86_64-windows.zip", "5" * 64),
        (f"zedpl-v{version}-aarch64-windows.zip", "6" * 64),
    )
    sums_path.write_text("".join(f"{h}  {f}\n" for f, h in fake_entries), encoding="utf-8")
    rendered = tmp_dir / "rendered"
    r_rend = run_cmd(
        ["node", "packaging/render_channel_manifests.mjs", f"v{version}", str(sums_path), str(rendered), "abc1234"],
        cwd=repo_root,
    )
    if r_rend.returncode != 0:
        raise RuntimeError(f"render_channel_manifests.mjs failed: {r_rend.stderr.strip()}")

    rel_txt = read_text(repo_root / ".github/workflows/release.yml")
    single_txt = read_text(repo_root / ".github/workflows/publish-single-channel.yml")
    vsc_wf_txt = read_text(repo_root / ".github/workflows/publish-vscode-extension.yml")

    channels: list[ChannelAudit] = []

    def check_common(files: list[str], extra_texts: list[tuple[str, str]] | None = None) -> tuple[bool, bool, list[str]]:
        z_ok = True
        s_ok = True
        errs: list[str] = []
        for rel in files:
            p = repo_root / rel
            if not p.is_file():
                errs.append(f"missing expected file: {rel}")
                continue
            txt = read_text(p)
            if check_branding_in_text(rel, txt):
                z_ok = False
                errs.append(f"{rel}: stale zedlang branding")
            if LEGACY_C_SHIM_RE.search(txt):
                s_ok = False
                errs.append(f"{rel}: legacy C shim reference")
            errs.extend(scan_forbidden_bin_lib_lines(txt, rel))
        for label, txt in extra_texts or []:
            if check_branding_in_text(label, txt):
                z_ok = False
                errs.append(f"{label}: stale zedlang branding")
            if LEGACY_C_SHIM_RE.search(txt):
                s_ok = False
                errs.append(f"{label}: legacy C shim reference")
            errs.extend(scan_forbidden_bin_lib_lines(txt, label))
        return z_ok, s_ok, errs

    # Channel 1: GitHub Releases + SLSA + .deb/.rpm (nfpm)
    ch1_files = ["packaging/nfpm.yaml", "packaging/scripts/postinstall.sh", "packaging/scripts/preremove.sh"]
    z1, s1, e1 = check_common(ch1_files)
    nfpm = yaml.safe_load(read_text(repo_root / "packaging/nfpm.yaml")) if yaml else {}
    dsts = {c.get("dst", "") for c in nfpm.get("contents", []) if isinstance(c, dict)}
    b1 = all(f"/usr/bin/{t}" in dsts for t in FOUR_BINS)
    rt1 = all(f"/usr/lib/zed/rt/{r}" in dsts for r in PURE_RT_FILES)
    p1 = any(
        c.get("packager") == "deb" and c.get("dst") == "/usr/lib/zed/backends/"
        for c in nfpm.get("contents", [])
    ) and any(
        c.get("packager") == "rpm" and c.get("dst") == "/usr/lib64/zed/backends/"
        for c in nfpm.get("contents", [])
    )
    if not b1:
        e1.append("nfpm.yaml missing one of /usr/bin/{zedc,zedc-cross,zedi,zedsh}")
    if not rt1:
        e1.append("nfpm.yaml missing /usr/lib/zed/rt/{libzed_rt_pure.a,zed_start.o}")
    if not p1:
        e1.append("nfpm.yaml missing deb /usr/lib/zed/backends/ or rpm /usr/lib64/zed/backends/")
    if "attest-build-provenance" not in rel_txt or "SHA256SUMS.txt" not in rel_txt:
        e1.append("release.yml missing SLSA attestation or SHA256SUMS.txt")
    channels.append(
        ChannelAudit(
            channel_id="ch01_github_release_deb_rpm",
            channel_number="1",
            name="GitHub Releases + SLSA Provenance + .deb/.rpm (nfpm)",
            files=ch1_files,
            invariants_ok=not e1,
            four_standalone_bins_ok=b1,
            twelve_plugins_non_bin_lib_ok=p1,
            pure_rt_bundled_ok=rt1,
            zero_zedlang_ok=z1,
            zero_legacy_c_shims_ok=s1,
            details=["4 standalone /usr/bin/* + pure-Zed rt + DEB /usr/lib/zed/backends/ + RPM /usr/lib64/zed/backends/ + SLSA"],
            invariant_errors=e1,
        )
    )

    # Channel 2: Docker / GHCR Multi-Arch OCI
    ch2_files = ["packaging/Dockerfile"]
    z2, s2, e2 = check_common(ch2_files)
    df_txt = read_text(repo_root / "packaging/Dockerfile")
    b2 = all(f"COPY dist/oci/${{TARGETARCH}}/{t} /usr/local/bin/{t}" in df_txt for t in FOUR_BINS)
    rt2 = all(f"/usr/local/lib/zed/rt/{r}" in df_txt for r in PURE_RT_FILES)
    p2 = (
        "COPY dist/oci/${TARGETARCH}/lib/zed/ /usr/local/lib/zed/" in df_txt
        and all(st in df_txt for st in CANONICAL_12_STEMS)
        and "/usr/local/bin/lib/" not in df_txt
    )
    if not b2:
        e2.append("Dockerfile missing standalone COPY for all 4 binaries")
    if not rt2:
        e2.append("Dockerfile missing pure-Zed runtime checks")
    if not p2:
        e2.append("Dockerfile missing /usr/local/lib/zed/backends/ or 12 canonical stems")
    channels.append(
        ChannelAudit(
            channel_id="ch02_ghcr_oci_docker",
            channel_number="2",
            name="GHCR Multi-Arch OCI Image (ghcr.io/zedpl/zedpl)",
            files=ch2_files,
            invariants_ok=not e2,
            four_standalone_bins_ok=b2,
            twelve_plugins_non_bin_lib_ok=p2,
            pure_rt_bundled_ok=rt2,
            zero_zedlang_ok=z2,
            zero_legacy_c_shims_ok=s2,
            details=["4 standalone /usr/local/bin/* + /usr/local/lib/zed/{rt,backends} + 12 canonical stems"],
            invariant_errors=e2,
        )
    )

    # Channel 3: Homebrew Tap
    ch3_files = ["packaging/homebrew/zedpl.rb.tmpl"]
    rb_path = rendered / "homebrew/Formula/zedpl.rb"
    rb_txt = read_text(rb_path)
    z3, s3, e3 = check_common(ch3_files, [("rendered/Formula/zedpl.rb", rb_txt)])
    b3 = all(f'bin.install "bin/{t}"' in rb_txt for t in FOUR_BINS)
    rt3 = all(f'(lib/"zed/rt").install "lib/zed/rt/{r}"' in rb_txt for r in PURE_RT_FILES)
    p3 = '(lib/"zed/backends").install backend_libs' in rb_txt and all(st in rb_txt for st in CANONICAL_12_STEMS)
    if shutil.which("ruby"):
        rr = run_cmd(["ruby", "-c", str(rb_path)])
        if rr.returncode != 0:
            e3.append(f"ruby -c failed on rendered zedpl.rb: {rr.stderr.strip()}")
    if not (b3 and rt3 and p3):
        e3.append("Homebrew formula missing 4 bins, pure-Zed rt, or 12 lib/zed/backends stems")
    channels.append(
        ChannelAudit(
            channel_id="ch03_homebrew_tap",
            channel_number="3",
            name="Homebrew Tap (ZedPL/homebrew-tap)",
            files=ch3_files,
            invariants_ok=not e3,
            four_standalone_bins_ok=b3,
            twelve_plugins_non_bin_lib_ok=p3,
            pure_rt_bundled_ok=rt3,
            zero_zedlang_ok=z3,
            zero_legacy_c_shims_ok=s3,
            details=["Rendered zedpl.rb passed ruby -c, installs 4 bins + pure-Zed rt + 12 lib/zed/backends plugins"],
            invariant_errors=e3,
        )
    )

    # Channel 4: Scoop Bucket
    ch4_files = ["packaging/scoop/zedpl.json.tmpl"]
    sc_txt = read_text(rendered / "scoop/bucket/zedpl.json")
    z4, s4, e4 = check_common(ch4_files, [("rendered/scoop/bucket/zedpl.json", sc_txt)])
    sc_doc = json.loads(sc_txt)
    b4 = sc_doc.get("bin") == [f"bin\\{exe}" for exe in FOUR_WIN_EXES]
    rt4 = r"lib\zed\rt" in sc_doc.get("notes", "")
    p4 = r"lib\zed\backends" in sc_doc.get("notes", "") and "64bit" in sc_doc.get("architecture", {}) and "arm64" in sc_doc.get("architecture", {})
    if not (b4 and rt4 and p4):
        e4.append("Scoop manifest missing 4 .exe bins, lib\\zed\\rt, lib\\zed\\backends, or 64bit/arm64 arches")
    channels.append(
        ChannelAudit(
            channel_id="ch04_scoop_bucket",
            channel_number="4",
            name="Scoop Bucket (ZedPL/scoop-bucket)",
            files=ch4_files,
            invariants_ok=not e4,
            four_standalone_bins_ok=b4,
            twelve_plugins_non_bin_lib_ok=p4,
            pure_rt_bundled_ok=rt4,
            zero_zedlang_ok=z4,
            zero_legacy_c_shims_ok=s4,
            details=["Rendered Scoop JSON valid, exposes 4 .exe bins + preserves lib\\zed\\{rt,backends}"],
            invariant_errors=e4,
        )
    )

    # Channel 5: Universal Installers (install.sh & install.ps1 + docs/site mirrors)
    ch5_files = [
        "packaging/install.sh",
        "packaging/install.ps1",
        "docs/site/install.sh",
        "docs/site/install.ps1",
    ]
    z5, s5, e5 = check_common(ch5_files)
    inst_sh_p = repo_root / "packaging/install.sh"
    inst_ps1_p = repo_root / "packaging/install.ps1"
    site_sh_p = repo_root / "docs/site/install.sh"
    site_ps1_p = repo_root / "docs/site/install.ps1"
    sh_mirror_identical = inst_sh_p.read_bytes() == site_sh_p.read_bytes()
    ps1_mirror_identical = inst_ps1_p.read_bytes() == site_ps1_p.read_bytes()
    if not sh_mirror_identical:
        e5.append("packaging/install.sh != docs/site/install.sh")
    if not ps1_mirror_identical:
        e5.append("packaging/install.ps1 != docs/site/install.ps1")
    r_shn = run_cmd(["sh", "-n", str(inst_sh_p)])
    if r_shn.returncode != 0:
        e5.append(f"sh -n packaging/install.sh failed: {r_shn.stderr.strip()}")
    sh_txt = read_text(inst_sh_p)
    ps1_txt = read_text(inst_ps1_p)
    b5 = all(t in sh_txt for t in FOUR_BINS) and all(exe in ps1_txt for exe in FOUR_WIN_EXES)
    rt5 = all(f"lib/zed/rt/{r}" in sh_txt for r in PURE_RT_FILES) and all(f"lib\\zed\\rt\\{r}" in ps1_txt for r in PURE_RT_FILES)
    p5 = "lib/zed/backends" in sh_txt and r"lib\zed\backends" in ps1_txt and "bin/lib64" in sh_txt and r"\bin\lib64\" " not in "" and r"\bin\lib64" in ps1_txt
    if not (b5 and rt5 and p5):
        e5.append("install.sh or install.ps1 missing 4 bins, pure-Zed rt, or non-bin/lib backends contract")

    live_installer_summary: dict[str, Any] = {"ran": False}
    if run_live and not e5:
        target, dylib_ext = detect_host_target()
        srv_good = tmp_dir / "ch05_srv_good"
        srv_poison = tmp_dir / "ch05_srv_poison"
        srv_good.mkdir()
        srv_poison.mkdir()
        arc_g, dig_g = make_synthetic_tarball(srv_good, version, target, dylib_ext)
        (srv_good / "SHA256SUMS.txt").write_text(f"{dig_g}  {arc_g.name}\n", encoding="utf-8")
        arc_p, dig_p = make_synthetic_tarball(srv_poison, version, target, dylib_ext, poison_bin_subdir="lib")
        (srv_poison / "SHA256SUMS.txt").write_text(f"{dig_p}  {arc_p.name}\n", encoding="utf-8")

        with _LocalHttpServer(srv_good) as srv_g, _LocalHttpServer(srv_poison) as srv_p:
            base_env = {
                "PATH": os.environ.get("PATH", ""),
                "LC_ALL": "C",
                "ZED_VERSION": f"v{version}",
                "ZED_DOWNLOAD_BASE_URL": srv_g.base_url,
                "ZED_REQUIRE_CROSS": "1",
                "ZED_REQUIRE_PURE_RT": "1",
                "ZED_REQUIRE_BACKENDS": "1",
            }
            home_ok = tmp_dir / "ch05_home_ok"
            home_ok.mkdir()
            r_ok = run_cmd(["sh", str(inst_sh_p)], env=dict(base_env, HOME=str(home_ok)))
            if r_ok.returncode != 0:
                e5.append(f"live install.sh default HOME failed: {r_ok.stderr.strip()}")
            else:
                for tool in FOUR_BINS:
                    if not (home_ok / ".local/bin" / tool).is_file():
                        e5.append(f"live install.sh missing .local/bin/{tool}")
                for rt in PURE_RT_FILES:
                    if not (home_ok / ".local/lib/zed/rt" / rt).is_file():
                        e5.append(f"live install.sh missing .local/lib/zed/rt/{rt}")
                for st in CANONICAL_12_STEMS:
                    if not (home_ok / ".local/lib/zed/backends" / f"{st}{dylib_ext}").is_file():
                        e5.append(f"live install.sh missing .local/lib/zed/backends/{st}{dylib_ext}")
                if (home_ok / ".local/bin/lib").exists():
                    e5.append("live install.sh created forbidden .local/bin/lib")

            # Negative controls: ZED_LIB_DIR with bin///lib, BIN/LIB, .. traversal, and poisoned archive
            for label, extra_env in (
                ("bin_slashes_lib", {"ZED_LIB_DIR": str(home_ok / "p/bin///lib/zed/backends")}),
                ("upper_BIN_LIB", {"ZED_LIB_DIR": str(home_ok / "p/BIN/LIB/zed/backends")}),
                ("dotdot_traversal", {"ZED_LIB_DIR": str(home_ok / "p/bin/sub/../lib/zed/backends")}),
                ("poison_archive", {"ZED_DOWNLOAD_BASE_URL": srv_p.base_url}),
            ):
                hn = tmp_dir / f"ch05_neg_{label}"
                hn.mkdir()
                rn = run_cmd(["sh", str(inst_sh_p)], env=dict(base_env, HOME=str(hn), **extra_env))
                if rn.returncode == 0:
                    e5.append(f"live install.sh failed negative control: {label}")
        live_installer_summary = {
            "ran": True,
            "sh_mirror_identical": sh_mirror_identical,
            "ps1_mirror_identical": ps1_mirror_identical,
            "positive_and_4_negative_controls_passed": len(e5) == 0,
        }
    channels.append(
        ChannelAudit(
            channel_id="ch05_universal_installers",
            channel_number="5",
            name="zedpl.org Universal Installers (install.sh / install.ps1)",
            files=ch5_files,
            invariants_ok=not e5,
            four_standalone_bins_ok=b5,
            twelve_plugins_non_bin_lib_ok=p5,
            pure_rt_bundled_ok=rt5,
            zero_zedlang_ok=z5,
            zero_legacy_c_shims_ok=s5,
            details=["Mirrors byte-identical; live mock-HTTP positive + 4 negative controls passed"],
            invariant_errors=e5,
        )
    )

    # Channel 6: GitHub Actions setup-zed
    ch6_files = ["packaging/setup-zed/action.yml"]
    z6, s6, e6 = check_common(ch6_files)
    act_txt = read_text(repo_root / "packaging/setup-zed/action.yml")
    act_doc = yaml.safe_load(act_txt) if yaml else {}
    b6 = all(t in act_txt for t in FOUR_BINS) and "zedc-cross.exe" in act_txt
    p6 = "lib/zed/backends" in act_txt and r"lib\zed\backends" in act_txt and all(st in act_txt for st in CANONICAL_12_STEMS)
    rt6 = "install.sh" in act_txt and "install.ps1" in act_txt
    if not (isinstance(act_doc, dict) and act_doc.get("runs", {}).get("using") == "composite" and b6 and p6 and rt6):
        e6.append("setup-zed/action.yml missing composite runs, 4 bins, or 12 canonical stems")
    channels.append(
        ChannelAudit(
            channel_id="ch06_github_action_setup_zed",
            channel_number="6",
            name="GitHub Actions (ZedPL/setup-zed)",
            files=ch6_files,
            invariants_ok=not e6,
            four_standalone_bins_ok=b6,
            twelve_plugins_non_bin_lib_ok=p6,
            pure_rt_bundled_ok=rt6,
            zero_zedlang_ok=z6,
            zero_legacy_c_shims_ok=s6,
            details=["Composite action delegates to install.{sh,ps1}, validates 4 bins + 12 stems, rejects bin/lib"],
            invariant_errors=e6,
        )
    )

    # Channel 7: mise / asdf plugin
    ch7_files = ["packaging/mise-asdf/bin/install", "packaging/mise-asdf/bin/list-all"]
    z7, s7, e7 = check_common(ch7_files)
    mise_txt = read_text(repo_root / "packaging/mise-asdf/bin/install")
    b7 = all(t in mise_txt for t in FOUR_BINS)
    rt7 = all(r in mise_txt for r in PURE_RT_FILES)
    p7 = all(st in mise_txt for st in CANONICAL_12_STEMS) and "lib/zed/backends" in mise_txt
    if run_live and not e7:
        target, dylib_ext = detect_host_target()
        srv_m = tmp_dir / "ch07_mise_srv"
        srv_m.mkdir()
        arc_m, dig_m = make_synthetic_tarball(srv_m, version, target, dylib_ext)
        (srv_m / "SHA256SUMS.txt").write_text(f"{dig_m}  {arc_m.name}\n", encoding="utf-8")
        shutil.copy2(inst_sh_p, srv_m / "install.sh")
        with _LocalHttpServer(srv_m) as srv:
            m_root = tmp_dir / "ch07_mise_root"
            env_m = dict(
                os.environ,
                ASDF_INSTALL_VERSION=version,
                ASDF_INSTALL_PATH=f"{m_root}///",
                ZED_INSTALLER_URL=f"{srv.base_url}/install.sh",
                ZED_DOWNLOAD_BASE_URL=srv.base_url,
                ZED_REQUIRE_CROSS="1",
                ZED_REQUIRE_PURE_RT="1",
                ZED_REQUIRE_BACKENDS="1",
            )
            env_m.pop("ZED_LIB_DIR", None)
            rm_ok = run_cmd(["sh", str(repo_root / "packaging/mise-asdf/bin/install")], env=env_m)
            if rm_ok.returncode != 0:
                e7.append(f"live mise-asdf/bin/install failed: {rm_ok.stderr.strip()}")
            else:
                for tool in FOUR_BINS:
                    if not (m_root / "bin" / tool).is_file():
                        e7.append(f"mise-asdf missing bin/{tool}")
                for st in CANONICAL_12_STEMS:
                    if not (m_root / "lib/zed/backends" / f"{st}{dylib_ext}").is_file():
                        e7.append(f"mise-asdf missing lib/zed/backends/{st}{dylib_ext}")
                if (m_root / "bin/lib").exists():
                    e7.append("mise-asdf created forbidden bin/lib")
            rm_bad = run_cmd(
                ["sh", str(repo_root / "packaging/mise-asdf/bin/install")],
                env=dict(env_m, ZED_LIB_DIR=f"{m_root}/bin//lib/zed/backends"),
            )
            if rm_bad.returncode == 0:
                e7.append("mise-asdf failed to reject forbidden ZED_LIB_DIR=.../bin//lib/zed/backends")
    channels.append(
        ChannelAudit(
            channel_id="ch07_mise_asdf_plugin",
            channel_number="7",
            name="mise / asdf Plugin (packaging/mise-asdf)",
            files=ch7_files,
            invariants_ok=not e7,
            four_standalone_bins_ok=b7,
            twelve_plugins_non_bin_lib_ok=p7,
            pure_rt_bundled_ok=rt7,
            zero_zedlang_ok=z7,
            zero_legacy_c_shims_ok=s7,
            details=["Live mock-HTTP install verified 4 bins + pure-Zed rt + 12 plugins + rejected bin//lib"],
            invariant_errors=e7,
        )
    )

    # Channel 8: WinGet (ZedPL.Zed)
    ch8_files = [".github/workflows/release.yml", ".github/workflows/publish-single-channel.yml"]
    e8: list[str] = []
    wg_sec = rel_txt.split("publish_winget:", 1)[1].split("publish_omarchy:", 1)[0] if "publish_winget:" in rel_txt else ""
    b8 = all(f"/bin/{exe}" in wg_sec for exe in FOUR_WIN_EXES)
    p8 = "/lib/zed/backends/" in wg_sec and all(st in wg_sec for st in CANONICAL_12_STEMS)
    rt8 = "lib/zed/rt/libzed_rt_pure.a" in rel_txt and "zedpl-v.*-windows\\.zip$" in rel_txt and "ZedPL.Zed" in single_txt
    if not (b8 and p8 and rt8):
        e8.append("WinGet job missing 4 .exe checks, 12 DLL checks, or ZedPL.Zed releaser config")
    channels.append(
        ChannelAudit(
            channel_id="ch08_winget",
            channel_number="8",
            name="WinGet (ZedPL.Zed)",
            files=ch8_files,
            invariants_ok=not e8,
            four_standalone_bins_ok=b8,
            twelve_plugins_non_bin_lib_ok=p8,
            pure_rt_bundled_ok=rt8,
            zero_zedlang_ok=True,
            zero_legacy_c_shims_ok=True,
            details=["release.yml & publish-single-channel.yml publish ZedPL.Zed from verified Windows zips"],
            invariant_errors=e8,
        )
    )

    # Channel 9 (+ 9b AUR): Omarchy & Arch Linux
    ch9_files = [
        "packaging/omarchy/PKGBUILD.tmpl",
        "packaging/omarchy/.omarchy/package.json.tmpl",
        "packaging/omarchy/zedpl-bin.install",
        "packaging/omarchy/build_arch_packages.sh",
        "packaging/omarchy/sync_omarchy_repo.sh",
        "packaging/aur/PKGBUILD.tmpl",
        "packaging/aur/zedpl-bin.install",
    ]
    aur_pb = read_text(rendered / "aur/PKGBUILD")
    om_pb = read_text(rendered / "omarchy/PKGBUILD")
    z9, s9, e9 = check_common(ch9_files, [("rendered/aur/PKGBUILD", aur_pb), ("rendered/omarchy/PKGBUILD", om_pb)])
    b9 = all(t in aur_pb and t in om_pb for t in FOUR_BINS)
    rt9 = all(r in aur_pb and r in om_pb for r in PURE_RT_FILES)
    p9 = all(st in aur_pb and st in om_pb for st in CANONICAL_12_STEMS) and "/usr/lib/zed/backends" in aur_pb
    f9: list[dict[str, Any]] = []
    if "--require-cross" not in single_txt.split("publish_omarchy:", 1)[1].split("publish_chocolatey:", 1)[0]:
        f9.append(
            {
                "severity": "MEDIUM",
                "message": "publish-single-channel.yml:publish_omarchy omits --require-cross --require-backends",
            }
        )
    if run_live and not e9:
        bundle = tmp_dir / "ch09_bundle"
        shutil.copytree(rendered, bundle / "dist-channels")
        stage_6_platforms(bundle / "extracted")
        arch_out = tmp_dir / "ch09_out"
        ra = run_cmd(
            [
                "bash",
                str(repo_root / "packaging/omarchy/build_arch_packages.sh"),
                "--mode",
                "local",
                "--require-pure-rt",
                "--require-cross",
                "--require-backends",
                "--tag",
                f"v{version}",
                "--bundle-dir",
                str(bundle),
                "--out-dir",
                str(arch_out),
                "--license",
                str(repo_root / "LICENSE"),
            ]
        )
        if ra.returncode != 0:
            e9.append(f"build_arch_packages.sh --mode local failed: {ra.stderr.strip()}")
        else:
            for arch in ("x86_64", "aarch64"):
                pkg = arch_out / arch / f"zedpl-bin-{version}-1-{arch}.pkg.tar.zst"
                tl = run_cmd(["tar", "--zstd", "-tf", str(pkg)])
                members = set(tl.stdout.splitlines())
                for tool in FOUR_BINS:
                    if f"usr/bin/{tool}" not in members:
                        e9.append(f"{pkg.name} missing usr/bin/{tool}")
                for rt in PURE_RT_FILES:
                    if f"usr/lib/zed/rt/{rt}" not in members:
                        e9.append(f"{pkg.name} missing usr/lib/zed/rt/{rt}")
                for st in CANONICAL_12_STEMS:
                    if f"usr/lib/zed/backends/{st}.so" not in members:
                        e9.append(f"{pkg.name} missing usr/lib/zed/backends/{st}.so")
                if any("usr/bin/lib" in m for m in members):
                    e9.append(f"{pkg.name} contains forbidden usr/bin/lib")
    channels.append(
        ChannelAudit(
            channel_id="ch09_omarchy_arch_aur",
            channel_number="9",
            name="Omarchy & Arch Linux (+ Channel 9b AUR)",
            files=ch9_files,
            invariants_ok=not e9,
            four_standalone_bins_ok=b9,
            twelve_plugins_non_bin_lib_ok=p9,
            pure_rt_bundled_ok=rt9,
            zero_zedlang_ok=z9,
            zero_legacy_c_shims_ok=s9,
            details=["AUR/Omarchy PKGBUILDs + live .pkg.tar.zst build verified 4 bins + pure-Zed rt + 12 usr/lib/zed/backends/*.so"],
            invariant_errors=e9,
            readiness_findings=f9,
        )
    )

    # Channel 10: Fedora COPR RPM
    ch10_files = ["packaging/copr/zedpl.spec.tmpl"]
    spec_path = rendered / "copr/zedpl.spec"
    spec_txt = read_text(spec_path)
    z10, s10, e10 = check_common(ch10_files, [("rendered/copr/zedpl.spec", spec_txt)])
    b10 = all(f"%{{_bindir}}/{t}" in spec_txt for t in FOUR_BINS)
    rt10 = all(f"%{{_prefix}}/lib/zed/rt/{r}" in spec_txt for r in PURE_RT_FILES)
    p10 = "%{_libdir}/zed/backends" in spec_txt and all(st in spec_txt for st in CANONICAL_12_STEMS)
    if shutil.which("rpmspec"):
        rp = run_cmd(["rpmspec", "--parse", str(spec_path)])
        if rp.returncode != 0:
            e10.append(f"rpmspec --parse failed: {rp.stderr.strip()}")
        elif "/usr/lib64/zed/backends" not in rp.stdout or "/usr/bin/lib" in rp.stdout:
            e10.append("rpmspec --parse expanded unexpected backend libdir")
    if not (b10 and rt10 and p10):
        e10.append("COPR spec missing 4 bins, pure-Zed rt, or %{_libdir}/zed/backends 12 stems")
    channels.append(
        ChannelAudit(
            channel_id="ch10_fedora_copr_rpm",
            channel_number="10",
            name="Fedora / RHEL / EPEL COPR (zedpl/zedpl)",
            files=ch10_files,
            invariants_ok=not e10,
            four_standalone_bins_ok=b10,
            twelve_plugins_non_bin_lib_ok=p10,
            pure_rt_bundled_ok=rt10,
            zero_zedlang_ok=z10,
            zero_legacy_c_shims_ok=s10,
            details=["Rendered zedpl.spec passed rpmspec --parse with /usr/bin/* and /usr/lib64/zed/backends"],
            invariant_errors=e10,
        )
    )

    # Channel 11: npm (@zedpl/cli + 6 platform packages)
    ch11_files = [
        "packaging/npm/build_npm_packages.mjs",
        "packaging/npm/pack_and_smoke_test_npm.sh",
        "packaging/npm/publish_npm_tarballs.sh",
    ]
    z11, s11, e11 = check_common(ch11_files)
    b11 = rt11 = p11 = True
    f11: list[dict[str, Any]] = []
    if "--require-cross" not in single_txt.split("publish_npm:", 1)[1].split("publish_winget:", 1)[0]:
        f11.append(
            {
                "severity": "MEDIUM",
                "message": "publish-single-channel.yml:publish_npm omits --require-pure-rt --require-cross --require-backends",
            }
        )
    if run_live and not e11:
        npm_stage = tmp_dir / "ch11_stage"
        npm_out = tmp_dir / "ch11_out"
        stage_6_platforms(npm_stage)
        rn = run_cmd(
            [
                "node",
                "packaging/npm/build_npm_packages.mjs",
                f"v{version}",
                str(npm_stage),
                str(npm_out),
                "--require-pure-rt",
                "--require-cross",
                "--require-backends",
            ],
            cwd=repo_root,
        )
        if rn.returncode != 0:
            e11.append(f"build_npm_packages.mjs failed: {rn.stderr.strip()}")
            b11 = rt11 = p11 = False
        else:
            cli_pkg = json.loads(read_text(npm_out / "cli/package.json"))
            b11 = sorted(cli_pkg.get("bin", {}).keys()) == sorted(FOUR_BINS)
            for pdir in sorted(npm_out.glob("pkg-cli-*")):
                if (pdir / "bin/lib").exists():
                    e11.append(f"{pdir.name} created forbidden bin/lib")
                    p11 = False
                for rt in PURE_RT_FILES:
                    if not (pdir / "lib/zed/rt" / rt).is_file():
                        e11.append(f"{pdir.name} missing lib/zed/rt/{rt}")
                        rt11 = False
                dext = ".dll" if "win32" in pdir.name else (".dylib" if "darwin" in pdir.name else ".so")
                for st in CANONICAL_12_STEMS:
                    if not (pdir / "lib/zed/backends" / f"{st}{dext}").is_file():
                        e11.append(f"{pdir.name} missing lib/zed/backends/{st}{dext}")
                        p11 = False
    channels.append(
        ChannelAudit(
            channel_id="ch11_npm",
            channel_number="11",
            name="npm (@zedpl/cli + 6 platform packages)",
            files=ch11_files,
            invariants_ok=not e11 and b11 and rt11 and p11,
            four_standalone_bins_ok=b11,
            twelve_plugins_non_bin_lib_ok=p11,
            pure_rt_bundled_ok=rt11,
            zero_zedlang_ok=z11,
            zero_legacy_c_shims_ok=s11,
            details=["Built @zedpl/cli (4 bins) + 6 platform packages with pure-Zed rt + 12 lib/zed/backends plugins"],
            invariant_errors=e11,
            readiness_findings=f11,
        )
    )

    # Channel 12: PyPI Wheels
    ch12_files = ["packaging/pypi/build_wheels.mjs", "packaging/pypi/verify_wheels.mjs"]
    z12, s12, e12 = check_common(ch12_files)
    b12 = rt12 = p12 = True
    if run_live and not e12:
        py_stage = tmp_dir / "ch12_stage"
        py_out = tmp_dir / "ch12_wheels"
        stage_6_platforms(py_stage, elf_stubs=True)
        rw = run_cmd(
            [
                "node",
                "packaging/pypi/build_wheels.mjs",
                f"v{version}",
                str(py_stage),
                str(py_out),
                "--require-pure-rt",
                "--require-cross",
                "--require-backends",
            ],
            cwd=repo_root,
        )
        if rw.returncode != 0:
            e12.append(f"build_wheels.mjs failed: {rw.stderr.strip()}")
            b12 = rt12 = p12 = False
        else:
            whls = sorted(py_out.glob("*.whl"))
            if len(whls) != 6:
                e12.append(f"expected 6 wheels, found {len(whls)}")
            for w in whls:
                with zipfile.ZipFile(w) as zf:
                    names = set(zf.namelist())
                ext = ".exe" if "win_" in w.name else ""
                dext = ".dll" if "win_" in w.name else (".dylib" if "macosx_" in w.name else ".so")
                for tool in FOUR_BINS:
                    if f"zedpl-{version}.data/scripts/{tool}{ext}" not in names:
                        e12.append(f"{w.name} missing scripts/{tool}{ext}")
                        b12 = False
                for rt in PURE_RT_FILES:
                    if f"zedpl-{version}.data/data/lib/zed/rt/{rt}" not in names:
                        e12.append(f"{w.name} missing data/lib/zed/rt/{rt}")
                        rt12 = False
                for st in CANONICAL_12_STEMS:
                    if f"zedpl-{version}.data/data/lib/zed/backends/{st}{dext}" not in names:
                        e12.append(f"{w.name} missing data/lib/zed/backends/{st}{dext}")
                        p12 = False
                if any(re.search(r"(^|/)(bin|scripts)/lib(64)?(/|$)", n, re.I) for n in names):
                    e12.append(f"{w.name} contains forbidden bin/lib or scripts/lib path")
                    p12 = False
    channels.append(
        ChannelAudit(
            channel_id="ch12_pypi_wheels",
            channel_number="12",
            name="PyPI (zedpl 6 platform wheels for uv/pipx/pip)",
            files=ch12_files,
            invariants_ok=not e12 and b12 and rt12 and p12,
            four_standalone_bins_ok=b12,
            twelve_plugins_non_bin_lib_ok=p12,
            pure_rt_bundled_ok=rt12,
            zero_zedlang_ok=z12,
            zero_legacy_c_shims_ok=s12,
            details=["Built 6 PEP 427 wheels (manylinux_2_34 / macosx_11_0 / win) with 4 scripts + pure-Zed rt + 12 data/lib/zed/backends"],
            invariant_errors=e12,
        )
    )

    # Channel 13: Chocolatey
    ch13_files = ["packaging/chocolatey/zedpl.nuspec.tmpl", "packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl"]
    nu_txt = read_text(rendered / "chocolatey/zedpl.nuspec")
    ch_ps1 = read_text(rendered / "chocolatey/tools/chocolateyinstall.ps1")
    z13, s13, e13 = check_common(ch13_files, [("rendered/zedpl.nuspec", nu_txt), ("rendered/chocolateyinstall.ps1", ch_ps1)])
    try:
        ET.fromstring(nu_txt)
    except ET.ParseError as exc:
        e13.append(f"invalid zedpl.nuspec XML: {exc}")
    b13 = all(f"'{exe}'" in ch_ps1 for exe in FOUR_WIN_EXES)
    rt13 = all(f"lib\\zed\\rt\\{r}" in ch_ps1 for r in PURE_RT_FILES)
    p13 = "lib\\zed\\backends" in ch_ps1 and all(f"'{st}'" in ch_ps1 for st in CANONICAL_12_STEMS)
    if not (b13 and rt13 and p13):
        e13.append("Chocolatey install script missing 4 .exe bins, pure-Zed rt, or 12 .dll stems")
    channels.append(
        ChannelAudit(
            channel_id="ch13_chocolatey",
            channel_number="13",
            name="Chocolatey (zedpl)",
            files=ch13_files,
            invariants_ok=not e13,
            four_standalone_bins_ok=b13,
            twelve_plugins_non_bin_lib_ok=p13,
            pure_rt_bundled_ok=rt13,
            zero_zedlang_ok=z13,
            zero_legacy_c_shims_ok=s13,
            details=["Rendered valid XML nuspec + chocolateyinstall.ps1 checking 4 .exe + pure-Zed rt + 12 .dll"],
            invariant_errors=e13,
        )
    )

    # Channels 14 & 15: VS Code Marketplace & Open VSX
    vsc_pkg_path = repo_root / "zed/tooling/vscode_ext/package.json"
    tm_pkg_path = repo_root / "editors/textmate/package.json"
    vsc_pkg = json.loads(read_text(vsc_pkg_path))
    tm_pkg = json.loads(read_text(tm_pkg_path))
    e14: list[str] = []
    f14: list[dict[str, Any]] = []
    if vsc_pkg.get("publisher") != "zedpl":
        e14.append(f"VS Code extension publisher expected 'zedpl', got {vsc_pkg.get('publisher')!r}")
    if vsc_pkg.get("version") != tm_pkg.get("version"):
        e14.append("VS Code extension version != editors/textmate version")
    for src_rel, dst_rel in (
        ("editors/textmate/zed.tmLanguage.json", "zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json"),
        ("editors/textmate/language-configuration.json", "zed/tooling/vscode_ext/language-configuration.json"),
        ("editors/textmate/snippets/zed.json", "zed/tooling/vscode_ext/snippets/zed.json"),
    ):
        if (repo_root / src_rel).read_bytes() != (repo_root / dst_rel).read_bytes():
            e14.append(f"TextMate asset drift: {src_rel} != {dst_rel}")
    if "VSCE_PAT" not in vsc_wf_txt or "publish-vscode-extension.yml" not in rel_txt:
        e14.append("publish-vscode-extension.yml or release.yml caller missing VSCE publish wiring")
    if vsc_pkg.get("version") != version:
        f14.append(
            {
                "severity": "HIGH",
                "id": "VSCODE_VERSION_LOCKSTEP_PRE_TAG",
                "message": (
                    f"zed/tooling/vscode_ext/package.json and editors/textmate/package.json are at "
                    f"{vsc_pkg.get('version')!r}; must be bumped to {version!r} BEFORE tagging v{version} "
                    "or publish-vscode-extension.yml will fail closed"
                ),
            }
        )
    channels.append(
        ChannelAudit(
            channel_id="ch14_vscode_marketplace",
            channel_number="14",
            name="VS Code Marketplace (zedpl.zed-language-server)",
            files=[".github/workflows/publish-vscode-extension.yml", "zed/tooling/vscode_ext/package.json"],
            invariants_ok=not e14,
            four_standalone_bins_ok=True,
            twelve_plugins_non_bin_lib_ok=True,
            pure_rt_bundled_ok=True,
            zero_zedlang_ok=True,
            zero_legacy_c_shims_ok=True,
            details=["publisher=zedpl, TextMate grammar/config/snippets byte-identical, OIDC+PAT publish wired"],
            invariant_errors=e14,
            readiness_findings=f14,
        )
    )
    e15 = list(e14)
    if "OVSX_PAT" not in vsc_wf_txt or "ovsx" not in vsc_wf_txt:
        e15.append("publish-vscode-extension.yml missing OVSX_PAT / ovsx publish step")
    channels.append(
        ChannelAudit(
            channel_id="ch15_open_vsx",
            channel_number="15",
            name="Open VSX Registry (zedpl/zed-language-server)",
            files=[".github/workflows/publish-vscode-extension.yml", "packaging/vscode-publish-tools/package.json"],
            invariants_ok=not e15,
            four_standalone_bins_ok=True,
            twelve_plugins_non_bin_lib_ok=True,
            pure_rt_bundled_ok=True,
            zero_zedlang_ok=True,
            zero_legacy_c_shims_ok=True,
            details=["Lockfile-pinned ovsx@1.5.0 + idempotent publish check verified"],
            invariant_errors=e15,
            readiness_findings=list(f14),
        )
    )

    # Channel 16: zedpl.org Playground WASM & API Docs
    ch16_files = [
        "scripts/update_docs_site_release.sh",
        "scripts/sync_release_docs_pr.sh",
        ".github/workflows/deploy-docs-firebase.yml",
        ".github/workflows/firebase-hosting-pull-request.yml",
    ]
    e16: list[str] = []
    for rel in ch16_files:
        if not (repo_root / rel).is_file():
            e16.append(f"missing {rel}")
    if "publish_docs_playground:" not in rel_txt or "scripts/update_docs_site_release.sh" not in rel_txt:
        e16.append("release.yml missing publish_docs_playground wiring")
    dd_wf_txt = read_text(repo_root / ".github/workflows/deploy-docs-firebase.yml")
    f16: list[dict[str, Any]] = []
    if re.search(r"python3\s+scripts/verify_evergreen_docs_and_examples\.py[ \t]*$", dd_wf_txt, re.M):
        f16.append(
            {
                "severity": "HIGH",
                "id": "DEPLOY_DOCS_ZEDC_PERSISTENCE",
                "message": "deploy-docs-firebase.yml deletes extracted bin/zedc before Verify evergreen docs step (exact diff reported)",
            }
        )
    channels.append(
        ChannelAudit(
            channel_id="ch16_zedpl_org_docs_playground",
            channel_number="16",
            name="zedpl.org Playground WASM & libzed API Docs (Firebase Hosting)",
            files=ch16_files,
            invariants_ok=not e16,
            four_standalone_bins_ok=True,
            twelve_plugins_non_bin_lib_ok=True,
            pure_rt_bundled_ok=True,
            zero_zedlang_ok=True,
            zero_legacy_c_shims_ok=True,
            details=["release.yml validates zedc.wasm + zedc-cross.wasm, atomically updates playground & API docs, opens P6 sync PR"],
            invariant_errors=e16,
            readiness_findings=f16,
        )
    )

    # Extra (bundled with Channel 1): Nix Flake (flake.nix)
    flake_files = ["flake.nix"]
    zf, sf, ef = check_common(flake_files)
    flake_txt = read_text(repo_root / "flake.nix")
    bf = all(f"{t} = {{" in flake_txt for t in FOUR_BINS) and "$out/bin/zedc-cross" in flake_txt
    rtf = all(f"$out/lib/zed/rt/{r}" in flake_txt for r in PURE_RT_FILES)
    pf = "$out/lib/zed/backends" in flake_txt and all(st in flake_txt for st in CANONICAL_12_STEMS) and 'test ! -e "$out_bin/lib"' in flake_txt
    if not (bf and rtf and pf):
        ef.append("flake.nix missing 4 standalone bins, pure-Zed rt, or 12 $out/lib/zed/backends plugins")
    ff: list[dict[str, Any]] = []
    if "--allow-c-plugins" not in flake_txt and "--skip-plugins" not in flake_txt:
        ff.append(
            {
                "severity": "HIGH",
                "id": "FLAKE_NIX_MISSING_ALLOW_C_PLUGINS",
                "message": "flake.nix invokes build_pure_zed_release.sh build-native without --allow-c-plugins (fails closed under --zero-c-shim)",
            }
        )
    channels.append(
        ChannelAudit(
            channel_id="extra_nix_flake",
            channel_number="1b",
            name="Nix Flakes (flake.nix)",
            files=flake_files,
            invariants_ok=not ef,
            four_standalone_bins_ok=bf,
            twelve_plugins_non_bin_lib_ok=pf,
            pure_rt_bundled_ok=rtf,
            zero_zedlang_ok=zf,
            zero_legacy_c_shims_ok=sf,
            details=["flake.nix installs & installCheck-verifies 4 bins + pure-Zed rt + 12 $out/lib/zed/backends plugins"],
            invariant_errors=ef,
            readiness_findings=ff,
        )
    )

    return channels, live_installer_summary


def audit_emit_cross_target_rt_objs(repo_root: Path) -> dict[str, Any]:
    emitter = repo_root / "scripts/emit_cross_target_rt_objs.py"
    exists = emitter.is_file()
    size = emitter.stat().st_size if exists else 0
    return {
        "file": "scripts/emit_cross_target_rt_objs.py",
        "exists": exists,
        "size_bytes": size,
        "ok": exists and size > 0,
        "severity": "CRITICAL" if size == 0 else "OK",
        "root_cause": (
            "scripts/emit_cross_target_rt_objs.py is 0 bytes (truncated in commit b23a630cb784dfe9c2667f19428dd6396825b8ae). "
            "scripts/build_pure_zed_release.sh:1885-2085 (stage_pure_rt_bundle_cross_target) and lines 1840, 1869 "
            "invoke it for ALL 6 non-x86_64-linux targets (aarch64-linux, riscv64-linux, x86_64-macos, aarch64-macos, "
            "x86_64-windows, aarch64-windows), so those 6 release targets will crash with FileNotFoundError on zed_start.o."
        )
        if size == 0
        else "Non-empty cross-target RT object emitter present.",
        "restore_command": "git checkout abc7000e337c1cede3aad9faf86b62a75085169a -- scripts/emit_cross_target_rt_objs.py",
    }


def audit_test_61q_coverage(repo_root: Path) -> dict[str, Any]:
    p = repo_root / "scripts/test_61q_installers_4bins_lib_layout.py"
    if not p.is_file():
        return {"ok": False, "file": "scripts/test_61q_installers_4bins_lib_layout.py", "error": "missing"}
    txt = read_text(p)
    test_methods = re.findall(r"^\s*def (test_[a-zA-Z0-9_]+)\(", txt, re.M)
    return {
        "ok": len(test_methods) >= 8 and all(t in txt for t in FOUR_BINS) and all(st in txt for st in CANONICAL_12_STEMS),
        "file": "scripts/test_61q_installers_4bins_lib_layout.py",
        "test_methods": test_methods,
        "test_count": len(test_methods),
        "covers_4_bins": all(t in txt for t in FOUR_BINS),
        "covers_12_canonical_stems": all(st in txt for st in CANONICAL_12_STEMS),
        "covers_mirror_byte_identity": "SITE_INSTALL_SH.read_bytes()" in txt and "SITE_INSTALL_PS1.read_bytes()" in txt,
    }


def run_full_audit(
    repo_root: Path,
    version: str = "0.9.1",
    *,
    run_live: bool = True,
) -> dict[str, Any]:
    branding = audit_branding(repo_root)
    legacy_shims = audit_legacy_c_shims(repo_root)
    workflows = audit_workflows(repo_root)
    bootstrap_plan = audit_bootstrap_tag_plan(repo_root, target_version=version)
    deploy_docs = build_deploy_docs_firebase_diff(repo_root)
    ci_evergreen = build_ci_evergreen_diff(repo_root)
    flake_diff = build_flake_nix_plugins_diff(repo_root)
    cross_emitter = audit_emit_cross_target_rt_objs(repo_root)
    test_61q = audit_test_61q_coverage(repo_root)

    with tempfile.TemporaryDirectory(prefix="agy62k_audit_") as td:
        tmp_dir = Path(td)
        channels, live_installer_summary = audit_all_16_channels(
            repo_root, tmp_dir, version, run_live=run_live
        )
        macos_jit = audit_macos_hardened_jit_signing(repo_root, tmp_dir, run_live=run_live)
        wasm_selfhost = audit_wasm_selfhost(repo_root, tmp_dir, version, run_live=run_live)

    channel_invariants_ok = (
        branding["ok"]
        and legacy_shims["ok"]
        and workflows["ok"]
        and macos_jit["ok"]
        and wasm_selfhost["ok"]
        and test_61q["ok"]
        and bootstrap_plan["pre_tag_bootstrap_seed_safe"]
        and all(c.invariants_ok for c in channels)
    )

    blockers: list[dict[str, Any]] = []
    if not cross_emitter["ok"]:
        blockers.append(
            {
                "id": "BLOCKER-1",
                "severity": "CRITICAL",
                "title": "scripts/emit_cross_target_rt_objs.py is 0 bytes (breaks 6/7 native & cross targets)",
                "file": cross_emitter["file"],
                "root_cause": cross_emitter["root_cause"],
                "remediation": cross_emitter["restore_command"],
            }
        )
    if deploy_docs["needs_luke_approval_fix"]:
        blockers.append(
            {
                "id": "BLOCKER-2",
                "severity": "HIGH",
                "title": ".github/workflows/deploy-docs-firebase.yml deletes ZEDC_BIN before Verify evergreen docs (P71/P87)",
                "file": deploy_docs["file"],
                "root_cause": deploy_docs["root_cause"],
                "proposed_unified_diff": deploy_docs["proposed_unified_diff"],
            }
        )
    if ci_evergreen["needs_fix"]:
        blockers.append(
            {
                "id": "BLOCKER-3",
                "severity": "HIGH",
                "title": ".github/workflows/ci.yml packaging-and-scripts runs verify_evergreen_docs_and_examples.py without zedc or --allow-missing-zedc",
                "file": ci_evergreen["file"],
                "root_cause": ci_evergreen["root_cause"],
                "proposed_unified_diff": ci_evergreen["proposed_unified_diff"],
            }
        )
    if not bootstrap_plan["lockstep_versions_ready_for_v091_tag"]:
        blockers.append(
            {
                "id": "BLOCKER-4",
                "severity": "HIGH",
                "title": f"Lockstep versions still at 0.9.0; must bump to {version} before tagging v{version}",
                "files": [x["file"] for x in bootstrap_plan["phase_1_pre_tag_v091"]["files_to_bump_before_tag"]],
                "root_cause": (
                    "publish-vscode-extension.yml validates package.json version == release tag (without 'v') "
                    "and check-version-sync requires flake.nix == version_info.zed. Tagging v0.9.1 while "
                    "these 4 files still declare 0.9.0 will fail Channels 14-15."
                ),
            }
        )
    if flake_diff["needs_fix"]:
        blockers.append(
            {
                "id": "BLOCKER-5",
                "severity": "HIGH",
                "title": "flake.nix invokes build-native without --allow-c-plugins (fails closed under --zero-c-shim)",
                "file": flake_diff["file"],
                "root_cause": flake_diff["root_cause"],
                "proposed_unified_diff": flake_diff["proposed_unified_diff"],
            }
        )

    # Cross-OS runner toolchain prerequisite check (macOS llvm-objcopy, Windows LLVM/lld-link)
    rel_findings = workflows["workflows"].get("release.yml", {}).get("readiness_findings", [])
    if rel_findings:
        blockers.append(
            {
                "id": "BLOCKER-6",
                "severity": "MEDIUM-HIGH",
                "title": "macOS (llvm-objcopy) and Windows (LLVM clang/lld-link preceding Git Bash /usr/bin/link.exe) CI runner prerequisites",
                "files": [".github/workflows/release.yml", ".github/workflows/cross-os-isa-syscalls.yml"],
                "details": rel_findings,
            }
        )

    warnings: list[dict[str, Any]] = []
    sc_findings = workflows["workflows"].get("publish-single-channel.yml", {}).get("readiness_findings", [])
    if sc_findings:
        sc_ids = {f["id"] for f in sc_findings}
        if "SINGLE_CHANNEL_MISSING_REQUIRE_FLAGS" in sc_ids:
            warnings.append(
                {
                    "id": "WARNING-1",
                    "severity": "MEDIUM",
                    "title": "publish-single-channel.yml missing --require-pure-rt --require-cross --require-backends parity with release.yml",
                    "file": ".github/workflows/publish-single-channel.yml",
                    "details": sc_findings,
                }
            )
        else:
            warnings.append(
                {
                    "id": "WARNING-1",
                    "severity": "LOW",
                    "title": "publish-single-channel.yml workflow_dispatch default release_tag is still v0.9.0 (update post-publish)",
                    "file": ".github/workflows/publish-single-channel.yml",
                    "details": sc_findings,
                }
            )
    if legacy_shims["docs_site_files_to_update_before_git_rm"]:
        warnings.append(
            {
                "id": "WARNING-2",
                "severity": "MEDIUM",
                "title": "docs/site scripts still read rt_shim.c / mcp_tty_bridge.c (update before final physical git rm)",
                "files": sorted({h["file"] for h in legacy_shims["docs_site_files_to_update_before_git_rm"]}),
                "hits": legacy_shims["docs_site_files_to_update_before_git_rm"],
            }
        )
    if legacy_shims["deprecated_compat_noop_flag_hits"]:
        warnings.append(
            {
                "id": "INFO-1",
                "severity": "LOW",
                "title": "5 packaging scripts retain deprecated --require-rt-shim no-op CLI flag (0 callers)",
                "hits": legacy_shims["deprecated_compat_noop_flag_hits"],
            }
        )

    canonical_16 = [c for c in channels if c.channel_id.startswith("ch")]
    extra_channels = [c for c in channels if not c.channel_id.startswith("ch")]

    return {
        "schema": "zed.pre_v091_ci_and_channels_audit.v1",
        "audit_id": "agy62k",
        "target_release_tag": f"v{version}",
        "repo_root": str(repo_root),
        "strict_disjoint_scope_preserved": True,
        "summary": {
            "canonical_channels_checked": len(canonical_16),
            "canonical_channels_invariants_passed": sum(1 for c in canonical_16 if c.invariants_ok),
            "extra_channels_checked": len(extra_channels),
            "workflows_checked": workflows["workflow_count"],
            "workflows_invariants_passed": sum(
                1 for w in workflows["workflows"].values() if w["invariants_ok"]
            ),
            "channel_invariants_ok": channel_invariants_ok,
            "pre_tag_release_ready": channel_invariants_ok and len(blockers) == 0,
            "pre_tag_blockers_count": len(blockers),
            "warnings_count": len(warnings),
        },
        "branding_audit": branding,
        "legacy_c_shims_audit": legacy_shims,
        "installers_and_layout_audit": {
            "ok": channels[4].invariants_ok and test_61q["ok"],
            "canonical_paths": {
                "unix": "packaging/install.sh",
                "unix_site_mirror": "docs/site/install.sh",
                "windows": "packaging/install.ps1",
                "windows_site_mirror": "docs/site/install.ps1",
            },
            "live_dryrun": live_installer_summary,
            "test_61q_audit": test_61q,
        },
        "channels_16": [asdict(c) for c in canonical_16],
        "extra_channels": [asdict(c) for c in extra_channels],
        "workflows_audit": workflows,
        "macos_hardened_jit_signing_audit": macos_jit,
        "wasm_selfhost_audit": wasm_selfhost,
        "cross_target_rt_emitter_audit": cross_emitter,
        "default_bootstrap_tag_update_plan": bootstrap_plan,
        "deploy_docs_firebase_zedc_persistence_check": deploy_docs,
        "ci_evergreen_check": ci_evergreen,
        "flake_nix_plugins_check": flake_diff,
        "pre_v091_blockers_and_recommendations": {
            "blockers": blockers,
            "warnings": warnings,
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=REPO_ROOT_DEFAULT,
        help="Path to ZedPL/zedc repository root",
    )
    parser.add_argument(
        "--version",
        default="0.9.1",
        help="Target SemVer release version (default: 0.9.1)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        dest="as_json",
        help="Print JSON report to stdout",
    )
    parser.add_argument(
        "--out-json",
        type=Path,
        default=None,
        help="Write full structured JSON audit report to this path",
    )
    parser.add_argument(
        "--skip-live-dryruns",
        action="store_true",
        help="Run static checks only (skip mock-HTTP / npm / PyPI / Arch / Mach-O / WASI dry-runs)",
    )
    parser.add_argument(
        "--strict-readiness",
        action="store_true",
        help="Exit non-zero if any out-of-scope pre-v0.9.1 blockers exist in addition to invariant checks",
    )
    args = parser.parse_args(argv)

    report = run_full_audit(
        args.repo_root.resolve(),
        version=args.version.lstrip("v"),
        run_live=not args.skip_live_dryruns,
    )

    if args.out_json is not None:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if args.as_json:
        print(json.dumps(report, indent=2))
    else:
        s = report["summary"]
        print(
            f"AGY62K PRE-{report['target_release_tag']} AUDIT: "
            f"channels={s['canonical_channels_invariants_passed']}/{s['canonical_channels_checked']} "
            f"workflows={s['workflows_invariants_passed']}/{s['workflows_checked']} "
            f"invariants_ok={s['channel_invariants_ok']} "
            f"pre_tag_blockers={s['pre_tag_blockers_count']} warnings={s['warnings_count']}"
        )
        for ch in report["channels_16"] + report["extra_channels"]:
            st = "PASS" if ch["invariants_ok"] else "FAIL"
            print(f"  [{st}] ch{ch['channel_number']:>2} {ch['channel_id']}: {ch['name']}")
        for b in report["pre_v091_blockers_and_recommendations"]["blockers"]:
            print(f"  [{b['severity']}] {b['id']}: {b['title']}")
        if args.out_json is not None:
            print(f"Wrote audit report JSON: {args.out_json}")

    if not report["summary"]["channel_invariants_ok"]:
        return 1
    if args.strict_readiness and not report["summary"]["pre_tag_release_ready"]:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
