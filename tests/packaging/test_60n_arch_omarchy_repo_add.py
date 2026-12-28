#!/usr/bin/env python3
"""Pre-v0.9.1 Packaging & CI Hardening Red-Then-Green Suite (`agy60n`).

Covers three confirmed live release/CI bugs:
1. Channel 9 Arch/Omarchy (`packaging/omarchy/build_arch_packages.sh`):
   - Validates `.pkg.tar.zst` zstd integrity, POSIX `pax` tar header magic (`ustar\\000`,
     never legacy GNU tar), `uid=0/gid=0` (`root:root`) ownership, zero leading `./` or `/`
     paths, canonical metadata ordering (`.PKGINFO`, `.MTREE`, `.INSTALL` first), complete
     `.PKGINFO` key-value fields compatible with pacman's `repo-add`, valid gzip-compressed
     `#mtree` v2.0 `.MTREE` matching every payload file's size/mode/MD5/SHA-256, all 4
     standalone binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`), pure-Zed runtime
     (`usr/lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`), all 12 canonical ZABI v1 plugins
     under `usr/lib/zed/backends/`, and zero `usr/bin/lib`.
   - Exercises real `bsdtar` / `repo-add` if installed locally, AND exercises a faithful
     `repo-add.sh.in` + `bsdtar` harness testing both the native `bsdtar`+`repo-add` path
     and the local fallback path, plus negative fail-closed controls.
2. `scripts/test_zero_c_shim_s1_tail_hw.py` (`audit_tail_sources`):
   - Accepts all 19 required `TAIL_RUNTIME_UNITS` + optional `s1_tail_bytes_abi.zed` +
     `rt_s1_tail_rtg_tests.zed` + `s1_tail_showcase_app.zed` + any `audit_*_rtg_tests.zed`.
   - Fails closed if any of the 19 runtime units or 2 core files is missing, or if any
     rogue non-test `.zed` file appears under `zed/prelude/rt_exports_s1_tail/`.
3. VS Code Extension (`zed/tooling/vscode_ext/` & `editors/textmate/`) `v0.9.1` readiness:
   - Verifies `zedpl` branding, 4-binary metadata (`zedc`, `zedc-cross`, `zedi`, `zedsh`),
     byte-identical TextMate <-> VS Code asset parity, TextMate highlighting for `.acc`,
     `.acc'`, `@dense`, `><`, and `Complex`/`Quat`/`Oct`, dynamic single-source version
     synchronization with `zed/selfhost/zedc/version_info.zed` (never regressed to `0.1.0`
     and never hardcoded to `0.9.0` in test suites), and VSIX packaging sanity.
"""

from __future__ import annotations

import gzip
import hashlib
import importlib.util
import io
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import unittest
import zipfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
BUILD_ARCH_SCRIPT = REPO_ROOT / "packaging/omarchy/build_arch_packages.sh"
LICENSE_PATH = REPO_ROOT / "LICENSE"
TAIL_HW_SCRIPT = REPO_ROOT / "scripts/test_zero_c_shim_s1_tail_hw.py"
VERSION_INFO_ZED = REPO_ROOT / "zed/selfhost/zedc/version_info.zed"
VSCODE_EXT_DIR = REPO_ROOT / "zed/tooling/vscode_ext"
TEXTMATE_DIR = REPO_ROOT / "editors/textmate"

FOUR_BINS = ("zedc", "zedc-cross", "zedi", "zedsh")
CANONICAL_12_STEMS = (
    "libzed_be_x64",
    "libzed_be_arm64",
    "libzed_be_riscv64",
    "libzed_be_wasm",
    "libzed_be_kintex7",
    "libzed_be_ptx",
    "libzed_be_spirv",
    "libzed_be_mcu",
    "libzed_os_linux",
    "libzed_os_macos",
    "libzed_os_windows",
    "libzed_os_wasi",
)

ZSTD_MAGIC = b"\x28\xb5\x2f\xfd"
GZIP_MAGIC = b"\x1f\x8b"


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )


def make_dummy_bundle(
    root: Path,
    *,
    include_cross: bool = True,
    include_pure_rt: bool = True,
    include_backends: bool = True,
    add_forbidden_bin_lib: bool = False,
) -> Path:
    bundle = root / "bundle"
    install_dir = bundle / "dist-channels/omarchy"
    install_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(REPO_ROOT / "packaging/omarchy/zedpl-bin.install", install_dir / "zedpl-bin.install")

    for arch in ("x86_64", "aarch64"):
        base = bundle / "extracted" / f"{arch}-linux"
        bin_dir = base / "bin"
        bin_dir.mkdir(parents=True, exist_ok=True)
        bins = FOUR_BINS if include_cross else ("zedc", "zedi", "zedsh")
        for tool in bins:
            p = bin_dir / tool
            p.write_text(f"#!/usr/bin/env sh\necho '{tool} {arch} 0.9.1'\n", encoding="utf-8")
            p.chmod(0o755)
        if add_forbidden_bin_lib:
            (bin_dir / "lib").mkdir(parents=True, exist_ok=True)
            (bin_dir / "lib/rogue.so").write_bytes(b"\x7fELF")
        if include_pure_rt:
            rt_dir = base / "lib/zed/rt"
            rt_dir.mkdir(parents=True, exist_ok=True)
            (rt_dir / "libzed_rt_pure.a").write_bytes(b"!<arch>\nZED_PURE_RT_" + arch.encode())
            (rt_dir / "zed_start.o").write_bytes(b"\x7fELF\x02\x01\x01\x00" + b"\x00" * 56)
        if include_backends:
            be_dir = base / "lib/zed/backends"
            be_dir.mkdir(parents=True, exist_ok=True)
            for stem in CANONICAL_12_STEMS:
                so = be_dir / f"{stem}.so"
                so.write_bytes(b"\x7fELF\x02\x01\x01\x00" + stem.encode() + b"_" + arch.encode())
                so.chmod(0o755)
    return bundle


def decompress_zst(pkg_path: Path) -> bytes:
    raw_zst = pkg_path.read_bytes()
    if raw_zst[:4] != ZSTD_MAGIC:
        raise AssertionError(f"{pkg_path}: bad zstd magic {raw_zst[:4].hex()} != {ZSTD_MAGIC.hex()}")
    t_proc = subprocess.run(["zstd", "-t", "-q", str(pkg_path)], capture_output=True)
    if t_proc.returncode != 0:
        raise AssertionError(f"{pkg_path}: zstd -t failed: {t_proc.stderr.decode(errors='replace')}")
    d_proc = subprocess.run(["zstd", "-dc", str(pkg_path)], capture_output=True)
    if d_proc.returncode != 0:
        raise AssertionError(f"{pkg_path}: zstd -dc failed: {d_proc.stderr.decode(errors='replace')}")
    return d_proc.stdout


def parse_pkginfo_like_repo_add(text: str) -> dict[str, list[str]]:
    """Faithfully mirrors pacman's `repo-add.sh.in` `.PKGINFO` parsing rules."""
    parsed: dict[str, list[str]] = {}
    for lineno, raw_line in enumerate(text.splitlines(), start=1):
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        m = re.match(r"^([a-z][a-z0-9_]*)\s*=\s*(.+)$", line)
        if not m:
            raise AssertionError(f".PKGINFO:{lineno}: malformed key=value line: {raw_line!r}")
        key, val = m.group(1), m.group(2).strip()
        parsed.setdefault(key, []).append(val)
    return parsed


def verify_mtree_against_tar(mtree_gzip: bytes, tf: tarfile.TarFile) -> None:
    if mtree_gzip[:2] != GZIP_MAGIC:
        raise AssertionError(f".MTREE must be gzip-compressed (got magic {mtree_gzip[:2].hex()})")
    mtree_text = gzip.decompress(mtree_gzip).decode("utf-8")
    lines = [ln for ln in mtree_text.splitlines() if ln.strip()]
    if not lines or lines[0] != "#mtree":
        raise AssertionError(f".MTREE must start with '#mtree', got: {lines[:3]!r}")

    defaults: dict[str, str] = {}
    entries: dict[str, dict[str, str]] = {}
    for ln in lines[1:]:
        if ln.startswith("#"):
            continue
        toks = ln.split()
        if toks[0] == "/set":
            for kv in toks[1:]:
                k, v = kv.split("=", 1)
                defaults[k] = v
            continue
        if toks[0] == "/unset":
            for k in toks[1:]:
                defaults.pop(k, None)
            continue
        path_key = toks[0]
        attrs = dict(defaults)
        for kv in toks[1:]:
            k, v = kv.split("=", 1)
            attrs[k] = v
        entries[path_key] = attrs

    if "./.MTREE" in entries or ".MTREE" in entries:
        raise AssertionError(".MTREE must not include itself")

    # Verify every non-.MTREE member in the tar archive is covered with accurate metadata & digests.
    for m in tf.getmembers():
        if m.name == ".MTREE":
            continue
        key = f"./{m.name}"
        if key not in entries:
            raise AssertionError(f".MTREE missing entry {key!r} (have keys: {sorted(entries.keys())[:10]})")
        attrs = entries[key]
        if attrs.get("uid") != "0" or attrs.get("gid") != "0":
            raise AssertionError(f".MTREE {key}: expected uid=0 gid=0, got {attrs}")
        if "time" not in attrs:
            raise AssertionError(f".MTREE {key}: missing time attribute")
        if m.isdir():
            if attrs.get("type") != "dir":
                raise AssertionError(f".MTREE {key}: expected type=dir, got {attrs}")
        elif m.isfile():
            if attrs.get("type") != "file":
                raise AssertionError(f".MTREE {key}: expected type=file, got {attrs}")
            payload = tf.extractfile(m).read()
            if attrs.get("size") != str(len(payload)):
                raise AssertionError(f".MTREE {key}: size mismatch {attrs.get('size')} != {len(payload)}")
            exp_md5 = hashlib.md5(payload).hexdigest()
            exp_sha256 = hashlib.sha256(payload).hexdigest()
            if attrs.get("md5digest") != exp_md5:
                raise AssertionError(f".MTREE {key}: md5digest mismatch {attrs.get('md5digest')} != {exp_md5}")
            if attrs.get("sha256digest") != exp_sha256:
                raise AssertionError(
                    f".MTREE {key}: sha256digest mismatch {attrs.get('sha256digest')} != {exp_sha256}"
                )
            exp_mode = format(m.mode & 0o7777, "o")
            if attrs.get("mode") != exp_mode:
                raise AssertionError(f".MTREE {key}: mode mismatch {attrs.get('mode')} != {exp_mode}")


def install_simulated_arch_tools(bin_dir: Path, calls_log: Path) -> None:
    """Install faithful Python-backed `bsdtar` and `repo-add` mocks mirroring Arch pacman."""
    bin_dir.mkdir(parents=True, exist_ok=True)
    bsdtar_py = bin_dir / "bsdtar"
    bsdtar_py.write_text(
        f"""#!/usr/bin/env python3
import gzip, hashlib, io, os, stat, subprocess, sys, tarfile
from pathlib import Path

with open({str(calls_log)!r}, "a", encoding="utf-8") as fh:
    fh.write("bsdtar " + " ".join(sys.argv[1:]) + "\\n")

args = sys.argv[1:]
mode = None
archive_path = None
chdir = None
fmt = None
opts = ""
gzip_out = False
stdout_extract = False
targets = []

i = 0
while i < len(args):
    a = args[i]
    if a == "-C":
        chdir = args[i + 1]; i += 2; continue
    if a == "-f":
        archive_path = args[i + 1]; i += 2; continue
    if a.startswith("--format="):
        fmt = a.split("=", 1)[1]; i += 1; continue
    if a.startswith("--options="):
        opts = a.split("=", 1)[1]; i += 1; continue
    if a in ("--uid", "--gid", "--uname", "--gname"):
        i += 2; continue
    if a in ("--no-xattrs", "--no-mac-metadata", "--no-fflags"):
        i += 1; continue
    if a.startswith("-") and not a.startswith("--"):
        flags = a[1:]
        if "c" in flags: mode = "c"
        if "t" in flags: mode = "t"
        if "x" in flags: mode = "x"
        if "z" in flags: gzip_out = True
        if "O" in flags: stdout_extract = True
        if flags.endswith("f"):
            archive_path = args[i + 1]; i += 2; continue
        i += 1; continue
    targets.append(a)
    i += 1

def open_pkg(path_str):
    p = Path(path_str)
    data = p.read_bytes()
    if data[:4] == b"\\x28\\xb5\\x2f\\xfd":
        data = subprocess.run(["zstd", "-dc", str(p)], check=True, capture_output=True).stdout
    elif data[:2] == b"\\x1f\\x8b":
        data = gzip.decompress(data)
    return tarfile.open(fileobj=io.BytesIO(data), mode="r:")

if mode == "c" and fmt == "mtree":
    root = Path(chdir) if chdir else Path.cwd()
    lines = ["#mtree", "/set type=file uid=0 gid=0 mode=644"]
    def add_path(rel_p):
        full = root / rel_p
        st = full.lstat()
        mtime = f"{{int(st.st_mtime)}}.{{st.st_mtime_ns % 1000000000}}"
        m_oct = format(stat.S_IMODE(st.st_mode), "o")
        key = "./" + rel_p.as_posix()
        if stat.S_ISDIR(st.st_mode):
            lines.append(f"{{key}} time={{mtime}} mode={{m_oct}} type=dir")
            for child in sorted(full.iterdir(), key=lambda x: x.name):
                add_path(rel_p / child.name)
        elif stat.S_ISLNK(st.st_mode):
            lines.append(f"{{key}} time={{mtime}} mode=777 type=link link={{os.readlink(full)}}")
        else:
            raw = full.read_bytes()
            md5 = hashlib.md5(raw).hexdigest()
            sha = hashlib.sha256(raw).hexdigest()
            mode_tok = f" mode={{m_oct}}" if m_oct != "644" else ""
            lines.append(f"{{key}} time={{mtime}}{{mode_tok}} size={{len(raw)}} md5digest={{md5}} sha256digest={{sha}}")
    for t in targets:
        add_path(Path(t))
    out_bytes = ("\\n".join(lines) + "\\n").encode("utf-8")
    if gzip_out:
        out_bytes = gzip.compress(out_bytes, mtime=0)
    if archive_path == "-":
        sys.stdout.buffer.write(out_bytes)
    else:
        Path(archive_path).write_bytes(out_bytes)
    sys.exit(0)

if mode == "c":
    root = Path(chdir) if chdir else Path.cwd()
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.PAX_FORMAT) as tf:
        def filt(ti):
            ti.uid = 0; ti.gid = 0; ti.uname = "root"; ti.gname = "root"
            return ti
        for t in targets:
            tf.add(root / t, arcname=t, filter=filt)
    out = buf.getvalue()
    if gzip_out:
        out = gzip.compress(out, mtime=0)
    if archive_path == "-":
        sys.stdout.buffer.write(out)
    else:
        Path(archive_path).write_bytes(out)
    sys.exit(0)

if mode == "t":
    with open_pkg(archive_path) as tf:
        names = [m.name for m in tf.getmembers()]
    if targets:
        for t in targets:
            # Strict exact-name match just like real `bsdtar -tqf pkg .PKGINFO`!
            if t not in names:
                sys.stderr.write(f"bsdtar: {{t}}: Not found in archive\\n")
                sys.exit(1)
            print(t)
    else:
        for n in names:
            print(n)
    sys.exit(0)

if mode == "x" and stdout_extract:
    with open_pkg(archive_path) as tf:
        for t in targets:
            try:
                m = tf.getmember(t)
            except KeyError:
                sys.stderr.write(f"bsdtar: {{t}}: Not found in archive\\n")
                sys.exit(1)
            sys.stdout.buffer.write(tf.extractfile(m).read())
    sys.exit(0)

sys.stderr.write(f"unsupported mock bsdtar invocation: {{sys.argv}}\\n")
sys.exit(2)
""",
        encoding="utf-8",
    )
    bsdtar_py.chmod(0o755)

    repo_add_sh = bin_dir / "repo-add"
    repo_add_sh.write_text(
        f"""#!/usr/bin/env bash
set -euo pipefail
printf 'repo-add %s\\n' "$*" >> {str(calls_log)!r}
dbfile="$1"
pkgfile="$2"
case "$dbfile" in
  *.db.tar.gz) ;;
  *) echo "ERROR: Repository file '$dbfile' has an invalid extension." >&2; exit 1 ;;
esac
if [ ! -f "$pkgfile" ]; then
  echo "ERROR: File '$pkgfile' not found." >&2; exit 1
fi
if ! bsdtar -tqf "$pkgfile" .PKGINFO >/dev/null 2>&1; then
  echo "ERROR: '$pkgfile' is not a package file, skipping" >&2; exit 1
fi
pkgname=""
pkgver=""
arch=""
while IFS= read -r line; do
  case "$line" in
    ''|'#'*) continue ;;
  esac
  var="${{line%% = *}}"
  val="${{line#* = }}"
  case "$var" in
    pkgname) pkgname="$val" ;;
    pkgver) pkgver="$val" ;;
    arch) arch="$val" ;;
  esac
done < <(bsdtar -xOqf "$pkgfile" .PKGINFO)
if [ -z "$pkgname" ] || [ -z "$pkgver" ] || [ -z "$arch" ]; then
  echo "ERROR: Invalid package file '$pkgfile'." >&2; exit 1
fi
# Reject illegal double hyphen in pkgver (e.g. 0.9.1-rc1-1)
ver_part="${{pkgver%-*}}"
case "$ver_part" in
  *-*) echo "ERROR: Invalid pkgver '$pkgver' in '$pkgfile'." >&2; exit 1 ;;
esac
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
entry="${{pkgname}}-${{pkgver}}"
mkdir -p "$tmp/$entry"
printf '%%FILENAME%%\\n%s\\n\\n%%NAME%%\\n%s\\n\\n%%VERSION%%\\n%s\\n\\n%%ARCH%%\\n%s\\n' \
  "$(basename "$pkgfile")" "$pkgname" "$pkgver" "$arch" > "$tmp/$entry/desc"
bsdtar -tf "$pkgfile" > "$tmp/$entry/files"
tar -czf "$dbfile" -C "$tmp" "$entry/desc"
dbbase="${{dbfile%.tar.gz}}"
ln -sf "$(basename "$dbfile")" "$dbbase"
filesdb="${{dbfile/.db.tar.gz/.files.tar.gz}}"
tar -czf "$filesdb" -C "$tmp" "$entry/desc" "$entry/files"
ln -sf "$(basename "$filesdb")" "${{filesdb%.tar.gz}}"
""",
        encoding="utf-8",
    )
    repo_add_sh.chmod(0o755)


def load_tail_hw_module():
    spec = importlib.util.spec_from_file_location("tail_hw_60n", TAIL_HW_SCRIPT)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class Test60nArchOmarchyRepoAdd(unittest.TestCase):
    """1. Channel 9 Arch/Omarchy `.pkg.tar.zst` archive structure & `repo-add` hardening."""

    def _validate_pkg_archive(
        self,
        pkg_path: Path,
        *,
        expected_arch: str,
        expected_pkgver: str = "0.9.1-1",
    ) -> None:
        self.assertTrue(pkg_path.is_file() and pkg_path.stat().st_size > 0, f"missing pkg: {pkg_path}")
        raw_tar = decompress_zst(pkg_path)
        self.assertGreaterEqual(len(raw_tar), 512, "tar stream truncated")
        # Must be POSIX ustar/pax (`ustar\x0000`), NEVER legacy GNU tar (`ustar  \x00`)!
        magic_ver = raw_tar[257:265]
        self.assertEqual(
            magic_ver,
            b"ustar\x0000",
            f"{pkg_path.name}: expected POSIX pax/ustar header magic b'ustar\\x0000', got {magic_ver!r}",
        )

        with tarfile.open(fileobj=io.BytesIO(raw_tar), mode="r:") as tf:
            members = tf.getmembers()
            names = [m.name for m in members]
            self.assertGreaterEqual(len(names), 10)

            # Zero leading './' or '/' on ANY entry (bsdtar -tqf .PKGINFO fails on './.PKGINFO'!)
            for name in names:
                self.assertFalse(
                    name.startswith("./") or name.startswith("/"),
                    f"{pkg_path.name}: forbidden leading './' or '/' on archive entry {name!r}",
                )

            # Metadata files MUST appear FIRST in canonical pacman/makepkg order
            self.assertEqual(
                names[:3],
                [".PKGINFO", ".MTREE", ".INSTALL"],
                f"{pkg_path.name}: metadata entries must be first without './', got {names[:6]}",
            )

            # Root ownership (0:0) on EVERY archive entry (never leak builder UID/GID!)
            for m in members:
                self.assertEqual(m.uid, 0, f"{pkg_path.name}:{m.name}: uid must be 0, got {m.uid}")
                self.assertEqual(m.gid, 0, f"{pkg_path.name}:{m.name}: gid must be 0, got {m.gid}")
                self.assertIn(m.uname, ("root", ""), f"{pkg_path.name}:{m.name}: unexpected uname {m.uname!r}")
                self.assertIn(m.gname, ("root", ""), f"{pkg_path.name}:{m.name}: unexpected gname {m.gname!r}")

            # Metadata files must be regular 0644 files
            for meta in (".PKGINFO", ".MTREE", ".INSTALL"):
                mi = tf.getmember(meta)
                self.assertTrue(mi.isfile(), f"{meta} must be regular file")
                self.assertEqual(mi.mode & 0o777, 0o644, f"{meta} must have mode 0644, got {oct(mi.mode)}")

            # Strictly audit `.PKGINFO` via repo-add parser rules
            pkginfo_txt = tf.extractfile(".PKGINFO").read().decode("utf-8")
            kv = parse_pkginfo_like_repo_add(pkginfo_txt)
            self.assertEqual(kv.get("pkgname"), ["zedpl-bin"])
            self.assertEqual(kv.get("pkgbase"), ["zedpl-bin"])
            self.assertEqual(kv.get("pkgver"), [expected_pkgver])
            self.assertEqual(kv.get("arch"), [expected_arch])
            self.assertEqual(kv.get("license"), ["MIT"])
            self.assertEqual(kv.get("conflict"), ["zedpl"])
            for prov in ("zedpl", "zedc", "zedc-cross", "zedi", "zedsh"):
                self.assertIn(prov, kv.get("provides", []), f".PKGINFO missing provides = {prov}")
            self.assertRegex(kv.get("builddate", [""])[0], r"^[0-9]{9,}$")
            self.assertRegex(kv.get("size", [""])[0], r"^[1-9][0-9]*$")
            # Size must reflect payload size (`usr/`), NOT zero or bogus
            payload_bytes = sum(m.size for m in members if m.isfile() and m.name.startswith("usr/"))
            self.assertGreaterEqual(int(kv["size"][0]), payload_bytes)

            # Strictly audit gzipped `.MTREE` against every payload + metadata entry
            mtree_bytes = tf.extractfile(".MTREE").read()
            verify_mtree_against_tar(mtree_bytes, tf)

            # Audit 4 standalone executable binaries (no symlinks!)
            for tool in FOUR_BINS:
                m = tf.getmember(f"usr/bin/{tool}")
                self.assertTrue(m.isfile() and not m.issym(), f"usr/bin/{tool} must be standalone regular file")
                self.assertEqual(m.mode & 0o777, 0o755, f"usr/bin/{tool} must be 0755")

            # Audit pure-Zed runtime & all 12 canonical ZABI v1 backends
            for rt_rel in ("usr/lib/zed/rt/libzed_rt_pure.a", "usr/lib/zed/rt/zed_start.o"):
                m = tf.getmember(rt_rel)
                self.assertTrue(m.isfile() and m.size > 0, f"{rt_rel} missing or empty")
                self.assertEqual(m.mode & 0o777, 0o644, f"{rt_rel} must be 0644")
            for stem in CANONICAL_12_STEMS:
                be_rel = f"usr/lib/zed/backends/{stem}.so"
                m = tf.getmember(be_rel)
                self.assertTrue(m.isfile() and m.size > 0, f"{be_rel} missing or empty")
                self.assertEqual(m.mode & 0o777, 0o755, f"{be_rel} must be 0755")
            self.assertTrue(tf.getmember("usr/share/licenses/zedpl-bin/LICENSE").isfile())

            # Zero forbidden usr/bin/lib or usr/bin/lib64
            for name in names:
                self.assertFalse(
                    name == "usr/bin/lib"
                    or name.startswith("usr/bin/lib/")
                    or name == "usr/bin/lib64"
                    or name.startswith("usr/bin/lib64/"),
                    f"{pkg_path.name}: forbidden bin/lib path {name!r}",
                )

        # If real `bsdtar` is installed on host, run exact pacman `repo-add` bsdtar probes!
        if shutil.which("bsdtar"):
            for meta in (".PKGINFO", ".MTREE", ".INSTALL"):
                r = run_cmd(["bsdtar", "-tqf", str(pkg_path), meta])
                self.assertEqual(r.returncode, 0, f"real bsdtar -tqf {meta} failed: {r.stderr}")
            r_x = run_cmd(["bsdtar", "-xOqf", str(pkg_path), ".PKGINFO"])
            self.assertEqual(r_x.returncode, 0, f"real bsdtar -xOqf .PKGINFO failed: {r_x.stderr}")
            self.assertIn("pkgname = zedpl-bin", r_x.stdout)

    def test_01_local_mode_archive_structure_mtree_pax_and_optional_real_repo_add(self) -> None:
        with tempfile.TemporaryDirectory(prefix="agy60n_arch_local_") as td:
            tmp = Path(td)
            bundle = make_dummy_bundle(tmp)
            out_dir = tmp / "out"
            cmd = [
                "bash",
                str(BUILD_ARCH_SCRIPT),
                "--mode",
                "local",
                "--tag",
                "v0.9.1",
                "--bundle-dir",
                str(bundle),
                "--out-dir",
                str(out_dir),
                "--license",
                str(LICENSE_PATH),
                "--require-pure-rt",
                "--require-cross",
                "--require-backends",
            ]
            if shutil.which("repo-add"):
                cmd.append("--require-repo-add")
            proc = run_cmd(cmd)
            self.assertEqual(proc.returncode, 0, f"build_arch_packages.sh failed:\n{proc.stderr}\n{proc.stdout}")

            for arch in ("x86_64", "aarch64"):
                pkg = out_dir / arch / f"zedpl-bin-0.9.1-1-{arch}.pkg.tar.zst"
                self._validate_pkg_archive(pkg, expected_arch=arch, expected_pkgver="0.9.1-1")
                if shutil.which("repo-add"):
                    db = out_dir / arch / "zedpl.db.tar.gz"
                    self.assertTrue(db.is_file() and db.stat().st_size > 0, f"missing real repo-add DB: {db}")
                    with tarfile.open(db, "r:gz") as dbf:
                        self.assertIn("zedpl-bin-0.9.1-1/desc", dbf.getnames())

    def test_02_simulated_arch_bsdtar_and_repo_add_end_to_end_plus_relative_outdir(self) -> None:
        """Exercises the exact Arch container bsdtar + repo-add path (including relative --out-dir)."""
        with tempfile.TemporaryDirectory(prefix="agy60n_arch_bsdtar_") as td:
            tmp = Path(td)
            bundle = make_dummy_bundle(tmp)
            mock_bin = tmp / "mock_arch_bin"
            calls_log = tmp / "arch_calls.log"
            install_simulated_arch_tools(mock_bin, calls_log)
            env = dict(os.environ, PATH=f"{mock_bin}:{os.environ.get('PATH', '')}")

            proc = run_cmd(
                [
                    "bash",
                    str(BUILD_ARCH_SCRIPT),
                    "--mode",
                    "local",
                    "--require-repo-add",
                    "--require-pure-rt",
                    "--require-cross",
                    "--require-backends",
                    "--tag",
                    "v0.9.1",
                    "--bundle-dir",
                    str(bundle),
                    "--out-dir",
                    "rel-out",
                    "--license",
                    str(LICENSE_PATH),
                ],
                cwd=tmp,
                env=env,
            )
            self.assertEqual(proc.returncode, 0, f"bsdtar+repo-add path failed:\n{proc.stderr}\n{proc.stdout}")
            calls = calls_log.read_text(encoding="utf-8")
            self.assertIn("bsdtar ", calls, "build_arch_packages.sh must prefer bsdtar when available")
            self.assertIn("--format=mtree", calls, "build_arch_packages.sh must build .MTREE via bsdtar")
            self.assertIn("repo-add ", calls, "build_arch_packages.sh must invoke repo-add")

            out_dir = tmp / "rel-out"
            for arch in ("x86_64", "aarch64"):
                pkg = out_dir / arch / f"zedpl-bin-0.9.1-1-{arch}.pkg.tar.zst"
                self._validate_pkg_archive(pkg, expected_arch=arch, expected_pkgver="0.9.1-1")
                db = out_dir / arch / "zedpl.db.tar.gz"
                self.assertTrue(db.is_file(), f"missing {db}")
                self.assertTrue((out_dir / arch / "zedpl.db").is_symlink(), "missing zedpl.db symlink")
                with tarfile.open(db, "r:gz") as dbf:
                    self.assertIn("zedpl-bin-0.9.1-1/desc", dbf.getnames())
                    desc = dbf.extractfile("zedpl-bin-0.9.1-1/desc").read().decode("utf-8")
                    self.assertIn("zedpl-bin", desc)
                    self.assertIn("0.9.1-1", desc)
                    self.assertIn(arch, desc)

    def test_03_prerelease_tag_sanitizes_arch_pkgver_hyphen_and_negative_controls(self) -> None:
        with tempfile.TemporaryDirectory(prefix="agy60n_arch_neg_") as td:
            tmp = Path(td)
            bundle = make_dummy_bundle(tmp)
            mock_bin = tmp / "mock_arch_bin"
            calls_log = tmp / "arch_calls.log"
            install_simulated_arch_tools(mock_bin, calls_log)
            env = dict(os.environ, PATH=f"{mock_bin}:{os.environ.get('PATH', '')}")

            # Pre-release tag v0.9.1-rc.1 must sanitize '-' -> '_' in Arch pkgver (Arch forbids '-' in pkgver!)
            out_pre = tmp / "out_pre"
            proc_pre = run_cmd(
                [
                    "bash",
                    str(BUILD_ARCH_SCRIPT),
                    "--mode",
                    "local",
                    "--require-repo-add",
                    "--require-pure-rt",
                    "--require-cross",
                    "--require-backends",
                    "--tag",
                    "v0.9.1-rc.1",
                    "--bundle-dir",
                    str(bundle),
                    "--out-dir",
                    str(out_pre),
                    "--license",
                    str(LICENSE_PATH),
                ],
                env=env,
            )
            self.assertEqual(proc_pre.returncode, 0, f"pre-release tag failed:\n{proc_pre.stderr}")
            for arch in ("x86_64", "aarch64"):
                pkg = out_pre / arch / f"zedpl-bin-0.9.1_rc.1-1-{arch}.pkg.tar.zst"
                self._validate_pkg_archive(pkg, expected_arch=arch, expected_pkgver="0.9.1_rc.1-1")

            # Fail-closed: forbidden bin/lib present in bundle
            bad_bin_lib = make_dummy_bundle(tmp / "bad_bl", add_forbidden_bin_lib=True)
            r_bl = run_cmd(
                [
                    "bash",
                    str(BUILD_ARCH_SCRIPT),
                    "--mode",
                    "local",
                    "--tag",
                    "v0.9.1",
                    "--bundle-dir",
                    str(bad_bin_lib),
                    "--out-dir",
                    str(tmp / "out_bl"),
                    "--license",
                    str(LICENSE_PATH),
                ]
            )
            self.assertNotEqual(r_bl.returncode, 0, "forbidden bin/lib must fail closed")

            # Fail-closed: missing zedc-cross with --require-cross
            bad_cross = make_dummy_bundle(tmp / "bad_cross", include_cross=False)
            r_cross = run_cmd(
                [
                    "bash",
                    str(BUILD_ARCH_SCRIPT),
                    "--mode",
                    "local",
                    "--require-cross",
                    "--tag",
                    "v0.9.1",
                    "--bundle-dir",
                    str(bad_cross),
                    "--out-dir",
                    str(tmp / "out_cross"),
                    "--license",
                    str(LICENSE_PATH),
                ]
            )
            self.assertNotEqual(r_cross.returncode, 0, "missing zedc-cross must fail closed")

            # Fail-closed: missing backend with --require-backends
            bad_be = make_dummy_bundle(tmp / "bad_be", include_backends=False)
            r_be = run_cmd(
                [
                    "bash",
                    str(BUILD_ARCH_SCRIPT),
                    "--mode",
                    "local",
                    "--require-backends",
                    "--tag",
                    "v0.9.1",
                    "--bundle-dir",
                    str(bad_be),
                    "--out-dir",
                    str(tmp / "out_be"),
                    "--license",
                    str(LICENSE_PATH),
                ]
            )
            self.assertNotEqual(r_be.returncode, 0, "missing backends must fail closed")

            # Docker mode installs libarchive + zstd + pacman-contrib via pacman -Syu
            src = BUILD_ARCH_SCRIPT.read_text(encoding="utf-8")
            self.assertIn("libarchive", src, "docker mode must explicitly ensure libarchive (bsdtar) is installed")
            self.assertIn("pacman -Syu --noconfirm", src)
            self.assertNotRegex(src, r"pacman\s+-Sy(?:\s|$)")


class Test60nTailHwAuditSources(unittest.TestCase):
    """2. `scripts/test_zero_c_shim_s1_tail_hw.py` `audit_tail_sources` validation."""

    def _populate_valid_tail_dir(
        self,
        tail_dir: Path,
        mod,
        *,
        include_bytes_abi: bool = True,
        audit_tests: tuple[str, ...] = (),
        extra_files: tuple[str, ...] = (),
        omit: set[str] | None = None,
    ) -> None:
        omit = omit or set()
        tail_dir.mkdir(parents=True, exist_ok=True)
        minimal_src = "PortCaps = [];\n\nlocal helper(x: int) -> int = x + 1;\n"
        for unit in mod.TAIL_RUNTIME_UNITS:
            fname = f"{unit}.zed"
            if fname not in omit:
                (tail_dir / fname).write_text(minimal_src, encoding="utf-8")
        if include_bytes_abi and "s1_tail_bytes_abi.zed" not in omit:
            (tail_dir / "s1_tail_bytes_abi.zed").write_text(minimal_src, encoding="utf-8")
        for core in ("rt_s1_tail_rtg_tests.zed", "s1_tail_showcase_app.zed"):
            if core not in omit:
                (tail_dir / core).write_text(minimal_src, encoding="utf-8")
        for fname in (*audit_tests, *extra_files):
            (tail_dir / fname).write_text(minimal_src, encoding="utf-8")

    def _make_noop_compiler(self, tmp: Path) -> Path:
        comp = tmp / "fake_zedc"
        comp.write_text("#!/usr/bin/env sh\nexit 0\n", encoding="utf-8")
        comp.chmod(0o755)
        return comp

    def test_01_accepts_real_repo_tail_dir_including_extra_audit_rtg_tests(self) -> None:
        mod = load_tail_hw_module()
        with tempfile.TemporaryDirectory(prefix="agy60n_tail_real_") as td:
            comp = self._make_noop_compiler(Path(td))
            # Must NOT raise RuntimeError on the real 24-file zed/prelude/rt_exports_s1_tail/!
            mod.audit_tail_sources(REPO_ROOT, comp, None)

    def test_02_accepts_zero_or_many_audit_rtg_tests_with_or_without_bytes_abi(self) -> None:
        mod = load_tail_hw_module()
        with tempfile.TemporaryDirectory(prefix="agy60n_tail_ok_") as td:
            tmp = Path(td)
            comp = self._make_noop_compiler(tmp)
            for idx, (inc_bytes, audits) in enumerate(
                [
                    (False, ()),
                    (True, ()),
                    (False, ("audit_60n_extra_rtg_tests.zed",)),
                    (
                        True,
                        (
                            "audit_57f_s1_bytes_empty_single_rtg_tests.zed",
                            "audit_59n_gate5_sigsegv_rtg_tests.zed",
                            "audit_60n_future_rtg_tests.zed",
                        ),
                    ),
                ]
            ):
                fake_repo = tmp / f"repo_{idx}"
                tail_dir = fake_repo / "zed/prelude/rt_exports_s1_tail"
                self._populate_valid_tail_dir(tail_dir, mod, include_bytes_abi=inc_bytes, audit_tests=audits)
                mod.audit_tail_sources(fake_repo, comp, None)

    def test_03_fails_closed_on_missing_runtime_unit_or_rogue_non_test_file(self) -> None:
        mod = load_tail_hw_module()
        with tempfile.TemporaryDirectory(prefix="agy60n_tail_fail_") as td:
            tmp = Path(td)
            comp = self._make_noop_compiler(tmp)

            # Missing one of the 19 required runtime units MUST fail closed
            r_miss_rt = tmp / "miss_rt"
            self._populate_valid_tail_dir(
                r_miss_rt / "zed/prelude/rt_exports_s1_tail",
                mod,
                omit={"s1_tail_dl_zabi_abi.zed"},
            )
            with self.assertRaises(RuntimeError):
                mod.audit_tail_sources(r_miss_rt, comp, None)

            # Missing showcase or core RTG test MUST fail closed
            for missing_core in ("rt_s1_tail_rtg_tests.zed", "s1_tail_showcase_app.zed"):
                r_miss_core = tmp / f"miss_{missing_core}"
                self._populate_valid_tail_dir(
                    r_miss_core / "zed/prelude/rt_exports_s1_tail",
                    mod,
                    omit={missing_core},
                )
                with self.assertRaises(RuntimeError):
                    mod.audit_tail_sources(r_miss_core, comp, None)

            # Rogue non-test files MUST fail closed
            for rogue in ("s1_tail_rogue_abi.zed", "scratch.zed", "audit_bad_name.zed"):
                r_rogue = tmp / f"rogue_{rogue}"
                self._populate_valid_tail_dir(
                    r_rogue / "zed/prelude/rt_exports_s1_tail",
                    mod,
                    extra_files=(rogue,),
                )
                with self.assertRaises(RuntimeError, msg=f"rogue file {rogue} must be rejected"):
                    mod.audit_tail_sources(r_rogue, comp, None)


class Test60nVscodeExtensionReadiness(unittest.TestCase):
    """3. VS Code Extension (`zed/tooling/vscode_ext/` & `editors/textmate/`) v0.9.1 readiness."""

    def _read_zed_tool_version(self) -> str:
        src = VERSION_INFO_ZED.read_text(encoding="utf-8")
        m = re.search(r'ZED_TOOL_VERSION\s*:\s*Utf8String\s*=\s*"([^"]+)"', src)
        self.assertIsNotNone(m, "missing ZED_TOOL_VERSION in version_info.zed")
        return m.group(1)

    def test_01_branding_four_binaries_and_single_source_version_sync(self) -> None:
        zed_ver = self._read_zed_tool_version()
        vs_pkg = json.loads((VSCODE_EXT_DIR / "package.json").read_text(encoding="utf-8"))
        tm_pkg = json.loads((TEXTMATE_DIR / "package.json").read_text(encoding="utf-8"))

        # Strict zedpl branding & clean metadata
        for label, pkg in (("vscode_ext", vs_pkg), ("textmate", tm_pkg)):
            self.assertEqual(pkg.get("publisher"), "zedpl", f"{label}: publisher must be zedpl")
            self.assertEqual(pkg.get("homepage"), "https://zedpl.org/", f"{label}: homepage mismatch")
            self.assertEqual(
                pkg.get("repository", {}).get("url"),
                "https://github.com/ZedPL/zedc.git",
                f"{label}: repository.url mismatch",
            )
            self.assertEqual(
                pkg.get("bugs", {}).get("url"),
                "https://github.com/ZedPL/zedc/issues",
                f"{label}: bugs.url mismatch",
            )
            # Must stay synchronized with ZED_TOOL_VERSION (and strictly > already-published 0.1.0!)
            self.assertEqual(pkg.get("version"), zed_ver, f"{label}: version must match ZED_TOOL_VERSION")
            self.assertNotEqual(pkg.get("version"), "0.1.0", f"{label}: must never regress to 0.1.0")
            ver_tuple = tuple(int(x) for x in pkg["version"].split("-")[0].split("."))
            self.assertGreaterEqual(ver_tuple, (0, 9, 0), f"{label}: version must be >= 0.9.0")
            # All 4 binaries documented & indexed
            for tool in FOUR_BINS:
                self.assertIn(tool, pkg.get("description", ""), f"{label}: description missing {tool}")
                self.assertIn(tool, pkg.get("keywords", []), f"{label}: keywords missing {tool}")
            first_line = pkg["contributes"]["languages"][0]["firstLine"]
            for sh in (
                "#!/usr/bin/env zedc",
                "#!/usr/bin/env zedc-cross",
                "#!/usr/bin/env zedi",
                "#!/usr/bin/env zedsh",
                "#!/usr/bin/env zed",
            ):
                self.assertRegex(sh, first_line, f"{label}: firstLine must match {sh}")

        # Zero legacy branding across shipped extension & TextMate files
        legacy_re = re.compile("zed" + "lang", re.IGNORECASE)
        for p in (
            VSCODE_EXT_DIR / "package.json",
            VSCODE_EXT_DIR / "README.md",
            VSCODE_EXT_DIR / "CHANGELOG.md",
            VSCODE_EXT_DIR / "syntaxes/zed.tmLanguage.json",
            VSCODE_EXT_DIR / "language-configuration.json",
            VSCODE_EXT_DIR / "snippets/zed.json",
            TEXTMATE_DIR / "package.json",
            TEXTMATE_DIR / "README.md",
            TEXTMATE_DIR / "CHANGELOG.md",
            TEXTMATE_DIR / "zed.tmLanguage.json",
        ):
            self.assertIsNone(legacy_re.search(p.read_text(encoding="utf-8")), f"legacy branding in {p}")

        # Verify verify_grammar.mjs and smoke.test.js read ZED_TOOL_VERSION dynamically (no hardcoded "0.9.0" landmine!)
        vg_src = (TEXTMATE_DIR / "verify_grammar.mjs").read_text(encoding="utf-8")
        smoke_src = (VSCODE_EXT_DIR / "test/smoke.test.js").read_text(encoding="utf-8")
        self.assertIn("version_info.zed", vg_src, "verify_grammar.mjs must sync expected version from version_info.zed")
        self.assertIn("ZED_TOOL_VERSION", vg_src, "verify_grammar.mjs must read ZED_TOOL_VERSION")
        self.assertNotIn('pkg.version !== "0.9.0"', vg_src, "verify_grammar.mjs must not hardcode 0.9.0")
        self.assertIn("version_info.zed", smoke_src, "smoke.test.js must sync expected version from version_info.zed")
        self.assertIn("ZED_TOOL_VERSION", smoke_src, "smoke.test.js must read ZED_TOOL_VERSION")
        self.assertNotIn('assert.strictEqual(pkg.version, "0.9.0")', smoke_src, "smoke.test.js must not hardcode 0.9.0")

    def test_02_textmate_parity_and_v091_syntax_highlighting(self) -> None:
        # Byte-identical sync between editors/textmate and zed/tooling/vscode_ext
        sync_proc = run_cmd(["bash", str(REPO_ROOT / "scripts/sync_shipped_assets.sh"), "--check", "--ext-only"])
        self.assertEqual(sync_proc.returncode, 0, f"asset sync check failed:\n{sync_proc.stderr}\n{sync_proc.stdout}")

        # Run full upstream TextMate verifier & VS Code smoke suite
        vg_proc = run_cmd(["node", str(TEXTMATE_DIR / "verify_grammar.mjs")])
        self.assertEqual(vg_proc.returncode, 0, f"verify_grammar.mjs failed:\n{vg_proc.stderr}\n{vg_proc.stdout}")
        sm_proc = run_cmd(["node", str(VSCODE_EXT_DIR / "test/smoke.test.js")])
        self.assertEqual(sm_proc.returncode, 0, f"smoke.test.js failed:\n{sm_proc.stderr}\n{sm_proc.stdout}")

        # Direct tokenization check on zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json for
        # `.acc`, `.acc'`, `@dense`, `><`, and `Complex`/`Quat`/`Oct` (both parameterized and bare type refs!).
        node_probe = r"""
import fs from "node:fs";
import path from "node:path";

const grammarPath = process.argv[1];
const grammar = JSON.parse(fs.readFileSync(grammarPath, "utf8"));
const compiled = new Map();
const getRe = (p) => {
  let r = compiled.get(p);
  if (!r) { r = new RegExp(p, "dg"); compiled.set(p, r); }
  return r;
};
function resolve(list, out = [], seen = new Set()) {
  for (const r of list || []) {
    if (r.include) {
      if (seen.has(r.include)) continue;
      seen.add(r.include);
      if (r.include === "$self") resolve(grammar.patterns, out, seen);
      else if (r.include.startsWith("#")) {
        const tgt = grammar.repository[r.include.slice(1)];
        if (tgt.patterns && !tgt.begin && !tgt.match) resolve(tgt.patterns, out, seen);
        else out.push(tgt);
      }
    } else out.push(r);
  }
  return out;
}
const rules = resolve(grammar.patterns);
function tokenizeLine(line) {
  const toks = [];
  let pos = 0;
  while (pos < line.length) {
    let best = null;
    for (const rule of rules) {
      if (!rule.match) continue;
      const re = getRe(rule.match);
      re.lastIndex = pos;
      const m = re.exec(line);
      if (m && (!best || m.index < best.m.index)) {
        best = { rule, m };
        if (m.index === pos) break;
      }
    }
    if (!best) { toks.push({ text: line.slice(pos), scopes: [] }); break; }
    if (best.m.index > pos) toks.push({ text: line.slice(pos, best.m.index), scopes: [] });
    const full = best.m[0];
    const start = best.m.index;
    const base = best.rule.name ? [best.rule.name] : [];
    const caps = best.rule.captures;
    if (caps && best.m.indices) {
      const evs = [];
      for (const [k, spec] of Object.entries(caps)) {
        const g = Number(k);
        if (!Number.isInteger(g) || g === 0 || !best.m.indices[g]) continue;
        const [s, e] = best.m.indices[g];
        if (s >= start && e <= start + full.length && s < e) evs.push({ s, e, name: spec.name });
      }
      evs.sort((a, b) => a.s - b.s || b.e - a.e);
      let cur = start;
      for (const ev of evs) {
        if (ev.s < cur) continue;
        if (ev.s > cur) toks.push({ text: line.slice(cur, ev.s), scopes: base });
        toks.push({ text: line.slice(ev.s, ev.e), scopes: ev.name ? [...base, ev.name] : base });
        cur = ev.e;
      }
      if (cur < start + full.length) toks.push({ text: line.slice(cur, start + full.length), scopes: base });
    } else {
      toks.push({ text: full, scopes: base });
    }
    pos = Math.max(pos + 1, start + full.length);
  }
  return toks;
}

const sample = [
  "@dense",
  "struct WaveState { z: Complex(f64), q: Quat(f32), o: Oct(f64), c_ref: Complex, q_ref: Quat, o_ref: Oct }",
  "run(xs: [int]) -> int {",
  "  tot = xs >< (+) tree;",
  "  loop i { initial .acc = tot; while i < xs.len; .acc' = .acc + xs[i]; }.acc",
  "}",
];
const all = sample.flatMap(tokenizeLine);
const has = (txt, sc) => all.some((t) => t.text === txt && t.scopes.some((s) => s === sc || s.startsWith(sc + ".")));
const checks = [
  ["dense", "storage.modifier.annotation.dense.zed"],
  ["><", "keyword.operator.reduction.zed"],
  ["acc", "variable.other.exposed.zed"],
  ["'", "punctuation.accessor.prime.zed"],
  ["Complex", "support.type.algebra.hurwitz.zed"],
  ["Quat", "support.type.algebra.hurwitz.zed"],
  ["Oct", "support.type.algebra.hurwitz.zed"],
];
for (const [txt, sc] of checks) {
  if (!has(txt, sc)) {
    throw new Error(`Missing scope ${sc} for token ${JSON.stringify(txt)}`);
  }
}
// Verify BOTH parameterized Complex(f64) and bare Complex/Quat/Oct get hurwitz scope (2 occurrences each!)
for (const h of ["Complex", "Quat", "Oct"]) {
  const hits = all.filter((t) => t.text === h && t.scopes.includes("support.type.algebra.hurwitz.zed"));
  if (hits.length !== 2) {
    throw new Error(`Expected 2 hurwitz hits (parameterized + bare) for ${h}, got ${hits.length}`);
  }
}
console.log("VSCODE_SYNTAX_HIGHLIGHT_60N_OK");
"""
        probe_proc = run_cmd(
            ["node", "--input-type=module", "-e", node_probe, "--", str(VSCODE_EXT_DIR / "syntaxes/zed.tmLanguage.json")]
        )
        self.assertEqual(probe_proc.returncode, 0, f"syntax highlight probe failed:\n{probe_proc.stderr}\n{probe_proc.stdout}")
        self.assertIn("VSCODE_SYNTAX_HIGHLIGHT_60N_OK", probe_proc.stdout)

    def test_03_vsce_package_dry_run_if_available(self) -> None:
        vsce = shutil.which("vsce")
        if not vsce:
            self.skipTest("vsce not installed locally")
        with tempfile.TemporaryDirectory(prefix="agy60n_vsix_") as td:
            vsix_path = Path(td) / "zed-vscode.vsix"
            proc = run_cmd([vsce, "package", "--no-dependencies", "--out", str(vsix_path)], cwd=VSCODE_EXT_DIR)
            self.assertEqual(proc.returncode, 0, f"vsce package failed:\n{proc.stderr}\n{proc.stdout}")
            self.assertTrue(vsix_path.is_file() and vsix_path.stat().st_size > 0)
            with zipfile.ZipFile(vsix_path) as zf:
                names = set(zf.namelist())
                for req in (
                    "extension/package.json",
                    "extension/syntaxes/zed.tmLanguage.json",
                    "extension/language-configuration.json",
                    "extension/snippets/zed.json",
                    "extension/src/extension.js",
                    "extension/out/renderer.mjs",
                ):
                    self.assertIn(req, names, f"VSIX missing {req}")


if __name__ == "__main__":
    unittest.main()
