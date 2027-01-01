#!/usr/bin/env bash
# Single source of truth for building Arch Linux / Omarchy `.pkg.tar.zst` packages
# (`x86_64` and `aarch64`) and pacman repository databases (`zedpl.db.tar.gz`) (P14).
#
# Installs all four genuinely separate standalone binaries (`zedc` host-only
# static compiler, `zedc-cross` cross-target compiler, `zedi` interpreter/JIT/REPL,
# and `zedsh` shell) plus the pure-Zed runtime (`usr/lib/zed/rt/libzed_rt_pure.a`,
# `usr/lib/zed/rt/zed_start.o`), orthogonal backend dynlibs (`usr/lib/zed/backends/libzed_*`),
# and 3-tier libzed (`usr/lib/libzed/{src/,zir/,libzed.so,.zed_meta}`).
#
# Usage:
#   packaging/omarchy/build_arch_packages.sh --tag <tag> --bundle-dir <dir> --out-dir <dir> \
#     [--license <path>] [--mode docker|local] [--arch-image <ref>] [--arch-archive-date <YYYY/MM/DD>] \
#     [--require-repo-add] [--require-pure-rt] [--require-cross] [--require-backends] [--require-libzed]
#
# Environment:
#   ARCH_IMAGE_REF     Pinned Arch Linux container image reference with a full @sha256:<64-hex>
#                      digest (floating :latest or tag-only references are rejected fail-closed).
#   ARCH_ARCHIVE_DATE  Dated Arch Linux Archive snapshot (YYYY/MM/DD) used for reproducible
#                      pacman package installs inside the container.
set -euo pipefail

die() {
  echo "build_arch_packages: ERROR: $*" >&2
  exit 1
}

TAG_NAME=""
BUNDLE_DIR=""
OUT_DIR=""
LICENSE_PATH=""
MODE="docker"
REQUIRE_REPO_ADD=0
REQUIRE_PURE_RT="${ZED_REQUIRE_PURE_RT:-0}"
REQUIRE_CROSS="${ZED_REQUIRE_CROSS:-0}"
REQUIRE_BACKENDS="${ZED_REQUIRE_BACKENDS:-0}"
REQUIRE_LIBZED="${ZED_REQUIRE_LIBZED:-0}"
# P7: Pinned official library/archlinux base image (2026-12-20 OCI index digest)
ARCH_IMAGE_REF="${ARCH_IMAGE_REF:-archlinux:base-20261220.0.641360@sha256:ff915a70e9b20e35d4bd0b596df4d5955ad252c3df03b9fcc8f71890ea5ae334}"
# P7: Dated Arch Linux Archive snapshot matching the pinned base image date
ARCH_ARCHIVE_DATE="${ARCH_ARCHIVE_DATE:-2026/12/20}"

while [ $# -gt 0 ]; do
  case "$1" in
    --tag) TAG_NAME="$2"; shift 2 ;;
    --bundle-dir) BUNDLE_DIR="$2"; shift 2 ;;
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --license) LICENSE_PATH="$2"; shift 2 ;;
    --mode) MODE="$2"; shift 2 ;;
    --arch-image) ARCH_IMAGE_REF="$2"; shift 2 ;;
    --arch-archive-date) ARCH_ARCHIVE_DATE="$2"; shift 2 ;;
    --require-repo-add) REQUIRE_REPO_ADD=1; shift 1 ;;
    --require-pure-rt) REQUIRE_PURE_RT=1; shift 1 ;;
    --require-rt-shim) shift 1 ;; # deprecated compat flag (no-op after Zero-C-Shim cutover)
    --require-cross) REQUIRE_CROSS=1; shift 1 ;;
    --require-backends) REQUIRE_BACKENDS=1; shift 1 ;;
    --require-libzed) REQUIRE_LIBZED=1; shift 1 ;;
    *) die "unknown argument: $1" ;;
  esac
done

[ -n "$TAG_NAME" ] || die "--tag is required"
[ -n "$BUNDLE_DIR" ] || die "--bundle-dir is required"
[ -n "$OUT_DIR" ] || die "--out-dir is required"

SCRIPT_ABS="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"
REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
if [ -z "$LICENSE_PATH" ]; then
  LICENSE_PATH="${REPO_ROOT}/LICENSE"
fi

VER="${TAG_NAME#v}"
case "$VER" in
  ""|*[!0-9A-Za-z._+-]*)
    die "invalid release tag/version: ${TAG_NAME}"
    ;;
esac

[ -d "$BUNDLE_DIR" ] || die "bundle directory not found: ${BUNDLE_DIR}"
[ -f "$LICENSE_PATH" ] || die "LICENSE file not found: ${LICENSE_PATH}"

mkdir -p "${OUT_DIR}/x86_64" "${OUT_DIR}/aarch64"
OUT_ABS="$(cd "$OUT_DIR" && pwd)"

if [ "$MODE" = "docker" ]; then
  case "$ARCH_IMAGE_REF" in
    ""|*:latest|*:latest@*|*[[:space:]]*)
      die "ARCH_IMAGE_REF must be a non-latest @sha256-pinned image reference: ${ARCH_IMAGE_REF}"
      ;;
  esac
  if [[ ! "$ARCH_IMAGE_REF" =~ ^[^[:space:]@]+@sha256:[0-9a-fA-F]{64}$ ]]; then
    die "ARCH_IMAGE_REF must include a full @sha256:<64-hex> digest: ${ARCH_IMAGE_REF}"
  fi
  if [[ ! "$ARCH_ARCHIVE_DATE" =~ ^[0-9]{4}/[0-9]{2}/[0-9]{2}$ ]]; then
    die "ARCH_ARCHIVE_DATE must be formatted as YYYY/MM/DD: ${ARCH_ARCHIVE_DATE}"
  fi

  BUNDLE_ABS="$(cd "$BUNDLE_DIR" && pwd)"
  LICENSE_ABS="$(cd "$(dirname "$LICENSE_PATH")" && pwd)/$(basename "$LICENSE_PATH")"

  docker run --rm \
    -e "ZED_REQUIRE_PURE_RT=${REQUIRE_PURE_RT}" \
    -e "ZED_REQUIRE_CROSS=${REQUIRE_CROSS}" \
    -e "ZED_REQUIRE_BACKENDS=${REQUIRE_BACKENDS}" \
    -e "ZED_REQUIRE_LIBZED=${REQUIRE_LIBZED}" \
    -e "SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-1767225600}" \
    -v "${BUNDLE_ABS}:/work/bundle:ro" \
    -v "${LICENSE_ABS}:/work/LICENSE:ro" \
    -v "${SCRIPT_ABS}:/work/build_arch_packages.sh:ro" \
    -v "${OUT_ABS}:/work/out" \
    "$ARCH_IMAGE_REF" bash -euo pipefail -c '
      printf '\''Server = https://archive.archlinux.org/repos/%s/$repo/os/$arch\n'\'' "$2" > /etc/pacman.d/mirrorlist
      pacman -Syu --noconfirm --needed zstd libarchive pacman-contrib
      exec bash /work/build_arch_packages.sh \
        --mode local \
        --require-repo-add \
        --require-pure-rt \
        --tag "$1" \
        --bundle-dir /work/bundle \
        --license /work/LICENSE \
        --out-dir /work/out
    ' _ "${TAG_NAME}" "${ARCH_ARCHIVE_DATE}"
  exit 0
fi

[ "$MODE" = "local" ] || die "invalid --mode: ${MODE} (expected docker or local)"

command -v zstd >/dev/null 2>&1 || die "zstd not found on PATH"
if [ "$REQUIRE_REPO_ADD" -eq 1 ]; then
  command -v bsdtar >/dev/null 2>&1 || die "bsdtar (libarchive) not found on PATH (--require-repo-add set)"
  command -v repo-add >/dev/null 2>&1 || die "repo-add not found on PATH (--require-repo-add set)"
fi

# Arch Linux forbids '-' inside pkgver (before '-pkgrel'). Standard X.Y.Z tags stay identical;
# pre-release tags (e.g. 0.9.1-rc.1) normalize '-' -> '_' so repo-add/pacman never reject them.
PKGVER="${VER//-/_}"

INSTALL_HOOK="${BUNDLE_DIR}/dist-channels/omarchy/zedpl-bin.install"
[ -f "$INSTALL_HOOK" ] || die "missing Omarchy install hook: ${INSTALL_HOOK}"

ZED_ARCH_TMPDIR="$(mktemp -d)"
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'rm -rf "$ZED_ARCH_TMPDIR"' EXIT

CANONICAL_BACKEND_STEMS=(
  libzed_be_x64
  libzed_be_arm64
  libzed_be_riscv64
  libzed_be_wasm
  libzed_be_kintex7
  libzed_be_ptx
  libzed_be_spirv
  libzed_be_mcu
  libzed_os_linux
  libzed_os_macos
  libzed_os_windows
  libzed_os_wasi
)

build_pkg() {
  local arch="$1"
  local src="${BUNDLE_DIR}/extracted/${arch}-linux"
  local pkgroot="${ZED_ARCH_TMPDIR}/pkgroot_${arch}"

  local bin
  for bin in zedc zedi zedsh; do
    [ -f "${src}/bin/${bin}" ] && [ ! -L "${src}/bin/${bin}" ] && [ -s "${src}/bin/${bin}" ] \
      || die "missing standalone ${bin} binary for ${arch}: ${src}/bin/${bin}"
  done
  [ ! -e "${src}/bin/lib" ] && [ ! -L "${src}/bin/lib" ] || die "forbidden bin/lib directory present in ${src}/bin/lib"
  [ ! -e "${src}/bin/lib64" ] && [ ! -L "${src}/bin/lib64" ] || die "forbidden bin/lib64 directory present in ${src}/bin/lib64"

  rm -rf "$pkgroot"
  mkdir -p "${pkgroot}/usr/bin" "${pkgroot}/usr/share/licenses/zedpl-bin"
  install -m755 "${src}/bin/zedc" "${pkgroot}/usr/bin/zedc"
  local has_cross=0
  if [ -e "${src}/bin/zedc-cross" ] || [ -L "${src}/bin/zedc-cross" ]; then
    [ -f "${src}/bin/zedc-cross" ] && [ ! -L "${src}/bin/zedc-cross" ] && [ -s "${src}/bin/zedc-cross" ] \
      || die "zedc-cross must be a non-empty standalone binary for ${arch}: ${src}/bin/zedc-cross"
    install -m755 "${src}/bin/zedc-cross" "${pkgroot}/usr/bin/zedc-cross"
    has_cross=1
  elif [ "$REQUIRE_CROSS" = "1" ]; then
    die "missing zedc-cross binary for ${arch}: ${src}/bin/zedc-cross"
  fi
  install -m755 "${src}/bin/zedi" "${pkgroot}/usr/bin/zedi"
  install -m755 "${src}/bin/zedsh" "${pkgroot}/usr/bin/zedsh"
  if [ -e "${src}/lib/zed/rt/libzed_rt_pure.a" ] || [ -L "${src}/lib/zed/rt/libzed_rt_pure.a" ] \
    || [ -e "${src}/lib/zed/rt/zed_start.o" ] || [ -L "${src}/lib/zed/rt/zed_start.o" ] \
    || [ "$REQUIRE_PURE_RT" = "1" ]; then
    [ -f "${src}/lib/zed/rt/libzed_rt_pure.a" ] && [ ! -L "${src}/lib/zed/rt/libzed_rt_pure.a" ] && [ -s "${src}/lib/zed/rt/libzed_rt_pure.a" ] \
      || die "missing or invalid libzed_rt_pure.a for ${arch}: ${src}/lib/zed/rt/libzed_rt_pure.a"
    [ -f "${src}/lib/zed/rt/zed_start.o" ] && [ ! -L "${src}/lib/zed/rt/zed_start.o" ] && [ -s "${src}/lib/zed/rt/zed_start.o" ] \
      || die "missing or invalid zed_start.o for ${arch}: ${src}/lib/zed/rt/zed_start.o"
    install -Dm644 "${src}/lib/zed/rt/libzed_rt_pure.a" "${pkgroot}/usr/lib/zed/rt/libzed_rt_pure.a"
    install -Dm644 "${src}/lib/zed/rt/zed_start.o" "${pkgroot}/usr/lib/zed/rt/zed_start.o"
  fi
  local has_backends=0
  if [ -d "${src}/lib/zed/backends" ]; then
    local be be_name
    for be in "${src}/lib/zed/backends"/libzed_*; do
      [ -e "$be" ] || [ -L "$be" ] || continue
      be_name="$(basename "$be")"
      case "$be_name" in
        *.so|*.so.*) ;;
        *) die "Linux Arch package backend dynlib must end with .so for ${arch}: ${be}" ;;
      esac
      if [ -L "$be" ]; then
        mkdir -p "${pkgroot}/usr/lib/zed/backends"
        cp -P "$be" "${pkgroot}/usr/lib/zed/backends/${be_name}"
        has_backends=1
      elif [ -f "$be" ]; then
        [ -s "$be" ] || die "empty backend dynlib for ${arch}: ${be}"
        install -Dm755 "$be" "${pkgroot}/usr/lib/zed/backends/${be_name}"
        has_backends=1
      fi
    done
  fi
  if [ "$REQUIRE_BACKENDS" = "1" ]; then
    [ "$has_backends" -eq 1 ] || die "missing backend dynlibs for ${arch}: ${src}/lib/zed/backends/libzed_*"
    local stem
    for stem in "${CANONICAL_BACKEND_STEMS[@]}"; do
      [ -s "${pkgroot}/usr/lib/zed/backends/${stem}.so" ] \
        || die "missing canonical backend dynlib for ${arch}: ${src}/lib/zed/backends/${stem}.so"
    done
  fi
  local has_libzed=0
  local lz_src="${src}/lib/libzed"
  local lz_dst="${pkgroot}/usr/lib/libzed"
  if [ -e "$lz_src" ] || [ -L "$lz_src" ] || [ "$REQUIRE_LIBZED" = "1" ]; then
    [ -d "$lz_src" ] && [ ! -L "$lz_src" ] \
      || die "missing or symlinked 3-tier libzed directory for ${arch}: ${lz_src}"
    [ -z "$(find "$lz_src" -type l 2>/dev/null | head -n 1)" ] \
      || die "symlink forbidden inside 3-tier libzed tree for ${arch}: ${lz_src}"
    mkdir -p "${pkgroot}/usr/lib"
    cp -a "$lz_src" "$lz_dst"
    [ -f "${lz_dst}/.zed_meta" ] && [ -s "${lz_dst}/.zed_meta" ] \
      || die "missing or empty 3-tier libzed .zed_meta for ${arch}: ${lz_dst}/.zed_meta"
    [ -f "${lz_dst}/libzed.so" ] && [ -s "${lz_dst}/libzed.so" ] \
      || die "missing or empty 3-tier libzed library for ${arch}: ${lz_dst}/libzed.so"
    [ -d "${lz_dst}/zir" ] \
      || die "missing 3-tier libzed zir/ directory for ${arch}: ${lz_dst}"
    local lz_schema lz_t3 lz_prof lz_mode
    lz_schema="$(awk -F= '$1=="schema_version"{sub(/\r$/,"",$2); print $2; exit}' "${lz_dst}/.zed_meta")"
    lz_t3="$(awk -F= '$1=="tier3_lib"{sub(/\r$/,"",$2); print $2; exit}' "${lz_dst}/.zed_meta")"
    lz_prof="$(awk -F= '$1=="profile"{sub(/\r$/,"",$2); print $2; exit}' "${lz_dst}/.zed_meta")"
    lz_mode="$(awk -F= '$1=="tier_mode"{sub(/\r$/,"",$2); print $2; exit}' "${lz_dst}/.zed_meta")"
    if [ "$lz_mode" = "zero-source" ]; then
      if [ -e "${lz_dst}/src" ]; then
        echo "ERROR: unexpected src/ in zero-source libzed" >&2
        return 1
      fi
    elif [ ! -d "${lz_dst}/src" ]; then
      echo "ERROR: required 3-tier libzed src/ missing in ${lz_dst}" >&2
      return 1
    fi
    [ "$lz_schema" = "libzed.meta/v1" ] && [ "$lz_t3" = "libzed.so" ] \
      || die "invalid .zed_meta headers for ${arch} (schema=${lz_schema}, tier3_lib=${lz_t3})"
    local lz_t2="${SOURCE_DATE_EPOCH:-1767225600}"
    local lz_t1=$((lz_t2 - 60))
    local lz_t0=$((lz_t2 - 120))
    if [ "$lz_mode" = "zero-source" ]; then lz_t0=0; fi
    awk -v t0="$lz_t0" -v t1="$lz_t1" -v t2="$lz_t2" '
      /^mtime_src_epoch=/  { print "mtime_src_epoch=" t0; next }
      /^mtime_zir_epoch=/  { print "mtime_zir_epoch=" t1; next }
      /^mtime_lib_epoch=/  { print "mtime_lib_epoch=" t2; next }
      /^mtime_meta_epoch=/ { print "mtime_meta_epoch=" t2; next }
      { print }
    ' "${lz_dst}/.zed_meta" > "${lz_dst}/.zed_meta.tmp"
    mv -f "${lz_dst}/.zed_meta.tmp" "${lz_dst}/.zed_meta"
    chmod 0644 "${lz_dst}/.zed_meta"
    chmod 0755 "${lz_dst}/libzed.so"
    if [ "$lz_mode" != "zero-source" ]; then
      find "${lz_dst}/src" -type f -exec touch -d "@${lz_t0}" {} +
    fi
    find "${lz_dst}/zir" -type f -exec touch -d "@${lz_t1}" {} +
    touch -d "@${lz_t2}" "${lz_dst}/libzed.so" "${lz_dst}/.zed_meta"
    [ -z "$(find "$lz_dst" -type l 2>/dev/null | head -n 1)" ] \
      || die "symlink forbidden inside staged 3-tier libzed tree for ${arch}: ${lz_dst}"
    local lz_src_cnt=0 lz_max_src=0 lz_zir_cnt=0 lz_min_zir=0 lz_max_zir=0 lz_f lz_m
    if [ "$lz_mode" != "zero-source" ]; then
      while IFS= read -r -d '' lz_f; do
        [ -s "$lz_f" ] || die "empty Tier-1 .zed file for ${arch}: ${lz_f}"
        lz_m="$(stat -c '%Y' "$lz_f")"
        if [ "$lz_src_cnt" -eq 0 ] || [ "$lz_m" -gt "$lz_max_src" ]; then
          lz_max_src="$lz_m"
        fi
        lz_src_cnt=$((lz_src_cnt + 1))
      done < <(find "${lz_dst}/src" -type f -name '*.zed' -print0)
    fi
    while IFS= read -r -d '' lz_f; do
      [ -s "$lz_f" ] || die "empty Tier-2 .zir file for ${arch}: ${lz_f}"
      lz_m="$(stat -c '%Y' "$lz_f")"
      if [ "$lz_zir_cnt" -eq 0 ] || [ "$lz_m" -lt "$lz_min_zir" ]; then
        lz_min_zir="$lz_m"
      fi
      if [ "$lz_zir_cnt" -eq 0 ] || [ "$lz_m" -gt "$lz_max_zir" ]; then
        lz_max_zir="$lz_m"
      fi
      lz_zir_cnt=$((lz_zir_cnt + 1))
    done < <(find "${lz_dst}/zir" -type f -name '*.zir' -print0)
    if [ "$lz_mode" != "zero-source" ] && [ "$lz_prof" != "zero-source" ] && [ "$lz_src_cnt" -eq 0 ]; then
      die "3-tier libzed src/ has no .zed files for ${arch}: ${lz_dst}/src"
    fi
    [ "$lz_zir_cnt" -gt 0 ] || die "3-tier libzed zir/ has no .zir files for ${arch}: ${lz_dst}/zir"
    local lz_lib_m lz_meta_m
    lz_lib_m="$(stat -c '%Y' "${lz_dst}/libzed.so")"
    lz_meta_m="$(stat -c '%Y' "${lz_dst}/.zed_meta")"
    if [ "$lz_src_cnt" -gt 0 ] && [ "$lz_max_src" -ge "$lz_min_zir" ]; then
      die "3-tier libzed monotonic mtime violation for ${arch}: max(src)=${lz_max_src} >= min(zir)=${lz_min_zir}"
    fi
    if [ "$lz_min_zir" -gt "$lz_max_zir" ] || [ "$lz_max_zir" -ge "$lz_lib_m" ] || [ "$lz_max_zir" -ge "$lz_meta_m" ]; then
      die "3-tier libzed monotonic mtime violation for ${arch}: max(zir)=${lz_max_zir}, lib=${lz_lib_m}, meta=${lz_meta_m}"
    fi
    if [ "$lz_lib_m" -gt "$lz_t2" ] || [ "$lz_meta_m" -gt "$lz_t2" ]; then
      die "3-tier libzed mtime exceeds SOURCE_DATE_EPOCH=${lz_t2} for ${arch}"
    fi
    has_libzed=1
  fi
  [ ! -e "${pkgroot}/usr/bin/lib" ] && [ ! -L "${pkgroot}/usr/bin/lib" ] || die "forbidden usr/bin/lib created in pkgroot for ${arch}"
  [ ! -e "${pkgroot}/usr/bin/lib64" ] && [ ! -L "${pkgroot}/usr/bin/lib64" ] || die "forbidden usr/bin/lib64 created in pkgroot for ${arch}"
  install -m644 "$LICENSE_PATH" "${pkgroot}/usr/share/licenses/zedpl-bin/LICENSE"

  local sz
  sz="$(du -sb "${pkgroot}/usr" | cut -f1)"
  {
    printf '%s\n' \
      "pkgname = zedpl-bin" \
      "pkgbase = zedpl-bin" \
      "pkgver = ${PKGVER}-1" \
      "pkgdesc = Zed programming language toolchain (zedc, zedc-cross, zedi interpreter/JIT, zedsh shell)" \
      "url = https://zedpl.org/" \
      "builddate = $(date +%s)" \
      "packager = ZedPL Release Bot <release-bot@zedpl.org>" \
      "size = ${sz}" \
      "arch = ${arch}" \
      "license = MIT" \
      "provides = zedpl" \
      "provides = zedc"
    if [ "$has_cross" -eq 1 ]; then
      printf '%s\n' "provides = zedc-cross"
    fi
    printf '%s\n' \
      "provides = zedi" \
      "provides = zedsh" \
      "conflict = zedpl"
  } > "${pkgroot}/.PKGINFO"
  chmod 0644 "${pkgroot}/.PKGINFO"

  install -m644 "$INSTALL_HOOK" "${pkgroot}/.INSTALL"

  # Generate canonical gzip-compressed `#mtree` v2.0 `.MTREE` manifest (matching makepkg).
  if command -v bsdtar >/dev/null 2>&1; then
    (
      cd "$pkgroot"
      LANG=C bsdtar --uid 0 --gid 0 --uname root --gname root \
        -czf .MTREE --format=mtree \
        --options='!all,use-set,type,uid,gid,mode,time,size,md5,sha256,link' \
        .PKGINFO .INSTALL usr
    )
  elif command -v node >/dev/null 2>&1; then
    node - "$pkgroot" <<'NODE'
const crypto = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");

const root = process.argv[2];
const lines = ["#mtree", "/set type=file uid=0 gid=0 mode=644"];

function esc(s) {
  let out = "";
  for (const b of Buffer.from(s, "utf8")) {
    if (b <= 0x20 || b >= 0x7f || b === 0x5c || b === 0x23) {
      out += "\\" + b.toString(8).padStart(3, "0");
    } else {
      out += String.fromCharCode(b);
    }
  }
  return out;
}

function emit(rel) {
  const full = path.join(root, rel);
  const st = fs.lstatSync(full, { bigint: true });
  const sec = st.mtimeNs / 1000000000n;
  const ns = st.mtimeNs % 1000000000n;
  const mtime = `${sec}.${ns}`;
  const modeOct = Number(st.mode & 0o7777n).toString(8);
  const key = "./" + esc(rel.split(path.sep).join("/"));
  if (st.isDirectory()) {
    lines.push(`${key} time=${mtime} mode=${modeOct} type=dir`);
    for (const child of fs.readdirSync(full).sort()) {
      emit(path.join(rel, child));
    }
  } else if (st.isSymbolicLink()) {
    lines.push(`${key} time=${mtime} mode=777 type=link link=${esc(fs.readlinkSync(full))}`);
  } else {
    const raw = fs.readFileSync(full);
    const md5 = crypto.createHash("md5").update(raw).digest("hex");
    const sha = crypto.createHash("sha256").update(raw).digest("hex");
    const mTok = modeOct !== "644" ? ` mode=${modeOct}` : "";
    lines.push(`${key} time=${mtime}${mTok} size=${raw.length} md5digest=${md5} sha256digest=${sha}`);
  }
}

for (const top of [".PKGINFO", ".INSTALL", "usr"]) emit(top);
fs.writeFileSync(path.join(root, ".MTREE"), zlib.gzipSync(Buffer.from(lines.join("\n") + "\n", "utf8")));
NODE
  else
    die "either bsdtar (libarchive) or node is required to generate .MTREE"
  fi
  chmod 0644 "${pkgroot}/.MTREE"

  local pkgfile="${OUT_ABS}/${arch}/zedpl-bin-${PKGVER}-1-${arch}.pkg.tar.zst"
  local tmp_pkg="${ZED_ARCH_TMPDIR}/zedpl-bin-${PKGVER}-1-${arch}.pkg.tar.zst"
  rm -f "$tmp_pkg"

  # Pack in POSIX pax format (`ustar\000`), root:root (0:0), no xattrs, no leading `./`,
  # with metadata files `.PKGINFO`, `.MTREE`, `.INSTALL` first (exact pacman/repo-add contract).
  if command -v bsdtar >/dev/null 2>&1; then
    LANG=C bsdtar --format=pax --uid 0 --gid 0 --uname root --gname root \
      --no-xattrs -cf - -C "$pkgroot" .PKGINFO .MTREE .INSTALL usr \
      | zstd -c -q - > "$tmp_pkg"
  else
    LANG=C tar --format=posix \
      --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
      --owner=root:0 --group=root:0 \
      --no-xattrs --no-acls --no-selinux \
      -cf - -C "$pkgroot" .PKGINFO .MTREE .INSTALL usr \
      | zstd -c -q - > "$tmp_pkg"
  fi

  # Fail-closed archive self-verification BEFORE repo-add or exposing the artifact.
  zstd -t -q "$tmp_pkg" || die "generated archive failed zstd integrity check: ${tmp_pkg}"
  local pkg_list
  if command -v bsdtar >/dev/null 2>&1; then
    bsdtar -tqf "$tmp_pkg" .PKGINFO >/dev/null || die "bsdtar failed to locate .PKGINFO in ${tmp_pkg}"
    bsdtar -tqf "$tmp_pkg" .MTREE >/dev/null || die "bsdtar failed to locate .MTREE in ${tmp_pkg}"
    bsdtar -tqf "$tmp_pkg" .INSTALL >/dev/null || die "bsdtar failed to locate .INSTALL in ${tmp_pkg}"
    pkg_list="$(bsdtar -tf "$tmp_pkg")"
  else
    pkg_list="$(zstd -dc "$tmp_pkg" | tar -tf -)"
  fi
  local top3
  top3="$(head -n 3 <<< "$pkg_list" | tr '\n' ',')"
  [ "$top3" = ".PKGINFO,.MTREE,.INSTALL," ] \
    || die "unexpected metadata header order in ${tmp_pkg}: ${top3}"
  if grep -Eq '^(\./|/)' <<< "$pkg_list"; then
    die "archive contains forbidden leading './' or '/' entry in ${tmp_pkg}"
  fi
  if grep -Eq '^usr/bin/lib(64)?(/|$)' <<< "$pkg_list"; then
    die "archive contains forbidden usr/bin/lib or usr/bin/lib64 entry in ${tmp_pkg}"
  fi
  if [ "$has_libzed" -eq 1 ]; then
    grep -Fxq 'usr/lib/libzed/.zed_meta' <<< "$pkg_list" \
      || die "archive missing usr/lib/libzed/.zed_meta in ${tmp_pkg}"
    grep -Fxq 'usr/lib/libzed/libzed.so' <<< "$pkg_list" \
      || die "archive missing usr/lib/libzed/libzed.so in ${tmp_pkg}"
  fi

  mv -f "$tmp_pkg" "$pkgfile"

  if command -v repo-add >/dev/null 2>&1; then
    (
      cd "${OUT_ABS}/${arch}"
      repo-add "zedpl.db.tar.gz" "$(basename "$pkgfile")"
    )
    [ -s "${OUT_ABS}/${arch}/zedpl.db.tar.gz" ] \
      || die "repo-add did not create ${OUT_ABS}/${arch}/zedpl.db.tar.gz"
  elif [ "$REQUIRE_REPO_ADD" -eq 1 ]; then
    die "repo-add not found on PATH (--require-repo-add set)"
  else
    echo "==> repo-add not installed locally; built ${pkgfile} without pacman DB update" >&2
  fi
}

build_pkg x86_64
build_pkg aarch64
echo "==> Built Arch/Omarchy packages for ${TAG_NAME} in ${OUT_DIR}" >&2
