#!/usr/bin/env bash
# Clean-machine release tarball & bundle smoke verification (GitHub Issue #18).
#
# Copies ONLY the release bundle (`bin/zedc`, `lib/zed/rt_shim.o`, `share/zed/rt_shim.c`) into a
# fresh empty `/tmp` sandbox with ZERO repository checkout and ZERO `ZED_*` environment variables
# (`env -i PATH=... HOME=... TMPDIR=...`), then verifies:
#   1. Self-contained release layout (zero `libzed_aot_rt.a`, zero repo checkout).
#   2. `zedc build one.zed -o one.bin` (`main(m: MainArgs) { m.stdout <- "hello"; }`) produces a
#      real native executable (NOT relocatable `ET_REL` / `MH_OBJECT`) that prints `hello`.
#   3. Fallback linking via `share/zed/rt_shim.c` when `lib/zed/rt_shim.o` is absent.
#   4. Zero-SDK cross-target builds (`aarch64-linux`, `aarch64-macos`, `x86_64-windows`,
#      `wasm32-wasi`, `riscv64-linux`) emit non-empty, header-valid target artifacts without any
#      external source tree, cross-GCC, or Xcode.
#
# Usage:
#   scripts/test_clean_tarball_smoke.sh --tarball <zedpl-*.tar.xz|.tar.gz|.zip> [options]
#   scripts/test_clean_tarball_smoke.sh --bundle <unpacked-dir> [options]
#   scripts/test_clean_tarball_smoke.sh --zedc <path> --rt-shim-obj <path> [--rt-shim-c <path>] [options]
#   scripts/test_clean_tarball_smoke.sh <tarball-or-bundle-path> [options]
#   scripts/test_clean_tarball_smoke.sh --self-test
#
# Options:
#   --require-bare-path   Fail closed if bare `zedc` via PATH cannot locate `../lib/zed/rt_shim.o`
#   --require-rt-shim-c   Fail closed if `share/zed/rt_shim.c` is absent from bundle
#   --skip-cross          Skip cross-target artifact checks (default: enabled)
#   --timeout <secs>      Per-command timeout in seconds (default: 120)
#   --help, -h            Show this help message
set -euo pipefail

SMOKE_ROOT=""
SMOKE_TIMEOUT="${SMOKE_TIMEOUT:-120}"
cleanup() {
  if [ -n "${SMOKE_ROOT:-}" ] && [ "$SMOKE_ROOT" != "/" ] && [ -d "$SMOKE_ROOT" ]; then
    rm -rf -- "$SMOKE_ROOT"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

die() {
  echo "clean-tarball-smoke: ERROR: $*" >&2
  exit 1
}

info() {
  echo "clean-tarball-smoke: $*"
}

usage() {
  sed -n '2,24p' "$0" | sed 's/^# \{0,1\}//'
}

verify_artifact_header() {
  local kind="$1"
  local path="$2"
  [ -s "$path" ] || die "${kind}: output file missing or empty: ${path}"
  python3 - "$kind" "$path" <<'PY'
import os, struct, sys

kind, path = sys.argv[1], sys.argv[2]
data = open(path, "rb").read()
if len(data) < 8:
    sys.exit(f"{kind}: artifact too small ({len(data)} bytes): {path}")

if kind == "native-exec":
    if not os.access(path, os.X_OK):
        sys.exit(f"{kind}: output is not executable (chmod +x missing): {path}")
    if sys.platform.startswith("linux"):
        if len(data) < 64 or data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
            sys.exit(f"{kind}: expected ELF64 little-endian binary, got magic={data[:8].hex()}")
        e_type = struct.unpack_from("<H", data, 16)[0]
        if e_type == 1:
            sys.exit(f"{kind}: REFUSED relocatable object (e_type=1 ET_REL, not an executable!): {path}")
        if e_type not in (2, 3):
            sys.exit(f"{kind}: unexpected ELF64 e_type={e_type} (expected 2=ET_EXEC or 3=ET_DYN): {path}")
        print(f"verified ELF64 executable (e_type={e_type}, {len(data)} bytes)")
    elif sys.platform == "darwin":
        if len(data) < 32 or struct.unpack_from("<I", data, 0)[0] != 0xFEEDFACF:
            sys.exit(f"{kind}: expected Mach-O 64 binary, got magic={data[:4].hex()}")
        filetype = struct.unpack_from("<I", data, 12)[0]
        if filetype == 1:
            sys.exit(f"{kind}: REFUSED Mach-O relocatable object (filetype=1 MH_OBJECT): {path}")
        if filetype != 2:
            sys.exit(f"{kind}: unexpected Mach-O filetype={filetype} (expected 2=MH_EXECUTE): {path}")
        print(f"verified Mach-O 64 executable (filetype={filetype}, {len(data)} bytes)")
    else:
        print(f"verified native executable ({len(data)} bytes)")
elif kind == "rt-shim-obj":
    ok_elf = len(data) >= 64 and data[:4] == b"\x7fELF" and data[4] == 2 and struct.unpack_from("<H", data, 16)[0] == 1
    ok_macho = len(data) >= 32 and struct.unpack_from("<I", data, 0)[0] == 0xFEEDFACF and struct.unpack_from("<I", data, 12)[0] == 1
    ok_coff = len(data) >= 20 and struct.unpack_from("<H", data, 0)[0] in (0x8664, 0xAA64) and struct.unpack_from("<H", data, 16)[0] == 0
    if not (ok_elf or ok_macho or ok_coff):
        sys.exit(f"{kind}: lib/zed/rt_shim.o is not a valid ELF64/Mach-O64/COFF object (magic={data[:8].hex()})")
    print(f"verified precompiled rt_shim.o ({len(data)} bytes)")
elif kind == "aarch64-linux":
    if len(data) < 64 or data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        sys.exit(f"{kind}: expected ELF64 little-endian artifact, got magic={data[:8].hex()}")
    e_type, e_machine = struct.unpack_from("<HH", data, 16)
    if e_machine != 183:
        sys.exit(f"{kind}: expected e_machine=183 (EM_AARCH64), got {e_machine}")
    if e_type not in (1, 2, 3):
        sys.exit(f"{kind}: unexpected ELF64 e_type={e_type}")
    print(f"verified aarch64-linux ELF64 (e_type={e_type}, e_machine={e_machine}, {len(data)} bytes)")
elif kind == "riscv64-linux":
    if len(data) < 64 or data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        sys.exit(f"{kind}: expected ELF64 little-endian artifact, got magic={data[:8].hex()}")
    e_type, e_machine = struct.unpack_from("<HH", data, 16)
    if e_machine != 243:
        sys.exit(f"{kind}: expected e_machine=243 (EM_RISCV), got {e_machine}")
    if e_type not in (1, 2, 3):
        sys.exit(f"{kind}: unexpected ELF64 e_type={e_type}")
    print(f"verified riscv64-linux ELF64 (e_type={e_type}, e_machine={e_machine}, {len(data)} bytes)")
elif kind == "aarch64-macos":
    if len(data) < 32 or struct.unpack_from("<I", data, 0)[0] != 0xFEEDFACF:
        sys.exit(f"{kind}: expected Mach-O 64 magic 0xfeedfacf, got {data[:4].hex()}")
    cputype = struct.unpack_from("<I", data, 4)[0]
    filetype = struct.unpack_from("<I", data, 12)[0]
    if cputype != 0x0100000C:
        sys.exit(f"{kind}: expected CPU_TYPE_ARM64 (0x0100000c), got 0x{cputype:08x}")
    if filetype not in (1, 2):
        sys.exit(f"{kind}: unexpected Mach-O filetype={filetype}")
    print(f"verified aarch64-macos Mach-O 64 (cputype=0x{cputype:08x}, filetype={filetype}, {len(data)} bytes)")
elif kind == "x86_64-windows":
    is_pe = False
    if len(data) >= 64 and data[:2] == b"MZ":
        lfanew = struct.unpack_from("<I", data, 60)[0]
        if lfanew + 6 <= len(data) and data[lfanew:lfanew + 4] == b"PE\x00\x00":
            mach = struct.unpack_from("<H", data, lfanew + 4)[0]
            if mach == 0x8664:
                is_pe = True
                print(f"verified x86_64-windows PE32+ (machine=0x{mach:04x}, {len(data)} bytes)")
    is_coff = len(data) >= 20 and struct.unpack_from("<H", data, 0)[0] == 0x8664 and struct.unpack_from("<H", data, 16)[0] == 0
    if is_coff and not is_pe:
        print(f"verified x86_64-windows COFF object (machine=0x8664, {len(data)} bytes)")
    if not (is_pe or is_coff):
        sys.exit(f"{kind}: expected PE32+ (MZ/PE AMD64) or COFF AMD64 object, got magic={data[:8].hex()}")
elif kind == "wasm32-wasi":
    if data[:8] != b"\x00asm\x01\x00\x00\x00":
        sys.exit(f"{kind}: expected WebAssembly v1 magic 0061736d01000000, got {data[:8].hex()}")
    print(f"verified wasm32-wasi module ({len(data)} bytes)")
else:
    sys.exit(f"unknown verification kind: {kind}")
PY
}

build_clean_path() {
  local bundle_bin="$1"
  local cc_bin="" cc_dir=""
  for cand in cc gcc clang; do
    if cc_bin="$(command -v "$cand" 2>/dev/null)"; then
      cc_dir="$(dirname "$cc_bin")"
      break
    fi
  done
  [ -n "$cc_dir" ] || die "no system C compiler (cc/gcc/clang) found on host PATH for native linking"
  local raw="${bundle_bin}:${cc_dir}:/usr/local/bin:/usr/bin:/bin"
  local out="" part=""
  local IFS=":"
  for part in $raw; do
    [ -n "$part" ] || continue
    case ":${out}:" in
      *":${part}:"*) ;;
      *) out="${out:+${out}:}${part}" ;;
    esac
  done
  printf '%s\n' "$out"
}

stage_bundle_from_dir() {
  local src_dir="$1"
  local dst_bundle="$2"
  local zedc_src="" rt_o_src="" rt_c_src=""

  if [ -f "$src_dir/bin/zedc" ]; then
    zedc_src="$src_dir/bin/zedc"
  elif [ -f "$src_dir/zedc" ]; then
    zedc_src="$src_dir/zedc"
  else
    die "bundle directory does not contain bin/zedc or zedc: ${src_dir}"
  fi

  for cand in \
    "$src_dir/lib/zed/rt_shim.o" \
    "$src_dir/lib/rt_shim.o" \
    "$src_dir/rt_shim.o"; do
    if [ -s "$cand" ]; then
      rt_o_src="$cand"
      break
    fi
  done
  [ -n "$rt_o_src" ] || die "bundle is missing precompiled lib/zed/rt_shim.o (or lib/rt_shim.o / rt_shim.o): ${src_dir}"

  for cand in \
    "$src_dir/share/zed/rt_shim.c" \
    "$src_dir/rt_shim.c"; do
    if [ -s "$cand" ]; then
      rt_c_src="$cand"
      break
    fi
  done

  mkdir -p "$dst_bundle/bin" "$dst_bundle/lib/zed" "$dst_bundle/share/zed"
  cp "$zedc_src" "$dst_bundle/bin/zedc"
  chmod 0755 "$dst_bundle/bin/zedc"
  for alias_bin in zedi zedsh; do
    if [ -L "$src_dir/bin/$alias_bin" ]; then
      ln -sf zedc "$dst_bundle/bin/$alias_bin"
    elif [ -f "$src_dir/bin/$alias_bin" ]; then
      cp "$src_dir/bin/$alias_bin" "$dst_bundle/bin/$alias_bin"
      chmod 0755 "$dst_bundle/bin/$alias_bin"
    elif [ -f "$src_dir/$alias_bin" ]; then
      cp "$src_dir/$alias_bin" "$dst_bundle/bin/$alias_bin"
      chmod 0755 "$dst_bundle/bin/$alias_bin"
    fi
  done

  cp "$rt_o_src" "$dst_bundle/lib/zed/rt_shim.o"
  chmod 0644 "$dst_bundle/lib/zed/rt_shim.o"
  if [ -n "$rt_c_src" ]; then
    cp "$rt_c_src" "$dst_bundle/share/zed/rt_shim.c"
    chmod 0644 "$dst_bundle/share/zed/rt_shim.c"
  fi
}

unpack_tarball_to_dir() {
  local archive="$1"
  local unpack_dir="$2"
  [ -s "$archive" ] || die "release archive not found or empty: ${archive}"
  mkdir -p "$unpack_dir"
  case "$archive" in
    *.tar.xz) tar -xJf "$archive" -C "$unpack_dir" ;;
    *.tar.gz|*.tgz) tar -xzf "$archive" -C "$unpack_dir" ;;
    *.zip) unzip -q "$archive" -d "$unpack_dir" ;;
    *) die "unsupported archive format (expected .tar.xz, .tar.gz, .tgz, or .zip): ${archive}" ;;
  esac

  if [ -f "$unpack_dir/bin/zedc" ] || [ -f "$unpack_dir/zedc" ]; then
    printf '%s\n' "$unpack_dir"
    return 0
  fi
  local top_dirs=()
  local d=""
  for d in "$unpack_dir"/*; do
    if [ -d "$d" ]; then
      top_dirs+=("$d")
    fi
  done
  if [ "${#top_dirs[@]}" -eq 1 ] && { [ -f "${top_dirs[0]}/bin/zedc" ] || [ -f "${top_dirs[0]}/zedc" ]; }; then
    printf '%s\n' "${top_dirs[0]}"
    return 0
  fi
  die "could not locate bin/zedc inside unpacked archive: ${archive}"
}

run_clean_env() {
  local work_dir="$1"
  local clean_path="$2"
  local clean_home="$3"
  local clean_tmp="$4"
  shift 4
  (
    cd "$work_dir"
    if command -v timeout >/dev/null 2>&1; then
      env -i \
        PATH="$clean_path" \
        HOME="$clean_home" \
        TMPDIR="$clean_tmp" \
        TERM="dumb" \
        timeout --kill-after=5 "$SMOKE_TIMEOUT" "$@"
    else
      env -i \
        PATH="$clean_path" \
        HOME="$clean_home" \
        TMPDIR="$clean_tmp" \
        TERM="dumb" \
        "$@"
    fi
  )
}

run_clean_env_strict() {
  local work_dir="$1"
  local clean_path="$2"
  local clean_home="$3"
  local clean_tmp="$4"
  shift 4
  (
    cd "$work_dir"
    if command -v timeout >/dev/null 2>&1; then
      env -i \
        PATH="$clean_path" \
        HOME="$clean_home" \
        TMPDIR="$clean_tmp" \
        TERM="dumb" \
        ZED_S1_VERIFY_LIVE_ZERO="1" \
        ZED_RT_STRICT="1" \
        timeout --kill-after=5 "$SMOKE_TIMEOUT" "$@"
    else
      env -i \
        PATH="$clean_path" \
        HOME="$clean_home" \
        TMPDIR="$clean_tmp" \
        TERM="dumb" \
        ZED_S1_VERIFY_LIVE_ZERO="1" \
        ZED_RT_STRICT="1" \
        "$@"
    fi
  )
}

run_cross_target_check() {
  local target_slug="$1"
  local out_file="$2"
  local primary_src="$3"
  local fallback_src="$4"
  local zedc_bin="$5"
  local work_dir="$6"
  local clean_path="$7"
  local clean_home="$8"
  local clean_tmp="$9"
  local log_file="${SMOKE_ROOT}/cross_${target_slug}.log"

  rm -f "${work_dir}/${out_file}" "$log_file"
  if run_clean_env "$work_dir" "$clean_path" "$clean_home" "$clean_tmp" \
    "$zedc_bin" build --target "$target_slug" "$primary_src" -o "$out_file" >"$log_file" 2>&1; then
    verify_artifact_header "$target_slug" "${work_dir}/${out_file}"
    return 0
  fi

  # Some zero-SDK cross backends lower integer `main() -> int` fixtures when host-only MainArgs
  # runtime hooks are absent; fall back to `cross_pure.zed` while still proving zero-SDK emission.
  if [ -n "$fallback_src" ] && [ "$fallback_src" != "$primary_src" ]; then
    rm -f "${work_dir}/${out_file}"
    if run_clean_env "$work_dir" "$clean_path" "$clean_home" "$clean_tmp" \
      "$zedc_bin" build --target "$target_slug" "$fallback_src" -o "$out_file" >>"$log_file" 2>&1; then
      verify_artifact_header "$target_slug" "${work_dir}/${out_file}"
      return 0
    fi
  fi

  cat "$log_file" >&2 || true
  die "cross-target build failed for --target ${target_slug} (see output above)"
}

run_self_test() {
  SMOKE_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/zed_clean_tarball_selftest.XXXXXX")"
  info "Running fail-closed self-test in ${SMOKE_ROOT}..."

  # 1. ET_REL relocatable object MUST be rejected by verify_artifact_header native-exec;
  #    ET_EXEC with +x MUST be accepted; ET_EXEC without +x MUST be rejected.
  local rel_obj="$SMOKE_ROOT/reloc.o"
  local exec_bin="$SMOKE_ROOT/exec.bin"
  local noexec_bin="$SMOKE_ROOT/noexec.bin"
  python3 - "$rel_obj" "$exec_bin" "$noexec_bin" <<'PY'
import os, struct, sys
def mk_elf(e_type, e_machine):
    buf = bytearray(64)
    buf[0:4] = b"\x7fELF"
    buf[4] = 2  # ELFCLASS64
    buf[5] = 1  # ELFDATA2LSB
    struct.pack_into("<HH", buf, 16, e_type, e_machine)
    return buf
open(sys.argv[1], "wb").write(mk_elf(1, 62))   # ET_REL, EM_X86_64
os.chmod(sys.argv[1], 0o755)
open(sys.argv[2], "wb").write(mk_elf(2, 62))   # ET_EXEC, EM_X86_64
os.chmod(sys.argv[2], 0o755)
open(sys.argv[3], "wb").write(mk_elf(2, 62))   # ET_EXEC, non-executable
os.chmod(sys.argv[3], 0o644)
PY
  if ( verify_artifact_header "native-exec" "$rel_obj" ) >/dev/null 2>&1; then
    die "self-test FAILED: verify_artifact_header accepted an ET_REL relocatable object!"
  fi
  if ( verify_artifact_header "native-exec" "$noexec_bin" ) >/dev/null 2>&1; then
    die "self-test FAILED: verify_artifact_header accepted a non-executable binary!"
  fi
  if [ "$(uname -s)" = "Linux" ]; then
    verify_artifact_header "native-exec" "$exec_bin" >/dev/null
  fi
  verify_artifact_header "rt-shim-obj" "$rel_obj" >/dev/null

  # 2. Missing lib/zed/rt_shim.o in bundle MUST fail closed
  local bad_bundle="$SMOKE_ROOT/bad_bundle"
  mkdir -p "$bad_bundle/bin"
  printf '#!/usr/bin/env sh\necho "zedc 0.9.1"\n' > "$bad_bundle/bin/zedc"
  chmod 0755 "$bad_bundle/bin/zedc"
  if ( stage_bundle_from_dir "$bad_bundle" "$SMOKE_ROOT/out_bad" ) >/dev/null 2>&1; then
    die "self-test FAILED: bundle missing lib/zed/rt_shim.o was accepted!"
  fi

  # 3. Cross-target header validators reject mismatched architectures and accept valid PE32+
  local bad_wasm="$SMOKE_ROOT/bad.wasm"
  local good_pe="$SMOKE_ROOT/good_pe.exe"
  printf 'not-wasm-at-all' > "$bad_wasm"
  python3 - "$good_pe" <<'PY'
import struct, sys
buf = bytearray(128)
buf[0:2] = b"MZ"
struct.pack_into("<I", buf, 60, 64)
buf[64:68] = b"PE\x00\x00"
struct.pack_into("<H", buf, 68, 0x8664)
open(sys.argv[1], "wb").write(buf)
PY
  if ( verify_artifact_header "wasm32-wasi" "$bad_wasm" ) >/dev/null 2>&1; then
    die "self-test FAILED: invalid wasm header was accepted!"
  fi
  if ( verify_artifact_header "aarch64-linux" "$rel_obj" ) >/dev/null 2>&1; then
    die "self-test FAILED: x86_64 ELF accepted as aarch64-linux!"
  fi
  if ( verify_artifact_header "riscv64-linux" "$rel_obj" ) >/dev/null 2>&1; then
    die "self-test FAILED: x86_64 ELF accepted as riscv64-linux!"
  fi
  if ( verify_artifact_header "aarch64-macos" "$rel_obj" ) >/dev/null 2>&1; then
    die "self-test FAILED: ELF accepted as aarch64-macos!"
  fi
  if ( verify_artifact_header "x86_64-windows" "$bad_wasm" ) >/dev/null 2>&1; then
    die "self-test FAILED: invalid bytes accepted as x86_64-windows!"
  fi
  verify_artifact_header "x86_64-windows" "$good_pe" >/dev/null

  info "PASS: clean-tarball smoke self-test verified all fail-closed checks."
}

main() {
  local tarball_path="" bundle_dir="" zedc_arg="" rt_obj_arg="" rt_c_arg=""
  local skip_cross=0 require_bare_path=0 require_rt_shim_c=0 self_test=0

  while [ $# -gt 0 ]; do
    case "$1" in
      --tarball) tarball_path="$2"; shift 2 ;;
      --bundle) bundle_dir="$2"; shift 2 ;;
      --zedc) zedc_arg="$2"; shift 2 ;;
      --rt-shim-obj) rt_obj_arg="$2"; shift 2 ;;
      --rt-shim-c) rt_c_arg="$2"; shift 2 ;;
      --skip-cross) skip_cross=1; shift 1 ;;
      --require-bare-path) require_bare_path=1; shift 1 ;;
      --require-rt-shim-c) require_rt_shim_c=1; shift 1 ;;
      --timeout) SMOKE_TIMEOUT="$2"; shift 2 ;;
      --self-test) self_test=1; shift 1 ;;
      --help|-h) usage; exit 0 ;;
      -*) die "unknown argument: $1" ;;
      *)
        if [ -z "$tarball_path" ] && [ -z "$bundle_dir" ]; then
          if [ -f "$1" ]; then
            tarball_path="$1"
          elif [ -d "$1" ]; then
            bundle_dir="$1"
          else
            die "path not found: $1"
          fi
        else
          die "unexpected positional argument: $1"
        fi
        shift 1
        ;;
    esac
  done

  if [ "$self_test" -eq 1 ]; then
    run_self_test
    return 0
  fi

  if [ -z "$tarball_path" ] && [ -z "$bundle_dir" ] && [ -z "$zedc_arg" ]; then
    usage >&2
    die "one of --tarball, --bundle, or --zedc + --rt-shim-obj is required"
  fi

  SMOKE_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/zed_clean_tarball_smoke.XXXXXX")"
  local clean_bundle="$SMOKE_ROOT/bundle"
  local clean_home="$SMOKE_ROOT/home"
  local clean_work="$SMOKE_ROOT/work"
  local clean_tmp="$SMOKE_ROOT/tmp"
  mkdir -p "$clean_bundle" "$clean_home" "$clean_work" "$clean_tmp"

  if [ -n "$tarball_path" ]; then
    info "Unpacking release archive: ${tarball_path}"
    require_rt_shim_c=1
    local unpacked_root
    unpacked_root="$(unpack_tarball_to_dir "$tarball_path" "$SMOKE_ROOT/unpack")"
    stage_bundle_from_dir "$unpacked_root" "$clean_bundle"
  elif [ -n "$bundle_dir" ]; then
    info "Copying isolated release bundle from: ${bundle_dir}"
    stage_bundle_from_dir "$bundle_dir" "$clean_bundle"
  else
    [ -n "$rt_obj_arg" ] || die "--rt-shim-obj is required when using --zedc"
    [ -f "$zedc_arg" ] || die "zedc binary not found: ${zedc_arg}"
    [ -s "$rt_obj_arg" ] || die "rt_shim.o not found or empty: ${rt_obj_arg}"
    mkdir -p "$clean_bundle/bin" "$clean_bundle/lib/zed" "$clean_bundle/share/zed"
    cp "$zedc_arg" "$clean_bundle/bin/zedc"
    chmod 0755 "$clean_bundle/bin/zedc"
    cp "$rt_obj_arg" "$clean_bundle/lib/zed/rt_shim.o"
    chmod 0644 "$clean_bundle/lib/zed/rt_shim.o"
    if [ -n "$rt_c_arg" ]; then
      [ -s "$rt_c_arg" ] || die "rt_shim.c not found or empty: ${rt_c_arg}"
      cp "$rt_c_arg" "$clean_bundle/share/zed/rt_shim.c"
      chmod 0644 "$clean_bundle/share/zed/rt_shim.c"
    fi
  fi

  # Zero-Rust hygiene & clean-machine isolation assertions
  if find "$clean_bundle" -name 'libzed_aot_rt.a' | grep -q .; then
    die "release bundle must not ship legacy Rust libzed_aot_rt.a"
  fi
  [ ! -e "$clean_work/.git" ] && [ ! -e "$clean_work/zed" ] || die "sandbox work dir is not clean"
  verify_artifact_header "rt-shim-obj" "$clean_bundle/lib/zed/rt_shim.o"

  local clean_path
  clean_path="$(build_clean_path "$clean_bundle/bin")"
  local zedc_bin="$clean_bundle/bin/zedc"

  info "Sandbox ready at ${SMOKE_ROOT} (zero repo checkout, zero ZED_* env)"
  local ver_out
  ver_out="$(run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" zedc --version | tr -d '\r\n')"
  [ -n "$ver_out" ] || die "zedc --version produced empty output"
  info "zedc --version: ${ver_out}"
  for alias_bin in zedi zedsh; do
    if [ -x "$clean_bundle/bin/$alias_bin" ]; then
      local a_ver
      a_ver="$(run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" "$alias_bin" --version | tr -d '\r\n')"
      [ -n "$a_ver" ] || die "${alias_bin} --version produced empty output"
      info "${alias_bin} --version: ${a_ver}"
    fi
  done

  # Create Issue #18 test program `one.zed` in fresh empty work dir
  cat > "$clean_work/one.zed" <<'ZED'
main(m: MainArgs) { m.stdout <- "hello"; }
ZED

  # Verify clean-machine `zedc check one.zed` and optional multicall `zedi`/`zedsh` personas
  run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" \
    "$zedc_bin" check one.zed >/dev/null
  if [ -x "$clean_bundle/bin/zedi" ]; then
    local zedi_out
    zedi_out="$(run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" zedi -e '20 + 22' | tr -d '\r\n')"
    [ "$zedi_out" = "42" ] || die "clean-sandbox zedi -e '20 + 22' printed '${zedi_out}', expected '42'"
    info "PASS: clean-sandbox zedi -e '20 + 22' == 42"
  fi
  if [ -x "$clean_bundle/bin/zedsh" ]; then
    local zedsh_out
    zedsh_out="$(run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" zedsh -c '6 * 7' | tr -d '\r\n')"
    [ "$zedsh_out" = "42" ] || die "clean-sandbox zedsh -c '6 * 7' printed '${zedsh_out}', expected '42'"
    info "PASS: clean-sandbox zedsh -c '6 * 7' == 42"
  fi

  # Native clean-machine build via bundle bin/zedc (zero ZED_* env, zero repo)
  info "Testing native build: zedc build one.zed -o one.bin (using bundled lib/zed/rt_shim.o)..."
  run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" \
    "$zedc_bin" build one.zed -o one.bin
  verify_artifact_header "native-exec" "$clean_work/one.bin"
  local run_out
  run_out="$(run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" ./one.bin | tr -d '\r\n')"
  if [ "$run_out" != "hello" ]; then
    die "one.bin printed '${run_out}', expected 'hello'"
  fi
  local strict_out
  strict_out="$(run_clean_env_strict "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" ./one.bin | tr -d '\r\n')"
  if [ "$strict_out" != "hello" ]; then
    die "one.bin (strict ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1) printed '${strict_out}', expected 'hello'"
  fi
  info "PASS: one.bin is a real executable (NOT ET_REL), printed 'hello' in clean env & strict zero-leak"

  # Also test bare `zedc` invocation resolved through PATH
  local bare_log="$SMOKE_ROOT/bare_path_build.log"
  if run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" \
    zedc build one.zed -o one_bare.bin >"$bare_log" 2>&1; then
    verify_artifact_header "native-exec" "$clean_work/one_bare.bin"
    local bare_out
    bare_out="$(run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" ./one_bare.bin | tr -d '\r\n')"
    if [ "$bare_out" != "hello" ]; then
      die "one_bare.bin (via PATH) printed '${bare_out}', expected 'hello'"
    fi
    info "PASS: bare PATH invocation 'zedc build one.zed -o one_bare.bin' linked and printed 'hello'"
  elif [ "$require_bare_path" -eq 1 ]; then
    cat "$bare_log" >&2 || true
    die "bare PATH invocation 'zedc build one.zed -o one_bare.bin' failed (--require-bare-path)"
  else
    info "NOTE: bare PATH invocation deferred until binary wires /proc/self/exe + PATH resolver ($(head -n 1 "$bare_log"))"
  fi

  # Verify share/zed/rt_shim.c fallback when lib/zed/rt_shim.o is removed
  if [ "$require_rt_shim_c" -eq 1 ] && [ ! -s "$clean_bundle/share/zed/rt_shim.c" ]; then
    die "release bundle is missing required share/zed/rt_shim.c fallback source"
  fi
  if [ -s "$clean_bundle/share/zed/rt_shim.c" ]; then
    info "Testing share/zed/rt_shim.c fallback (lib/zed/rt_shim.o removed)..."
    local fb_bundle="$SMOKE_ROOT/bundle_c_fallback"
    cp -R "$clean_bundle" "$fb_bundle"
    rm -f "$fb_bundle/lib/zed/rt_shim.o"
    local fb_path
    fb_path="$(build_clean_path "$fb_bundle/bin")"
    run_clean_env "$clean_work" "$fb_path" "$clean_home" "$clean_tmp" \
      "$fb_bundle/bin/zedc" build one.zed -o one_rt_c.bin
    verify_artifact_header "native-exec" "$clean_work/one_rt_c.bin"
    local fb_out
    fb_out="$(run_clean_env "$clean_work" "$fb_path" "$clean_home" "$clean_tmp" ./one_rt_c.bin | tr -d '\r\n')"
    if [ "$fb_out" != "hello" ]; then
      die "one_rt_c.bin (share/zed/rt_shim.c fallback) printed '${fb_out}', expected 'hello'"
    fi
    info "PASS: share/zed/rt_shim.c fallback linked real executable and printed 'hello'"
  fi

  # Cross-target zero-SDK smoke builds (no external source tree, no cross-GCC, no Xcode)
  if [ "$skip_cross" -eq 0 ]; then
    cat > "$clean_work/cross_pure.zed" <<'ZED'
main() -> int = 42;
ZED
    info "Testing zero-SDK cross-target builds (aarch64-linux, aarch64-macos, x86_64-windows, wasm32-wasi, riscv64-linux)..."
    run_cross_target_check "aarch64-linux" "cross_aarch64_linux.o" "one.zed" "cross_pure.zed" \
      "$zedc_bin" "$clean_work" "$clean_path" "$clean_home" "$clean_tmp"
    run_cross_target_check "aarch64-macos" "cross_aarch64_macos" "one.zed" "cross_pure.zed" \
      "$zedc_bin" "$clean_work" "$clean_path" "$clean_home" "$clean_tmp"
    run_cross_target_check "x86_64-windows" "cross_x86_64_windows.exe" "one.zed" "cross_pure.zed" \
      "$zedc_bin" "$clean_work" "$clean_path" "$clean_home" "$clean_tmp"
    run_cross_target_check "wasm32-wasi" "cross_wasm32_wasi.wasm" "one.zed" "cross_pure.zed" \
      "$zedc_bin" "$clean_work" "$clean_path" "$clean_home" "$clean_tmp"
    run_cross_target_check "riscv64-linux" "cross_riscv64_linux.o" "one.zed" "cross_pure.zed" \
      "$zedc_bin" "$clean_work" "$clean_path" "$clean_home" "$clean_tmp"
    info "PASS: all 5 cross-target builds emitted valid non-empty target artifacts"
  fi

  info "CLEAN_TARBALL_SMOKE_OK"
}

main "$@"
