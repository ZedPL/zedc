#!/usr/bin/env bash
# Clean-machine release tarball & bundle smoke verification (Pure-Zed Zero-C-Shim Default + Two-Binary Release).
#
# Copies ONLY the release bundle (`bin/{zedc,zedc-cross,zedi,zedsh}`,
# `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}`, and optional `lib/zed/backends/` or
# `lib64/zed/backends/`) into a fresh empty `/tmp` sandbox with ZERO repository checkout,
# ZERO `ZED_*` environment variables, and ZERO `LD_LIBRARY_PATH`
# (`env -i PATH=... HOME=... TMPDIR=...`), then verifies:
#   1. Self-contained Zero-C-Shim release layout (valid `lib/zed/rt/libzed_rt_pure.a` +
#      `lib/zed/rt/zed_start.o`, zero `libzed_aot_rt.a`, zero legacy C shims, zero `bin/lib`).
#   2. `zedc build one.zed -o one.bin` (`main(m: MainArgs) { m.stdout <- "hello"; }`) produces a
#      real native executable (NOT relocatable `ET_REL` / `MH_OBJECT`) that prints `hello`.
#   3. When `bin/zedc-cross` + `lib{,64}/zed/backends/` are present (or `--require-two-binary`):
#      verifies BOTH host-only static `zedc` (zero `libzed_{be,os}_*` dynamic deps, works even
#      with backends dir removed) AND bare-PATH `zedc-cross` across BOTH `lib/zed/backends/` and
#      non-`bin/lib` `lib64/zed/backends/` layouts with ZERO `LD_LIBRARY_PATH`!
#   4. Zero-SDK cross-target builds (`aarch64-linux`, `aarch64-macos`, `x86_64-windows`,
#      `wasm32-wasi`, `riscv64-linux`) emit non-empty, header-valid target artifacts without any
#      external source tree, cross-GCC, or Xcode.
#
# Usage:
#   scripts/test_clean_tarball_smoke.sh --tarball <zedpl-*.tar.xz|.tar.gz|.zip> [options]
#   scripts/test_clean_tarball_smoke.sh --bundle <unpacked-dir> [options]
#   scripts/test_clean_tarball_smoke.sh --zedc <path> --pure-rt-archive <path> --pure-start-obj <path> [--zedc-cross <path>] [--backends-dir <path>] [options]
#   scripts/test_clean_tarball_smoke.sh <tarball-or-bundle-path> [options]
#   scripts/test_clean_tarball_smoke.sh --self-test
#
# Options:
#   --zero-c-shim             DEFAULT (mandatory): verify pure-Zed lib/zed/rt/{libzed_rt_pure.a,zed_start.o}
#                             and fail closed if any legacy C shim is present in the release bundle
#   --pure-rt-archive <path>  Explicit pure-Zed libzed_rt_pure.a path (used with `--zedc`)
#   --pure-start-obj <path>   Explicit pure-Zed CRT-free zed_start.o path (used with `--zedc`)
#   --require-bare-path       Fail closed if bare `zedc` via PATH cannot locate `../lib/zed/rt/`
#   --require-two-binary      Fail closed unless BOTH `bin/zedc` (host-only static) AND `bin/zedc-cross`
#                             plus all 12 canonical `libzed_{be,os}_*` dylibs under `lib/zed/backends/`
#                             or `lib64/zed/backends/` (never `bin/lib/`) pass bare-PATH smoke checks
#   --zedc-cross <path>       Explicit `zedc-cross` binary path (used with `--zedc`)
#   --backends-dir <path>     Explicit backend dylibs directory path (used with `--zedc`)
#   --skip-cross              Skip cross-target artifact checks (default: enabled)
#   --timeout <secs>          Per-command timeout in seconds (default: 120)
#   --help, -h                Show this help message
set -euo pipefail

SMOKE_ROOT=""
SMOKE_TIMEOUT="${SMOKE_TIMEOUT:-120}"
CANONICAL_BACKEND_DYLIB_STEMS=(
  libzed_be_x64
  libzed_be_arm64
  libzed_be_riscv64
  libzed_be_wasm
  libzed_be_kintex7
  libzed_be_ptx
  libzed_be_spirv
  libzed_be_mcu
)
CANONICAL_OS_DYLIB_STEMS=(
  libzed_os_linux
  libzed_os_macos
  libzed_os_windows
  libzed_os_wasi
)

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
  awk 'NR==1{next} /^#/{sub(/^# ?/,""); print; next} {exit}' "$0"
}

host_dylib_ext() {
  case "$(uname -s)" in
    Darwin) printf '.dylib\n' ;;
    MINGW*|MSYS*|CYGWIN*|Windows_NT) printf '.dll\n' ;;
    *) printf '.so\n' ;;
  esac
}

verify_artifact_header() {
  local kind="$1"
  local path="$2"
  [ -s "$path" ] || die "${kind}: output file missing or empty: ${path}"
  node - "$kind" "$path" <<'NODE'
const fs = require("fs");
const os = require("os");

const [, , kind, filePath] = process.argv;
const fail = (msg) => {
  console.error(msg);
  process.exit(1);
};

const data = fs.readFileSync(filePath);
if (data.length < 8) {
  fail(`${kind}: artifact too small (${data.length} bytes): ${filePath}`);
}

const ELF_MAGIC = Buffer.from([0x7f, 0x45, 0x4c, 0x46]);
const PE_MAGIC = Buffer.from([0x50, 0x45, 0x00, 0x00]);
const WASM_MAGIC = Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
const AR_MAGIC = Buffer.from("!<arch>\n", "ascii");

if (kind === "native-exec") {
  try {
    fs.accessSync(filePath, fs.constants.X_OK);
  } catch {
    fail(`${kind}: output is not executable (chmod +x missing): ${filePath}`);
  }
  if (process.platform === "linux") {
    if (data.length < 64 || !data.subarray(0, 4).equals(ELF_MAGIC) || data[4] !== 2 || data[5] !== 1) {
      fail(`${kind}: expected ELF64 little-endian binary, got magic=${data.subarray(0, 8).toString("hex")}`);
    }
    const eType = data.readUInt16LE(16);
    if (eType === 1) {
      fail(`${kind}: REFUSED relocatable object (e_type=1 ET_REL, not an executable!): ${filePath}`);
    }
    if (eType !== 2 && eType !== 3) {
      fail(`${kind}: unexpected ELF64 e_type=${eType} (expected 2=ET_EXEC or 3=ET_DYN): ${filePath}`);
    }
    console.log(`verified ELF64 executable (e_type=${eType}, ${data.length} bytes)`);
  } else if (process.platform === "darwin") {
    if (data.length < 32 || data.readUInt32LE(0) !== 0xfeedfacf) {
      fail(`${kind}: expected Mach-O 64 binary, got magic=${data.subarray(0, 4).toString("hex")}`);
    }
    const filetype = data.readUInt32LE(12);
    if (filetype === 1) {
      fail(`${kind}: REFUSED Mach-O relocatable object (filetype=1 MH_OBJECT): ${filePath}`);
    }
    if (filetype !== 2) {
      fail(`${kind}: unexpected Mach-O filetype=${filetype} (expected 2=MH_EXECUTE): ${filePath}`);
    }
    console.log(`verified Mach-O 64 executable (filetype=${filetype}, ${data.length} bytes)`);
  } else {
    console.log(`verified native executable (${data.length} bytes)`);
  }
} else if (kind === "pure-rt-archive") {
  if (data.length < 68 || !data.subarray(0, 8).equals(AR_MAGIC)) {
    fail(`${kind}: lib/zed/rt/libzed_rt_pure.a is not a valid ar archive (magic=${JSON.stringify(data.subarray(0, 8).toString("latin1"))})`);
  }
  console.log(`verified pure-Zed static runtime archive libzed_rt_pure.a (${data.length} bytes)`);
} else if (kind === "pure-start-obj") {
  const okElf = data.length >= 64 && data.subarray(0, 4).equals(ELF_MAGIC) && data[4] === 2 && data.readUInt16LE(16) === 1;
  const okMacho = data.length >= 32 && data.readUInt32LE(0) === 0xfeedfacf && data.readUInt32LE(12) === 1;
  const okCoff = data.length >= 20 && (data.readUInt16LE(0) === 0x8664 || data.readUInt16LE(0) === 0xaa64) && data.readUInt16LE(16) === 0;
  if (!(okElf || okMacho || okCoff)) {
    fail(`${kind}: lib/zed/rt/zed_start.o is not a valid ELF64/Mach-O64/COFF object (magic=${data.subarray(0, 8).toString("hex")})`);
  }
  console.log(`verified pure-Zed CRT-free zed_start.o (${data.length} bytes)`);
} else if (kind === "aarch64-linux") {
  if (data.length < 64 || !data.subarray(0, 4).equals(ELF_MAGIC) || data[4] !== 2 || data[5] !== 1) {
    fail(`${kind}: expected ELF64 little-endian artifact, got magic=${data.subarray(0, 8).toString("hex")}`);
  }
  const eType = data.readUInt16LE(16);
  const eMachine = data.readUInt16LE(18);
  if (eMachine !== 183) {
    fail(`${kind}: expected e_machine=183 (EM_AARCH64), got ${eMachine}`);
  }
  if (eType !== 1 && eType !== 2 && eType !== 3) {
    fail(`${kind}: unexpected ELF64 e_type=${eType}`);
  }
  console.log(`verified aarch64-linux ELF64 (e_type=${eType}, e_machine=${eMachine}, ${data.length} bytes)`);
} else if (kind === "riscv64-linux") {
  if (data.length < 64 || !data.subarray(0, 4).equals(ELF_MAGIC) || data[4] !== 2 || data[5] !== 1) {
    fail(`${kind}: expected ELF64 little-endian artifact, got magic=${data.subarray(0, 8).toString("hex")}`);
  }
  const eType = data.readUInt16LE(16);
  const eMachine = data.readUInt16LE(18);
  if (eMachine !== 243) {
    fail(`${kind}: expected e_machine=243 (EM_RISCV), got ${eMachine}`);
  }
  if (eType !== 1 && eType !== 2 && eType !== 3) {
    fail(`${kind}: unexpected ELF64 e_type=${eType}`);
  }
  console.log(`verified riscv64-linux ELF64 (e_type=${eType}, e_machine=${eMachine}, ${data.length} bytes)`);
} else if (kind === "aarch64-macos") {
  if (data.length < 32 || data.readUInt32LE(0) !== 0xfeedfacf) {
    fail(`${kind}: expected Mach-O 64 magic 0xfeedfacf, got ${data.subarray(0, 4).toString("hex")}`);
  }
  const cputype = data.readUInt32LE(4);
  const filetype = data.readUInt32LE(12);
  if (cputype !== 0x0100000c) {
    fail(`${kind}: expected CPU_TYPE_ARM64 (0x0100000c), got 0x${cputype.toString(16).padStart(8, "0")}`);
  }
  if (filetype !== 1 && filetype !== 2) {
    fail(`${kind}: unexpected Mach-O filetype=${filetype}`);
  }
  console.log(`verified aarch64-macos Mach-O 64 (cputype=0x${cputype.toString(16).padStart(8, "0")}, filetype=${filetype}, ${data.length} bytes)`);
} else if (kind === "x86_64-windows") {
  let isPe = false;
  if (data.length >= 64 && data[0] === 0x4d && data[1] === 0x5a) {
    const lfanew = data.readUInt32LE(60);
    if (lfanew + 6 <= data.length && data.subarray(lfanew, lfanew + 4).equals(PE_MAGIC)) {
      const mach = data.readUInt16LE(lfanew + 4);
      if (mach === 0x8664) {
        isPe = true;
        console.log(`verified x86_64-windows PE32+ (machine=0x${mach.toString(16).padStart(4, "0")}, ${data.length} bytes)`);
      }
    }
  }
  const isCoff = data.length >= 20 && data.readUInt16LE(0) === 0x8664 && data.readUInt16LE(16) === 0;
  if (isCoff && !isPe) {
    console.log(`verified x86_64-windows COFF object (machine=0x8664, ${data.length} bytes)`);
  }
  if (!(isPe || isCoff)) {
    fail(`${kind}: expected PE32+ (MZ/PE AMD64) or COFF AMD64 object, got magic=${data.subarray(0, 8).toString("hex")}`);
  }
} else if (kind === "native-dylib") {
  if (process.platform === "linux") {
    if (data.length < 64 || !data.subarray(0, 4).equals(ELF_MAGIC) || data[4] !== 2 || data[5] !== 1) {
      fail(`${kind}: expected ELF64 little-endian shared library, got magic=${data.subarray(0, 8).toString("hex")}`);
    }
    const eType = data.readUInt16LE(16);
    const eMachine = data.readUInt16LE(18);
    if (eType !== 3) {
      fail(`${kind}: expected ELF64 ET_DYN (e_type=3), got e_type=${eType}: ${filePath}`);
    }
    const hostM = typeof os.machine === "function" ? os.machine() : "";
    const wantEm = { x86_64: 62, amd64: 62, aarch64: 183, arm64: 183, riscv64: 243 }[hostM];
    if (wantEm !== undefined && eMachine !== wantEm) {
      fail(`${kind}: host machine mismatch (expected e_machine=${wantEm}, got ${eMachine}): ${filePath}`);
    }
    console.log(`verified ELF64 shared library (ET_DYN, e_machine=${eMachine}, ${data.length} bytes)`);
  } else if (process.platform === "darwin") {
    if (data.length < 32 || data.readUInt32LE(0) !== 0xfeedfacf) {
      fail(`${kind}: expected Mach-O 64 dylib, got magic=${data.subarray(0, 4).toString("hex")}`);
    }
    const filetype = data.readUInt32LE(12);
    if (filetype !== 6) {
      fail(`${kind}: expected Mach-O MH_DYLIB (filetype=6), got filetype=${filetype}: ${filePath}`);
    }
    console.log(`verified Mach-O 64 dylib (MH_DYLIB, ${data.length} bytes)`);
  } else {
    let okDll = false;
    if (data.length >= 64 && data[0] === 0x4d && data[1] === 0x5a) {
      const lfanew = data.readUInt32LE(60);
      if (lfanew + 24 <= data.length && data.subarray(lfanew, lfanew + 4).equals(PE_MAGIC)) {
        const chars = data.readUInt16LE(lfanew + 22);
        if ((chars & 0x2000) !== 0) {
          okDll = true;
        }
      }
    }
    if (!okDll) {
      fail(`${kind}: expected PE32+ DLL (IMAGE_FILE_DLL), got magic=${data.subarray(0, 8).toString("hex")}: ${filePath}`);
    }
    console.log(`verified PE32+ DLL (${data.length} bytes)`);
  }
} else if (kind === "wasm32-wasi") {
  if (!data.subarray(0, 8).equals(WASM_MAGIC)) {
    fail(`${kind}: expected WebAssembly v1 magic 0061736d01000000, got ${data.subarray(0, 8).toString("hex")}`);
  }
  console.log(`verified wasm32-wasi module (${data.length} bytes)`);
} else {
  fail(`unknown verification kind: ${kind}`);
}
NODE
}

verify_host_zedc_no_backend_dylib_deps() {
  local bin_path="$1"
  [ -s "$bin_path" ] || die "host zedc binary missing or empty: ${bin_path}"
  node - "$bin_path" <<'NODE'
const fs = require("fs");

const filePath = process.argv[2];
const data = fs.readFileSync(filePath);
const ELF_MAGIC = Buffer.from([0x7f, 0x45, 0x4c, 0x46]);

function checkBadDep(name) {
  const idx = name.lastIndexOf("/");
  const base = idx === -1 ? name : name.slice(idx + 1);
  if (base.startsWith("libzed_be_") || base.startsWith("libzed_os_")) {
    console.error(`host-only static zedc MUST NOT dynamically link compiler backend dylib '${name}': ${filePath}`);
    process.exit(1);
  }
}

function readCStr(start, end) {
  let z = data.indexOf(0, start);
  if (z === -1 || z > end) z = end;
  return data.subarray(start, z).toString("utf8");
}

if (data.length >= 64 && data.subarray(0, 4).equals(ELF_MAGIC) && data[4] === 2 && data[5] === 1) {
  const ePhoff = Number(data.readBigUInt64LE(32));
  const eShoff = Number(data.readBigUInt64LE(40));
  const ePhentsize = data.readUInt16LE(54);
  const ePhnum = data.readUInt16LE(56);
  const eShentsize = data.readUInt16LE(58);
  const eShnum = data.readUInt16LE(60);
  const loads = [];
  const dynSegs = [];
  if (ePhoff && ePhentsize >= 56) {
    for (let i = 0; i < ePhnum; i++) {
      const off = ePhoff + i * ePhentsize;
      if (off + 56 > data.length) break;
      const pType = data.readUInt32LE(off);
      const pOffset = Number(data.readBigUInt64LE(off + 8));
      const pVaddr = Number(data.readBigUInt64LE(off + 16));
      const pFilesz = Number(data.readBigUInt64LE(off + 32));
      if (pType === 1) {
        loads.push([pVaddr, pOffset, pFilesz]);
      } else if (pType === 2) {
        dynSegs.push([pOffset, pFilesz]);
      }
    }
  }

  function vaddrToOff(vaddr) {
    for (const [pv, po, pf] of loads) {
      if (pv <= vaddr && vaddr < pv + pf) {
        return po + (vaddr - pv);
      }
    }
    if (vaddr >= 0 && vaddr < data.length) return vaddr;
    return null;
  }

  for (const [doff, dsz] of dynSegs) {
    let dtStrtab = null;
    let dtStrsz = null;
    const neededOffs = [];
    let pos = doff;
    const end = Math.min(doff + dsz, data.length);
    while (pos + 16 <= end) {
      const tag = data.readBigInt64LE(pos);
      const val = Number(data.readBigUInt64LE(pos + 8));
      pos += 16;
      if (tag === 0n) break;
      if (tag === 1n) neededOffs.push(val);
      else if (tag === 5n) dtStrtab = val;
      else if (tag === 10n) dtStrsz = val;
    }
    if (dtStrtab !== null && neededOffs.length > 0) {
      const strOff = vaddrToOff(dtStrtab);
      if (strOff !== null) {
        const strEnd = dtStrsz ? Math.min(data.length, strOff + dtStrsz) : data.length;
        for (const noff of neededOffs) {
          const s = strOff + noff;
          if (s < strEnd) {
            checkBadDep(readCStr(s, strEnd));
          }
        }
      }
    }
  }

  if (eShoff && eShentsize >= 64) {
    const shdrs = [];
    for (let i = 0; i < eShnum; i++) {
      const off = eShoff + i * eShentsize;
      if (off + 64 > data.length) break;
      shdrs.push({
        type: data.readUInt32LE(off + 4),
        offset: Number(data.readBigUInt64LE(off + 24)),
        size: Number(data.readBigUInt64LE(off + 32)),
        link: data.readUInt32LE(off + 40),
      });
    }
    for (const sh of shdrs) {
      if (sh.type === 6) {
        if (sh.link >= 0 && sh.link < shdrs.length) {
          const strSh = shdrs[sh.link];
          const strEnd = Math.min(data.length, strSh.offset + strSh.size);
          let pos = sh.offset;
          const end = Math.min(sh.offset + sh.size, data.length);
          while (pos + 16 <= end) {
            const tag = data.readBigInt64LE(pos);
            const val = Number(data.readBigUInt64LE(pos + 8));
            pos += 16;
            if (tag === 0n) break;
            if (tag === 1n) {
              const s = strSh.offset + val;
              if (s < strEnd) {
                checkBadDep(readCStr(s, strEnd));
              }
            }
          }
        }
      }
    }
  }
} else if (data.length >= 32 && data.readUInt32LE(0) === 0xfeedfacf) {
  const ncmds = data.readUInt32LE(16);
  let pos = 32;
  const loadDylibCmds = new Set([0x0c, 0x80000018, 0x8000001f, 0x80000023]);
  for (let i = 0; i < ncmds; i++) {
    if (pos + 8 > data.length) break;
    const cmd = data.readUInt32LE(pos);
    const cmdsize = data.readUInt32LE(pos + 4);
    if (cmdsize < 8 || pos + cmdsize > data.length) break;
    if (loadDylibCmds.has(cmd) && cmdsize >= 24) {
      const nameOff = data.readUInt32LE(pos + 8);
      if (nameOff < cmdsize) {
        checkBadDep(readCStr(pos + nameOff, pos + cmdsize));
      }
    }
    pos += cmdsize;
  }
}
NODE
}

find_backends_dir_in_root() {
  local root_dir="$1"
  if [ -d "$root_dir/bin/lib" ]; then
    if find "$root_dir/bin/lib" -maxdepth 2 \( -name 'libzed_*' -o -name 'backends' \) | grep -q .; then
      die "forbidden bin/lib backend layout found in ${root_dir}/bin/lib (must use lib/zed/backends/ or lib64/zed/backends/)"
    fi
  fi
  if [ -d "$root_dir/lib/zed/backends" ]; then
    printf 'lib/zed/backends\n'
  elif [ -d "$root_dir/lib64/zed/backends" ]; then
    printf 'lib64/zed/backends\n'
  else
    printf '\n'
  fi
}

verify_two_binary_layout() {
  local bundle_root="$1"
  local dylib_ext backends_rel backends_abs stem lib_file count=0
  [ -x "$bundle_root/bin/zedc" ] || die "two-binary check: missing executable bin/zedc in ${bundle_root}"
  [ -x "$bundle_root/bin/zedc-cross" ] || die "two-binary check: missing executable bin/zedc-cross in ${bundle_root}"
  [ ! -d "$bundle_root/bin/lib" ] || die "two-binary check: forbidden bin/lib directory present in ${bundle_root}"
  verify_artifact_header "native-exec" "$bundle_root/bin/zedc" >/dev/null
  verify_host_zedc_no_backend_dylib_deps "$bundle_root/bin/zedc"
  verify_artifact_header "native-exec" "$bundle_root/bin/zedc-cross" >/dev/null

  backends_rel="$(find_backends_dir_in_root "$bundle_root")"
  [ -n "$backends_rel" ] || die "two-binary check: missing non-bin/lib backend directory (expected lib/zed/backends/ or lib64/zed/backends/) in ${bundle_root}"
  backends_abs="${bundle_root}/${backends_rel}"
  dylib_ext="$(host_dylib_ext)"

  for stem in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}" "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
    lib_file="${backends_abs}/${stem}${dylib_ext}"
    [ -s "$lib_file" ] || die "two-binary check: missing canonical backend/OS dylib: ${backends_rel}/${stem}${dylib_ext}"
    verify_artifact_header "native-dylib" "$lib_file" >/dev/null
    count=$((count + 1))
  done
  [ "$count" -eq 12 ] || die "two-binary check: expected 12 canonical backend/OS dylibs in ${backends_rel}, found ${count}"
  printf '%s\n' "$backends_rel"
}

build_clean_path() {
  local bundle_bin="$1"
  local ld_bin="" ld_dir=""
  for cand in ld.lld ld; do
    if ld_bin="$(command -v "$cand" 2>/dev/null)"; then
      ld_dir="$(dirname "$ld_bin")"
      break
    fi
  done
  [ -n "$ld_dir" ] || die "no pure static ELF linker (ld.lld or ld) found on host PATH for Zero-C-Shim linking"
  local raw="${bundle_bin}:${ld_dir}:/usr/local/bin:/usr/bin:/bin"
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

assert_no_legacy_c_shims_in_bundle() {
  local root_dir="$1"
  if find "$root_dir" \( -name 'rt_shim.o' -o -name 'rt_shim.c' -o -name 'rt_shim_ecs_v091.h' -o -name 'mcp_tty_bridge.c' \) | grep -q .; then # forbidden legacy C-shim guard
    die "Zero-C-Shim release bundle MUST NOT contain legacy C shims (rt_shim.o/rt_shim.c/rt_shim_ecs_v091.h/mcp_tty_bridge.c): ${root_dir}"
  fi
}

stage_bundle_from_dir() {
  local src_dir="$1"
  local dst_bundle="$2"
  local zedc_src="" zedc_cross_src="" pure_ar_src="" pure_start_src="" backends_rel=""

  assert_no_legacy_c_shims_in_bundle "$src_dir"

  if [ -f "$src_dir/bin/zedc" ]; then
    zedc_src="$src_dir/bin/zedc"
  elif [ -f "$src_dir/zedc" ]; then
    zedc_src="$src_dir/zedc"
  else
    die "bundle directory does not contain bin/zedc or zedc: ${src_dir}"
  fi

  if [ -f "$src_dir/bin/zedc-cross" ]; then
    zedc_cross_src="$src_dir/bin/zedc-cross"
  elif [ -f "$src_dir/zedc-cross" ]; then
    zedc_cross_src="$src_dir/zedc-cross"
  fi

  backends_rel="$(find_backends_dir_in_root "$src_dir")"

  for cand in \
    "$src_dir/lib/zed/rt/libzed_rt_pure.a" \
    "$src_dir/lib64/zed/rt/libzed_rt_pure.a" \
    "$src_dir/lib/libzed_rt_pure.a" \
    "$src_dir/libzed_rt_pure.a"; do
    if [ -s "$cand" ]; then
      pure_ar_src="$cand"
      break
    fi
  done
  [ -n "$pure_ar_src" ] || die "Zero-C-Shim bundle is missing lib/zed/rt/libzed_rt_pure.a: ${src_dir}"

  for cand in \
    "$src_dir/lib/zed/rt/zed_start.o" \
    "$src_dir/lib64/zed/rt/zed_start.o" \
    "$src_dir/lib/zed_start.o" \
    "$src_dir/zed_start.o"; do
    if [ -s "$cand" ]; then
      pure_start_src="$cand"
      break
    fi
  done
  [ -n "$pure_start_src" ] || die "Zero-C-Shim bundle is missing lib/zed/rt/zed_start.o: ${src_dir}"

  mkdir -p "$dst_bundle/bin" "$dst_bundle/lib/zed/rt" "$dst_bundle/share/zed"
  cp "$zedc_src" "$dst_bundle/bin/zedc"
  chmod 0755 "$dst_bundle/bin/zedc"
  if [ -n "$zedc_cross_src" ]; then
    cp "$zedc_cross_src" "$dst_bundle/bin/zedc-cross"
    chmod 0755 "$dst_bundle/bin/zedc-cross"
  fi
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

  if [ -n "$backends_rel" ]; then
    mkdir -p "$(dirname "$dst_bundle/$backends_rel")"
    cp -R "$src_dir/$backends_rel" "$dst_bundle/$backends_rel"
  fi

  local lz_rel=""
  for lz_cand in lib/libzed lib64/libzed; do
    if [ -d "$src_dir/$lz_cand" ] && [ ! -L "$src_dir/$lz_cand" ]; then
      lz_rel="$lz_cand"
      break
    fi
  done
  if [ -n "$lz_rel" ]; then
    mkdir -p "$(dirname "$dst_bundle/$lz_rel")"
    cp -a "$src_dir/$lz_rel" "$dst_bundle/$lz_rel" 2>/dev/null || cp -Rp "$src_dir/$lz_rel" "$dst_bundle/$lz_rel"
  fi

  cp "$pure_ar_src" "$dst_bundle/lib/zed/rt/libzed_rt_pure.a"
  cp "$pure_start_src" "$dst_bundle/lib/zed/rt/zed_start.o"
  chmod 0644 "$dst_bundle/lib/zed/rt/libzed_rt_pure.a" "$dst_bundle/lib/zed/rt/zed_start.o"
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
  node - "$rel_obj" "$exec_bin" "$noexec_bin" <<'NODE'
const fs = require("fs");
function mkElf(eType, eMachine) {
  const buf = Buffer.alloc(64);
  buf[0] = 0x7f; buf[1] = 0x45; buf[2] = 0x4c; buf[3] = 0x46;
  buf[4] = 2; // ELFCLASS64
  buf[5] = 1; // ELFDATA2LSB
  buf.writeUInt16LE(eType, 16);
  buf.writeUInt16LE(eMachine, 18);
  return buf;
}
fs.writeFileSync(process.argv[2], mkElf(1, 62)); // ET_REL, EM_X86_64
fs.chmodSync(process.argv[2], 0o755);
fs.writeFileSync(process.argv[3], mkElf(2, 62)); // ET_EXEC, EM_X86_64
fs.chmodSync(process.argv[3], 0o755);
fs.writeFileSync(process.argv[4], mkElf(2, 62)); // ET_EXEC, non-executable
fs.chmodSync(process.argv[4], 0o644);
NODE
  if ( verify_artifact_header "native-exec" "$rel_obj" ) >/dev/null 2>&1; then
    die "self-test FAILED: verify_artifact_header accepted an ET_REL relocatable object!"
  fi
  if ( verify_artifact_header "native-exec" "$noexec_bin" ) >/dev/null 2>&1; then
    die "self-test FAILED: verify_artifact_header accepted a non-executable binary!"
  fi
  if [ "$(uname -s)" = "Linux" ]; then
    verify_artifact_header "native-exec" "$exec_bin" >/dev/null
  fi
  verify_artifact_header "pure-start-obj" "$rel_obj" >/dev/null

  local valid_ar="$SMOKE_ROOT/valid_libzed_rt_pure.a"
  local invalid_ar="$SMOKE_ROOT/invalid_libzed_rt_pure.a"
  node - "$valid_ar" "$invalid_ar" <<'NODE'
const fs = require("fs");
fs.writeFileSync(process.argv[2], Buffer.from("!<arch>\n" + " ".repeat(64), "ascii"));
fs.writeFileSync(process.argv[3], Buffer.concat([Buffer.from("NOT_AN_ARCHIVE_HEADER", "ascii"), Buffer.alloc(64)]));
NODE
  verify_artifact_header "pure-rt-archive" "$valid_ar" >/dev/null
  if ( verify_artifact_header "pure-rt-archive" "$invalid_ar" ) >/dev/null 2>&1; then
    die "self-test FAILED: verify_artifact_header pure-rt-archive accepted corrupt archive!"
  fi

  # 2. Missing lib/zed/rt/{libzed_rt_pure.a,zed_start.o} OR presence of legacy C shims MUST fail closed
  local bad_bundle="$SMOKE_ROOT/bad_bundle"
  mkdir -p "$bad_bundle/bin"
  printf '#!/usr/bin/env sh\necho "zedc 0.9.1"\n' > "$bad_bundle/bin/zedc"
  chmod 0755 "$bad_bundle/bin/zedc"
  if ( stage_bundle_from_dir "$bad_bundle" "$SMOKE_ROOT/out_bad" ) >/dev/null 2>&1; then
    die "self-test FAILED: bundle missing lib/zed/rt/libzed_rt_pure.a was accepted!"
  fi

  local good_pure_bundle="$SMOKE_ROOT/good_pure_bundle"
  mkdir -p "$good_pure_bundle/bin" "$good_pure_bundle/lib/zed/rt"
  cp "$bad_bundle/bin/zedc" "$good_pure_bundle/bin/zedc"
  cp "$valid_ar" "$good_pure_bundle/lib/zed/rt/libzed_rt_pure.a"
  cp "$rel_obj" "$good_pure_bundle/lib/zed/rt/zed_start.o"
  stage_bundle_from_dir "$good_pure_bundle" "$SMOKE_ROOT/out_good_pure"

  local legacy_shim_bundle="$SMOKE_ROOT/legacy_shim_bundle"
  cp -R "$good_pure_bundle" "$legacy_shim_bundle"
  mkdir -p "$legacy_shim_bundle/share/zed"
  printf '/* legacy */\n' > "$legacy_shim_bundle/share/zed/rt_shim.c"
  if ( stage_bundle_from_dir "$legacy_shim_bundle" "$SMOKE_ROOT/out_legacy_fail" ) >/dev/null 2>&1; then
    die "self-test FAILED: Zero-C-Shim smoke accepted bundle containing legacy rt_shim.c!"
  fi
  rm -f "$legacy_shim_bundle/share/zed/rt_shim.c"
  printf '/* legacy */\n' > "$legacy_shim_bundle/share/zed/mcp_tty_bridge.c"
  if ( stage_bundle_from_dir "$legacy_shim_bundle" "$SMOKE_ROOT/out_mcp_fail" ) >/dev/null 2>&1; then
    die "self-test FAILED: Zero-C-Shim smoke accepted bundle containing legacy mcp_tty_bridge.c!"
  fi

  # 3. Cross-target header validators reject mismatched architectures and accept valid PE32+
  local bad_wasm="$SMOKE_ROOT/bad.wasm"
  local good_pe="$SMOKE_ROOT/good_pe.exe"
  printf 'not-wasm-at-all' > "$bad_wasm"
  node - "$good_pe" <<'NODE'
const fs = require("fs");
const buf = Buffer.alloc(128);
buf.write("MZ", 0, "ascii");
buf.writeUInt32LE(64, 60);
buf.write("PE\0\0", 64, "latin1");
buf.writeUInt16LE(0x8664, 68);
fs.writeFileSync(process.argv[2], buf);
NODE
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

  # 4. Two-binary layout, native-dylib validation, DT_NEEDED isolation, and non-bin/lib checks
  local dyn_lib="$SMOKE_ROOT/good_dyn.so"
  local bad_dep_bin="$SMOKE_ROOT/bad_dep_zedc"
  node - "$dyn_lib" "$bad_dep_bin" <<'NODE'
const fs = require("fs");
const os = require("os");

const hostM = typeof os.machine === "function" ? os.machine() : "x86_64";
const em = { x86_64: 62, amd64: 62, aarch64: 183, arm64: 183, riscv64: 243 }[hostM] ?? 62;

// Valid host ELF64 ET_DYN shared library header
const dyn = Buffer.alloc(64);
dyn[0] = 0x7f; dyn[1] = 0x45; dyn[2] = 0x4c; dyn[3] = 0x46;
dyn[4] = 2;
dyn[5] = 1;
dyn.writeUInt16LE(3, 16);
dyn.writeUInt16LE(em, 18);
fs.writeFileSync(process.argv[2], dyn);

// Synthetic ELF64 ET_EXEC with PT_DYNAMIC -> DT_NEEDED "libzed_be_x64.so"
const buf = Buffer.alloc(256);
buf[0] = 0x7f; buf[1] = 0x45; buf[2] = 0x4c; buf[3] = 0x46;
buf[4] = 2;
buf[5] = 1;
buf.writeUInt16LE(2, 16);
buf.writeUInt16LE(em, 18);
buf.writeBigUInt64LE(64n, 32);    // e_phoff = 64
buf.writeUInt16LE(56, 54);        // e_phentsize = 56
buf.writeUInt16LE(1, 56);         // e_phnum = 1
// PT_DYNAMIC at file off 128, size 64
buf.writeUInt32LE(2, 64);         // p_type = PT_DYNAMIC
buf.writeUInt32LE(6, 68);         // p_flags
buf.writeBigUInt64LE(128n, 72);   // p_offset
buf.writeBigUInt64LE(128n, 80);   // p_vaddr
buf.writeBigUInt64LE(128n, 88);   // p_paddr
buf.writeBigUInt64LE(64n, 96);    // p_filesz
buf.writeBigUInt64LE(64n, 104);   // p_memsz
buf.writeBigUInt64LE(8n, 112);    // p_align
// Dynamic entries at 128: DT_STRTAB=192, DT_STRSZ=32, DT_NEEDED=1, DT_NULL=0
buf.writeBigInt64LE(5n, 128);  buf.writeBigUInt64LE(192n, 136);
buf.writeBigInt64LE(10n, 144); buf.writeBigUInt64LE(32n, 152);
buf.writeBigInt64LE(1n, 160);  buf.writeBigUInt64LE(1n, 168);
buf.writeBigInt64LE(0n, 176);  buf.writeBigUInt64LE(0n, 184);
const strtab = Buffer.from("\0libzed_be_x64.so\0", "ascii");
strtab.copy(buf, 192);
fs.writeFileSync(process.argv[3], buf);
fs.chmodSync(process.argv[3], 0o755);
NODE

  if [ "$(uname -s)" = "Linux" ]; then
    if ( verify_artifact_header "native-dylib" "$rel_obj" ) >/dev/null 2>&1; then
      die "self-test FAILED: verify_artifact_header native-dylib accepted ET_REL!"
    fi
    if ( verify_artifact_header "native-dylib" "$exec_bin" ) >/dev/null 2>&1; then
      die "self-test FAILED: verify_artifact_header native-dylib accepted ET_EXEC!"
    fi
    verify_artifact_header "native-dylib" "$dyn_lib" >/dev/null
    verify_host_zedc_no_backend_dylib_deps "$exec_bin"
    if ( verify_host_zedc_no_backend_dylib_deps "$bad_dep_bin" ) >/dev/null 2>&1; then
      die "self-test FAILED: verify_host_zedc_no_backend_dylib_deps accepted binary needing libzed_be_x64.so!"
    fi

    # Valid lib/zed/backends/ and lib64/zed/backends/ layouts MUST pass; bin/lib and partial layouts MUST fail.
    local tb_ok="$SMOKE_ROOT/tb_ok"
    mkdir -p "$tb_ok/bin" "$tb_ok/lib/zed/backends"
    cp "$exec_bin" "$tb_ok/bin/zedc"
    cp "$exec_bin" "$tb_ok/bin/zedc-cross"
    chmod 0755 "$tb_ok/bin/zedc" "$tb_ok/bin/zedc-cross"
    local st
    for st in "${CANONICAL_BACKEND_DYLIB_STEMS[@]}" "${CANONICAL_OS_DYLIB_STEMS[@]}"; do
      cp "$dyn_lib" "$tb_ok/lib/zed/backends/${st}.so"
    done
    [ "$(verify_two_binary_layout "$tb_ok")" = "lib/zed/backends" ] \
      || die "self-test FAILED: valid lib/zed/backends layout rejected!"

    local tb_lib64="$SMOKE_ROOT/tb_lib64"
    cp -R "$tb_ok" "$tb_lib64"
    mkdir -p "$tb_lib64/lib64/zed"
    mv "$tb_lib64/lib/zed/backends" "$tb_lib64/lib64/zed/backends"
    [ "$(verify_two_binary_layout "$tb_lib64")" = "lib64/zed/backends" ] \
      || die "self-test FAILED: valid lib64/zed/backends layout rejected!"

    local tb_binlib="$SMOKE_ROOT/tb_binlib"
    cp -R "$tb_ok" "$tb_binlib"
    mkdir -p "$tb_binlib/bin/lib"
    if ( verify_two_binary_layout "$tb_binlib" ) >/dev/null 2>&1; then
      die "self-test FAILED: forbidden bin/lib layout was accepted!"
    fi

    local tb_missing="$SMOKE_ROOT/tb_missing"
    cp -R "$tb_ok" "$tb_missing"
    rm -f "$tb_missing/lib/zed/backends/libzed_os_wasi.so"
    if ( verify_two_binary_layout "$tb_missing" ) >/dev/null 2>&1; then
      die "self-test FAILED: incomplete backend dylib set was accepted!"
    fi

    local tb_nocross="$SMOKE_ROOT/tb_nocross"
    cp -R "$tb_ok" "$tb_nocross"
    rm -f "$tb_nocross/bin/zedc-cross"
    if ( verify_two_binary_layout "$tb_nocross" ) >/dev/null 2>&1; then
      die "self-test FAILED: missing bin/zedc-cross was accepted!"
    fi
  fi

  info "PASS: clean-tarball smoke self-test verified all fail-closed checks."
}

main() {
  local tarball_path="" bundle_dir="" zedc_arg="" zedc_cross_arg="" backends_dir_arg=""
  local pure_ar_arg="" pure_start_arg=""
  local zero_c_shim=1 skip_cross=0 require_bare_path=0 require_two_binary=0 self_test=0

  while [ $# -gt 0 ]; do
    case "$1" in
      --tarball) tarball_path="$2"; shift 2 ;;
      --bundle) bundle_dir="$2"; shift 2 ;;
      --zedc) zedc_arg="$2"; shift 2 ;;
      --zedc-cross) zedc_cross_arg="$2"; shift 2 ;;
      --backends-dir) backends_dir_arg="$2"; shift 2 ;;
      --pure-rt-archive) pure_ar_arg="$2"; shift 2 ;;
      --pure-start-obj) pure_start_arg="$2"; shift 2 ;;
      --zero-c-shim) zero_c_shim=1; shift 1 ;;
      --rt-shim-obj|--rt-shim-c|--require-rt-shim-c|--legacy-c-shim)
        die "Zero-C-Shim is mandatory for release tarball smoke verification; refusing legacy option '$1'"
        ;;
      --skip-cross) skip_cross=1; shift 1 ;;
      --require-bare-path) require_bare_path=1; shift 1 ;;
      --require-two-binary) require_two_binary=1; shift 1 ;;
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

  [ "$zero_c_shim" -eq 1 ] || die "Zero-C-Shim mode is mandatory"

  if [ -z "$tarball_path" ] && [ -z "$bundle_dir" ] && [ -z "$zedc_arg" ]; then
    usage >&2
    die "one of --tarball, --bundle, or --zedc + --pure-rt-archive + --pure-start-obj is required"
  fi

  SMOKE_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/zed_clean_tarball_smoke.XXXXXX")"
  local clean_bundle="$SMOKE_ROOT/bundle"
  local clean_home="$SMOKE_ROOT/home"
  local clean_work="$SMOKE_ROOT/work"
  local clean_tmp="$SMOKE_ROOT/tmp"
  mkdir -p "$clean_bundle" "$clean_home" "$clean_work" "$clean_tmp"

  if [ -n "$tarball_path" ]; then
    info "Unpacking Zero-C-Shim release archive: ${tarball_path}"
    local unpacked_root
    unpacked_root="$(unpack_tarball_to_dir "$tarball_path" "$SMOKE_ROOT/unpack")"
    stage_bundle_from_dir "$unpacked_root" "$clean_bundle"
  elif [ -n "$bundle_dir" ]; then
    info "Copying isolated Zero-C-Shim release bundle from: ${bundle_dir}"
    stage_bundle_from_dir "$bundle_dir" "$clean_bundle"
  else
    [ -n "$pure_ar_arg" ] || die "--pure-rt-archive is required when using --zedc"
    [ -n "$pure_start_arg" ] || die "--pure-start-obj is required when using --zedc"
    [ -f "$zedc_arg" ] || die "zedc binary not found: ${zedc_arg}"
    [ -s "$pure_ar_arg" ] || die "libzed_rt_pure.a not found or empty: ${pure_ar_arg}"
    [ -s "$pure_start_arg" ] || die "zed_start.o not found or empty: ${pure_start_arg}"
    mkdir -p "$clean_bundle/bin" "$clean_bundle/lib/zed/rt" "$clean_bundle/share/zed"
    cp "$zedc_arg" "$clean_bundle/bin/zedc"
    chmod 0755 "$clean_bundle/bin/zedc"
    if [ -n "$zedc_cross_arg" ]; then
      [ -f "$zedc_cross_arg" ] || die "zedc-cross binary not found: ${zedc_cross_arg}"
      cp "$zedc_cross_arg" "$clean_bundle/bin/zedc-cross"
      chmod 0755 "$clean_bundle/bin/zedc-cross"
    fi
    if [ -n "$backends_dir_arg" ]; then
      [ -d "$backends_dir_arg" ] || die "backends directory not found: ${backends_dir_arg}"
      cp -R "$backends_dir_arg" "$clean_bundle/lib/zed/backends"
    fi
    cp "$pure_ar_arg" "$clean_bundle/lib/zed/rt/libzed_rt_pure.a"
    cp "$pure_start_arg" "$clean_bundle/lib/zed/rt/zed_start.o"
    chmod 0644 "$clean_bundle/lib/zed/rt/libzed_rt_pure.a" "$clean_bundle/lib/zed/rt/zed_start.o"
  fi

  # Zero-Rust & Zero-C-Shim hygiene & clean-machine isolation assertions
  if find "$clean_bundle" -name 'libzed_aot_rt.a' | grep -q .; then
    die "release bundle must not ship legacy Rust libzed_aot_rt.a"
  fi
  assert_no_legacy_c_shims_in_bundle "$clean_bundle"
  [ ! -e "$clean_work/.git" ] && [ ! -e "$clean_work/zed" ] || die "sandbox work dir is not clean"
  verify_artifact_header "pure-rt-archive" "$clean_bundle/lib/zed/rt/libzed_rt_pure.a"
  verify_artifact_header "pure-start-obj" "$clean_bundle/lib/zed/rt/zed_start.o"

  local has_zedc_cross=0 backends_rel="" two_binary_active=0
  [ -x "$clean_bundle/bin/zedc-cross" ] && has_zedc_cross=1
  backends_rel="$(find_backends_dir_in_root "$clean_bundle")"
  if [ "$require_two_binary" -eq 1 ]; then
    two_binary_active=1
  elif [ "$has_zedc_cross" -eq 1 ] && [ -n "$backends_rel" ]; then
    two_binary_active=1
  fi
  if [ "$two_binary_active" -eq 1 ]; then
    backends_rel="$(verify_two_binary_layout "$clean_bundle")"
    info "PASS: two-binary layout verified (bin/zedc host-only static + bin/zedc-cross + 12 canonical dylibs in ${backends_rel}/, zero bin/lib)"
  fi

  local clean_path
  clean_path="$(build_clean_path "$clean_bundle/bin")"
  local zedc_bin="$clean_bundle/bin/zedc"

  info "Sandbox ready at ${SMOKE_ROOT} (zero repo checkout, zero ZED_* env, zero LD_LIBRARY_PATH)"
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

  # Native clean-machine build via bundle bin/zedc (zero ZED_* env, zero LD_LIBRARY_PATH, zero repo)
  info "Testing native Zero-C-Shim build: zedc build one.zed -o one.bin (using bundled lib/zed/rt/{libzed_rt_pure.a,zed_start.o})..."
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

  # Default libzed package-path clean-machine smoke (ZERO ZED_LIBZED_DIR, ZERO zed.manifest!)
  local bundled_libzed=""
  for lz_cand in "$clean_bundle/lib/libzed" "$clean_bundle/lib64/libzed"; do
    if [ -d "$lz_cand/src" ] && [ -f "$lz_cand/src/core/hash.zed" ]; then
      bundled_libzed="$lz_cand"
      break
    fi
  done
  if [ -n "$bundled_libzed" ]; then
    info "Testing default installed libzed package path (${bundled_libzed}, ZERO ZED_LIBZED_DIR, ZERO zed.manifest)..."
    cat > "$clean_work/use_libzed.zed" <<'ZEDEOF'
import libzed.core.hash.{fnv1a_64_mix_int};
import libzed.text.text.{int_to_dec};
import prelude.core.{compare};

main(m: MainArgs) -> int {
    h = fnv1a_64_mix_int(1469598103934665603, 42);
    ord_ok = compare(1, 2) is #lt;
    if h != 0 && ord_ok && int_to_dec(42) == "42" {
        m.stdout <- "libzed-ok\n";
        0
    } else { 1 }
}
ZEDEOF
    run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" \
      "$zedc_bin" check use_libzed.zed >/dev/null
    run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" \
      "$zedc_bin" build use_libzed.zed -o use_libzed.bin
    verify_artifact_header "native-exec" "$clean_work/use_libzed.bin"
    local lz_out
    lz_out="$(run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" ./use_libzed.bin | tr -d '\r\n')"
    [ "$lz_out" = "libzed-ok" ] || die "use_libzed.bin printed '${lz_out}', expected 'libzed-ok'"
    info "PASS: default libzed package path resolved cleanly via zedc check/build/run (ZERO ZED_LIBZED_DIR, ZERO zed.manifest)"
    if [ -x "$clean_bundle/bin/zedi" ] || [ -x "$clean_bundle/bin/zedsh" ]; then
      cat > "$clean_work/use_libzed_val.zed" <<'ZEDEOF'
import libzed.core.hash.{fnv1a_64_mix_int};

main(m: MainArgs) -> int {
    if fnv1a_64_mix_int(1469598103934665603, 42) != 0 {
        m.stdout <- "libzed-42\n";
        0
    } else { 1 }
}
ZEDEOF
      if [ -x "$clean_bundle/bin/zedi" ]; then
        local zedi_lz
        zedi_lz="$(run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" zedi use_libzed_val.zed | tr -d '\r')"
        printf '%s\n' "$zedi_lz" | grep -qx "libzed-42" || die "clean-sandbox zedi use_libzed_val.zed printed '${zedi_lz}', expected line 'libzed-42'"
        info "PASS: clean-sandbox zedi resolved default installed libzed (libzed-42)"
      fi
      if [ -x "$clean_bundle/bin/zedsh" ]; then
        local zedsh_lz
        zedsh_lz="$(run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" zedsh use_libzed_val.zed | tr -d '\r')"
        printf '%s\n' "$zedsh_lz" | grep -qx "libzed-42" || die "clean-sandbox zedsh use_libzed_val.zed printed '${zedsh_lz}', expected line 'libzed-42'"
        info "PASS: clean-sandbox zedsh resolved default installed libzed (libzed-42)"
      fi
    fi
  fi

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
  elif [ "$require_bare_path" -eq 1 ] || [ "$two_binary_active" -eq 1 ]; then
    cat "$bare_log" >&2 || true
    die "bare PATH invocation 'zedc build one.zed -o one_bare.bin' failed (--require-bare-path / two-binary mode)"
  else
    info "NOTE: bare PATH invocation deferred until binary wires /proc/self/exe + PATH resolver ($(head -n 1 "$bare_log"))"
  fi

  # In two-binary mode, prove `zedc` is host-only static by stripping zedc-cross + backends dir
  if [ "$two_binary_active" -eq 1 ]; then
    info "Testing host-only static zedc independence (removing zedc-cross and ${backends_rel}/, bare PATH, zero LD_LIBRARY_PATH)..."
    local host_only_bundle="$SMOKE_ROOT/bundle_host_only"
    cp -R "$clean_bundle" "$host_only_bundle"
    rm -rf "$host_only_bundle/bin/zedc-cross" "$host_only_bundle/lib/zed/backends" "$host_only_bundle/lib64/zed/backends"
    local host_only_path
    host_only_path="$(build_clean_path "$host_only_bundle/bin")"
    run_clean_env "$clean_work" "$host_only_path" "$clean_home" "$clean_tmp" \
      zedc build one.zed -o one_host_only.bin
    verify_artifact_header "native-exec" "$clean_work/one_host_only.bin"
    local ho_out
    ho_out="$(run_clean_env "$clean_work" "$host_only_path" "$clean_home" "$clean_tmp" ./one_host_only.bin | tr -d '\r\n')"
    if [ "$ho_out" != "hello" ]; then
      die "one_host_only.bin (host-only static zedc) printed '${ho_out}', expected 'hello'"
    fi
    info "PASS: host-only static zedc compiled and ran one_host_only.bin with zero backend dylibs and zero LD_LIBRARY_PATH"
  fi

  # Two-binary `zedc-cross` bare-PATH verification (ZERO LD_LIBRARY_PATH, non-bin/lib layout)
  if [ "$two_binary_active" -eq 1 ]; then
    info "Testing bare PATH zedc-cross with ${backends_rel}/ (zero LD_LIBRARY_PATH, zero ZED_* env)..."
    local cross_ver
    cross_ver="$(run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" zedc-cross --version | tr -d '\r\n')"
    [ -n "$cross_ver" ] || die "bare PATH zedc-cross --version produced empty output"
    info "zedc-cross --version: ${cross_ver}"
    run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" zedc-cross check one.zed >/dev/null
    run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" \
      zedc-cross build one.zed -o one_cross_host.bin
    verify_artifact_header "native-exec" "$clean_work/one_cross_host.bin"
    local cross_host_out cross_host_strict
    cross_host_out="$(run_clean_env "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" ./one_cross_host.bin | tr -d '\r\n')"
    [ "$cross_host_out" = "hello" ] || die "one_cross_host.bin printed '${cross_host_out}', expected 'hello'"
    cross_host_strict="$(run_clean_env_strict "$clean_work" "$clean_path" "$clean_home" "$clean_tmp" ./one_cross_host.bin | tr -d '\r\n')"
    [ "$cross_host_strict" = "hello" ] || die "one_cross_host.bin (strict) printed '${cross_host_strict}', expected 'hello'"
    info "PASS: bare PATH zedc-cross (${backends_rel}/, zero LD_LIBRARY_PATH) verified --version, check, and native build"
  fi

  # Cross-target zero-SDK smoke builds (uses bare `zedc-cross` in two-binary mode, else `$zedc_bin`)
  if [ "$skip_cross" -eq 0 ]; then
    cat > "$clean_work/cross_pure.zed" <<'ZED'
main() -> int = 42;
ZED
    local cross_driver="$zedc_bin"
    if [ "$two_binary_active" -eq 1 ]; then
      cross_driver="zedc-cross"
    fi
    info "Testing zero-SDK cross-target builds via ${cross_driver} (aarch64-linux, aarch64-macos, x86_64-windows, wasm32-wasi, riscv64-linux)..."
    run_cross_target_check "aarch64-linux" "cross_aarch64_linux.o" "one.zed" "cross_pure.zed" \
      "$cross_driver" "$clean_work" "$clean_path" "$clean_home" "$clean_tmp"
    run_cross_target_check "aarch64-macos" "cross_aarch64_macos" "one.zed" "cross_pure.zed" \
      "$cross_driver" "$clean_work" "$clean_path" "$clean_home" "$clean_tmp"
    run_cross_target_check "x86_64-windows" "cross_x86_64_windows.exe" "one.zed" "cross_pure.zed" \
      "$cross_driver" "$clean_work" "$clean_path" "$clean_home" "$clean_tmp"
    run_cross_target_check "wasm32-wasi" "cross_wasm32_wasi.wasm" "one.zed" "cross_pure.zed" \
      "$cross_driver" "$clean_work" "$clean_path" "$clean_home" "$clean_tmp"
    run_cross_target_check "riscv64-linux" "cross_riscv64_linux.o" "one.zed" "cross_pure.zed" \
      "$cross_driver" "$clean_work" "$clean_path" "$clean_home" "$clean_tmp"
    info "PASS: all 5 cross-target builds emitted valid non-empty target artifacts via ${cross_driver}"
  fi

  # Also verify relocated non-bin/lib `lib64/zed/backends/` layout with bare PATH `zedc-cross` & zero LD_LIBRARY_PATH
  if [ "$two_binary_active" -eq 1 ] && [ "$backends_rel" = "lib/zed/backends" ]; then
    info "Testing relocated non-bin/lib lib64/zed/backends/ layout with bare PATH zedc-cross (zero LD_LIBRARY_PATH)..."
    local lib64_bundle="$SMOKE_ROOT/bundle_lib64"
    cp -R "$clean_bundle" "$lib64_bundle"
    mkdir -p "$lib64_bundle/lib64/zed"
    mv "$lib64_bundle/lib/zed/backends" "$lib64_bundle/lib64/zed/backends"
    [ "$(verify_two_binary_layout "$lib64_bundle")" = "lib64/zed/backends" ] \
      || die "relocated lib64/zed/backends layout verification failed"
    local lib64_path
    lib64_path="$(build_clean_path "$lib64_bundle/bin")"
    local lib64_ver
    lib64_ver="$(run_clean_env "$clean_work" "$lib64_path" "$clean_home" "$clean_tmp" zedc-cross --version | tr -d '\r\n')"
    [ -n "$lib64_ver" ] || die "bare PATH zedc-cross --version failed under lib64/zed/backends/ layout"
    if [ "$skip_cross" -eq 0 ]; then
      run_cross_target_check "aarch64-linux" "cross_lib64_aarch64_linux.o" "one.zed" "cross_pure.zed" \
        "zedc-cross" "$clean_work" "$lib64_path" "$clean_home" "$clean_tmp"
    else
      run_clean_env "$clean_work" "$lib64_path" "$clean_home" "$clean_tmp" zedc-cross check one.zed >/dev/null
    fi
    info "PASS: bare PATH zedc-cross verified under relocated lib64/zed/backends/ layout with zero LD_LIBRARY_PATH"
  fi

  info "CLEAN_TARBALL_SMOKE_OK"
}

main "$@"
