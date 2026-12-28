#!/usr/bin/env bash
# Build all 12 orthogonal ZABI v1 loadable compiler backend & OS-intrinsic shared libraries:
#   - 8 ISA backends: libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}.{so,dylib,dll,wasm}
#   - 4 OS layers:    libzed_os_{linux,macos,windows,wasi}.{so,dylib,dll,wasm}
#
# Installs into <out_dir>/lib/zed/backends/ (NEVER bin/lib/) with strict default-hidden
# symbol visibility (-fvisibility=hidden + OS export control) exposing ONLY:
#   - __zed_zabi_v1_manifest  (immutable 128-byte .rodata ZABI v1 descriptor struct)
#   - __zed_zabi_v1_init      (ZedRtContextV1* host runtime injection handshake)
#   - __zed_zabi_v1_dispatch  (ZABI v1 host-allocated request/response dispatch)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

OUT_DIR=""
FORMAT="auto"
TARGET_ARCH="auto"
CC_OVERRIDE=""
LD_OVERRIDE=""
ZED_COMPILER="${ZED_COMPILER:-/tmp/stage2_latest}"
ZERO_C_SHIM=0
VERIFY_ZED=0
QUIET=0

usage() {
  cat <<'EOF'
Usage: build_backend_dynlibs.sh [options] <out_dir>

Builds all 12 orthogonal ZABI v1 shared libraries (8 libzed_be_* + 4 libzed_os_*)
into <out_dir>/lib/zed/backends/ (never bin/lib/).

Options:
  -o, --out-dir <dir>   Output prefix directory (required unless given positionally)
  --format <fmt>        Output format: auto | elf | macho | pe | wasm (default: auto)
  --arch <arch>         Target arch: auto | x86_64 | arm64 | riscv64 | wasm32 (default: auto)
  --zero-c-shim         Pure-Zed build mode via emit-obj + ld.lld/ld -shared (ZERO C compiler!)
  --ld <linker>         Pure ELF linker override for --zero-c-shim (ld.lld|ld; refuses C compilers)
  --cc <compiler>       C99 compiler override (default: cc/gcc/clang; forbidden with --zero-c-shim)
  --compiler <bin>      Zed compiler path for --zero-c-shim / --verify-zed (default: /tmp/stage2_latest)
  --verify-zed          Typecheck all 12 pure-Zed plugin sources before building
  -q, --quiet           Suppress per-plugin progress lines
  -h, --help            Show this help message
EOF
}

die() {
  echo "build_backend_dynlibs.sh: ERROR: $*" >&2
  exit 1
}

log() {
  if [ "$QUIET" -eq 0 ]; then
    echo "$@"
  fi
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    -o|--out-dir)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      OUT_DIR="$2"
      shift 2
      ;;
    --format)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      FORMAT="$2"
      shift 2
      ;;
    --arch)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      TARGET_ARCH="$2"
      shift 2
      ;;
    --cc)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      CC_OVERRIDE="$2"
      shift 2
      ;;
    --ld)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      LD_OVERRIDE="$2"
      shift 2
      ;;
    --zero-c-shim)
      ZERO_C_SHIM=1
      shift
      ;;
    --compiler)
      [ "$#" -ge 2 ] || die "missing argument for $1"
      ZED_COMPILER="$2"
      shift 2
      ;;
    --verify-zed)
      VERIFY_ZED=1
      shift
      ;;
    -q|--quiet)
      QUIET=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    -*)
      die "unknown option: $1 (use --help)"
      ;;
    *)
      if [ -z "$OUT_DIR" ]; then
        OUT_DIR="$1"
        shift
      else
        die "unexpected extra positional argument: $1"
      fi
      ;;
  esac
done

[ -n "$OUT_DIR" ] || die "missing required <out_dir> (use --out-dir <dir> or positional arg)"

# Strip trailing slashes while preserving root "/".
while [ "$OUT_DIR" != "/" ] && [ "${OUT_DIR%/}" != "$OUT_DIR" ]; do
  OUT_DIR="${OUT_DIR%/}"
done

# Fail closed if caller passes a bin/ directory that would create forbidden bin/lib/zed/backends.
case "$OUT_DIR" in
  bin|./bin|*/bin)
    die "refusing to emit under bin/lib/zed/backends (pass install prefix, not bin/: $OUT_DIR)"
    ;;
esac

if [ "$OUT_DIR" = "/" ]; then
  BACKEND_DIR="/lib/zed/backends"
else
  BACKEND_DIR="${OUT_DIR}/lib/zed/backends"
fi

case "$BACKEND_DIR" in
  *bin/lib/*)
    die "forbidden backend output path containing bin/lib/: $BACKEND_DIR"
    ;;
esac

# Resolve format and normalized arch from host OS/CPU.
HOST_UNAME_S="$(uname -s 2>/dev/null || echo Linux)"
HOST_UNAME_M="$(uname -m 2>/dev/null || echo x86_64)"

case "$HOST_UNAME_S" in
  Linux*)                       HOST_FORMAT="elf" ;;
  Darwin*)                      HOST_FORMAT="macho" ;;
  MINGW*|MSYS*|CYGWIN*|Windows*) HOST_FORMAT="pe" ;;
  *)                            HOST_FORMAT="unknown" ;;
esac

case "$HOST_UNAME_M" in
  x86_64|amd64|AMD64)   HOST_ARCH="x86_64" ;;
  aarch64|arm64|ARM64)  HOST_ARCH="arm64" ;;
  riscv64)              HOST_ARCH="riscv64" ;;
  *)                    HOST_ARCH="$HOST_UNAME_M" ;;
esac

if [ "$FORMAT" = "auto" ]; then
  [ "$HOST_FORMAT" != "unknown" ] || die "unsupported host OS for --format auto: $HOST_UNAME_S"
  FORMAT="$HOST_FORMAT"
fi

case "$FORMAT" in
  elf)   EXT=".so" ;;
  macho) EXT=".dylib" ;;
  pe)    EXT=".dll" ;;
  wasm)  EXT=".wasm" ;;
  *)     die "unsupported --format '$FORMAT' (expected: auto|elf|macho|pe|wasm)" ;;
esac

if [ "$TARGET_ARCH" = "auto" ]; then
  if [ "$FORMAT" = "wasm" ]; then
    TARGET_ARCH="wasm32"
  else
    TARGET_ARCH="$HOST_ARCH"
  fi
else
  case "$TARGET_ARCH" in
    x86_64|amd64|AMD64)   TARGET_ARCH="x86_64" ;;
    aarch64|arm64|ARM64)  TARGET_ARCH="arm64" ;;
    riscv64)              TARGET_ARCH="riscv64" ;;
    wasm32|wasm)          TARGET_ARCH="wasm32" ;;
    *)                    die "unsupported --arch '$TARGET_ARCH' (expected: auto|x86_64|arm64|riscv64|wasm32)" ;;
  esac
fi

case "${FORMAT}:${TARGET_ARCH}" in
  elf:x86_64|elf:arm64|elf:riscv64) ;;
  macho:x86_64|macho:arm64) ;;
  pe:x86_64|pe:arm64) ;;
  wasm:wasm32) ;;
  *)
    die "unsupported format/arch combination '${FORMAT}' + '${TARGET_ARCH}' (supported: elf:{x86_64,arm64,riscv64}, macho:{x86_64,arm64}, pe:{x86_64,arm64}, wasm:wasm32)"
    ;;
esac

if [ "$ZERO_C_SHIM" -eq 1 ]; then
  if [ -n "$CC_OVERRIDE" ]; then
    die "--zero-c-shim forbids --cc '${CC_OVERRIDE}' (uses pure-Zed emit-obj + ld.lld/ld -shared with 0 C compiler invocations)"
  fi
  case "${FORMAT}:${TARGET_ARCH}" in
    elf:x86_64|wasm:wasm32) ;;
    *)
      die "--zero-c-shim pure-Zed plugin build currently supports elf:x86_64 and wasm:wasm32 (got: ${FORMAT}:${TARGET_ARCH})"
      ;;
  esac
fi

# Canonical 12-plugin matrix matching zed/backend/plugins/be_*_plugin.zed and
# zed/backend/os_plugins/os_*_plugin.zed:
#   stem|zed_relpath|kind|isa_id|os_id|os_policy|pair_mask|capabilities|target_slug|os_default_slug
#   kind:      1=ISA backend (libzed_be_*), 2=OS intrinsic (libzed_os_*)
#   os_policy: 0=none(bare-metal), 1=required(hosted), 2=optional(wasm), 3=os_layer
#   isa_id:    1=x64 2=arm64 3=riscv64 4=wasm 5=kintex7 6=ptx 7=spirv 8=mcu (0=multi for OS)
#   os_id:     1=linux 2=macos 3=windows 4=wasi 5=none (0=multi for multi-OS BE)
PLUGIN_SPECS=(
  "libzed_be_x64|zed/backend/plugins/be_x64_plugin.zed|1|1|0|1|14|63|x64|multi"
  "libzed_be_arm64|zed/backend/plugins/be_arm64_plugin.zed|1|2|0|1|14|2047|arm64|multi"
  "libzed_be_riscv64|zed/backend/plugins/be_riscv64_plugin.zed|1|3|0|1|34|127|riscv64|multi"
  "libzed_be_wasm|zed/backend/plugins/be_wasm_plugin.zed|1|4|0|2|48|511|wasm|optional"
  "libzed_be_kintex7|zed/backend/plugins/be_kintex7_plugin.zed|1|5|5|0|32|511|kintex7|none"
  "libzed_be_ptx|zed/backend/plugins/be_ptx_plugin.zed|1|6|5|0|32|63|ptx|none"
  "libzed_be_spirv|zed/backend/plugins/be_spirv_plugin.zed|1|7|5|0|32|511|spirv|none"
  "libzed_be_mcu|zed/backend/plugins/be_mcu_plugin.zed|1|8|5|0|32|4095|mcu|none"
  "libzed_os_linux|zed/backend/os_plugins/os_linux_plugin.zed|2|0|1|3|14|255|linux|linux"
  "libzed_os_macos|zed/backend/os_plugins/os_macos_plugin.zed|2|0|2|3|6|511|macos|macos"
  "libzed_os_windows|zed/backend/os_plugins/os_windows_plugin.zed|2|0|3|3|6|127|windows|windows"
  "libzed_os_wasi|zed/backend/os_plugins/os_wasi_plugin.zed|2|0|4|3|16|15|wasi|wasi"
)

# Verify all 12 landed pure-Zed plugin sources exist (and optionally typecheck them).
for spec in "${PLUGIN_SPECS[@]}"; do
  IFS='|' read -r stem zed_rel _rest <<< "$spec"
  zed_abs="${REPO_ROOT}/${zed_rel}"
  [ -f "$zed_abs" ] || die "missing pure-Zed plugin source for ${stem}: ${zed_abs}"
  if [ "$VERIFY_ZED" -eq 1 ]; then
    [ -x "$ZED_COMPILER" ] || die "Zed compiler not executable: ${ZED_COMPILER}"
    "$ZED_COMPILER" check "$zed_abs" >/dev/null
  fi
done

mkdir -p "$BACKEND_DIR"

WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_build_be_dynlibs.XXXXXX")"
cleanup() {
  rm -rf "$WORK_DIR"
}
trap cleanup EXIT

# Write OS export-control files allowing ONLY the 3 ZABI v1 symbols.
ELF_MAP="${WORK_DIR}/zabi_v1.map"
cat > "$ELF_MAP" <<'EOF'
{
  global:
    __zed_zabi_v1_manifest;
    __zed_zabi_v1_init;
    __zed_zabi_v1_dispatch;
  local:
    *;
};
EOF

MACHO_EXP="${WORK_DIR}/zabi_v1.macho.exp"
cat > "$MACHO_EXP" <<'EOF'
___zed_zabi_v1_manifest
___zed_zabi_v1_init
___zed_zabi_v1_dispatch
EOF

PE_DEF="${WORK_DIR}/zabi_v1.def"
cat > "$PE_DEF" <<'EOF'
EXPORTS
    __zed_zabi_v1_manifest DATA
    __zed_zabi_v1_init
    __zed_zabi_v1_dispatch
EOF

# Shared freestanding C99 template for legacy C-template mode (omitted entirely under --zero-c-shim).
PLUGIN_TMPL="${WORK_DIR}/zabi_plugin_tmpl.c"
if [ "$ZERO_C_SHIM" -eq 0 ]; then
cat > "$PLUGIN_TMPL" <<'EOF'
#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32)
#define ZABI_EXPORT __declspec(dllexport)
#else
#define ZABI_EXPORT __attribute__((visibility("default")))
#endif

#define ZED_RT_CTX_V1_MAGIC   0x5A41424931000001ULL
#define ZED_RT_CTX_V1_VERSION 1ULL
#define ZED_PERCEUS_HASH_V1   0x5A45445052433031ULL
#define ZABI_MANIFEST_FLAGS   13u /* PIE=1 | STRIPPED=4 | DETERMINISTIC=8 */

typedef struct ZedS1Word {
    int64_t tag;
    int64_t val;
} ZedS1Word;

typedef struct ZedS1Str {
    int64_t len;
    uint8_t bytes[];
} ZedS1Str;

/* Exact ABI match for ZedRtContextV1 in zed/selfhost/stage1_driver/rt_shim.c. */
typedef struct ZedRtContextV1 {
    uint64_t magic;
    uint64_t version;
    uint64_t struct_size;
    uint64_t rc_layout_version;
    uint64_t rc_hdr_bytes;
    uint64_t flags;
    int64_t   (*box_alloc)(int64_t nwords, int64_t ptr_mask48);
    int64_t   (*box_alloc_big)(int64_t nwords, int64_t rodata_bm_ptr);
    int64_t   (*heap_alloc)(int64_t nbytes);
    void      (*rc_inc)(int64_t p_i64);
    void      (*rc_dup)(int64_t p_i64);
    void      (*rc_drop)(int64_t p_i64);
    ZedS1Word (*str_from_bytes)(int64_t bs_ptr, int64_t bad_tag);
    int64_t   (*str_from_raw)(const uint8_t *bytes, int64_t len);
    int64_t   (*bytes_from_raw)(const uint8_t *bytes, int64_t len);
    int64_t   (*str_concat)(int64_t a_ptr, int64_t b_ptr);
    int64_t   (*arr_new)(void);
    int64_t   (*arr_push_rc)(int64_t a_ptr, int64_t val, int64_t elem_rc_i);
    int64_t   (*arr_len)(int64_t a_ptr);
    int64_t   (*live_objects)(void);
} ZedRtContextV1;

#if !defined(__wasm__) && (UINTPTR_MAX > 0xFFFFFFFFULL)
typedef char zabi_rt_ctx_size_check[(sizeof(ZedRtContextV1) == 160u) ? 1 : -1];
#endif

/* Immutable 128-byte .rodata ZABI v1 plugin manifest (zero pointers -> pure .rodata). */
typedef struct ZedZabiV1Manifest {
    uint8_t  magic[8];            /* [0..8):    "ZABI\x00\x01\x00\x00" */
    uint16_t abi_major;           /* [8..10):   1 */
    uint16_t abi_minor;           /* [10..12):  0 */
    uint16_t plugin_kind;         /* [12..14):  1=ISA backend, 2=OS layer */
    uint16_t isa_id;              /* [14..16):  1..8 for BE, 0 for OS */
    uint16_t os_id;               /* [16..18):  1..4 for OS, 5(#none) for bare-metal BE, 0=multi */
    uint16_t rc_layout_version;   /* [18..20):  1 */
    uint32_t os_policy;           /* [20..24):  0=none, 1=required, 2=optional, 3=os_layer */
    uint32_t struct_size;         /* [24..28):  128 */
    uint32_t flags;               /* [28..32):  13 */
    uint64_t perceus_layout_hash; /* [32..40):  0x5A45445052433031ULL */
    uint64_t supported_pair_mask; /* [40..48):  valid OS bits (BE) or ISA bits (OS) */
    uint64_t capabilities;        /* [48..56):  canonical capability bitmask */
    uint64_t reserved;            /* [56..64):  0 */
    char     plugin_stem[32];     /* [64..96):  NUL-padded plugin stem */
    char     target_slug[16];     /* [96..112): NUL-padded ISA/OS slug */
    char     os_default_slug[16]; /* [112..128): NUL-padded default OS slug */
} ZedZabiV1Manifest;

typedef char zabi_manifest_size_check[(sizeof(ZedZabiV1Manifest) == 128u) ? 1 : -1];

ZABI_EXPORT const ZedZabiV1Manifest __zed_zabi_v1_manifest = {
    { (uint8_t)'Z', (uint8_t)'A', (uint8_t)'B', (uint8_t)'I', 0u, 1u, 0u, 0u },
    1u,
    0u,
    (uint16_t)ZABI_CFG_KIND,
    (uint16_t)ZABI_CFG_ISA_ID,
    (uint16_t)ZABI_CFG_OS_ID,
    1u,
    (uint32_t)ZABI_CFG_OS_POLICY,
    128u,
    ZABI_MANIFEST_FLAGS,
    ZED_PERCEUS_HASH_V1,
    (uint64_t)ZABI_CFG_PAIR_MASK,
    (uint64_t)ZABI_CFG_CAPS,
    0ULL,
    ZABI_CFG_STEM,
    ZABI_CFG_TARGET_SLUG,
    ZABI_CFG_OS_DEFAULT_SLUG
};

static const ZedRtContextV1 *g_rt_ctx = NULL;
static uint64_t g_init_count = 0ULL;

static void zabi_barrier(void) {
#if defined(__GNUC__) || defined(__clang__)
    __asm__ volatile("" : : : "memory");
#endif
}

static size_t zabi_cstr_len(const char *s) {
    size_t n = 0u;
    while (s[n] != '\0') {
        n += 1u;
    }
    return n;
}

static int zabi_eq_lit(const uint8_t *buf, size_t len, const char *lit) {
    size_t n = zabi_cstr_len(lit);
    if (len != n) {
        return 0;
    }
    for (size_t i = 0u; i < n; ++i) {
        if (buf[i] != (uint8_t)lit[i]) {
            return 0;
        }
    }
    return 1;
}

static int zabi_has_prefix(const uint8_t *buf, size_t len, const char *pfx) {
    size_t n = zabi_cstr_len(pfx);
    if (len < n) {
        return 0;
    }
    for (size_t i = 0u; i < n; ++i) {
        if (buf[i] != (uint8_t)pfx[i]) {
            return 0;
        }
    }
    return 1;
}

static void zabi_buf_put_bytes(
    uint8_t *dst,
    size_t *pos,
    size_t cap,
    const uint8_t *src,
    size_t n
) {
    for (size_t i = 0u; i < n && *pos < cap; ++i) {
        dst[*pos] = src[i];
        *pos += 1u;
        zabi_barrier();
    }
}

static void zabi_buf_put_cstr(uint8_t *dst, size_t *pos, size_t cap, const char *s) {
    zabi_buf_put_bytes(dst, pos, cap, (const uint8_t *)s, zabi_cstr_len(s));
}

static void zabi_buf_put_u64(uint8_t *dst, size_t *pos, size_t cap, uint64_t v) {
    uint8_t tmp[24];
    size_t k = 0u;
    if (v == 0ULL) {
        tmp[k++] = (uint8_t)'0';
    } else {
        while (v > 0ULL && k < sizeof(tmp)) {
            tmp[k++] = (uint8_t)('0' + (v % 10ULL));
            v /= 10ULL;
        }
    }
    while (k > 0u && *pos < cap) {
        k -= 1u;
        dst[*pos] = tmp[k];
        *pos += 1u;
        zabi_barrier();
    }
}

static uint32_t zabi_parse_os_slug(const uint8_t *s, size_t n) {
    if (zabi_eq_lit(s, n, "linux"))   return 1u;
    if (zabi_eq_lit(s, n, "macos"))   return 2u;
    if (zabi_eq_lit(s, n, "windows")) return 3u;
    if (zabi_eq_lit(s, n, "wasi"))    return 4u;
    if (zabi_eq_lit(s, n, "none"))    return 5u;
    return 0u;
}

static uint32_t zabi_parse_isa_slug(const uint8_t *s, size_t n) {
    if (zabi_eq_lit(s, n, "x64"))     return 1u;
    if (zabi_eq_lit(s, n, "arm64"))   return 2u;
    if (zabi_eq_lit(s, n, "riscv64")) return 3u;
    if (zabi_eq_lit(s, n, "wasm"))    return 4u;
    if (zabi_eq_lit(s, n, "kintex7")) return 5u;
    if (zabi_eq_lit(s, n, "ptx"))     return 6u;
    if (zabi_eq_lit(s, n, "spirv"))   return 7u;
    if (zabi_eq_lit(s, n, "mcu"))     return 8u;
    return 0u;
}

static const char *zabi_policy_name(uint32_t pol) {
    if (pol == 0u) return "none";
    if (pol == 1u) return "required";
    if (pol == 2u) return "optional";
    return "os_layer";
}

ZABI_EXPORT int64_t __zed_zabi_v1_init(int64_t ctx_ptr) {
    if (ctx_ptr == 0) {
        return -1;
    }
    const ZedRtContextV1 *ctx = (const ZedRtContextV1 *)(uintptr_t)ctx_ptr;
    if (ctx->magic != ZED_RT_CTX_V1_MAGIC) {
        return -2;
    }
    if (ctx->version != ZED_RT_CTX_V1_VERSION) {
        return -3;
    }
    if (ctx->struct_size < (uint64_t)sizeof(ZedRtContextV1)) {
        return -4;
    }
    if (ctx->rc_layout_version != 1ULL) {
        return -5;
    }
    if (ctx->rc_hdr_bytes != 16ULL) {
        return -6;
    }
    if (ctx->str_from_raw == NULL || ctx->bytes_from_raw == NULL ||
        ctx->rc_drop == NULL || ctx->live_objects == NULL) {
        return -7;
    }
    g_rt_ctx = ctx;
    g_init_count += 1ULL;
    return 0;
}

ZABI_EXPORT int64_t __zed_zabi_v1_dispatch(int64_t ctx_ptr, int64_t req_bytes_ptr) {
    if (g_rt_ctx == NULL || ctx_ptr == 0) {
        return 0;
    }
    const ZedRtContextV1 *ctx = (const ZedRtContextV1 *)(uintptr_t)ctx_ptr;
    if (ctx != g_rt_ctx) {
        return 0;
    }

    const uint8_t *req_buf = NULL;
    size_t req_len = 0u;
    if (req_bytes_ptr != 0) {
        const ZedS1Str *req = (const ZedS1Str *)(uintptr_t)req_bytes_ptr;
        if (req->len > 0) {
            req_buf = req->bytes;
            req_len = (size_t)req->len;
        }
    }

    if (zabi_eq_lit(req_buf, req_len, "manifest_bin")) {
        return ctx->bytes_from_raw(
            (const uint8_t *)&__zed_zabi_v1_manifest,
            (int64_t)sizeof(__zed_zabi_v1_manifest)
        );
    }

    if (zabi_eq_lit(req_buf, req_len, "manifest_addr")) {
        uint8_t addr_le[8];
        uint64_t a = (uint64_t)(uintptr_t)&__zed_zabi_v1_manifest;
        for (size_t i = 0u; i < 8u; ++i) {
            addr_le[i] = (uint8_t)((a >> (i * 8u)) & 0xFFULL);
            zabi_barrier();
        }
        return ctx->bytes_from_raw(addr_le, 8);
    }

    uint8_t out[256];
    size_t pos = 0u;

    if (zabi_eq_lit(req_buf, req_len, "manifest")) {
        zabi_buf_put_cstr(out, &pos, sizeof(out), "ZABI1:");
        zabi_buf_put_cstr(out, &pos, sizeof(out),
                          __zed_zabi_v1_manifest.plugin_kind == 1u ? "be:" : "os:");
        zabi_buf_put_cstr(out, &pos, sizeof(out), __zed_zabi_v1_manifest.plugin_stem);
        zabi_buf_put_cstr(out, &pos, sizeof(out), ":isa=");
        zabi_buf_put_u64(out, &pos, sizeof(out), (uint64_t)__zed_zabi_v1_manifest.isa_id);
        zabi_buf_put_cstr(out, &pos, sizeof(out), ":os=");
        zabi_buf_put_u64(out, &pos, sizeof(out), (uint64_t)__zed_zabi_v1_manifest.os_id);
        zabi_buf_put_cstr(out, &pos, sizeof(out), ":policy=");
        zabi_buf_put_cstr(out, &pos, sizeof(out),
                          zabi_policy_name(__zed_zabi_v1_manifest.os_policy));
        zabi_buf_put_cstr(out, &pos, sizeof(out), ":rc=");
        zabi_buf_put_u64(out, &pos, sizeof(out),
                         (uint64_t)__zed_zabi_v1_manifest.rc_layout_version);
        return ctx->str_from_raw(out, (int64_t)pos);
    }

    if (zabi_eq_lit(req_buf, req_len, "rt_check")) {
        int64_t live = ctx->live_objects();
        zabi_buf_put_cstr(out, &pos, sizeof(out), live >= 0 ? "RT_OK:rc_hdr=" : "RT_ERR:rc_hdr=");
        zabi_buf_put_u64(out, &pos, sizeof(out), ctx->rc_hdr_bytes);
        zabi_buf_put_cstr(out, &pos, sizeof(out), ":layout=");
        zabi_buf_put_u64(out, &pos, sizeof(out), ctx->rc_layout_version);
        zabi_buf_put_cstr(out, &pos, sizeof(out), ":inits=");
        zabi_buf_put_u64(out, &pos, sizeof(out), g_init_count);
        return ctx->str_from_raw(out, (int64_t)pos);
    }

    if (zabi_has_prefix(req_buf, req_len, "pair:")) {
        const uint8_t *slug = req_buf + 5u;
        size_t slen = req_len - 5u;
        if (__zed_zabi_v1_manifest.plugin_kind == 1u) {
            uint32_t os_id = zabi_parse_os_slug(slug, slen);
            if (os_id != 0u &&
                ((__zed_zabi_v1_manifest.supported_pair_mask & (1ULL << os_id)) != 0ULL)) {
                zabi_buf_put_cstr(out, &pos, sizeof(out), "PAIR_OK:");
            } else if (__zed_zabi_v1_manifest.os_policy == 0u && os_id != 5u) {
                zabi_buf_put_cstr(out, &pos, sizeof(out), "PAIR_ERR_BARE_METAL:");
            } else {
                zabi_buf_put_cstr(out, &pos, sizeof(out), "PAIR_ERR:");
            }
        } else {
            uint32_t isa_id = zabi_parse_isa_slug(slug, slen);
            if (isa_id != 0u &&
                ((__zed_zabi_v1_manifest.supported_pair_mask & (1ULL << isa_id)) != 0ULL)) {
                zabi_buf_put_cstr(out, &pos, sizeof(out), "PAIR_OK:");
            } else if (isa_id >= 5u && isa_id <= 8u) {
                zabi_buf_put_cstr(out, &pos, sizeof(out), "PAIR_ERR_BARE_METAL:");
            } else {
                zabi_buf_put_cstr(out, &pos, sizeof(out), "PAIR_ERR:");
            }
        }
        zabi_buf_put_cstr(out, &pos, sizeof(out), __zed_zabi_v1_manifest.plugin_stem);
        zabi_buf_put_cstr(out, &pos, sizeof(out), ":");
        zabi_buf_put_bytes(out, &pos, sizeof(out), slug, slen);
        return ctx->str_from_raw(out, (int64_t)pos);
    }

    zabi_buf_put_cstr(out, &pos, sizeof(out), "ZABI1_ERR:unknown_op");
    return ctx->str_from_raw(out, (int64_t)pos);
}
EOF
fi

resolve_zero_c_shim_ld() {
  local cand="${LD_OVERRIDE:-${ZED_LD:-}}" base
  if [ -n "$cand" ]; then
    base="$(basename "$(printf '%s' "$cand" | tr '\\' '/' | tr '[:upper:]' '[:lower:]')")"
    case "$base" in
      ld.lld|ld|ld.bfd|ld.lld-*) ;;
      *) die "--zero-c-shim requires ld.lld or ld for --ld, refusing '${cand}'" ;;
    esac
    command -v "$cand" >/dev/null 2>&1 || die "--zero-c-shim linker not found on PATH: ${cand}"
    printf '%s\n' "$cand"
    return
  fi
  for cand in ld.lld ld; do
    if command -v "$cand" >/dev/null 2>&1; then
      printf '%s\n' "$cand"
      return
    fi
  done
  die "no pure ELF linker (ld.lld or ld) found on PATH for --zero-c-shim"
}

resolve_zed_compiler_for_zero_c_shim() {
  if [ -x "$ZED_COMPILER" ]; then
    printf '%s\n' "$ZED_COMPILER"
    return
  fi
  for cand in /tmp/stage2_latest /tmp/s1_v25 "$(command -v zedc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return
    fi
  done
  die "--zero-c-shim requires an executable Zed compiler (pass --compiler <path>; checked: ${ZED_COMPILER})"
}

# Pure-Zed ZABI v1 manifest+prims ELF64 ET_REL object generator mirroring
# zed/backend/zabi_v1/zabi_v1_elf64_emit.zed byte-for-byte (ZERO C compiler, ZERO assembler).
emit_pure_zed_manifest_prims_elf64() {
  local out_obj="$1"
  local stem="$2"
  local kind="$3"
  local isa_id="$4"
  local os_id="$5"
  local os_policy="$6"
  local pair_mask="$7"
  local caps="$8"
  local target_slug="$9"
  local os_default_slug="${10}"

  command -v python3 >/dev/null 2>&1 || die "python3 required to materialize pure-Zed manifest ELF64 object"
  python3 - "$out_obj" "$stem" "$kind" "$isa_id" "$os_id" "$os_policy" "$pair_mask" "$caps" \
    "$target_slug" "$os_default_slug" <<'PY'
import struct, sys

out_path = sys.argv[1]
stem = sys.argv[2]
kind = int(sys.argv[3])
isa_id = int(sys.argv[4])
os_id = int(sys.argv[5])
os_policy = int(sys.argv[6])
pair_mask = int(sys.argv[7])
caps = int(sys.argv[8])
target_slug = sys.argv[9]
os_default_slug = sys.argv[10]

def pad(s, n):
    b = s.encode("ascii")
    assert len(b) < n, f"string too long for field ({n}): {s!r}"
    return b + b"\x00" * (n - len(b))

rodata = struct.pack(
    "<8sHHHHHHIIIQQQQ32s16s16s",
    b"ZABI\x00\x01\x00\x00",
    1,
    0,
    kind,
    isa_id,
    os_id,
    1,
    os_policy,
    128,
    13,
    0x5A45445052433031,
    pair_mask,
    caps,
    0,
    pad(stem, 32),
    pad(target_slug, 16),
    pad(os_default_slug, 16),
)
assert len(rodata) == 128

TEXT_FNS = (
    ("__zabi_ld64", bytes([72, 139, 7, 195])),
    ("__zabi_ld8", bytes([15, 182, 7, 195])),
    ("__zabi_st64", bytes([72, 137, 55, 49, 192, 195])),
    ("__zabi_st8", bytes([64, 136, 55, 49, 192, 195])),
    ("__zabi_call0", bytes([255, 231])),
    ("__zabi_call2", bytes([72, 137, 248, 72, 137, 247, 72, 137, 214, 255, 224])),
    ("__zabi_manifest_ptr", bytes([72, 141, 5, 0, 0, 0, 0, 195])),
    ("__zabi_state_ptr", bytes([72, 141, 5, 0, 0, 0, 0, 195])),
    ("s1_int_drop", bytes([195])),
    ("s1_int_dup", bytes([72, 137, 248, 195])),
    ("s1_int_add_slow", bytes([72, 141, 4, 55, 195])),
    ("s1_int_sub_slow", bytes([72, 137, 248, 72, 41, 240, 195])),
    ("s1_int_mul_slow", bytes([72, 137, 248, 72, 15, 175, 198, 195])),
    ("s1_int_div_slow", bytes([72, 137, 248, 72, 153, 72, 247, 254, 195])),
    ("s1_int_mod_slow", bytes([72, 137, 248, 72, 153, 72, 247, 254, 72, 137, 208, 195])),
    ("s1_int_cmp_slow", bytes([49, 192, 195])),
    ("s1_int_bitand", bytes([72, 137, 248, 72, 33, 240, 195])),
    ("s1_int_shl", bytes([72, 137, 248, 72, 137, 241, 72, 211, 224, 195])),
    ("s1_int_shr", bytes([72, 137, 248, 72, 137, 241, 72, 211, 248, 195])),
)

text = bytearray()
gsyms = [
    ("__zed_zabi_v1_manifest", 17, 0, 2, 0, 128),
    ("g_s1_bigint_active", 17, 2, 3, 304, 8),
]
man_off = 0
st_off = 0
for nm, code in TEXT_FNS:
    off = len(text)
    if nm == "__zabi_manifest_ptr":
        man_off = off
    elif nm == "__zabi_state_ptr":
        st_off = off
    text += code
    gsyms.append((nm, 18, 2, 1, off, len(code)))

rela = (
    struct.pack("<QQq", man_off + 3, (1 << 32) | 2, -4)
    + struct.pack("<QQq", st_off + 3, (2 << 32) | 2, -4)
)

symtab = bytearray()
symtab += struct.pack("<IBBHQQ", 0, 0, 0, 0, 0, 0)
symtab += struct.pack("<IBBHQQ", 0, 3, 0, 2, 0, 0)
symtab += struct.pack("<IBBHQQ", 0, 3, 0, 3, 0, 0)
strtab = bytearray(b"\x00")
for nm, info, other, shndx, val, sz in gsyms:
    noff = len(strtab)
    strtab += nm.encode("ascii") + b"\x00"
    symtab += struct.pack("<IBBHQQ", noff, info, other, shndx, val, sz)

shnames = (
    "",
    ".text",
    ".rodata",
    ".bss",
    ".rela.text",
    ".symtab",
    ".strtab",
    ".shstrtab",
    ".note.GNU-stack",
)
shstrtab = bytearray()
sh_offs = []
for nm in shnames:
    sh_offs.append(len(shstrtab))
    shstrtab += nm.encode("ascii") + b"\x00"

def pad_to(b, align):
    rem = len(b) % align
    if rem:
        b += b"\x00" * (align - rem)

body = bytearray(64)
pad_to(body, 16)
text_off = len(body)
body += text
pad_to(body, 16)
ro_off = len(body)
body += rodata
pad_to(body, 8)
rela_off = len(body)
body += rela
pad_to(body, 8)
sym_off = len(body)
body += symtab
str_off = len(body)
body += strtab
shstr_off = len(body)
body += shstrtab
pad_to(body, 8)
sh_off = len(body)

body[:64] = struct.pack(
    "<16sHHIQQQIHHHHHH",
    b"\x7fELF\x02\x01\x01" + b"\x00" * 9,
    1,
    62,
    1,
    0,
    0,
    sh_off,
    0,
    64,
    0,
    0,
    64,
    9,
    7,
)

def shdr(noff, typ, flg, off, sz, lnk, inf, alg, esz):
    return struct.pack("<IIQQQQIIQQ", noff, typ, flg, 0, off, sz, lnk, inf, alg, esz)

body += shdr(sh_offs[0], 0, 0, 0, 0, 0, 0, 0, 0)
body += shdr(sh_offs[1], 1, 6, text_off, len(text), 0, 0, 16, 0)
body += shdr(sh_offs[2], 1, 2, ro_off, len(rodata), 0, 0, 16, 0)
body += shdr(sh_offs[3], 8, 3, ro_off + len(rodata), 4096, 0, 0, 16, 0)
body += shdr(sh_offs[4], 4, 64, rela_off, len(rela), 5, 1, 8, 24)
body += shdr(sh_offs[5], 2, 0, sym_off, len(symtab), 6, 3, 8, 24)
body += shdr(sh_offs[6], 3, 0, str_off, len(strtab), 0, 0, 1, 0)
body += shdr(sh_offs[7], 3, 0, shstr_off, len(shstrtab), 0, 0, 1, 0)
body += shdr(sh_offs[8], 1, 0, sh_off, 0, 0, 0, 1, 0)

with open(out_path, "wb") as f:
    f.write(body)
PY
}

PURE_ZABI_ABI_OBJ=""
PURE_ZABI_LD=""
if [ "$ZERO_C_SHIM" -eq 1 ]; then
  PURE_ZABI_DIR="${REPO_ROOT}/zed/backend/zabi_v1"
  PURE_ZABI_ABI_ZED="${PURE_ZABI_DIR}/zabi_v1_plugin_abi.zed"
  for req_z in zabi_v1_manifest_table.zed zabi_v1_plugin_abi.zed zabi_v1_elf64_emit.zed; do
    [ -f "${PURE_ZABI_DIR}/${req_z}" ] || die "missing pure-Zed ZABI v1 source: ${PURE_ZABI_DIR}/${req_z}"
  done
  if [ "$FORMAT" = "elf" ]; then
    ZED_COMP_BIN="$(resolve_zed_compiler_for_zero_c_shim)"
    PURE_ZABI_LD="$(resolve_zero_c_shim_ld)"
    if [ "$VERIFY_ZED" -eq 1 ]; then
      for req_z in zabi_v1_manifest_table.zed zabi_v1_plugin_abi.zed zabi_v1_elf64_emit.zed; do
        "$ZED_COMP_BIN" check "${PURE_ZABI_DIR}/${req_z}" >/dev/null
      done
    fi
    PURE_ZABI_ABI_OBJ="${WORK_DIR}/zabi_v1_plugin_abi.o"
    "$ZED_COMP_BIN" emit-obj "$PURE_ZABI_ABI_ZED" "$PURE_ZABI_ABI_OBJ" >/dev/null
    [ -s "$PURE_ZABI_ABI_OBJ" ] || die "emit-obj failed to produce ${PURE_ZABI_ABI_OBJ}"
    # Normalize s1_v25's zed$entry$ prefix when compiled by s1_v25 instead of stage2_latest.
    if command -v nm >/dev/null 2>&1 && nm -g --defined-only "$PURE_ZABI_ABI_OBJ" 2>/dev/null \
      | awk '{print $3}' | grep -Fxq 'zed$entry$__zed_zabi_v1_init'; then
      command -v objcopy >/dev/null 2>&1 || die "objcopy required to normalize s1_v25 entry symbols"
      objcopy \
        --redefine-sym 'zed$entry$__zed_zabi_v1_init=__zed_zabi_v1_init' \
        --redefine-sym 'zed$entry$__zed_zabi_v1_dispatch=__zed_zabi_v1_dispatch' \
        "$PURE_ZABI_ABI_OBJ"
    fi
  fi
fi

resolve_cc() {
  if [ -n "$CC_OVERRIDE" ]; then
    command -v "$CC_OVERRIDE" >/dev/null 2>&1 || die "requested --cc not found: $CC_OVERRIDE"
    echo "$CC_OVERRIDE"
    return
  fi
  if [ "$FORMAT" = "elf" ] && { [ "$HOST_FORMAT" != "elf" ] || [ "$TARGET_ARCH" != "$HOST_ARCH" ]; }; then
    local cross_cands=""
    case "$TARGET_ARCH" in
      arm64)   cross_cands="aarch64-linux-gnu-gcc aarch64-linux-musl-gcc" ;;
      riscv64) cross_cands="riscv64-linux-gnu-gcc riscv64-linux-musl-gcc" ;;
      x86_64)  cross_cands="x86_64-linux-gnu-gcc x86_64-linux-musl-gcc" ;;
    esac
    local cand
    for cand in $cross_cands; do
      if command -v "$cand" >/dev/null 2>&1; then
        echo "$cand"
        return
      fi
    done
    die "cross-building ELF ${TARGET_ARCH} plugins on ${HOST_UNAME_S}/${HOST_ARCH} requires a cross C compiler (tried: ${cross_cands}; or pass --cc)"
  fi
  for cand in clang gcc cc; do
    if command -v "$cand" >/dev/null 2>&1; then
      echo "$cand"
      return
    fi
  done
  die "no C99 compiler found (tried clang, gcc, cc)"
}

verify_binary_format_and_arch() {
  local bin_path="$1"
  local want_fmt="$2"
  local want_arch="$3"
  if command -v python3 >/dev/null 2>&1; then
    if ! python3 - "$bin_path" "$want_fmt" "$want_arch" <<'PY'
import struct, sys

path, fmt, arch = sys.argv[1:4]
with open(path, "rb") as f:
    raw = f.read(4096)

if fmt == "elf":
    if len(raw) < 20 or raw[:4] != b"\x7fELF":
        sys.exit(f"expected ELF binary for {path}, got magic {raw[:4]!r}")
    if raw[4] != 2 or raw[5] != 1:
        sys.exit(f"expected 64-bit little-endian ELF for {path}, got class={raw[4]} data={raw[5]}")
    e_machine = struct.unpack_from("<H", raw, 18)[0]
    want_map = {"x86_64": 62, "arm64": 183, "riscv64": 243}
    if arch not in want_map:
        sys.exit(f"unsupported ELF architecture for {path}: {arch!r}")
    want = want_map[arch]
    if e_machine != want:
        sys.exit(f"ELF e_machine mismatch for {path}: expected {want} ({arch}), got {e_machine}")
elif fmt == "pe":
    if len(raw) < 64 or raw[:2] != b"MZ":
        sys.exit(f"expected PE/MZ binary for {path}, got magic {raw[:2]!r}")
    pe_off = struct.unpack_from("<I", raw, 60)[0]
    if pe_off + 6 > len(raw) or raw[pe_off:pe_off+4] != b"PE\x00\x00":
        sys.exit(f"missing PE header signature in {path}")
    machine = struct.unpack_from("<H", raw, pe_off + 4)[0]
    want_map = {"x86_64": 0x8664, "arm64": 0xAA64}
    if arch not in want_map:
        sys.exit(f"unsupported PE architecture for {path}: {arch!r}")
    want = want_map[arch]
    if machine != want:
        sys.exit(f"PE Machine mismatch for {path}: expected 0x{want:04x} ({arch}), got 0x{machine:04x}")
elif fmt == "macho":
    if len(raw) < 8 or struct.unpack_from("<I", raw, 0)[0] != 0xFEEDFACF:
        sys.exit(f"expected 64-bit little-endian Mach-O binary for {path}")
    cputype = struct.unpack_from("<I", raw, 4)[0]
    want_map = {"x86_64": 0x01000007, "arm64": 0x0100000C}
    if arch not in want_map:
        sys.exit(f"unsupported Mach-O architecture for {path}: {arch!r}")
    want = want_map[arch]
    if cputype != want:
        sys.exit(f"Mach-O cputype mismatch for {path}: expected 0x{want:08x} ({arch}), got 0x{cputype:08x}")
elif fmt == "wasm":
    if arch != "wasm32":
        sys.exit(f"unsupported Wasm architecture for {path}: {arch!r}")
    if len(raw) < 8 or raw[:8] != b"\x00asm\x01\x00\x00\x00":
        sys.exit(f"expected Wasm v1 module for {path}, got header {raw[:8]!r}")
else:
    sys.exit(f"unsupported binary format check: {fmt}")
PY
    then
      rm -f "$bin_path"
      die "binary format/architecture verification failed for ${bin_path} (expected format=${want_fmt}, arch=${want_arch})"
    fi
  else
    # POSIX od fallback when python3 is unavailable (never silently skip).
    local hdr
    hdr="$(od -An -tx1 -N 20 "$bin_path" | tr -s '[:space:]' ' ' | sed 's/^ //; s/ $//')"
    case "$want_fmt" in
      elf)
        case "$hdr" in
          "7f 45 4c 46 02 01 "*) ;;
          *) rm -f "$bin_path"; die "expected 64-bit LE ELF for ${bin_path}" ;;
        esac
        local m_lo m_hi
        m_lo="$(printf '%s
' "$hdr" | awk '{print $19}')"
        m_hi="$(printf '%s
' "$hdr" | awk '{print $20}')"
        local want_lo=""
        case "$want_arch" in
          x86_64)  want_lo="3e" ;;
          arm64)   want_lo="b7" ;;
          riscv64) want_lo="f3" ;;
          *) rm -f "$bin_path"; die "unsupported ELF architecture for ${bin_path}: ${want_arch}" ;;
        esac
        if [ "$m_lo" != "$want_lo" ] || [ "$m_hi" != "00" ]; then
          rm -f "$bin_path"
          die "ELF e_machine mismatch for ${bin_path}: expected 0x00${want_lo} (${want_arch}), got 0x${m_hi}${m_lo}"
        fi
        ;;
      wasm)
        [ "$want_arch" = "wasm32" ] || { rm -f "$bin_path"; die "unsupported Wasm architecture for ${bin_path}: ${want_arch}"; }
        case "$hdr" in
          "00 61 73 6d 01 00 00 00"*) ;;
          *) rm -f "$bin_path"; die "expected Wasm v1 module for ${bin_path}" ;;
        esac
        ;;
      *)
        rm -f "$bin_path"
        die "python3 required to verify ${want_fmt} header for ${bin_path}"
        ;;
    esac
  fi
}

emit_minimal_wasm_fallback() {
  local out_wasm="$1"
  local stem="$2"
  local kind="$3"
  local isa_id="$4"
  local os_id="$5"
  local os_policy="$6"
  local pair_mask="$7"
  local caps="$8"
  local target_slug="$9"
  local os_default_slug="${10}"

  command -v python3 >/dev/null 2>&1 || die "need either clang+wasm-ld or python3 for --format wasm"
  python3 - "$out_wasm" "$stem" "$kind" "$isa_id" "$os_id" "$os_policy" "$pair_mask" "$caps" \
    "$target_slug" "$os_default_slug" <<'PY'
import struct
import sys

out_path = sys.argv[1]
stem = sys.argv[2].encode("ascii")
kind = int(sys.argv[3])
isa_id = int(sys.argv[4])
os_id = int(sys.argv[5])
os_policy = int(sys.argv[6])
pair_mask = int(sys.argv[7])
caps = int(sys.argv[8])
target_slug = sys.argv[9].encode("ascii")
os_default_slug = sys.argv[10].encode("ascii")

def pad(b, n):
    assert len(b) < n, f"string too long: {b!r}"
    return b + b"\x00" * (n - len(b))

manifest = struct.pack(
    "<8sHHHHHHIIIQQQQ32s16s16s",
    b"ZABI\x00\x01\x00\x00",
    1,
    0,
    kind,
    isa_id,
    os_id,
    1,
    os_policy,
    128,
    13,
    0x5A45445052433031,
    pair_mask,
    caps,
    0,
    pad(stem, 32),
    pad(target_slug, 16),
    pad(os_default_slug, 16),
)
assert len(manifest) == 128

def uleb(v):
    out = bytearray()
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)

def sleb(v):
    out = bytearray()
    while True:
        b = v & 0x7F
        v >>= 7
        if (v == 0 and (b & 0x40) == 0) or (v == -1 and (b & 0x40) != 0):
            out.append(b)
            return bytes(out)
        out.append(b | 0x80)

def section(sec_id, payload):
    return bytes([sec_id]) + uleb(len(payload)) + payload

def vec(items):
    return uleb(len(items)) + b"".join(items)

def name(s):
    b = s.encode("utf-8")
    return uleb(len(b)) + b

# Type section:
#   type 0: (param i64) -> (result i64)         for __zed_zabi_v1_init
#   type 1: (param i64 i64) -> (result i64)     for __zed_zabi_v1_dispatch
type_sec = section(1, vec([
    b"\x60\x01\x7e\x01\x7e",
    b"\x60\x02\x7e\x7e\x01\x7e",
]))

# Function section: func 0 -> type 0, func 1 -> type 1
func_sec = section(3, vec([uleb(0), uleb(1)]))

# Memory section: 1 page (64 KiB)
mem_sec = section(5, vec([b"\x00" + uleb(1)]))

# Global section:
#   global 0: immutable i32 = 1024 (__zed_zabi_v1_manifest offset in linear memory)
#   global 1: mutable i64 = 0 (initialized host ctx_ptr)
glob_sec = section(6, vec([
    b"\x7f\x00\x41" + sleb(1024) + b"\x0b",
    b"\x7e\x01\x42" + sleb(0) + b"\x0b",
]))

# Export section: ONLY memory + 3 ZABI v1 symbols
exp_sec = section(7, vec([
    name("memory") + b"\x02" + uleb(0),
    name("__zed_zabi_v1_manifest") + b"\x03" + uleb(0),
    name("__zed_zabi_v1_init") + b"\x00" + uleb(0),
    name("__zed_zabi_v1_dispatch") + b"\x00" + uleb(1),
]))

# Code section:
#   func 0 (__zed_zabi_v1_init(ctx_ptr)): if ctx_ptr == 0 return -1 else set global 1 & return 0
body0 = (
    b"\x00"                 # 0 locals
    b"\x20\x00"             # local.get 0
    b"\x50"                 # i64.eqz
    b"\x04\x7e"             # if (result i64)
    b"\x42" + sleb(-1) +    #   i64.const -1
    b"\x05"                 # else
    b"\x20\x00"             #   local.get 0
    b"\x24\x01"             #   global.set 1
    b"\x42" + sleb(0) +     #   i64.const 0
    b"\x0b"                 # end
    b"\x0b"                 # end func
)

#   func 1 (__zed_zabi_v1_dispatch(ctx_ptr, req_ptr)): return 0 if uninit/mismatch else 1024 (manifest offset)
body1 = (
    b"\x00"
    b"\x23\x01"             # global.get 1
    b"\x50"                 # i64.eqz
    b"\x04\x7e"             # if (result i64)
    b"\x42" + sleb(0) +     #   i64.const 0
    b"\x05"                 # else
    b"\x20\x00"             #   local.get 0
    b"\x23\x01"             #   global.get 1
    b"\x51"                 #   i64.eq
    b"\x04\x7e"             #   if (result i64)
    b"\x42" + sleb(1024) +  #     i64.const 1024
    b"\x05"                 #   else
    b"\x42" + sleb(0) +     #     i64.const 0
    b"\x0b"                 #   end
    b"\x0b"                 # end
    b"\x0b"                 # end func
)

def code_entry(body):
    return uleb(len(body)) + body

code_sec = section(10, vec([code_entry(body0), code_entry(body1)]))

# Data section: active segment at memory 0 offset 1024 containing 128-byte manifest
data_sec = section(11, vec([
    b"\x00\x41" + sleb(1024) + b"\x0b" + uleb(len(manifest)) + manifest
]))

wasm = b"\x00asm\x01\x00\x00\x00" + type_sec + func_sec + mem_sec + glob_sec + exp_sec + code_sec + data_sec
with open(out_path, "wb") as f:
    f.write(wasm)
PY
}

build_one_plugin() {
  local stem="$1"
  local kind="$2"
  local isa_id="$3"
  local os_id="$4"
  local os_policy="$5"
  local pair_mask="$6"
  local caps="$7"
  local target_slug="$8"
  local os_default_slug="$9"

  local out_file="${BACKEND_DIR}/${stem}${EXT}"
  local obj_file="${WORK_DIR}/${stem}.o"

  local defines=(
    "-DZABI_CFG_KIND=${kind}"
    "-DZABI_CFG_ISA_ID=${isa_id}"
    "-DZABI_CFG_OS_ID=${os_id}"
    "-DZABI_CFG_OS_POLICY=${os_policy}"
    "-DZABI_CFG_PAIR_MASK=${pair_mask}ULL"
    "-DZABI_CFG_CAPS=${caps}ULL"
    "-DZABI_CFG_STEM=\"${stem}\""
    "-DZABI_CFG_TARGET_SLUG=\"${target_slug}\""
    "-DZABI_CFG_OS_DEFAULT_SLUG=\"${os_default_slug}\""
  )

  case "$FORMAT" in
    elf)
      if [ "$ZERO_C_SHIM" -eq 1 ]; then
        local mp_obj="${WORK_DIR}/${stem}_manifest_prims.o"
        emit_pure_zed_manifest_prims_elf64 "$mp_obj" "$stem" "$kind" "$isa_id" "$os_id" \
          "$os_policy" "$pair_mask" "$caps" "$target_slug" "$os_default_slug"
        "$PURE_ZABI_LD" -shared -nostdlib --build-id=none \
          -soname "${stem}.so" \
          -z relro -z now -z noexecstack \
          "--version-script=${ELF_MAP}" \
          "$mp_obj" "$PURE_ZABI_ABI_OBJ" -o "$out_file"
      else
        local cc_bin
        cc_bin="$(resolve_cc)"
        "$cc_bin" -std=c99 -O2 -g0 -fPIC -fvisibility=hidden -ffreestanding -fno-builtin \
          -fno-stack-protector -Wall -Wextra -Werror "${defines[@]}" \
          -shared -nostdlib \
          "-Wl,-soname,${stem}.so" \
          -Wl,-z,relro,-z,now -Wl,-z,noexecstack \
          "-Wl,--version-script=${ELF_MAP}" \
          "$PLUGIN_TMPL" -o "$out_file"
      fi
      chmod 0755 "$out_file"
      ;;
    macho)
      local macho_triple=""
      local macho_arch=""
      case "$TARGET_ARCH" in
        x86_64) macho_triple="x86_64-apple-darwin"; macho_arch="x86_64" ;;
        arm64)  macho_triple="arm64-apple-darwin"; macho_arch="arm64" ;;
        *)      die "unsupported --arch '${TARGET_ARCH}' for --format macho (expected: x86_64|arm64)" ;;
      esac
      if [ "$HOST_UNAME_S" = "Darwin" ]; then
        local cc_bin
        cc_bin="$(resolve_cc)"
        "$cc_bin" -arch "$macho_arch" -std=c99 -O2 -g0 -fPIC -fvisibility=hidden -ffreestanding \
          -fno-builtin -fno-stack-protector -Wall -Wextra -Werror "${defines[@]}" \
          -dynamiclib -nostdlib \
          "-Wl,-install_name,@rpath/${stem}.dylib" \
          "-Wl,-exported_symbols_list,${MACHO_EXP}" \
          "$PLUGIN_TMPL" -o "$out_file"
      else
        command -v clang >/dev/null 2>&1 || die "cross --format macho requires clang + ld64.lld"
        command -v ld64.lld >/dev/null 2>&1 || die "cross --format macho requires ld64.lld"
        clang --target="$macho_triple" -std=c99 -O2 -g0 -fPIC -fvisibility=hidden \
          -ffreestanding -fno-builtin -fno-stack-protector -Wall -Wextra -Werror "${defines[@]}" \
          -c "$PLUGIN_TMPL" -o "$obj_file"
        ld64.lld -arch "$macho_arch" -platform_version macos 12.0 12.0 -dylib \
          -install_name "@rpath/${stem}.dylib" \
          -exported_symbols_list "$MACHO_EXP" \
          "$obj_file" -o "$out_file"
      fi
      chmod 0755 "$out_file"
      ;;
    pe)
      local pe_triple=""
      local pe_machine=""
      case "$TARGET_ARCH" in
        x86_64) pe_triple="x86_64-pc-windows-msvc"; pe_machine="x64" ;;
        arm64)  pe_triple="aarch64-pc-windows-msvc"; pe_machine="arm64" ;;
        *)      die "unsupported --arch '${TARGET_ARCH}' for --format pe (expected: x86_64|arm64)" ;;
      esac
      if command -v clang >/dev/null 2>&1 && command -v lld-link >/dev/null 2>&1; then
        clang --target="$pe_triple" -std=c99 -O2 -g0 -fvisibility=hidden \
          -ffreestanding -fno-builtin -fno-stack-protector -Wall -Wextra -Werror "${defines[@]}" \
          -c "$PLUGIN_TMPL" -o "$obj_file"
        lld-link /nologo /dll /noentry "/machine:${pe_machine}" "/def:${PE_DEF}" \
          "/out:${out_file}" "$obj_file" >/dev/null
        rm -f "${out_file%.dll}.lib" "${out_file%.dll}.exp"
      elif [ "$TARGET_ARCH" = "x86_64" ] && command -v x86_64-w64-mingw32-gcc >/dev/null 2>&1; then
        x86_64-w64-mingw32-gcc -std=c99 -O2 -g0 -fvisibility=hidden -ffreestanding -fno-builtin \
          -fno-stack-protector -Wall -Wextra -Werror "${defines[@]}" \
          -shared -nostdlib "$PLUGIN_TMPL" "$PE_DEF" -o "$out_file"
      elif [ "$TARGET_ARCH" = "arm64" ] && command -v aarch64-w64-mingw32-gcc >/dev/null 2>&1; then
        aarch64-w64-mingw32-gcc -std=c99 -O2 -g0 -fvisibility=hidden -ffreestanding -fno-builtin \
          -fno-stack-protector -Wall -Wextra -Werror "${defines[@]}" \
          -shared -nostdlib "$PLUGIN_TMPL" "$PE_DEF" -o "$out_file"
      else
        die "--format pe --arch ${TARGET_ARCH} requires clang+lld-link or matching mingw-w64 cross-compiler"
      fi
      chmod 0755 "$out_file"
      ;;
    wasm)
      if [ "$ZERO_C_SHIM" -eq 0 ] && command -v clang >/dev/null 2>&1 && command -v wasm-ld >/dev/null 2>&1; then
        clang --target=wasm32-unknown-unknown -std=c99 -O2 -g0 -fvisibility=hidden \
          -ffreestanding -fno-builtin -fno-stack-protector -Wall -Wextra -Werror "${defines[@]}" \
          -c "$PLUGIN_TMPL" -o "$obj_file"
        wasm-ld --no-entry --export-memory \
          --export=__zed_zabi_v1_manifest \
          --export=__zed_zabi_v1_init \
          --export=__zed_zabi_v1_dispatch \
          "$obj_file" -o "$out_file"
      else
        emit_minimal_wasm_fallback "$out_file" "$stem" "$kind" "$isa_id" "$os_id" \
          "$os_policy" "$pair_mask" "$caps" "$target_slug" "$os_default_slug"
      fi
      chmod 0644 "$out_file"
      ;;
  esac

  [ -s "$out_file" ] || die "failed to produce non-empty plugin binary: $out_file"
  verify_binary_format_and_arch "$out_file" "$FORMAT" "$TARGET_ARCH"
  log "  built ${stem}${EXT} (${FORMAT}) -> ${out_file}"
}

log "==> Building all 12 ZABI v1 backend/OS plugins (format=${FORMAT}) into ${BACKEND_DIR}"
BUILT_COUNT=0
for spec in "${PLUGIN_SPECS[@]}"; do
  IFS='|' read -r stem zed_rel kind isa_id os_id os_policy pair_mask caps target_slug os_def <<< "$spec"
  build_one_plugin "$stem" "$kind" "$isa_id" "$os_id" "$os_policy" "$pair_mask" "$caps" \
    "$target_slug" "$os_def"
  BUILT_COUNT=$((BUILT_COUNT + 1))
done

[ "$BUILT_COUNT" -eq 12 ] || die "expected 12 plugins built, got ${BUILT_COUNT}"
log "==> Done: built ${BUILT_COUNT} ZABI v1 plugins in ${BACKEND_DIR}"
