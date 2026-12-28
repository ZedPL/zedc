#!/usr/bin/env bash
# Standalone RED-THEN-GREEN regression test for CLAUDE_AUDIT Delta 12 / Delta 17:
#   P38 (HIGH): flake.nix unescaped ${stem}${dylib_ext} Nix interpolation bug
#   P39 (LOW):  packaging/mise-asdf/bin/install verify_cmd_version substring match bug
#   P40 (HIGH): packaging/mise-asdf/bin/install verify_cmd_version must compare $2 of line 1
#               across all 3 real zedc/zedc-cross --version formats (not $NF)
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
FLAKE_NIX="${REPO_ROOT}/flake.nix"
MISE_INSTALL="${REPO_ROOT}/packaging/mise-asdf/bin/install"

PASS_COUNT=0
FAIL_COUNT=0

pass() {
  PASS_COUNT=$((PASS_COUNT + 1))
  printf '[PASS] %s\n' "$1"
}

fail() {
  FAIL_COUNT=$((FAIL_COUNT + 1))
  printf '[FAIL] %s\n' "$1" >&2
}

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed-audit-p38-p39.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

printf '=== P38: flake.nix Nix interpolation & phase execution checks ===\n'

# 1. Static Nix lexical interpolation audit of flake.nix
if python3 - "$FLAKE_NIX" << 'PYEOF'
import re
import sys

flake_path = sys.argv[1]
src = open(flake_path, "r", encoding="utf-8").read()

# Collect Nix lexical bindings declared in flake.nix:
#   - outputs = { self, nixpkgs, flake-utils }:
#   - eachDefaultSystem (system:
#   - let <name> = ...; in
defined = {"self", "nixpkgs", "flake-utils", "system"}
let_match = re.search(r"\blet\b(.*?)\bin\b", src, re.S)
if not let_match:
    print("Could not locate let ... in block in flake.nix", file=sys.stderr)
    sys.exit(2)
# Only collect top-level let bindings (brace depth 0 within let ... in)
depth = 0
for line in let_match.group(1).splitlines():
    if depth == 0:
        m = re.match(r"^\s*([A-Za-z_][A-Za-z0-9_-]*)\s*=", line)
        if m:
            defined.add(m.group(1))
    depth += line.count("{") - line.count("}")

nix_keywords = {"if", "then", "else", "let", "in", "with", "true", "false", "null", "inherit", "rec"}

def line_of(idx):
    return src.count("\n", 0, idx) + 1

# Scan Nix string literals ("..." and ''...'') for unescaped ${...} interpolations.
interpolations = []
i = 0
n = len(src)

def read_interp(pos):
    """Given pos at '{' of '${', return (expr_text, end_pos_after_brace)."""
    depth = 1
    j = pos + 1
    in_dq = False
    in_sq2 = False
    while j < n and depth > 0:
        if in_dq:
            if src[j] == "\\":
                j += 2
                continue
            if src[j] == '"':
                in_dq = False
            j += 1
            continue
        if in_sq2:
            if src[j:j+3] == "'''" or src[j:j+3] == "''$":
                j += 3
                continue
            if src[j:j+2] == "''":
                in_sq2 = False
                j += 2
                continue
            j += 1
            continue
        if src[j] == '"':
            in_dq = True
            j += 1
        elif src[j:j+2] == "''":
            in_sq2 = True
            j += 2
        elif src[j] == "{":
            depth += 1
            j += 1
        elif src[j] == "}":
            depth -= 1
            j += 1
        else:
            j += 1
    return src[pos + 1 : j - 1], j

while i < n:
    # Line comment
    if src[i] == "#":
        nl = src.find("\n", i)
        i = n if nl == -1 else nl + 1
        continue
    # Indented string '' ... ''
    if src[i:i+2] == "''":
        i += 2
        while i < n:
            if src[i:i+3] == "'''" or src[i:i+3] == "''$":
                i += 3
                continue
            if src[i:i+2] == "''\\":
                i += 3
                continue
            if src[i:i+2] == "''":
                i += 2
                break
            if src[i:i+2] == "${":
                ln = line_of(i)
                expr, i = read_interp(i + 1)
                interpolations.append((ln, expr))
                continue
            i += 1
        continue
    # Double-quoted string "..."
    if src[i] == '"':
        i += 1
        while i < n:
            if src[i] == "\\":
                i += 2
                continue
            if src[i] == '"':
                i += 1
                break
            if src[i:i+2] == "${":
                ln = line_of(i)
                expr, i = read_interp(i + 1)
                interpolations.append((ln, expr))
                continue
            i += 1
        continue
    i += 1

# Also catch attribute-path interpolations like bootstrapHashes.${targetId}
for m in re.finditer(r"\.\$\{([A-Za-z_][A-Za-z0-9_-]*)\}", src):
    interpolations.append((line_of(m.start()), m.group(1)))

errors = []
for ln, expr in interpolations:
    # Strip string literals inside expr before checking root identifiers
    cleaned = re.sub(r"''(?:'''|''\$|''\\|[^']|'(?!'))*''", " ", expr)
    cleaned = re.sub(r'"(?:\\.|[^"\\])*"', " ", cleaned)
    # Extract root identifiers (not preceded by '.' which are attrpath selectors)
    for m in re.finditer(r"(?<![.\w-])([A-Za-z_][A-Za-z0-9_-]*)", cleaned):
        ident = m.group(1)
        if ident in nix_keywords or ident in defined:
            continue
        errors.append(f"flake.nix:{ln}: undefined Nix interpolation variable '{ident}' in '${{{expr.strip()}}}'")

if errors:
    for e in errors:
        print(e, file=sys.stderr)
    sys.exit(1)
print(f"Verified {len(interpolations)} Nix interpolation(s) in flake.nix against bindings {sorted(defined)}")
PYEOF
then
  pass "P38.1: flake.nix has zero undefined Nix \${...} interpolations"
else
  fail "P38.1: flake.nix contains undefined Nix \${...} interpolation(s)"
fi

# 1b. PK1: flake.nix must include pkgs.python3 unconditionally in zedpl nativeBuildInputs (Linux + Darwin)
if python3 - "$FLAKE_NIX" << 'PYEOF'
import re
import sys

src = open(sys.argv[1], "r", encoding="utf-8").read()
zedpl_idx = src.find("zedpl = pkgs.stdenv.mkDerivation")
assert zedpl_idx != -1, "Could not locate zedpl derivation"
zedpl_src = src[zedpl_idx:]
m = re.search(r"nativeBuildInputs\s*=\s*\[([^\]]*)\]", zedpl_src, re.S)
assert m, "Could not locate unconditional nativeBuildInputs list in zedpl"
base_inputs = m.group(1)
if "pkgs.python3" not in base_inputs:
    print(f"PK1 FAIL: pkgs.python3 missing from unconditional nativeBuildInputs: [{base_inputs.strip()}]", file=sys.stderr)
    sys.exit(1)
print("PK1 OK: pkgs.python3 declared unconditionally in zedpl nativeBuildInputs")
PYEOF
then
  pass "PK1: flake.nix declares pkgs.python3 unconditionally in zedpl nativeBuildInputs"
else
  fail "PK1: flake.nix omits pkgs.python3 from Linux nativeBuildInputs"
fi

# 2. Simulate Nix evaluation of installPhase and installCheckPhase and run them live
if python3 - "$FLAKE_NIX" "$TMP_DIR" << 'PYEOF'
import os
import re
import stat
import subprocess
import sys

flake_path, tmp_dir = sys.argv[1], sys.argv[2]
src = open(flake_path, "r", encoding="utf-8").read()

zedpl_idx = src.find("zedpl = pkgs.stdenv.mkDerivation")
assert zedpl_idx != -1, "Could not locate zedpl derivation in flake.nix"
zedpl_src = src[zedpl_idx:]

def extract_phase(name):
    m = re.search(rf"{name}\s*=\s*''\n(.*?)\n\s*'';", zedpl_src, re.S)
    if not m:
        raise RuntimeError(f"Could not extract {name} from flake.nix")
    body = m.group(1)
    # Substitute ONLY valid Nix bindings from flake.nix; fail if any other ${...} remains!
    subs = {
        "releaseTag": "v0.9.0",
        "targetId": "x86_64-linux",
        "version": "0.9.0",
        'if pkgs.stdenv.isDarwin then ".dylib" else ".so"': ".so",
    }
    # Protect Nix-escaped ''${...} before checking unescaped ${...}
    sentinel = "__NIX_ESCAPED_DOLLAR_BRACE__"
    body = body.replace("''${", sentinel)
    def repl(match):
        key = match.group(1).strip()
        if key not in subs:
            raise ValueError(f"{name}: undefined Nix interpolation '${{{key}}}'")
        return subs[key]
    body = re.sub(r"\$\{([^}]+)\}", repl, body)
    body = body.replace(sentinel, "${")
    return body

try:
    install_sh = extract_phase("installPhase")
    check_sh = extract_phase("installCheckPhase")
except ValueError as exc:
    print(f"Nix eval error: {exc}", file=sys.stderr)
    sys.exit(1)

prelude = "set -euo pipefail\nrunHook() { :; }\n"
install_path = os.path.join(tmp_dir, "installPhase.sh")
check_path = os.path.join(tmp_dir, "installCheckPhase.sh")
open(install_path, "w", encoding="utf-8").write(prelude + install_sh + "\n")
open(check_path, "w", encoding="utf-8").write(prelude + check_sh + "\n")

# bash -n syntax check on both phases
subprocess.run(["bash", "-n", install_path], check=True)
subprocess.run(["bash", "-n", check_path], check=True)

# Build mock staged directory and execute installPhase + installCheckPhase
work_root = os.path.join(tmp_dir, "nix_work")
stage_root = os.path.join(work_root, "dist/stage/zedpl-v0.9.0-x86_64-linux")
stage_bin = os.path.join(stage_root, "bin")
stage_rt = os.path.join(stage_root, "lib/zed/rt")
stage_be = os.path.join(stage_root, "lib/zed/backends")
out_dir = os.path.join(tmp_dir, "nix_out")
for d in (stage_bin, stage_rt, stage_be, out_dir):
    os.makedirs(d, exist_ok=True)

for tool in ("zedc", "zedc-cross", "zedi", "zedsh"):
    p = os.path.join(stage_bin, tool)
    open(p, "w", encoding="utf-8").write(f"#!/usr/bin/env sh\necho '{tool} 0.9.0'\n")
    os.chmod(p, 0o755)

open(os.path.join(stage_rt, "libzed_rt_pure.a"), "wb").write(b"!<arch>\nMOCK_PURE_RT")
open(os.path.join(stage_rt, "zed_start.o"), "wb").write(b"\x7fELF_MOCK_START")

stems = [
    "libzed_be_x64", "libzed_be_arm64", "libzed_be_riscv64", "libzed_be_wasm",
    "libzed_be_kintex7", "libzed_be_ptx", "libzed_be_spirv", "libzed_be_mcu",
    "libzed_os_linux", "libzed_os_macos", "libzed_os_windows", "libzed_os_wasi",
]
for s in stems:
    p = os.path.join(stage_be, f"{s}.so")
    open(p, "wb").write(f"ZABI1_{s}".encode("utf-8"))
    os.chmod(p, 0o755)

env = os.environ.copy()
env["out"] = out_dir
env["PWD"] = work_root
env.pop("BASH_ENV", None)
subprocess.run(["bash", install_path], cwd=work_root, env=env, check=True)
subprocess.run(["bash", check_path], cwd=work_root, env=env, check=True)

assert not os.path.exists(os.path.join(out_dir, "bin/lib")), "forbidden bin/lib created"
for rt_rel in ("lib/zed/rt/libzed_rt_pure.a", "lib/zed/rt/zed_start.o"):
    rt_path = os.path.join(out_dir, rt_rel)
    assert os.path.isfile(rt_path) and os.path.getsize(rt_path) > 0, f"missing pure RT {rt_path}"
for s in stems:
    installed_be = os.path.join(out_dir, "lib/zed/backends", f"{s}.so")
    st = os.stat(installed_be)
    assert st.st_size > 0 and (st.st_mode & stat.S_IXUSR), f"bad backend {installed_be}"

# Negative check: removing 1 backend must make installCheckPhase fail
os.remove(os.path.join(out_dir, "lib/zed/backends/libzed_os_wasi.so"))
neg = subprocess.run(["bash", check_path], cwd=work_root, env=env, capture_output=True)
if neg.returncode == 0:
    print("installCheckPhase unexpectedly passed with missing backend", file=sys.stderr)
    sys.exit(1)
print("Simulated Nix installPhase + installCheckPhase (12/12 backends + negative missing check) passed")
PYEOF
then
  pass "P38.2: flake.nix installPhase & installCheckPhase evaluate and execute cleanly"
else
  fail "P38.2: flake.nix installPhase / installCheckPhase evaluation or execution failed"
fi

printf '\n=== P39: packaging/mise-asdf/bin/install exact version checks ===\n'

if sh -n "$MISE_INSTALL"; then
  pass "P39.0: sh -n packaging/mise-asdf/bin/install syntax valid"
else
  fail "P39.0: sh -n packaging/mise-asdf/bin/install syntax failed"
fi

# Helper: run packaging/mise-asdf/bin/install against a mock installer that creates
# mock zedc, zedc-cross, zedi, zedsh reporting the given --version string.
run_mise_version_case() {
  local case_name="$1"
  local want_ver="$2"
  local reported_ver_line="$3"
  local expect_rc="$4" # "ok" or "fail"

  local case_dir="${TMP_DIR}/${case_name}"
  local mock_bin="${case_dir}/mock_bin"
  local install_path="${case_dir}/install_root"
  local mock_installer="${case_dir}/mock_installer.sh"
  mkdir -p "$mock_bin" "$install_path"

  cat > "$mock_installer" << 'EOF_INST'
#!/usr/bin/env sh
set -eu
mkdir -p "$ZED_INSTALL_DIR"
for b in zedc zedc-cross zedi zedsh; do
  cat > "${ZED_INSTALL_DIR}/${b}" << EOF_BIN
#!/usr/bin/env sh
printf '%s\n' "${MOCK_REPORTED_PREFIX}${b} ${MOCK_REPORTED_VER}"
EOF_BIN
  chmod 0755 "${ZED_INSTALL_DIR}/${b}"
done
EOF_INST
  chmod 0755 "$mock_installer"

  # Support raw full output override when reported_ver_line starts with RAW:
  if [ "${reported_ver_line#RAW:}" != "$reported_ver_line" ]; then
    local raw_payload="${reported_ver_line#RAW:}"
    cat > "$mock_installer" << EOF_RAW_INST
#!/usr/bin/env sh
set -eu
mkdir -p "\$ZED_INSTALL_DIR"
for b in zedc zedc-cross zedi zedsh; do
  cat > "\${ZED_INSTALL_DIR}/\${b}" << 'EOF_RAW_BIN'
#!/usr/bin/env sh
printf '${raw_payload}\n'
EOF_RAW_BIN
  chmod 0755 "\${ZED_INSTALL_DIR}/\${b}"
done
EOF_RAW_INST
    chmod 0755 "$mock_installer"
  fi

  cat > "${mock_bin}/curl" << EOF_CURL
#!/usr/bin/env sh
out=""
while [ \$# -gt 0 ]; do
  if [ "\$1" = "-o" ]; then
    out="\$2"
    shift 2
  else
    shift
  fi
done
cp "${mock_installer}" "\$out"
EOF_CURL
  chmod 0755 "${mock_bin}/curl"

  local out_log="${case_dir}/run.log"
  set +e
  PATH="${mock_bin}:${PATH}" \
    ASDF_INSTALL_VERSION="$want_ver" \
    ASDF_INSTALL_PATH="$install_path" \
    ZED_INSTALLER_URL="http://127.0.0.1/mock-install.sh" \
    ZED_VERIFY_INSTALLED_BINS="1" \
    MOCK_REPORTED_PREFIX="" \
    MOCK_REPORTED_VER="$reported_ver_line" \
    sh "$MISE_INSTALL" >"$out_log" 2>&1
  local rc=$?
  set -e

  if [ "$expect_rc" = "ok" ]; then
    if [ "$rc" -eq 0 ]; then
      pass "P39 (${case_name}): want='${want_ver}' got='${reported_ver_line}' -> accepted (rc=0)"
    else
      fail "P39 (${case_name}): expected rc=0 for want='${want_ver}' got='${reported_ver_line}', got rc=${rc}: $(cat "$out_log")"
    fi
  else
    if [ "$rc" -ne 0 ] && grep -qi "version mismatch" "$out_log"; then
      pass "P39 (${case_name}): want='${want_ver}' got='${reported_ver_line}' -> rejected with version mismatch (rc=${rc})"
    else
      fail "P39 (${case_name}): expected version mismatch failure for want='${want_ver}' got='${reported_ver_line}', got rc=${rc}: $(cat "$out_log")"
    fi
  fi
}

# Negative controls (must REJECT!)
run_mise_version_case "reject_longer_suffix_0910" "0.9.1" "0.9.10" "fail"
run_mise_version_case "reject_longer_prefix_1091" "0.9.1" "10.9.1" "fail"
run_mise_version_case "reject_prerelease_suffix" "0.9.1" "0.9.1-rc.1" "fail"
run_mise_version_case "reject_line2_smuggle" "0.9.1" "RAW:zedc 0.9.10\ncompatible 0.9.1" "fail"
run_mise_version_case "reject_empty_output" "0.9.1" "RAW:" "fail"

# Positive controls (must ACCEPT!)
run_mise_version_case "accept_exact_091" "0.9.1" "0.9.1" "ok"
run_mise_version_case "accept_leading_v_in_asdf" "v0.9.1" "0.9.1" "ok"
run_mise_version_case "accept_leading_v_in_output_and_line2" "0.9.1" "RAW:zedc v0.9.1  \nbuild abcdef" "ok"
run_mise_version_case "accept_exact_prerelease" "0.9.1-rc.1" "0.9.1-rc.1" "ok"

printf '\n=== P40: packaging/mise-asdf/bin/install real 3-format --version checks ===\n'

# Helper: run packaging/mise-asdf/bin/install with per-binary realistic --version outputs
# matching the real compiler formats:
#   1. zedc_cli_version_line:  "zedc V (<sha|unknown>)"
#   2. host_version_line:      "zedc V (host-only static <target>)"
#   3. cross_version_line:     "zedc-cross V (cross-dynlib <target>)"
#   4. zedi/zedsh banners:     "zedi V" / "zedi V (pure-zed multicall-repl <target>)"
run_mise_per_bin_case() {
  local case_name="$1"
  local want_ver="$2"
  local zedc_out="$3"
  local cross_out="$4"
  local zedi_out="$5"
  local zedsh_out="$6"
  local expect_rc="$7" # "ok" or "fail"

  local case_dir="${TMP_DIR}/p40_${case_name}"
  local mock_bin="${case_dir}/mock_bin"
  local install_path="${case_dir}/install_root"
  local mock_installer="${case_dir}/mock_installer.sh"
  mkdir -p "$mock_bin" "$install_path"

  cat > "$mock_installer" << 'EOF_P40_INST'
#!/usr/bin/env sh
set -eu
mkdir -p "$ZED_INSTALL_DIR"
write_mock() {
  name="$1"
  payload="$2"
  {
    printf '%s\n' '#!/usr/bin/env sh'
    printf "printf '%s\\n' '%s'\n" "%b" "$payload"
  } > "${ZED_INSTALL_DIR}/${name}"
  chmod 0755 "${ZED_INSTALL_DIR}/${name}"
}
write_mock zedc "$MOCK_ZEDC_OUT"
write_mock zedc-cross "$MOCK_CROSS_OUT"
write_mock zedi "$MOCK_ZEDI_OUT"
write_mock zedsh "$MOCK_ZEDSH_OUT"
EOF_P40_INST
  chmod 0755 "$mock_installer"

  cat > "${mock_bin}/curl" << EOF_CURL
#!/usr/bin/env sh
out=""
while [ \$# -gt 0 ]; do
  if [ "\$1" = "-o" ]; then
    out="\$2"
    shift 2
  else
    shift
  fi
done
cp "${mock_installer}" "\$out"
EOF_CURL
  chmod 0755 "${mock_bin}/curl"

  local out_log="${case_dir}/run.log"
  set +e
  PATH="${mock_bin}:${PATH}" \
    ASDF_INSTALL_VERSION="$want_ver" \
    ASDF_INSTALL_PATH="$install_path" \
    ZED_INSTALLER_URL="http://127.0.0.1/mock-install.sh" \
    ZED_VERIFY_INSTALLED_BINS="1" \
    ZED_REQUIRE_CROSS="1" \
    MOCK_ZEDC_OUT="$zedc_out" \
    MOCK_CROSS_OUT="$cross_out" \
    MOCK_ZEDI_OUT="$zedi_out" \
    MOCK_ZEDSH_OUT="$zedsh_out" \
    sh "$MISE_INSTALL" >"$out_log" 2>&1
  local rc=$?
  set -e

  if [ "$expect_rc" = "ok" ]; then
    if [ "$rc" -eq 0 ]; then
      pass "P40 (${case_name}): want='${want_ver}' zedc='${zedc_out}' cross='${cross_out}' -> accepted (rc=0)"
    else
      fail "P40 (${case_name}): expected rc=0 for want='${want_ver}' zedc='${zedc_out}' cross='${cross_out}', got rc=${rc}: $(cat "$out_log")"
    fi
  else
    if [ "$rc" -ne 0 ] && grep -qi "version mismatch" "$out_log"; then
      pass "P40 (${case_name}): want='${want_ver}' zedc='${zedc_out}' cross='${cross_out}' -> rejected with version mismatch (rc=${rc})"
    else
      fail "P40 (${case_name}): expected version mismatch failure for want='${want_ver}' zedc='${zedc_out}' cross='${cross_out}', got rc=${rc}: $(cat "$out_log")"
    fi
  fi
}

# Positive controls across all 3 real zedc/zedc-cross --version formats
run_mise_per_bin_case "real_cli_unknown_090" "0.9.0" \
  "zedc 0.9.0 (unknown)" \
  "zedc-cross 0.9.0 (cross-dynlib x86_64-linux)" \
  "zedi 0.9.0" \
  "zedsh 0.9.0" \
  "ok"

run_mise_per_bin_case "real_cli_sha_091" "0.9.1" \
  "zedc 0.9.1 (3035ee8cb)" \
  "zedc-cross 0.9.1 (cross-dynlib aarch64-linux)" \
  "zedi 0.9.1" \
  "zedsh 0.9.1" \
  "ok"

run_mise_per_bin_case "real_host_only_and_cross_dynlib" "v0.9.1" \
  "zedc 0.9.1 (host-only static x86_64-linux)" \
  "zedc-cross 0.9.1 (cross-dynlib x86_64-linux)" \
  "zedi 0.9.1 (pure-zed multicall-repl x86_64-linux)" \
  "zedsh 0.9.1 (pure-zed multicall-shell x86_64-linux)" \
  "ok"

run_mise_per_bin_case "real_host_only_wasm32" "0.9.1" \
  "zedc 0.9.1 (host-only static wasm32 / zedc.wasm)" \
  "zedc-cross 0.9.1 (cross-dynlib aarch64-macos)" \
  "zedi 0.9.1" \
  "zedsh 0.9.1" \
  "ok"

run_mise_per_bin_case "real_prerelease_and_crlf" "v0.9.1-rc.2" \
  "zedc 0.9.1-rc.2 (deadbeef)\r" \
  "zedc-cross 0.9.1-rc.2 (cross-dynlib x86_64-windows)\r" \
  "zedi 0.9.1-rc.2\r" \
  "zedsh 0.9.1-rc.2\r" \
  "ok"

# Negative controls with real formats and smuggling attempts (must REJECT!)
run_mise_per_bin_case "reject_real_cli_wrong_ver" "0.9.1" \
  "zedc 0.9.10 (unknown)" \
  "zedc-cross 0.9.1 (cross-dynlib x86_64-linux)" \
  "zedi 0.9.1" \
  "zedsh 0.9.1" \
  "fail"

run_mise_per_bin_case "reject_real_host_only_wrong_ver" "0.9.1" \
  "zedc 0.9.0 (host-only static x86_64-linux)" \
  "zedc-cross 0.9.1 (cross-dynlib x86_64-linux)" \
  "zedi 0.9.1" \
  "zedsh 0.9.1" \
  "fail"

run_mise_per_bin_case "reject_real_cross_wrong_ver" "0.9.1" \
  "zedc 0.9.1 (host-only static x86_64-linux)" \
  "zedc-cross 0.9.0 (cross-dynlib x86_64-linux)" \
  "zedi 0.9.1" \
  "zedsh 0.9.1" \
  "fail"

run_mise_per_bin_case "reject_trailing_token_smuggle_nf" "0.9.1" \
  "zedc 0.9.10 0.9.1" \
  "zedc-cross 0.9.1" \
  "zedi 0.9.1" \
  "zedsh 0.9.1" \
  "fail"

run_mise_per_bin_case "reject_paren_smuggle" "0.9.1" \
  "zedc 0.9.10 (0.9.1)" \
  "zedc-cross 0.9.1 (cross-dynlib x86_64-linux)" \
  "zedi 0.9.1" \
  "zedsh 0.9.1" \
  "fail"

run_mise_per_bin_case "reject_single_token_no_toolname" "0.9.1" \
  "0.9.1" \
  "zedc-cross 0.9.1" \
  "zedi 0.9.1" \
  "zedsh 0.9.1" \
  "fail"

run_mise_per_bin_case "reject_blank_line1_smuggle" "0.9.1" \
  "\nzedc 0.9.1 (unknown)" \
  "zedc-cross 0.9.1 (cross-dynlib x86_64-linux)" \
  "zedi 0.9.1" \
  "zedsh 0.9.1" \
  "fail"

printf '\n=== Summary: %d passed, %d failed ===\n' "$PASS_COUNT" "$FAIL_COUNT"
[ "$FAIL_COUNT" -eq 0 ]
