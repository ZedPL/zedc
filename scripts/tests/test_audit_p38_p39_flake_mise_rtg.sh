#!/usr/bin/env bash
# Standalone RED-THEN-GREEN regression test for CLAUDE_AUDIT Delta 12 / Delta 17:
#   P38 (HIGH): flake.nix unescaped ${stem}${dylib_ext} Nix interpolation bug
#   P39 (LOW):  packaging/mise-asdf/bin/install verify_cmd_version substring match bug
#   P40 (HIGH): packaging/mise-asdf/bin/install verify_cmd_version must compare $2 of line 1
#               across all 3 real zedc/zedc-cross --version formats (not $NF)
set -euo pipefail
unset ZED_LIBZED_DIR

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
if node - "$FLAKE_NIX" << 'NODEEOF'
const fs = require("node:fs");
const flakePath = process.argv[2];
const src = fs.readFileSync(flakePath, "utf8");

const defined = new Set(["self", "nixpkgs", "flake-utils", "system"]);
const letMatch = src.match(/\blet\b([\s\S]*?)\bin\b/);
if (!letMatch) {
  console.error("Could not locate let ... in block in flake.nix");
  process.exit(2);
}
let depth = 0;
for (const line of letMatch[1].split(/\r?\n/)) {
  if (depth === 0) {
    const m = line.match(/^\s*([A-Za-z_][A-Za-z0-9_-]*)\s*=/);
    if (m) defined.add(m[1]);
  }
  for (const ch of line) {
    if (ch === "{") depth += 1;
    else if (ch === "}") depth -= 1;
  }
}

const nixKeywords = new Set(["if", "then", "else", "let", "in", "with", "true", "false", "null", "inherit", "rec"]);
function lineOf(idx) {
  let ln = 1;
  for (let k = 0; k < idx; k += 1) if (src[k] === "\n") ln += 1;
  return ln;
}

const interpolations = [];
let i = 0;
const n = src.length;

function readInterp(pos) {
  let d = 1;
  let j = pos + 1;
  let inDq = false;
  let inSq2 = false;
  while (j < n && d > 0) {
    if (inDq) {
      if (src[j] === "\\") { j += 2; continue; }
      if (src[j] === '"') inDq = false;
      j += 1;
      continue;
    }
    if (inSq2) {
      if (src.slice(j, j + 3) === "'''" || src.slice(j, j + 3) === "''$") { j += 3; continue; }
      if (src.slice(j, j + 2) === "''") { inSq2 = false; j += 2; continue; }
      j += 1;
      continue;
    }
    if (src[j] === '"') { inDq = true; j += 1; }
    else if (src.slice(j, j + 2) === "''") { inSq2 = true; j += 2; }
    else if (src[j] === "{") { d += 1; j += 1; }
    else if (src[j] === "}") { d -= 1; j += 1; }
    else { j += 1; }
  }
  return [src.slice(pos + 1, j - 1), j];
}

while (i < n) {
  if (src[i] === "#") {
    const nl = src.indexOf("\n", i);
    i = nl === -1 ? n : nl + 1;
    continue;
  }
  if (src.slice(i, i + 2) === "''") {
    i += 2;
    while (i < n) {
      if (src.slice(i, i + 3) === "'''" || src.slice(i, i + 3) === "''$") { i += 3; continue; }
      if (src.slice(i, i + 2) === "''\\") { i += 3; continue; }
      if (src.slice(i, i + 2) === "''") { i += 2; break; }
      if (src.slice(i, i + 2) === "${") {
        const ln = lineOf(i);
        const [expr, nextI] = readInterp(i + 1);
        interpolations.push([ln, expr]);
        i = nextI;
        continue;
      }
      i += 1;
    }
    continue;
  }
  if (src[i] === '"') {
    i += 1;
    while (i < n) {
      if (src[i] === "\\") { i += 2; continue; }
      if (src[i] === '"') { i += 1; break; }
      if (src.slice(i, i + 2) === "${") {
        const ln = lineOf(i);
        const [expr, nextI] = readInterp(i + 1);
        interpolations.push([ln, expr]);
        i = nextI;
        continue;
      }
      i += 1;
    }
    continue;
  }
  i += 1;
}

for (const m of src.matchAll(/\.\$\{([A-Za-z_][A-Za-z0-9_-]*)\}/g)) {
  interpolations.push([lineOf(m.index), m[1]]);
}

const errors = [];
for (const [ln, expr] of interpolations) {
  const cleaned = expr
    .replace(/''(?:'''|''\$|''\\|[^']|'(?!'))*''/g, " ")
    .replace(/"(?:\\.|[^"\\])*"/g, " ");
  for (const m of cleaned.matchAll(/(?<![.\w-])([A-Za-z_][A-Za-z0-9_-]*)/g)) {
    const ident = m[1];
    if (nixKeywords.has(ident) || defined.has(ident)) continue;
    errors.push(`flake.nix:${ln}: undefined Nix interpolation variable '${ident}' in '\${${expr.trim()}}'`);
  }
}

if (errors.length > 0) {
  for (const e of errors) console.error(e);
  process.exit(1);
}
console.log(`Verified ${interpolations.length} Nix interpolation(s) in flake.nix against bindings ${JSON.stringify([...defined].sort())}`);
NODEEOF
then
  pass "P38.1: flake.nix has zero undefined Nix \${...} interpolations"
else
  fail "P38.1: flake.nix contains undefined Nix \${...} interpolation(s)"
fi

# 1b. PK1: flake.nix must include pkgs.nodejs_24 unconditionally in zedpl nativeBuildInputs (Zero-Python)
if node - "$FLAKE_NIX" << 'NODEEOF'
const fs = require("node:fs");
const src = fs.readFileSync(process.argv[2], "utf8");
const zedplIdx = src.indexOf("zedpl = pkgs.stdenv.mkDerivation");
if (zedplIdx === -1) throw new Error("Could not locate zedpl derivation");
const zedplSrc = src.slice(zedplIdx);
const m = zedplSrc.match(/nativeBuildInputs\s*=\s*\[([^\]]*)\]/s);
if (!m) throw new Error("Could not locate unconditional nativeBuildInputs list in zedpl");
const baseInputs = m[1];
if (!baseInputs.includes("pkgs.nodejs_24") || baseInputs.includes("pkgs.python3")) {
  console.error(`PK1 FAIL: expected pkgs.nodejs_24 without pkgs.python3 in nativeBuildInputs: [${baseInputs.trim()}]`);
  process.exit(1);
}
console.log("PK1 OK: pkgs.nodejs_24 declared unconditionally (zero pkgs.python3) in zedpl nativeBuildInputs");
NODEEOF
then
  pass "PK1: flake.nix declares pkgs.nodejs_24 unconditionally (zero pkgs.python3) in zedpl nativeBuildInputs"
else
  fail "PK1: flake.nix nativeBuildInputs mismatch"
fi

# 2. Simulate Nix evaluation of installPhase and installCheckPhase and run them live
if node - "$FLAKE_NIX" "$TMP_DIR" << 'NODEEOF'
const fs = require("node:fs");
const path = require("node:path");
const { execFileSync, spawnSync } = require("node:child_process");

const [flakePath, tmpDir] = process.argv.slice(2);
const src = fs.readFileSync(flakePath, "utf8");

const zedplIdx = src.indexOf("zedpl = pkgs.stdenv.mkDerivation");
if (zedplIdx === -1) throw new Error("Could not locate zedpl derivation in flake.nix");
const zedplSrc = src.slice(zedplIdx);

function extractPhase(name) {
  const re = new RegExp(`${name}\\s*=\\s*''\\n([\\s\\S]*?)\\n\\s*'';`);
  const m = zedplSrc.match(re);
  if (!m) throw new Error(`Could not extract ${name} from flake.nix`);
  let body = m[1];
  const subs = {
    releaseTag: "v0.9.0",
    targetId: "x86_64-linux",
    version: "0.9.0",
    'if pkgs.stdenv.isDarwin then ".dylib" else ".so"': ".so",
  };
  const sentinel = "__NIX_ESCAPED_DOLLAR_BRACE__";
  body = body.replaceAll("''${", sentinel);
  body = body.replace(/\$\{([^}]+)\}/g, (_all, rawKey) => {
    const key = rawKey.trim();
    if (!(key in subs)) throw new Error(`${name}: undefined Nix interpolation '\${${key}}'`);
    return subs[key];
  });
  return body.replaceAll(sentinel, "${");
}

let installSh;
let checkSh;
try {
  installSh = extractPhase("installPhase");
  checkSh = extractPhase("installCheckPhase");
} catch (exc) {
  console.error(`Nix eval error: ${exc.message}`);
  process.exit(1);
}

const prelude = "set -euo pipefail\nrunHook() { :; }\n";
const installPath = path.join(tmpDir, "installPhase.sh");
const checkPath = path.join(tmpDir, "installCheckPhase.sh");
fs.writeFileSync(installPath, `${prelude}${installSh}\n`, "utf8");
fs.writeFileSync(checkPath, `${prelude}${checkSh}\n`, "utf8");

execFileSync("bash", ["-n", installPath], { stdio: "inherit" });
execFileSync("bash", ["-n", checkPath], { stdio: "inherit" });

const workRoot = path.join(tmpDir, "nix_work");
const stageRoot = path.join(workRoot, "dist/stage/zedpl-v0.9.0-x86_64-linux");
const stageBin = path.join(stageRoot, "bin");
const stageRt = path.join(stageRoot, "lib/zed/rt");
const stageBe = path.join(stageRoot, "lib/zed/backends");
const stageLzSrc = path.join(stageRoot, "lib/libzed/src/core");
const stageLzZir = path.join(stageRoot, "lib/libzed/zir/core");
const outDir = path.join(tmpDir, "nix_out");
for (const d of [stageBin, stageRt, stageBe, stageLzSrc, stageLzZir, outDir]) {
  fs.mkdirSync(d, { recursive: true });
}

for (const tool of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
  const p = path.join(stageBin, tool);
  fs.writeFileSync(p, `#!/usr/bin/env sh\necho '${tool} 0.9.0'\n`, { mode: 0o755 });
}
fs.writeFileSync(path.join(stageRt, "libzed_rt_pure.a"), Buffer.from("!<arch>\nMOCK_PURE_RT"));
fs.writeFileSync(path.join(stageRt, "zed_start.o"), Buffer.from("\x7fELF_MOCK_START"));
fs.writeFileSync(path.join(stageLzSrc, "id.zed"), "pub fn id(x: i64) -> i64 { return x; }\n");
fs.writeFileSync(path.join(stageLzZir, "id.zir"), "ZIR1 core/id\n");
fs.writeFileSync(path.join(stageRoot, "lib/libzed/libzed.so"), Buffer.from("ZMET\x00\x01SO"), { mode: 0o755 });
fs.writeFileSync(
  path.join(stageRoot, "lib/libzed/.zed_meta"),
  "schema_version=libzed.meta/v1\nprofile=full-3tier\ntier3_lib=libzed.so\nmtime_src_epoch=1767225480\nmtime_zir_epoch=1767225540\nmtime_lib_epoch=1767225600\nmtime_meta_epoch=1767225600\n",
);
fs.utimesSync(path.join(stageLzSrc, "id.zed"), 1767225480, 1767225480);
fs.utimesSync(path.join(stageLzZir, "id.zir"), 1767225540, 1767225540);
fs.utimesSync(path.join(stageRoot, "lib/libzed/libzed.so"), 1767225600, 1767225600);
fs.utimesSync(path.join(stageRoot, "lib/libzed/.zed_meta"), 1767225600, 1767225600);

const stems = [
  "libzed_be_x64", "libzed_be_arm64", "libzed_be_riscv64", "libzed_be_wasm",
  "libzed_be_kintex7", "libzed_be_ptx", "libzed_be_spirv", "libzed_be_mcu",
  "libzed_os_linux", "libzed_os_macos", "libzed_os_windows", "libzed_os_wasi",
];
for (const s of stems) {
  fs.writeFileSync(path.join(stageBe, `${s}.so`), Buffer.from(`ZABI1_${s}`), { mode: 0o755 });
}

const env = { ...process.env, out: outDir, PWD: workRoot };
delete env.BASH_ENV;
execFileSync("bash", [installPath], { cwd: workRoot, env, stdio: "inherit" });
execFileSync("bash", [checkPath], { cwd: workRoot, env, stdio: "inherit" });

if (fs.existsSync(path.join(outDir, "bin/lib"))) throw new Error("forbidden bin/lib created");
for (const rtRel of ["lib/zed/rt/libzed_rt_pure.a", "lib/zed/rt/zed_start.o"]) {
  const rtPath = path.join(outDir, rtRel);
  const st = fs.statSync(rtPath);
  if (!st.isFile() || st.size === 0) throw new Error(`missing pure RT ${rtPath}`);
}
for (const s of stems) {
  const installedBe = path.join(outDir, "lib/zed/backends", `${s}.so`);
  const st = fs.statSync(installedBe);
  if (st.size === 0 || (st.mode & 0o100) === 0) throw new Error(`bad backend ${installedBe}`);
}

fs.unlinkSync(path.join(outDir, "lib/zed/backends/libzed_os_wasi.so"));
const neg = spawnSync("bash", [checkPath], { cwd: workRoot, env, encoding: "utf8" });
if (neg.status === 0) {
  console.error("installCheckPhase unexpectedly passed with missing backend");
  process.exit(1);
}
console.log("Simulated Nix installPhase + installCheckPhase (12/12 backends + negative missing check) passed");
NODEEOF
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
