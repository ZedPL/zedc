#!/usr/bin/env bash
# Comprehensive regression suite closing CLAUDE_AUDIT P2, P4-P16 & User Req #18 (Node 24 CI).
# Covers syntax validation, YAML/action SHA + Node 24 enforcement, and live empirical execution
# of P2, P4, P5, P6 (fail-closed deploy-docs-firebase refresh), P7 (strict @sha256 Arch image
# & dated archive), P8, P9, P10/P11 (/etc/shells), P12/P13/P15 (install.sh / install.ps1),
# P14 (Dockerfile, list-all, early RELEASE_NOTES), and P16 (signal traps & git auth hygiene).
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
TMP_ROOT="$(mktemp -d /tmp/30c_p2_p14_XXXXXX)"
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'rm -rf "$TMP_ROOT"' EXIT

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

pass() {
  echo "PASS: $*"
}

# ============================================================================
# 1. Syntax checks across all shell scripts, packaging JS/MJS, & CI YAML files
# ============================================================================
for f in \
  packaging/npm/pack_and_smoke_test_npm.sh \
  packaging/npm/publish_npm_tarballs.sh \
  packaging/omarchy/build_arch_packages.sh \
  packaging/omarchy/sync_omarchy_repo.sh \
  packaging/scripts/install_pinned_tool.sh \
  scripts/tests/test_p2_p14_packaging_regressions.sh; do
  bash -n "${REPO_ROOT}/${f}" || fail "bash -n failed for ${f}"
done

for f in \
  packaging/install.sh \
  docs/site/install.sh \
  packaging/mise-asdf/bin/install \
  packaging/mise-asdf/bin/list-all \
  packaging/scripts/postinstall.sh \
  packaging/scripts/preremove.sh; do
  sh -n "${REPO_ROOT}/${f}" || fail "sh -n failed for ${f}"
done

for f in \
  packaging/pypi/build_wheels.mjs \
  packaging/pypi/verify_wheels.mjs \
  packaging/npm/build_npm_packages.mjs \
  packaging/render_channel_manifests.mjs \
  packaging/tests/test_packaging_audit_p1_p14.mjs \
  packaging/tests/test_ci_supply_chain_p7_p8_p14.mjs \
  packaging/tests/test_mise_list_all_r6.mjs; do
  node --check "${REPO_ROOT}/${f}" || fail "node --check failed for ${f}"
done

ruby -ryaml - "${REPO_ROOT}" <<'RB'
repo = ARGV[0]
wf_paths = Dir.glob(File.join(repo, ".github/workflows/*.yml")).sort
raise "expected >=7 workflow files, found #{wf_paths.length}" unless wf_paths.length >= 7
sha_re = %r{\A[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@[0-9a-f]{40}\z}
legacy_node20_comment_re = /uses:\s*(?:actions\/(?:checkout|setup-node|cache|upload-artifact|download-artifact)@[^\n]*#\s*v[1-4]\b|actions\/attest-build-provenance@[^\n]*#\s*v[1-3]\b|docker\/(?:setup-qemu-action|setup-buildx-action|login-action)@[^\n]*#\s*v[1-3]\b|docker\/build-push-action@[^\n]*#\s*v[1-6]\b|azure\/login@[^\n]*#\s*v[1-2]\b|azure\/artifact-signing-action@[^\n]*#\s*v1\b)/

docs = {}
raws = {}
wf_paths.each do |p|
  name = File.basename(p)
  raw = File.read(p, encoding: "utf-8")
  doc = YAML.safe_load(raw, aliases: true)
  raise "invalid workflow YAML: #{name}" unless doc.is_a?(Hash) && doc.key?("jobs")
  docs[name] = doc
  raws[name] = raw

  # User Req #18: Node 24 enforcement + zero legacy Node 20 major tags
  env_val = (doc["env"] || {})["FORCE_JAVASCRIPT_ACTIONS_TO_NODE24"]
  raise "Node24: #{name} missing env.FORCE_JAVASCRIPT_ACTIONS_TO_NODE24: true" unless env_val.to_s == "true"
  raise "Node24: #{name} references legacy Node 20 action major" if legacy_node20_comment_re.match?(raw)

  doc["jobs"].each do |jname, job|
    juses = job["uses"]
    if juses.is_a?(String) && !juses.start_with?("./")
      raise "P7: unpinned job uses in #{name}:#{jname}: #{juses}" unless sha_re.match?(juses)
    end
    (job["steps"] || []).each do |step|
      suses = step["uses"]
      if suses.is_a?(String) && !suses.start_with?("./")
        raise "P7: unpinned step uses in #{name}:#{jname}: #{suses}" unless sha_re.match?(suses)
        if suses.start_with?("actions/setup-node@")
          nv = ((step["with"] || {})["node-version"] || "").to_s
          raise "Node24: #{name}:#{jname} setup-node expected 24, got #{nv}" unless nv == "24"
        end
      end
    end
  end

  # P16: Zero broken `trap ... EXIT INT TERM` and zero token-in-URL across all workflows
  raise "P16: broken trap in #{name}" if /trap\s+[^\n]*EXIT\s+INT\s+TERM/.match?(raw)
  if raw.include?("x-access-token:${") || raw.include?("x-access-token:$")
    raise "P16: token embedded in URL in #{name}"
  end
end

# Also validate packaging/setup-zed/action.yml
setup_zed = YAML.safe_load(File.read(File.join(repo, "packaging/setup-zed/action.yml"), encoding: "utf-8"), aliases: true)
raise "setup-zed action.yml must be composite" unless (setup_zed["runs"] || {})["using"] == "composite"

# P2: publish_omarchy permissions: contents: write in release.yml & publish-single-channel.yml
%w[release.yml publish-single-channel.yml].each do |wf|
  perms = docs[wf]["jobs"]["publish_omarchy"]["permissions"] || {}
  raise "P2: #{wf} publish_omarchy must set permissions.contents=write" unless perms["contents"] == "write"
end

# P6: deploy-docs-firebase.yml removes dead release trigger & fails closed on missing assets
ddf = docs["deploy-docs-firebase.yml"]
ddf_on = ddf["on"] || ddf[true]
raise "P6: deploy-docs-firebase.yml must not keep dead release trigger" if ddf_on.key?("release")
wd = ddf_on["workflow_dispatch"]
unless wd.is_a?(Hash) && (wd["inputs"] || {}).key?("release_tag")
  raise "P6: deploy-docs-firebase.yml must keep workflow_dispatch.inputs.release_tag"
end
raise "P6: cancel-in-progress must be false" unless (ddf["concurrency"] || {})["cancel-in-progress"] == false
raise "P6: dead github.event.release reference remains" if raws["deploy-docs-firebase.yml"].include?("github.event.release")
raise "P6: silent repo-staged fallback remains" if raws["deploy-docs-firebase.yml"].include?("falling back to repo-staged")

# P8: cross-os-isa-syscalls.yml triggers & dynamic version
cross = docs["cross-os-isa-syscalls.yml"]
cross_on = cross["on"] || cross[true]
sched = cross_on["schedule"]
raise "P8: missing nightly schedule" unless sched.is_a?(Array) && sched[0] && sched[0]["cron"]
pr_paths = (cross_on["pull_request"] || {})["paths"] || []
[
  "zed/backend/**",
  "zed/prelude/rt_core/**",
  "zed/selfhost/codegen/rt_zero_shim/**",
  "zed/selfhost/stage1_driver/**",
  "zed/selfhost/zedc_full/zero_shim_cli_bridge.zed",
  "zed/selfhost/tooling/py_migrated/tests_s2/**",
  "zed/selfhost/tooling/py_migrated/boot_gates/**",
].each do |req_p|
  raise "P8: pull_request paths missing #{req_p}" unless pr_paths.include?(req_p)
end
if pr_paths.any? { |p| p.include?("rt_shim") || p.include?("mcp_tty_bridge") }
  raise "P8: pull_request paths must not keep legacy C-shim paths: #{pr_paths.inspect}"
end
raise "P8: hardcoded v0.9.1 found" if raws["cross-os-isa-syscalls.yml"].include?("v0.9.1")
cnt = raws["cross-os-isa-syscalls.yml"].scan("scripts/build_pure_zed_release.sh resolve-tag").length
raise "P8: expected 3 resolve-tag calls, got #{cnt}" unless cnt == 3

# P9: PyPI skip-existing & idempotent npm script
pypi_steps = docs["release.yml"]["jobs"]["publish_pypi"]["steps"]
pypi_pub = pypi_steps.select { |s| s["uses"].to_s.start_with?("pypa/gh-action-pypi-publish@") }
unless !pypi_pub.empty? && (pypi_pub[0]["with"] || {})["skip-existing"] == true
  raise "P9: PyPI skip-existing must be true"
end
%w[release.yml publish-single-channel.yml].each do |wf|
  raise "P9: #{wf} must use publish_npm_tarballs.sh" unless raws[wf].include?("packaging/npm/publish_npm_tarballs.sh")
end

# P14: early RELEASE_NOTES check in both concurrent Step 1 jobs of release.yml
%w[cross_os_isa_qemu build].each do |jname|
  steps = docs["release.yml"]["jobs"][jname]["steps"]
  idx = steps.index { |s| s["run"].to_s.include?("docs/RELEASE_NOTES_${TAG_NAME}.md") } || -1
  raise "P14: release.yml:#{jname} must check docs/RELEASE_NOTES_${TAG_NAME}.md early (idx=#{idx})" unless idx > 0 && idx <= 2
end
RB
pass "Syntax, YAML, P2, P8, P9, P14, P16, and User Req #18 (Node 24 + 40-char SHA pinning)"

# ============================================================================
# 2. P6 empirical: extract and execute deploy-docs-firebase.yml refresh step
#    against mocked gh/git/update_docs_site_release.sh to prove fail-closed!
# ============================================================================
P6_DIR="${TMP_ROOT}/p6_sandbox"
mkdir -p "${P6_DIR}/mock_bin" "${P6_DIR}/work/scripts" "${P6_DIR}/work/docs/site/api" "${P6_DIR}/work/docs/site/wasm"

ruby -ryaml - "${REPO_ROOT}/.github/workflows/deploy-docs-firebase.yml" "${P6_DIR}/refresh_step.sh" <<'RB'
doc = YAML.safe_load(File.read(ARGV[0], encoding: "utf-8"), aliases: true)
step = doc["jobs"]["deploy"]["steps"].find { |s| s["run"].to_s.include?("scripts/update_docs_site_release.sh") }
raise "missing refresh step in deploy-docs-firebase.yml" unless step
File.write(ARGV[1], "#!/usr/bin/env bash\n" + step["run"])
RB
chmod +x "${P6_DIR}/refresh_step.sh"
bash -n "${P6_DIR}/refresh_step.sh" || fail "P6 extracted refresh step failed bash -n"

# Prepare a real valid release tarball + wasi wasm for positive & checksum tests
P6_FIX="${P6_DIR}/fixtures"
mkdir -p "${P6_FIX}/zedpl-v0.9.1-x86_64-linux/bin"
cat > "${P6_FIX}/zedpl-v0.9.1-x86_64-linux/bin/zedc" <<'EOF'
#!/usr/bin/env sh
echo "zedc 0.9.1"
EOF
chmod 0755 "${P6_FIX}/zedpl-v0.9.1-x86_64-linux/bin/zedc"
tar -cJf "${P6_FIX}/zedpl-v0.9.1-x86_64-linux.tar.xz" -C "${P6_FIX}" "zedpl-v0.9.1-x86_64-linux"
printf '\x00asm\x01\x00\x00\x00' > "${P6_FIX}/zedc-wasm32-wasi.wasm"
(
  cd "${P6_FIX}"
  sha256sum zedpl-v0.9.1-x86_64-linux.tar.xz zedc-wasm32-wasi.wasm > SHA256SUMS.txt
)

# Mock scripts/update_docs_site_release.sh that logs received args
cat > "${P6_DIR}/work/scripts/update_docs_site_release.sh" <<'EOF'
#!/usr/bin/env bash
printf '%s\n' "$*" > "${MOCK_UPDATE_LOG}"
EOF
chmod 0755 "${P6_DIR}/work/scripts/update_docs_site_release.sh"

# Mock gh CLI controlled by MOCK_GH_MODE
cat > "${P6_DIR}/mock_bin/gh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
if [ "${1:-}" = "api" ]; then
  case "${MOCK_GH_MODE:-empty}" in
    no_tag) exit 1 ;;
    *) echo "v0.9.1"; exit 0 ;;
  esac
fi
if [ "${1:-}" = "release" ] && [ "${2:-}" = "download" ]; then
  dir=""
  while [ $# -gt 0 ]; do
    if [ "$1" = "--dir" ]; then dir="$2"; shift 2; else shift; fi
  done
  case "${MOCK_GH_MODE:-empty}" in
    missing_all|sync_branch_only)
      exit 1
      ;;
    no_sums)
      cp "${P6_FIX}/zedpl-v0.9.1-x86_64-linux.tar.xz" "$dir/"
      exit 0
      ;;
    bad_sums)
      cp "${P6_FIX}/zedpl-v0.9.1-x86_64-linux.tar.xz" "$dir/"
      printf '%064d  zedpl-v0.9.1-x86_64-linux.tar.xz\n' 0 > "$dir/SHA256SUMS.txt"
      exit 0
      ;;
    zedc_only_no_wasm)
      cp "${P6_FIX}/zedpl-v0.9.1-x86_64-linux.tar.xz" "$dir/"
      cp "${P6_FIX}/SHA256SUMS.txt" "$dir/"
      exit 0
      ;;
    full_ok)
      cp "${P6_FIX}/zedpl-v0.9.1-x86_64-linux.tar.xz" "$dir/"
      cp "${P6_FIX}/zedc-wasm32-wasi.wasm" "$dir/"
      cp "${P6_FIX}/SHA256SUMS.txt" "$dir/"
      exit 0
      ;;
  esac
fi
exit 1
EOF
chmod 0755 "${P6_DIR}/mock_bin/gh"

# Mock git CLI controlled by MOCK_GIT_MODE
cat > "${P6_DIR}/mock_bin/git" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
if [ "${1:-}" = "ls-remote" ]; then
  exit 0
fi
if [ "${1:-}" = "fetch" ]; then
  if [ "${MOCK_GIT_MODE:-no_sync}" = "has_sync" ]; then
    exit 0
  fi
  exit 1
fi
if [ "${1:-}" = "checkout" ]; then
  printf '%s\n' "$*" >> "${MOCK_GIT_CHECKOUT_LOG}"
  exit 0
fi
exit 0
EOF
chmod 0755 "${P6_DIR}/mock_bin/git"

run_p6_case() {
  local gh_mode="$1" git_mode="$2" req_tag="$3"
  local log_upd="${P6_DIR}/update_${gh_mode}_${git_mode}.log"
  local log_co="${P6_DIR}/checkout_${gh_mode}_${git_mode}.log"
  rm -f "$log_upd" "$log_co"
  (
    cd "${P6_DIR}/work"
    PATH="${P6_DIR}/mock_bin:${PATH}" \
    REPO="ZedPL/zedc" \
    REQUESTED_TAG="$req_tag" \
    P6_FIX="${P6_FIX}" \
    MOCK_GH_MODE="$gh_mode" \
    MOCK_GIT_MODE="$git_mode" \
    MOCK_UPDATE_LOG="$log_upd" \
    MOCK_GIT_CHECKOUT_LOG="$log_co" \
      bash "${P6_DIR}/refresh_step.sh"
  )
}

for neg_case in "no_tag:no_sync:" "missing_all:no_sync:" "no_sums:no_sync:v0.9.1" "bad_sums:no_sync:v0.9.1" "zedc_only_no_wasm:no_sync:v0.9.1"; do
  IFS=":" read -r gm gitm rtag <<< "$neg_case"
  if run_p6_case "$gm" "$gitm" "$rtag" >"${P6_DIR}/out.txt" 2>"${P6_DIR}/err.txt"; then
    fail "P6 negative case (${neg_case}) unexpectedly succeeded!"
  fi
  [ ! -f "${P6_DIR}/update_${gm}_${gitm}.log" ] || fail "P6 negative case (${neg_case}) invoked update_docs_site_release.sh!"
done

run_p6_case "full_ok" "no_sync" "" >"${P6_DIR}/out_ok.txt" 2>"${P6_DIR}/err_ok.txt" \
  || fail "P6 full_ok failed: $(cat "${P6_DIR}/err_ok.txt")"
grep -q -- "--tag v0.9.1" "${P6_DIR}/update_full_ok_no_sync.log" || fail "P6 full_ok missing --tag v0.9.1"
grep -q -- "--zedc-bin " "${P6_DIR}/update_full_ok_no_sync.log" || fail "P6 full_ok missing --zedc-bin"
grep -q -- "--wasi-wasm " "${P6_DIR}/update_full_ok_no_sync.log" || fail "P6 full_ok missing --wasi-wasm"

run_p6_case "sync_branch_only" "has_sync" "v0.9.1" >"${P6_DIR}/out_sync.txt" 2>"${P6_DIR}/err_sync.txt" \
  || fail "P6 sync_branch_only failed: $(cat "${P6_DIR}/err_sync.txt")"
grep -q "origin/chore/docs-sync-v0.9.1 -- docs/site/api" "${P6_DIR}/checkout_sync_branch_only_has_sync.log" \
  || fail "P6 sync_branch_only did not pull docs/site/api"
grep -q "origin/chore/docs-sync-v0.9.1 -- docs/site/wasm" "${P6_DIR}/checkout_sync_branch_only_has_sync.log" \
  || fail "P6 sync_branch_only did not pull docs/site/wasm"
pass "P6 empirical deploy-docs-firebase.yml fail-closed release asset & sync-branch verification"

# ============================================================================
# 3. P7 empirical: build_arch_packages.sh requires full @sha256:<64-hex> digest
#    and pins dated Arch Linux Archive mirrorlist
# ============================================================================
P7_DIR="${TMP_ROOT}/p7_arch"
mkdir -p "${P7_DIR}/bundle" "${P7_DIR}/out" "${P7_DIR}/mock_bin"
DOCKER_LOG="${P7_DIR}/docker.log"
cat > "${P7_DIR}/mock_bin/docker" <<EOF
#!/usr/bin/env bash
printf '%s\n' "\$@" > "${DOCKER_LOG}"
exit 0
EOF
chmod 0755 "${P7_DIR}/mock_bin/docker"

HEX64="0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
for bad_ref in \
  "archlinux:latest" \
  "archlinux:latest@sha256:${HEX64}" \
  "localhost:5000/archlinux" \
  "archlinux:base-20261220" \
  "archlinux@sha256:deadbeef" \
  "@sha256:${HEX64}" \
  "archlinux"; do
  rm -f "${DOCKER_LOG}"
  if PATH="${P7_DIR}/mock_bin:${PATH}" ARCH_IMAGE_REF="${bad_ref}" \
    bash "${REPO_ROOT}/packaging/omarchy/build_arch_packages.sh" \
      --mode docker --tag v0.9.1 --bundle-dir "${P7_DIR}/bundle" --out-dir "${P7_DIR}/out" --license "${REPO_ROOT}/LICENSE" \
      >/dev/null 2>&1; then
    fail "P7: unpinned ARCH_IMAGE_REF=${bad_ref} should have failed closed"
  fi
  [ ! -e "${DOCKER_LOG}" ] || fail "P7: rejected ARCH_IMAGE_REF=${bad_ref} still invoked docker"
done

for bad_date in "2026-12-20" "latest" "../2026/12/20"; do
  rm -f "${DOCKER_LOG}"
  if PATH="${P7_DIR}/mock_bin:${PATH}" ARCH_ARCHIVE_DATE="${bad_date}" \
    bash "${REPO_ROOT}/packaging/omarchy/build_arch_packages.sh" \
      --mode docker --tag v0.9.1 --bundle-dir "${P7_DIR}/bundle" --out-dir "${P7_DIR}/out" --license "${REPO_ROOT}/LICENSE" \
      >/dev/null 2>&1; then
    fail "P7: invalid ARCH_ARCHIVE_DATE=${bad_date} should have failed closed"
  fi
  [ ! -e "${DOCKER_LOG}" ] || fail "P7: rejected ARCH_ARCHIVE_DATE=${bad_date} still invoked docker"
done

rm -f "${DOCKER_LOG}"
env -u ARCH_IMAGE_REF -u ARCH_ARCHIVE_DATE PATH="${P7_DIR}/mock_bin:${PATH}" \
  bash "${REPO_ROOT}/packaging/omarchy/build_arch_packages.sh" \
    --mode docker --tag v0.9.1 --bundle-dir "${P7_DIR}/bundle" --out-dir "${P7_DIR}/out" --license "${REPO_ROOT}/LICENSE" \
  >/dev/null 2>&1 || fail "P7: default pinned ARCH_IMAGE_REF failed"
grep -Eq 'archlinux:base-[0-9.]+@sha256:[0-9a-f]{64}' "${DOCKER_LOG}" || fail "P7: missing @sha256 digest in docker args"
grep -q 'https://archive.archlinux.org/repos/' "${DOCKER_LOG}" || fail "P7: missing dated Arch Linux Archive mirror"
grep -q 'pacman -Syu --noconfirm' "${DOCKER_LOG}" || fail "P7: missing pacman -Syu --noconfirm"

rm -f "${DOCKER_LOG}"
PATH="${P7_DIR}/mock_bin:${PATH}" ARCH_IMAGE_REF="localhost:5000/archlinux@sha256:${HEX64}" \
  bash "${REPO_ROOT}/packaging/omarchy/build_arch_packages.sh" \
    --mode docker --tag v0.9.1 --bundle-dir "${P7_DIR}/bundle" --out-dir "${P7_DIR}/out" --license "${REPO_ROOT}/LICENSE" \
  >/dev/null 2>&1 || fail "P7: localhost:5000/archlinux@sha256:... should succeed"
grep -q "localhost:5000/archlinux@sha256:${HEX64}" "${DOCKER_LOG}" || fail "P7: custom @sha256 image not passed to docker"
pass "P7 empirical build_arch_packages.sh @sha256:<64-hex> digest & dated Arch archive checks"

# ============================================================================
# 4. P4, P5, P9, P10/P11, P12/P13/P15, P14 targeted checks
# ============================================================================
# P4: manylinux_2_34 wheels
grep -q 'manylinux_2_34_x86_64' "${REPO_ROOT}/packaging/pypi/build_wheels.mjs" || fail "P4: missing manylinux_2_34_x86_64"
grep -q 'manylinux_2_34_aarch64' "${REPO_ROOT}/packaging/pypi/build_wheels.mjs" || fail "P4: missing manylinux_2_34_aarch64"
if grep -Eq 'manylinux_2_17|manylinux2014' "${REPO_ROOT}/packaging/pypi/build_wheels.mjs"; then
  fail "P4: stale manylinux_2_17/manylinux2014 tag in build_wheels.mjs"
fi

# P5: npm launcher uses spawn + SIGINT ignore + SIGTERM/SIGHUP forward
grep -q 'const { spawn } = require("node:child_process")' "${REPO_ROOT}/packaging/npm/build_npm_packages.mjs" || fail "P5: npm launcher must use spawn"
if grep -q 'spawnSync' "${REPO_ROOT}/packaging/npm/build_npm_packages.mjs"; then
  fail "P5: npm launcher must not use spawnSync"
fi
grep -q 'process.on("SIGINT", () => {})' "${REPO_ROOT}/packaging/npm/build_npm_packages.mjs" || fail "P5: npm launcher must ignore SIGINT"
grep -q 'forwardSignal("SIGTERM")' "${REPO_ROOT}/packaging/npm/build_npm_packages.mjs" || fail "P5: npm launcher must forward SIGTERM"
grep -q 'forwardSignal("SIGHUP")' "${REPO_ROOT}/packaging/npm/build_npm_packages.mjs" || fail "P5: npm launcher must forward SIGHUP"

# P10 & P11 empirical /etc/shells safety
SHELLS_FIX="${TMP_ROOT}/shells"
printf '/bin/sh\n/bin/fish' > "${SHELLS_FIX}"
ZED_SHELLS_FILE="${SHELLS_FIX}" sh "${REPO_ROOT}/packaging/scripts/postinstall.sh"
expected_shells="$(printf '/bin/sh\n/bin/fish\n/usr/bin/zedsh\n')"
actual_shells="$(cat "${SHELLS_FIX}")"
[ "${actual_shells}" = "${expected_shells}" ] || fail "P11: postinstall damaged /etc/shells without trailing LF"

ZED_SHELLS_FILE="${SHELLS_FIX}" sh "${REPO_ROOT}/packaging/scripts/preremove.sh" 1
[ "$(cat "${SHELLS_FIX}")" = "${expected_shells}" ] || fail "P10: rpm upgrade (\$1=1) removed /usr/bin/zedsh"
ZED_SHELLS_FILE="${SHELLS_FIX}" sh "${REPO_ROOT}/packaging/scripts/preremove.sh" upgrade
[ "$(cat "${SHELLS_FIX}")" = "${expected_shells}" ] || fail "P10: deb upgrade removed /usr/bin/zedsh"
ZED_SHELLS_FILE="${SHELLS_FIX}" sh "${REPO_ROOT}/packaging/scripts/preremove.sh" 0
[ "$(cat "${SHELLS_FIX}")" = "$(printf '/bin/sh\n/bin/fish\n')" ] || fail "P10: rpm uninstall (\$1=0) did not remove /usr/bin/zedsh"
ZED_SHELLS_FILE="${SHELLS_FIX}" sh "${REPO_ROOT}/packaging/scripts/postinstall.sh"
ZED_SHELLS_FILE="${SHELLS_FIX}" sh "${REPO_ROOT}/packaging/scripts/preremove.sh" remove
[ "$(cat "${SHELLS_FIX}")" = "$(printf '/bin/sh\n/bin/fish\n')" ] || fail "P10: deb remove did not remove /usr/bin/zedsh"

grep -q 'tail -c 1 /etc/shells | wc -l' "${REPO_ROOT}/packaging/Dockerfile" || fail "P11: Dockerfile missing /etc/shells newline guard"
grep -q 'tail -c 1 /etc/shells | wc -l' "${REPO_ROOT}/packaging/copr/zedpl.spec.tmpl" || fail "P11: COPR spec missing /etc/shells newline guard"

# P12, P13, P15: installer byte-identity & hardening
cmp -s "${REPO_ROOT}/packaging/install.sh" "${REPO_ROOT}/docs/site/install.sh" || fail "P12: install.sh out of sync with docs/site/install.sh"
cmp -s "${REPO_ROOT}/packaging/install.ps1" "${REPO_ROOT}/docs/site/install.ps1" || fail "P13: install.ps1 out of sync with docs/site/install.ps1"
grep -q 'need_cmd xz' "${REPO_ROOT}/packaging/install.sh" || fail "P12: install.sh missing need_cmd xz"
grep -q '^main() {' "${REPO_ROOT}/packaging/install.sh" || fail "P12: install.sh not wrapped in main()"
[ "$(tail -n 1 "${REPO_ROOT}/packaging/install.sh")" = 'main "$@"' ] || fail "P12: install.sh must end with main \"\$@\""
grep -q 'ZED_TMPDIR=' "${REPO_ROOT}/packaging/install.sh" || fail "P12: install.sh must use ZED_TMPDIR"
if grep -Eq '\bTMPDIR=' "${REPO_ROOT}/packaging/install.sh"; then
  fail "P12: install.sh overwrites TMPDIR"
fi
grep -q 'glibc 2.34' "${REPO_ROOT}/packaging/install.sh" || fail "P12: install.sh must mention glibc 2.34 on verification failure"
if grep -q 'atomic activation' "${REPO_ROOT}/packaging/install.sh"; then
  fail "P16: install.sh header still inaccurately claims atomic activation"
fi
grep -q 'DoNotExpandEnvironmentNames' "${REPO_ROOT}/packaging/install.ps1" || fail "P13/P15: install.ps1 missing DoNotExpandEnvironmentNames"
grep -q 'CreateSubKey("Environment")' "${REPO_ROOT}/packaging/install.ps1" || fail "P15: install.ps1 missing CreateSubKey(\"Environment\")"
grep -q '\$EnvKey.SetValue("Path", \$NewPath, \$WriteKind)' "${REPO_ROOT}/packaging/install.ps1" || fail "P15: install.ps1 must write Path via SetValue"
grep -q -- "-split ';'" "${REPO_ROOT}/packaging/install.ps1" || fail "P13: install.ps1 missing exact ';'-split PATH check"
if grep -q 'notlike "\*\$InstallDir\*"' "${REPO_ROOT}/packaging/install.ps1"; then
  fail "P13: install.ps1 still uses substring -notlike PATH check"
fi

# P14: Dockerfile no stale ZED_VERSION=0.0.1 default
if grep -q 'ZED_VERSION=0.0.1' "${REPO_ROOT}/packaging/Dockerfile"; then
  fail "P14: Dockerfile still defaults ZED_VERSION=0.0.1"
fi
grep -q 'test -n "\${ZED_VERSION}"' "${REPO_ROOT}/packaging/Dockerfile" || fail "P14: Dockerfile must require ZED_VERSION"

# P16: All packaging scripts using EXIT traps also install HUP/INT/TERM traps
for f in \
  packaging/install.sh \
  packaging/mise-asdf/bin/list-all \
  packaging/mise-asdf/bin/install \
  packaging/scripts/install_pinned_tool.sh \
  packaging/npm/pack_and_smoke_test_npm.sh \
  packaging/omarchy/build_arch_packages.sh \
  packaging/omarchy/sync_omarchy_repo.sh \
  packaging/setup-zed/action.yml; do
  grep -q "trap 'exit 129' HUP" "${REPO_ROOT}/${f}" || fail "P16: ${f} missing HUP trap"
  grep -q "trap 'exit 130' INT" "${REPO_ROOT}/${f}" || fail "P16: ${f} missing INT trap"
  grep -q "trap 'exit 143' TERM" "${REPO_ROOT}/${f}" || fail "P16: ${f} missing TERM trap"
done
pass "P4, P5, P10/P11, P12/P13/P15, P14, and P16 empirical & structural checks"

echo "ALL_P2_P14_PACKAGING_REGRESSIONS_PASSED"
