#!/usr/bin/env node
// Unified audit regression test suite for:
//   PK1 (flake.nix), PK2/R6 (mise-asdf/bin/{install,list-all}), PK3/S4 (install.{sh,ps1}),
//   D1/D2/D3 (update_docs_site_release.sh, playground_wasm.js, 06-ports-capabilities-and-units.md),
//   R5 (build_pure_zed_release.sh), P1/P4/P5/P8/P9/P10/P11 (packaging, CI, wheels, hooks).

import assert from "node:assert/strict";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "../..");

function readRepo(relPath) {
  return fs.readFileSync(path.join(REPO_ROOT, relPath), "utf8");
}

function makeTempDir(prefix) {
  return fs.mkdtempSync(path.join(os.tmpdir(), prefix));
}

test("PK1: flake.nix uses pinned host bootstrap seed input and installs from staged bin dir", () => {
  const flake = readRepo("flake.nix");
  assert.match(flake, /bootstrapHashes\s*=\s*\{/);
  for (const target of ["x86_64-linux", "aarch64-linux", "x86_64-macos", "aarch64-macos"]) {
    assert.match(flake, new RegExp(`${target}\\s*=\\s*"[0-9a-f]{64}"`), `missing pinned sha256 for ${target}`);
  }
  assert.match(flake, /pkgs\.fetchurl\s*\{/);
  assert.match(flake, /--bootstrap-bin\s+"\$bootstrap_bin"/);
  assert.match(flake, /--bootstrap-sha256\s+"\$bootstrap_sha256"/);
  assert.match(flake, /stage_bin="\$PWD\/dist\/stage\/zedpl-\$\{releaseTag\}-\$\{targetId\}\/bin"/);
  assert.match(flake, /cp "\$stage_bin\/zedc" "\$out\/bin\/zedc"/);
  assert.match(flake, /for tool in zedi zedsh; do/);
});

test("PK2: mise-asdf/bin/install downloads to private temp file, checks curl & non-empty payload before exec", () => {
  const tmp = makeTempDir("zed-pk2-");
  try {
    const mockBin = path.join(tmp, "bin");
    const installPath = path.join(tmp, "install_out");
    fs.mkdirSync(mockBin, { recursive: true });
    fs.mkdirSync(installPath, { recursive: true });

    // Case 1: curl exits non-zero -> must fail closed.
    const failCurl = path.join(mockBin, "curl");
    fs.writeFileSync(failCurl, "#!/usr/bin/env sh\nexit 22\n", { mode: 0o755 });
    const resFail = spawnSync("sh", [path.join(REPO_ROOT, "packaging/mise-asdf/bin/install")], {
      env: {
        ...process.env,
        PATH: `${mockBin}:${process.env.PATH}`,
        ASDF_INSTALL_VERSION: "0.9.1",
        ASDF_INSTALL_PATH: installPath,
        ZED_INSTALLER_URL: "https://example.invalid/install.sh",
      },
      encoding: "utf8",
    });
    assert.notEqual(resFail.status, 0, "failing curl must abort install");

    // Case 2: curl succeeds but writes empty payload -> must fail closed.
    fs.writeFileSync(
      failCurl,
      '#!/usr/bin/env sh\nout=""\nwhile [ $# -gt 0 ]; do if [ "$1" = "-o" ]; then out="$2"; shift 2; else shift; fi; done\n: > "$out"\nexit 0\n',
      { mode: 0o755 }
    );
    const resEmpty = spawnSync("sh", [path.join(REPO_ROOT, "packaging/mise-asdf/bin/install")], {
      env: {
        ...process.env,
        PATH: `${mockBin}:${process.env.PATH}`,
        ASDF_INSTALL_VERSION: "0.9.1",
        ASDF_INSTALL_PATH: installPath,
        ZED_INSTALLER_URL: "https://example.invalid/install.sh",
      },
      encoding: "utf8",
    });
    assert.notEqual(resEmpty.status, 0, "empty installer payload must abort install");
    assert.match(resEmpty.stderr, /empty/i);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("R6: mise-asdf/bin/list-all follows GitHub Link pagination and parses JSON tags", () => {
  const tmp = makeTempDir("zed-r6-");
  try {
    const mockBin = path.join(tmp, "bin");
    fs.mkdirSync(mockBin, { recursive: true });
    const mockCurl = path.join(mockBin, "curl");
    fs.writeFileSync(
      mockCurl,
      `#!/usr/bin/env sh
hdr=""
out=""
url=""
while [ $# -gt 0 ]; do
  case "$1" in
    -D|--dump-header) hdr="$2"; shift 2 ;;
    -o) out="$2"; shift 2 ;;
    http://*|https://*) url="$1"; shift ;;
    *) shift ;;
  esac
done
case "$url" in
  *"page=2"*)
    printf 'HTTP/1.1 200 OK\\r\\n\\r\\n' > "$hdr"
    printf '[{"tag_name":"v0.10.0","draft":false},{"tag_name":"v0.9.1","draft":true}]' > "$out"
    ;;
  *)
    printf 'HTTP/1.1 200 OK\\r\\nLink: <https://api.github.com/repos/ZedPL/zedc/releases?per_page=100&page=2>; rel="next"\\r\\n\\r\\n' > "$hdr"
    printf '[{"tag_name":"v0.9.0","draft":false},{"tag_name":"v0.8.2","draft":false}]' > "$out"
    ;;
esac
`,
      { mode: 0o755 }
    );

    const res = spawnSync("sh", [path.join(REPO_ROOT, "packaging/mise-asdf/bin/list-all")], {
      env: {
        ...process.env,
        PATH: `${mockBin}:${process.env.PATH}`,
      },
      encoding: "utf8",
    });
    assert.equal(res.status, 0, `list-all failed: ${res.stderr}`);
    assert.deepEqual(res.stdout.trim().split(/\s+/), ["0.8.2", "0.9.0", "0.10.0"]);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("PK3 & S4: install.{sh,ps1} byte-identical with docs/site, pre-swap --version check, and PS1 PATH normalization", () => {
  assert.equal(readRepo("packaging/install.sh"), readRepo("docs/site/install.sh"));
  assert.equal(readRepo("packaging/install.ps1"), readRepo("docs/site/install.ps1"));

  const ps1 = readRepo("packaging/install.ps1");
  assert.match(ps1, /function Normalize-PathEntry/);
  assert.match(ps1, /\$Bins = @\("zedc\.exe", "zedi\.exe", "zedsh\.exe"\)/);
  assert.match(ps1, /\$ExitCode = \$LASTEXITCODE/);
  assert.match(ps1, /if \(\$null -eq \$ExitCode -or \$ExitCode -ne 0\)/);
  assert.match(ps1, /\[System\.StringComparison\]::OrdinalIgnoreCase/);

  // Behavioral check on install.sh: if zedsh --version fails in staging, existing install is untouched!
  const tmp = makeTempDir("zed-pk3-");
  try {
    const installDir = path.join(tmp, "dest");
    const serverDir = path.join(tmp, "server");
    const pkgRoot = path.join(tmp, "pkg");
    const target = `${process.arch === "arm64" ? "aarch64" : "x86_64"}-${process.platform === "darwin" ? "macos" : "linux"}`;
    const binDir = path.join(pkgRoot, `zedpl-v0.9.9-${target}`, "bin");
    fs.mkdirSync(installDir, { recursive: true });
    fs.mkdirSync(serverDir, { recursive: true });
    fs.mkdirSync(binDir, { recursive: true });

    // Pre-existing healthy installation.
    for (const bin of ["zedc", "zedi", "zedsh"]) {
      fs.writeFileSync(path.join(installDir, bin), `#!/usr/bin/env sh\necho "${bin} 0.9.0"\n`, { mode: 0o755 });
    }
    // Candidate archive where zedsh --version fails.
    fs.writeFileSync(path.join(binDir, "zedc"), '#!/usr/bin/env sh\necho "zedc 0.9.9"\n', { mode: 0o755 });
    fs.writeFileSync(path.join(binDir, "zedi"), '#!/usr/bin/env sh\necho "zedi 0.9.9"\n', { mode: 0o755 });
    fs.writeFileSync(path.join(binDir, "zedsh"), "#!/usr/bin/env sh\nexit 1\n", { mode: 0o755 });

    const archiveName = `zedpl-v0.9.9-${target}.tar.xz`;
    const archivePath = path.join(serverDir, archiveName);
    execFileSync("tar", ["-cJf", archivePath, "-C", pkgRoot, `zedpl-v0.9.9-${target}`]);
    const sha = crypto.createHash("sha256").update(fs.readFileSync(archivePath)).digest("hex");
    fs.writeFileSync(path.join(serverDir, "SHA256SUMS.txt"), `${sha}  ${archiveName}\n`);

    const res = spawnSync("sh", [path.join(REPO_ROOT, "packaging/install.sh")], {
      env: {
        ...process.env,
        ZED_VERSION: "v0.9.9",
        ZED_INSTALL_DIR: installDir,
        ZED_DOWNLOAD_BASE_URL: `file://${serverDir}`,
      },
      encoding: "utf8",
    });
    assert.notEqual(res.status, 0, "broken zedsh --version in staging must fail install.sh");
    assert.match(res.stderr, /pre-install verification failed for zedsh --version/i);
    assert.match(fs.readFileSync(path.join(installDir, "zedc"), "utf8"), /0\.9\.0/, "existing zedc must stay untouched");
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("D1, D2, D3: playground WASM 5-export + memory smoke check, staged site swap, and 06-ports doc <= 500L", async () => {
  // D1: import validatePlaygroundWasmArtifact directly and verify live wasm artifact.
  const bridgeUrl = pathToFileURL(path.join(REPO_ROOT, "docs/site/runtime/playground_wasm.js")).href;
  const { validatePlaygroundWasmArtifact } = await import(bridgeUrl);
  const wasmUrl = pathToFileURL(path.join(REPO_ROOT, "docs/site/wasm/zed_playground.wasm"));
  await validatePlaygroundWasmArtifact(wasmUrl);

  // D2: update_docs_site_release.sh stages API docs & WASM in temp dirs before swapping.
  const updater = readRepo("scripts/update_docs_site_release.sh");
  assert.match(updater, /API_STAGE="\$\(mktemp -d "\$SITE_DIR\/\.api-stage\.XXXXXX"\)"/);
  assert.match(updater, /validate_staged_api_docs/);
  assert.match(updater, /check_playground_abi/);

  // D3: 06-ports-capabilities-and-units.md is <= 500 lines and both hygiene + audit tests pass.
  const designDoc = readRepo("design/03-core-calculus-and-semantics/06-ports-capabilities-and-units.md");
  const lineCount = designDoc.split("\n").length - (designDoc.endsWith("\n") ? 1 : 0);
  assert.ok(lineCount <= 500, `06-ports-capabilities-and-units.md has ${lineCount} lines (> 500)`);

  const hygiene = spawnSync(process.execPath, [path.join(REPO_ROOT, "docs/site/runtime/test_design_hygiene.mjs")], {
    encoding: "utf8",
  });
  assert.equal(hygiene.status, 0, `test_design_hygiene failed: ${hygiene.stderr}`);
  const auditReg = spawnSync(process.execPath, [path.join(REPO_ROOT, "docs/site/runtime/test_audit_regressions.mjs")], {
    encoding: "utf8",
  });
  assert.equal(auditReg.status, 0, `test_audit_regressions failed: ${auditReg.stderr}`);
});

test("P1, P4, P5, P8, P9, R5: CI workflows, PyPI manylinux_2_34 wheels, npm launcher signals, and R5 version sync", async () => {
  const releaseYml = readRepo(".github/workflows/release.yml");
  assert.match(releaseYml, /pack_and_smoke_test_npm\.sh/);
  assert.match(releaseYml, /dist-npm-tarballs\//);
  assert.match(releaseYml, /publish_npm_tarballs\.sh/);
  assert.match(releaseYml, /skip-existing:\s*true/);

  const publishNpm = readRepo("packaging/npm/publish_npm_tarballs.sh");
  assert.match(publishNpm, /npm view "\$\{pkg\}@\$\{ver\}" version/);

  const crossYml = readRepo(".github/workflows/cross-os-isa-syscalls.yml");
  assert.match(crossYml, /schedule:\s*\n\s*-\s*cron:/);
  assert.match(crossYml, /pull_request:/);
  assert.match(crossYml, /zed\/backend\/\*\*/);
  assert.match(crossYml, /zed\/selfhost\/stage1_driver\/\*\*/);

  // P4: PyPI wheel builder uses manylinux_2_34 for both Linux architectures.
  const wheelsSrc = readRepo("packaging/pypi/build_wheels.mjs");
  assert.match(wheelsSrc, /manylinux_2_34_x86_64/);
  assert.match(wheelsSrc, /manylinux_2_34_aarch64/);
  assert.doesNotMatch(wheelsSrc, /manylinux2014|manylinux_2_17/);

  // P5: npm launcher uses spawn + SIGINT ignore + SIGTERM forwarding.
  const npmBuilder = readRepo("packaging/npm/build_npm_packages.mjs");
  assert.match(npmBuilder, /const \{ spawn \} = require\("node:child_process"\)/);
  assert.match(npmBuilder, /process\.on\("SIGINT"/);
  assert.match(npmBuilder, /process\.on\("SIGTERM"/);

  // R5: build_pure_zed_release.sh syncs validated version before stages & checks all 3 personas.
  const buildRel = readRepo("scripts/build_pure_zed_release.sh");
  assert.match(buildRel, /cmd_sync_version\(\)/);
  assert.match(buildRel, /Verifying multicall personas \(zedc, zedi, zedsh\)/);
  assert.match(buildRel, /run_tool "\$zedi" --version/);
  assert.match(buildRel, /run_tool "\$zedsh" --version/);
});

test("P10 & P11: postinstall ensures trailing newline and preremove only strips zedsh on 0/remove", () => {
  const tmp = makeTempDir("zed-p10-p11-");
  try {
    const shellsFile = path.join(tmp, "shells");
    // No trailing newline!
    fs.writeFileSync(shellsFile, "/bin/sh\n/bin/bash");

    const post = spawnSync("sh", [path.join(REPO_ROOT, "packaging/scripts/postinstall.sh")], {
      env: { ...process.env, ZED_SHELLS_FILE: shellsFile },
      encoding: "utf8",
    });
    assert.equal(post.status, 0, post.stderr);
    assert.equal(fs.readFileSync(shellsFile, "utf8"), "/bin/sh\n/bin/bash\n/usr/bin/zedsh\n");

    // P10: upgrade ($1 = 1 or "upgrade") must KEEP /usr/bin/zedsh.
    for (const arg of ["1", "upgrade"]) {
      const up = spawnSync("sh", [path.join(REPO_ROOT, "packaging/scripts/preremove.sh"), arg], {
        env: { ...process.env, ZED_SHELLS_FILE: shellsFile },
        encoding: "utf8",
      });
      assert.equal(up.status, 0, up.stderr);
      assert.match(fs.readFileSync(shellsFile, "utf8"), /\/usr\/bin\/zedsh/);
    }

    // P10: real uninstall ($1 = 0 or "remove") must REMOVE /usr/bin/zedsh.
    const rm0 = spawnSync("sh", [path.join(REPO_ROOT, "packaging/scripts/preremove.sh"), "0"], {
      env: { ...process.env, ZED_SHELLS_FILE: shellsFile },
      encoding: "utf8",
    });
    assert.equal(rm0.status, 0, rm0.stderr);
    assert.equal(fs.readFileSync(shellsFile, "utf8"), "/bin/sh\n/bin/bash\n");

    // Re-add and verify "remove" also strips it.
    execFileSync("sh", [path.join(REPO_ROOT, "packaging/scripts/postinstall.sh")], {
      env: { ...process.env, ZED_SHELLS_FILE: shellsFile },
    });
    const rmWord = spawnSync("sh", [path.join(REPO_ROOT, "packaging/scripts/preremove.sh"), "remove"], {
      env: { ...process.env, ZED_SHELLS_FILE: shellsFile },
      encoding: "utf8",
    });
    assert.equal(rmWord.status, 0, rmWord.stderr);
    assert.equal(fs.readFileSync(shellsFile, "utf8"), "/bin/sh\n/bin/bash\n");
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("macOS Hardened Runtime JIT entitlements signed in CI (zero xcode-tools on user Macs)", () => {
  const plistPath = path.join(REPO_ROOT, "packaging/macos/entitlements.plist");
  assert.ok(fs.existsSync(plistPath), "packaging/macos/entitlements.plist must exist");
  const plist = fs.readFileSync(plistPath, "utf8");
  assert.match(plist, /<key>com\.apple\.security\.cs\.allow-jit<\/key>\s*<true\/>/);
  assert.match(plist, /<key>com\.apple\.security\.cs\.allow-unsigned-executable-memory<\/key>\s*<true\/>/);
  assert.match(plist, /<key>com\.apple\.security\.cs\.disable-library-validation<\/key>\s*<true\/>/);

  const releaseYml = readRepo(".github/workflows/release.yml");
  assert.match(releaseYml, /for bin in zedc zedc-cross zedi zedsh; do[\s\S]*?codesign --force --options runtime --timestamp \\\n\s+--entitlements packaging\/macos\/entitlements\.plist/);
  assert.match(releaseYml, /codesign -d --entitlements :- "\$STAGE\/bin\/\$\{bin\}"/);
  assert.match(releaseYml, /com\.apple\.security\.cs\.allow-jit/);
  assert.match(releaseYml, /\$STAGE\/bin\/zedc\$\{EXT\}" run /);
  assert.match(releaseYml, /\$STAGE\/bin\/zedi\$\{EXT\}" -e /);
  assert.match(releaseYml, /\$STAGE\/bin\/zedsh\$\{EXT\}" -c /);

  // User-facing install.sh must NEVER depend on xcode-tools (codesign / codesign_allocate / xcode-select / xcrun / clang).
  const installSh = readRepo("packaging/install.sh");
  assert.doesNotMatch(installSh, /\b(codesign|codesign_allocate|xcode-select|xcrun|clang)\b/);

  // build_pure_zed_release.sh must sign Zero-C-Shim macOS Mach-O binaries with ad-hoc Hardened Runtime
  // JIT entitlements and verify LC_CODE_SIGNATURE WITHOUT requiring xcode-tools / codesign.
  const buildRel = readRepo("scripts/build_pure_zed_release.sh");
  assert.match(buildRel, /sign_macos_macho_adhoc_entitlements\(\)/);
  assert.match(
    buildRel,
    /x86_64-macos\|aarch64-macos\)[\s\S]*?chmod 0755 "\$out_exe"\n\s+sign_macos_macho_adhoc_entitlements "\$out_exe"\n\s+verify_zero_c_shim_release_macho "\$out_exe" "\$target_id"/,
  );
  assert.match(buildRel, /sign-macos-jit\)\s+sign_macos_macho_adhoc_entitlements "\$@"\s+;;/);
  assert.doesNotMatch(buildRel, /\bcodesign\b/);
});
