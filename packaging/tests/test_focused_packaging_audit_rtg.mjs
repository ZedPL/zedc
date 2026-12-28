#!/usr/bin/env node
// Focused Red-Then-Green regression suite for packaging audit residuals:
// - PK1 / P3: flake.nix installPhase 12 canonical backends + installCheckPhase executing all 4 personas
// - PK2: mise-asdf/bin/install version validation, truncated-before-main("$@") rejection,
//        empty bin dir rejection, and --version release identity verification
// - R6: mise-asdf/bin/list-all cross-origin Link rel="next" rejection (prevents Bearer token leak)
//       + whitespace/newline tag_name sanitization across JSON parsers (including POSIX awk fallback)
// - P4: verify_wheels.mjs rejects non-weak GLIBC_PRIVATE ELF dependency
// - P10: preremove.sh handles deb purge + preserves /etc/shells on all upgrade args + HUP/INT/TERM traps
import assert from "node:assert/strict";
import fs from "node:fs";
import fsp from "node:fs/promises";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { spawn, spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, "../..");

function runCmd(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, { stdio: ["ignore", "pipe", "pipe"], ...opts });
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (d) => { stdout += d.toString(); });
    child.stderr.on("data", (d) => { stderr += d.toString(); });
    child.on("error", reject);
    child.on("close", (status) => resolve({ status, stdout, stderr }));
  });
}

async function withServer(handler, fn) {
  const server = http.createServer(handler);
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  const { port } = server.address();
  try {
    return await fn(`http://127.0.0.1:${port}`);
  } finally {
    await new Promise((resolve) => server.close(resolve));
  }
}

// ============================================================================
// 1. PK1 & P3: flake.nix must run installCheckPhase executing all 4 standalone
//    personas and verifying version + 12 canonical backends + zero nested bin/lib
// ============================================================================
{
  const flakeTxt = await fsp.readFile(path.join(repoRoot, "flake.nix"), "utf8");
  assert.ok(flakeTxt.includes("doInstallCheck = true;"), "PK1: flake.nix must set doInstallCheck = true");
  assert.ok(flakeTxt.includes("installCheckPhase = ''"), "PK1: flake.nix must define installCheckPhase");
  for (const bin of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
    assert.ok(
      flakeTxt.includes(bin),
      `PK1: flake.nix must reference standalone binary ${bin}`,
    );
  }
  assert.ok(
    flakeTxt.includes('--version') && flakeTxt.includes('*"${version}"*'),
    "PK1: flake.nix installCheckPhase must verify --version matches ${version} on installed personas",
  );
  for (const stem of [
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
  ]) {
    assert.ok(flakeTxt.includes(stem), `PK1: flake.nix must verify canonical backend ${stem}`);
  }
  assert.ok(flakeTxt.includes("pkgs.autoPatchelfHook"), "P3: flake.nix must patch Linux bootstrap ELF via autoPatchelfHook");
  assert.ok(flakeTxt.includes("$out/lib/zed/rt/libzed_rt_pure.a"), "PK1: flake.nix must install pure-Zed libzed_rt_pure.a");
  assert.ok(flakeTxt.includes("$out/lib/zed/rt/zed_start.o"), "PK1: flake.nix must install pure-Zed zed_start.o");
  assert.ok(!flakeTxt.includes("$out/bin/lib"), "PK1: flake.nix must not reference forbidden $out/bin/lib");

  // Also execute the extracted installCheckPhase body in a bash sandbox against a fake $out
  // to prove it passes on valid 4-bin+12-backend outputs and fails closed on version mismatch!
  const checkMatch = flakeTxt.match(/installCheckPhase\s*=\s*''([\s\S]*?)'';/);
  assert.ok(checkMatch, "PK1: failed to extract installCheckPhase from flake.nix");
  const checkBody = checkMatch[1]
    .replaceAll("${version}", "0.9.0")
    .replaceAll("${if pkgs.stdenv.isDarwin then \".dylib\" else \".so\"}", ".so")
    .replaceAll("runHook preInstallCheck", ":")
    .replaceAll("runHook postInstallCheck", ":");

  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-pk1-check-"));
  try {
    const outDir = path.join(tmpDir, "out");
    await fsp.mkdir(path.join(outDir, "bin"), { recursive: true });
    await fsp.mkdir(path.join(outDir, "lib/zed/rt"), { recursive: true });
    await fsp.mkdir(path.join(outDir, "lib/zed/backends"), { recursive: true });
    await fsp.mkdir(path.join(outDir, "lib/libzed/src/core"), { recursive: true });
    await fsp.mkdir(path.join(outDir, "lib/libzed/zir/core"), { recursive: true });
    for (const tool of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
      await fsp.writeFile(path.join(outDir, "bin", tool), `#!/usr/bin/env sh\necho "${tool} 0.9.0"\n`, { mode: 0o755 });
    }
    await fsp.writeFile(path.join(outDir, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\n");
    await fsp.writeFile(path.join(outDir, "lib/zed/rt/zed_start.o"), "OBJ");
    for (const stem of [
      "libzed_be_x64", "libzed_be_arm64", "libzed_be_riscv64", "libzed_be_wasm",
      "libzed_be_kintex7", "libzed_be_ptx", "libzed_be_spirv", "libzed_be_mcu",
      "libzed_os_linux", "libzed_os_macos", "libzed_os_windows", "libzed_os_wasi",
    ]) {
      await fsp.writeFile(path.join(outDir, "lib/zed/backends", `${stem}.so`), "ELF", { mode: 0o755 });
    }
    await fsp.writeFile(path.join(outDir, "lib/libzed/src/core/id.zed"), "pub fn id(x: i64) -> i64 { return x; }\n");
    await fsp.writeFile(path.join(outDir, "lib/libzed/zir/core/id.zir"), "ZIR1 core/id\n");
    await fsp.writeFile(path.join(outDir, "lib/libzed/libzed.so"), "ZMET\x00\x01SO", { mode: 0o755 });
    await fsp.writeFile(
      path.join(outDir, "lib/libzed/.zed_meta"),
      "schema_version=libzed.meta/v1\nprofile=full-3tier\ntier3_lib=libzed.so\nmtime_src_epoch=1767225480\nmtime_zir_epoch=1767225540\nmtime_lib_epoch=1767225600\nmtime_meta_epoch=1767225600\n",
    );
    await fsp.utimes(path.join(outDir, "lib/libzed/src/core/id.zed"), 1767225480, 1767225480);
    await fsp.utimes(path.join(outDir, "lib/libzed/zir/core/id.zir"), 1767225540, 1767225540);
    await fsp.utimes(path.join(outDir, "lib/libzed/libzed.so"), 1767225600, 1767225600);
    await fsp.utimes(path.join(outDir, "lib/libzed/.zed_meta"), 1767225600, 1767225600);

    const rPass = await runCmd("bash", ["-euo", "pipefail", "-c", checkBody], {
      env: { ...process.env, out: outDir },
    });
    assert.equal(rPass.status, 0, `PK1: installCheckPhase should pass on valid output: ${rPass.stderr}`);

    // Mutate zedsh to print wrong version -> installCheckPhase MUST fail closed!
    await fsp.writeFile(path.join(outDir, "bin/zedsh"), '#!/usr/bin/env sh\necho "zedsh 0.8.9"\n', { mode: 0o755 });
    const rBadVer = await runCmd("bash", ["-euo", "pipefail", "-c", checkBody], {
      env: { ...process.env, out: outDir },
    });
    assert.notEqual(rBadVer.status, 0, "PK1: installCheckPhase must fail closed on version mismatch");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: 1. PK1/P3 flake.nix installCheckPhase verifies all 4 personas, version parity, and 12 backends");
}

// ============================================================================
// 2. PK2: mise-asdf/bin/install rejects bad versions, truncated-before-main,
//    empty bin dir, and wrong-version installed binaries
// ============================================================================
{
  const installBin = path.join(repoRoot, "packaging/mise-asdf/bin/install");
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-pk2-rtg-"));
  try {
    // Installer syntactically valid POSIX sh, defines main() { ... } but truncated before `main "$@"`!
    const truncAfterMain = [
      "#!/usr/bin/env sh",
      "set -eu",
      "main() {",
      '  mkdir -p "$ZED_INSTALL_DIR"',
      "}",
      "",
    ].join("\n");

    // Installer creates empty $ZED_INSTALL_DIR and installs nothing
    const emptyDirInstaller = [
      "#!/usr/bin/env sh",
      "set -eu",
      'mkdir -p "$ZED_INSTALL_DIR"',
      "",
    ].join("\n");

    // Installer writes binaries that report WRONG version (0.9.0 instead of requested 0.9.1)
    const wrongVerInstaller = [
      "#!/usr/bin/env sh",
      "set -eu",
      'mkdir -p "$ZED_INSTALL_DIR"',
      "for b in zedc zedc-cross zedi zedsh; do",
      '  printf "#!/usr/bin/env sh\\necho \\"%s 0.9.0\\"\\n" "$b" > "$ZED_INSTALL_DIR/$b"',
      '  chmod 0755 "$ZED_INSTALL_DIR/$b"',
      "done",
      "",
    ].join("\n");

    // Good installer matching requested $ZED_VERSION
    const goodInstaller = [
      "#!/usr/bin/env sh",
      "set -eu",
      'mkdir -p "$ZED_INSTALL_DIR"',
      "for b in zedc zedc-cross zedi zedsh; do",
      '  printf "#!/usr/bin/env sh\\necho \\"%s %s\\"\\n" "$b" "$ZED_VERSION" > "$ZED_INSTALL_DIR/$b"',
      '  chmod 0755 "$ZED_INSTALL_DIR/$b"',
      "done",
      "",
    ].join("\n");

    await withServer((req, res) => {
      if (req.url === "/trunc-main.sh") {
        res.writeHead(200);
        res.end(truncAfterMain);
      } else if (req.url === "/empty-dir.sh") {
        res.writeHead(200);
        res.end(emptyDirInstaller);
      } else if (req.url === "/wrong-ver.sh") {
        res.writeHead(200);
        res.end(wrongVerInstaller);
      } else if (req.url === "/good.sh") {
        res.writeHead(200);
        res.end(goodInstaller);
      } else {
        res.writeHead(404);
        res.end("not found");
      }
    }, async (baseUrl) => {
      // 2a. Invalid ASDF_INSTALL_VERSION values fail closed before downloading
      for (const badVer of ["v", "../0.9.1", "0.9.1;id", "0.9.1 foo"]) {
        const r = await runCmd(installBin, [], {
          env: {
            ...process.env,
            ASDF_INSTALL_VERSION: badVer,
            ASDF_INSTALL_PATH: path.join(tmpDir, "badver"),
            ZED_INSTALLER_URL: `${baseUrl}/good.sh`,
          },
        });
        assert.notEqual(r.status, 0, `PK2: must reject invalid ASDF_INSTALL_VERSION=${JSON.stringify(badVer)}`);
      }

      // 2b. Truncated-before-main("$@") script must fail closed even when bin/ already exists!
      const truncPath = path.join(tmpDir, "trunc_existing");
      await fsp.mkdir(path.join(truncPath, "bin"), { recursive: true });
      const rTruncMain = await runCmd(installBin, [], {
        env: {
          ...process.env,
          ASDF_INSTALL_VERSION: "0.9.1",
          ASDF_INSTALL_PATH: truncPath,
          ZED_INSTALLER_URL: `${baseUrl}/trunc-main.sh`,
        },
      });
      assert.notEqual(rTruncMain.status, 0, "PK2: must reject script defining main() without calling main \"$@\"");

      // 2c. Installer that leaves $ASDF_INSTALL_PATH/bin empty must fail closed!
      const rEmptyDir = await runCmd(installBin, [], {
        env: {
          ...process.env,
          ASDF_INSTALL_VERSION: "0.9.1",
          ASDF_INSTALL_PATH: path.join(tmpDir, "emptydir"),
          ZED_INSTALLER_URL: `${baseUrl}/empty-dir.sh`,
        },
      });
      assert.notEqual(rEmptyDir.status, 0, "PK2: must fail closed when installer creates empty bin dir");

      // 2d. Installed binaries reporting wrong version (0.9.0 vs requested 0.9.1) must fail closed!
      const rWrongVer = await runCmd(installBin, [], {
        env: {
          ...process.env,
          ASDF_INSTALL_VERSION: "0.9.1",
          ASDF_INSTALL_PATH: path.join(tmpDir, "wrongver"),
          ZED_INSTALLER_URL: `${baseUrl}/wrong-ver.sh`,
        },
      });
      assert.notEqual(rWrongVer.status, 0, "PK2: must fail closed when installed commands report wrong version");

      // 2e. Valid installer with matching version succeeds
      const rGood = await runCmd(installBin, [], {
        env: {
          ...process.env,
          ASDF_INSTALL_VERSION: "0.9.1",
          ASDF_INSTALL_PATH: path.join(tmpDir, "good"),
          ZED_INSTALLER_URL: `${baseUrl}/good.sh`,
        },
      });
      assert.equal(rGood.status, 0, `PK2: valid matching-version install failed: ${rGood.stderr}`);
    });
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: 2. PK2 mise-asdf/bin/install version validation, truncated-main, empty-bin & identity checks");
}

// ============================================================================
// 3. R6: mise-asdf/bin/list-all rejects cross-origin Link rel="next" (no Bearer
//    token leak) and rejects tags with embedded whitespace/newlines
// ============================================================================
{
  const listAllBin = path.join(repoRoot, "packaging/mise-asdf/bin/list-all");
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-r6-rtg-"));
  try {
    // 3a. Cross-origin HTTPS Link rel="next" MUST be rejected fail-closed before calling second host
    const fakeCurl = path.join(tmpDir, "curl");
    const callsLog = path.join(tmpDir, "curl_calls.log");
    await fsp.writeFile(
      fakeCurl,
      [
        "#!/usr/bin/env sh",
        'hdr=""',
        'out=""',
        'url=""',
        "while [ $# -gt 0 ]; do",
        '  case "$1" in',
        '    -D) hdr="$2"; shift 2 ;;',
        '    -o) out="$2"; shift 2 ;;',
        '    -H|--proto|--retry) shift 2 ;;',
        '    http://*|https://*) url="$1"; shift ;;',
        '    *) shift ;;',
        "  esac",
        "done",
        `printf '%s\\n' "$url" >> "${callsLog}"`,
        "printf 'HTTP/1.1 200 OK\\r\\nLink: <https://evil.example.invalid/releases?page=2>; rel=\"next\"\\r\\n\\r\\n' > \"$hdr\"",
        "printf '[{\"tag_name\":\"v0.9.1\",\"draft\":false}]\\n' > \"$out\"",
        "",
      ].join("\n"),
      { mode: 0o755 },
    );
    const rCrossOrigin = await runCmd(listAllBin, [], {
      env: {
        ...process.env,
        PATH: `${tmpDir}:${process.env.PATH}`,
        GH_TOKEN: "ghp_secret_should_never_leak",
        ZED_RELEASES_API_URL: "https://api.github.com/repos/ZedPL/zedc/releases",
      },
    });
    assert.notEqual(rCrossOrigin.status, 0, "R6: cross-origin HTTPS Link rel=next must fail closed");
    assert.equal(rCrossOrigin.stdout.trim(), "", "R6: cross-origin Link failure must emit empty stdout");
    const calls = (await fsp.readFile(callsLog, "utf8")).trim().split("\n");
    assert.equal(calls.length, 1, `R6: must never fetch cross-origin next URL, saw calls: ${JSON.stringify(calls)}`);

    // 3b. Tags containing embedded newline/whitespace must be ignored (never split into fake versions)
    await withServer((req, res) => {
      res.writeHead(200, { "Content-Type": "application/json" });
      res.end(JSON.stringify([
        { tag_name: "v0.9.1", draft: false },
        { tag_name: "v0.9.2\n9.9.9", draft: false },
        { tag_name: "v0.9.3 evil", draft: false },
      ]));
    }, async (baseUrl) => {
      const rSan = await runCmd(listAllBin, [], {
        env: { ...process.env, ZED_RELEASES_API_URL: `${baseUrl}/releases` },
      });
      assert.equal(rSan.status, 0, `R6: sanitized tag listing failed: ${rSan.stderr}`);
      assert.deepEqual(
        rSan.stdout.trim().split("\n"),
        ["0.9.1"],
        `R6: tags with whitespace/newlines must not inject fake versions, got: ${JSON.stringify(rSan.stdout)}`,
      );
    });
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: 3. R6 mise-asdf/bin/list-all rejects cross-origin Link rel=next & sanitizes whitespace tags");
}

// ============================================================================
// 4. P4: verify_wheels.mjs must reject non-weak GLIBC_PRIVATE ELF symbol needs
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-p4-rtg-"));
  try {
    const binRoot = path.join(tmpDir, "bins");
    const whlOut = path.join(tmpDir, "wheels");
    const fakeBin = path.join(tmpDir, "fake_tools");
    await fsp.mkdir(fakeBin, { recursive: true });

    const elfHeader = (eMachine) => {
      const b = Buffer.alloc(64, 0);
      b[0] = 0x7f; b[1] = 0x45; b[2] = 0x4c; b[3] = 0x46;
      b[4] = 2; b[5] = 1; b[6] = 1;
      b.writeUInt16LE(eMachine, 18);
      return b;
    };
    const targets = [
      { dir: "x86_64-linux", ext: "", dylibExt: ".so", elf: elfHeader(0x3e) },
      { dir: "aarch64-linux", ext: "", dylibExt: ".so", elf: elfHeader(0xb7) },
      { dir: "x86_64-macos", ext: "", dylibExt: ".dylib" },
      { dir: "aarch64-macos", ext: "", dylibExt: ".dylib" },
      { dir: "x86_64-windows", ext: ".exe", dylibExt: ".dll" },
      { dir: "aarch64-windows", ext: ".exe", dylibExt: ".dll" },
    ];
    for (const t of targets) {
      await fsp.mkdir(path.join(binRoot, t.dir, "bin"), { recursive: true });
      await fsp.mkdir(path.join(binRoot, t.dir, "lib/zed/rt"), { recursive: true });
      for (const b of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
        await fsp.writeFile(
          path.join(binRoot, t.dir, "bin", `${b}${t.ext}`),
          t.elf || Buffer.from(`BIN_${b}`),
          { mode: 0o755 },
        );
      }
      await fsp.writeFile(path.join(binRoot, t.dir, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\n");
      await fsp.writeFile(path.join(binRoot, t.dir, "lib/zed/rt/zed_start.o"), t.elf || Buffer.from("START_OBJ"));
    }
    const buildRes = spawnSync(
      process.execPath,
      [path.join(repoRoot, "packaging/pypi/build_wheels.mjs"), "0.9.1", binRoot, whlOut],
      { encoding: "utf8" },
    );
    assert.equal(buildRes.status, 0, `P4: build_wheels failed: ${buildRes.stderr}`);

    // Stub readelf returning non-weak GLIBC_PRIVATE
    await fsp.writeFile(
      path.join(fakeBin, "readelf"),
      [
        "#!/usr/bin/env sh",
        "cat <<'EOF'",
        "Version needs section '.gnu.version_r' contains 1 entry:",
        "  0x0000: Version: 1  File: libc.so.6  Cnt: 2",
        "  0x0010:   Name: GLIBC_2.34  Flags: none  Version: 2",
        "  0x0020:   Name: GLIBC_PRIVATE  Flags: none  Version: 3",
        "EOF",
        "",
      ].join("\n"),
      { mode: 0o755 },
    );

    const rPriv = spawnSync(
      process.execPath,
      [path.join(repoRoot, "packaging/pypi/verify_wheels.mjs"), "0.9.1", whlOut, "--require-elf"],
      { encoding: "utf8", env: { ...process.env, PATH: `${fakeBin}:${process.env.PATH}` } },
    );
    assert.notEqual(rPriv.status, 0, "P4: verify_wheels.mjs must reject non-weak GLIBC_PRIVATE");
    assert.match(rPriv.stderr, /GLIBC_PRIVATE/, "P4: expected GLIBC_PRIVATE diagnostic");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: 4. P4 verify_wheels.mjs rejects non-weak GLIBC_PRIVATE dependency");
}

// ============================================================================
// 5. P10: packaging/scripts/preremove.sh supports deb purge, preserves
//    /etc/shells on upgrade args, and installs HUP/INT/TERM signal traps
// ============================================================================
{
  const prePath = path.join(repoRoot, "packaging/scripts/preremove.sh");
  const preSrc = await fsp.readFile(prePath, "utf8");
  assert.ok(
    preSrc.includes("HUP") && preSrc.includes("INT") && preSrc.includes("TERM"),
    "P10: preremove.sh must install HUP/INT/TERM signal traps for temp file cleanup",
  );
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-p10-rtg-"));
  try {
    const shellsFile = path.join(tmpDir, "shells");
    await fsp.writeFile(shellsFile, "/bin/sh\n/usr/bin/zedsh\n", "utf8");
    for (const upgradeArg of ["1", "2", "upgrade", "failed-upgrade", "deconfigure", ""]) {
      const r = spawnSync("sh", [prePath, ...(upgradeArg ? [upgradeArg] : [])], {
        env: { ...process.env, ZED_SHELLS_FILE: shellsFile },
        encoding: "utf8",
      });
      assert.equal(r.status, 0, `P10: preremove.sh ${upgradeArg} failed: ${r.stderr}`);
      assert.equal(
        fs.readFileSync(shellsFile, "utf8"),
        "/bin/sh\n/usr/bin/zedsh\n",
        `P10: preremove.sh ${JSON.stringify(upgradeArg)} must preserve /usr/bin/zedsh`,
      );
    }
    const rPurge = spawnSync("sh", [prePath, "purge"], {
      env: { ...process.env, ZED_SHELLS_FILE: shellsFile },
      encoding: "utf8",
    });
    assert.equal(rPurge.status, 0, `P10: preremove.sh purge failed: ${rPurge.stderr}`);
    assert.equal(fs.readFileSync(shellsFile, "utf8"), "/bin/sh\n", "P10: preremove.sh purge must remove /usr/bin/zedsh");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: 5. P10 preremove.sh purge + upgrade preservation + signal traps");
}

console.log("ALL_FOCUSED_PACKAGING_AUDIT_RTG_TESTS_PASSED");
