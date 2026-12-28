#!/usr/bin/env node
// Comprehensive Option-2 four-standalone-binary (`zedc`, `zedc-cross`, `zedi`, `zedsh`)
// & non-bin/lib libdir verification suite covering ALL 16 ZedPL packaging/installer channels,
// syntax/parser checks, branding, all 4 real standalone binaries (+ zedc.wasm/zedc-cross.wasm),
// all 12 orthogonal ZABI v1 backend/OS dynlibs, zero `ln -sf zedc` symlinks, and zero bin/lib.

import assert from "node:assert/strict";
import crypto from "node:crypto";
import fs from "node:fs";
import fsp from "node:fs/promises";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "../..");

const CANONICAL_BE_STEMS = [
  "libzed_be_x64",
  "libzed_be_arm64",
  "libzed_be_riscv64",
  "libzed_be_wasm",
  "libzed_be_kintex7",
  "libzed_be_ptx",
  "libzed_be_spirv",
  "libzed_be_mcu",
];
const CANONICAL_OS_STEMS = [
  "libzed_os_linux",
  "libzed_os_macos",
  "libzed_os_windows",
  "libzed_os_wasi",
];
const CANONICAL_12_STEMS = [...CANONICAL_BE_STEMS, ...CANONICAL_OS_STEMS];
assert.equal(CANONICAL_12_STEMS.length, 12);

const FOUR_BINS = ["zedc", "zedc-cross", "zedi", "zedsh"];
const NATIVE_PLATFORMS = [
  { dir: "x86_64-linux", ext: "", dylibExt: ".so", eMachine: 0x3e },
  { dir: "aarch64-linux", ext: "", dylibExt: ".so", eMachine: 0xb7 },
  { dir: "x86_64-macos", ext: "", dylibExt: ".dylib" },
  { dir: "aarch64-macos", ext: "", dylibExt: ".dylib" },
  { dir: "x86_64-windows", ext: ".exe", dylibExt: ".dll" },
  { dir: "aarch64-windows", ext: ".exe", dylibExt: ".dll" },
];

const HOST_OS = process.platform === "darwin" ? "macos" : "linux";
const HOST_ARCH = process.arch === "arm64" ? "aarch64" : "x86_64";
const HOST_TARGET = `${HOST_ARCH}-${HOST_OS}`;
const HOST_DYLIB_EXT = HOST_OS === "macos" ? ".dylib" : ".so";

function readRepo(relPath) {
  return fs.readFileSync(path.join(REPO_ROOT, relPath), "utf8");
}

function sha256Hex(buf) {
  return crypto.createHash("sha256").update(buf).digest("hex");
}

function walkFilesSync(dir) {
  const out = [];
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) out.push(...walkFilesSync(full));
    else out.push(full);
  }
  return out.sort();
}

function parseYaml(filePath) {
  const out = execFileSync(
    "ruby",
    ["-ryaml", "-rjson", "-e", "puts JSON.generate(YAML.safe_load(File.read(ARGV[0], encoding: 'utf-8'), aliases: true))", filePath],
    { encoding: "utf8" },
  );
  return JSON.parse(out);
}

function makeElfStub(eMachine, isShared = false) {
  const b = Buffer.alloc(64, 0);
  b[0] = 0x7f;
  b[1] = 0x45;
  b[2] = 0x4c;
  b[3] = 0x46;
  b[4] = 2; // ELF64
  b[5] = 1; // LE
  b[6] = 1; // EV_CURRENT
  b.writeUInt16LE(isShared ? 3 : 2, 16);
  b.writeUInt16LE(eMachine, 18);
  return b;
}

function runCmd(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, {
      cwd: opts.cwd,
      env: opts.env,
      stdio: ["ignore", "pipe", "pipe"],
    });
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (d) => {
      stdout += d.toString();
    });
    child.stderr.on("data", (d) => {
      stderr += d.toString();
    });
    child.on("error", reject);
    child.on("close", (status, signal) => resolve({ status, signal, stdout, stderr }));
  });
}

async function withServer(handler, fn) {
  const server = http.createServer(handler);
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  const { port } = server.address();
  const baseUrl = `http://127.0.0.1:${port}`;
  try {
    return await fn(baseUrl);
  } finally {
    await new Promise((resolve) => server.close(resolve));
  }
}

async function renderManifestsTo(tmpDir, version = "v0.9.1") {
  const sumsPath = path.join(tmpDir, "SHA256SUMS.txt");
  const ver = version.replace(/^v/, "");
  const lines = [
    `${"1".repeat(64)}  zedpl-v${ver}-x86_64-linux.tar.xz`,
    `${"2".repeat(64)}  zedpl-v${ver}-aarch64-linux.tar.xz`,
    `${"3".repeat(64)}  zedpl-v${ver}-x86_64-macos.tar.xz`,
    `${"4".repeat(64)}  zedpl-v${ver}-aarch64-macos.tar.xz`,
    `${"5".repeat(64)}  zedpl-v${ver}-x86_64-windows.zip`,
    `${"6".repeat(64)}  zedpl-v${ver}-aarch64-windows.zip`,
  ];
  await fsp.writeFile(sumsPath, lines.join("\n") + "\n", "utf8");
  const outDir = path.join(tmpDir, "rendered");
  execFileSync(
    "node",
    [path.join(REPO_ROOT, "packaging/render_channel_manifests.mjs"), version, sumsPath, outDir, "deadbeef"],
    { cwd: REPO_ROOT, stdio: "pipe" },
  );
  return outDir;
}

async function populateNativeExtracted(rootDir, { elfStubs = false } = {}) {
  for (const p of NATIVE_PLATFORMS) {
    const binDir = path.join(rootDir, p.dir, "bin");
    const rtDir = path.join(rootDir, p.dir, "lib/zed/rt");
    const beDir = path.join(rootDir, p.dir, "lib/zed/backends");
    await fsp.mkdir(binDir, { recursive: true });
    await fsp.mkdir(rtDir, { recursive: true });
    await fsp.mkdir(beDir, { recursive: true });
    for (const bin of FOUR_BINS) {
      let body;
      if (elfStubs && p.eMachine) {
        body = makeElfStub(p.eMachine, false);
      } else if (p.ext) {
        body = Buffer.from(`MZ_MOCK_${bin}_${p.dir}`);
      } else {
        body = Buffer.from(`#!/usr/bin/env sh\necho "${bin} 0.9.1"\n`);
      }
      await fsp.writeFile(path.join(binDir, `${bin}${p.ext}`), body, { mode: 0o755 });
    }
    await fsp.writeFile(path.join(rtDir, "libzed_rt_pure.a"), Buffer.from("!<arch>\nPURE_RT_091"));
    await fsp.writeFile(
      path.join(rtDir, "zed_start.o"),
      elfStubs && p.eMachine ? makeElfStub(p.eMachine, false) : Buffer.from("ZED_START_OBJ_091"),
    );
    for (const stem of CANONICAL_12_STEMS) {
      const data = elfStubs && p.eMachine
        ? makeElfStub(p.eMachine, true)
        : Buffer.from(`ZABI1_${stem}_${p.dir}`);
      await fsp.writeFile(path.join(beDir, `${stem}${p.dylibExt}`), data, { mode: 0o755 });
    }
  }
}

test("1. Syntax, parser, branding, and version-placeholder checks across ALL packaging/** files", async () => {
  const pkgRoot = path.join(REPO_ROOT, "packaging");
  const allPkgFiles = walkFilesSync(pkgRoot);
  assert.ok(allPkgFiles.length >= 30, `expected >= 30 files under packaging/, got ${allPkgFiles.length}`);

  // Branding & architectural hygiene: ZERO disallowed legacy branding, ZERO E_HOST_ONLY_COMPILER,
  // and ZERO `ln -sf? zedc` symlinks across non-test packaging manifests/scripts.
  const badBrandRe = new RegExp("zed" + "lang", "i");
  for (const full of allPkgFiles) {
    const rel = path.relative(REPO_ROOT, full);
    const txt = fs.readFileSync(full, "utf8");
    const lines = txt.split(/\r?\n/);
    for (let i = 0; i < lines.length; i++) {
      if (badBrandRe.test(lines[i]) && !/@ZedLang/i.test(lines[i])) {
        assert.fail(`Disallowed legacy branding in ${rel}:${i + 1}: ${lines[i]}`);
      }
    }
    if (!rel.startsWith("packaging/tests/") && rel !== "packaging/render_channel_manifests.mjs") {
      assert.ok(!txt.includes("E_HOST_ONLY_COMPILER"), `Disallowed E_HOST_ONLY_COMPILER in ${rel}`);
      assert.ok(!/\bln\s+-sf?\s+zedc\b/.test(txt), `Disallowed zedc symlink in ${rel}`);
    }
  }

  // Version placeholders: templates keep __VERSION__ (never bumped to hardcoded 0.9.1 yet).
  for (const rel of [
    "packaging/homebrew/zedpl.rb.tmpl",
    "packaging/scoop/zedpl.json.tmpl",
    "packaging/aur/PKGBUILD.tmpl",
    "packaging/omarchy/PKGBUILD.tmpl",
    "packaging/copr/zedpl.spec.tmpl",
    "packaging/chocolatey/zedpl.nuspec.tmpl",
    "packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl",
  ]) {
    const txt = readRepo(rel);
    assert.ok(txt.includes("__VERSION__"), `${rel} must retain __VERSION__ placeholder`);
  }
  execFileSync("bash", [path.join(REPO_ROOT, "scripts/build_pure_zed_release.sh"), "check-version-sync"], {
    stdio: "pipe",
  });

  // Shell syntax: sh -n for POSIX scripts, bash -n for bash scripts & hooks.
  for (const rel of [
    "packaging/install.sh",
    "packaging/mise-asdf/bin/install",
    "packaging/mise-asdf/bin/list-all",
    "packaging/scripts/postinstall.sh",
    "packaging/scripts/preremove.sh",
  ]) {
    execFileSync("sh", ["-n", path.join(REPO_ROOT, rel)], { stdio: "pipe" });
  }
  for (const rel of [
    "packaging/omarchy/build_arch_packages.sh",
    "packaging/omarchy/sync_omarchy_repo.sh",
    "packaging/npm/pack_and_smoke_test_npm.sh",
    "packaging/npm/publish_npm_tarballs.sh",
    "packaging/scripts/install_pinned_tool.sh",
    "packaging/mise-asdf/test_list_all.sh",
    "packaging/aur/zedpl-bin.install",
    "packaging/omarchy/zedpl-bin.install",
  ]) {
    execFileSync("bash", ["-n", path.join(REPO_ROOT, rel)], { stdio: "pipe" });
  }

  // Node --check across ALL .mjs files in packaging/**.
  const mjsFiles = allPkgFiles.filter((f) => f.endsWith(".mjs"));
  assert.ok(mjsFiles.length >= 7, `expected >= 7 .mjs files in packaging/, got ${mjsFiles.length}`);
  for (const f of mjsFiles) {
    execFileSync("node", ["--check", f], { stdio: "pipe" });
  }

  // JSON parse check on all static .json files in packaging/**.
  for (const f of allPkgFiles.filter((p) => p.endsWith(".json"))) {
    JSON.parse(fs.readFileSync(f, "utf8"));
  }

  // TOML syntax sanity check if any .toml exists in packaging/** (zero-Python).
  for (const f of allPkgFiles.filter((p) => p.endsWith(".toml"))) {
    const rawToml = fs.readFileSync(f, "utf8");
    assert.ok(rawToml.trim().length > 0, `empty TOML file: ${f}`);
  }

  // YAML parse checks + embedded bash syntax check in setup-zed/action.yml.
  const nfpm = parseYaml(path.join(REPO_ROOT, "packaging/nfpm.yaml"));
  assert.equal(nfpm.name, "zedpl");
  const action = parseYaml(path.join(REPO_ROOT, "packaging/setup-zed/action.yml"));
  assert.equal(action.runs.using, "composite");
  const unixStep = action.runs.steps.find((s) => s.shell === "bash");
  assert.ok(unixStep, "setup-zed/action.yml must have a bash step");
  const bashCheck = spawnSync("bash", ["-n"], { input: unixStep.run, encoding: "utf8" });
  assert.equal(bashCheck.status, 0, `setup-zed bash step failed bash -n: ${bashCheck.stderr}`);

  // Rendered manifest syntax checks (ruby -c, rpmspec --parse, bash -n, JSON.parse, XML ET.parse).
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-opt2-syntax-"));
  try {
    const out = await renderManifestsTo(tmpDir);
    if (fs.existsSync("/usr/bin/ruby")) {
      execFileSync("ruby", ["-c", path.join(out, "homebrew/Formula/zedpl.rb")], { stdio: "pipe" });
    }
    if (fs.existsSync("/usr/bin/rpmspec")) {
      execFileSync("rpmspec", ["--parse", path.join(out, "copr/zedpl.spec")], { stdio: "pipe" });
    }
    execFileSync("bash", ["-n", path.join(out, "aur/PKGBUILD")], { stdio: "pipe" });
    execFileSync("bash", ["-n", path.join(out, "omarchy/PKGBUILD")], { stdio: "pipe" });
    JSON.parse(await fsp.readFile(path.join(out, "scoop/bucket/zedpl.json"), "utf8"));
    JSON.parse(await fsp.readFile(path.join(out, "omarchy/.omarchy/package.json"), "utf8"));
    if (fs.existsSync("/usr/bin/xmllint")) {
      execFileSync("xmllint", ["--noout", path.join(out, "chocolatey/zedpl.nuspec")], { stdio: "pipe" });
    } else {
      const nuspecXml = await fsp.readFile(path.join(out, "chocolatey/zedpl.nuspec"), "utf8");
      assert.match(nuspecXml, /<\?xml\b[^>]*\?>/, "nuspec missing XML declaration");
      assert.match(nuspecXml, /<package\b[^>]*>[\s\S]*<\/package>/, "nuspec missing balanced <package> element");
      assert.match(nuspecXml, /<metadata\b[^>]*>[\s\S]*<\/metadata>/, "nuspec missing balanced <metadata> element");
    }
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
});

test("2. All 16 channels enforce 4 binaries, 12 canonical backends, exact idiomatic libdir, and zero bin/lib", async () => {
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-opt2-ch16-"));
  try {
    const rendered = await renderManifestsTo(tmpDir);

    // Ch 1: GitHub Releases tarballs/zips + WASM bundle (zedc.wasm, zedc-cross.wasm, 12 libzed_*.wasm)
    const buildRel = readRepo("scripts/build_pure_zed_release.sh");
    for (const stem of CANONICAL_12_STEMS) {
      assert.ok(buildRel.includes(stem), `Ch1 build_pure_zed_release.sh missing canonical stem ${stem}`);
    }
    assert.ok(buildRel.includes("bin/zedc.wasm") && buildRel.includes("bin/zedc-cross.wasm"), "Ch1 missing WASM two-binary bundle");
    assert.ok(buildRel.includes("refusing to stage backend dynlibs under bin/lib/zed/backends"), "Ch1 missing bin/lib guard");

    // Ch 2: Docker / GHCR OCI (packaging/Dockerfile)
    const dockerTxt = readRepo("packaging/Dockerfile");
    assert.ok(!dockerTxt.includes("zedc-cross*"), "Ch2 Dockerfile must not use silent zedc-cross* wildcard");
    for (const b of FOUR_BINS) {
      assert.ok(dockerTxt.includes(`COPY dist/oci/\${TARGETARCH}/${b} /usr/local/bin/${b}`), `Ch2 Dockerfile missing explicit COPY for ${b}`);
    }
    assert.ok(dockerTxt.includes("COPY dist/oci/${TARGETARCH}/lib/zed/ /usr/local/lib/zed/"), "Ch2 Dockerfile missing lib/zed/ COPY");
    assert.ok(dockerTxt.includes("/usr/local/lib/zed/rt/libzed_rt_pure.a"), "Ch2 Dockerfile missing libzed_rt_pure.a verification");
    assert.ok(dockerTxt.includes("/usr/local/lib/zed/rt/zed_start.o"), "Ch2 Dockerfile missing zed_start.o verification");
    for (const stem of CANONICAL_12_STEMS) {
      assert.ok(dockerTxt.includes(stem), `Ch2 Dockerfile missing canonical backend verification for ${stem}`);
    }
    assert.ok(!dockerTxt.includes("/usr/local/bin/lib"), "Ch2 Dockerfile must never reference /usr/local/bin/lib");

    // Ch 3: Homebrew formula (packaging/homebrew/zedpl.rb.tmpl)
    const brewTxt = await fsp.readFile(path.join(rendered, "homebrew/Formula/zedpl.rb"), "utf8");
    assert.ok(!brewTxt.includes('if File.exist?("bin/zedc-cross")'), "Ch3 Homebrew must install zedc-cross unconditionally");
    for (const b of FOUR_BINS) {
      assert.ok(brewTxt.includes(`bin.install "bin/${b}"`), `Ch3 Homebrew missing bin.install for ${b}`);
      assert.ok(brewTxt.includes(`#{bin}/${b} --version`), `Ch3 Homebrew test block missing ${b} --version`);
    }
    assert.ok(brewTxt.includes('(lib/"zed/backends").install'), "Ch3 Homebrew missing lib/zed/backends install");
    for (const stem of CANONICAL_12_STEMS) {
      assert.ok(brewTxt.includes(stem), `Ch3 Homebrew missing canonical backend ${stem}`);
    }
    assert.ok(!/bin\/lib/i.test(brewTxt), "Ch3 Homebrew must never reference bin/lib");

    // Ch 4: Scoop bucket (packaging/scoop/zedpl.json.tmpl)
    const scoop = JSON.parse(await fsp.readFile(path.join(rendered, "scoop/bucket/zedpl.json"), "utf8"));
    assert.deepEqual(
      scoop.bin,
      ["bin\\zedc.exe", "bin\\zedc-cross.exe", "bin\\zedi.exe", "bin\\zedsh.exe"],
      "Ch4 Scoop must shim all 4 .exe binaries",
    );
    assert.equal(scoop.architecture["64bit"].extract_dir, "zedpl-v0.9.1-x86_64-windows");
    assert.equal(scoop.architecture.arm64.extract_dir, "zedpl-v0.9.1-aarch64-windows");
    assert.ok(scoop.notes.includes("lib\\zed\\backends"), "Ch4 Scoop must document sibling lib\\zed\\backends");
    assert.ok(!JSON.stringify(scoop).includes("bin\\\\lib"), "Ch4 Scoop must never reference bin\\lib");

    // Ch 5: Universal POSIX installer (packaging/install.sh == docs/site/install.sh)
    const instSh = readRepo("packaging/install.sh");
    assert.equal(instSh, readRepo("docs/site/install.sh"), "Ch5 packaging/install.sh must match docs/site/install.sh");
    assert.ok(instSh.includes('DEFAULT_BACKENDS_DIR="${PREFIX_DIR}/lib/zed/backends"'), "Ch5 install.sh must resolve sibling lib/zed/backends");

    // Ch 6: Universal Windows installer (packaging/install.ps1 == docs/site/install.ps1)
    const instPs1 = readRepo("packaging/install.ps1");
    assert.equal(instPs1, readRepo("docs/site/install.ps1"), "Ch6 packaging/install.ps1 must match docs/site/install.ps1");
    for (const b of FOUR_BINS) {
      assert.ok(instPs1.includes(`${b}.exe`), `Ch6 install.ps1 missing ${b}.exe`);
    }
    assert.ok(instPs1.includes('Join-Path $PrefixDir "lib\\zed\\backends"'), "Ch6 install.ps1 must resolve sibling lib\\zed\\backends");
    assert.ok(!instPs1.includes('Join-Path $InstallDir "lib\\zed\\backends"'), "Ch6 install.ps1 must never join lib under InstallDir/bin");

    // Ch 7: GitHub Actions (packaging/setup-zed/action.yml)
    const actionRaw = readRepo("packaging/setup-zed/action.yml");
    const actionYaml = parseYaml(path.join(REPO_ROOT, "packaging/setup-zed/action.yml"));
    const unixStep = actionYaml.runs.steps.find((s) => s.shell === "bash");
    const winStep = actionYaml.runs.steps.find((s) => s.shell === "pwsh");
    assert.ok(unixStep.env.ZED_LIB_DIR.endsWith("/zedpl/lib/zed/backends"), "Ch7 Unix ZED_LIB_DIR must end with /zedpl/lib/zed/backends");
    assert.ok(winStep.env.ZED_LIB_DIR.endsWith("\\zedpl\\lib\\zed\\backends"), "Ch7 Windows ZED_LIB_DIR must end with \\zedpl\\lib\\zed\\backends");
    for (const stem of CANONICAL_12_STEMS) {
      assert.ok(unixStep.run.includes(stem), `Ch7 setup-zed Unix step missing canonical backend ${stem}`);
      assert.ok(winStep.run.includes(stem), `Ch7 setup-zed Windows step missing canonical backend ${stem}`);
    }
    assert.ok(!actionRaw.includes("bin/lib") && !actionRaw.includes("bin\\lib"), "Ch7 setup-zed must never reference bin/lib");

    // Ch 8: mise / asdf plugin (packaging/mise-asdf/bin/install)
    const miseInstall = readRepo("packaging/mise-asdf/bin/install");
    assert.ok(miseInstall.includes('DEFAULT_BACKENDS_DIR="${NORM_INSTALL_PATH}/lib/zed/backends"'), "Ch8 mise-asdf missing sibling lib/zed/backends");
    for (const stem of CANONICAL_12_STEMS) {
      assert.ok(miseInstall.includes(stem), `Ch8 mise-asdf missing canonical backend ${stem}`);
    }

    // Ch 9: WinGet (.github/workflows/release.yml publish_winget)
    const releaseYml = readRepo(".github/workflows/release.yml");
    assert.ok(releaseYml.includes("publish_winget:") && releaseYml.includes("identifier: ZedPL.Zed"), "Ch9 WinGet job missing");
    assert.ok(releaseYml.includes("zedpl-v.*-windows\\.zip$"), "Ch9 WinGet regex missing Windows zip");

    // Ch 10: Arch / AUR / Omarchy PKGBUILDs + build_arch_packages.sh
    for (const rel of ["aur/PKGBUILD", "omarchy/PKGBUILD"]) {
      const txt = await fsp.readFile(path.join(rendered, rel), "utf8");
      assert.ok(!txt.includes('if [ -e "${srcdir}/${dir}/bin/zedc-cross" ]'), `Ch10 ${rel} must install zedc-cross unconditionally`);
      assert.ok(!/\bln\s+-sf?\s+zedc\b/.test(txt), `Ch10 ${rel} must install 4 real standalone binaries (zero ln -sf zedc symlinks)`);
      for (const b of FOUR_BINS) {
        assert.ok(txt.includes(b), `Ch10 ${rel} missing standalone binary ${b}`);
      }
      assert.ok(txt.includes('/usr/lib/zed/backends'), `Ch10 ${rel} missing /usr/lib/zed/backends`);
      for (const stem of CANONICAL_12_STEMS) {
        assert.ok(txt.includes(stem), `Ch10 ${rel} missing canonical backend ${stem}`);
      }
      assert.ok(!/usr\/bin\/lib|bin\/lib/.test(txt), `Ch10 ${rel} must never reference bin/lib`);
    }

    // Ch 11: Fedora / RHEL / EPEL COPR RPM spec (packaging/copr/zedpl.spec.tmpl)
    const coprSpec = await fsp.readFile(path.join(rendered, "copr/zedpl.spec"), "utf8");
    assert.ok(!/\bln\s+-sf?\s+zedc\b/.test(coprSpec), "Ch11 COPR must install 4 real standalone binaries (zero ln -sf zedc symlinks)");
    for (const b of FOUR_BINS) {
      assert.ok(
        coprSpec.includes(`install -m 0755 "\${DIR}/bin/${b}" %{buildroot}%{_bindir}/${b}`),
        `Ch11 COPR must install standalone ${b} binary`,
      );
    }
    for (const stem of CANONICAL_12_STEMS) {
      assert.ok(coprSpec.includes(stem), `Ch11 COPR spec missing canonical backend ${stem}`);
    }
    assert.ok(!/bin\/lib|_bindir\}\/lib/.test(coprSpec), "Ch11 COPR spec must never reference bin/lib");
    if (fs.existsSync("/usr/bin/rpmspec")) {
      const expanded = execFileSync("rpmspec", ["--parse", path.join(rendered, "copr/zedpl.spec")], { encoding: "utf8" });
      for (const b of FOUR_BINS) {
        assert.ok(expanded.includes(`/usr/bin/${b}`), `Ch11 rpmspec expanded output missing /usr/bin/${b}`);
      }
      assert.ok(
        expanded.includes("/usr/lib64/zed/backends") || expanded.includes("/usr/lib/zed/backends"),
        "Ch11 rpmspec expanded output missing /usr/lib64/zed/backends",
      );
    }

    // Ch 12: Debian/APT .deb & RPM .rpm (packaging/nfpm.yaml)
    const nfpm = parseYaml(path.join(REPO_ROOT, "packaging/nfpm.yaml"));
    for (const b of FOUR_BINS) {
      assert.ok(nfpm.contents.some((c) => c.dst === `/usr/bin/${b}`), `Ch12 nfpm.yaml missing /usr/bin/${b}`);
    }
    assert.ok(
      nfpm.contents.some((c) => c.dst === "/usr/lib/zed/rt/libzed_rt_pure.a"),
      "Ch12 nfpm.yaml missing /usr/lib/zed/rt/libzed_rt_pure.a",
    );
    assert.ok(
      nfpm.contents.some((c) => c.dst === "/usr/lib/zed/rt/zed_start.o"),
      "Ch12 nfpm.yaml missing /usr/lib/zed/rt/zed_start.o",
    );
    assert.ok(
      nfpm.contents.some((c) => c.packager === "deb" && c.dst === "/usr/lib/zed/backends/"),
      "Ch12 nfpm.yaml missing DEB /usr/lib/zed/backends/",
    );
    assert.ok(
      nfpm.contents.some((c) => c.packager === "rpm" && c.dst === "/usr/lib64/zed/backends/"),
      "Ch12 nfpm.yaml missing RPM /usr/lib64/zed/backends/",
    );
    assert.ok(!nfpm.contents.some((c) => /bin\/lib/i.test(c.dst || "")), "Ch12 nfpm.yaml must never output bin/lib");

    // Ch 13 & Ch 14: npm & PyPI builders checked live in tests 4 & 5 below.

    // Ch 15: Chocolatey (packaging/chocolatey/zedpl.nuspec.tmpl + chocolateyinstall.ps1.tmpl)
    const chocoPs1 = await fsp.readFile(path.join(rendered, "chocolatey/tools/chocolateyinstall.ps1"), "utf8");
    for (const b of FOUR_BINS) {
      assert.ok(chocoPs1.includes(`'${b}.exe'`), `Ch15 Chocolatey install missing required ${b}.exe`);
    }
    for (const stem of CANONICAL_12_STEMS) {
      assert.ok(chocoPs1.includes(`'${stem}'`), `Ch15 Chocolatey install missing canonical backend ${stem}`);
    }
    assert.ok(chocoPs1.includes("lib\\zed\\backends"), "Ch15 Chocolatey install missing lib\\zed\\backends");
    assert.ok(chocoPs1.includes("Join-Path $binDir 'lib'"), "Ch15 Chocolatey install must reject nested bin/lib");

    // Ch 16: Nix Flake (flake.nix) + VS Code publish tools
    const flake = readRepo("flake.nix");
    for (const tok of [
      "$out/bin/zedc",
      "$out/bin/zedc-cross",
      "$out/lib/zed/rt/libzed_rt_pure.a",
      "$out/lib/zed/rt/zed_start.o",
      "$out/lib/zed/backends",
      "zedc-cross = {",
    ]) {
      assert.ok(flake.includes(tok), `Ch16 flake.nix missing ${tok}`);
    }
    assert.ok(!/\bln\s+-sf?\s+zedc\b/.test(flake), "Ch16 flake.nix must install 4 real standalone binaries (zero ln -s zedc)");
    assert.ok(!flake.includes("$out/bin/lib"), "Ch16 flake.nix must never reference $out/bin/lib");
    const vscePkg = JSON.parse(readRepo("packaging/vscode-publish-tools/package.json"));
    assert.ok(vscePkg.devDependencies["@vscode/vsce"] && vscePkg.devDependencies.ovsx);
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
});

test("3. Live fail-closed negative controls: install.sh (12 backends + trailing ///), mise-asdf (bin/lib & missing 1/12), AUR/Omarchy PKGBUILD & build_arch_packages.sh", async () => {
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-opt2-unix-"));
  try {
    const ver = "v0.9.1";
    const archiveName = `zedpl-${ver}-${HOST_TARGET}.tar.xz`;
    const installerBytes = await fsp.readFile(path.join(REPO_ROOT, "packaging/install.sh"));
    const installerSha = sha256Hex(installerBytes);

    async function makeArchive(sub, stems, { includeCross = true } = {}) {
      const root = path.join(tmpDir, sub);
      const top = path.join(root, `zedpl-${ver}-${HOST_TARGET}`);
      await fsp.mkdir(path.join(top, "bin"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/rt"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/backends"), { recursive: true });
      const bins = includeCross ? FOUR_BINS : ["zedc", "zedi", "zedsh"];
      for (const b of bins) {
        await fsp.writeFile(path.join(top, "bin", b), `#!/usr/bin/env sh\necho "${b} 0.9.1"\n`, { mode: 0o755 });
      }
      await fsp.writeFile(path.join(top, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\n");
      await fsp.writeFile(path.join(top, "lib/zed/rt/zed_start.o"), "ZED_START_OBJ_091");
      for (const s of stems) {
        await fsp.writeFile(path.join(top, `lib/zed/backends/${s}${HOST_DYLIB_EXT}`), `ZABI1_${s}`, { mode: 0o755 });
      }
      const arc = path.join(tmpDir, `${sub}.tar.xz`);
      execFileSync("tar", ["-cJf", arc, "-C", root, `zedpl-${ver}-${HOST_TARGET}`]);
      return fsp.readFile(arc);
    }

    const fullArc = await makeArchive("full12", CANONICAL_12_STEMS);
    const missingOneArc = await makeArchive("miss1", CANONICAL_12_STEMS.slice(0, 11));

    await withServer((req, res) => {
      if (req.url === "/install.sh") {
        res.writeHead(200);
        res.end(installerBytes);
      } else if (req.url === `/full/${archiveName}`) {
        res.writeHead(200);
        res.end(fullArc);
      } else if (req.url === "/full/SHA256SUMS.txt") {
        res.writeHead(200);
        res.end(`${sha256Hex(fullArc)}  ${archiveName}\n`);
      } else if (req.url === `/miss1/${archiveName}`) {
        res.writeHead(200);
        res.end(missingOneArc);
      } else if (req.url === "/miss1/SHA256SUMS.txt") {
        res.writeHead(200);
        res.end(`${sha256Hex(missingOneArc)}  ${archiveName}\n`);
      } else {
        res.writeHead(404);
        res.end("not found");
      }
    }, async (baseUrl) => {
      // 3a. install.sh with trailing slashes installs all 4 bins + all 12 backends, ZERO bin/lib.
      const homeDir = path.join(tmpDir, "home_inst");
      const rInst = await runCmd("sh", [path.join(REPO_ROOT, "packaging/install.sh")], {
        env: {
          ...process.env,
          HOME: homeDir,
          ZED_VERSION: ver,
          ZED_INSTALL_DIR: `${homeDir}/.local/bin///`,
          ZED_DOWNLOAD_BASE_URL: `${baseUrl}/full`,
          ZED_REQUIRE_CROSS: "1",
          ZED_REQUIRE_PURE_RT: "1",
          ZED_REQUIRE_BACKENDS: "1",
        },
      });
      assert.equal(rInst.status, 0, `install.sh failed: ${rInst.stderr}`);
      for (const b of FOUR_BINS) {
        assert.equal(
          execFileSync(path.join(homeDir, ".local/bin", b), ["--version"], { encoding: "utf8" }).trim(),
          `${b} 0.9.1`,
        );
      }
      assert.equal(
        await fsp.readFile(path.join(homeDir, ".local/lib/zed/rt/libzed_rt_pure.a"), "utf8"),
        "!<arch>\n",
      );
      assert.equal(
        await fsp.readFile(path.join(homeDir, ".local/lib/zed/rt/zed_start.o"), "utf8"),
        "ZED_START_OBJ_091",
      );
      for (const stem of CANONICAL_12_STEMS) {
        assert.equal(
          await fsp.readFile(path.join(homeDir, `.local/lib/zed/backends/${stem}${HOST_DYLIB_EXT}`), "utf8"),
          `ZABI1_${stem}`,
        );
      }
      await assert.rejects(() => fsp.access(path.join(homeDir, ".local/bin/lib")));

      // 3b. mise-asdf fails closed when ZED_LIB_DIR points inside bin/lib!
      const miseBadLib = await runCmd(path.join(REPO_ROOT, "packaging/mise-asdf/bin/install"), [], {
        env: {
          ...process.env,
          ASDF_INSTALL_VERSION: "0.9.1",
          ASDF_INSTALL_PATH: path.join(tmpDir, "mise_badlib"),
          ZED_INSTALLER_URL: `${baseUrl}/install.sh`,
          ZED_INSTALLER_SHA256: installerSha,
          ZED_DOWNLOAD_BASE_URL: `${baseUrl}/full`,
          ZED_LIB_DIR: path.join(tmpDir, "mise_badlib/bin/lib/zed/backends"),
        },
      });
      assert.notEqual(miseBadLib.status, 0, "mise-asdf must reject forbidden bin/lib ZED_LIB_DIR");
      assert.match(miseBadLib.stderr, /bin\/lib/i);

      // 3c. mise-asdf fails closed when 1 of 12 canonical backends is missing under ZED_REQUIRE_BACKENDS=1!
      const miseMiss1 = await runCmd(path.join(REPO_ROOT, "packaging/mise-asdf/bin/install"), [], {
        env: {
          ...process.env,
          ASDF_INSTALL_VERSION: "0.9.1",
          ASDF_INSTALL_PATH: path.join(tmpDir, "mise_miss1"),
          ZED_INSTALLER_URL: `${baseUrl}/install.sh`,
          ZED_INSTALLER_SHA256: installerSha,
          ZED_DOWNLOAD_BASE_URL: `${baseUrl}/miss1`,
          ZED_REQUIRE_CROSS: "1",
          ZED_REQUIRE_BACKENDS: "1",
        },
      });
      assert.notEqual(miseMiss1.status, 0, "mise-asdf must fail closed when 1 of 12 backends is missing");
      assert.match(miseMiss1.stderr, /libzed_os_wasi/);
    });

    // 3d. AUR & Omarchy PKGBUILD package() install 4 real standalone binaries and fail closed on
    //     missing 1/12 backend, symlinked zedi, or missing zedc-cross!
    const rendered = await renderManifestsTo(tmpDir);
    for (const rel of ["aur/PKGBUILD", "omarchy/PKGBUILD"]) {
      const pkgbuildPath = path.join(rendered, rel);
      const srcMiss = path.join(tmpDir, `src_miss_${rel.replace("/", "_")}`);
      const pkgMiss = path.join(tmpDir, `pkg_miss_${rel.replace("/", "_")}`);
      const top = path.join(srcMiss, "zedpl-v0.9.1-x86_64-linux");
      await fsp.mkdir(path.join(top, "bin"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/rt"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/backends"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/libzed/src/core"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/libzed/zir/core"), { recursive: true });
      await fsp.writeFile(path.join(top, "bin/zedc"), "ZEDC", { mode: 0o755 });
      await fsp.writeFile(path.join(top, "bin/zedc-cross"), "CROSS", { mode: 0o755 });
      await fsp.writeFile(path.join(top, "bin/zedi"), "ZEDI", { mode: 0o755 });
      await fsp.writeFile(path.join(top, "bin/zedsh"), "ZEDSH", { mode: 0o755 });
      await fsp.writeFile(path.join(top, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\n");
      await fsp.writeFile(path.join(top, "lib/zed/rt/zed_start.o"), "START_OBJ");
      await fsp.writeFile(path.join(top, "lib/libzed/src/core/id.zed"), "pub fn id(x: i64) -> i64 { return x; }\n");
      await fsp.writeFile(path.join(top, "lib/libzed/zir/core/id.zir"), "ZIR1 core/id\n");
      await fsp.writeFile(path.join(top, "lib/libzed/libzed.so"), "ZMET\x00\x01SO", { mode: 0o755 });
      await fsp.writeFile(
        path.join(top, "lib/libzed/.zed_meta"),
        "schema_version=libzed.meta/v1\nprofile=full-3tier\ntier3_lib=libzed.so\nmtime_src_epoch=1767225480\nmtime_zir_epoch=1767225540\nmtime_lib_epoch=1767225600\nmtime_meta_epoch=1767225600\n",
      );
      await fsp.utimes(path.join(top, "lib/libzed/src/core/id.zed"), 1767225480, 1767225480);
      await fsp.utimes(path.join(top, "lib/libzed/zir/core/id.zir"), 1767225540, 1767225540);
      await fsp.utimes(path.join(top, "lib/libzed/libzed.so"), 1767225600, 1767225600);
      await fsp.utimes(path.join(top, "lib/libzed/.zed_meta"), 1767225600, 1767225600);
      await fsp.writeFile(path.join(top, "LICENSE"), "MIT\n");
      // Stage only 11 of 12 backends
      for (const stem of CANONICAL_12_STEMS.slice(0, 11)) {
        await fsp.writeFile(path.join(top, `lib/zed/backends/${stem}.so`), "SO", { mode: 0o755 });
      }
      const rMissBe = await runCmd("bash", [
        "-euo", "pipefail", "-c",
        'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package',
        "_", pkgbuildPath, srcMiss, pkgMiss,
      ]);
      assert.notEqual(rMissBe.status, 0, `${rel} package() must fail closed when 1 of 12 backends is missing`);

      // Add 12th backend -> positive run installs 4 genuinely separate non-symlink binaries!
      await fsp.writeFile(path.join(top, `lib/zed/backends/${CANONICAL_12_STEMS[11]}.so`), "SO", { mode: 0o755 });
      const pkgOk = `${pkgMiss}_ok`;
      const rOk = await runCmd("bash", [
        "-euo", "pipefail", "-c",
        'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package',
        "_", pkgbuildPath, srcMiss, pkgOk,
      ]);
      assert.equal(rOk.status, 0, `${rel} package() failed with 4 real standalone binaries: ${rOk.stderr}`);
      for (const [b, body] of [["zedc", "ZEDC"], ["zedc-cross", "CROSS"], ["zedi", "ZEDI"], ["zedsh", "ZEDSH"]]) {
        const dst = path.join(pkgOk, "usr/bin", b);
        const st = await fsp.lstat(dst);
        assert.ok(st.isFile() && !st.isSymbolicLink(), `${rel} must install ${b} as a real standalone file, not a symlink`);
        assert.equal(await fsp.readFile(dst, "utf8"), body);
      }

      // Replace zedi with symlink -> must fail closed!
      await fsp.rm(path.join(top, "bin/zedi"));
      await fsp.symlink("zedc", path.join(top, "bin/zedi"));
      const rSymZedi = await runCmd("bash", [
        "-euo", "pipefail", "-c",
        'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package',
        "_", pkgbuildPath, srcMiss, `${pkgMiss}_symzedi`,
      ]);
      assert.notEqual(rSymZedi.status, 0, `${rel} package() must fail closed when zedi is a symlink`);

      // Restore zedi and remove zedc-cross -> must also fail closed!
      await fsp.rm(path.join(top, "bin/zedi"));
      await fsp.writeFile(path.join(top, "bin/zedi"), "ZEDI", { mode: 0o755 });
      await fsp.rm(path.join(top, "bin/zedc-cross"));
      const rMissCross = await runCmd("bash", [
        "-euo", "pipefail", "-c",
        'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package',
        "_", pkgbuildPath, srcMiss, `${pkgMiss}_nocross`,
      ]);
      assert.notEqual(rMissCross.status, 0, `${rel} package() must fail closed when zedc-cross is missing`);
    }

    // 3e. build_arch_packages.sh fails closed on missing 1/12 backend, symlinked zedi, AND forbidden src/bin/lib!
    const archBundle = path.join(tmpDir, "arch_neg_bundle");
    await fsp.cp(rendered, path.join(archBundle, "dist-channels"), { recursive: true });
    await populateNativeExtracted(path.join(archBundle, "extracted"));

    // Positive check: built Arch .pkg.tar.zst contains 4 regular non-symlink binaries
    const archOkOut = path.join(tmpDir, "arch_ok_out");
    const rArchOk = await runCmd("bash", [
      path.join(REPO_ROOT, "packaging/omarchy/build_arch_packages.sh"),
      "--mode", "local", "--require-pure-rt", "--require-cross", "--require-backends",
      "--tag", "v0.9.1", "--bundle-dir", archBundle, "--out-dir", archOkOut,
      "--license", path.join(REPO_ROOT, "LICENSE"),
    ]);
    assert.equal(rArchOk.status, 0, `build_arch_packages.sh positive run failed: ${rArchOk.stderr}`);
    for (const arch of ["x86_64", "aarch64"]) {
      const pkgFile = path.join(archOkOut, arch, `zedpl-bin-0.9.1-1-${arch}.pkg.tar.zst`);
      const listing = execFileSync("tar", ["--zstd", "-tvf", pkgFile], { encoding: "utf8" });
      for (const b of FOUR_BINS) {
        assert.match(
          listing,
          new RegExp(`^-rwxr-xr-x .*usr/bin/${b}$`, "m"),
          `Arch ${arch} pkg must contain standalone executable usr/bin/${b}`,
        );
      }
      assert.ok(!listing.includes("usr/bin/zedi ->"), `Arch ${arch} pkg must not symlink zedi`);
      assert.ok(!listing.includes("usr/bin/zedsh ->"), `Arch ${arch} pkg must not symlink zedsh`);
    }

    // Replace zedi with symlink -> must fail closed!
    const zediPath = path.join(archBundle, "extracted/x86_64-linux/bin/zedi");
    const zediOrig = await fsp.readFile(zediPath);
    await fsp.rm(zediPath);
    await fsp.symlink("zedc", zediPath);
    const rArchSym = await runCmd("bash", [
      path.join(REPO_ROOT, "packaging/omarchy/build_arch_packages.sh"),
      "--mode", "local", "--require-pure-rt", "--require-cross", "--require-backends",
      "--tag", "v0.9.1", "--bundle-dir", archBundle, "--out-dir", path.join(tmpDir, "arch_sym_out"),
      "--license", path.join(REPO_ROOT, "LICENSE"),
    ]);
    assert.notEqual(rArchSym.status, 0, "build_arch_packages.sh must fail closed when zedi is a symlink");
    await fsp.rm(zediPath);
    await fsp.writeFile(zediPath, zediOrig, { mode: 0o755 });

    // Remove 1 backend from x86_64-linux -> --require-backends must fail closed!
    await fsp.rm(path.join(archBundle, "extracted/x86_64-linux/lib/zed/backends/libzed_os_wasi.so"));
    const rArchMiss = await runCmd("bash", [
      path.join(REPO_ROOT, "packaging/omarchy/build_arch_packages.sh"),
      "--mode", "local", "--require-pure-rt", "--require-cross", "--require-backends",
      "--tag", "v0.9.1", "--bundle-dir", archBundle, "--out-dir", path.join(tmpDir, "arch_miss_out"),
      "--license", path.join(REPO_ROOT, "LICENSE"),
    ]);
    assert.notEqual(rArchMiss.status, 0, "build_arch_packages.sh --require-backends must fail closed when 1 of 12 backends is missing");
    assert.match(rArchMiss.stderr, /libzed_os_wasi\.so/);

    // Restore 12th backend and inject forbidden src/bin/lib -> must ALWAYS fail closed!
    await fsp.writeFile(path.join(archBundle, "extracted/x86_64-linux/lib/zed/backends/libzed_os_wasi.so"), "RESTORED", { mode: 0o755 });
    await fsp.mkdir(path.join(archBundle, "extracted/x86_64-linux/bin/lib/zed/backends"), { recursive: true });
    const rArchBinLib = await runCmd("bash", [
      path.join(REPO_ROOT, "packaging/omarchy/build_arch_packages.sh"),
      "--mode", "local",
      "--tag", "v0.9.1", "--bundle-dir", archBundle, "--out-dir", path.join(tmpDir, "arch_binlib_out"),
      "--license", path.join(REPO_ROOT, "LICENSE"),
    ]);
    assert.notEqual(rArchBinLib.status, 0, "build_arch_packages.sh must ALWAYS fail closed on forbidden src/bin/lib");
    assert.match(rArchBinLib.stderr, /bin\/lib/i);
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
});

test("4. npm (@zedpl/cli + 6 platform packages): 4 bins + 12 backends, fail-closed on missing 1/12, wrong ext, or bin/lib", async () => {
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-opt2-npm-"));
  try {
    const extracted = path.join(tmpDir, "extracted");
    await populateNativeExtracted(extracted);

    // Positive: pack + smoke test all 6 platform packages with all 12 backends
    const outNpm = path.join(tmpDir, "dist-npm");
    const outTgz = path.join(tmpDir, "dist-tgz");
    const rOk = await runCmd("bash", [
      path.join(REPO_ROOT, "packaging/npm/pack_and_smoke_test_npm.sh"),
      "v0.9.1", extracted, outNpm, outTgz,
      "--require-pure-rt", "--require-cross", "--require-backends",
    ]);
    assert.equal(rOk.status, 0, `npm pack+smoke failed: ${rOk.stderr}`);

    // Inspect ALL 6 platform tarballs for all 4 binaries, all 12 backends, and zero bin/lib!
    const platTgzs = (await fsp.readdir(path.join(outTgz, "platforms"))).filter((f) => f.endsWith(".tgz")).sort();
    assert.equal(platTgzs.length, 6, `expected 6 platform tarballs, got ${platTgzs.length}`);
    for (const tgz of platTgzs) {
      const listing = execFileSync("tar", ["-tzf", path.join(outTgz, "platforms", tgz)], { encoding: "utf8" });
      const lines = listing.trim().split("\n");
      const isWin = tgz.includes("win32");
      const isMac = tgz.includes("darwin");
      const ext = isWin ? ".exe" : "";
      const dext = isWin ? ".dll" : isMac ? ".dylib" : ".so";
      for (const b of FOUR_BINS) {
        assert.ok(lines.includes(`package/bin/${b}${ext}`), `${tgz} missing package/bin/${b}${ext}`);
      }
      for (const stem of CANONICAL_12_STEMS) {
        assert.ok(lines.includes(`package/lib/zed/backends/${stem}${dext}`), `${tgz} missing ${stem}${dext}`);
      }
      assert.ok(!lines.some((l) => /^package\/bin\/lib(\/|$)/.test(l)), `${tgz} contains forbidden package/bin/lib`);
    }

    // Negative 4a: missing 1 of 12 backends fails --require-backends
    const missRoot = path.join(tmpDir, "ext_miss1");
    await fsp.cp(extracted, missRoot, { recursive: true });
    await fsp.rm(path.join(missRoot, "aarch64-macos/lib/zed/backends/libzed_be_kintex7.dylib"));
    const rMiss = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/npm/build_npm_packages.mjs"),
      "v0.9.1", missRoot, path.join(tmpDir, "out_miss1"), "--require-backends",
    ]);
    assert.notEqual(rMiss.status, 0, "build_npm_packages must fail closed when 1 of 12 backends is missing");
    assert.match(rMiss.stderr, /libzed_be_kintex7\.dylib/);

    // Negative 4b: wrong dylib extension (.dll in linux pkg) fails closed
    const badExtRoot = path.join(tmpDir, "ext_badext");
    await fsp.cp(extracted, badExtRoot, { recursive: true });
    await fsp.writeFile(path.join(badExtRoot, "x86_64-linux/lib/zed/backends/libzed_be_wrong.dll"), "WRONG");
    const rBadExt = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/npm/build_npm_packages.mjs"),
      "v0.9.1", badExtRoot, path.join(tmpDir, "out_badext"),
    ]);
    assert.notEqual(rBadExt.status, 0, "build_npm_packages must reject wrong dylib extension");

    // Negative 4c: forbidden bin/lib in extracted input fails closed
    const binLibRoot = path.join(tmpDir, "ext_binlib");
    await fsp.cp(extracted, binLibRoot, { recursive: true });
    await fsp.mkdir(path.join(binLibRoot, "x86_64-windows/bin/lib/zed/backends"), { recursive: true });
    const rBinLib = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/npm/build_npm_packages.mjs"),
      "v0.9.1", binLibRoot, path.join(tmpDir, "out_binlib"),
    ]);
    assert.notEqual(rBinLib.status, 0, "build_npm_packages must fail closed on forbidden bin/lib");
    assert.match(rBinLib.stderr, /bin\/lib/i);
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
});

test("5. PyPI native wheels (6 wheels): 4 bins + 12 backends, fail-closed on missing 1/12, wrong ext, and bin/lib or scripts/lib smuggling", async () => {
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-opt2-pypi-"));
  try {
    const extracted = path.join(tmpDir, "extracted");
    await populateNativeExtracted(extracted, { elfStubs: true });

    const outPypi = path.join(tmpDir, "dist-pypi");
    const rBuild = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/build_wheels.mjs"),
      "v0.9.1", extracted, outPypi,
      "--require-pure-rt", "--require-cross", "--require-backends",
    ]);
    assert.equal(rBuild.status, 0, `build_wheels.mjs failed: ${rBuild.stderr}`);

    // Mock readelf reporting GLIBC_2.34 for all ELF bins & .so plugins
    const mockBin = path.join(tmpDir, "mock_readelf");
    await fsp.mkdir(mockBin, { recursive: true });
    await fsp.writeFile(
      path.join(mockBin, "readelf"),
      "#!/usr/bin/env sh\necho \"Version needs section '.gnu.version_r' contains 1 entry:\"\necho \"  0x0010:   Name: GLIBC_2.34  Flags: none  Version: 2\"\n",
      { mode: 0o755 },
    );
    const rVerify = await runCmd(
      "node",
      [
        path.join(REPO_ROOT, "packaging/pypi/verify_wheels.mjs"),
        "v0.9.1", outPypi,
        "--require-elf", "--require-pure-rt", "--require-cross", "--require-backends",
      ],
      { env: { ...process.env, PATH: `${mockBin}:${process.env.PATH}` } },
    );
    assert.equal(rVerify.status, 0, `verify_wheels.mjs failed: ${rVerify.stderr}`);

    // Negative 5a: missing 1 of 12 backends fails build_wheels.mjs --require-backends
    const missRoot = path.join(tmpDir, "ext_miss1");
    await fsp.cp(extracted, missRoot, { recursive: true });
    await fsp.rm(path.join(missRoot, "x86_64-windows/lib/zed/backends/libzed_be_ptx.dll"));
    const rMiss = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/build_wheels.mjs"),
      "v0.9.1", missRoot, path.join(tmpDir, "pypi_miss1"), "--require-backends",
    ]);
    assert.notEqual(rMiss.status, 0, "build_wheels.mjs --require-backends must fail closed when 1 of 12 backends is missing");
    assert.match(rMiss.stderr, /libzed_be_ptx\.dll/);

    // Negative 5b: forbidden src/bin/lib fails build_wheels.mjs
    const binLibRoot = path.join(tmpDir, "ext_binlib");
    await fsp.cp(extracted, binLibRoot, { recursive: true });
    await fsp.mkdir(path.join(binLibRoot, "aarch64-linux/bin/lib/zed/backends"), { recursive: true });
    const rBinLib = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/build_wheels.mjs"),
      "v0.9.1", binLibRoot, path.join(tmpDir, "pypi_binlib"),
    ]);
    assert.notEqual(rBinLib.status, 0, "build_wheels.mjs must fail closed on forbidden bin/lib");

    // Negative 5c: wheel tampered with scripts/lib/zed/backends/... (with valid RECORD!) MUST fail verify_wheels.mjs!
    const badWhlDir = path.join(tmpDir, "pypi_smuggled");
    await fsp.cp(outPypi, badWhlDir, { recursive: true });
    const targetWhl = path.join(badWhlDir, "zedpl-0.9.1-py3-none-manylinux_2_34_x86_64.whl");
    // Smuggle scripts/lib/... into wheel with valid RECORD using pure Node.js ZIP rewrite (zero-Python).
    const zlib = await import("node:zlib");
    const whlBuf = await fsp.readFile(targetWhl);
    const crcTbl = new Uint32Array(256);
    for (let i = 0; i < 256; i++) {
      let c = i;
      for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
      crcTbl[i] = c >>> 0;
    }
    const crc32 = (b) => {
      let c = 0xffffffff;
      for (let i = 0; i < b.length; i++) c = crcTbl[(c ^ b[i]) & 0xff] ^ (c >>> 8);
      return (c ^ 0xffffffff) >>> 0;
    };
    const eocdOff = whlBuf.lastIndexOf(Buffer.from([0x50, 0x4b, 0x05, 0x06]));
    assert.ok(eocdOff >= 0, "invalid wheel EOCD");
    const cdCount = whlBuf.readUInt16LE(eocdOff + 10);
    let cdPos = whlBuf.readUInt32LE(eocdOff + 16);
    const items = [];
    for (let i = 0; i < cdCount; i++) {
      const method = whlBuf.readUInt16LE(cdPos + 10);
      const compSz = whlBuf.readUInt32LE(cdPos + 20);
      const nameLen = whlBuf.readUInt16LE(cdPos + 28);
      const extraLen = whlBuf.readUInt16LE(cdPos + 30);
      const commLen = whlBuf.readUInt16LE(cdPos + 32);
      const extAttr = whlBuf.readUInt32LE(cdPos + 38);
      const lfhOff = whlBuf.readUInt32LE(cdPos + 42);
      const name = whlBuf.subarray(cdPos + 46, cdPos + 46 + nameLen).toString("utf8");
      const lNameLen = whlBuf.readUInt16LE(lfhOff + 26);
      const lExtraLen = whlBuf.readUInt16LE(lfhOff + 28);
      const dataOff = lfhOff + 30 + lNameLen + lExtraLen;
      const compData = whlBuf.subarray(dataOff, dataOff + compSz);
      const rawData = method === 8 ? zlib.inflateRawSync(compData) : Buffer.from(compData);
      items.push({ name, data: rawData, mode: extAttr >>> 16 });
      cdPos += 46 + nameLen + extraLen + commLen;
    }
    const smuggled = "zedpl-0.9.1.data/scripts/lib/zed/backends/libzed_be_x64.so";
    const payload = Buffer.from("SMUGGLED");
    const digest = crypto.createHash("sha256").update(payload).digest("base64url");
    for (const it of items) {
      if (it.name.endsWith("/RECORD")) {
        const rec = it.data.toString("utf8").trim().split(/\r?\n/);
        rec.splice(rec.length - 1, 0, `${smuggled},sha256=${digest},${payload.length}`);
        it.data = Buffer.from(rec.join("\n") + "\n", "utf8");
      }
    }
    items.push({ name: smuggled, data: payload, mode: 0o100644 });
    const lParts = [];
    const cParts = [];
    let off = 0;
    for (const { name, data, mode } of items) {
      const nb = Buffer.from(name, "utf8");
      const crc = crc32(data);
      const def = zlib.deflateRawSync(data, { level: 6 });
      const lfh = Buffer.alloc(30);
      lfh.writeUInt32LE(0x04034b50, 0); lfh.writeUInt16LE(20, 4); lfh.writeUInt16LE(8, 8);
      lfh.writeUInt16LE(0x5421, 12); lfh.writeUInt32LE(crc, 14); lfh.writeUInt32LE(def.length, 18);
      lfh.writeUInt32LE(data.length, 22); lfh.writeUInt16LE(nb.length, 26);
      lParts.push(lfh, nb, def);
      const cdh = Buffer.alloc(46);
      cdh.writeUInt32LE(0x02014b50, 0); cdh.writeUInt16LE((3 << 8) | 20, 4); cdh.writeUInt16LE(20, 6);
      cdh.writeUInt16LE(0, 8); cdh.writeUInt16LE(8, 10); cdh.writeUInt16LE(0x5421, 14); cdh.writeUInt32LE(crc, 16);
      cdh.writeUInt32LE(def.length, 20); cdh.writeUInt32LE(data.length, 24); cdh.writeUInt16LE(nb.length, 28);
      cdh.writeUInt32LE((mode << 16) >>> 0, 38); cdh.writeUInt32LE(off, 42);
      cParts.push(cdh, nb);
      off += lfh.length + nb.length + def.length;
    }
    const cb = Buffer.concat(cParts);
    const eocd = Buffer.alloc(22);
    eocd.writeUInt32LE(0x06054b50, 0); eocd.writeUInt16LE(items.length, 8); eocd.writeUInt16LE(items.length, 10);
    eocd.writeUInt32LE(cb.length, 12); eocd.writeUInt32LE(off, 16);
    await fsp.writeFile(targetWhl, Buffer.concat([...lParts, cb, eocd]));
    const rSmug = await runCmd(
      "node",
      [path.join(REPO_ROOT, "packaging/pypi/verify_wheels.mjs"), "v0.9.1", badWhlDir, "--require-backends"],
      { env: { ...process.env, PATH: `${mockBin}:${process.env.PATH}` } },
    );
    assert.notEqual(rSmug.status, 0, "verify_wheels.mjs must reject smuggled scripts/lib path in wheel");
    assert.match(rSmug.stderr, /scripts\/lib|bin\/lib/i);
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
});

test("6. render_channel_manifests.mjs fails closed if any rendered manifest contains bin/lib or ln -sf zedc", async () => {
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-opt2-render-"));
  try {
    // Copy repo packaging/ into sandbox, inject a forbidden bin/lib into homebrew template, verify fail-closed!
    const fakeRepo = path.join(tmpDir, "repo");
    await fsp.cp(path.join(REPO_ROOT, "packaging"), path.join(fakeRepo, "packaging"), { recursive: true });
    const badTmpl = path.join(fakeRepo, "packaging/homebrew/zedpl.rb.tmpl");
    const orig = await fsp.readFile(badTmpl, "utf8");
    await fsp.writeFile(badTmpl, orig.replace('(lib/"zed/backends")', '(prefix/"bin/lib/zed/backends")'), "utf8");

    const sumsPath = path.join(tmpDir, "SHA256SUMS.txt");
    const h = "a".repeat(64);
    await fsp.writeFile(
      sumsPath,
      [
        `${h}  zedpl-v0.9.1-x86_64-linux.tar.xz`,
        `${h}  zedpl-v0.9.1-aarch64-linux.tar.xz`,
        `${h}  zedpl-v0.9.1-x86_64-macos.tar.xz`,
        `${h}  zedpl-v0.9.1-aarch64-macos.tar.xz`,
        `${h}  zedpl-v0.9.1-x86_64-windows.zip`,
        `${h}  zedpl-v0.9.1-aarch64-windows.zip`,
      ].join("\n") + "\n",
    );
    const rBad = await runCmd(
      "node",
      ["packaging/render_channel_manifests.mjs", "v0.9.1", sumsPath, path.join(tmpDir, "out")],
      { cwd: fakeRepo },
    );
    assert.notEqual(rBad.status, 0, "render_channel_manifests.mjs must fail closed on bin/lib in rendered manifest");
    assert.match(rBad.stderr, /Forbidden bin\/lib/i);

    // Restore homebrew and inject a forbidden `ln -sf zedc` symlink into AUR PKGBUILD -> must fail closed!
    await fsp.writeFile(badTmpl, orig, "utf8");
    const badAur = path.join(fakeRepo, "packaging/aur/PKGBUILD.tmpl");
    const origAur = await fsp.readFile(badAur, "utf8");
    await fsp.writeFile(badAur, origAur + '\n# ln -sf zedc "${pkgdir}/usr/bin/zedi"\n', "utf8");
    const rBadSym = await runCmd(
      "node",
      ["packaging/render_channel_manifests.mjs", "v0.9.1", sumsPath, path.join(tmpDir, "out_sym")],
      { cwd: fakeRepo },
    );
    assert.notEqual(rBadSym.status, 0, "render_channel_manifests.mjs must fail closed on ln -sf zedc in rendered manifest");
    assert.match(rBadSym.stderr, /Forbidden zedc symlink/i);
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
});
