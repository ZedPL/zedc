#!/usr/bin/env node
// Builds @zedpl/cli + 6 platform optionalDependency packages (@zedpl/cli-{linux,darwin,win32}-{x64,arm64})
// exposing zedc, zedc-cross, zedi, and zedsh native binaries plus lib/zed/backends/libzed_* dynlibs
// and 3-tier lib/libzed/{src,zir,libzed.{so,dylib,dll},.zed_meta} with zero runtime npm dependencies.
import fs from "node:fs";
import path from "node:path";

const rawArgs = process.argv.slice(2);
let requirePureRt = process.env.ZED_REQUIRE_PURE_RT === "1";
let requireCross = process.env.ZED_REQUIRE_CROSS === "1";
let requireBackends = process.env.ZED_REQUIRE_BACKENDS === "1";
let requireLibzed = process.env.ZED_REQUIRE_LIBZED === "1";
const positional = [];
for (const a of rawArgs) {
  if (a === "--require-pure-rt") requirePureRt = true;
  else if (a === "--require-rt-shim") {
    // Deprecated compatibility flag accepted as no-op after Zero-C-Shim cutover.
  } else if (a === "--require-cross") requireCross = true;
  else if (a === "--require-backends") requireBackends = true;
  else if (a === "--require-libzed") requireLibzed = true;
  else positional.push(a);
}
const [versionArg, binariesRoot, outDir] = positional;
if (!versionArg || !binariesRoot || !outDir) {
  console.error(
    "Usage: node packaging/npm/build_npm_packages.mjs <VERSION> <BINARIES_ROOT> <OUT_DIR> [--require-pure-rt] [--require-cross] [--require-backends] [--require-libzed]",
  );
  process.exit(2);
}

const rawSde = process.env.SOURCE_DATE_EPOCH;
const epochT2 = rawSde && /^\d+$/.test(rawSde) ? Number(rawSde) : 1767225600;
const epochT1 = epochT2 - 60;
const epochT0 = epochT2 - 120;

const CANONICAL_BACKEND_STEMS = [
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
];

const version = versionArg.replace(/^v/, "");
if (!/^\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?(?:\+[0-9A-Za-z.-]+)?$/.test(version)) {
  console.error(`build_npm_packages: ERROR: invalid SemVer version: ${versionArg}`);
  process.exit(1);
}
const PLATFORMS = [
  { pkg: "@zedpl/cli-linux-x64", dir: "x86_64-linux", os: "linux", cpu: "x64", ext: "", dylibExt: ".so" },
  { pkg: "@zedpl/cli-linux-arm64", dir: "aarch64-linux", os: "linux", cpu: "arm64", ext: "", dylibExt: ".so" },
  { pkg: "@zedpl/cli-darwin-x64", dir: "x86_64-macos", os: "darwin", cpu: "x64", ext: "", dylibExt: ".dylib" },
  { pkg: "@zedpl/cli-darwin-arm64", dir: "aarch64-macos", os: "darwin", cpu: "arm64", ext: "", dylibExt: ".dylib" },
  { pkg: "@zedpl/cli-win32-x64", dir: "x86_64-windows", os: "win32", cpu: "x64", ext: ".exe", dylibExt: ".dll" },
  { pkg: "@zedpl/cli-win32-arm64", dir: "aarch64-windows", os: "win32", cpu: "arm64", ext: ".exe", dylibExt: ".dll" },
];

const optionalDependencies = {};

function assertStandaloneRegularFile(filePath, label) {
  let st;
  try {
    st = fs.lstatSync(filePath);
  } catch (_) {
    console.error(`build_npm_packages: ERROR: missing ${label}: ${filePath}`);
    process.exit(1);
  }
  if (st.isSymbolicLink() || !st.isFile() || st.size <= 0) {
    console.error(`build_npm_packages: ERROR: ${label} must be a non-empty standalone regular file: ${filePath}`);
    process.exit(1);
  }
}

function pathEntryExists(filePath) {
  try {
    fs.lstatSync(filePath);
    return true;
  } catch (_) {
    return false;
  }
}

function copyTreeNoSymlinks(srcDir, dstDir, label) {
  const rootSt = fs.lstatSync(srcDir);
  if (rootSt.isSymbolicLink() || !rootSt.isDirectory()) {
    console.error(`build_npm_packages: ERROR: ${label} must be a non-symlink directory: ${srcDir}`);
    process.exit(1);
  }
  fs.mkdirSync(dstDir, { recursive: true });
  for (const name of fs.readdirSync(srcDir).sort()) {
    const s = path.join(srcDir, name);
    const d = path.join(dstDir, name);
    const st = fs.lstatSync(s);
    if (st.isSymbolicLink()) {
      console.error(`build_npm_packages: ERROR: symlink forbidden inside ${label}: ${s}`);
      process.exit(1);
    }
    if (st.isDirectory()) {
      copyTreeNoSymlinks(s, d, label);
    } else if (st.isFile()) {
      fs.copyFileSync(s, d);
      fs.chmodSync(d, 0o644);
    }
  }
}

function listFilesRecursive(dir, suffix) {
  const out = [];
  if (!fs.existsSync(dir)) return out;
  const walk = (cur) => {
    for (const name of fs.readdirSync(cur).sort()) {
      const full = path.join(cur, name);
      const st = fs.lstatSync(full);
      if (st.isDirectory()) walk(full);
      else if (st.isFile() && (!suffix || name.endsWith(suffix))) out.push(full);
    }
  };
  walk(dir);
  return out;
}

function makeLibzedStampScriptSource() {
  return `#!/usr/bin/env node
"use strict";
// Restores strict monotonic mtime invariant T0(src) < T1(zir) < T2(libzed.*,.zed_meta)
// after npm install (npm pack/install resets tar mtimes).
const fs = require("node:fs");
const path = require("node:path");

const root = path.resolve(__dirname, "..", "lib", "libzed");
const metaPath = path.join(root, ".zed_meta");
if (!fs.existsSync(metaPath)) process.exit(0);

const metaRaw = fs.readFileSync(metaPath, "utf8");
const kv = Object.create(null);
for (const rawLine of metaRaw.split(/\\r?\\n/)) {
  const eq = rawLine.indexOf("=");
  if (eq > 0 && !(rawLine.slice(0, eq) in kv)) {
    kv[rawLine.slice(0, eq)] = rawLine.slice(eq + 1);
  }
}

const t2 = /^\\d+$/.test(kv.mtime_lib_epoch || "") ? Number(kv.mtime_lib_epoch) : 1767225600;
const t1 = /^\\d+$/.test(kv.mtime_zir_epoch || "") ? Number(kv.mtime_zir_epoch) : t2 - 60;
const t0 = /^\\d+$/.test(kv.mtime_src_epoch || "") ? Number(kv.mtime_src_epoch) : t2 - 120;
const libName = kv.tier3_lib || "";

function walkStamp(dir, epoch) {
  if (!fs.existsSync(dir)) return;
  for (const name of fs.readdirSync(dir)) {
    const full = path.join(dir, name);
    const st = fs.lstatSync(full);
    if (st.isSymbolicLink()) continue;
    if (st.isDirectory()) walkStamp(full, epoch);
    else if (st.isFile()) fs.utimesSync(full, epoch, epoch);
  }
}

walkStamp(path.join(root, "src"), t0);
walkStamp(path.join(root, "zir"), t1);
if (libName) {
  const libPath = path.join(root, libName);
  if (fs.existsSync(libPath)) fs.utimesSync(libPath, t2, t2);
}
fs.utimesSync(metaPath, t2, t2);
`;
}

// Generate complete packages before replacing outputs from a previous release.
fs.mkdirSync(outDir, { recursive: true });
const staging = fs.mkdtempSync(path.join(outDir, ".zed-packages-"));
process.on("exit", () => fs.rmSync(staging, { recursive: true, force: true }));
for (const p of PLATFORMS) {
  for (const badSub of ["lib", "lib64"]) {
    const srcBinLib = path.join(binariesRoot, p.dir, "bin", badSub);
    if (pathEntryExists(srcBinLib)) {
      console.error(`build_npm_packages: ERROR: forbidden bin/${badSub} directory present for ${p.pkg}: ${srcBinLib}`);
      process.exit(1);
    }
  }
  const pkgDir = path.join(staging, p.pkg.replace("@zedpl/", "pkg-"));
  const binDir = path.join(pkgDir, "bin");
  fs.mkdirSync(binDir, { recursive: true });
  for (const name of ["zedc", "zedi", "zedsh"]) {
    const src = path.join(binariesRoot, p.dir, "bin", `${name}${p.ext}`);
    assertStandaloneRegularFile(src, `bin/${name}${p.ext} for ${p.pkg}`);
    const dst = path.join(binDir, `${name}${p.ext}`);
    fs.copyFileSync(src, dst);
    if (!p.ext) fs.chmodSync(dst, 0o755);
  }
  const crossSrc = path.join(binariesRoot, p.dir, "bin", `zedc-cross${p.ext}`);
  let hasCross = false;
  try {
    fs.lstatSync(crossSrc);
    hasCross = true;
  } catch (_) {
    hasCross = false;
  }
  if (hasCross) {
    assertStandaloneRegularFile(crossSrc, `bin/zedc-cross${p.ext} for ${p.pkg}`);
    const crossDst = path.join(binDir, `zedc-cross${p.ext}`);
    fs.copyFileSync(crossSrc, crossDst);
    if (!p.ext) fs.chmodSync(crossDst, 0o755);
  } else if (requireCross) {
    console.error(`build_npm_packages: ERROR: missing bin/zedc-cross${p.ext} for ${p.pkg}: ${crossSrc}`);
    process.exit(1);
  }

  const pureRtArchiveSrc = path.join(binariesRoot, p.dir, "lib", "zed", "rt", "libzed_rt_pure.a");
  const pureStartObjSrc = path.join(binariesRoot, p.dir, "lib", "zed", "rt", "zed_start.o");
  const hasPureRtEntry = (() => {
    try {
      fs.lstatSync(pureRtArchiveSrc);
      return true;
    } catch (_) {
      return false;
    }
  })();
  const hasPureStartEntry = (() => {
    try {
      fs.lstatSync(pureStartObjSrc);
      return true;
    } catch (_) {
      return false;
    }
  })();
  if (requirePureRt || hasPureRtEntry || hasPureStartEntry) {
    assertStandaloneRegularFile(pureRtArchiveSrc, `lib/zed/rt/libzed_rt_pure.a for ${p.pkg}`);
    assertStandaloneRegularFile(pureStartObjSrc, `lib/zed/rt/zed_start.o for ${p.pkg}`);
    const libZedRtDir = path.join(pkgDir, "lib", "zed", "rt");
    fs.mkdirSync(libZedRtDir, { recursive: true });
    const pureRtArchiveDst = path.join(libZedRtDir, "libzed_rt_pure.a");
    const pureStartObjDst = path.join(libZedRtDir, "zed_start.o");
    fs.copyFileSync(pureRtArchiveSrc, pureRtArchiveDst);
    fs.chmodSync(pureRtArchiveDst, 0o644);
    fs.copyFileSync(pureStartObjSrc, pureStartObjDst);
    fs.chmodSync(pureStartObjDst, 0o644);
  }

  const backendsSrcDir = path.join(binariesRoot, p.dir, "lib", "zed", "backends");
  let backendEntries = [];
  if (fs.existsSync(backendsSrcDir) && fs.statSync(backendsSrcDir).isDirectory()) {
    backendEntries = fs
      .readdirSync(backendsSrcDir)
      .filter((name) => name.startsWith("libzed_"))
      .sort()
      .filter((name) => {
        const st = fs.lstatSync(path.join(backendsSrcDir, name));
        return st.isFile() || st.isSymbolicLink();
      });
  }
  if (requireBackends && backendEntries.length === 0) {
    console.error(`build_npm_packages: ERROR: missing lib/zed/backends/libzed_* for ${p.pkg}: ${backendsSrcDir}`);
    process.exit(1);
  }
  if (backendEntries.length > 0) {
    const backendsDstDir = path.join(pkgDir, "lib", "zed", "backends");
    fs.mkdirSync(backendsDstDir, { recursive: true });
    for (const name of backendEntries) {
      if (!name.endsWith(p.dylibExt)) {
        console.error(
          `build_npm_packages: ERROR: backend dynlib ${name} for ${p.pkg} must end with ${p.dylibExt}`,
        );
        process.exit(1);
      }
      const src = path.join(backendsSrcDir, name);
      const dst = path.join(backendsDstDir, name);
      const st = fs.lstatSync(src);
      if (st.isSymbolicLink()) {
        fs.symlinkSync(fs.readlinkSync(src), dst);
      } else {
        if (st.size <= 0) {
          console.error(`build_npm_packages: ERROR: empty backend dynlib for ${p.pkg}: ${src}`);
          process.exit(1);
        }
        fs.copyFileSync(src, dst);
        if (!p.ext) fs.chmodSync(dst, 0o755);
      }
    }
    if (requireBackends) {
      const stagedSet = new Set(backendEntries);
      for (const stem of CANONICAL_BACKEND_STEMS) {
        const expectedFile = `${stem}${p.dylibExt}`;
        if (!stagedSet.has(expectedFile)) {
          console.error(
            `build_npm_packages: ERROR: missing canonical backend dynlib ${expectedFile} for ${p.pkg} in ${backendsSrcDir}`,
          );
          process.exit(1);
        }
      }
    }
  }
  const libzedSrcDir = path.join(binariesRoot, p.dir, "lib", "libzed");
  const hasLibzed = pathEntryExists(libzedSrcDir);
  if (requireLibzed && !hasLibzed) {
    console.error(`build_npm_packages: ERROR: missing 3-tier lib/libzed for ${p.pkg}: ${libzedSrcDir}`);
    process.exit(1);
  }
  if (hasLibzed) {
    const libzedDstDir = path.join(pkgDir, "lib", "libzed");
    copyTreeNoSymlinks(libzedSrcDir, libzedDstDir, `lib/libzed for ${p.pkg}`);
    const expectedLibName = `libzed${p.dylibExt}`;
    const metaPath = path.join(libzedDstDir, ".zed_meta");
    const libPath = path.join(libzedDstDir, expectedLibName);
    assertStandaloneRegularFile(metaPath, `lib/libzed/.zed_meta for ${p.pkg}`);
    assertStandaloneRegularFile(libPath, `lib/libzed/${expectedLibName} for ${p.pkg}`);
    let metaRaw = fs.readFileSync(metaPath, "utf8");
    if (
      !/^schema_version=libzed\.meta\/v1\r?$/m.test(metaRaw) ||
      !new RegExp(`^tier3_lib=${expectedLibName.replace(/\./g, "\\.")}\\r?$`, "m").test(metaRaw)
    ) {
      console.error(`build_npm_packages: ERROR: invalid .zed_meta headers for ${p.pkg}: ${metaPath}`);
      process.exit(1);
    }
    const noSourceDir = /^tier_mode=zero-source\r?$/m.test(metaRaw);
    const srcDir = path.join(libzedDstDir, "src");
    if (noSourceDir && pathEntryExists(srcDir)) {
      console.error(`build_npm_packages: ERROR: unexpected src/ in zero-source package for ${p.pkg}`);
      process.exit(1);
    }
    if (!noSourceDir && !fs.existsSync(srcDir)) {
      console.error(`build_npm_packages: ERROR: missing lib/libzed/src for ${p.pkg}`);
      process.exit(1);
    }
    const zeroSource = noSourceDir || /^profile=zero-source\r?$/m.test(metaRaw);
    const srcFiles = listFilesRecursive(srcDir, ".zed");
    const zirFiles = listFilesRecursive(path.join(libzedDstDir, "zir"), ".zir");
    if (!zeroSource && srcFiles.length === 0) {
      console.error(`build_npm_packages: ERROR: lib/libzed/src has no .zed files for ${p.pkg}`);
      process.exit(1);
    }
    if (zirFiles.length === 0) {
      console.error(`build_npm_packages: ERROR: lib/libzed/zir has no .zir files for ${p.pkg}`);
      process.exit(1);
    }
    metaRaw = metaRaw
      .replace(/^mtime_src_epoch=.*$/m, `mtime_src_epoch=${noSourceDir ? 0 : epochT0}`)
      .replace(/^mtime_zir_epoch=.*$/m, `mtime_zir_epoch=${epochT1}`)
      .replace(/^mtime_lib_epoch=.*$/m, `mtime_lib_epoch=${epochT2}`)
      .replace(/^mtime_meta_epoch=.*$/m, `mtime_meta_epoch=${epochT2}`);
    fs.writeFileSync(metaPath, metaRaw, "utf8");
    fs.chmodSync(metaPath, 0o644);
    fs.chmodSync(libPath, p.ext ? 0o644 : 0o755);
    for (const f of srcFiles) {
      if (fs.statSync(f).size <= 0) {
        console.error(`build_npm_packages: ERROR: empty Tier-1 .zed file for ${p.pkg}: ${f}`);
        process.exit(1);
      }
      fs.utimesSync(f, epochT0, epochT0);
    }
    for (const f of zirFiles) {
      if (fs.statSync(f).size <= 0) {
        console.error(`build_npm_packages: ERROR: empty Tier-2 .zir file for ${p.pkg}: ${f}`);
        process.exit(1);
      }
      fs.utimesSync(f, epochT1, epochT1);
    }
    fs.utimesSync(libPath, epochT2, epochT2);
    fs.utimesSync(metaPath, epochT2, epochT2);
    const maxSrc = srcFiles.length > 0 ? Math.max(...srcFiles.map((f) => Math.floor(fs.statSync(f).mtimeMs / 1000))) : null;
    const zirEpochs = zirFiles.map((f) => Math.floor(fs.statSync(f).mtimeMs / 1000));
    const minZir = Math.min(...zirEpochs);
    const maxZir = Math.max(...zirEpochs);
    const libM = Math.floor(fs.statSync(libPath).mtimeMs / 1000);
    const metaM = Math.floor(fs.statSync(metaPath).mtimeMs / 1000);
    if ((maxSrc !== null && maxSrc >= minZir) || minZir > maxZir || maxZir >= libM || maxZir >= metaM || libM > epochT2 || metaM > epochT2) {
      console.error(`build_npm_packages: ERROR: 3-tier libzed monotonic mtime violation for ${p.pkg}`);
      process.exit(1);
    }
    const scriptsDir = path.join(pkgDir, "scripts");
    fs.mkdirSync(scriptsDir, { recursive: true });
    fs.writeFileSync(path.join(scriptsDir, "stamp_libzed.cjs"), makeLibzedStampScriptSource(), { mode: 0o644 });
  }

  for (const badSub of ["lib", "lib64"]) {
    if (pathEntryExists(path.join(pkgDir, "bin", badSub))) {
      console.error(`build_npm_packages: ERROR: forbidden bin/${badSub} created in ${pkgDir}`);
      process.exit(1);
    }
  }

  const manifest = {
    name: p.pkg,
    version,
    description: `Native ZedPL binaries (zedc, zedc-cross, zedi, zedsh), backend dynlibs, and 3-tier libzed for ${p.os}-${p.cpu}`,
    license: "MIT",
    homepage: "https://zedpl.org/",
    repository: { type: "git", url: "git+https://github.com/ZedPL/zedc.git" },
    os: [p.os],
    cpu: [p.cpu],
    files: hasLibzed ? ["bin/", "lib/", "scripts/"] : ["bin/", "lib/"],
    ...(hasLibzed ? { scripts: { postinstall: "node scripts/stamp_libzed.cjs" } } : {}),
    publishConfig: { access: "public" },
  };
  fs.writeFileSync(path.join(pkgDir, "package.json"), JSON.stringify(manifest, null, 2) + "\n");
  optionalDependencies[p.pkg] = version;
}

const mainDir = path.join(staging, "cli");
fs.mkdirSync(path.join(mainDir, "bin"), { recursive: true });

function makeLauncherSource(toolName) {
  return `#!/usr/bin/env node
const { spawn } = require("node:child_process");
const tool = ${JSON.stringify(toolName)};
const key = \`\${process.platform}-\${process.arch}\`;
const pkg = \`@zedpl/cli-\${key}\`;
const ext = process.platform === "win32" ? ".exe" : "";
let binPath;
try {
  binPath = require.resolve(\`\${pkg}/bin/\${tool}\${ext}\`);
} catch (err) {
  console.error(\`zedpl: unsupported platform \${key} or missing optional package \${pkg}\`);
  process.exit(1);
}

// Ignore SIGINT in the launcher so Ctrl-C goes cleanly to the child (e.g. zedsh)
// without killing the launcher prematurely.
process.on("SIGINT", () => {});

const child = spawn(binPath, process.argv.slice(2), { stdio: "inherit" });

const forwardSignal = (sig) => {
  if (child.pid && child.exitCode === null && child.signalCode === null) {
    try {
      child.kill(sig);
    } catch (_) {}
  }
};
process.on("SIGTERM", () => forwardSignal("SIGTERM"));
process.on("SIGHUP", () => forwardSignal("SIGHUP"));

child.on("error", (err) => {
  console.error(err.message);
  process.exit(1);
});

child.on("exit", (code, signal) => {
  if (signal) {
    process.removeAllListeners("SIGINT");
    process.removeAllListeners("SIGTERM");
    process.removeAllListeners("SIGHUP");
    process.removeAllListeners(signal);
    try {
      process.kill(process.pid, signal);
    } catch (_) {
      process.exit(1);
    }
    return;
  }
  process.exit(code === null ? 1 : code);
});
`;
}

for (const name of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
  const f = path.join(mainDir, "bin", `${name}.js`);
  fs.writeFileSync(f, makeLauncherSource(name), { mode: 0o755 });
}

const cliReadme = `<p align="center">
  <img src="https://cdn.jsdelivr.net/gh/ZedPL/zedc@main/docs/assets/logo.png" alt="Zed Programming Language" width="180" />
</p>

# \`@zedpl/cli\` — Zed Programming Language Toolchain

Official native binary distribution of the **Zed** programming language toolchain:

- **\`zedc\`** — host-only static compiler, formatter, test/coverage runner, LSP server, and MCP server
- **\`zedc-cross\`** — cross-target compiler powered by orthogonal \`libzed_{be,os}_*\` backend dynlibs
- **\`zedi\`** — interactive interpreter/JIT script runner and REPL
- **\`zedsh\`** — interactive shell

## Install

\`\`\`bash
npm install -g @zedpl/cli
\`\`\`

## Links

- Website & Playground: https://zedpl.org/
- Source Repository: https://github.com/ZedPL/zedc
- Release Notes: https://github.com/ZedPL/zedc/releases/tag/v${version}
`;
fs.writeFileSync(path.join(mainDir, "README.md"), cliReadme, "utf8");

const mainPkg = {
  name: "@zedpl/cli",
  version,
  description: "Zed programming language toolchain: zedc, zedc-cross, zedi interpreter/JIT, zedsh shell",
  license: "MIT",
  homepage: "https://zedpl.org/",
  repository: { type: "git", url: "git+https://github.com/ZedPL/zedc.git" },
  bin: {
    zedc: "bin/zedc.js",
    "zedc-cross": "bin/zedc-cross.js",
    zedi: "bin/zedi.js",
    zedsh: "bin/zedsh.js",
  },
  files: ["bin/", "README.md"],
  optionalDependencies,
  publishConfig: { access: "public" },
};
fs.writeFileSync(path.join(mainDir, "package.json"), JSON.stringify(mainPkg, null, 2) + "\n");
const packages = fs.readdirSync(staging);
for (const dir of packages) {
  const dst = path.join(outDir, dir);
  if (!pathEntryExists(dst)) continue;
  const previous = fs.lstatSync(dst);
  if (previous.isDirectory() && !fs.readdirSync(dst).length) continue;
  const expectedName = dir === "cli" ? "@zedpl/cli" : dir.replace("pkg-", "@zedpl/");
  if (!previous.isDirectory() ||
      JSON.parse(fs.readFileSync(path.join(dst, "package.json"), "utf8")).name !== expectedName) {
    throw new Error(`Refusing to replace unrelated output: ${dst}`);
  }
}
for (const dir of packages) {
  const dst = path.join(outDir, dir);
  fs.rmSync(dst, { recursive: true, force: true });
  fs.renameSync(path.join(staging, dir), dst);
}
console.log(`Built 7 npm packages for @zedpl/cli@${version} in ${outDir}`);
