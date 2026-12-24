#!/usr/bin/env node
// Deterministic template renderer for Homebrew, Scoop, Omarchy, AUR, Fedora COPR, and Chocolatey manifests.
// Reads SHA256SUMS.txt + version and renders all packaging/*.tmpl files into an output directory.
import fs from "node:fs";
import path from "node:path";

const [versionArg, sumsPath, outDir, iconRefArg] = process.argv.slice(2);
if (!versionArg || !sumsPath || !outDir) {
  console.error("Usage: node packaging/render_channel_manifests.mjs <VERSION> <SHA256SUMS.txt> <OUT_DIR> [ICON_REF]");
  process.exit(2);
}

const version = versionArg.replace(/^v/, "");
const iconRef = iconRefArg || `v${version}`;
const sumsRaw = fs.readFileSync(sumsPath, "utf8");
const checksums = new Map();
for (const line of sumsRaw.split(/\r?\n/)) {
  const m = line.trim().match(/^([0-9a-fA-F]{64})\s+\*?(.+)$/);
  if (m) checksums.set(m[2].trim(), m[1].toLowerCase());
}

function needSum(file) {
  const sum = checksums.get(file);
  if (!sum) throw new Error(`Missing checksum for ${file} in ${sumsPath}`);
  return sum;
}

const vars = {
  __VERSION__: version,
  __ICON_REF__: iconRef,
  __SHA256_X86_64_LINUX__: needSum(`zedpl-v${version}-x86_64-linux.tar.xz`),
  __SHA256_AARCH64_LINUX__: needSum(`zedpl-v${version}-aarch64-linux.tar.xz`),
  __SHA256_X86_64_MACOS__: needSum(`zedpl-v${version}-x86_64-macos.tar.xz`),
  __SHA256_AARCH64_MACOS__: needSum(`zedpl-v${version}-aarch64-macos.tar.xz`),
  __SHA256_X86_64_WINDOWS__: needSum(`zedpl-v${version}-x86_64-windows.zip`),
  __SHA256_AARCH64_WINDOWS__: needSum(`zedpl-v${version}-aarch64-windows.zip`),
};

function render(srcRel, dstRel) {
  let txt = fs.readFileSync(srcRel, "utf8");
  for (const [k, v] of Object.entries(vars)) {
    txt = txt.split(k).join(v);
  }
  const dst = path.join(outDir, dstRel);
  fs.mkdirSync(path.dirname(dst), { recursive: true });
  fs.writeFileSync(dst, txt, "utf8");
  console.log(`rendered ${dstRel}`);
}

render("packaging/homebrew/zedpl.rb.tmpl", "homebrew/Formula/zedpl.rb");
render("packaging/scoop/zedpl.json.tmpl", "scoop/bucket/zedpl.json");
render("packaging/omarchy/PKGBUILD.tmpl", "omarchy/PKGBUILD");
render("packaging/omarchy/.omarchy/package.json.tmpl", "omarchy/.omarchy/package.json");
fs.copyFileSync("packaging/omarchy/zedpl-bin.install", path.join(outDir, "omarchy/zedpl-bin.install"));
render("packaging/aur/PKGBUILD.tmpl", "aur/PKGBUILD");
fs.copyFileSync("packaging/aur/zedpl-bin.install", path.join(outDir, "aur/zedpl-bin.install"));
render("packaging/copr/zedpl.spec.tmpl", "copr/zedpl.spec");
render("packaging/chocolatey/zedpl.nuspec.tmpl", "chocolatey/zedpl.nuspec");
render(
  "packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl",
  "chocolatey/tools/chocolateyinstall.ps1",
);
