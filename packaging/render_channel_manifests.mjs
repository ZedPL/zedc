#!/usr/bin/env node
// Deterministic template renderer for Homebrew, Scoop, Omarchy, AUR, Fedora COPR, and Chocolatey manifests.
// Reads SHA256SUMS.txt + version and renders all packaging/*.tmpl files into an output directory,
// failing closed on any unexpanded placeholder or invalid JSON output.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const REPO_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");

const [versionArg, sumsPath, outDir, iconRefArg] = process.argv.slice(2);
if (!versionArg || !sumsPath || !outDir) {
  console.error("Usage: node packaging/render_channel_manifests.mjs <VERSION> <SHA256SUMS.txt> <OUT_DIR> [ICON_REF]");
  process.exit(2);
}

const version = versionArg.replace(/^v/, "").trim();
if (!/^[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.-]+)?(?:\+[0-9A-Za-z.-]+)?$/.test(version)) {
  throw new Error(`Invalid SemVer version: ${versionArg}`);
}
const iconRef = (iconRefArg || `v${version}`).trim();
if (!iconRef || /__[A-Z][A-Z0-9_]+__/.test(iconRef)) {
  throw new Error(`Invalid iconRef: ${iconRef}`);
}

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

// RPM orders "~" prereleases before the final release and forbids hyphens in Version.
const [rpmPublic, rpmBuild] = version.split("+");
const rpmVersion = rpmPublic.replace("-", "~").replaceAll("-", ".") +
  (rpmBuild === undefined ? "" : "+" + rpmBuild.replaceAll("-", "."));

const vars = {
  __RPM_VERSION__: rpmVersion,
  __VERSION__: version,
  __ICON_REF__: iconRef,
  __SHA256_X86_64_LINUX__: needSum(`zedpl-v${version}-x86_64-linux.tar.xz`),
  __SHA256_AARCH64_LINUX__: needSum(`zedpl-v${version}-aarch64-linux.tar.xz`),
  __SHA256_X86_64_MACOS__: needSum(`zedpl-v${version}-x86_64-macos.tar.xz`),
  __SHA256_AARCH64_MACOS__: needSum(`zedpl-v${version}-aarch64-macos.tar.xz`),
  __SHA256_X86_64_WINDOWS__: needSum(`zedpl-v${version}-x86_64-windows.zip`),
  __SHA256_AARCH64_WINDOWS__: needSum(`zedpl-v${version}-aarch64-windows.zip`),
};

const FORBIDDEN_BRAND_RE = new RegExp("zed" + "lang", "i");

function validateManifestText(txt, srcRel, dstRel) {
  const leftover = txt.match(/__[A-Z][A-Z0-9_]+__/g);
  if (leftover) {
    throw new Error(
      `Unexpanded placeholder(s) in ${srcRel} -> ${dstRel}: ${[...new Set(leftover)].join(", ")}`,
    );
  }
  if (/(^|[^A-Za-z0-9_])bin[\\/]+(?:\.[\\/]+)?lib(?:64)?([\\/]|$)|\/usr\/bin\/+(?:\.\/+)?lib(?:64)?|%\{_bindir\}\/+(?:\.\/+)?lib(?:64)?/i.test(txt)) {
    throw new Error(`Forbidden bin/lib path detected in rendered manifest ${srcRel} -> ${dstRel}`);
  }
  if (/\bln\s+-sf?\s+zedc\b/.test(txt)) {
    throw new Error(`Forbidden zedc symlink detected in rendered manifest ${srcRel} -> ${dstRel}`);
  }
  if (FORBIDDEN_BRAND_RE.test(txt)) {
    throw new Error(`Forbidden stale branding detected in rendered manifest ${srcRel} -> ${dstRel}`);
  }
}

function render(srcRel, dstRel) {
  let txt = fs.readFileSync(path.join(REPO_ROOT, srcRel), "utf8");
  for (const [k, v] of Object.entries(vars)) {
    txt = txt.split(k).join(v);
  }
  validateManifestText(txt, srcRel, dstRel);
  if (dstRel.endsWith(".json")) {
    JSON.parse(txt);
  }
  const dst = path.join(outDir, dstRel);
  fs.mkdirSync(path.dirname(dst), { recursive: true });
  fs.writeFileSync(dst, txt, "utf8");
  console.log(`rendered ${dstRel}`);
}

function copyValidated(srcRel, dstRel) {
  const txt = fs.readFileSync(path.join(REPO_ROOT, srcRel), "utf8");
  validateManifestText(txt, srcRel, dstRel);
  const dst = path.join(outDir, dstRel);
  fs.mkdirSync(path.dirname(dst), { recursive: true });
  fs.writeFileSync(dst, txt, "utf8");
}

render("packaging/homebrew/zedpl.rb.tmpl", "homebrew/Formula/zedpl.rb");
render("packaging/scoop/zedpl.json.tmpl", "scoop/bucket/zedpl.json");
render("packaging/omarchy/PKGBUILD.tmpl", "omarchy/PKGBUILD");
render("packaging/omarchy/.omarchy/package.json.tmpl", "omarchy/.omarchy/package.json");
copyValidated("packaging/omarchy/zedpl-bin.install", "omarchy/zedpl-bin.install");
render("packaging/aur/PKGBUILD.tmpl", "aur/PKGBUILD");
copyValidated("packaging/aur/zedpl-bin.install", "aur/zedpl-bin.install");
render("packaging/copr/zedpl.spec.tmpl", "copr/zedpl.spec");
render("packaging/chocolatey/zedpl.nuspec.tmpl", "chocolatey/zedpl.nuspec");
render(
  "packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl",
  "chocolatey/tools/chocolateyinstall.ps1",
);
