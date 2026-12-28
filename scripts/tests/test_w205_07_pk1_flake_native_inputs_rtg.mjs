#!/usr/bin/env node
// Standalone RED -> GREEN regression test for Codex PK1 (Zero-Python cutover):
// `flake.nix` invokes `scripts/build_pure_zed_release.sh build-native --zero-c-shim`
// on both Linux and macOS with ZERO Python dependency (`pkgs.nodejs_24` in
// unconditional `nativeBuildInputs`, never `pkgs.python3`).

import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "../..");

const flake = fs.readFileSync(path.join(REPO_ROOT, "flake.nix"), "utf8");
const releaseScript = fs.readFileSync(
  path.join(REPO_ROOT, "scripts/build_pure_zed_release.sh"),
  "utf8",
);

// 1. Confirm scripts/build_pure_zed_release.sh has zero python3 requirement after cutover.
assert.doesNotMatch(
  releaseScript,
  /\bpython3\b/,
  "expected scripts/build_pure_zed_release.sh to have zero python3 invocations",
);

// 2. Extract zedpl's nativeBuildInputs block from flake.nix.
const zedplIdx = flake.indexOf("zedpl = pkgs.stdenv.mkDerivation");
assert.ok(zedplIdx >= 0, "zedpl derivation must exist in flake.nix");
const zedplSlice = flake.slice(zedplIdx);
const nbiMatch = zedplSlice.match(/nativeBuildInputs\s*=\s*([\s\S]*?);/);
assert.ok(nbiMatch, "zedpl derivation must declare nativeBuildInputs");
const nbiExpr = nbiMatch[1];

// 3. Extract the unconditional base list `[ ... ]` before any `++ pkgs.lib.optionals`.
const baseListMatch = nbiExpr.match(/^\s*\[([^\]]*)\]/);
assert.ok(baseListMatch, "nativeBuildInputs must start with an unconditional list");
const baseInputs = baseListMatch[1].trim().split(/\s+/).filter(Boolean);

for (const req of ["pkgs.bash", "pkgs.clang", "pkgs.coreutils", "pkgs.nodejs_24"]) {
  assert.ok(
    baseInputs.includes(req),
    `PK1: ${req} missing from unconditional nativeBuildInputs: [${baseInputs.join(", ")}]`,
  );
}
assert.ok(
  !baseInputs.includes("pkgs.python3") && !/\bpkgs\.python3\b/.test(nbiExpr),
  "PK1: pkgs.python3 must not be declared in zero-Python flake.nix nativeBuildInputs",
);

// 4. Verify core PK1 pinned bootstrap & staged bin install invariants remain intact.
assert.match(flake, /pkgs\.fetchurl\s*\{/);
assert.match(flake, /autoPatchelfHook/);
assert.match(flake, /stage_bin="\$PWD\/dist\/stage\/zedpl-\$\{releaseTag\}-\$\{targetId\}\/bin"/);
assert.match(flake, /doInstallCheck\s*=\s*true;/);
assert.match(flake, /for tool in zedc zedc-cross zedi zedsh; do/);

console.log("PK1_FLAKE_NATIVE_INPUTS_RTG_OK");
