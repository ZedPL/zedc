#!/usr/bin/env node
// Zero-dependency PEP 427 & manylinux_2_34 ELF glibc verifier for built PyPI wheels (P4).
// Verifies wheel filenames, WHEEL metadata tags, RECORD SHA-256 digests, Unix execute modes,
// ELF architecture (x86_64/aarch64), orthogonal backend dynlibs in data/lib/zed/backends/,
// and that no required non-weak GLIBC_X.Y symbol version exceeds the declared manylinux_<major>_<minor> wheel tag.
//
// Usage:
//   node packaging/pypi/verify_wheels.mjs <VERSION> <WHEELS_DIR> [--require-elf] [--require-pure-rt] [--require-cross] [--require-backends] [--require-libzed]
import crypto from "node:crypto";
import fs from "node:fs";
import { wheelVersion } from "./wheel_version.mjs";
import os from "node:os";
import path from "node:path";
import zlib from "node:zlib";
import { execFileSync } from "node:child_process";

const args = process.argv.slice(2);
let requireElf = false;
let requirePureRt = process.env.ZED_REQUIRE_PURE_RT === "1";
let requireCross = process.env.ZED_REQUIRE_CROSS === "1";
let requireBackends = process.env.ZED_REQUIRE_BACKENDS === "1";
let requireLibzed = process.env.ZED_REQUIRE_LIBZED === "1";
const positional = [];
for (const a of args) {
  if (a === "--require-elf") requireElf = true;
  else if (a === "--require-pure-rt") requirePureRt = true;
  else if (a === "--require-rt-shim") {
    // Deprecated compatibility flag accepted as no-op after Zero-C-Shim cutover.
  } else if (a === "--require-cross") requireCross = true;
  else if (a === "--require-backends") requireBackends = true;
  else if (a === "--require-libzed") requireLibzed = true;
  else positional.push(a);
}

const [versionArg, wheelsDir] = positional;
if (!versionArg || !wheelsDir) {
  console.error(
    "Usage: node packaging/pypi/verify_wheels.mjs <VERSION> <WHEELS_DIR> [--require-elf] [--require-pure-rt] [--require-cross] [--require-backends] [--require-libzed]",
  );
  process.exit(2);
}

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

const version = wheelVersion(versionArg);
const EXPECTED = [
  { tag: "manylinux_2_34_x86_64", ext: "", dylibExt: ".so", linuxArch: "x86_64", eMachine: 0x3e, maxGlibc: [2, 34] },
  { tag: "manylinux_2_34_aarch64", ext: "", dylibExt: ".so", linuxArch: "aarch64", eMachine: 0xb7, maxGlibc: [2, 34] },
  { tag: "macosx_11_0_x86_64", ext: "", dylibExt: ".dylib" },
  { tag: "macosx_11_0_arm64", ext: "", dylibExt: ".dylib" },
  { tag: "win_amd64", ext: ".exe", dylibExt: ".dll" },
  { tag: "win_arm64", ext: ".exe", dylibExt: ".dll" },
];

const CRC_TABLE = new Uint32Array(256);
for (let i = 0; i < 256; i++) {
  let c = i;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_TABLE[i] = c >>> 0;
}
function crc32(buf) {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function sha256B64Url(buf) {
  return crypto.createHash("sha256").update(buf).digest("base64url");
}

function fail(msg) {
  console.error(`verify_wheels: ERROR: ${msg}`);
  process.exit(1);
}

function fromDosDateTime(dosTime, dosDate) {
  const year = 1980 + ((dosDate >>> 9) & 0x7f);
  const month = (dosDate >>> 5) & 0x0f;
  const day = dosDate & 0x1f;
  const hours = (dosTime >>> 11) & 0x1f;
  const mins = (dosTime >>> 5) & 0x3f;
  const secs = (dosTime & 0x1f) * 2;
  return Math.floor(Date.UTC(year, month - 1, day, hours, mins, secs) / 1000);
}

function parseZip(buf, whlName) {
  // Locate End of Central Directory record (0x06054b50) scanning backwards.
  let eocdOffset = -1;
  const minStart = Math.max(0, buf.length - 65557);
  for (let i = buf.length - 22; i >= minStart; i--) {
    if (buf.readUInt32LE(i) === 0x06054b50) {
      eocdOffset = i;
      break;
    }
  }
  if (eocdOffset < 0) fail(`${whlName}: invalid zip (EOCD not found)`);

  const entryCount = buf.readUInt16LE(eocdOffset + 10);
  const cdOffset = buf.readUInt32LE(eocdOffset + 16);
  const entries = new Map();
  let off = cdOffset;

  for (let idx = 0; idx < entryCount; idx++) {
    if (buf.readUInt32LE(off) !== 0x02014b50) {
      fail(`${whlName}: corrupt central directory header at offset ${off}`);
    }
    const method = buf.readUInt16LE(off + 10);
    const dosTime = buf.readUInt16LE(off + 12);
    const dosDate = buf.readUInt16LE(off + 14);
    const expectedCrc = buf.readUInt32LE(off + 16);
    const compSize = buf.readUInt32LE(off + 20);
    const uncompSize = buf.readUInt32LE(off + 24);
    const nameLen = buf.readUInt16LE(off + 28);
    const extraLen = buf.readUInt16LE(off + 30);
    const commentLen = buf.readUInt16LE(off + 32);
    const extAttrs = buf.readUInt32LE(off + 38);
    const lfhOffset = buf.readUInt32LE(off + 42);
    const name = buf.subarray(off + 46, off + 46 + nameLen).toString("utf8");
    off += 46 + nameLen + extraLen + commentLen;

    if (buf.readUInt32LE(lfhOffset) !== 0x04034b50) {
      fail(`${whlName}: corrupt local file header for ${name}`);
    }
    const lfhNameLen = buf.readUInt16LE(lfhOffset + 26);
    const lfhExtraLen = buf.readUInt16LE(lfhOffset + 28);
    const dataStart = lfhOffset + 30 + lfhNameLen + lfhExtraLen;
    const raw = buf.subarray(dataStart, dataStart + compSize);
    let data;
    if (method === 0) data = Buffer.from(raw);
    else if (method === 8) data = zlib.inflateRawSync(raw);
    else fail(`${whlName}: unsupported zip compression method ${method} for ${name}`);

    if (data.length !== uncompSize) {
      fail(`${whlName}: uncompressed size mismatch for ${name} (${data.length} != ${uncompSize})`);
    }
    if (crc32(data) !== expectedCrc) {
      fail(`${whlName}: CRC-32 mismatch for ${name}`);
    }
    entries.set(name, {
      name,
      data,
      mode: (extAttrs >>> 16) & 0xffff,
      mtimeSec: fromDosDateTime(dosTime, dosDate),
    });
  }
  return entries;
}

function cmpVer(a, b) {
  if (a[0] !== b[0]) return a[0] - b[0];
  if (a[1] !== b[1]) return a[1] - b[1];
  return (a[2] || 0) - (b[2] || 0);
}

function fmtVer(v) {
  return v[2] ? `GLIBC_${v[0]}.${v[1]}.${v[2]}` : `GLIBC_${v[0]}.${v[1]}`;
}

function checkElfGlibc(whlName, scriptName, data, spec, tmpDir) {
  const isElf = data.length >= 20 && data[0] === 0x7f && data[1] === 0x45 && data[2] === 0x4c && data[3] === 0x46;
  if (!isElf) {
    if (requireElf) {
      fail(`${whlName}: ${scriptName} is not an ELF binary (--require-elf set)`);
    }
    return null;
  }
  const eiClass = data[4];
  const eiData = data[5];
  if (eiClass !== 2 || eiData !== 1) {
    fail(`${whlName}: ${scriptName} expected 64-bit little-endian ELF, got class=${eiClass} data=${eiData}`);
  }
  const eMachine = data.readUInt16LE(18);
  if (eMachine !== spec.eMachine) {
    fail(
      `${whlName}: ${scriptName} ELF e_machine=0x${eMachine.toString(16)} does not match ${spec.linuxArch} (expected 0x${spec.eMachine.toString(16)})`,
    );
  }

  const binPath = path.join(tmpDir, `${spec.linuxArch}_${path.basename(scriptName)}`);
  fs.writeFileSync(binPath, data, { mode: 0o755 });
  let out;
  try {
    out = execFileSync("readelf", ["--version-info", "-W", binPath], { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });
  } catch (err) {
    fail(`${whlName}: readelf --version-info failed for ${scriptName}: ${err.stderr || err.message}`);
  }

  let inVerneed = false;
  let maxRequired = null;
  const maxAllowed = [spec.maxGlibc[0], spec.maxGlibc[1], 0];
  for (const line of out.split(/\r?\n/)) {
    if (/^Version needs section\b/.test(line)) {
      inVerneed = true;
      continue;
    }
    if (inVerneed && /^\S/.test(line)) {
      inVerneed = false;
      continue;
    }
    if (!inVerneed) continue;
    const priv = line.match(/Name:\s+GLIBC_PRIVATE\s+Flags:\s+(.+?)\s+Version:/);
    if (priv && !/\bWEAK\b/i.test(priv[1])) {
      fail(`${whlName}: ${scriptName} requires non-weak GLIBC_PRIVATE which is not portable across glibc releases`);
    }
    const m = line.match(/Name:\s+GLIBC_(\d+)\.(\d+)(?:\.(\d+))?\s+Flags:\s+(.+?)\s+Version:/);
    if (!m) continue;
    const flags = m[4];
    if (/\bWEAK\b/i.test(flags)) continue;
    const ver = [Number(m[1]), Number(m[2]), m[3] ? Number(m[3]) : 0];
    if (!maxRequired || cmpVer(ver, maxRequired) > 0) maxRequired = ver;
    if (cmpVer(ver, maxAllowed) > 0) {
      fail(
        `${whlName}: ${scriptName} requires ${fmtVer(ver)} which exceeds declared tag ${spec.tag} (max ${fmtVer(maxAllowed)})`,
      );
    }
  }
  return maxRequired;
}

const wheelFiles = fs.readdirSync(wheelsDir).filter((f) => f.endsWith(".whl")).sort();
for (const f of wheelFiles) {
  if (f.includes("manylinux_2_17") || f.includes("manylinux2014")) {
    fail(`legacy glibc tag found in ${f}; Linux wheels must use manylinux_2_34`);
  }
}

const expectedFiles = EXPECTED.map((w) => `zedpl-${version}-py3-none-${w.tag}.whl`).sort();
if (JSON.stringify(wheelFiles) !== JSON.stringify(expectedFiles)) {
  fail(`wheel set mismatch in ${wheelsDir}: expected [${expectedFiles.join(", ")}], got [${wheelFiles.join(", ")}]`);
}

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "zed-verify-whl-"));
try {
  const distInfo = `zedpl-${version}.dist-info`;
  const dataScripts = `zedpl-${version}.data/scripts`;
  const dataRoot = `zedpl-${version}.data/data`;

  for (const spec of EXPECTED) {
    const whlName = `zedpl-${version}-py3-none-${spec.tag}.whl`;
    const whlPath = path.join(wheelsDir, whlName);
    const entries = parseZip(fs.readFileSync(whlPath), whlName);

    const wheelEntry = entries.get(`${distInfo}/WHEEL`);
    if (!wheelEntry) fail(`${whlName}: missing ${distInfo}/WHEEL`);
    const wheelText = wheelEntry.data.toString("utf8");
    const tagLines = wheelText.split(/\r?\n/).filter((l) => l.startsWith("Tag: "));
    const expectedTagLine = `Tag: py3-none-${spec.tag}`;
    if (tagLines.length !== 1 || tagLines[0] !== expectedTagLine) {
      fail(`${whlName}: WHEEL Tag mismatch (expected [${expectedTagLine}], got [${tagLines.join(", ")}])`);
    }
    if (!wheelText.includes("Root-Is-Purelib: false")) {
      fail(`${whlName}: WHEEL must declare Root-Is-Purelib: false`);
    }
    if (wheelText.includes("manylinux_2_17") || wheelText.includes("manylinux2014")) {
      fail(`${whlName}: WHEEL metadata contains stale manylinux_2_17/manylinux2014 tag`);
    }

    const metaEntry = entries.get(`${distInfo}/METADATA`);
    if (!metaEntry) fail(`${whlName}: missing ${distInfo}/METADATA`);
    const metaText = metaEntry.data.toString("utf8");
    if (!metaText.includes("Name: zedpl\n") || !metaText.includes(`Version: ${version}\n`)) {
      fail(`${whlName}: METADATA Name/Version mismatch`);
    }

    const recordPath = `${distInfo}/RECORD`;
    const recordEntry = entries.get(recordPath);
    if (!recordEntry) fail(`${whlName}: missing ${recordPath}`);
    const seenInRecord = new Set();
    for (const line of recordEntry.data.toString("utf8").split(/\r?\n/)) {
      if (!line) continue;
      const parts = line.split(",");
      if (parts.length !== 3) fail(`${whlName}: malformed RECORD line: ${line}`);
      const [recName, recHash, recLen] = parts;
      seenInRecord.add(recName);
      const ent = entries.get(recName);
      if (!ent) fail(`${whlName}: RECORD references missing file ${recName}`);
      if (recName === recordPath) {
        if (recHash !== "" || recLen !== "") fail(`${whlName}: RECORD self-entry must have empty hash/size`);
      } else {
        const actualHash = `sha256=${sha256B64Url(ent.data)}`;
        if (recHash !== actualHash || Number(recLen) !== ent.data.length) {
          fail(`${whlName}: RECORD digest/size mismatch for ${recName}`);
        }
      }
    }
    for (const entName of entries.keys()) {
      if (!seenInRecord.has(entName)) fail(`${whlName}: file ${entName} missing from RECORD`);
      if (/(^|\/)(bin|scripts)\/lib(?:64)?(\/|$)/i.test(entName)) {
        fail(`${whlName}: forbidden bin/lib or scripts/lib path in wheel: ${entName}`);
      }
    }

    let maxGlibc = null;
    const scriptBins = ["zedc", "zedi", "zedsh"];
    const crossScriptName = `${dataScripts}/zedc-cross${spec.ext}`;
    if (entries.has(crossScriptName)) {
      scriptBins.push("zedc-cross");
    } else if (requireCross) {
      fail(`${whlName}: missing packaged cross-compiler script ${crossScriptName}`);
    }

    for (const bin of scriptBins) {
      const scriptName = `${dataScripts}/${bin}${spec.ext}`;
      const ent = entries.get(scriptName);
      if (!ent) fail(`${whlName}: missing packaged script ${scriptName}`);
      if (!spec.ext && (ent.mode & 0o111) !== 0o111) {
        fail(`${whlName}: ${scriptName} lacks executable bits (mode 0o${ent.mode.toString(8)})`);
      }
      if (spec.linuxArch) {
        const ver = checkElfGlibc(whlName, scriptName, ent.data, spec, tmpDir);
        if (ver && (!maxGlibc || cmpVer(ver, maxGlibc) > 0)) maxGlibc = ver;
      }
    }
    const pureRtArchiveName = `${dataRoot}/lib/zed/rt/libzed_rt_pure.a`;
    const pureStartObjName = `${dataRoot}/lib/zed/rt/zed_start.o`;
    const pureRtArchiveEnt = entries.get(pureRtArchiveName);
    const pureStartObjEnt = entries.get(pureStartObjName);
    if (requirePureRt || pureRtArchiveEnt || pureStartObjEnt) {
      if (!pureRtArchiveEnt || pureRtArchiveEnt.data.length === 0) {
        fail(`${whlName}: missing or empty packaged pure-Zed runtime archive ${pureRtArchiveName}`);
      }
      if (!pureStartObjEnt || pureStartObjEnt.data.length === 0) {
        fail(`${whlName}: missing or empty packaged pure-Zed startup object ${pureStartObjName}`);
      }
    }
    if (requirePureRt) {
      for (const entName of entries.keys()) {
        if (/(?:^|\/)share\/zed\/[^/]+\.c$/i.test(entName)) {
          fail(`${whlName}: legacy C runtime source forbidden under --require-pure-rt: ${entName}`);
        }
      }
    }

    const backendPrefix = `${dataRoot}/lib/zed/backends/libzed_`;
    const backendEntries = [...entries.values()].filter((e) => e.name.startsWith(backendPrefix));
    if (requireBackends && backendEntries.length === 0) {
      fail(`${whlName}: missing packaged orthogonal backend dynlibs under ${dataRoot}/lib/zed/backends/`);
    }
    const foundBackendNames = new Set();
    for (const beEnt of backendEntries) {
      const beBase = path.posix.basename(beEnt.name);
      if (!beBase.endsWith(spec.dylibExt)) {
        fail(`${whlName}: packaged backend dynlib ${beEnt.name} must end with ${spec.dylibExt}`);
      }
      foundBackendNames.add(beBase);
      if (beEnt.data.length === 0) {
        fail(`${whlName}: empty packaged backend dynlib ${beEnt.name}`);
      }
      if (!spec.ext && (beEnt.mode & 0o111) !== 0o111) {
        fail(`${whlName}: ${beEnt.name} lacks executable bits (mode 0o${beEnt.mode.toString(8)})`);
      }
      if (spec.linuxArch) {
        const ver = checkElfGlibc(whlName, beEnt.name, beEnt.data, spec, tmpDir);
        if (ver && (!maxGlibc || cmpVer(ver, maxGlibc) > 0)) maxGlibc = ver;
      }
    }
    if (requireBackends) {
      for (const stem of CANONICAL_BACKEND_STEMS) {
        const expectedFile = `${stem}${spec.dylibExt}`;
        if (!foundBackendNames.has(expectedFile)) {
          fail(`${whlName}: missing canonical packaged backend dynlib ${dataRoot}/lib/zed/backends/${expectedFile}`);
        }
      }
    }

    const libzedPrefix = `${dataRoot}/lib/libzed/`;
    const libzedEntries = [...entries.values()].filter((e) => e.name.startsWith(libzedPrefix));
    if (requireLibzed && libzedEntries.length === 0) {
      fail(`${whlName}: missing packaged 3-tier libzed tree under ${libzedPrefix}`);
    }
    if (libzedEntries.length > 0) {
      const expectedLibName = `libzed${spec.dylibExt}`;
      const metaEnt = entries.get(`${libzedPrefix}.zed_meta`);
      const libEnt = entries.get(`${libzedPrefix}${expectedLibName}`);
      if (!metaEnt || metaEnt.data.length === 0) {
        fail(`${whlName}: missing or empty packaged ${libzedPrefix}.zed_meta`);
      }
      if (!libEnt || libEnt.data.length === 0) {
        fail(`${whlName}: missing or empty packaged ${libzedPrefix}${expectedLibName}`);
      }
      if (!spec.ext && (libEnt.mode & 0o111) !== 0o111) {
        fail(`${whlName}: ${libEnt.name} lacks executable bits (mode 0o${libEnt.mode.toString(8)})`);
      }
      if (spec.linuxArch) {
        const ver = checkElfGlibc(whlName, libEnt.name, libEnt.data, spec, tmpDir);
        if (ver && (!maxGlibc || cmpVer(ver, maxGlibc) > 0)) maxGlibc = ver;
      }
      const metaTextLz = metaEnt.data.toString("utf8");
      if (
        !/^schema_version=libzed\.meta\/v1\r?$/m.test(metaTextLz) ||
        !new RegExp(`^tier3_lib=${expectedLibName.replace(/\./g, "\\.")}\\r?$`, "m").test(metaTextLz)
      ) {
        fail(`${whlName}: invalid .zed_meta headers in ${metaEnt.name}`);
      }
      const noSourceDir = /^tier_mode=zero-source\r?$/m.test(metaTextLz);
      if (noSourceDir && libzedEntries.some((e) => e.name.startsWith(`${libzedPrefix}src/`))) {
        fail(`${whlName}: unexpected src/ in zero-source package`);
      }
      const zeroSource = noSourceDir || /^profile=zero-source\r?$/m.test(metaTextLz);
      const srcZed = libzedEntries.filter(
        (e) => e.name.startsWith(`${libzedPrefix}src/`) && e.name.endsWith(".zed"),
      );
      const zirZir = libzedEntries.filter(
        (e) => e.name.startsWith(`${libzedPrefix}zir/`) && e.name.endsWith(".zir"),
      );
      if (!zeroSource && srcZed.length === 0) {
        fail(`${whlName}: packaged 3-tier libzed missing Tier-1 src/*.zed entries`);
      }
      if (zirZir.length === 0) {
        fail(`${whlName}: packaged 3-tier libzed missing Tier-2 zir/*.zir entries`);
      }
      for (const e of srcZed) {
        if (e.data.length === 0) fail(`${whlName}: empty Tier-1 .zed entry: ${e.name}`);
      }
      for (const e of zirZir) {
        if (e.data.length === 0) fail(`${whlName}: empty Tier-2 .zir entry: ${e.name}`);
      }
      const maxSrc = srcZed.length > 0 ? Math.max(...srcZed.map((e) => e.mtimeSec)) : null;
      const minZir = Math.min(...zirZir.map((e) => e.mtimeSec));
      const maxZir = Math.max(...zirZir.map((e) => e.mtimeSec));
      if (maxSrc !== null && maxSrc >= minZir) {
        fail(`${whlName}: 3-tier libzed ZIP mtime violation: max(src)=${maxSrc} >= min(zir)=${minZir}`);
      }
      if (minZir > maxZir || maxZir >= libEnt.mtimeSec || maxZir >= metaEnt.mtimeSec) {
        fail(
          `${whlName}: 3-tier libzed ZIP mtime violation: max(zir)=${maxZir}, lib=${libEnt.mtimeSec}, meta=${metaEnt.mtimeSec}`,
        );
      }
      if (process.env.SOURCE_DATE_EPOCH && /^\d+$/.test(process.env.SOURCE_DATE_EPOCH)) {
        const maxEpoch = Number(process.env.SOURCE_DATE_EPOCH);
        if (libEnt.mtimeSec > maxEpoch || metaEnt.mtimeSec > maxEpoch) {
          fail(`${whlName}: 3-tier libzed ZIP mtime exceeds SOURCE_DATE_EPOCH=${maxEpoch}`);
        }
      }
    }

    if (spec.linuxArch) {
      const glibcSummary = maxGlibc ? `GLIBC_${maxGlibc[0]}.${maxGlibc[1]}` : "non-ELF/static";
      console.log(`Verified ${whlName} (tag=${spec.tag}, max_glibc=${glibcSummary})`);
    } else {
      console.log(`Verified ${whlName} (tag=${spec.tag})`);
    }
  }
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
