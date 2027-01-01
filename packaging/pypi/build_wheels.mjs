#!/usr/bin/env node
// Zero-dependency PEP 427 native binary wheel builder for PyPI (`uv tool install zedpl` / `pipx install zedpl`).
// Produces 6 platform wheels shipping zedc, zedc-cross, zedi, and zedsh native executables in
// zedpl.data/scripts/, pure-Zed runtime in zedpl.data/data/lib/zed/rt/{libzed_rt_pure.a,zed_start.o},
// orthogonal backend dynlibs in zedpl.data/data/lib/zed/backends/libzed_*, and 3-tier libzed in
// zedpl.data/data/lib/libzed/{src,zir,libzed.{so,dylib,dll},.zed_meta} with monotonic ZIP mtimes.
import crypto from "node:crypto";
import fs from "node:fs";
import { wheelVersion } from "./wheel_version.mjs";
import path from "node:path";
import zlib from "node:zlib";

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
    "Usage: node packaging/pypi/build_wheels.mjs <VERSION> <BINARIES_ROOT> <OUT_DIR> [--require-pure-rt] [--require-cross] [--require-backends] [--require-libzed]",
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

const version = wheelVersion(versionArg);
const WHEELS = [
  { dir: "x86_64-linux", tag: "manylinux_2_34_x86_64", ext: "", dylibExt: ".so" },
  { dir: "aarch64-linux", tag: "manylinux_2_34_aarch64", ext: "", dylibExt: ".so" },
  { dir: "x86_64-macos", tag: "macosx_11_0_x86_64", ext: "", dylibExt: ".dylib" },
  { dir: "aarch64-macos", tag: "macosx_11_0_arm64", ext: "", dylibExt: ".dylib" },
  { dir: "x86_64-windows", tag: "win_amd64", ext: ".exe", dylibExt: ".dll" },
  { dir: "aarch64-windows", tag: "win_arm64", ext: ".exe", dylibExt: ".dll" },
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

function toDosDateTime(epochSec) {
  const clamped = Math.max(315532800, Math.floor(Number.isFinite(epochSec) ? epochSec : epochT2));
  const d = new Date(clamped * 1000);
  const year = Math.min(2107, Math.max(1980, d.getUTCFullYear()));
  const month = d.getUTCMonth() + 1;
  const day = d.getUTCDate();
  const hours = d.getUTCHours();
  const mins = d.getUTCMinutes();
  const secs = Math.floor(d.getUTCSeconds() / 2);
  const dosTime = ((hours & 0x1f) << 11) | ((mins & 0x3f) << 5) | (secs & 0x1f);
  const dosDate = (((year - 1980) & 0x7f) << 9) | ((month & 0x0f) << 5) | (day & 0x1f);
  return { dosTime, dosDate };
}

function makeZip(entries) {
  const localParts = [];
  const centralParts = [];
  let offset = 0;

  for (const { name, data, mode, mtimeSec } of entries) {
    const nameBuf = Buffer.from(name, "utf8");
    const crc = crc32(data);
    const deflated = zlib.deflateRawSync(data, { level: 9 });
    const useDeflate = deflated.length < data.length;
    const method = useDeflate ? 8 : 0;
    const payload = useDeflate ? deflated : data;
    const { dosTime, dosDate } = toDosDateTime(mtimeSec ?? epochT2);

    const lfh = Buffer.alloc(30);
    lfh.writeUInt32LE(0x04034b50, 0);
    lfh.writeUInt16LE(20, 4);
    lfh.writeUInt16LE(0, 6);
    lfh.writeUInt16LE(method, 8);
    lfh.writeUInt16LE(dosTime, 10);
    lfh.writeUInt16LE(dosDate, 12);
    lfh.writeUInt32LE(crc, 14);
    lfh.writeUInt32LE(payload.length, 18);
    lfh.writeUInt32LE(data.length, 22);
    lfh.writeUInt16LE(nameBuf.length, 26);
    lfh.writeUInt16LE(0, 28);
    localParts.push(lfh, nameBuf, payload);

    const cdh = Buffer.alloc(46);
    cdh.writeUInt32LE(0x02014b50, 0);
    cdh.writeUInt16LE((3 << 8) | 20, 4);
    cdh.writeUInt16LE(20, 6);
    cdh.writeUInt16LE(0, 8);
    cdh.writeUInt16LE(method, 10);
    cdh.writeUInt16LE(dosTime, 12);
    cdh.writeUInt16LE(dosDate, 14);
    cdh.writeUInt32LE(crc, 16);
    cdh.writeUInt32LE(payload.length, 20);
    cdh.writeUInt32LE(data.length, 24);
    cdh.writeUInt16LE(nameBuf.length, 28);
    cdh.writeUInt16LE(0, 30);
    cdh.writeUInt16LE(0, 32);
    cdh.writeUInt16LE(0, 34);
    cdh.writeUInt16LE(0, 36);
    cdh.writeUInt32LE((mode << 16) >>> 0, 38);
    cdh.writeUInt32LE(offset, 42);
    centralParts.push(cdh, nameBuf);

    offset += lfh.length + nameBuf.length + payload.length;
  }

  const centralBuf = Buffer.concat(centralParts);
  const eocd = Buffer.alloc(22);
  eocd.writeUInt32LE(0x06054b50, 0);
  eocd.writeUInt16LE(0, 4);
  eocd.writeUInt16LE(0, 6);
  eocd.writeUInt16LE(entries.length, 8);
  eocd.writeUInt16LE(entries.length, 10);
  eocd.writeUInt32LE(centralBuf.length, 12);
  eocd.writeUInt32LE(offset, 16);
  eocd.writeUInt16LE(0, 20);

  return Buffer.concat([...localParts, centralBuf, eocd]);
}

fs.mkdirSync(outDir, { recursive: true });
const distInfo = `zedpl-${version}.dist-info`;
const dataScripts = `zedpl-${version}.data/scripts`;
const dataRoot = `zedpl-${version}.data/data`;

const metadata = Buffer.from(
  [
    "Metadata-Version: 2.1",
    "Name: zedpl",
    `Version: ${version}`,
    "Summary: Zed programming language toolchain (zedc, zedc-cross, zedi interpreter/JIT, zedsh shell)",
    "Home-page: https://zedpl.org/",
    "License: MIT",
    "Project-URL: Source, https://github.com/ZedPL/zedc",
    `Project-URL: Changelog, https://github.com/ZedPL/zedc/releases/tag/v${versionArg.replace(/^v/, "")}`,
    "Requires-Python: >=3.8",
    "Description-Content-Type: text/markdown",
    "",
    '<p align="center"><img src="https://cdn.jsdelivr.net/gh/ZedPL/zedc@main/docs/assets/logo.png" alt="Zed Programming Language" width="180" /></p>',
    "",
    "# Zed Programming Language (`zedpl`)",
    "",
    "Official native binary distribution of the Zed programming language toolchain (`zedc`, `zedc-cross`, `zedi`, `zedsh`) and orthogonal `libzed_{be,os}_*` backend dynlibs.",
    "",
  ].join("\n"),
  "utf8",
);

const initPy = Buffer.from(
  `"""ZedPL toolchain package (ships native zedc, zedc-cross, zedi, and zedsh binaries)."""\n__version__ = "${version}"\n`,
  "utf8",
);

function readStandaloneRegularFile(filePath, label) {
  let st;
  try {
    st = fs.lstatSync(filePath);
  } catch (_) {
    console.error(`build_wheels: ERROR: missing ${label}: ${filePath}`);
    process.exit(1);
  }
  if (st.isSymbolicLink() || !st.isFile() || st.size <= 0) {
    console.error(`build_wheels: ERROR: ${label} must be a non-empty standalone regular file: ${filePath}`);
    process.exit(1);
  }
  return fs.readFileSync(filePath);
}

function collectFilesNoSymlinks(rootDir, label) {
  const out = [];
  const walk = (cur, relPrefix) => {
    for (const name of fs.readdirSync(cur).sort()) {
      const full = path.join(cur, name);
      const rel = relPrefix ? `${relPrefix}/${name}` : name;
      const st = fs.lstatSync(full);
      if (st.isSymbolicLink()) {
        console.error(`build_wheels: ERROR: symlink forbidden inside ${label}: ${full}`);
        process.exit(1);
      }
      if (st.isDirectory()) {
        walk(full, rel);
      } else if (st.isFile()) {
        out.push({ full, rel, size: st.size });
      }
    }
  };
  walk(rootDir, "");
  return out;
}

for (const w of WHEELS) {
  for (const badSub of ["lib", "lib64"]) {
    const srcBinLib = path.join(binariesRoot, w.dir, "bin", badSub);
    let badExists = false;
    try {
      fs.lstatSync(srcBinLib);
      badExists = true;
    } catch (_) {
      badExists = false;
    }
    if (badExists) {
      console.error(`build_wheels: ERROR: forbidden bin/${badSub} directory present for ${w.dir}: ${srcBinLib}`);
      process.exit(1);
    }
  }
  const tags = w.tag.split(".").map((t) => `Tag: py3-none-${t}`);
  const wheelMeta = Buffer.from(
    ["Wheel-Version: 1.0", "Generator: zedpl-build-wheels", "Root-Is-Purelib: false", ...tags, ""].join("\n"),
    "utf8",
  );
  const entries = [
    { name: "zedpl/__init__.py", data: initPy, mode: 0o100644 },
    { name: `${distInfo}/METADATA`, data: metadata, mode: 0o100644 },
    { name: `${distInfo}/WHEEL`, data: wheelMeta, mode: 0o100644 },
  ];
  for (const bin of ["zedc", "zedi", "zedsh"]) {
    const src = path.join(binariesRoot, w.dir, "bin", `${bin}${w.ext}`);
    entries.push({
      name: `${dataScripts}/${bin}${w.ext}`,
      data: readStandaloneRegularFile(src, `bin/${bin}${w.ext} for ${w.dir}`),
      mode: 0o100755,
    });
  }
  const crossSrc = path.join(binariesRoot, w.dir, "bin", `zedc-cross${w.ext}`);
  let hasCross = false;
  try {
    fs.lstatSync(crossSrc);
    hasCross = true;
  } catch (_) {
    hasCross = false;
  }
  if (hasCross) {
    entries.push({
      name: `${dataScripts}/zedc-cross${w.ext}`,
      data: readStandaloneRegularFile(crossSrc, `bin/zedc-cross${w.ext} for ${w.dir}`),
      mode: 0o100755,
    });
  } else if (requireCross) {
    console.error(`build_wheels: ERROR: missing bin/zedc-cross${w.ext} for ${w.dir}: ${crossSrc}`);
    process.exit(1);
  }

  const pureRtArchiveSrc = path.join(binariesRoot, w.dir, "lib", "zed", "rt", "libzed_rt_pure.a");
  const pureStartObjSrc = path.join(binariesRoot, w.dir, "lib", "zed", "rt", "zed_start.o");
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
    entries.push({
      name: `${dataRoot}/lib/zed/rt/libzed_rt_pure.a`,
      data: readStandaloneRegularFile(pureRtArchiveSrc, `lib/zed/rt/libzed_rt_pure.a for ${w.dir}`),
      mode: 0o100644,
    });
    entries.push({
      name: `${dataRoot}/lib/zed/rt/zed_start.o`,
      data: readStandaloneRegularFile(pureStartObjSrc, `lib/zed/rt/zed_start.o for ${w.dir}`),
      mode: 0o100644,
    });
  }

  const backendsSrcDir = path.join(binariesRoot, w.dir, "lib", "zed", "backends");
  let backendFiles = [];
  if (fs.existsSync(backendsSrcDir) && fs.statSync(backendsSrcDir).isDirectory()) {
    backendFiles = fs
      .readdirSync(backendsSrcDir)
      .filter((name) => name.startsWith("libzed_"))
      .sort()
      .filter((name) => {
        const st = fs.lstatSync(path.join(backendsSrcDir, name));
        if (st.isSymbolicLink()) {
          console.error(`build_wheels: ERROR: symlinked backend dynlib forbidden in wheel for ${w.dir}: ${name}`);
          process.exit(1);
        }
        return st.isFile();
      });
  }
  if (requireBackends && backendFiles.length === 0) {
    console.error(`build_wheels: ERROR: missing lib/zed/backends/libzed_* for ${w.dir}: ${backendsSrcDir}`);
    process.exit(1);
  }
  for (const name of backendFiles) {
    if (!name.endsWith(w.dylibExt)) {
      console.error(`build_wheels: ERROR: backend dynlib ${name} for ${w.dir} must end with ${w.dylibExt}`);
      process.exit(1);
    }
    const src = path.join(backendsSrcDir, name);
    const data = fs.readFileSync(src);
    if (data.length === 0) {
      console.error(`build_wheels: ERROR: empty backend dynlib for ${w.dir}: ${src}`);
      process.exit(1);
    }
    entries.push({
      name: `${dataRoot}/lib/zed/backends/${name}`,
      data,
      mode: w.ext ? 0o100644 : 0o100755,
    });
  }
  if (requireBackends) {
    const stagedSet = new Set(backendFiles);
    for (const stem of CANONICAL_BACKEND_STEMS) {
      const expectedFile = `${stem}${w.dylibExt}`;
      if (!stagedSet.has(expectedFile)) {
        console.error(
          `build_wheels: ERROR: missing canonical backend dynlib ${expectedFile} for ${w.dir} in ${backendsSrcDir}`,
        );
        process.exit(1);
      }
    }
  }

  const libzedSrcDir = path.join(binariesRoot, w.dir, "lib", "libzed");
  let hasLibzed = false;
  try {
    const lzSt = fs.lstatSync(libzedSrcDir);
    if (lzSt.isSymbolicLink() || !lzSt.isDirectory()) {
      console.error(`build_wheels: ERROR: lib/libzed must be a non-symlink directory for ${w.dir}: ${libzedSrcDir}`);
      process.exit(1);
    }
    hasLibzed = true;
  } catch (_) {
    hasLibzed = false;
  }
  if (requireLibzed && !hasLibzed) {
    console.error(`build_wheels: ERROR: missing 3-tier lib/libzed for ${w.dir}: ${libzedSrcDir}`);
    process.exit(1);
  }
  if (hasLibzed) {
    // Reject any symlink anywhere inside lib/libzed before packing.
    collectFilesNoSymlinks(libzedSrcDir, `lib/libzed for ${w.dir}`);
    const expectedLibName = `libzed${w.dylibExt}`;
    const metaPath = path.join(libzedSrcDir, ".zed_meta");
    const libPath = path.join(libzedSrcDir, expectedLibName);
    const metaRawInit = readStandaloneRegularFile(metaPath, `lib/libzed/.zed_meta for ${w.dir}`).toString("utf8");
    const libData = readStandaloneRegularFile(libPath, `lib/libzed/${expectedLibName} for ${w.dir}`);
    if (
      !/^schema_version=libzed\.meta\/v1\r?$/m.test(metaRawInit) ||
      !new RegExp(`^tier3_lib=${expectedLibName.replace(/\./g, "\\.")}\\r?$`, "m").test(metaRawInit)
    ) {
      console.error(`build_wheels: ERROR: invalid .zed_meta headers for ${w.dir}: ${metaPath}`);
      process.exit(1);
    }
    const noSourceDir = /^tier_mode=zero-source\r?$/m.test(metaRawInit);
    const zeroSource = noSourceDir || /^profile=zero-source\r?$/m.test(metaRawInit);
    const srcDir = path.join(libzedSrcDir, "src");
    const zirDir = path.join(libzedSrcDir, "zir");
    if (noSourceDir && fs.existsSync(srcDir)) {
      console.error(`build_wheels: ERROR: unexpected src/ in zero-source package for ${w.dir}`);
      process.exit(1);
    }
    if ((!noSourceDir && (!fs.existsSync(srcDir) || !fs.statSync(srcDir).isDirectory())) || !fs.existsSync(zirDir) || !fs.statSync(zirDir).isDirectory()) {
      console.error(`build_wheels: ERROR: missing src/ or zir/ under lib/libzed for ${w.dir}`);
      process.exit(1);
    }
    const srcFiles = noSourceDir ? [] : collectFilesNoSymlinks(srcDir, `lib/libzed/src for ${w.dir}`);
    const zirFiles = collectFilesNoSymlinks(zirDir, `lib/libzed/zir for ${w.dir}`);
    const srcZed = srcFiles.filter((f) => f.rel.endsWith(".zed"));
    const zirZir = zirFiles.filter((f) => f.rel.endsWith(".zir"));
    if (!zeroSource && srcZed.length === 0) {
      console.error(`build_wheels: ERROR: lib/libzed/src has no .zed files for ${w.dir}`);
      process.exit(1);
    }
    if (zirZir.length === 0) {
      console.error(`build_wheels: ERROR: lib/libzed/zir has no .zir files for ${w.dir}`);
      process.exit(1);
    }
    for (const f of srcFiles) {
      if (f.rel.endsWith(".zed") && f.size <= 0) {
        console.error(`build_wheels: ERROR: empty Tier-1 .zed file for ${w.dir}: ${f.full}`);
        process.exit(1);
      }
      entries.push({
        name: `${dataRoot}/lib/libzed/src/${f.rel}`,
        data: fs.readFileSync(f.full),
        mode: 0o100644,
        mtimeSec: epochT0,
      });
    }
    for (const f of zirFiles) {
      if (f.rel.endsWith(".zir") && f.size <= 0) {
        console.error(`build_wheels: ERROR: empty Tier-2 .zir file for ${w.dir}: ${f.full}`);
        process.exit(1);
      }
      entries.push({
        name: `${dataRoot}/lib/libzed/zir/${f.rel}`,
        data: fs.readFileSync(f.full),
        mode: 0o100644,
        mtimeSec: epochT1,
      });
    }
    const metaUpdated = metaRawInit
      .replace(/^mtime_src_epoch=.*$/m, `mtime_src_epoch=${noSourceDir ? 0 : epochT0}`)
      .replace(/^mtime_zir_epoch=.*$/m, `mtime_zir_epoch=${epochT1}`)
      .replace(/^mtime_lib_epoch=.*$/m, `mtime_lib_epoch=${epochT2}`)
      .replace(/^mtime_meta_epoch=.*$/m, `mtime_meta_epoch=${epochT2}`);
    entries.push({
      name: `${dataRoot}/lib/libzed/${expectedLibName}`,
      data: libData,
      mode: w.ext ? 0o100644 : 0o100755,
      mtimeSec: epochT2,
    });
    entries.push({
      name: `${dataRoot}/lib/libzed/.zed_meta`,
      data: Buffer.from(metaUpdated, "utf8"),
      mode: 0o100644,
      mtimeSec: epochT2,
    });
  }

  const recordLines = entries.map((e) => `${e.name},sha256=${sha256B64Url(e.data)},${e.data.length}`);
  const recordPath = `${distInfo}/RECORD`;
  recordLines.push(`${recordPath},,`);
  entries.push({
    name: recordPath,
    data: Buffer.from(recordLines.join("\n") + "\n", "utf8"),
    mode: 0o100644,
  });

  const whlName = `zedpl-${version}-py3-none-${w.tag}.whl`;
  fs.writeFileSync(path.join(outDir, whlName), makeZip(entries));
  console.log(`Built ${whlName}`);
}
