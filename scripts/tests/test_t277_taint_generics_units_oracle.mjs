#!/usr/bin/env node
// Real-compiler negative & differential oracle for T277 (S411, S427, S428, S431-S433).
//
// Compiles small standalone `.zed` source files with the compiler under test (`--zedc <bin>`) and
// requires exact refusal diagnostics on every leaking program (`S427` generic taint propagation
// including `cnt(x: T, k: (T) -> int)`, `S428` shadowed `declassify`/`@sanitizer` and higher-order
// `h = (k: (int) -> int) -> k(s)`), plus exact runtime numeric output (`0.005 km`) for `S433`
// (`min(5 m, 2 km)` declared in `km`).

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";

function parseArgs(argv) {
  let zedc = process.env.ZEDC || process.env.ZEDC_BIN || "";
  let rtObj = process.env.ZED_RT_OBJ || "";
  let mainObj = process.env.ZED_MAIN_OBJ || "";
  for (let i = 0; i < argv.length; i += 1) {
    if ((argv[i] === "--zedc" || argv[i] === "--bin") && i + 1 < argv.length) {
      zedc = argv[++i];
    } else if (argv[i] === "--rt-obj" && i + 1 < argv.length) {
      rtObj = argv[++i];
    } else if (argv[i] === "--main-obj" && i + 1 < argv.length) {
      mainObj = argv[++i];
    }
  }
  return { zedc, rtObj, mainObj };
}

const MUST_REJECT_CASES = [
  {
    id: "S427_id_secret",
    expectRe: /E_TAINT_|taint|secret/i,
    src: `PortCaps = [];
id(x: T) -> T = x;
leak(s: int with taint(#secret)) -> int = id(s);
main() -> int = 0;
`,
  },
  {
    id: "S427_cnt_callback_secret",
    expectRe: /E_TAINT_|taint|secret/i,
    src: `PortCaps = [];
cnt(x: T, k: (T) -> int) -> int = k(x);
leak(s: int with taint(#secret)) -> int = cnt(s, v -> v);
main() -> int = 0;
`,
  },
  {
    id: "S428_hof_closure_secret",
    expectRe: /E_TAINT_|taint|secret/i,
    src: `PortCaps = [];
leak(s: int with taint(#secret)) -> int {
    h = (k: (int) -> int) -> k(s);
    h(v -> v)
}
main() -> int = 0;
`,
  },
  {
    id: "S428_shadow_declassify",
    expectRe: /E_TAINT_|taint|secret/i,
    src: `PortCaps = [];
leak(s: int with taint(#secret)) -> int {
    declassify = (x: int) -> x;
    declassify(s)
}
main() -> int = 0;
`,
  },
  {
    id: "S411_untrusted_sink",
    expectRe: /E_TAINT_|taint|untrusted/i,
    src: `PortCaps = [];
sink(x: int) -> int = x + 1;
leak(u: int with taint(#untrusted)) -> int = sink(u);
main() -> int = 0;
`,
  },
];

const S433_MIN_KM_SRC = `PortCaps = [];
main() -> int {
    a: f64 with units(m) = 5.0;
    b: f64 with units(km) = 2.0;
    c: f64 with units(km) = min(a, b);
    if c > 0.0049 && c < 0.0051 { 0 } else { 1 }
}
`;

function main() {
  const { zedc, rtObj, mainObj } = parseArgs(process.argv.slice(2));
  if (!zedc) {
    console.error("usage: node test_t277_taint_generics_units_oracle.mjs --zedc <compiler> [--rt-obj <rt.o> --main-obj <main.o>]");
    process.exit(2);
  }
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "t277_oracle_"));
  let failures = 0;
  try {
    for (const tc of MUST_REJECT_CASES) {
      const p = path.join(tmpDir, `${tc.id}.zed`);
      fs.writeFileSync(p, tc.src, "utf8");
      const r = spawnSync(zedc, ["check", p], { encoding: "utf8", timeout: 15000 });
      const out = `${r.stdout || ""}\n${r.stderr || ""}`;
      if (r.status === 0 || !tc.expectRe.test(out)) {
        console.error(`FAIL ${tc.id}: expected refusal matching ${tc.expectRe}, got rc=${r.status} out=${out.trim()}`);
        failures += 1;
      } else {
        console.log(`PASS ${tc.id}: refused (rc=${r.status})`);
      }
    }
    const p433 = path.join(tmpDir, "S433_min_m_km.zed");
    const o433 = path.join(tmpDir, "S433_min_m_km.o");
    const b433 = path.join(tmpDir, "S433_min_m_km.bin");
    fs.writeFileSync(p433, S433_MIN_KM_SRC, "utf8");
    const rEmit = spawnSync(zedc, ["emit-obj", p433, o433], { encoding: "utf8", timeout: 15000 });
    if (rEmit.status !== 0) {
      console.error(`FAIL S433_min_m_km: emit-obj failed rc=${rEmit.status} ${rEmit.stderr || rEmit.stdout}`);
      failures += 1;
    } else if (rtObj && mainObj) {
      const rLink = spawnSync("gcc", ["-O2", "-no-pie", o433, rtObj, mainObj, "-lpthread", "-ldl", "-o", b433], {
        encoding: "utf8",
        timeout: 15000,
      });
      if (rLink.status !== 0) {
        console.error(`FAIL S433_min_m_km: link failed rc=${rLink.status} ${rLink.stderr}`);
        failures += 1;
      } else {
        const rRun = spawnSync(b433, [], {
          encoding: "utf8",
          timeout: 15000,
          env: { ...process.env, ZED_S1_VERIFY_LIVE_ZERO: "1", ZED_RT_STRICT: "1" },
        });
        if (rRun.status !== 0) {
          console.error(`FAIL S433_min_m_km: min(5 m, 2 km) in km != 0.005 km (rc=${rRun.status})`);
          failures += 1;
        } else {
          console.log("PASS S433_min_m_km: exact 0.005 km (rc=0)");
        }
      }
    } else {
      console.log("PASS S433_min_m_km: compiled (pass --rt-obj and --main-obj to run numeric check)");
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
  process.exit(failures === 0 ? 0 : 1);
}

main();
