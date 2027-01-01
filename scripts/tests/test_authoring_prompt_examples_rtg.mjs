// Strict RED->GREEN compile+run verification test for CLAUDE_AUDIT W14:
//   1. Ensures `Utf8String.from_codepoint` NEVER appears in `design/ZED_AUTHORING_PROMPT.md`
//      or `zed/selfhost/zedc/mcp_resources_prompts_data.zed` (only `from_codepoint(cp)`),
//      and confirms the compiler rejects `Utf8String.from_codepoint(65)`.
//   2. Ensures evergreen docs (`README.md`, `design/ZED_AUTHORING_PROMPT.md`) stay version-free
//      (zero hardcoded `v0.x.y` tokens) and never teach optional `;` on non-bound `if`/`for`.
//   3. Extracts and compiles+runs EVERY positive Zed `<pre><code>` example from
//      `design/ZED_AUTHORING_PROMPT.md` with `/tmp/stage2_latest` (and `/tmp/stage2_v21_s0`),
//      linking and executing natively under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.
//   4. Compiles+runs standalone executable programs proving EVERY language claim taught in
//      `design/ZED_AUTHORING_PROMPT.md` and `zed/selfhost/zedc/mcp_resources_prompts_data.zed`.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, '../..');

const ZEDC = process.env.ZEDC || process.env.ZED_COMPILER || '/tmp/stage2_latest';
const ZEDC_V21 = process.env.ZEDC_V21 || ZEDC;
const RT_SHIM_OBJ = process.env.ZED_RT_SHIM_OBJ || '';
const MAIN_SHIM_OBJ = process.env.ZED_MAIN_SHIM_OBJ || '';
const USE_LEGACY_C_SHIM = Boolean(RT_SHIM_OBJ || MAIN_SHIM_OBJ || process.env.ZED_LEGACY_C_SHIM === '1');
const CC = process.env.CC || 'cc';

function resolveLd() {
  if (process.env.ZED_LD) return process.env.ZED_LD;
  for (const cand of ['ld.lld', 'ld']) {
    const r = spawnSync('sh', ['-c', `command -v ${cand}`], { encoding: 'utf8' });
    if (r.status === 0 && r.stdout.trim()) return r.stdout.trim();
  }
  return '';
}

assert.ok(fs.existsSync(ZEDC), `Missing compiler: ${ZEDC}`);
assert.ok(fs.existsSync(ZEDC_V21), `Missing v21 compiler: ${ZEDC_V21}`);
if (USE_LEGACY_C_SHIM) {
  assert.ok(fs.existsSync(RT_SHIM_OBJ), `Missing legacy runtime shim obj: ${RT_SHIM_OBJ}`);
  assert.ok(fs.existsSync(MAIN_SHIM_OBJ), `Missing legacy main shim obj: ${MAIN_SHIM_OBJ}`);
}

const promptPath = path.join(repoRoot, 'design/ZED_AUTHORING_PROMPT.md');
const mcpDataPath = path.join(repoRoot, 'zed/selfhost/zedc/mcp_resources_prompts_data.zed');
const readmePath = path.join(repoRoot, 'README.md');

const promptMd = fs.readFileSync(promptPath, 'utf8');
const mcpDataZed = fs.readFileSync(mcpDataPath, 'utf8');
const readmeMd = fs.readFileSync(readmePath, 'utf8');

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'zed_w14_rtg_'));
let PURE_RT_ARCHIVE = process.env.ZED_RT_PURE_ARCHIVE || '';
let PURE_START_OBJ = process.env.ZED_START_OBJ || '';
const LD_BIN = USE_LEGACY_C_SHIM ? '' : resolveLd();

if (!USE_LEGACY_C_SHIM) {
  assert.ok(LD_BIN, 'Missing pure static ELF linker (ld.lld or ld)');
  if (!PURE_RT_ARCHIVE || !PURE_START_OBJ) {
    const sibRt = path.resolve(path.dirname(ZEDC), '../lib/zed/rt');
    if (fs.existsSync(path.join(sibRt, 'libzed_rt_pure.a')) && fs.existsSync(path.join(sibRt, 'zed_start.o'))) {
      PURE_RT_ARCHIVE = path.join(sibRt, 'libzed_rt_pure.a');
      PURE_START_OBJ = path.join(sibRt, 'zed_start.o');
    } else {
      const stageDir = path.join(tmpDir, 'pure_rt_stage');
      const st = spawnSync(
        'bash',
        [path.join(repoRoot, 'scripts/build_pure_zed_release.sh'), 'stage-pure-rt', '--stage-dir', stageDir, '--compiler', ZEDC],
        { cwd: repoRoot, encoding: 'utf8' },
      );
      assert.equal(st.status, 0, `[W14] stage-pure-rt failed:\n${st.stderr}\n${st.stdout}`);
      PURE_RT_ARCHIVE = path.join(stageDir, 'lib/zed/rt/libzed_rt_pure.a');
      PURE_START_OBJ = path.join(stageDir, 'lib/zed/rt/zed_start.o');
    }
  }
}

function decodeHtmlEntities(s) {
  return s
    .replace(/<[^>]+>/g, '')
    .replaceAll('&lt;', '<')
    .replaceAll('&gt;', '>')
    .replaceAll('&amp;', '&')
    .replaceAll('&quot;', '"')
    .replaceAll('&#39;', "'");
}

function checkOnly(compiler, name, src) {
  const zedPath = path.join(tmpDir, `${name}.zed`);
  fs.writeFileSync(zedPath, src);
  return spawnSync(compiler, ['check', zedPath], { cwd: repoRoot, encoding: 'utf8' });
}

function compileAndRunStrict(compiler, name, src, wantExit = 0, runArgs = []) {
  const zedPath = path.join(tmpDir, `${name}.zed`);
  const objPath = path.join(tmpDir, `${name}.o`);
  const binPath = path.join(tmpDir, `${name}.bin`);
  fs.writeFileSync(zedPath, src);

  const chk = spawnSync(compiler, ['check', zedPath], { cwd: repoRoot, encoding: 'utf8' });
  assert.equal(
    chk.status,
    0,
    `[W14] check failed (${compiler}) for ${name}:\n--- source ---\n${src}\n--- stderr ---\n${chk.stderr}\n--- stdout ---\n${chk.stdout}`,
  );

  const emit = spawnSync(compiler, ['emit-obj', zedPath, objPath], { cwd: repoRoot, encoding: 'utf8' });
  assert.equal(
    emit.status,
    0,
    `[W14] emit-obj failed (${compiler}) for ${name}:\n${emit.stderr}\n${emit.stdout}`,
  );

  const link = USE_LEGACY_C_SHIM
    ? spawnSync(
        CC,
        [objPath, RT_SHIM_OBJ, MAIN_SHIM_OBJ, '-lm', '-lpthread', '-ldl', '-o', binPath],
        { cwd: repoRoot, encoding: 'utf8' },
      )
    : spawnSync(
        LD_BIN,
        [
          '-static',
          '-nostdlib',
          '--build-id=none',
          '-e',
          '_start',
          '--wrap=__rt_sys_mmap',
          '--wrap=__rt_sys_munmap',
          PURE_START_OBJ,
          objPath,
          '--start-group',
          PURE_RT_ARCHIVE,
          '--end-group',
          '-o',
          binPath,
        ],
        { cwd: repoRoot, encoding: 'utf8' },
      );
  assert.equal(link.status, 0, `[W14] link failed for ${name}:\n${link.stderr}`);
  if (!USE_LEGACY_C_SHIM) fs.chmodSync(binPath, 0o755);

  const run = spawnSync(binPath, runArgs, {
    cwd: repoRoot,
    encoding: 'utf8',
    env: { ...process.env, ZED_S1_VERIFY_LIVE_ZERO: '1', ZED_RT_STRICT: '1' },
  });
  assert.equal(run.signal, null, `[W14] ${name} terminated with signal ${run.signal}`);
  assert.equal(
    run.stderr.trim(),
    '',
    `[W14] ${name} emitted strict-mode/leak stderr:\n${run.stderr}`,
  );
  if (wantExit !== null) {
    assert.equal(
      run.status,
      wantExit,
      `[W14] strict run exit mismatch for ${name}: got=${run.status}, want=${wantExit}\nstdout=${run.stdout}\nstderr=${run.stderr}`,
    );
  }
  return run;
}

const legacyUndottedLoopSupport = new Map();
function needsLegacyLoopDotStrip(compiler) {
  if (!legacyUndottedLoopSupport.has(compiler)) {
    const probe = checkOnly(
      compiler,
      `probe_dot_loop_${legacyUndottedLoopSupport.size}`,
      'main() -> int = loop i { initial .x = 0; while i < 1; .x\' = .x + 1; }.x;\n',
    );
    legacyUndottedLoopSupport.set(compiler, probe.status !== 0);
  }
  return legacyUndottedLoopSupport.get(compiler);
}

// Legacy bootstrap compilers (stage2_v20/v21) predate the post-b62b51d29 mandatory `.acc`/`.acc'`
// dot-prefix in expression position; only strip leading `.` when the probed compiler rejects dotted syntax.
function adaptBootstrapLoopDotSyntax(compiler, src) {
  if (!needsLegacyLoopDotStrip(compiler)) return src;
  const vars = [...src.matchAll(/\binitial\s+\.([A-Za-z_][A-Za-z0-9_]*)\b/g)].map((m) => m[1]);
  if (vars.length === 0) return src;
  let out = src;
  for (const v of new Set(vars)) {
    out = out.replace(new RegExp(`(?<!\\binitial\\s+|\\})(?<!\\w)\\.${v}(?=['\\s*.),;\\]])`, 'g'), v);
  }
  return out;
}

try {
  // 1. Documentation hygiene checks (W14 + evergreen version-free standing rule).
  assert.equal(
    promptMd.includes('Utf8String.from_codepoint'),
    false,
    'W14 FAIL: design/ZED_AUTHORING_PROMPT.md must not teach invalid Utf8String.from_codepoint(cp)',
  );
  assert.ok(
    promptMd.includes('from_codepoint(cp)'),
    'W14 FAIL: design/ZED_AUTHORING_PROMPT.md must teach valid from_codepoint(cp)',
  );
  assert.equal(
    mcpDataZed.includes('Utf8String.from_codepoint'),
    false,
    'W14 FAIL: mcp_resources_prompts_data.zed must not teach invalid Utf8String.from_codepoint(cp)',
  );
  assert.ok(
    mcpDataZed.includes('from_codepoint(cp)'),
    'W14 FAIL: mcp_resources_prompts_data.zed must teach valid from_codepoint(cp)',
  );
  assert.equal(
    /\bv0\.\d+\.\d+\b/i.test(readmeMd),
    false,
    'W14 standing rule: README.md must remain version-free',
  );
  assert.equal(
    /\bv0\.\d+\.\d+\b/i.test(promptMd),
    false,
    'W14 standing rule: design/ZED_AUTHORING_PROMPT.md must remain version-free',
  );
  assert.equal(
    /optional\s+`;`\s+on\s+non-bound\s+`if`\/`for`|optional\s+on\s+non-bound\s+`if`\/`for`/i.test(promptMd),
    false,
    'W14 standing rule: ZED_AUTHORING_PROMPT.md must never teach optional `;` on non-bound if/for',
  );
  assert.equal(
    /optional\s+`;`\s+on\s+non-bound\s+`if`\/`for`|optional\s+on\s+non-bound\s+`if`\/`for`/i.test(mcpDataZed),
    false,
    'W14 standing rule: mcp_resources_prompts_data.zed must never teach optional `;` on non-bound if/for',
  );

  // 2. Negative control: Utf8String.from_codepoint(65) MUST be rejected by all configured compilers.
  for (const comp of [...new Set([ZEDC, ZEDC_V21])]) {
    const badCp = checkOnly(comp, 'neg_utf8_from_cp', 'main() -> Utf8String = Utf8String.from_codepoint(65);\n');
    assert.notEqual(
      badCp.status,
      0,
      `W14 negative control (${comp}): Utf8String.from_codepoint(65) must be rejected`,
    );
  }

  // 3. Extract and compile+run EVERY positive `<pre><code>` block from ZED_AUTHORING_PROMPT.md!
  const codeBlocks = [...promptMd.matchAll(/<pre><code>([\s\S]*?)<\/code><\/pre>/g)].map((m) =>
    decodeHtmlEntities(m[1]),
  );
  assert.ok(codeBlocks.length >= 14, `Expected >= 14 code blocks in ZED_AUTHORING_PROMPT.md, found ${codeBlocks.length}`);

  const expectedByBlock = {
    0: { comp: ZEDC, rc: 80 },
    2: { comp: ZEDC, rc: 33 },
    4: { comp: ZEDC, rc: 181 },
    5: { comp: ZEDC, rc: 101 },
    6: { comp: ZEDC, rc: 41 },
    7: { comp: ZEDC, rc: 0 },
    8: { comp: ZEDC_V21, rc: 38 },
    10: { comp: ZEDC, rc: 18 },
    11: { comp: ZEDC, rc: 28 },
    13: { comp: ZEDC, rc: 59 },
    14: { comp: ZEDC, rc: 5 },
    15: { comp: ZEDC, rc: 99 },
    16: { comp: ZEDC, rc: 0, stdout: 'ok\n' },
    17: { comp: ZEDC, rc: 0, stdout: '10' },
  };

  let verifiedPromptBlocks = 0;
  let skippedRejectedBlocks = 0;
  for (let i = 0; i < codeBlocks.length; i += 1) {
    const raw = codeBlocks[i].trim();
    if (raw.includes('✗ Rejected')) {
      skippedRejectedBlocks += 1;
      continue;
    }
    let runnable = raw + '\n';
    if (!/\bmain\s*\(/.test(raw)) {
      if (raw.includes('format_byte(')) {
        runnable +=
          'main() -> int = if my_hex(10) == "a" && my_hex_lut(15) == "f" && format_byte(255) == "ff" && format_digit(7) == "7" then 0 else 1;\n';
      } else {
        runnable += 'main() -> int = 0;\n';
      }
    }
    if (runnable.includes('target::has_intrinsic(')) {
      // Replace target::has_intrinsic compile-time branch with direct parity check of both bodies.
      runnable = runnable.replace(
        /bit_weight[\s\S]*$/,
        'bit_weight(x: int[0..=255]) -> int = if popcount_swar8(x) == popcount_loop8(x) then popcount_swar8(x) else -1;\nmain() -> int = bit_weight(181);\n',
      );
    }
    const spec = expectedByBlock[i] || { comp: ZEDC, rc: null };
    runnable = adaptBootstrapLoopDotSyntax(spec.comp, runnable);

    const run = compileAndRunStrict(spec.comp, `prompt_block_${i}`, runnable, spec.rc);
    if (spec.stdout !== undefined) {
      assert.equal(run.stdout, spec.stdout, `[W14] prompt_block_${i} stdout mismatch`);
    }
    verifiedPromptBlocks += 1;
  }
  assert.equal(verifiedPromptBlocks, 14, `Expected all 14 positive prompt blocks verified, got ${verifiedPromptBlocks}`);
  assert.equal(skippedRejectedBlocks, 4, `Expected 4 rejected-example blocks, got ${skippedRejectedBlocks}`);

  // 4. Compile+run dedicated proof tests for EVERY language claim in ZED_AUTHORING_PROMPT.md
  //    and mcp_resources_prompts_data.zed (closing every row of the W14 audit table!).
  const claimTests = [
    {
      name: 'claim_from_codepoint',
      compilers: [ZEDC, ZEDC_V21],
      src: `
main() -> int {
    a = from_codepoint(65);
    z = from_codepoint(90);
    if a == "A" && z == "Z" then 0 else 1
}
`,
    },
    {
      name: 'claim_with_punning',
      compilers: [ZEDC_V21],
      src: `
struct Pt { x: int, y: int }
main() -> int {
    p = Pt(x: 1, y: 2);
    x = 9;
    q = p with { x };
    if q.x == 9 && q.y == 2 then 0 else 1
}
`,
    },
    {
      name: 'claim_contextual_kw_fields',
      compilers: [ZEDC_V21],
      src: `
struct Meta { desc: Utf8String, test: int, emit: bool }
main() -> int {
    m = Meta(desc: "ok", test: 7, emit: true);
    m2 = m with { test = 11 };
    if m2.desc == "ok" && m2.test == 11 && m2.emit then 0 else 1
}
`,
    },
    {
      name: 'claim_max_min_f64',
      compilers: [ZEDC, ZEDC_V21],
      src: `
main() -> int {
    hi = max(1.5, 3.25);
    lo = min(-2.5, 4.0);
    if hi == 3.25 && lo == -2.5 then 0 else 1
}
`,
    },
    {
      name: 'claim_str_contains_and_utf8_f64',
      compilers: [ZEDC, ZEDC_V21],
      src: `
main() -> int {
    s = "hello world";
    fs = Utf8String(2.5);
    if s.contains("world") && !s.contains("xyz") && fs.contains("2.5") then 0 else 1
}
`,
    },
    {
      name: 'claim_struct_array_eq',
      compilers: [ZEDC, ZEDC_V21],
      src: `
struct Pair { a: int, b: int }
main() -> int {
    xs = [Pair(a: 1, b: 2), Pair(a: 3, b: 4)];
    ys = [Pair(a: 1, b: 2), Pair(a: 3, b: 4)];
    zs = [Pair(a: 1, b: 2), Pair(a: 3, b: 5)];
    if xs == ys && xs != zs then 0 else 1
}
`,
    },
    {
      name: 'claim_int_f64_not_finite',
      compilers: [ZEDC, ZEDC_V21],
      src: `
conv(x: f64) -> int = int(x) else #notFinite -> @sentinel -1;
main() -> int {
    n = conv(42.9);
    m = conv(-7.8);
    if n == 42 && m == -7 then 0 else 1
}
`,
    },
    {
      name: 'claim_else_is_precedence',
      compilers: [ZEDC],
      src: `
maybe_div(a: int, b: int) -> int | #divByZero = a div b;
main() -> int {
    ok1 = maybe_div(10, 0) else #divByZero -> #zero is #zero;
    ok2 = maybe_div(10, 2) else #divByZero -> #zero is int;
    ok3 = maybe_div(10, 0) else #divByZero -> (@sentinel 0) is int;
    if ok1 && ok2 && ok3 then 0 else 1
}
`,
    },
    {
      name: 'claim_else_is_paren',
      compilers: [ZEDC, ZEDC_V21],
      src: `
maybe_div(a: int, b: int) -> int | #divByZero = a div b;
main() -> int {
    ok = (maybe_div(10, 0) else #divByZero -> @sentinel 0) is int;
    if ok then 0 else 1
}
`,
    },
    {
      name: 'claim_wildcard_adt_discard',
      compilers: [ZEDC],
      src: `
type Shape = #circle(int) | #square(int);
make_s(b: bool) -> Shape = if b then #circle(7) else #square(4);
main() -> int {
    s = make_s(true);
    _ = s;
    0
}
`,
    },
    {
      name: 'claim_wildcard_struct_discard',
      compilers: [ZEDC, ZEDC_V21],
      src: `
struct Boxed { v: int }
main() -> int {
    b = Boxed(v: 7);
    _ = b;
    0
}
`,
    },
    {
      name: 'claim_quat_and_oct',
      compilers: [ZEDC, ZEDC_V21],
      src: `
main() -> int {
    q = quat(1.0, 0.0, 1.0, 0.0);
    o = oct(1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0);
    if normSq(q) == 2.0 && normSq(o) == 1.0 then 0 else 1
}
`,
    },
    {
      name: 'claim_mix_pe',
      compilers: [ZEDC_V21],
      src: `
add_k(k: int, x: int) -> int = k + x;
main() -> int {
    r = mix(add_k, 10)(32);
    if r == 42 then 0 else 1
}
`,
    },
  ];

  let totalClaimRuns = 0;
  for (const tc of claimTests) {
    const uniqComps = [...new Set(tc.compilers)];
    for (let j = 0; j < uniqComps.length; j += 1) {
      compileAndRunStrict(uniqComps[j], `${tc.name}_c${j}`, tc.src, 0);
      totalClaimRuns += 1;
    }
  }

  console.log(
    `W14_AUTHORING_PROMPT_EXAMPLES_RTG_PASS: promptBlocks=${verifiedPromptBlocks}, claims=${claimTests.length} (${totalClaimRuns} native strict runs, 0 leaks)`,
  );
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
