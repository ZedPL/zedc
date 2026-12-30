// Real Node.js WebAssembly.instantiate end-to-end verification test for
// `zed_playground.wasm` (`docs/site/runtime/test_playground_wasm_e2e.mjs`).
//
// Verifies zero WASM imports, all 6 required browser ABI exports (`memory`,
// `alloc`, `dealloc`, `eval_zed`, `check_zed`, `format_zed`), real evaluation
// (arithmetic, recursion, strings, clean non-trapping syntax/type errors),
// static checking, deterministic formatting, and bounded linear memory growth
// under repeated `alloc` + call + `dealloc` cycles.
//
// Usage:
//   node docs/site/runtime/test_playground_wasm_e2e.mjs [--wasm <path>] [--cycles <N>]
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

import {
  REQUIRED_PLAYGROUND_EXPORTS,
  validatePlaygroundInstanceExports,
  validatePlaygroundWasmArtifact,
  validatePlaygroundWasmModule,
} from './playground_wasm.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const defaultWasmPath = path.resolve(here, '../wasm/zed_playground.wasm');
const encoder = new TextEncoder();
const decoder = new TextDecoder();

function usage() {
  console.log(
    [
      'Usage: node docs/site/runtime/test_playground_wasm_e2e.mjs [OPTIONS]',
      '',
      'Options:',
      `  --wasm <path>     Path to zed_playground.wasm (default: ${defaultWasmPath})`,
      '  --cycles <N>      Number of steady-state alloc/call/dealloc cycles (default: 150)',
      '  -h, --help        Show this help message and exit',
    ].join('\n'),
  );
}

function parseCliArgs(argv) {
  let wasmPath = defaultWasmPath;
  let cycles = 150;
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === '-h' || arg === '--help') {
      usage();
      process.exit(0);
    } else if (arg === '--wasm') {
      if (i + 1 >= argv.length) {
        throw new Error('--wasm requires a file path');
      }
      wasmPath = path.resolve(argv[i + 1]);
      i += 1;
    } else if (arg.startsWith('--wasm=')) {
      wasmPath = path.resolve(arg.slice('--wasm='.length));
    } else if (arg === '--cycles') {
      if (i + 1 >= argv.length) {
        throw new Error('--cycles requires a positive integer');
      }
      cycles = Number.parseInt(argv[i + 1], 10);
      i += 1;
    } else if (arg.startsWith('--cycles=')) {
      cycles = Number.parseInt(arg.slice('--cycles='.length), 10);
    } else {
      throw new Error(`Unknown option: ${arg}`);
    }
  }
  if (!Number.isInteger(cycles) || cycles <= 0) {
    throw new Error(`--cycles must be a positive integer, got: ${cycles}`);
  }
  return { wasmPath, cycles };
}

/**
 * Directly exercises the raw WebAssembly ABI (`alloc`, `memory`, `eval_zed`/
 * `check_zed`/`format_zed`, `dealloc`) without relying on bridge wrappers.
 */
function invokeRawAbi(exports, fnName, source) {
  const input = encoder.encode(source);
  const rawInPtr = exports.alloc(input.length);
  assert.equal(
    typeof rawInPtr,
    'number',
    `alloc(${input.length}) must return an i32 number, got ${typeof rawInPtr}`,
  );
  const inPtr = rawInPtr >>> 0;
  assert.ok(inPtr > 0, `alloc(${input.length}) returned null pointer 0`);
  assert.ok(
    inPtr + input.length <= exports.memory.buffer.byteLength,
    `alloc(${input.length}) span [${inPtr}, ${inPtr + input.length}) exceeds linear memory (${exports.memory.buffer.byteLength}B)`,
  );

  let packed;
  try {
    new Uint8Array(exports.memory.buffer, inPtr, input.length).set(input);
    const rawPacked = exports[fnName](inPtr, input.length);
    assert.equal(
      typeof rawPacked,
      'bigint',
      `${fnName}(inPtr, len) must return packed i64 bigint, got ${typeof rawPacked}`,
    );
    packed = rawPacked;
  } finally {
    exports.dealloc(inPtr, input.length);
  }

  const outPtr = Number((packed >> 32n) & 0xffffffffn);
  const outLen = Number(packed & 0xffffffffn);
  assert.ok(outPtr > 0, `${fnName} returned null output pointer (packed=0x${packed.toString(16)})`);
  assert.ok(outLen > 0, `${fnName} returned empty output length (packed=0x${packed.toString(16)})`);
  assert.notEqual(
    outPtr,
    inPtr,
    `${fnName} echoed input pointer ${inPtr} instead of allocating a disjoint output buffer`,
  );
  assert.ok(
    outPtr + outLen <= exports.memory.buffer.byteLength,
    `${fnName} output span [${outPtr}, ${outPtr + outLen}) exceeds linear memory (${exports.memory.buffer.byteLength}B)`,
  );

  let jsonText;
  try {
    jsonText = decoder.decode(new Uint8Array(exports.memory.buffer, outPtr, outLen));
  } finally {
    exports.dealloc(outPtr, outLen);
  }

  let parsed;
  try {
    parsed = JSON.parse(jsonText);
  } catch (err) {
    throw new Error(`${fnName} returned invalid JSON (${err.message}): ${jsonText.slice(0, 200)}`);
  }
  return { parsed, jsonText, inPtr, outPtr, outLen };
}

function assertStructuredError(res, label) {
  assert.equal(res.ok, false, `${label}: expected ok=false, got ${JSON.stringify(res)}`);
  assert.notEqual(res.trapped, true, `${label}: must not trigger a WASM runtime trap`);
  assert.ok(
    typeof res.error === 'string' && res.error.length > 0,
    `${label}: expected non-empty error string, got ${JSON.stringify(res)}`,
  );
  assert.ok(
    Array.isArray(res.diagnostics),
    `${label}: expected diagnostics array, got ${JSON.stringify(res)}`,
  );
  assert.ok(
    !res.diagnostics.some((d) => d?.code === 'E_WASM_TRAP'),
    `${label}: diagnostics must not report E_WASM_TRAP`,
  );
}

function assertStructuredDiagnostics(res, label) {
  assertStructuredError(res, label);
  assert.ok(
    res.diagnostics.length > 0,
    `${label}: expected at least one structured diagnostic, got ${JSON.stringify(res)}`,
  );
  for (const d of res.diagnostics) {
    assert.ok(typeof d.code === 'string' && d.code.length > 0, `${label}: missing diagnostic code`);
    assert.ok(
      typeof d.severity === 'string' && d.severity.length > 0,
      `${label}: missing diagnostic severity`,
    );
    assert.ok(
      typeof d.message === 'string' && d.message.length > 0,
      `${label}: missing diagnostic message`,
    );
    assert.ok(Number.isInteger(d.line) && d.line >= 1, `${label}: invalid diagnostic line ${d.line}`);
    assert.ok(Number.isInteger(d.col) && d.col >= 1, `${label}: invalid diagnostic col ${d.col}`);
  }
}

async function main() {
  const { wasmPath, cycles } = parseCliArgs(process.argv.slice(2));
  const bytes = await fs.readFile(wasmPath);

  // 1. Validate binary format, zero host imports, and exact 6 ABI exports.
  assert.ok(bytes.byteLength >= 8, `WASM file too small: ${bytes.byteLength} bytes`);
  assert.equal(WebAssembly.validate(bytes), true, `WebAssembly.validate rejected ${wasmPath}`);

  const mod = new WebAssembly.Module(bytes);
  const imports = WebAssembly.Module.imports(mod);
  assert.equal(
    imports.length,
    0,
    `Standalone zed_playground.wasm must have 0 imports, found: ${imports.map((im) => `${im.module}.${im.name}`).join(', ')}`,
  );

  const exportsMap = validatePlaygroundWasmModule(mod);
  for (const [name, kind] of Object.entries(REQUIRED_PLAYGROUND_EXPORTS)) {
    assert.equal(exportsMap.get(name), kind, `Export "${name}" must have kind "${kind}"`);
  }

  // Instantiate directly via WebAssembly.instantiate (zero importObject).
  const instance = await WebAssembly.instantiate(mod);
  const { exports } = instance;
  validatePlaygroundInstanceExports(exports);

  // Verify shared playground_wasm.js bridge artifact validator as well.
  const bridgeCheck = await validatePlaygroundWasmArtifact(pathToFileURL(wasmPath));
  assert.equal(bridgeCheck.ok, true);

  // 2. Verify `eval_zed`: arithmetic, recursion (fact(5) == 120), strings, syntax/type errors.
  const evalArith = invokeRawAbi(exports, 'eval_zed', 'main() -> int = 1 + 2 * 3;').parsed;
  assert.equal(evalArith.ok, true, `eval_zed arithmetic failed: ${JSON.stringify(evalArith)}`);
  assert.notEqual(evalArith.trapped, true);
  assert.equal(evalArith.value, '7');
  assert.equal(evalArith.canonical, 'int:7');
  assert.deepEqual(evalArith.diagnostics, []);

  const factSrc = [
    'fact(n: int) -> int = if n <= 1 then 1 else n * fact(n - 1);',
    'main() -> int = fact(5);',
  ].join('\n');
  const evalFact = invokeRawAbi(exports, 'eval_zed', factSrc).parsed;
  assert.equal(evalFact.ok, true, `eval_zed fact(5) failed: ${JSON.stringify(evalFact)}`);
  assert.notEqual(evalFact.trapped, true);
  assert.equal(evalFact.value, '120');
  assert.equal(evalFact.canonical, 'int:120');
  assert.deepEqual(evalFact.diagnostics, []);

  const evalStr = invokeRawAbi(exports, 'eval_zed', 'main() -> Utf8String = "hello " ++ "zed";').parsed;
  assert.equal(evalStr.ok, true, `eval_zed string failed: ${JSON.stringify(evalStr)}`);
  assert.notEqual(evalStr.trapped, true);
  assert.equal(evalStr.value, '"hello zed"');
  assert.ok(
    evalStr.canonical === 'str:hello zed' || evalStr.canonical === 'str:"hello zed"',
    `eval_zed string canonical unexpected: ${evalStr.canonical}`,
  );
  assert.deepEqual(evalStr.diagnostics, []);

  // Exact arbitrary-precision BigInt recursion (C61: fact(25) == 15511210043330985984000000).
  const fact25Src = [
    'fact(n: int) -> int = if n <= 1 then 1 else n * fact(n - 1);',
    'fact(25)',
  ].join('\n');
  const evalFact25 = invokeRawAbi(exports, 'eval_zed', fact25Src).parsed;
  assert.equal(evalFact25.ok, true, `eval_zed fact(25) failed: ${JSON.stringify(evalFact25)}`);
  assert.notEqual(evalFact25.trapped, true);
  assert.equal(evalFact25.value, '15511210043330985984000000');
  assert.equal(evalFact25.canonical, 'int:15511210043330985984000000');
  assert.deepEqual(evalFact25.diagnostics, []);

  // Loop generations: private trailing `acc'` and dot-exposed `.acc` loop accumulator.
  const loopForm3Src = [
    'loop i {',
    '  initial acc = 0;',
    '  while i < 5;',
    "  acc' = acc + i;",
    "  acc'",
    '}',
  ].join('\n');
  const evalLoopForm3 = invokeRawAbi(exports, 'eval_zed', loopForm3Src).parsed;
  assert.equal(evalLoopForm3.ok, true, `eval_zed loop acc' failed: ${JSON.stringify(evalLoopForm3)}`);
  assert.equal(evalLoopForm3.canonical, 'int:10');
  assert.deepEqual(evalLoopForm3.diagnostics, []);

  const loopDotAccSrc = [
    'loop i {',
    '  initial .acc = 0;',
    '  while i < 5;',
    "  .acc' = .acc + i;",
    '}.acc',
  ].join('\n');
  const evalLoopDotAcc = invokeRawAbi(exports, 'eval_zed', loopDotAccSrc).parsed;
  assert.equal(evalLoopDotAcc.ok, true, `eval_zed loop .acc failed: ${JSON.stringify(evalLoopDotAcc)}`);
  assert.equal(evalLoopDotAcc.canonical, 'int:10');
  assert.deepEqual(evalLoopDotAcc.diagnostics, []);

  // Algebraic reduction `>< (+)` composed with arithmetic `+ 1` (static non-empty + dynamic else #empty).
  const reduceSrc = [
    'sumPlusOne(xs: [int]) -> int = (xs >< (+) else #empty -> @sentinel 0) + 1;',
    'x = [1, 2, 3, 4];',
    '.staticSum = (x >< (+)) + 1;',
    '.dynamicSum = sumPlusOne(x);',
    '.emptySum = sumPlusOne([]);',
  ].join('\n');
  const evalReduce = invokeRawAbi(exports, 'eval_zed', reduceSrc).parsed;
  assert.equal(evalReduce.ok, true, `eval_zed >< (+) + 1 failed: ${JSON.stringify(evalReduce)}`);
  assert.equal(evalReduce.fields?.staticSum?.canonical, 'int:11');
  assert.equal(evalReduce.fields?.dynamicSum?.canonical, 'int:11');
  assert.equal(evalReduce.fields?.emptySum?.canonical, 'int:1');
  assert.deepEqual(evalReduce.diagnostics, []);

  // Hurwitz normed division algebras: complex, quat, oct (`normSq` and `conj`).
  const hurwitzSrc = [
    'z = complex(3.0, 4.0);',
    'q = quat(1.0, [2.0, 3.0, 4.0]);',
    'o = oct(1.0, [2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0]);',
    '.cNorm = normSq(z);',
    '.cConj = conj(z);',
    '.qNorm = normSq(q);',
    '.oNorm = normSq(o);',
  ].join('\n');
  const evalHurwitz = invokeRawAbi(exports, 'eval_zed', hurwitzSrc).parsed;
  assert.equal(evalHurwitz.ok, true, `eval_zed Hurwitz algebras failed: ${JSON.stringify(evalHurwitz)}`);
  assert.notEqual(evalHurwitz.trapped, true);
  assert.equal(evalHurwitz.fields?.cNorm?.surface, '25.0');
  assert.equal(evalHurwitz.fields?.qNorm?.surface, '30.0');
  assert.equal(evalHurwitz.fields?.oNorm?.surface, '204.0');
  assert.ok(
    String(evalHurwitz.fields?.cConj?.surface || '').includes('c_im: -4.0'),
    `eval_zed complex conj mismatch: ${JSON.stringify(evalHurwitz.fields?.cConj)}`,
  );
  assert.deepEqual(evalHurwitz.diagnostics, []);

  const evalSynErr = invokeRawAbi(exports, 'eval_zed', 'main() -> int = (1 + ;').parsed;
  assertStructuredDiagnostics(evalSynErr, 'eval_zed syntax error');

  const evalTypeErr = invokeRawAbi(exports, 'eval_zed', 'x = 1 + "oops";').parsed;
  assertStructuredDiagnostics(evalTypeErr, 'eval_zed type error');

  // 3. Verify `check_zed`: valid modules + structured diagnostics on syntax/type errors.
  const chkValid = invokeRawAbi(exports, 'check_zed', factSrc).parsed;
  assert.equal(chkValid.ok, true, `check_zed valid module failed: ${JSON.stringify(chkValid)}`);
  assert.notEqual(chkValid.trapped, true);
  assert.deepEqual(chkValid.diagnostics, []);

  const chkTypeErr = invokeRawAbi(exports, 'check_zed', 'x = 1 + "oops";').parsed;
  assertStructuredDiagnostics(chkTypeErr, 'check_zed type error');

  const chkSynErr = invokeRawAbi(exports, 'check_zed', 'main( -> int = 1;').parsed;
  assertStructuredDiagnostics(chkSynErr, 'check_zed syntax error');

  // 4. Verify `format_zed`: deterministic + idempotent canonical formatting and clean error handling.
  const fmtSimple = invokeRawAbi(exports, 'format_zed', 'main()->int=1+2;').parsed;
  assert.equal(fmtSimple.ok, true, `format_zed simple failed: ${JSON.stringify(fmtSimple)}`);
  assert.notEqual(fmtSimple.trapped, true);
  assert.ok(
    typeof fmtSimple.formatted === 'string' && fmtSimple.formatted.includes('main() -> int = 1 + 2;'),
    `format_zed simple unexpected output: ${JSON.stringify(fmtSimple)}`,
  );

  const messyFact = 'fact(n:int)->int=if n<=1 then 1 else n*fact(n-1);\nmain()->int=fact(5);';
  const fmtA = invokeRawAbi(exports, 'format_zed', messyFact).parsed;
  const fmtB = invokeRawAbi(exports, 'format_zed', messyFact).parsed;
  assert.equal(fmtA.ok, true, `format_zed messy failed: ${JSON.stringify(fmtA)}`);
  assert.equal(fmtA.formatted, fmtB.formatted, 'format_zed must be deterministic across calls');
  assert.ok(
    fmtA.formatted.includes('fact(n: int) -> int =') && fmtA.formatted.includes('main() -> int = fact(5);'),
    `format_zed messy missing canonical spacing: ${JSON.stringify(fmtA.formatted)}`,
  );
  const fmtIdem = invokeRawAbi(exports, 'format_zed', fmtA.formatted).parsed;
  assert.equal(fmtIdem.ok, true);
  assert.equal(fmtIdem.formatted, fmtA.formatted, 'format_zed must be idempotent');

  const fmtSynErr = invokeRawAbi(exports, 'format_zed', 'x = 1 +').parsed;
  assertStructuredError(fmtSynErr, 'format_zed syntax error');

  // 5. Verify bounded linear memory growth across repeated alloc/dealloc and full ABI call cycles.
  for (let i = 0; i < 20; i += 1) {
    const p = exports.alloc(256) >>> 0;
    assert.ok(p > 0);
    exports.dealloc(p, 256);
  }
  const memBeforeRawLoop = exports.memory.buffer.byteLength;
  for (let i = 0; i < 500; i += 1) {
    const sz = 64 + (i % 8) * 64;
    const p = exports.alloc(sz) >>> 0;
    assert.ok(p > 0, `raw alloc(${sz}) returned 0 at iter ${i}`);
    new Uint8Array(exports.memory.buffer, p, sz).fill(i & 0xff);
    exports.dealloc(p, sz);
  }
  const rawAllocGrowth = exports.memory.buffer.byteLength - memBeforeRawLoop;
  assert.ok(
    rawAllocGrowth <= 1024 * 1024,
    `Excessive linear memory growth during raw alloc/dealloc loop: +${rawAllocGrowth} bytes`,
  );

  const cycleCases = [
    ['eval_zed', 'main() -> int = 19 + 23;'],
    ['eval_zed', factSrc],
    ['eval_zed', 'main() -> Utf8String = "hello " ++ "zed";'],
    ['eval_zed', 'x = 1 + "oops";'],
    ['check_zed', factSrc],
    ['check_zed', 'main( -> int = 1;'],
    ['format_zed', messyFact],
  ];
  // Warm up internal allocator pools before measuring steady-state growth.
  for (let i = 0; i < 21; i += 1) {
    const [fnName, src] = cycleCases[i % cycleCases.length];
    invokeRawAbi(exports, fnName, src);
  }
  const memAfterWarmup = exports.memory.buffer.byteLength;
  for (let i = 0; i < cycles; i += 1) {
    const [fnName, src] = cycleCases[i % cycleCases.length];
    const { parsed } = invokeRawAbi(exports, fnName, src);
    assert.notEqual(parsed.trapped, true, `Cycle ${i} (${fnName}) trapped`);
  }
  const memAfterSteady = exports.memory.buffer.byteLength;
  const steadyGrowth = memAfterSteady - memAfterWarmup;
  const maxAllowedSteadyGrowth = 2 * 1024 * 1024;
  assert.ok(
    steadyGrowth <= maxAllowedSteadyGrowth,
    `Runaway linear memory leak across ${cycles} cycles: grew by ${steadyGrowth} bytes (${memAfterWarmup} -> ${memAfterSteady})`,
  );

  console.log(
    `PLAYGROUND_WASM_E2E_OK: wasm=${path.basename(wasmPath)} (${bytes.byteLength}B) `
      + `imports=0 exports=6/6 cycles=${cycles} `
      + `rawAllocGrowth=${rawAllocGrowth}B steadyGrowth=${steadyGrowth}B mem=${memAfterSteady}B`,
  );
}

main().catch((err) => {
  console.error(`PLAYGROUND_WASM_E2E_FAIL: ${err?.stack || err}`);
  process.exit(1);
});
