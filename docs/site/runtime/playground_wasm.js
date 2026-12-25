// Browser & Node.js bridge for the real in-browser Zed compiler + kernel WASM
// (`docs/site/wasm/zed_playground.wasm`, zero external dependencies).

const encoder = new TextEncoder();
const decoder = new TextDecoder();

export const REQUIRED_PLAYGROUND_EXPORTS = Object.freeze({
  memory: 'memory',
  alloc: 'function',
  dealloc: 'function',
  eval_zed: 'function',
  check_zed: 'function',
  format_zed: 'function',
});

let cachedModulePromise = null;
let cachedInstancePromise = null;

async function compileWasmFromUrl(wasmUrl) {
  if (wasmUrl.protocol === 'file:' && typeof process !== 'undefined' && process.versions?.node) {
    const fs = await import('node:fs/promises');
    const bytes = await fs.readFile(wasmUrl);
    return WebAssembly.compile(bytes);
  }
  const resp = await fetch(wasmUrl);
  if (!resp.ok) {
    throw new Error(`Unable to load Zed compiler WebAssembly (HTTP ${resp.status})`);
  }
  const contentType = resp.headers?.get?.('content-type') || '';
  if (
    typeof WebAssembly.compileStreaming === 'function' &&
    (!contentType || contentType.toLowerCase().includes('application/wasm'))
  ) {
    try {
      return await WebAssembly.compileStreaming(resp);
    } catch {
      const retry = await fetch(wasmUrl);
      if (!retry.ok) {
        throw new Error(`Unable to load Zed compiler WebAssembly (HTTP ${retry.status})`);
      }
      return WebAssembly.compile(await retry.arrayBuffer());
    }
  }
  return WebAssembly.compile(await resp.arrayBuffer());
}

/**
 * Fetches, compiles (preferring `WebAssembly.compileStreaming` with `fetch`
 * ArrayBuffer fallback), and ABI-validates `zed_playground.wasm` ONCE into a
 * reusable `WebAssembly.Module` that can be shared across Web Workers via
 * `postMessage` without re-downloading.
 */
export async function compilePlaygroundWasmModule(customUrl) {
  if (!customUrl && cachedModulePromise) {
    return cachedModulePromise;
  }
  const url = customUrl || new URL('../wasm/zed_playground.wasm', import.meta.url);
  const promise = (async () => {
    const mod = await compileWasmFromUrl(url);
    validatePlaygroundWasmModule(mod);
    return mod;
  })().catch((err) => {
    if (!customUrl) cachedModulePromise = null;
    throw err;
  });

  if (!customUrl) {
    cachedModulePromise = promise;
  }
  return promise;
}

export function validatePlaygroundWasmModule(mod) {
  if (!(mod instanceof WebAssembly.Module)) {
    throw new Error('Invalid zed_playground.wasm ABI exports: expected WebAssembly.Module');
  }
  const exportsMap = new Map(
    WebAssembly.Module.exports(mod).map((e) => [e.name, e.kind]),
  );
  for (const [name, expectedKind] of Object.entries(REQUIRED_PLAYGROUND_EXPORTS)) {
    const actualKind = exportsMap.get(name);
    if (actualKind !== expectedKind) {
      throw new Error(
        `Invalid zed_playground.wasm ABI exports: "${name}" expected ${expectedKind}, got ${actualKind ?? 'missing'}`,
      );
    }
  }
  return exportsMap;
}

export function validatePlaygroundInstanceExports(exports) {
  if (!exports || !(exports.memory instanceof WebAssembly.Memory)) {
    throw new Error('Invalid zed_playground.wasm ABI exports: missing WebAssembly.Memory "memory"');
  }
  for (const [name, expectedKind] of Object.entries(REQUIRED_PLAYGROUND_EXPORTS)) {
    if (expectedKind === 'function' && typeof exports[name] !== 'function') {
      throw new Error(`Invalid zed_playground.wasm ABI exports: missing function "${name}"`);
    }
  }
}

export function isWasmTrapError(err) {
  if (!err) return false;
  if (typeof WebAssembly !== 'undefined' && err instanceof WebAssembly.RuntimeError) {
    return true;
  }
  const msg = String(err?.message ?? err);
  return err?.name === 'RuntimeError' || /\bunreachable\b|memory access out of bounds|call stack exhausted/i.test(msg);
}

export function formatWasmTrapDiagnostic(err) {
  const detail = String(err?.message || err || 'unreachable').trim();
  const message = `WebAssembly runtime trap (${detail}) — check for deep recursion or stack overflow`;
  return {
    ok: false,
    trapped: true,
    error: message,
    diagnostics: [
      {
        severity: 'error',
        code: 'E_WASM_TRAP',
        line: 1,
        col: 1,
        message,
      },
    ],
  };
}

export async function instantiatePlaygroundCompiler(mod) {
  validatePlaygroundWasmModule(mod);
  const instance = await WebAssembly.instantiate(mod);
  const exports = instance.exports;
  validatePlaygroundInstanceExports(exports);

  function invoke(fnName, source) {
    const fn = exports[fnName];
    if (typeof fn !== 'function') {
      throw new Error(`Missing WASM export ${fnName}`);
    }
    const input = encoder.encode(String(source ?? ''));
    const inPtr = exports.alloc(input.length) >>> 0;
    if (inPtr === 0) throw new Error('WASM allocator returned null');
    let packed;
    try {
      new Uint8Array(exports.memory.buffer, inPtr, input.length).set(input);
      packed = BigInt(fn(inPtr, input.length));
    } catch (err) {
      if (isWasmTrapError(err)) {
        return formatWasmTrapDiagnostic(err);
      }
      throw err;
    } finally {
      exports.dealloc(inPtr, input.length);
    }

    const outPtr = Number((packed >> 32n) & 0xffffffffn);
    const outLen = Number(packed & 0xffffffffn);
    if (outPtr === 0) throw new Error('WASM returned empty response buffer');
    let jsonText;
    try {
      jsonText = decoder.decode(new Uint8Array(exports.memory.buffer, outPtr, outLen));
    } finally {
      exports.dealloc(outPtr, outLen);
    }
    return JSON.parse(jsonText);
  }

  return {
    evaluate(source) {
      return invoke('eval_zed', source);
    },
    check(source) {
      return invoke('check_zed', source);
    },
    format(source) {
      return invoke('format_zed', source);
    },
  };
}

export async function loadPlaygroundCompiler(customUrl) {
  if (!customUrl && cachedInstancePromise) {
    return cachedInstancePromise;
  }
  const promise = (async () => {
    const mod = await compilePlaygroundWasmModule(customUrl);
    return instantiatePlaygroundCompiler(mod);
  })().catch((err) => {
    if (!customUrl) cachedInstancePromise = null;
    throw err;
  });

  if (!customUrl) {
    cachedInstancePromise = promise;
  }
  return promise;
}

/**
 * Shared D1 artifact validator: verifies all 6 required ABI exports (`memory` +
 * `alloc`, `dealloc`, `eval_zed`, `check_zed`, `format_zed`) with exact export
 * kinds, instantiates the module, and runs a format + check + evaluate smoke
 * round-trip before promoting any candidate `.wasm`.
 */
export async function validatePlaygroundWasmArtifact(customUrl) {
  const compiler = await loadPlaygroundCompiler(customUrl);
  const formatted = compiler.format('main()->int=1+2;');
  if (
    !formatted ||
    formatted.ok !== true ||
    typeof formatted.formatted !== 'string' ||
    !formatted.formatted.includes('main() -> int = 1 + 2;')
  ) {
    throw new Error(`Playground WASM format_zed round-trip failed: ${JSON.stringify(formatted)}`);
  }

  const checked = compiler.check(formatted.formatted);
  if (!checked || checked.ok !== true || !Array.isArray(checked.diagnostics) || checked.diagnostics.length !== 0) {
    throw new Error(`Playground WASM check_zed round-trip failed: ${JSON.stringify(checked)}`);
  }

  const evaluated = compiler.evaluate(formatted.formatted);
  if (!evaluated || evaluated.ok !== true || evaluated.value !== '3') {
    throw new Error(`Playground WASM eval_zed round-trip failed: ${JSON.stringify(evaluated)}`);
  }

  const badChecked = compiler.check('x = 1 + "oops";');
  if (!badChecked || badChecked.ok !== false || !Array.isArray(badChecked.diagnostics) || badChecked.diagnostics.length === 0) {
    throw new Error(`Playground WASM check_zed negative check failed: ${JSON.stringify(badChecked)}`);
  }

  return {
    ok: true,
    exports: Object.keys(REQUIRED_PLAYGROUND_EXPORTS),
    formatted: formatted.formatted,
    value: evaluated.value,
  };
}

/**
 * Creates a clean playground runner backed directly by `zed_playground.wasm`,
 * supporting arbitrary live Zed edits, syntax/type/unit diagnostics, and
 * canonical formatting right in the browser.
 */
export function createPlaygroundRunner(loader = loadPlaygroundCompiler) {
  async function runOp(op, source) {
    try {
      const compiler = await loader();
      return compiler[op](source);
    } catch (err) {
      if (isWasmTrapError(err)) {
        return formatWasmTrapDiagnostic(err);
      }
      throw err;
    }
  }
  return {
    evaluate(source) {
      return runOp('evaluate', source);
    },
    check(source) {
      return runOp('check', source);
    },
    format(source) {
      return runOp('format', source);
    },
  };
}

if (typeof window !== 'undefined') {
  window.ZedPlayground = createPlaygroundRunner();
  window.dispatchEvent(new CustomEvent('zed-runner-ready'));
}
