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

export const WASM_DOWNLOAD_TIMEOUT_MS = 30_000;
export const WASM_DOWNLOAD_TIMEOUT_MESSAGE =
  'Timed out downloading Zed compiler WebAssembly (> 30s) — check your connection and retry';

let cachedModulePromise = null;
let cachedInstancePromise = null;
let lastLoadFailed = false;

function createDownloadTimeoutError(timeoutMs) {
  const secs = Math.max(1, Math.round(timeoutMs / 1000));
  const message =
    timeoutMs === WASM_DOWNLOAD_TIMEOUT_MS
      ? WASM_DOWNLOAD_TIMEOUT_MESSAGE
      : `Timed out downloading Zed compiler WebAssembly (> ${secs}s) — check your connection and retry`;
  const err = new Error(message);
  err.code = 'E_WASM_LOAD_TIMEOUT';
  err.downloadTimedOut = true;
  err.retryable = true;
  return err;
}

function raceWithAbort(promise, signal, makeAbortErr) {
  if (!signal) return promise;
  if (signal.aborted) {
    promise.catch(() => {});
    return Promise.reject(makeAbortErr());
  }
  return new Promise((resolve, reject) => {
    const onAbort = () => {
      reject(makeAbortErr());
    };
    signal.addEventListener('abort', onAbort, { once: true });
    promise.then(
      (val) => {
        signal.removeEventListener('abort', onAbort);
        resolve(val);
      },
      (err) => {
        signal.removeEventListener('abort', onAbort);
        reject(err);
      },
    );
  });
}

async function compileWasmFromUrl(wasmUrl, { timeoutMs = WASM_DOWNLOAD_TIMEOUT_MS, signal } = {}) {
  if (wasmUrl.protocol === 'file:' && typeof process !== 'undefined' && process.versions?.node) {
    const fs = await import('node:fs/promises');
    const bytes = await fs.readFile(wasmUrl);
    return WebAssembly.compile(bytes);
  }
  const controller = new AbortController();
  let timedOut = false;
  const onExternalAbort = () => controller.abort();
  if (signal) {
    if (signal.aborted) {
      controller.abort();
    } else {
      signal.addEventListener('abort', onExternalAbort, { once: true });
    }
  }
  const timer =
    Number.isFinite(timeoutMs) && timeoutMs > 0
      ? setTimeout(() => {
          timedOut = true;
          controller.abort();
        }, timeoutMs)
      : null;

  const makeAbortErr = () => {
    if (timedOut) return createDownloadTimeoutError(timeoutMs);
    const err = new Error('Zed compiler WebAssembly download was canceled — click Run to retry');
    err.code = 'E_WASM_LOAD_ABORTED';
    err.retryable = true;
    return err;
  };

  const fetchInit = lastLoadFailed
    ? { signal: controller.signal, cache: 'reload' }
    : { signal: controller.signal };

  try {
    const resp = await raceWithAbort(
      fetch(wasmUrl, fetchInit),
      controller.signal,
      makeAbortErr,
    );
    if (!resp.ok) {
      const err = new Error(`Unable to load Zed compiler WebAssembly (HTTP ${resp.status})`);
      err.code = 'E_WASM_HTTP';
      err.status = resp.status;
      err.retryable = true;
      throw err;
    }
    const contentType = resp.headers?.get?.('content-type') || '';
    const mimeEssence = contentType.split(';')[0].trim().toLowerCase();
    if (
      typeof WebAssembly.compileStreaming === 'function' &&
      (!mimeEssence || mimeEssence === 'application/wasm')
    ) {
      try {
        return await raceWithAbort(
          WebAssembly.compileStreaming(resp),
          controller.signal,
          makeAbortErr,
        );
      } catch (streamErr) {
        if (timedOut || controller.signal.aborted) {
          throw timedOut ? createDownloadTimeoutError(timeoutMs) : streamErr;
        }
        const retry = await raceWithAbort(
          fetch(wasmUrl, fetchInit),
          controller.signal,
          makeAbortErr,
        );
        if (!retry.ok) {
          const err = new Error(`Unable to load Zed compiler WebAssembly (HTTP ${retry.status})`);
          err.code = 'E_WASM_HTTP';
          err.status = retry.status;
          err.retryable = true;
          throw err;
        }
        const bytes = await raceWithAbort(retry.arrayBuffer(), controller.signal, makeAbortErr);
        return await raceWithAbort(WebAssembly.compile(bytes), controller.signal, makeAbortErr);
      }
    }
    const bytes = await raceWithAbort(resp.arrayBuffer(), controller.signal, makeAbortErr);
    return await raceWithAbort(WebAssembly.compile(bytes), controller.signal, makeAbortErr);
  } catch (err) {
    if (timedOut) {
      throw createDownloadTimeoutError(timeoutMs);
    }
    if (controller.signal.aborted && err?.name === 'AbortError') {
      throw makeAbortErr();
    }
    throw err;
  } finally {
    if (timer !== null) clearTimeout(timer);
    if (signal) signal.removeEventListener('abort', onExternalAbort);
  }
}

/**
 * Fetches, compiles (preferring `WebAssembly.compileStreaming` with `fetch`
 * ArrayBuffer fallback), and ABI-validates `zed_playground.wasm` ONCE into a
 * reusable `WebAssembly.Module` that can be shared across Web Workers via
 * `postMessage` without re-downloading. Enforces an `AbortController` download
 * timeout (default 30s) so stalled transfers fail cleanly and remain retryable.
 */
export async function compilePlaygroundWasmModule(customUrlOrOptions, maybeOptions) {
  let customUrl = customUrlOrOptions;
  let options = maybeOptions || {};
  if (customUrl && typeof customUrl === 'object' && !(customUrl instanceof URL)) {
    options = customUrl;
    customUrl = options.url;
  }
  if (!customUrl && cachedModulePromise) {
    return cachedModulePromise;
  }
  const url = customUrl || new URL('../wasm/zed_playground.wasm', import.meta.url);
  const promise = (async () => {
    const mod = await compileWasmFromUrl(url, options);
    validatePlaygroundWasmModule(mod);
    if (!customUrl) lastLoadFailed = false;
    return mod;
  })().catch((err) => {
    if (!customUrl) {
      cachedModulePromise = null;
      lastLoadFailed = true;
    }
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
  const imports = WebAssembly.Module.imports(mod);
  if (imports.length > 0) {
    const desc = imports.slice(0, 4).map((im) => `${im.module}.${im.name}`).join(', ');
    throw new Error(
      `Invalid zed_playground.wasm ABI exports: unexpected WASM import(s): ${desc}`,
    );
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
    let trapped = false;
    try {
      new Uint8Array(exports.memory.buffer, inPtr, input.length).set(input);
      packed = BigInt(fn(inPtr, input.length));
    } catch (err) {
      if (isWasmTrapError(err)) {
        trapped = true;
        return formatWasmTrapDiagnostic(err);
      }
      throw err;
    } finally {
      if (trapped) {
        try {
          exports.dealloc(inPtr, input.length);
        } catch {
          // Ignore secondary dealloc failure after a WASM runtime trap.
        }
      } else {
        exports.dealloc(inPtr, input.length);
      }
    }

    const outPtr = Number((packed >> 32n) & 0xffffffffn);
    const outLen = Number(packed & 0xffffffffn);
    if (outPtr === 0) throw new Error('WASM returned empty response buffer');
    const memLen = exports.memory.buffer.byteLength;
    if (outLen === 0 || outPtr + outLen > memLen) {
      const err = new Error(
        `WASM ${fnName} returned out-of-bounds response buffer (ptr=${outPtr}, len=${outLen}, mem=${memLen})`,
      );
      err.code = 'E_WASM_BOUNDS';
      throw err;
    }
    let jsonText;
    try {
      jsonText = decoder.decode(new Uint8Array(exports.memory.buffer, outPtr, outLen));
    } finally {
      exports.dealloc(outPtr, outLen);
    }
    try {
      return JSON.parse(jsonText);
    } catch (parseErr) {
      const err = new Error(
        `WASM ${fnName} returned malformed JSON response: ${parseErr?.message || parseErr}`,
      );
      err.code = 'E_WASM_BAD_JSON';
      throw err;
    }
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
 * Shared D1 artifact validator: verifies zero unexpected imports and all 6 required
 * ABI exports (`memory` + `alloc`, `dealloc`, `eval_zed`, `check_zed`, `format_zed`)
 * with exact export kinds, instantiates the module, and runs a format + check +
 * evaluate smoke round-trip (rejecting WASM traps on both positive and negative
 * checks) before promoting any candidate `.wasm`.
 */
export async function validatePlaygroundWasmArtifact(customUrl) {
  let compiler;
  if (customUrl instanceof WebAssembly.Module) {
    compiler = await instantiatePlaygroundCompiler(customUrl);
  } else {
    let targetUrl = customUrl;
    if (typeof targetUrl === 'string') {
      if (/^(?:https?|file):\/\//i.test(targetUrl)) {
        targetUrl = new URL(targetUrl);
      } else if (typeof process !== 'undefined' && process.versions?.node) {
        const [{ default: path }, { pathToFileURL }] = await Promise.all([
          import('node:path'),
          import('node:url'),
        ]);
        targetUrl = pathToFileURL(path.resolve(targetUrl));
      } else {
        targetUrl = new URL(targetUrl, import.meta.url);
      }
    }
    compiler = await loadPlaygroundCompiler(targetUrl);
  }

  const formatted = compiler.format('main()->int=1+2;');
  if (
    !formatted ||
    formatted.trapped === true ||
    formatted.ok !== true ||
    typeof formatted.formatted !== 'string' ||
    !formatted.formatted.includes('main() -> int = 1 + 2;')
  ) {
    throw new Error(`Playground WASM format_zed round-trip failed: ${JSON.stringify(formatted)}`);
  }

  const checked = compiler.check(formatted.formatted);
  if (
    !checked ||
    checked.trapped === true ||
    checked.ok !== true ||
    !Array.isArray(checked.diagnostics) ||
    checked.diagnostics.length !== 0
  ) {
    throw new Error(`Playground WASM check_zed round-trip failed: ${JSON.stringify(checked)}`);
  }

  const evaluated = compiler.evaluate(formatted.formatted);
  if (!evaluated || evaluated.trapped === true || evaluated.ok !== true || evaluated.value !== '3') {
    throw new Error(`Playground WASM eval_zed round-trip failed: ${JSON.stringify(evaluated)}`);
  }

  const badChecked = compiler.check('x = 1 + "oops";');
  if (
    !badChecked ||
    badChecked.trapped === true ||
    badChecked.ok !== false ||
    !Array.isArray(badChecked.diagnostics) ||
    badChecked.diagnostics.length === 0 ||
    badChecked.diagnostics.some((d) => d?.code === 'E_WASM_TRAP')
  ) {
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
