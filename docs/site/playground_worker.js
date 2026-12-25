// Dedicated Web Worker for running the Zed playground WASM compiler off the
// main UI thread so non-terminating user programs can be cancelled cleanly.
// Accepts a pre-compiled `WebAssembly.Module` via `{ type: 'init', module }`
// so respawning a worker after a timeout or trap needs zero re-download.

import {
  formatWasmTrapDiagnostic,
  instantiatePlaygroundCompiler,
  isWasmTrapError,
  loadPlaygroundCompiler,
} from './runtime/playground_wasm.js';

export function createWorkerMessageHandler(defaultLoader = loadPlaygroundCompiler) {
  let initializedCompilerPromise = null;

  return async function handleMessage(msg, postReply, loader) {
    const payload = msg || {};
    if (payload.type === 'init') {
      const effectiveLoader = loader || defaultLoader;
      initializedCompilerPromise = (async () => {
        if (payload.module) {
          return instantiatePlaygroundCompiler(payload.module);
        }
        return effectiveLoader();
      })().catch((err) => {
        initializedCompilerPromise = null;
        throw err;
      });
      try {
        await initializedCompilerPromise;
        postReply({ type: 'ready', ok: true });
      } catch (err) {
        postReply({ type: 'ready', ok: false, error: String(err?.message || err) });
      }
      return;
    }

    const { id, op, source } = payload;
    try {
      const compiler = await (loader ? loader() : initializedCompilerPromise || defaultLoader());
      let result;
      if (op === 'evaluate') {
        result = compiler.evaluate(source);
      } else if (op === 'check') {
        result = compiler.check(source);
      } else if (op === 'format') {
        result = compiler.format(source);
      } else {
        throw new Error(`Unknown playground worker operation: ${String(op)}`);
      }
      postReply({ id, ok: true, result });
    } catch (err) {
      if (isWasmTrapError(err)) {
        postReply({ id, ok: true, result: formatWasmTrapDiagnostic(err) });
        return;
      }
      postReply({ id, ok: false, error: String(err?.message || err) });
    }
  };
}

export const handleWorkerMessage = createWorkerMessageHandler();

if (typeof self !== 'undefined' && typeof self.addEventListener === 'function' && typeof window === 'undefined') {
  self.addEventListener('message', (event) => {
    handleWorkerMessage(event.data, (payload) => self.postMessage(payload));
  });
}
