// Dedicated Web Worker for running the Zed playground WASM compiler off the
// main UI thread so non-terminating user programs can be cancelled cleanly.

import {
  formatWasmTrapDiagnostic,
  isWasmTrapError,
  loadPlaygroundCompiler,
} from './runtime/playground_wasm.js';

export async function handleWorkerMessage(msg, postReply, loader = loadPlaygroundCompiler) {
  const { id, op, source } = msg || {};
  try {
    const compiler = await loader();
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
}

if (typeof self !== 'undefined' && typeof self.addEventListener === 'function' && typeof window === 'undefined') {
  self.addEventListener('message', (event) => {
    handleWorkerMessage(event.data, (payload) => self.postMessage(payload));
  });
}
