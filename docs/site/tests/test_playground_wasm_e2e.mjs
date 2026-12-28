// Canonical tests/ entrypoint delegating to docs/site/runtime/test_playground_wasm_e2e.mjs
// so both `node docs/site/tests/test_playground_wasm_e2e.mjs` and
// `node docs/site/runtime/test_playground_wasm_e2e.mjs` execute the full standalone
// zed_playground.wasm WebAssembly.instantiate E2E verification suite.
import '../runtime/test_playground_wasm_e2e.mjs';
