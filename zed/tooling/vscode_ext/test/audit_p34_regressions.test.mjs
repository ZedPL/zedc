import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import test from "node:test";
import { createRequire } from "node:module";
import { fileURLToPath, pathToFileURL } from "node:url";

const require = createRequire(import.meta.url);
const here = path.dirname(fileURLToPath(import.meta.url));
const extRoot = path.resolve(here, "..");
const pkg = JSON.parse(fs.readFileSync(path.join(extRoot, "package.json"), "utf8"));
const ext = require(path.join(extRoot, "src/extension.js"));

test("P20: notebook renderer entrypoint loads cleanly as an ES module", async () => {
  const entry = pkg.contributes.notebookRenderer[0].entrypoint;
  const rendererUrl = pathToFileURL(path.resolve(extRoot, entry)).href;
  const mod = await import(rendererUrl);
  assert.equal(typeof mod.activate, "function", "ESM renderer must export activate()");
  const api = mod.activate();
  assert.equal(typeof api.renderOutputItem, "function");
});

test("P21: promoteWatchProbeToTest rejects missing observed value and writes a real test block (not a comment)", () => {
  const src = "sq(x: int) -> int = x * x;\n//> sq(7)\n";
  const missing = ext.promoteWatchProbeToTest(src, 1, "");
  assert.equal(missing.ok, false, "must reject empty observed value instead of inventing 0");

  const promoted = ext.promoteWatchProbeToTest(src, 1, "49");
  assert.equal(promoted.ok, true);
  assert.ok(promoted.updatedSource.includes("7 -> 49"), "must include observed result 7 -> 49");
  assert.ok(
    !/^\s*\/\/.*promoted test row/m.test(promoted.updatedSource),
    `must not emit a commented-out test row, got:\n${promoted.updatedSource}`,
  );
});

test("P23: running a single notebook cell with an upstream dep does not trigger #cellCycle", async () => {
  const ctrl = new ext.SketchbookNotebookController(null, {
    evaluator: async (code) => ({ ok: true, value: `eval:${code}` }),
  });
  const singleCell = [
    {
      index: 1,
      document: { getText: () => "y = x + 1;" },
      metadata: { cellId: 1, deps: [0], stratum: "WaveReactive" },
    },
  ];
  const res = await ctrl.executeCells(singleCell, { uri: { toString: () => "file:///nb.znb" } });
  assert.equal(res.ok, true, `expected single-cell run to succeed, got err=${res.err}`);
  assert.equal(res.err, null);
  assert.equal(res.results.length, 1);
});

test("P25: parseJsonLines parses two concatenated JSON messages in one read", () => {
  const chunk = '{"jsonrpc":"2.0","id":1,"result":{"a":1}}{"jsonrpc":"2.0","id":2,"result":{"b":2}}\n';
  const parsed = ext.parseJsonLines(chunk);
  assert.equal(parsed.messages.length, 2);
  assert.equal(parsed.messages[0].id, 1);
  assert.equal(parsed.messages[1].id, 2);
  assert.equal(parsed.remainder.trim(), "");
});
