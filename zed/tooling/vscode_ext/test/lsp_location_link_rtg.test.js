"use strict";

const assert = require("assert");
const providers = require("../src/lspProviders");

class Position {
  constructor(line, character) {
    this.line = line;
    this.character = character;
  }
}
class Range {
  constructor(start, end) {
    this.start = start;
    this.end = end;
  }
}
class Location {
  constructor(uri, range) {
    this.uri = uri;
    this.range = range;
  }
}
class Diagnostic {
  constructor(range, message, severity) {
    this.range = range;
    this.message = message;
    this.severity = severity;
  }
}

async function main() {
  let defProvider = null;
  const mockVs = {
    Position,
    Range,
    Location,
    Diagnostic,
    DiagnosticSeverity: { Error: 0, Warning: 1, Information: 2, Hint: 3 },
    Uri: { parse: (s) => ({ toString: () => s, value: s }) },
    languages: {
      createDiagnosticCollection: () => ({ set() {}, dispose() {} }),
      registerDefinitionProvider: (_lang, p) => {
        defProvider = p;
        return { dispose() {} };
      },
    },
  };
  const fakeClient = {
    definition: async () => [
      {
        originSelectionRange: { start: { line: 0, character: 4 }, end: { line: 0, character: 7 } },
        targetUri: "file:///mod.zed",
        targetRange: { start: { line: 10, character: 0 }, end: { line: 12, character: 1 } },
        targetSelectionRange: { start: { line: 10, character: 0 }, end: { line: 10, character: 3 } },
      },
    ],
  };
  providers.registerLspLanguageProviders(mockVs, { subscriptions: [] }, () => fakeClient);
  const res = await defProvider.provideDefinition(
    { uri: { toString: () => "file:///main.zed" }, getText: () => "foo" },
    new Position(0, 5)
  );
  assert.strictEqual(res.length, 1, "LocationLink must not be dropped by provideDefinition");
  assert.strictEqual(res[0].targetUri.toString(), "file:///mod.zed");
  assert.strictEqual(res[0].targetRange.start.line, 10);
  assert.strictEqual(res[0].targetSelectionRange.end.character, 3);
  assert.strictEqual(res[0].originSelectionRange.start.character, 4);

  // Also test DiagnosticTag forwarding
  const diagMap = new Map();
  const coll = { set: (u, ds) => diagMap.set(u.toString(), ds) };
  providers.applyPublishedDiagnostics(mockVs, coll, {
    uri: "file:///main.zed",
    diagnostics: [
      {
        range: { start: { line: 1, character: 0 }, end: { line: 1, character: 2 } },
        message: "unused",
        severity: 2,
        code: "W_UNUSED",
        tags: [1],
      },
    ],
  });
  const ds = diagMap.get("file:///main.zed");
  assert.strictEqual(ds.length, 1);
  assert.deepStrictEqual(ds[0].tags, [1], "DiagnosticTag array must be forwarded");

  console.log("LSP_LOCATION_LINK_RTG_OK");
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
