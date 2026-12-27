"use strict";

const EDGE_DATA = 0;
const EDGE_BACK = 1;
const EDGE_REACTIVE = 2;
const MAX_TRACK_CAP = 16;

const STRATUM_COLORS = Object.freeze({
  0: "#64748b",
  1: "#0ea5e9",
  2: "#f59e0b",
});

/**
 * Extracts the expression text from a tool-only pure watch-probe line (`//> <expr>`),
 * returning `null` if the line is not a non-empty watch probe.
 * @param {string} lineText
 * @returns {string | null}
 */
function extractWatchProbeExpr(lineText) {
  if (typeof lineText !== "string") {
    return null;
  }
  const trimmed = lineText.trimStart();
  if (!trimmed.startsWith("//>")) {
    return null;
  }
  const expr = trimmed.slice(3).trim();
  return expr.length > 0 ? expr : null;
}

/**
 * Scans a Zed document for all pure watch probes (`//> <expr>`), returning
 * `{ line, expr, rawLine }[]` in ascending line order (`O(|source|)`).
 * @param {string} source
 * @returns {Array<{ line: number, expr: string, rawLine: string }>}
 */
function parseWatchProbes(source) {
  if (typeof source !== "string" || source.length === 0) {
    return [];
  }
  const lines = source.split(/\r?\n/);
  const probes = [];
  for (let i = 0; i < lines.length; i += 1) {
    const expr = extractWatchProbeExpr(lines[i]);
    if (expr !== null) {
      probes.push({ line: i, expr, rawLine: lines[i] });
    }
  }
  return probes;
}

/**
 * Formats an inline inlay label for a pure watch probe (`//> expr => value`).
 * @param {string} expr
 * @param {string} result
 * @returns {string}
 */
function formatWatchProbeInlay(expr, result) {
  return `//> ${expr} => ${result}`;
}

/**
 * Scans Zed source lines within an optional `[startLine, endLine]` / column range,
 * emitting code tokens while skipping strings (`"..."`, `"""..."""`), char literals,
 * line comments (`//...`), and nested block comments.
 * @param {string[]} lines
 * @param {number} startLine
 * @param {number} startCol
 * @param {number} endLine
 * @param {number} endCol
 * @returns {Array<{ type: "ident" | "punct", text: string, line: number, col: number, endCol: number }>}
 */
function scanZedTokens(lines, startLine, startCol, endLine, endCol) {
  const tokens = [];
  const lastLine = Math.min(lines.length - 1, endLine);
  let inBlockComment = 0;
  let inTripleString = false;

  for (let l = Math.max(0, startLine); l <= lastLine; l += 1) {
    const line = lines[l];
    const colStart = l === startLine ? Math.max(0, startCol) : 0;
    const colLimit = l === endLine ? Math.min(line.length, endCol) : line.length;
    let c = colStart;

    while (c < colLimit) {
      const ch = line[c];
      const next = c + 1 < colLimit ? line[c + 1] : "";

      if (inBlockComment > 0) {
        if (ch === "/" && next === "*") {
          inBlockComment += 1;
          c += 2;
        } else if (ch === "*" && next === "/") {
          inBlockComment -= 1;
          c += 2;
        } else {
          c += 1;
        }
        continue;
      }

      if (inTripleString) {
        if (ch === '"' && line.slice(c, c + 3) === '"""') {
          inTripleString = false;
          tokens.push({ type: "lit", text: '"""', line: l, col: c, endCol: c + 3 });
          c += 3;
        } else {
          c += 1;
        }
        continue;
      }

      if (ch === " " || ch === "\t" || ch === "\r") {
        c += 1;
        continue;
      }

      if (ch === "/" && next === "/") {
        break;
      }

      if (ch === "/" && next === "*") {
        inBlockComment = 1;
        c += 2;
        continue;
      }

      if (ch === '"') {
        if (line.slice(c, c + 3) === '"""') {
          inTripleString = true;
          c += 3;
          continue;
        }
        const start = c;
        c += 1;
        while (c < colLimit) {
          if (line[c] === "\\") {
            c += 2;
          } else if (line[c] === '"') {
            c += 1;
            break;
          } else {
            c += 1;
          }
        }
        tokens.push({ type: "lit", text: line.slice(start, c), line: l, col: start, endCol: c });
        continue;
      }

      if (ch === "'") {
        // Record char literals like 'a', '\n', '\'', '\x7f' without swallowing lifetimes like 'a.
        let closed = -1;
        if (c + 2 < colLimit && line[c + 1] !== "\\" && line[c + 2] === "'") {
          closed = c + 3;
        } else if (c + 1 < colLimit && line[c + 1] === "\\") {
          for (let k = c + 2; k < Math.min(colLimit, c + 8); k += 1) {
            if (line[k] === "'") {
              closed = k + 1;
              break;
            }
          }
        }
        if (closed !== -1) {
          tokens.push({ type: "lit", text: line.slice(c, closed), line: l, col: c, endCol: closed });
          c = closed;
          continue;
        }
      }

      if (/[A-Za-z_]/.test(ch)) {
        const start = c;
        c += 1;
        while (c < colLimit && /[A-Za-z0-9_]/.test(line[c])) {
          c += 1;
        }
        tokens.push({ type: "ident", text: line.slice(start, c), line: l, col: start, endCol: c });
        continue;
      }

      const two = ch + next;
      if (two === "==" || two === "!=" || two === "<=" || two === ">=" || two === "->" || two === "=>") {
        tokens.push({ type: "punct", text: two, line: l, col: c, endCol: c + 2 });
        c += 2;
        continue;
      }

      tokens.push({ type: "punct", text: ch, line: l, col: c, endCol: c + 1 });
      c += 1;
    }
  }
  return tokens;
}

/**
 * Parses a single function-call watch probe expression (`fn_name(args)`),
 * formatting `inputText` in parentheses whenever there are not exactly one argument
 * (`()` for 0 args, `a` for 1 arg, `(a, b, ...)` for 2+ args).
 * @param {string} expr
 * @returns {{ targetFn: string, inputText: string } | null}
 */
function parseWatchCallExpr(expr) {
  const head = /^([A-Za-z_][A-Za-z0-9_]*)\s*\(/.exec(expr);
  if (!head) {
    return null;
  }
  const targetFn = head[1];
  const openIdx = head[0].length - 1;
  const tokens = scanZedTokens([expr], 0, openIdx, 0, expr.length);
  if (tokens.length === 0 || tokens[0].text !== "(") {
    return null;
  }
  let parenDepth = 0;
  let bracketDepth = 0;
  let braceDepth = 0;
  let closeIdx = -1;
  const commaCols = [];

  for (let i = 0; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t.type !== "punct") {
      continue;
    }
    if (t.text === "(") {
      parenDepth += 1;
    } else if (t.text === ")") {
      parenDepth -= 1;
      if (parenDepth === 0) {
        closeIdx = t.col;
        break;
      }
    } else if (t.text === "[") {
      bracketDepth += 1;
    } else if (t.text === "]" && bracketDepth > 0) {
      bracketDepth -= 1;
    } else if (t.text === "{") {
      braceDepth += 1;
    } else if (t.text === "}" && braceDepth > 0) {
      braceDepth -= 1;
    } else if (t.text === "," && parenDepth === 1 && bracketDepth === 0 && braceDepth === 0) {
      commaCols.push(t.col);
    }
  }

  if (closeIdx === -1 || expr.slice(closeIdx + 1).trim().length > 0) {
    return null;
  }

  const args = [];
  let segStart = openIdx + 1;
  for (const commaCol of commaCols) {
    const seg = expr.slice(segStart, commaCol).trim();
    if (seg.length > 0) {
      args.push(seg);
    }
    segStart = commaCol + 1;
  }
  const lastSeg = expr.slice(segStart, closeIdx).trim();
  if (lastSeg.length > 0) {
    args.push(lastSeg);
  }

  let inputText;
  if (args.length === 0) {
    inputText = "()";
  } else if (args.length === 1) {
    inputText = args[0];
  } else {
    inputText = `(${args.join(", ")})`;
  }
  return { targetFn, inputText };
}

/**
 * Extracts a normalized `{ startLine, startCol, endLine, endCol }` range for `targetFn`
 * from LSP `DocumentSymbol[]` or `SymbolInformation[]` (or an explicit `fnRange` option).
 * @param {any} symbols
 * @param {string} targetFn
 * @returns {{ startLine: number, startCol: number, endLine: number, endCol: number } | null}
 */
function findFunctionSymbolRange(symbols, targetFn) {
  if (!Array.isArray(symbols)) {
    return null;
  }
  for (const sym of symbols) {
    if (!sym || typeof sym !== "object") {
      continue;
    }
    const kind = sym.kind;
    const isFnKind =
      kind === undefined ||
      kind === null ||
      kind === 12 ||
      kind === 6 ||
      kind === "function" ||
      kind === "method";
    if (sym.name === targetFn && isFnKind) {
      const rawRange = sym.range || (sym.location && sym.location.range);
      if (
        rawRange &&
        rawRange.start &&
        rawRange.end &&
        Number.isInteger(rawRange.start.line) &&
        Number.isInteger(rawRange.end.line)
      ) {
        return {
          startLine: Math.max(0, rawRange.start.line),
          startCol: Number.isInteger(rawRange.start.character) ? Math.max(0, rawRange.start.character) : 0,
          endLine: Math.max(rawRange.start.line, rawRange.end.line),
          endCol: Number.isInteger(rawRange.end.character) ? Math.max(0, rawRange.end.character) : Infinity,
        };
      }
    }
    if (Array.isArray(sym.children) && sym.children.length > 0) {
      const nested = findFunctionSymbolRange(sym.children, targetFn);
      if (nested) {
        return nested;
      }
    }
  }
  return null;
}

/**
 * Normalizes an explicit `options.fnRange` into `{ startLine, startCol, endLine, endCol }`.
 * @param {any} fnRange
 * @returns {{ startLine: number, startCol: number, endLine: number, endCol: number } | null}
 */
function normalizeFnRange(fnRange) {
  if (!fnRange || typeof fnRange !== "object") {
    return null;
  }
  if (fnRange.start && fnRange.end && Number.isInteger(fnRange.start.line) && Number.isInteger(fnRange.end.line)) {
    return {
      startLine: Math.max(0, fnRange.start.line),
      startCol: Number.isInteger(fnRange.start.character) ? Math.max(0, fnRange.start.character) : 0,
      endLine: Math.max(fnRange.start.line, fnRange.end.line),
      endCol: Number.isInteger(fnRange.end.character) ? Math.max(0, fnRange.end.character) : Infinity,
    };
  }
  if (Number.isInteger(fnRange.startLine) && Number.isInteger(fnRange.endLine)) {
    return {
      startLine: Math.max(0, fnRange.startLine),
      startCol: Number.isInteger(fnRange.startCol) ? Math.max(0, fnRange.startCol) : 0,
      endLine: Math.max(fnRange.startLine, fnRange.endLine),
      endCol: Number.isInteger(fnRange.endCol) ? Math.max(0, fnRange.endCol) : Infinity,
    };
  }
  return null;
}

const FN_DECL_MODIFIERS = new Set(["pub", "local", "extern", "async", "pure", "inline", "const", "fn", "def"]);

/**
 * Finds the top-level declaration start of `targetFn` using string/comment-aware scanning.
 * @param {string[]} lines
 * @param {string} targetFn
 * @returns {{ line: number, col: number } | null}
 */
function findFunctionDeclStart(lines, targetFn) {
  const tokens = scanZedTokens(lines, 0, 0, lines.length - 1, Infinity);
  let braceDepth = 0;
  let parenDepth = 0;
  let bracketDepth = 0;

  for (let i = 0; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (braceDepth === 0 && parenDepth === 0 && bracketDepth === 0 && t.type === "ident" && t.text === targetFn) {
      let atDeclHead = true;
      for (let p = i - 1; p >= 0 && tokens[p].line === t.line; p -= 1) {
        if (tokens[p].type !== "ident" || !FN_DECL_MODIFIERS.has(tokens[p].text)) {
          atDeclHead = false;
          break;
        }
      }
      if (atDeclHead) {
        let j = i + 1;
        if (j < tokens.length && tokens[j].type === "punct" && tokens[j].text === "<") {
          let angleDepth = 1;
          j += 1;
          while (j < tokens.length && angleDepth > 0) {
            if (tokens[j].type === "punct" && tokens[j].text === "<") angleDepth += 1;
            else if (tokens[j].type === "punct" && tokens[j].text === ">") angleDepth -= 1;
            j += 1;
          }
        }
        if (j < tokens.length && tokens[j].type === "punct" && tokens[j].text === "(") {
          return { line: t.line, col: t.col };
        }
      }
    }
    if (t.type === "punct") {
      if (t.text === "{") braceDepth += 1;
      else if (t.text === "}" && braceDepth > 0) braceDepth -= 1;
      else if (t.text === "(") parenDepth += 1;
      else if (t.text === ")" && parenDepth > 0) parenDepth -= 1;
      else if (t.text === "[") bracketDepth += 1;
      else if (t.text === "]" && bracketDepth > 0) bracketDepth -= 1;
    }
  }
  return null;
}

/**
 * Given tokens starting at `openBraceIdx` (where `tokens[openBraceIdx].text === "{"`),
 * finds the matching closing `}` token.
 * @param {Array<{ type: string, text: string, line: number, col: number }>} tokens
 * @param {number} openBraceIdx
 * @returns {{ openLine: number, openCol: number, closeLine: number, closeCol: number } | null}
 */
function matchBraceBlock(tokens, openBraceIdx) {
  const openTok = tokens[openBraceIdx];
  if (!openTok || openTok.type !== "punct" || openTok.text !== "{") {
    return null;
  }
  let depth = 1;
  for (let i = openBraceIdx + 1; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t.type !== "punct") continue;
    if (t.text === "{") {
      depth += 1;
    } else if (t.text === "}") {
      depth -= 1;
      if (depth === 0) {
        return { openLine: openTok.line, openCol: openTok.col, closeLine: t.line, closeCol: t.col };
      }
    }
  }
  return null;
}

/**
 * Locates `targetFn`'s body end and any existing inline `test { ... }` block belonging
 * strictly to `targetFn` (never crossing into a subsequent function).
 * @param {string[]} lines
 * @param {string} targetFn
 * @param {{ startLine: number, startCol: number, endLine: number, endCol: number } | null} symRange
 * @returns {{ found: boolean, existingTest?: { openLine: number, openCol: number, closeLine: number, closeCol: number }, bodyKind?: "expr" | "block", endLine?: number, endCol?: number }}
 */
function locateFunctionBodyAndTest(lines, targetFn, symRange) {
  let startLine;
  let startCol;
  let endLine;
  let endCol;

  if (symRange) {
    startLine = symRange.startLine;
    startCol = symRange.startCol;
    endLine = symRange.endLine;
    endCol = symRange.endCol;
  } else {
    const declStart = findFunctionDeclStart(lines, targetFn);
    if (!declStart) {
      return { found: false };
    }
    startLine = declStart.line;
    startCol = declStart.col;
    endLine = lines.length - 1;
    endCol = Infinity;
  }

  const tokens = scanZedTokens(lines, startLine, startCol, endLine, endCol);
  let i = 0;
  // Advance to the parameter list `(` of targetFn.
  while (i < tokens.length && !(tokens[i].type === "punct" && tokens[i].text === "(")) {
    i += 1;
  }
  if (i >= tokens.length) {
    return { found: false };
  }

  let parenDepth = 0;
  while (i < tokens.length) {
    const t = tokens[i];
    if (t.type === "punct" && t.text === "(") parenDepth += 1;
    else if (t.type === "punct" && t.text === ")") {
      parenDepth -= 1;
      if (parenDepth === 0) {
        i += 1;
        break;
      }
    }
    i += 1;
  }
  if (parenDepth !== 0) {
    return { found: false };
  }

  // Scan signature tokens until `=`, `{`, or a pre-body `test { ... }` block.
  let sigParen = 0;
  let sigBracket = 0;
  let bodyKind = null;
  let bodyStartIdx = -1;

  for (; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (sigParen === 0 && sigBracket === 0) {
      if (
        t.type === "ident" &&
        t.text === "test" &&
        i + 1 < tokens.length &&
        tokens[i + 1].type === "punct" &&
        tokens[i + 1].text === "{"
      ) {
        const block = matchBraceBlock(tokens, i + 1);
        if (block) {
          return { found: true, existingTest: block };
        }
        return { found: false };
      }
      if (t.type === "punct" && t.text === "=") {
        bodyKind = "expr";
        bodyStartIdx = i + 1;
        break;
      }
      if (t.type === "punct" && t.text === "{") {
        bodyKind = "block";
        bodyStartIdx = i;
        break;
      }
    }
    if (t.type === "punct") {
      if (t.text === "(") sigParen += 1;
      else if (t.text === ")" && sigParen > 0) sigParen -= 1;
      else if (t.text === "[") sigBracket += 1;
      else if (t.text === "]" && sigBracket > 0) sigBracket -= 1;
    }
  }

  if (bodyKind === "expr") {
    let pDepth = 0;
    let bDepth = 0;
    let cDepth = 0;
    for (let j = bodyStartIdx; j < tokens.length; j += 1) {
      const t = tokens[j];
      if (pDepth === 0 && bDepth === 0 && cDepth === 0) {
        if (
          t.type === "ident" &&
          t.text === "test" &&
          j + 1 < tokens.length &&
          tokens[j + 1].type === "punct" &&
          tokens[j + 1].text === "{"
        ) {
          const block = matchBraceBlock(tokens, j + 1);
          if (block) {
            return { found: true, existingTest: block };
          }
          return { found: false };
        }
        if (t.type === "punct" && t.text === ";") {
          const nextTok = j + 1 < tokens.length ? tokens[j + 1] : null;
          const nextNext = j + 2 < tokens.length ? tokens[j + 2] : null;
          if (
            nextTok &&
            nextTok.type === "ident" &&
            nextTok.text === "test" &&
            nextNext &&
            nextNext.type === "punct" &&
            nextNext.text === "{"
          ) {
            const block = matchBraceBlock(tokens, j + 2);
            if (block) {
              return { found: true, existingTest: block };
            }
          }
          return { found: true, bodyKind: "expr", endLine: t.line, endCol: t.col };
        }
      }
      if (t.type === "punct") {
        if (t.text === "(") pDepth += 1;
        else if (t.text === ")" && pDepth > 0) pDepth -= 1;
        else if (t.text === "[") bDepth += 1;
        else if (t.text === "]" && bDepth > 0) bDepth -= 1;
        else if (t.text === "{") cDepth += 1;
        else if (t.text === "}" && cDepth > 0) cDepth -= 1;
      }
    }
    return { found: false };
  }

  if (bodyKind === "block") {
    const bodyBlock = matchBraceBlock(tokens, bodyStartIdx);
    if (!bodyBlock) {
      return { found: false };
    }
    // Find index of the closing brace token in `tokens`.
    let closeIdx = -1;
    for (let j = bodyStartIdx + 1; j < tokens.length; j += 1) {
      if (tokens[j].line === bodyBlock.closeLine && tokens[j].col === bodyBlock.closeCol) {
        closeIdx = j;
        break;
      }
    }
    if (
      closeIdx !== -1 &&
      closeIdx + 2 < tokens.length &&
      tokens[closeIdx + 1].type === "ident" &&
      tokens[closeIdx + 1].text === "test" &&
      tokens[closeIdx + 2].type === "punct" &&
      tokens[closeIdx + 2].text === "{"
    ) {
      const testBlock = matchBraceBlock(tokens, closeIdx + 2);
      if (testBlock) {
        return { found: true, existingTest: testBlock };
      }
    }
    return { found: true, bodyKind: "block", endLine: bodyBlock.closeLine, endCol: bodyBlock.closeCol };
  }

  return { found: false };
}

/**
 * Promotes a pure watch probe (`//> fn_name(args)`) and its observed value
 * into a structured inline `test { input -> expected, }` block on `fn_name`.
 * Uses LSP document symbols (or `fnRange`) when supplied, skips strings and comments,
 * wraps 0-arg or multi-arg inputs in parentheses, preserves EOLs, and rejects
 * non-call probes or undeclared functions.
 * @param {string} source
 * @param {number} probeLine
 * @param {string} observedValue
 * @param {{ eol?: string, documentSymbols?: any[], fnRange?: any }} [options]
 * @returns {{ ok: boolean, targetFn: string | null, rowText: string, updatedSource: string, message?: string }}
 */
function promoteWatchProbeToTest(source, probeLine, observedValue, options) {
  const eol =
    options && typeof options.eol === "string" && options.eol.length > 0
      ? options.eol
      : source.includes("\r\n")
        ? "\r\n"
        : "\n";
  const lines = source.split(/\r?\n/);
  if (probeLine < 0 || probeLine >= lines.length) {
    return { ok: false, targetFn: null, rowText: "", updatedSource: source, message: "Invalid watch probe line." };
  }
  if (observedValue === null || observedValue === undefined || String(observedValue).trim() === "") {
    return { ok: false, targetFn: null, rowText: "", updatedSource: source, message: "Watch probe has no observed value." };
  }
  const expr = extractWatchProbeExpr(lines[probeLine]);
  if (expr === null) {
    return { ok: false, targetFn: null, rowText: "", updatedSource: source, message: "Line is not a watch probe." };
  }
  const parsedCall = parseWatchCallExpr(expr);
  if (!parsedCall) {
    return {
      ok: false,
      targetFn: null,
      rowText: "",
      updatedSource: source,
      message: "Watch probe is not a function call; cannot promote to an inline function test block.",
    };
  }
  const targetFn = parsedCall.targetFn;
  const rowText = `${parsedCall.inputText} -> ${String(observedValue).trim()}`;

  const outLines = lines.slice();
  const symRange =
    (options && normalizeFnRange(options.fnRange)) ||
    (options && findFunctionSymbolRange(options.documentSymbols, targetFn)) ||
    null;

  const located = locateFunctionBodyAndTest(outLines, targetFn, symRange);
  if (!located.found) {
    return {
      ok: false,
      targetFn,
      rowText: "",
      updatedSource: source,
      message: `Function '${targetFn}' is not declared in this file; cannot promote watch probe.`,
    };
  }

  if (located.existingTest) {
    const { openLine, openCol, closeLine, closeCol } = located.existingTest;
    if (openLine === closeLine) {
      const line = outLines[openLine];
      const inner = line.slice(openCol + 1, closeCol).trim();
      const sep = inner.length === 0 ? " " : inner.endsWith(",") ? " " : ", ";
      const newInner = inner.length === 0 ? ` ${rowText}, ` : ` ${inner}${sep}${rowText}, `;
      outLines[openLine] = line.slice(0, openCol + 1) + newInner + line.slice(closeCol);
      outLines.splice(probeLine, 1);
      return { ok: true, targetFn, rowText, updatedSource: outLines.join(eol) };
    }
    const innerTokens = scanZedTokens(outLines, openLine, openCol, closeLine, closeCol);
    const lastTok = innerTokens.length > 0 ? innerTokens[innerTokens.length - 1] : null;
    if (lastTok && !(lastTok.type === "punct" && (lastTok.text === "," || lastTok.text === "{"))) {
      const targetLine = outLines[lastTok.line];
      outLines[lastTok.line] = `${targetLine.slice(0, lastTok.endCol)},${targetLine.slice(lastTok.endCol)}`;
    }
    outLines.splice(closeLine, 0, `    ${rowText},`);
    outLines.splice(probeLine >= closeLine ? probeLine + 1 : probeLine, 1);
    return { ok: true, targetFn, rowText, updatedSource: outLines.join(eol) };
  }

  if (located.bodyKind === "expr") {
    const line = outLines[located.endLine];
    const before = line.slice(0, located.endCol).replace(/\s+$/, "");
    const after = line.slice(located.endCol + 1);
    outLines[located.endLine] = `${before} test { ${rowText}, }${after}`;
    outLines.splice(probeLine, 1);
    return { ok: true, targetFn, rowText, updatedSource: outLines.join(eol) };
  }

  if (located.bodyKind === "block") {
    const line = outLines[located.endLine];
    const before = line.slice(0, located.endCol + 1);
    const after = line.slice(located.endCol + 1);
    outLines[located.endLine] = `${before} test { ${rowText}, }${after}`;
    outLines.splice(probeLine, 1);
    return { ok: true, targetFn, rowText, updatedSource: outLines.join(eol) };
  }

  return {
    ok: false,
    targetFn,
    rowText: "",
    updatedSource: source,
    message: `Could not locate body of function '${targetFn}' to attach inline test block.`,
  };
}

/**
 * Extracts a line-level binding dependency graph from a Zed buffer in `O(V + E)`
 * for visual DAG margin layout and cone folding.
 * @param {string} source
 * @returns {object}
 */
function extractLineDependencyGraph(source) {
  const lines = typeof source === "string" ? source.split(/\r?\n/) : [];
  const numLines = lines.length;
  const lineStrata = new Array(numLines).fill(0);
  const lineDirty = new Array(numLines).fill(false);
  const lineCutoff = new Array(numLines).fill(false);
  const lineRankGroup = new Array(numLines).fill(0);
  const defLineByName = new Map();

  // Pass 1: record binding definitions and rank-sensitive constructs (match/emit).
  let rankGroup = 0;
  for (let i = 0; i < numLines; i += 1) {
    const trimmed = lines[i].trim();
    if (trimmed.startsWith("//") || trimmed.length === 0) {
      continue;
    }
    if (/^(?:match\b|emit\b|return\b)/.test(trimmed)) {
      rankGroup += 1;
      lineRankGroup[i] = rankGroup;
    }
    if (trimmed.includes("<-") || trimmed.includes("Stream")) {
      lineStrata[i] = 2;
    } else if (trimmed.includes("initial ")) {
      lineStrata[i] = 1;
    }
    const bindMatch = /^(?:local\s+)?\.?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=]+)?=(?!=)/.exec(trimmed);
    const fnMatch = /^(?:local\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\(/.exec(trimmed);
    const name = bindMatch ? bindMatch[1] : fnMatch ? fnMatch[1] : null;
    if (name && !defLineByName.has(name)) {
      defLineByName.set(name, i);
    }
  }

  // Pass 2: connect referenced identifiers to defining lines (distinguishing back-edges).
  const edgeSrc = [];
  const edgeDst = [];
  const edgeKind = [];
  const seenEdges = new Set();
  for (let i = 0; i < numLines; i += 1) {
    const codePart = lines[i].split("//")[0];
    const eqIdx = codePart.indexOf("=");
    const rhs = eqIdx !== -1 ? codePart.slice(eqIdx + 1) : codePart;
    const tokens = rhs.match(/\b[A-Za-z_][A-Za-z0-9_]*\b/g);
    if (!tokens) {
      continue;
    }
    for (const tok of tokens) {
      const defLine = defLineByName.get(tok);
      if (defLine === undefined || defLine === i) {
        continue;
      }
      const key = `${defLine}:${i}`;
      if (seenEdges.has(key)) {
        continue;
      }
      seenEdges.add(key);
      edgeSrc.push(defLine);
      edgeDst.push(i);
      const isBack = defLine > i || tok.endsWith("'");
      edgeKind.push(isBack ? EDGE_BACK : lineStrata[defLine] === 2 ? EDGE_REACTIVE : EDGE_DATA);
    }
  }

  return {
    numLines,
    lineStrata,
    lineDirty,
    lineCutoff,
    lineRankGroup,
    edgeSrc,
    edgeDst,
    edgeKind,
  };
}

/**
 * Performs `O(V + E)` greedy interval lane assignment mirroring `dag_margin.zed`.
 * @param {object} inp
 * @returns {object}
 */
function computeDagMarginLayout(inp) {
  const n = inp && Number.isInteger(inp.numLines) ? inp.numLines : -1;
  if (
    n < 0 ||
    !Array.isArray(inp.lineStrata) ||
    inp.lineStrata.length !== n ||
    inp.lineDirty.length !== n ||
    inp.lineCutoff.length !== n ||
    inp.lineRankGroup.length !== n ||
    inp.edgeSrc.length !== inp.edgeDst.length ||
    inp.edgeSrc.length !== inp.edgeKind.length
  ) {
    return { ok: false, err: -1, numLines: 0, maxLanes: 0, backEdgeCount: 0, dirtyCount: 0, cutoffCount: 0 };
  }

  const m = inp.edgeSrc.length;
  const edgeLanes = new Array(m).fill(0);
  const edgeKindsEff = new Array(m).fill(EDGE_DATA);
  const laneEnd = [];
  let backEdgeCount = 0;

  for (let e = 0; e < m; e += 1) {
    const s = inp.edgeSrc[e];
    const d = inp.edgeDst[e];
    if (s < 0 || s >= n || d < 0 || d >= n) {
      return { ok: false, err: -2, numLines: n, maxLanes: 0, backEdgeCount: 0, dirtyCount: 0, cutoffCount: 0 };
    }
    const lo = Math.min(s, d);
    const hi = Math.max(s, d);
    const isBack = inp.edgeKind[e] === EDGE_BACK || s > d;
    edgeKindsEff[e] = isBack ? EDGE_BACK : inp.edgeKind[e];
    if (isBack) {
      backEdgeCount += 1;
    }
    let assigned = -1;
    for (let lane = 0; lane < laneEnd.length; lane += 1) {
      if (laneEnd[lane] < lo) {
        laneEnd[lane] = hi;
        assigned = lane;
        break;
      }
    }
    if (assigned === -1) {
      if (laneEnd.length < MAX_TRACK_CAP) {
        assigned = laneEnd.length;
        laneEnd.push(hi);
      } else {
        assigned = MAX_TRACK_CAP - 1;
        laneEnd[assigned] = Math.max(laneEnd[assigned], hi);
      }
    }
    edgeLanes[e] = assigned;
  }

  let dirtyCount = 0;
  let cutoffCount = 0;
  for (let i = 0; i < n; i += 1) {
    if (inp.lineDirty[i]) {
      dirtyCount += 1;
    }
    if (inp.lineCutoff[i]) {
      cutoffCount += 1;
    }
  }

  return {
    ok: true,
    err: 0,
    numLines: n,
    edgeLanes,
    edgeKindsEff,
    lineStrata: inp.lineStrata.slice(),
    lineDirty: inp.lineDirty.slice(),
    lineCutoff: inp.lineCutoff.slice(),
    maxLanes: laneEnd.length,
    backEdgeCount,
    dirtyCount,
    cutoffCount,
  };
}

/**
 * Computes exact cyclic-safe upstream + downstream dependency cone from
 * `selectedLine` in iterative `O(V + E)` time using visited sets.
 * @param {object} inp
 * @param {number} selectedLine
 * @returns {object}
 */
function selectDependencyCone(inp, selectedLine) {
  const n = inp.numLines;
  if (selectedLine < 0 || selectedLine >= n) {
    return { ok: false, err: -2, selectedLine, inCone: [], upstreamCount: 0, downstreamCount: 0, foldedVisibleCount: 0 };
  }
  const fwd = Array.from({ length: n }, () => []);
  const rev = Array.from({ length: n }, () => []);
  for (let e = 0; e < inp.edgeSrc.length; e += 1) {
    const s = inp.edgeSrc[e];
    const d = inp.edgeDst[e];
    if (s >= 0 && s < n && d >= 0 && d < n) {
      fwd[s].push(d);
      rev[d].push(s);
    }
  }

  const bfs = (adj) => {
    const seen = new Array(n).fill(false);
    const queue = [selectedLine];
    seen[selectedLine] = true;
    let head = 0;
    let count = 0;
    while (head < queue.length) {
      const u = queue[head++];
      for (const v of adj[u]) {
        if (!seen[v]) {
          seen[v] = true;
          count += 1;
          queue.push(v);
        }
      }
    }
    return { seen, count };
  };

  const up = bfs(rev);
  const down = bfs(fwd);
  const inCone = new Array(n);
  let visible = 0;
  for (let i = 0; i < n; i += 1) {
    inCone[i] = up.seen[i] || down.seen[i];
    if (inCone[i]) {
      visible += 1;
    }
  }
  return {
    ok: true,
    err: 0,
    selectedLine,
    inCone,
    upstreamCount: up.count,
    downstreamCount: down.count,
    foldedVisibleCount: visible,
  };
}

/**
 * Validates whether dragging `srcLine` to `dstLine` preserves rank-sensitive
 * constructs and partial-order dependency edges (`dag_margin.zed`).
 * @param {object} inp
 * @param {number} srcLine
 * @param {number} dstLine
 * @returns {{ allowed: boolean, err: number, srcLine: number, dstLine: number }}
 */
function canDragLine(inp, srcLine, dstLine) {
  const n = inp.numLines;
  if (srcLine < 0 || srcLine >= n || dstLine < 0 || dstLine >= n) {
    return { allowed: false, err: -2, srcLine, dstLine };
  }
  if (inp.lineRankGroup[srcLine] !== 0) {
    return { allowed: false, err: -4, srcLine, dstLine };
  }
  const lo = Math.min(srcLine, dstLine);
  const hi = Math.max(srcLine, dstLine);
  for (let i = lo; i <= hi; i += 1) {
    if (i !== srcLine && inp.lineRankGroup[i] !== 0) {
      return { allowed: false, err: -4, srcLine, dstLine };
    }
  }
  for (let e = 0; e < inp.edgeSrc.length; e += 1) {
    if (inp.edgeKind[e] === EDGE_BACK) {
      continue;
    }
    const s = inp.edgeSrc[e];
    const d = inp.edgeDst[e];
    if (s === srcLine && dstLine >= d) {
      return { allowed: false, err: -4, srcLine, dstLine };
    }
    if (d === srcLine && dstLine <= s) {
      return { allowed: false, err: -4, srcLine, dstLine };
    }
  }
  return { allowed: true, err: 0, srcLine, dstLine };
}

/**
 * Builds a canonical `zed/dagMargin` notification payload matching `vscode_proto.zed`.
 * @param {string} uri
 * @param {number} revision
 * @param {object} layout
 */
function buildDagMarginNotification(uri, revision, layout) {
  return {
    jsonrpc: "2.0",
    method: "zed/dagMargin",
    params: {
      uri,
      revision,
      maxLanes: layout.maxLanes,
      dirtyCount: layout.dirtyCount,
      cutoffCount: layout.cutoffCount,
      backEdges: layout.backEdgeCount,
    },
  };
}

/**
 * Manages visual DAG margin toggle state, per-URI layouts, watch-probe caches,
 * and VS Code editor decorations when running inside VS Code.
 */
class DagMarginManager {
  constructor(vscodeApi) {
    this.vscode = vscodeApi || null;
    this.enabled = true;
    this.layoutsByUri = new Map();
    this.probesByUri = new Map();
    this.decorationType =
      this.vscode && this.vscode.window && this.vscode.window.createTextEditorDecorationType
        ? this.vscode.window.createTextEditorDecorationType({
            isWholeLine: false,
            after: { margin: "0 0 0 1.2em", color: "#64748b" },
          })
        : null;
  }

  toggle(editor) {
    this.enabled = !this.enabled;
    if (editor) {
      this.refreshEditor(editor);
    }
    return this.enabled;
  }

  applyServerNotification(params) {
    if (!params || typeof params.uri !== "string") {
      return;
    }
    this.layoutsByUri.set(params.uri, params);
  }

  applyWatchProbeNotification(params) {
    if (!params || typeof params.uri !== "string") {
      return;
    }
    if (!this.probesByUri.has(params.uri)) {
      this.probesByUri.set(params.uri, new Map());
    }
    this.probesByUri.get(params.uri).set(params.line, params);
  }

  refreshEditor(editor) {
    if (!editor || !editor.document) {
      return null;
    }
    const uri = editor.document.uri.toString();
    const source = editor.document.getText();
    const graph = extractLineDependencyGraph(source);
    const layout = computeDagMarginLayout(graph);
    this.layoutsByUri.set(uri, {
      uri,
      revision: editor.document.version || 0,
      maxLanes: layout.maxLanes,
      dirtyCount: layout.dirtyCount,
      cutoffCount: layout.cutoffCount,
      backEdges: layout.backEdgeCount,
      graph,
      layout,
    });
    if (this.decorationType && typeof editor.setDecorations === "function") {
      if (!this.enabled) {
        editor.setDecorations(this.decorationType, []);
      } else {
        const decs = [];
        const probeMap = this.probesByUri.get(uri);
        for (const p of parseWatchProbes(source)) {
          const cached = probeMap ? probeMap.get(p.line) : null;
          const label = cached ? ` => ${cached.result}` : " [watch probe]";
          if (this.vscode && this.vscode.Range && this.vscode.Position) {
            const endCol = p.rawLine.length;
            decs.push({
              range: new this.vscode.Range(
                new this.vscode.Position(p.line, endCol),
                new this.vscode.Position(p.line, endCol)
              ),
              renderOptions: { after: { contentText: label } },
            });
          }
        }
        editor.setDecorations(this.decorationType, decs);
      }
    }
    return layout;
  }

  foldConeForEditor(editor) {
    if (!editor || !editor.document) {
      return null;
    }
    const graph = extractLineDependencyGraph(editor.document.getText());
    const line = editor.selection && editor.selection.active ? editor.selection.active.line : 0;
    return selectDependencyCone(graph, line);
  }

  dispose() {
    if (this.decorationType && typeof this.decorationType.dispose === "function") {
      this.decorationType.dispose();
    }
    this.layoutsByUri.clear();
    this.probesByUri.clear();
  }
}

module.exports = {
  DagMarginManager,
  EDGE_BACK,
  EDGE_DATA,
  EDGE_REACTIVE,
  STRATUM_COLORS,
  buildDagMarginNotification,
  canDragLine,
  computeDagMarginLayout,
  extractLineDependencyGraph,
  extractWatchProbeExpr,
  formatWatchProbeInlay,
  parseWatchProbes,
  promoteWatchProbeToTest,
  selectDependencyCone,
};
