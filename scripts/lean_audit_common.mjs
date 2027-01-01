#!/usr/bin/env node
// Shared zero-trust Lean 4 lexer, forbidden-token scanner, toolchain check, and baseline lock verifier.
//
// Used by `scripts/check_lean_proofs.sh` so the string-and-nested-comment-aware Lean lexer and
// forbidden-token rules live in a single canonical implementation (zero Python dependencies).

import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const SCRIPT_DIR = path.dirname(fileURLToPath(import.meta.url));
const PATTERNS_PATH = path.join(SCRIPT_DIR, "lean_forbidden_patterns.json");
const PATTERNS_DATA = JSON.parse(fs.readFileSync(PATTERNS_PATH, "utf8"));

function escapeRegExp(s) {
  return s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

const ALLOWED_IMPORTS = new Set(
  Array.isArray(PATTERNS_DATA.allowed_imports) ? PATTERNS_DATA.allowed_imports : ["Init"],
);
const CI_FORBID_TOKENS = [
  ...PATTERNS_DATA.core_soundness_tokens,
  ...PATTERNS_DATA.ci_only_tokens.filter((t) => t !== "import"),
];
const FORBID = new RegExp(
  `(?<![\\p{L}\\p{N}_])(${CI_FORBID_TOKENS.map(escapeRegExp).join("|")})(?![\\p{L}\\p{N}_])`,
  "u",
);
const FORBID_DECIDE = /(?<![\p{L}\p{N}_])decide(?![\p{L}\p{N}_])/gu;
const FORBID_STOP = /(?<![\p{L}\p{N}_'])stop(?![\p{L}\p{N}_'?!])/gu;
const FORBID_IMPORT = /(?<![\p{L}\p{N}_])import(?![\p{L}\p{N}_])/gu;
const FORBID_EVAL = /(?<![\p{L}\p{N}_])(#eval)(?![\p{L}\p{N}_])/u;
const FORBID_IO = /(?<![\p{L}\p{N}_])(IO)(?![\p{L}\p{N}_])/u;

function findForbiddenImport(rawCleanText, noGuilText) {
  FORBID_IMPORT.lastIndex = 0;
  const n = rawCleanText.length;
  let m;
  while ((m = FORBID_IMPORT.exec(noGuilText)) !== null) {
    // Reject guillemet-wrapped `«import»` or module-system modifiers (`meta import`, `public import`, `private import`).
    const before = noGuilText.slice(Math.max(0, m.index - 32), m.index).trimEnd();
    if (/(?:^|[^\p{L}\p{N}_])(?:meta|public|private|all)$/u.test(before)) {
      return { token: "import", index: m.index };
    }
    let j = m.index + m[0].length;
    while (j < n && /\s/.test(rawCleanText[j])) j += 1;
    let k = j;
    while (k < n && !/[\s;(),{}\[\]]/.test(rawCleanText[k])) k += 1;
    const rawMod = rawCleanText.slice(j, k);
    const normMod = rawMod.replace(/[«»]/g, "");
    if (normMod === "all") {
      return { token: "import all", index: m.index };
    }
    // Only literal unquoted allowlisted imports (e.g. `import Init`) are accepted.
    if (!rawMod || rawMod !== normMod || !ALLOWED_IMPORTS.has(rawMod)) {
      return { token: "import", index: m.index };
    }
  }
  return null;
}

function findDecideNative(cleanText) {
  FORBID_DECIDE.lastIndex = 0;
  const n = cleanText.length;
  let m;
  while ((m = FORBID_DECIDE.exec(cleanText)) !== null) {
    let j = m.index + m[0].length;
    while (j < n) {
      while (j < n && /\s/.test(cleanText[j])) j += 1;
      if (j >= n) break;
      const ch = cleanText[j];
      if (ch === "+" || ch === "-") {
        j += 1;
        while (j < n && /\s/.test(cleanText[j])) j += 1;
        const im = /^[A-Za-z0-9_']+/.exec(cleanText.slice(j));
        if (!im) break;
        if (im[0] === "native") {
          return { token: "decide +native", index: m.index };
        }
        j += im[0].length;
      } else if (ch === "(") {
        let depth = 1;
        j += 1;
        const innerStart = j;
        while (j < n && depth > 0) {
          if (cleanText[j] === "(") depth += 1;
          else if (cleanText[j] === ")") depth -= 1;
          j += 1;
        }
        const inner = cleanText.slice(innerStart, Math.max(innerStart, j - 1));
        if (/(?<![\p{L}\p{N}_])native\s*:=/u.test(inner)) {
          return { token: "decide +native", index: m.index };
        }
      } else {
        const im = /^[A-Za-z0-9_']+/.exec(cleanText.slice(j));
        if (im && im[0] === "native") {
          return { token: "decide +native", index: m.index };
        }
        break;
      }
    }
  }
  return null;
}

// Legacy standalone proof files under verify/lean/ that contain pure #eval witness checks.
// All other proof files (and any #eval file referencing IO) are rejected fail-closed.
const EVAL_ALLOWLIST_BASENAMES = new Set([
  "IrOptV11Avx2FlatVecSound.lean",
  "LoopUnrollStrictFloatSound.lean",
  "PerceusVerifierSound.lean",
  "Stage1S32S34CryptosafePublicRangeSound.lean",
  "TypedIrSoundness.lean",
]);

function isEvalAllowlisted(filePath) {
  const abs = path.resolve(filePath);
  const base = path.basename(abs);
  if (!EVAL_ALLOWLIST_BASENAMES.has(base)) {
    return false;
  }
  const parent = path.basename(path.dirname(abs));
  const grandParent = path.basename(path.dirname(path.dirname(abs)));
  return parent === "lean" && grandParent === "verify";
}

const STOP_PRE_KW_RE =
  /(?:^|[^\p{L}\p{N}_'])((?:by|all_goals|any_goals|try|repeat|focus|fail_if_success|solve|first|orelse|then))$/u;

function findStopTactic(cleanText) {
  FORBID_STOP.lastIndex = 0;
  const n = cleanText.length;
  let m;
  while ((m = FORBID_STOP.exec(cleanText)) !== null) {
    const start = m.index;
    const end = start + m[0].length;
    // Dot projection / dot constructor (`.stop`, `s.stop`) is never a tactic.
    if (start > 0 && cleanText[start - 1] === ".") continue;
    // Inspect next non-whitespace token: non-tactic followers exclude binders/fields/exprs.
    let k = end;
    while (k < n && /\s/.test(cleanText[k])) k += 1;
    if (k < n) {
      const nc = cleanText[k];
      if (
        nc === ":" ||
        nc === "|" ||
        nc === ")" ||
        nc === "]" ||
        nc === "}" ||
        nc === "," ||
        nc === ";" ||
        nc === "+" ||
        nc === "-" ||
        nc === "*" ||
        nc === "/" ||
        nc === "%" ||
        nc === "<" ||
        nc === ">" ||
        nc === "≠" ||
        nc === "≤" ||
        nc === "≥" ||
        nc === "∧" ||
        nc === "∨" ||
        nc === "→" ||
        nc === "↔" ||
        nc === "&" ||
        nc === "!" ||
        nc === "="
      ) {
        continue;
      }
    }
    // Check preceding context on the current line.
    let lineStart = start;
    while (lineStart > 0 && cleanText[lineStart - 1] !== "\n") lineStart -= 1;
    const beforeLine = cleanText.slice(lineStart, start);
    const trimmedBefore = beforeLine.trimEnd();
    if (trimmedBefore.length === 0) {
      return { token: "stop", index: start };
    }
    const lastCh = trimmedBefore[trimmedBefore.length - 1];
    const hasSpaceAfterPrev = trimmedBefore.length < beforeLine.length;
    if (
      lastCh === ";" ||
      lastCh === "{" ||
      lastCh === "(" ||
      lastCh === "·" ||
      (lastCh === "." && hasSpaceAfterPrev) ||
      trimmedBefore.endsWith("=>") ||
      trimmedBefore.endsWith("<;>") ||
      STOP_PRE_KW_RE.test(trimmedBefore)
    ) {
      return { token: "stop", index: start };
    }
    if (lastCh === "|" && !trimmedBefore.endsWith("||")) {
      let lineEnd = end;
      while (lineEnd < n && cleanText[lineEnd] !== "\n") lineEnd += 1;
      const restLine = cleanText.slice(end, lineEnd);
      const isPatOrCtor =
        restLine.includes("=>") ||
        /^\s*(?:\([^)]*:|\{[^}]*\}\s*:)/.test(restLine);
      if (!isPatOrCtor) {
        return { token: "stop", index: start };
      }
    }
  }
  return null;
}

function findForbiddenToken(cleanText, filePath) {
  const noGuil = cleanText.replace(/[«»]/g, " ");
  const m = FORBID.exec(noGuil);
  if (m) {
    return { token: m[1], index: m.index };
  }
  const md = findDecideNative(noGuil);
  if (md) {
    return md;
  }
  const ms = findStopTactic(noGuil);
  if (ms) {
    return ms;
  }
  const mi = findForbiddenImport(cleanText, noGuil);
  if (mi) {
    return mi;
  }
  const me = FORBID_EVAL.exec(noGuil);
  if (me) {
    if (!isEvalAllowlisted(filePath)) {
      return { token: me[1], index: me.index };
    }
    const mio = FORBID_IO.exec(noGuil);
    if (mio) {
      return { token: mio[1], index: mio.index };
    }
  }
  return null;
}

const RAW_STR_PREV = /[\p{L}\p{N}_.'?!]/u;
const CHAR_LIT_PREV = /[\p{L}\p{N}_'»?!]/u;
const DECL_NAME_RE = /^[A-Za-z0-9_.']+/;

function isLeanIdRestCodePoint(cp) {
  return (
    cp === 0x21 ||
    cp === 0x27 ||
    (cp >= 0x30 && cp <= 0x39) ||
    cp === 0x3f ||
    (cp >= 0x41 && cp <= 0x5a) ||
    cp === 0x5f ||
    (cp >= 0x61 && cp <= 0x7a) ||
    (cp >= 0xc0 && cp <= 0xd6) ||
    (cp >= 0xd8 && cp <= 0xf6) ||
    (cp >= 0xf8 && cp <= 0x17f) ||
    (cp >= 0x391 && cp <= 0x39f) ||
    (cp >= 0x3a1 && cp <= 0x3a2) ||
    (cp >= 0x3a4 && cp <= 0x3a9) ||
    (cp >= 0x3b1 && cp <= 0x3ba) ||
    (cp >= 0x3bc && cp <= 0x3fb) ||
    (cp >= 0x1d62 && cp <= 0x1d6a) ||
    (cp >= 0x1f00 && cp <= 0x1ffe) ||
    (cp >= 0x2080 && cp <= 0x2089) ||
    (cp >= 0x2090 && cp <= 0x209c) ||
    (cp >= 0x2100 && cp <= 0x214f) ||
    cp === 0x2c7c ||
    (cp >= 0x1d49c && cp <= 0x1d59f)
  );
}

function prevCodePointMatches(src, i, re) {
  if (i <= 0) return false;
  let cp = src.charCodeAt(i - 1);
  if (cp >= 0xdc00 && cp <= 0xdfff && i >= 2) {
    const hi = src.charCodeAt(i - 2);
    if (hi >= 0xd800 && hi <= 0xdbff) {
      const full = src.codePointAt(i - 2);
      if (full !== undefined) {
        return isLeanIdRestCodePoint(full) || re.test(String.fromCodePoint(full));
      }
    }
  }
  return isLeanIdRestCodePoint(cp) || re.test(src[i - 1]);
}

function isRegularFile(p) {
  try {
    return fs.statSync(p).isFile();
  } catch {
    return false;
  }
}

const BARE_INTERP_KW_RE =
  /(?:^|[^\p{L}\p{N}_])(throwError|throwErrorAt|throwUserError|logError|logErrorAt|logWarning|logWarningAt|logInfo|logInfoAt|logDbgTrace|dbg_trace|trace|println!|print!|eprintln!|eprint!|panic!|unreachable!|assert!)(?![\p{L}\p{N}_])/u;

function hasBareInterpKeywordBefore(src, quoteIdx) {
  // Check the current line prefix AND up to two preceding lines (for multiline `dbg_trace\n  "..."` / `throwError\n  "..."`).
  let start = quoteIdx - 1;
  let nlSeen = 0;
  while (start >= 0 && quoteIdx - start <= 256) {
    if (src[start] === "\n") {
      nlSeen += 1;
      if (nlSeen > 2) break;
    }
    start -= 1;
  }
  const prefix = src.slice(start + 1, quoteIdx);
  return BARE_INTERP_KW_RE.test(prefix);
}

const BARE_FAILED = null;

function precomputeSuffixCounts(src) {
  const n = src.length;
  const remClose = new Int32Array(n + 1);
  const remQuote = new Int32Array(n + 1);
  for (let idx = n - 1; idx >= 0; idx -= 1) {
    const c = src.charCodeAt(idx);
    remClose[idx] = remClose[idx + 1] + (c === 125 ? 1 : 0); // '}'
    remQuote[idx] = remQuote[idx + 1] + (c === 34 ? 1 : 0); // '"'
  }
  return { remClose, remQuote };
}

/**
 * Iterative explicit-stack, memoized Lean 4 comment/string stripper (O(N), zero recursion cap).
 * Resolves L128 (`//` before `/-`, full UTF-8/non-BMP char literals, bare interpolated strings),
 * L141 (no nesting depth cliff / JS stack overflow), and L142 (memoized bare-interp speculation
 * eliminates exponential backtracking).
 */
function stripLeanCommentsAndStrings(src, options = {}) {
  const bareInterpMode = options.bareInterpMode ?? "auto";
  const bareMemo = options.bareMemo ?? new Map();
  const suffixCounts = options.suffixCounts ?? precomputeSuffixCounts(src);
  const collectPlainStringStarts = options.collectPlainStringStarts ?? null;
  const startAtBareInterpQuote = options.startAtBareInterpQuote ?? -1;
  const { remClose, remQuote } = suffixCounts;

  const n = src.length;
  const out = [];

  function scanRawString(i) {
    let j = i + 1;
    while (j < n && src[j] === "#") {
      j += 1;
    }
    if (j >= n || src[j] !== '"') {
      return { matched: false, ok: false, nextIdx: -1 };
    }
    const hashes = j - (i + 1);
    const closing = '"' + "#".repeat(hashes);
    const savedLen = out.length;
    out.push(" ".repeat(j - i + 1));
    let k = j + 1;
    while (k < n) {
      if (src.startsWith(closing, k)) {
        out.push(" ".repeat(closing.length));
        return { matched: true, ok: true, nextIdx: k + closing.length };
      }
      out.push(src[k] === "\n" ? "\n" : " ");
      k += 1;
    }
    out.length = savedLen;
    return { matched: true, ok: false, nextIdx: -1 };
  }

  function scanPlainString(i) {
    const savedLen = out.length;
    out.push(" ");
    let k = i + 1;
    while (k < n) {
      const c = src[k];
      if (c === "\\" && k + 1 < n) {
        out.push(" ");
        out.push(src[k + 1] === "\n" ? "\n" : " ");
        k += 2;
        continue;
      }
      if (c === '"') {
        out.push(" ");
        return k + 1;
      }
      out.push(c === "\n" ? "\n" : " ");
      k += 1;
    }
    out.length = savedLen;
    return -1;
  }

  const frames = [];
  let i = 0;
  let openBraceNeed = 0;
  let openInterpStrs = 0;
  let speculativeCount = 0;

  if (startAtBareInterpQuote >= 0) {
    const cached = bareMemo.get(startAtBareInterpQuote);
    if (cached === BARE_FAILED) {
      return null;
    }
    if (cached !== undefined) {
      return cached.text;
    }
    if (startAtBareInterpQuote >= n || src[startAtBareInterpQuote] !== '"') {
      return null;
    }
    out.push(" ");
    frames.push({
      kind: "interp_str",
      speculative: true,
      startIdx: startAtBareInterpQuote,
      savedOutLen: 0,
      savedOpenBraceNeed: 0,
      savedOpenInterpStrs: 0,
      savedSpeculativeCount: 0,
      rootSingle: true,
    });
    openInterpStrs = 1;
    speculativeCount = 1;
    i = startAtBareInterpQuote + 1;
  } else {
    frames.push({
      kind: "code",
      stopAtCloseBrace: false,
      braceDepth: 0,
      commentDepth: 0,
    });
  }

  function rollbackOrThrow(errMsg) {
    while (true) {
      let sIdx = -1;
      for (let f = frames.length - 1; f >= 0; f -= 1) {
        if (frames[f].kind === "interp_str" && frames[f].speculative) {
          sIdx = f;
          break;
        }
      }
      if (sIdx < 0) {
        throw new Error(errMsg);
      }
      const spec = frames[sIdx];
      bareMemo.set(spec.startIdx, BARE_FAILED);
      frames.length = sIdx;
      out.length = spec.savedOutLen;
      openBraceNeed = spec.savedOpenBraceNeed;
      openInterpStrs = spec.savedOpenInterpStrs;
      speculativeCount = spec.savedSpeculativeCount;
      if (spec.rootSingle) {
        return false;
      }
      const plainEnd = scanPlainString(spec.startIdx);
      if (plainEnd >= 0) {
        i = plainEnd;
        return true;
      }
      // Plain fallback was also unterminated; propagate rollback to outer speculative frame if any.
      errMsg = "unterminated string literal";
    }
  }

  while (frames.length > 0) {
    if (speculativeCount > 0 && (openBraceNeed > remClose[i] || openInterpStrs > remQuote[i])) {
      if (!rollbackOrThrow("unterminated bare interpolated string literal")) {
        return null;
      }
      continue;
    }

    const top = frames[frames.length - 1];
    if (top.kind === "interp_str") {
      if (i >= n) {
        if (!rollbackOrThrow("unterminated interpolated string literal")) {
          return null;
        }
        continue;
      }
      const c = src[i];
      if (c === "\\" && i + 1 < n) {
        out.push(" ");
        out.push(src[i + 1] === "\n" ? "\n" : " ");
        i += 2;
        continue;
      }
      if (c === '"') {
        out.push(" ");
        i += 1;
        frames.pop();
        openInterpStrs -= 1;
        if (top.speculative) {
          speculativeCount -= 1;
          const segText = out.slice(top.savedOutLen).join("");
          bareMemo.set(top.startIdx, { endIdx: i, text: segText });
          if (top.rootSingle) {
            return segText;
          }
        }
        continue;
      }
      if (c === "{") {
        out.push("{");
        i += 1;
        frames.push({
          kind: "code",
          stopAtCloseBrace: true,
          braceDepth: 0,
          commentDepth: 0,
        });
        openBraceNeed += 1;
        continue;
      }
      out.push(c === "\n" ? "\n" : " ");
      i += 1;
      continue;
    }

    // top.kind === "code"
    if (i >= n) {
      if (top.commentDepth > 0) {
        if (!rollbackOrThrow("unterminated block comment")) {
          return null;
        }
        continue;
      }
      if (top.stopAtCloseBrace) {
        if (!rollbackOrThrow("unterminated interpolation brace in interpolated string")) {
          return null;
        }
        continue;
      }
      frames.pop();
      break;
    }

    const ch = src[i];
    if (top.commentDepth > 0) {
      if (src.startsWith("/-", i)) {
        top.commentDepth += 1;
        out.push("  ");
        i += 2;
      } else if (src.startsWith("-/", i)) {
        top.commentDepth -= 1;
        out.push("  ");
        i += 2;
      } else {
        out.push(ch === "\n" ? "\n" : " ");
        i += 1;
      }
      continue;
    }

    if (top.stopAtCloseBrace) {
      if (ch === "{") {
        top.braceDepth += 1;
        openBraceNeed += 1;
        out.push(ch);
        i += 1;
        continue;
      }
      if (ch === "}") {
        if (top.braceDepth === 0) {
          openBraceNeed -= 1;
          frames.pop();
          out.push("}");
          i += 1;
          continue;
        }
        top.braceDepth -= 1;
        openBraceNeed -= 1;
        out.push(ch);
        i += 1;
        continue;
      }
    }

    // Maximal-munch multi-char tokens ending in `-` or `/` must precede `--` / `/-` (L128, L148).
    if (src.startsWith("<-", i)) {
      out.push("<-");
      i += 2;
      continue;
    }

    if (src.startsWith("\\/", i)) {
      out.push("\\/");
      i += 2;
      continue;
    }

    // Line comment: -- ... \n
    if (src.startsWith("--", i)) {
      while (i < n && src[i] !== "\n") {
        out.push(" ");
        i += 1;
      }
      continue;
    }

    // Subtype bar token `//` must be consumed before `/-` so `//-x` cannot open a block comment (L128).
    if (src.startsWith("//", i)) {
      out.push("//");
      i += 2;
      continue;
    }

    // Block comment: /- ... -/ (nestable)
    if (src.startsWith("/-", i)) {
      top.commentDepth = 1;
      out.push("  ");
      i += 2;
      continue;
    }

    // Prefixed interpolated string literal: s!"...", m!"...", f!"..."
    if (
      (ch === "s" || ch === "m" || ch === "f") &&
      !prevCodePointMatches(src, i, RAW_STR_PREV) &&
      i + 2 < n &&
      src[i + 1] === "!" &&
      src[i + 2] === '"'
    ) {
      out.push("   ");
      i += 3;
      frames.push({
        kind: "interp_str",
        speculative: false,
        startIdx: i - 3,
        savedOutLen: out.length,
        savedOpenBraceNeed: openBraceNeed,
        savedOpenInterpStrs: openInterpStrs,
        savedSpeculativeCount: speculativeCount,
        rootSingle: false,
      });
      openInterpStrs += 1;
      continue;
    }

    // Raw string literal: r#*"..."#*
    if (ch === "r" && !prevCodePointMatches(src, i, RAW_STR_PREV)) {
      const rawRes = scanRawString(i);
      if (rawRes.matched) {
        if (!rawRes.ok) {
          if (!rollbackOrThrow("unterminated raw string literal")) {
            return null;
          }
          continue;
        }
        i = rawRes.nextIdx;
        continue;
      }
    }

    // String literal: "..." (supports bare unprefixed interpolated strings like `println! "{...}"`, `dbg_trace "{...}"`, `throwError "{"/-"}{"a"}"`)
    if (ch === '"') {
      const shouldTryBare =
        bareInterpMode === "auto" ||
        (bareInterpMode === "keyword" && hasBareInterpKeywordBefore(src, i));
      if (shouldTryBare) {
        const cached = bareMemo.get(i);
        if (cached !== BARE_FAILED) {
          if (cached !== undefined) {
            out.push(cached.text);
            i = cached.endIdx;
            continue;
          }
          const savedOutLen = out.length;
          out.push(" ");
          frames.push({
            kind: "interp_str",
            speculative: true,
            startIdx: i,
            savedOutLen,
            savedOpenBraceNeed: openBraceNeed,
            savedOpenInterpStrs: openInterpStrs,
            savedSpeculativeCount: speculativeCount,
            rootSingle: false,
          });
          openInterpStrs += 1;
          speculativeCount += 1;
          i += 1;
          continue;
        }
      } else if (collectPlainStringStarts && frames.length === 1) {
        collectPlainStringStarts.push(i);
      }
      const plainEnd = scanPlainString(i);
      if (plainEnd < 0) {
        if (!rollbackOrThrow("unterminated string literal")) {
          return null;
        }
        continue;
      }
      i = plainEnd;
      continue;
    }

    // Character literal: '...' (distinguished from identifier prime suffix x', supporting full UTF-8/non-BMP code points)
    if (ch === "'" && !prevCodePointMatches(src, i, CHAR_LIT_PREV)) {
      if (i + 2 < n && src[i + 1] === "\\") {
        let j = i + 2;
        if (j < n) {
          j += 1;
          while (j < n && src[j] !== "'" && src[j] !== "\n" && j - i <= 12) {
            j += 1;
          }
          if (j < n && src[j] === "'") {
            out.push(" ".repeat(j - i + 1));
            i = j + 1;
            continue;
          }
        }
      } else if (i + 2 < n && src[i + 1] !== "'" && src[i + 1] !== "\n") {
        const cp = src.codePointAt(i + 1);
        const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
        if (i + 1 + cpLen < n && src[i + 1 + cpLen] === "'") {
          out.push(" ".repeat(cpLen + 2));
          i += cpLen + 2;
          continue;
        }
      }
    }

    // Escaped identifier: «...»
    if (ch === "«") {
      out.push(ch);
      i += 1;
      while (i < n && src[i] !== "»") {
        out.push(src[i]);
        i += 1;
      }
      if (i < n) {
        out.push("»");
        i += 1;
      }
      continue;
    }

    out.push(ch);
    i += 1;
  }

  return out.join("");
}

function countNewlinesBefore(s, idx) {
  let c = 0;
  for (let i = 0; i < idx; i += 1) {
    if (s.charCodeAt(i) === 10) c += 1;
  }
  return c;
}

function cmdTokenAudit(paths) {
  const bad = [];
  for (const p of paths) {
    if (!isRegularFile(p)) {
      bad.push([p, "<missing file>", 0]);
      continue;
    }
    const raw = fs.readFileSync(p, "utf8");
    const suffixCounts = precomputeSuffixCounts(raw);
    const autoMemo = new Map();
    let cleanAuto;
    try {
      cleanAuto = stripLeanCommentsAndStrings(raw, {
        bareInterpMode: "auto",
        bareMemo: autoMemo,
        suffixCounts,
      });
    } catch (e) {
      bad.push([p, `<lex error: ${e.message}>`, 0]);
      continue;
    }
    let hit = findForbiddenToken(cleanAuto, p);
    if (hit) {
      const lineNo = countNewlinesBefore(cleanAuto, hit.index) + 1;
      bad.push([p, hit.token, lineNo]);
      continue;
    }
    const plainStringStarts = [];
    let foundAlt = false;
    for (const mode of ["none", "keyword"]) {
      let cleanAlt = null;
      try {
        cleanAlt = stripLeanCommentsAndStrings(raw, {
          bareInterpMode: mode,
          suffixCounts,
          collectPlainStringStarts: mode === "none" ? plainStringStarts : null,
        });
      } catch {
        cleanAlt = null;
      }
      if (cleanAlt !== null) {
        hit = findForbiddenToken(cleanAlt, p);
        if (hit) {
          const lineNo = countNewlinesBefore(cleanAlt, hit.index) + 1;
          bad.push([p, hit.token, lineNo]);
          foundAlt = true;
          break;
        }
      }
    }
    if (foundAlt) continue;

    // Local bare-interpolation check on every top-level string found in plain ("none") mode so
    // an outer plain string like `"{ /-"` cannot swallow a subsequent bare interpolated string
    // like `println! "{(sorry : Nat)}"` or multiline `dbg_trace\n  "{(sorry : Nat)}"`.
    if (suffixCounts.remClose[0] > 0) {
      for (const qIdx of plainStringStarts) {
        if (suffixCounts.remClose[qIdx] === 0) break;
        const localSeg = stripLeanCommentsAndStrings(raw, {
          bareInterpMode: "auto",
          bareMemo: autoMemo,
          suffixCounts,
          startAtBareInterpQuote: qIdx,
        });
        if (localSeg !== null && localSeg.includes("{")) {
          hit = findForbiddenToken(localSeg, p);
          if (hit) {
            const lineNo =
              countNewlinesBefore(raw, qIdx) + countNewlinesBefore(localSeg, hit.index) + 1;
            bad.push([p, hit.token, lineNo]);
            break;
          }
        }
      }
    }
  }

  if (bad.length > 0) {
    for (const [p, tok, lineNo] of bad) {
      const loc = lineNo ? `${p}:${lineNo}` : p;
      console.error(`ERROR: forbidden zero-trust token \`${tok}\` in ${loc}`);
    }
    return 1;
  }

  console.log(`==> Zero-trust token audit PASS across all ${paths.length} file(s).`);
  return 0;
}

function normalizeWs(s) {
  return s.trim().replace(/\s+/g, " ");
}

function extractDeclName(rest) {
  const m = DECL_NAME_RE.exec(rest.trim());
  return m ? m[0] : "";
}

function stripVisibilityPrefix(t) {
  let out = t;
  if (out.startsWith("private ")) {
    out = out.slice(8);
  } else if (out.startsWith("protected ")) {
    out = out.slice(10);
  }
  if (out.startsWith("noncomputable ")) {
    out = out.slice(14);
  }
  return out;
}

function isCriticalDefLine(body) {
  return (
    body.startsWith("def ") ||
    body.startsWith("inductive ") ||
    body.startsWith("structure ") ||
    body.startsWith("abbrev ") ||
    body.startsWith("class ")
  );
}

function isTopLevelBoundary(t) {
  const b = stripVisibilityPrefix(t);
  return (
    isCriticalDefLine(b) ||
    b.startsWith("theorem ") ||
    b.startsWith("lemma ") ||
    b.startsWith("namespace ") ||
    b.startsWith("end ") ||
    b.startsWith("section ") ||
    b.startsWith("#print ") ||
    b.startsWith("#guard_msgs")
  );
}

function updateNamespaceStack(t, ns) {
  if (t.startsWith("namespace ")) {
    const nm = extractDeclName(t.slice(10));
    return [true, nm ? ns.concat(nm.split(".")) : ns];
  }
  if (t.startsWith("end ")) {
    const nm = extractDeclName(t.slice(4));
    const parts = nm ? nm.split(".") : [];
    if (!nm || ns.length < parts.length) {
      return [true, ns];
    }
    const offset = ns.length - parts.length;
    let matches = true;
    for (let k = 0; k < parts.length; k += 1) {
      if (ns[offset + k] !== parts[k]) {
        matches = false;
        break;
      }
    }
    return [true, matches ? ns.slice(0, offset) : ns];
  }
  return [false, ns];
}

function qualifyDecl(ns, depth, name) {
  if (depth <= 0) return name;
  return `${ns.slice(0, depth).join(".")}.${name}`;
}

function sha256Text(text) {
  return crypto.createHash("sha256").update(text, "utf8").digest("hex");
}

function lexCmp(a, b) {
  return a < b ? -1 : a > b ? 1 : 0;
}

function stripSurroundingQuotes(s) {
  let out = s.trim();
  while (out.startsWith('"')) out = out.slice(1);
  while (out.endsWith('"')) out = out.slice(0, -1);
  return out;
}

function cmdCheckBaselineLock(repoRoot, lockPath, fileOverride) {
  if (!isRegularFile(lockPath)) {
    console.error(`ERROR: baseline lockfile not found: ${lockPath}`);
    return 1;
  }

  const lockKv = Object.create(null);
  const explicitTheorems = [];
  const lockLines = fs.readFileSync(lockPath, "utf8").split(/\r\n|\n|\r/);
  for (let i = 0; i < lockLines.length; i += 1) {
    const line = lockLines[i].trim();
    if (!line || line.startsWith("#")) continue;
    const eqIdx = line.indexOf("=");
    if (eqIdx === -1) {
      console.error(`ERROR: malformed line ${i + 1} in ${lockPath}: ${line}`);
      return 1;
    }
    const k = line.slice(0, eqIdx).trim();
    const v = line.slice(eqIdx + 1).trim();
    let vParsed;
    if (v.startsWith('"') && v.endsWith('"') && v.length >= 2) {
      vParsed = v.slice(1, -1);
    } else if (v.startsWith("[") && v.endsWith("]")) {
      vParsed = v
        .slice(1, -1)
        .split(",")
        .map((x) => x.trim())
        .filter((x) => x.length > 0)
        .map(stripSurroundingQuotes);
    } else {
      vParsed = v;
    }
    if (k === "theorem") {
      explicitTheorems.push(String(vParsed));
    } else if (k === "theorems" && Array.isArray(vParsed)) {
      explicitTheorems.push(...vParsed);
    } else if (!k || k in lockKv) {
      console.error(`ERROR: empty or repeated baseline key \`${k}\` at ${lockPath}:${i + 1}`);
      return 1;
    } else {
      lockKv[k] = vParsed;
    }
  }

  const requiredKeys = [
    "schema_version",
    "file",
    "theorem_count",
    "axiom_guard_count",
    "definition_count",
    "theorems_sha256",
    "definitions_sha256",
    "axiom_guards_sha256",
    "combined_sha256",
  ];
  for (const rk of requiredKeys) {
    if (!(rk in lockKv)) {
      console.error(`ERROR: missing required key \`${rk}\` in ${lockPath}`);
      return 1;
    }
  }

  const moduleKeys = Object.keys(lockKv).filter((key) => key.startsWith("module.")).sort(lexCmp);
  if (moduleKeys.length || "module_count" in lockKv || "modules_sha256" in lockKv) {
    const entries = moduleKeys.map((key) => key.slice("module.".length) + "=" + lockKv[key]);
    if (String(entries.length) !== lockKv.module_count ||
        sha256Text(entries.join("\n")) !== lockKv.modules_sha256) {
      console.error(`ERROR: inconsistent module table in ${lockPath}`);
      return 1;
    }
  }

  const targetRel = String(lockKv.file);
  const targetPath = fileOverride
    ? fileOverride
    : path.isAbsolute(targetRel)
      ? targetRel
      : path.join(repoRoot, targetRel);
  if (!isRegularFile(targetPath)) {
    console.error(`ERROR: baseline target Lean file not found: ${targetPath}`);
    return 1;
  }

  const src = fs.readFileSync(targetPath, "utf8");
  let stripped;
  try {
    stripped = stripLeanCommentsAndStrings(src);
  } catch (e) {
    console.error(`ERROR: lexer error in ${targetPath}: ${e.message}`);
    return 1;
  }

  const fm = findForbiddenToken(stripped, targetPath);
  if (fm) {
    const lineNo = countNewlinesBefore(stripped, fm.index) + 1;
    console.error(`ERROR: forbidden token \`${fm.token}\` at ${targetPath}:${lineNo}`);
    return 1;
  }

  const lines = stripped.split(/\r\n|\n|\r/);
  let idx = 0;
  const theorems = new Map();
  const defs = [];
  const guards = [];
  let ns = [];

  while (idx < lines.length) {
    const t = lines[idx].trim();
    const [isNs, nextNs] = updateNamespaceStack(t, ns);
    if (isNs) {
      ns = nextNs;
      idx += 1;
      continue;
    }
    if (t.startsWith("#print axioms ")) {
      const nm = extractDeclName(t.slice(14));
      if (nm) guards.push([ns.slice(), nm]);
      idx += 1;
      continue;
    }
    const body = stripVisibilityPrefix(t);
    let thmRest = null;
    if (body.startsWith("theorem ")) {
      thmRest = body.slice(8);
    } else if (body.startsWith("lemma ")) {
      thmRest = body.slice(6);
    }
    if (thmRest !== null) {
      const nm = extractDeclName(thmRest);
      if (nm) {
        const parts = [body];
        let j = idx + 1;
        let hasEq = body.includes(":=");
        while (!hasEq && j < lines.length) {
          const nt = lines[j].trim();
          if (nt.startsWith("| ") || nt === "|" || isTopLevelBoundary(nt)) {
            break;
          }
          parts.push(nt);
          if (nt.includes(":=")) hasEq = true;
          j += 1;
        }
        const sig = parts.join(" ");
        const eqPos = sig.indexOf(":=");
        const hdr = normalizeWs(eqPos >= 0 ? sig.slice(0, eqPos) : sig);
        const q = qualifyDecl(ns, ns.length, nm);
        theorems.set(q, hdr);
        idx = j;
        continue;
      }
      idx += 1;
      continue;
    }
    if (isCriticalDefLine(body)) {
      const parts = [body];
      let j = idx + 1;
      while (j < lines.length && !isTopLevelBoundary(lines[j].trim())) {
        const nt = lines[j].trim();
        if (nt) parts.push(nt);
        j += 1;
      }
      defs.push(normalizeWs(parts.join(" ")));
      idx = j;
      continue;
    }
    idx += 1;
  }

  const unmatchedGuards = [];
  const resolvedGuards = [];
  for (const [gNs, gNm] of guards) {
    let found = null;
    for (let depth = gNs.length; depth >= 0; depth -= 1) {
      const cand = qualifyDecl(gNs, depth, gNm);
      if (theorems.has(cand)) {
        found = cand;
        break;
      }
    }
    if (found === null) {
      unmatchedGuards.push(gNm);
    } else {
      resolvedGuards.push(found);
    }
  }

  if (unmatchedGuards.length > 0) {
    console.error(
      `ERROR: \`#print axioms\` target(s) missing from ${targetPath}: ${unmatchedGuards.slice(0, 10).join(", ")}`,
    );
    return 1;
  }

  const missingExplicit = explicitTheorems.filter((name) => !theorems.has(name));
  if (missingExplicit.length > 0) {
    console.error(
      `ERROR: baseline.lock theorem(s) missing from ${targetPath}: ${missingExplicit.slice(0, 10).join(", ")}`,
    );
    return 1;
  }

  const sortedTkeys = Array.from(theorems.keys()).sort(lexCmp);
  const thmVals = sortedTkeys.map((k) => theorems.get(k));
  const sortedDefs = defs.slice().sort(lexCmp);
  const sortedGuards = Array.from(new Set(resolvedGuards)).sort(lexCmp);

  const tSha = sha256Text(thmVals.join("\n"));
  const dSha = sha256Text(sortedDefs.join("\n"));
  const aSha = sha256Text(sortedGuards.join("\n"));
  const combSrc =
    `v1\ntheorems=${sortedTkeys.length}\naxioms=${sortedGuards.length}\ndefs=${sortedDefs.length}\n` +
    `${tSha}\n${dSha}\n${aSha}\n`;
  const cSha = sha256Text(combSrc);

  const actual = {
    schema_version: "1",
    theorem_count: String(sortedTkeys.length),
    axiom_guard_count: String(sortedGuards.length),
    definition_count: String(sortedDefs.length),
    theorems_sha256: tSha,
    definitions_sha256: dSha,
    axiom_guards_sha256: aSha,
    combined_sha256: cSha,
  };

  const mismatches = [];
  for (const [k, val] of Object.entries(actual)) {
    if (String(lockKv[k]) !== val) {
      mismatches.push(`${k}: expected ${lockKv[k]}, got ${val}`);
    }
  }
  if (mismatches.length > 0) {
    console.error(`ERROR: baseline lock mismatch against ${lockPath}:`);
    for (const mm of mismatches) {
      console.error(`  - ${mm}`);
    }
    return 1;
  }

  console.log(
    `==> Baseline lock PASS (${lockPath}: ${sortedTkeys.length} theorems, ` +
      `${sortedGuards.length} axiom guards, ${sortedDefs.length} defs, combined=${cSha.slice(0, 16)}...).`,
  );
  return 0;
}

function cmdCheckToolchainFiles(repoRoot, leanVersionStr) {
  const leanDir = path.join(repoRoot, "verify", "lean");
  const tcPath = path.join(leanDir, "lean-toolchain");
  if (!isRegularFile(tcPath)) {
    console.error(`ERROR: missing required Lean toolchain pin file: ${tcPath}`);
    return 1;
  }
  const pinned = fs.readFileSync(tcPath, "utf8").trim();
  if (!pinned) {
    console.error(`ERROR: empty Lean toolchain file: ${tcPath}`);
    return 1;
  }
  const mPin = /(?:^|[:v])(\d+\.\d+\.\d+(?:-[A-Za-z0-9.-]+)?)$/.exec(pinned);
  if (!mPin) {
    console.error(`ERROR: invalid Lean toolchain pin format in ${tcPath}: \`${pinned}\``);
    return 1;
  }
  const mAct = /\bversion\s+(\d+\.\d+\.\d+(?:-[A-Za-z0-9.-]+)?)\b/.exec(leanVersionStr);
  if (!mAct || mAct[1] !== mPin[1]) {
    console.error(
      `ERROR: lean-toolchain pins \`${pinned}\` (${mPin[1]}) but active lean is \`${leanVersionStr}\``,
    );
    return 1;
  }
  console.log(`==> Lean toolchain pin PASS (${tcPath}: ${pinned}).`);

  const manifestPath = path.join(leanDir, "lake-manifest.json");
  if (isRegularFile(manifestPath)) {
    let data;
    try {
      data = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
    } catch (exc) {
      console.error(`ERROR: invalid JSON in ${manifestPath}: ${exc.message}`);
      return 1;
    }
    if (data === null || typeof data !== "object" || Array.isArray(data)) {
      console.error(`ERROR: expected a Lake manifest object in ${manifestPath}`);
      return 1;
    }
    const pkgs = data.packages === undefined ? [] : data.packages;
    if (!Array.isArray(pkgs)) {
      console.error(`ERROR: invalid packages field in ${manifestPath}`);
      return 1;
    }
    for (const pkg of pkgs) {
      if (!pkg || typeof pkg.rev !== "string" || !pkg.rev.trim()) {
        console.error(
          `ERROR: unpinned package entry in ${manifestPath}: ${JSON.stringify(pkg)}`,
        );
        return 1;
      }
    }
    console.log(`==> Lake manifest pin PASS (${manifestPath}: ${pkgs.length} pinned package(s)).`);
  }
  return 0;
}

function cmdCheckPatternSync(repoRoot) {
  const zedPath = path.join(repoRoot, "zed/selfhost/verify/kernel_gate/bypass_scanner.zed");
  if (!isRegularFile(zedPath)) {
    console.error(`ERROR: missing Zed bypass scanner: ${zedPath}`);
    return 1;
  }
  const zedSrc = fs.readFileSync(zedPath, "utf8");
  const expected = PATTERNS_DATA.zed_kernel_gate_patterns;
  const missing = [];
  for (const pat of expected) {
    if (!zedSrc.includes(`"${pat}"`)) {
      missing.push(pat);
    }
  }
  const mCount = /FORBIDDEN_PATTERN_COUNT\s*=\s*(\d+)\s*;/.exec(zedSrc);
  const declaredCount = mCount ? Number(mCount[1]) : -1;
  if (missing.length > 0 || declaredCount !== expected.length) {
    if (missing.length > 0) {
      console.error(`ERROR: bypass_scanner.zed missing patterns from lean_forbidden_patterns.json: ${missing.join(", ")}`);
    }
    if (declaredCount !== expected.length) {
      console.error(`ERROR: FORBIDDEN_PATTERN_COUNT=${declaredCount} != lean_forbidden_patterns.json count ${expected.length}`);
    }
    return 1;
  }
  for (const tok of PATTERNS_DATA.core_soundness_tokens) {
    const covered = expected.includes(tok) || expected.includes(`@[${tok}`);
    if (!covered) {
      console.error(`ERROR: core soundness token '${tok}' is not covered by zed_kernel_gate_patterns`);
      return 1;
    }
  }
  const expectedAllowedImports = Array.isArray(PATTERNS_DATA.allowed_imports)
    ? PATTERNS_DATA.allowed_imports
    : ["Init"];
  const mImp = /ALLOWED_IMPORTS\s*=\s*\[([^\]]*)\]\s*;/.exec(zedSrc);
  const zedAllowedImports = mImp
    ? [...mImp[1].matchAll(/"([^"]+)"/g)].map((mm) => mm[1])
    : null;
  if (
    !zedAllowedImports ||
    zedAllowedImports.length !== expectedAllowedImports.length ||
    zedAllowedImports.some((v, idx) => v !== expectedAllowedImports[idx])
  ) {
    console.error(
      `ERROR: bypass_scanner.zed ALLOWED_IMPORTS (${JSON.stringify(zedAllowedImports)}) != lean_forbidden_patterns.json allowed_imports (${JSON.stringify(expectedAllowedImports)})`,
    );
    return 1;
  }
  console.log(
    `==> Pattern catalog sync PASS (${expected.length} Zed patterns, ${PATTERNS_DATA.core_soundness_tokens.length} shared core tokens, ${expectedAllowedImports.length} allowed import(s)).`,
  );
  return 0;
}

function main(argv) {
  if (argv.length < 3) {
    console.error(
      "Usage: lean_audit_common.mjs <token-audit|check-baseline-lock|check-toolchain|check-pattern-sync> ...",
    );
    return 2;
  }
  const cmd = argv[2];
  if (cmd === "token-audit") {
    return cmdTokenAudit(argv.slice(3));
  }
  if (cmd === "check-pattern-sync") {
    if (argv.length < 4) {
      console.error("Usage: lean_audit_common.mjs check-pattern-sync <repo_root>");
      return 2;
    }
    return cmdCheckPatternSync(argv[3]);
  }
  if (cmd === "check-baseline-lock") {
    if (argv.length < 5) {
      console.error(
        "Usage: lean_audit_common.mjs check-baseline-lock <repo_root> <lock_path> [file_override]",
      );
      return 2;
    }
    return cmdCheckBaselineLock(argv[3], argv[4], argv[5] || "");
  }
  if (cmd === "check-toolchain") {
    if (argv.length < 5) {
      console.error(
        "Usage: lean_audit_common.mjs check-toolchain <repo_root> <lean_version_str>",
      );
      return 2;
    }
    return cmdCheckToolchainFiles(argv[3], argv[4]);
  }
  console.error(`ERROR: unknown subcommand: ${cmd}`);
  return 2;
}

process.exit(main(process.argv));
