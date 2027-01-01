// Declarative //@control and //@output comment directive parser, stripper,
// and two-way binding helpers for live Zed documentation examples.

import { highlightZed } from '../highlight.js';

function parseAttrMap(rest) {
  const attrs = {};
  const re = /([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(?:"([^"]*)"|'([^']*)'|(\S+))/g;
  for (const m of rest.matchAll(re)) {
    attrs[m[1]] = m[2] ?? m[3] ?? m[4] ?? '';
  }
  return attrs;
}

function parseOptions(raw) {
  if (!raw) return [];
  return raw
    .split('|')
    .map((entry) => entry.trim())
    .filter(Boolean)
    .map((entry) => {
      const idx = entry.indexOf(':');
      if (idx === -1) return { value: entry, label: entry };
      return {
        value: entry.slice(0, idx).trim(),
        label: entry.slice(idx + 1).trim(),
      };
    });
}

function toFinite(val, fallback) {
  const n = Number(val);
  return Number.isFinite(n) ? n : fallback;
}

const HTML_UNESCAPE_RE = /&(?:amp|lt|gt|quot);/g;
const HIGHLIGHT_SPAN_RE = /<span class="tok-([a-z]+)">([\s\S]*?)<\/span>/g;
const PLAIN_SUBTOKEN_RE = /(\s+)|([A-Za-z_][A-Za-z0-9_]*)|([\s\S])/g;

function unescapeHighlightHtml(html) {
  return html.replace(HTML_UNESCAPE_RE, (ent) => {
    if (ent === '&amp;') return '&';
    if (ent === '&lt;') return '<';
    if (ent === '&gt;') return '>';
    return '"';
  });
}

function pushPlainSubtokens(tokens, raw, baseOffset) {
  let offset = baseOffset;
  PLAIN_SUBTOKEN_RE.lastIndex = 0;
  while (true) {
    const m = PLAIN_SUBTOKEN_RE.exec(raw);
    if (!m) break;
    const text = m[0];
    const cls = m[1] ? 'ws' : m[2] ? 'ident' : 'punct';
    tokens.push({ start: offset, end: offset + text.length, cls, text });
    offset += text.length;
  }
  return offset;
}

/**
 * Tokenizes Zed source using the canonical `highlight.js` tokenizer so comments
 * (`//`, `//>`, nested block comments) and strings (`"..."`, `"""..."""`) are
 * never misread as bindings or statement delimiters.
 */
function tokenizeSource(src) {
  const html = highlightZed(src);
  const tokens = [];
  let htmlPos = 0;
  let offset = 0;
  HIGHLIGHT_SPAN_RE.lastIndex = 0;

  while (true) {
    const m = HIGHLIGHT_SPAN_RE.exec(html);
    if (!m) break;
    if (m.index > htmlPos) {
      const plain = unescapeHighlightHtml(html.slice(htmlPos, m.index));
      offset = pushPlainSubtokens(tokens, plain, offset);
    }
    const cls = m[1];
    const text = unescapeHighlightHtml(m[2]);
    tokens.push({ start: offset, end: offset + text.length, cls, text });
    offset += text.length;
    htmlPos = m.index + m[0].length;
  }

  if (htmlPos < html.length) {
    const plain = unescapeHighlightHtml(html.slice(htmlPos));
    pushPlainSubtokens(tokens, plain, offset);
  }
  return tokens;
}

function isTriviaToken(tok) {
  return tok.cls === 'ws' || tok.cls === 'comment' || tok.cls === 'watch';
}

function nextNonTriviaIndex(tokens, startIdx) {
  let idx = startIdx;
  while (idx < tokens.length && isTriviaToken(tokens[idx])) {
    idx += 1;
  }
  return idx;
}

function findBindingSpan(code, varName) {
  const src = String(code ?? '');
  if (!varName) return null;

  const tokens = tokenizeSource(src);
  const braceStack = [];
  let nestedFallback = null;
  let prevNonTrivia = null;

  for (let idx = 0; idx < tokens.length; idx += 1) {
    const tok = tokens[idx];
    if (isTriviaToken(tok)) continue;

    if (tok.cls === 'punct' && tok.text === '{') {
      braceStack.push(prevNonTrivia && prevNonTrivia.cls === 'kw' && prevNonTrivia.text === 'with' ? 'with' : 'block');
      prevNonTrivia = tok;
      continue;
    }

    if (tok.cls === 'punct' && tok.text === '}') {
      if (braceStack.length > 0) braceStack.pop();
      prevNonTrivia = tok;
      continue;
    }

    let candidateName = null;
    if (tok.cls === 'dotfield') {
      // Reject immediate postfix access like `arr[0].n` or `{ a = 1 }.n` or `"s".n`.
      const prevCh = tok.start > 0 ? src[tok.start - 1] : '';
      if (prevCh !== ']' && prevCh !== '}' && prevCh !== '"') {
        candidateName = tok.text.slice(1);
      }
    } else if (
      tok.cls === 'ident' ||
      tok.cls === 'kw' ||
      tok.cls === 'type' ||
      tok.cls === 'builtin'
    ) {
      const isMemberAccess = prevNonTrivia !== null && prevNonTrivia.cls === 'punct' && prevNonTrivia.text === '.';
      if (!isMemberAccess) {
        candidateName = tok.text;
      }
    }

    if (candidateName === varName) {
      const eqIdx = nextNonTriviaIndex(tokens, idx + 1);
      const eqTok = eqIdx < tokens.length ? tokens[eqIdx] : null;
      if (eqTok && eqTok.cls === 'op' && eqTok.text === '=' && src[eqTok.end] !== '>') {
        const valIdx = nextNonTriviaIndex(tokens, eqIdx + 1);
        if (valIdx < tokens.length) {
          const valStart = tokens[valIdx].start;
          let depth = 0;
          let semiIdx = -1;
          let lastNonTriviaEnd = valStart;

          for (let j = valIdx; j < tokens.length; j += 1) {
            const cur = tokens[j];
            if (isTriviaToken(cur)) continue;
            if (cur.cls === 'punct') {
              if (cur.text === '(' || cur.text === '[' || cur.text === '{') {
                depth += 1;
                lastNonTriviaEnd = cur.end;
                continue;
              }
              if (cur.text === ')' || cur.text === ']' || cur.text === '}') {
                if (depth > 0) depth -= 1;
                lastNonTriviaEnd = cur.end;
                continue;
              }
              if (cur.text === ';' && depth === 0) {
                semiIdx = cur.start;
                break;
              }
            }
            lastNonTriviaEnd = cur.end;
          }

          if (semiIdx !== -1) {
            const valEnd = lastNonTriviaEnd;
            const span = { valStart, valEnd, semiIdx, value: src.slice(valStart, valEnd) };
            // Prefer top-level (brace depth 0) bindings; never target fields inside `with { ... }`.
            if (braceStack.length === 0) {
              return span;
            }
            if (nestedFallback === null && !braceStack.includes('with')) {
              nestedFallback = span;
            }
          }
        }
      }
    }

    prevNonTrivia = tok;
  }

  return nestedFallback;
}

/**
 * Encodes plain text as a valid double-quoted Zed string literal.
 */
export function encodeZedStringLiteral(text) {
  const escaped = String(text ?? '')
    .replaceAll('\\', '\\\\')
    .replaceAll('"', '\\"')
    .replaceAll('\n', '\\n')
    .replaceAll('\r', '\\r')
    .replaceAll('\t', '\\t')
    .replaceAll('\0', '\\0')
    .replaceAll('${', '\\${');
  return `"${escaped}"`;
}

/**
 * Decodes a double-quoted Zed string literal into plain text for a text input control.
 */
export function decodeZedStringLiteral(expr) {
  const trimmed = String(expr ?? '').trim();
  if (trimmed.length >= 2 && trimmed.startsWith('"') && trimmed.endsWith('"')) {
    return trimmed
      .slice(1, -1)
      .replace(/\\(?:u\{([\da-fA-F]{1,6})\}|([\\nrt0"$]))/g, (escape, hex, ch) => {
        if (hex !== undefined) {
          const cp = Number.parseInt(hex, 16);
          return cp <= 0x10ffff && (cp < 0xd800 || cp > 0xdfff) ? String.fromCodePoint(cp) : escape;
        }
        if (ch === '0') return '\0';
        if (ch === 'n') return '\n';
        if (ch === 'r') return '\r';
        if (ch === 't') return '\t';
        return ch;
      });
  }
  return trimmed;
}

/**
 * Extracts the current Zed literal expression assigned to `varName`
 * (`varName = <expr>;` or `.varName = <expr>;`), skipping comments and strings.
 */
export function readBindingValue(code, varName) {
  const span = findBindingSpan(code, varName);
  return span ? span.value : null;
}

/**
 * Updates the first assignment to `varName` (`varName = <old>;` or `.varName = <old>;`)
 * to `newExpr`, preserving indentation, comments, strings, and dot-exposure prefix.
 */
export function writeBindingValue(code, varName, newExpr) {
  const span = findBindingSpan(code, varName);
  if (!span) return code;
  return `${code.slice(0, span.valStart)}${String(newExpr)}${code.slice(span.valEnd)}`;
}

/**
 * Parses `//@control` and `//@output` comment directives from a Zed snippet and
 * strips those directive lines from `visibleCode` before displaying to the user.
 */
export function parseDirectives(rawSource) {
  const source = String(rawSource ?? '');
  const lines = source.split('\n');
  const commentStarts = new Set(tokenizeSource(source)
    .filter((tok) => tok.cls === 'comment')
    .map((tok) => tok.start));
  const controls = [];
  const outputs = [];
  const visible = [];

  let lineStart = 0;
  for (const line of lines) {
    const trimmed = line.trimStart();
    const firstToken = lineStart + line.length - trimmed.length;
    lineStart += line.length + 1;
    if (!trimmed.startsWith('//') || !commentStarts.has(firstToken)) {
      visible.push(line);
      continue;
    }
    const ctrlMatch = /^\/\/\s*@control\s+([A-Za-z_][A-Za-z0-9_]*)\s+([A-Za-z_][A-Za-z0-9_]*)(.*)$/.exec(trimmed.trimEnd());
    if (ctrlMatch) {
      const [, name, kind, rest] = ctrlMatch;
      const attrs = parseAttrMap(rest);
      const step = attrs.step !== undefined ? toFinite(attrs.step, 1) : 1;
      controls.push({
        name,
        kind: kind.toLowerCase(),
        label: attrs.label || name.replaceAll('_', ' '),
        unit: attrs.unit || '',
        min: attrs.min !== undefined ? toFinite(attrs.min, 0) : 0,
        max: attrs.max !== undefined ? toFinite(attrs.max, 100) : 100,
        step: step > 0 ? step : 1,
        options: parseOptions(attrs.options || ''),
        defaultValue: attrs.default ?? null,
      });
      continue;
    }

    const outMatch = /^\/\/\s*@output\s+([A-Za-z_][A-Za-z0-9_]*)\s+([A-Za-z_][A-Za-z0-9_]*)(.*)$/.exec(trimmed.trimEnd());
    if (outMatch) {
      const [, name, display, rest] = outMatch;
      const attrs = parseAttrMap(rest);
      outputs.push({
        name,
        display: display.toLowerCase(),
        label: attrs.label || name.replaceAll('_', ' '),
        unit: attrs.unit || '',
        min: attrs.min !== undefined ? toFinite(attrs.min, 0) : 0,
        max: attrs.max !== undefined ? toFinite(attrs.max, 100) : 100,
        digits: attrs.digits !== undefined ? Math.max(0, Math.min(12, Math.trunc(toFinite(attrs.digits, 6)))) : null,
      });
      continue;
    }

    visible.push(line);
  }

  // Remove leading blank lines left behind after stripping header directives.
  while (visible.length > 0 && visible[0].trim() === '') {
    visible.shift();
  }
  const visibleCode = visible.join('\n');

  for (const ctrl of controls) {
    const bound = readBindingValue(visibleCode, ctrl.name);
    if (bound !== null) {
      ctrl.initialValue = bound;
    } else if (ctrl.defaultValue !== null) {
      ctrl.initialValue = ctrl.defaultValue;
    } else if (ctrl.kind === 'checkbox') {
      ctrl.initialValue = 'false';
    } else if (ctrl.kind === 'text') {
      ctrl.initialValue = '""';
    } else if (ctrl.options.length > 0) {
      ctrl.initialValue = ctrl.options[0].value;
    } else {
      ctrl.initialValue = String(ctrl.min);
    }
  }

  return { visibleCode, controls, outputs };
}

function decimalPlaces(value) {
  if (!Number.isFinite(value)) return 0;
  const text = String(value).toLowerCase();
  const expIdx = text.indexOf('e');
  if (expIdx !== -1) {
    const mantissa = text.slice(0, expIdx);
    const exponent = Number(text.slice(expIdx + 1));
    const fracLen = (mantissa.split('.')[1] || '').length;
    return Math.max(0, fracLen - exponent);
  }
  const dotIdx = text.indexOf('.');
  return dotIdx === -1 ? 0 : text.length - dotIdx - 1;
}

const ZED_NUMERIC_LITERAL_RE = /^[+-]?\d(?:_?\d)*(?:\.\d(?:_?\d)*)?(?:[eE][+-]?\d(?:_?\d)*)?$/;

/**
 * Parses a Zed numeric literal (supporting `_` digit separators) into a finite
 * JS number, returning `NaN` for empty/whitespace or invalid inputs.
 */
export function parseZedNumericLiteral(rawVal) {
  if (typeof rawVal === 'number') return rawVal;
  if (typeof rawVal === 'string') {
    const trimmed = rawVal.trim();
    if (trimmed === '') return NaN;
    if (ZED_NUMERIC_LITERAL_RE.test(trimmed)) {
      return Number(trimmed.replaceAll('_', ''));
    }
    return Number(trimmed);
  }
  return NaN;
}

/**
 * Formats a numeric slider/number value snapped cleanly to `step` within
 * `[min, lastValidStep <= max]` using precision derived from both `min` and `step`.
 */
export function snapNumericLiteral(rawVal, ctrl = {}) {
  const cfg = ctrl && typeof ctrl === 'object' ? ctrl : {};
  const num = parseZedNumericLiteral(rawVal);
  const min = Number.isFinite(cfg.min) ? cfg.min : 0;
  const rawMax = Number.isFinite(cfg.max) ? cfg.max : min;
  const max = Math.max(min, rawMax);
  const step = cfg.step > 0 && Number.isFinite(cfg.step) ? cfg.step : 1;
  const decimals = Math.min(100, Math.max(decimalPlaces(step), decimalPlaces(min)));

  const formatValue = (val) => {
    if (decimals === 0) {
      const rounded = Math.round(val);
      return String(Object.is(rounded, -0) ? 0 : rounded);
    }
    const fixed = val.toFixed(decimals);
    return Number(fixed) === 0 ? (0).toFixed(decimals) : fixed;
  };

  if (!Number.isFinite(num)) return formatValue(min);

  const clamped = Math.min(max, Math.max(min, num));
  const span = max - min;
  let maxStepIndex = span <= 0 ? 0 : Math.floor(span / step + 1e-12);
  const tol = 1e-12 * Math.max(Math.abs(max), Math.abs(min), step);
  while (
    maxStepIndex > 0 &&
    (min + maxStepIndex * step > max + tol || Number(formatValue(min + maxStepIndex * step)) > max)
  ) {
    maxStepIndex -= 1;
  }
  const rawStepIndex = Math.round((clamped - min) / step);
  const stepIndex = Math.max(0, Math.min(maxStepIndex, rawStepIndex));
  const snapped = Math.min(max, Math.max(min, min + stepIndex * step));
  return formatValue(snapped);
}
