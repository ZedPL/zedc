// Declarative //@control and //@output comment directive parser, stripper,
// and two-way binding helpers for live Zed documentation examples.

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

function isIdentStart(ch) {
  return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || ch === '_';
}

function isIdentCont(ch) {
  return isIdentStart(ch) || (ch >= '0' && ch <= '9');
}

function skipLineComment(src, i) {
  while (i < src.length && src[i] !== '\n') i += 1;
  return i;
}

function skipBlockComment(src, i) {
  let depth = 1;
  i += 2;
  while (i < src.length && depth > 0) {
    if (src[i] === '/' && src[i + 1] === '*') {
      depth += 1;
      i += 2;
    } else if (src[i] === '*' && src[i + 1] === '/') {
      depth -= 1;
      i += 2;
    } else {
      i += 1;
    }
  }
  return i;
}

function skipStringLiteral(src, i) {
  if (src.startsWith('"""', i)) {
    i += 3;
    while (i < src.length) {
      if (src[i] === '\\' && i + 1 < src.length) {
        i += 2;
      } else if (src.startsWith('"""', i)) {
        return i + 3;
      } else {
        i += 1;
      }
    }
    return i;
  }
  i += 1;
  while (i < src.length) {
    if (src[i] === '\\' && i + 1 < src.length) {
      i += 2;
    } else if (src[i] === '"') {
      return i + 1;
    } else {
      i += 1;
    }
  }
  return i;
}

function skipTrivia(src, i) {
  while (i < src.length) {
    const ch = src[i];
    if (ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r') {
      i += 1;
    } else if (ch === '/' && src[i + 1] === '/') {
      i = skipLineComment(src, i + 2);
    } else if (ch === '/' && src[i + 1] === '*') {
      i = skipBlockComment(src, i);
    } else {
      break;
    }
  }
  return i;
}

function findBindingSpan(code, varName) {
  const src = String(code ?? '');
  if (!varName) return null;
  let i = 0;
  let prevCanDot = false;
  let prevWasDot = false;
  let prevIdent = '';
  const braceStack = [];
  let nestedFallback = null;

  while (i < src.length) {
    i = skipTrivia(src, i);
    if (i >= src.length) break;
    const ch = src[i];

    if (ch === '"') {
      i = skipStringLiteral(src, i);
      prevCanDot = true;
      prevWasDot = false;
      prevIdent = '';
      continue;
    }

    if (ch === '{') {
      braceStack.push(prevIdent === 'with' ? 'with' : 'block');
      prevCanDot = false;
      prevWasDot = false;
      prevIdent = '';
      i += 1;
      continue;
    }

    if (ch === '}') {
      if (braceStack.length > 0) braceStack.pop();
      prevCanDot = true;
      prevWasDot = false;
      prevIdent = '';
      i += 1;
      continue;
    }

    if ((ch === '#' || ch === '@') && i + 1 < src.length && isIdentStart(src[i + 1])) {
      i += 2;
      while (i < src.length && isIdentCont(src[i])) i += 1;
      prevCanDot = true;
      prevWasDot = false;
      prevIdent = '';
      continue;
    }

    let identStart = -1;
    let identEnd = -1;
    let isMemberAccess = false;
    if (ch === '.' && !prevCanDot && i + 1 < src.length && isIdentStart(src[i + 1])) {
      identStart = i + 1;
      identEnd = identStart + 1;
      while (identEnd < src.length && isIdentCont(src[identEnd])) identEnd += 1;
      if (identEnd < src.length && src[identEnd] === "'") identEnd += 1;
    } else if (isIdentStart(ch)) {
      identStart = i;
      identEnd = i + 1;
      while (identEnd < src.length && isIdentCont(src[identEnd])) identEnd += 1;
      if (identEnd < src.length && src[identEnd] === "'") identEnd += 1;
      isMemberAccess = prevWasDot;
    }

    if (identStart !== -1) {
      const ident = src.slice(identStart, identEnd);
      if (!isMemberAccess && ident === varName) {
        const eqPos = skipTrivia(src, identEnd);
        if (src[eqPos] === '=' && src[eqPos + 1] !== '=' && src[eqPos + 1] !== '>') {
          const valStart = skipTrivia(src, eqPos + 1);
          let j = valStart;
          let depth = 0;
          let semiIdx = -1;
          let lastNonTriviaEnd = valStart;
          while (j < src.length) {
            const c = src[j];
            if (c === ' ' || c === '\t' || c === '\n' || c === '\r') {
              j += 1;
            } else if (c === '"') {
              j = skipStringLiteral(src, j);
              lastNonTriviaEnd = j;
            } else if (c === '/' && src[j + 1] === '/') {
              j = skipLineComment(src, j + 2);
            } else if (c === '/' && src[j + 1] === '*') {
              j = skipBlockComment(src, j);
            } else if (c === '(' || c === '[' || c === '{') {
              depth += 1;
              j += 1;
              lastNonTriviaEnd = j;
            } else if (c === ')' || c === ']' || c === '}') {
              if (depth > 0) depth -= 1;
              j += 1;
              lastNonTriviaEnd = j;
            } else if (c === ';' && depth === 0) {
              semiIdx = j;
              break;
            } else {
              j += 1;
              lastNonTriviaEnd = j;
            }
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
      i = identEnd;
      prevCanDot = true;
      prevWasDot = false;
      prevIdent = isMemberAccess || ch === '.' ? '' : ident;
      continue;
    }

    if (ch >= '0' && ch <= '9') {
      i += 1;
      while (i < src.length && isIdentCont(src[i])) i += 1;
      prevCanDot = true;
      prevWasDot = false;
      prevIdent = '';
      continue;
    }

    prevWasDot = ch === '.';
    prevCanDot = ch === ')' || ch === ']' || ch === '}';
    prevIdent = '';
    i += 1;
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
    .replaceAll('\t', '\\t');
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
      .replace(/\\([\\nrt"])/g, (_, ch) => {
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
  const lines = String(rawSource ?? '').split('\n');
  const controls = [];
  const outputs = [];
  const visible = [];

  for (const line of lines) {
    const trimmed = line.trim();
    const ctrlMatch = /^\/\/\s*@control\s+([A-Za-z_][A-Za-z0-9_]*)\s+([A-Za-z_][A-Za-z0-9_]*)(.*)$/.exec(trimmed);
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

    const outMatch = /^\/\/\s*@output\s+([A-Za-z_][A-Za-z0-9_]*)\s+([A-Za-z_][A-Za-z0-9_]*)(.*)$/.exec(trimmed);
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
