//! Category 9 shell pattern parsing and deterministic `"auto"` root classifiers.

#![forbid(unsafe_code)]

use super::SlotKind;
use super::pattern_lex::{LexedPattern, PatTokenKind};
use super::pattern_parse::{ShellPipePattern, SlotOrLit};

/// Parses Category 9 backtick shell / `with opt: val` / `| next` patterns.
pub(super) fn try_parse_shell_pipe(lexed: &LexedPattern) -> Option<ShellPipePattern> {
    let first_raw = match lexed.tokens.first()?.kind {
        PatTokenKind::Raw(ref s) => s.trim_start(),
        _ => return None,
    };
    if !first_raw.starts_with('`') {
        return None;
    }
    let mut cmd_slot = None;
    let mut cmd_literal = None;
    let mut args_slot = None;
    let mut with_opts = Vec::new();
    let mut has_pipe = false;
    let mut pipe_next = None;
    let mut in_backtick = false;
    let mut in_brackets = false;
    let mut after_with = false;
    let mut pending_opt: Option<SlotOrLit> = None;
    for tok in &lexed.tokens {
        match &tok.kind {
            PatTokenKind::Raw(s) => {
                for piece in s.split_whitespace() {
                    if !in_backtick && piece.starts_with('`') {
                        in_backtick = !piece.ends_with('`') || piece.len() == 1;
                        let inner = piece.trim_matches('`');
                        if !inner.is_empty() && !inner.contains('[') {
                            cmd_literal = Some(inner.to_owned());
                        }
                        if piece.contains('[') {
                            in_brackets = true;
                        }
                    } else if piece.contains('`') {
                        in_backtick = false;
                        if piece.contains('[') {
                            in_brackets = true;
                        }
                    } else if piece == "[" {
                        in_brackets = true;
                    } else if piece.contains(']') {
                        in_brackets = false;
                    } else if piece == "with" {
                        after_with = true;
                    } else if piece == "|" {
                        has_pipe = true;
                        after_with = false;
                    } else if after_with && piece != ":" {
                        let clean = piece.trim_end_matches(':');
                        if !clean.is_empty() {
                            if pending_opt.is_none() {
                                pending_opt = Some(SlotOrLit::Lit(clean.to_owned()));
                            } else if let Some(k) = pending_opt.take() {
                                with_opts.push((k, SlotOrLit::Lit(clean.to_owned())));
                            }
                        }
                    } else if has_pipe && pipe_next.is_none() {
                        pipe_next = Some(SlotOrLit::Lit(piece.to_owned()));
                    }
                }
            }
            PatTokenKind::MetaSlot(id) => {
                if in_backtick {
                    cmd_slot = Some(*id);
                } else if in_brackets {
                    args_slot = Some(*id);
                } else if has_pipe {
                    pipe_next = Some(SlotOrLit::Slot(*id));
                } else if after_with {
                    if pending_opt.is_none() {
                        pending_opt = Some(SlotOrLit::Slot(*id));
                    } else if let Some(k) = pending_opt.take() {
                        with_opts.push((k, SlotOrLit::Slot(*id)));
                    }
                }
            }
        }
    }
    Some(ShellPipePattern {
        cmd_slot,
        cmd_literal,
        args_slot,
        with_opts,
        has_pipe,
        pipe_next,
    })
}

pub(super) fn starts_with_decl_kw(s: &str) -> bool {
    [
        "struct ",
        "type ",
        "interface ",
        "law ",
        "proof ",
        "import ",
        "local ",
    ]
    .iter()
    .any(|kw| s.starts_with(kw))
}

pub(super) fn starts_with_stmt_kw(s: &str) -> bool {
    ["initial ", "while ", "until ", "break", "return", "emit "]
        .iter()
        .any(|kw| s.starts_with(kw))
}

pub(super) fn has_top_level_space_after_annot(s: &str) -> bool {
    let mut depth = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ' ' | '\t' | '\n' if depth == 0 && i > 0 => return true,
            _ => {}
        }
    }
    false
}

pub(super) fn has_top_level_char(s: &str, target: char) -> bool {
    count_top_level_char(s, target) > 0
}

pub(super) fn count_top_level_semicolons(s: &str) -> usize {
    count_top_level_char(s, ';')
}

fn count_top_level_char(s: &str, target: char) -> usize {
    let mut depth = 0usize;
    let mut count = 0usize;
    for ch in s.chars() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            c if c == target && depth == 0 => count += 1,
            _ => {}
        }
    }
    count
}

pub(super) fn has_trailing_after_semi(s: &str) -> bool {
    let mut depth = 0usize;
    let mut last_semi = None;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ';' if depth == 0 => last_semi = Some(i),
            _ => {}
        }
    }
    last_semi.is_some_and(|i| !s[i + 1..].trim().is_empty())
}

pub(super) fn has_top_level_assign(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    for i in 0..bytes.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b'=' if depth == 0 => {
                let prev = i
                    .checked_sub(1)
                    .and_then(|j| bytes.get(j))
                    .copied()
                    .unwrap_or(0);
                let next = bytes.get(i + 1).copied().unwrap_or(0);
                if !matches!(prev, b'=' | b'!' | b'<' | b'>' | b'.') && !matches!(next, b'=' | b'>')
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Rewrites lexed `PatToken` stream into syntactically valid Zed source using
/// synthetic identifiers (`__zpat_s_<id>__`) and context-aware wrappers.
pub(super) fn rewrite_tokens_to_zed(lexed: &LexedPattern) -> String {
    let mut out = String::new();
    let mut brace_stack: Vec<BraceCtx> = Vec::new();
    let mut prev_kw = String::new();
    let tokens = &lexed.tokens;
    for (idx, tok) in tokens.iter().enumerate() {
        match &tok.kind {
            PatTokenKind::Raw(s) => {
                update_brace_ctx(s, &mut brace_stack, &mut prev_kw);
                out.push_str(s);
            }
            PatTokenKind::MetaSlot(id) => {
                let spec = &lexed.slots[*id as usize];
                let next_raw = next_raw_trimmed_from_slice(tokens, idx);
                let in_arm = matches!(brace_stack.last(), Some(BraceCtx::MatchOrElse));
                let in_rec = matches!(brace_stack.last(), Some(BraceCtx::Record));
                if spec
                    .kind
                    .is_some_and(|k| k.is_infix_op() || k.is_unary_op())
                {
                    out.push_str(" ~");
                    out.push_str(&spec.synthetic_ident);
                    out.push_str("~ ");
                } else if spec.kind == Some(SlotKind::Atom) {
                    if !out.ends_with('#') {
                        out.push('#');
                    }
                    out.push_str(&spec.synthetic_ident);
                } else if (spec.quant.variadic || spec.quant.optional)
                    && in_arm
                    && !next_raw.starts_with("->")
                {
                    out.push_str(&spec.synthetic_ident);
                    out.push_str(" -> 0");
                } else if (spec.quant.variadic || spec.quant.optional)
                    && in_rec
                    && !next_raw.starts_with(':')
                {
                    out.push_str(&spec.synthetic_ident);
                    out.push_str(": 0");
                } else {
                    out.push_str(&spec.synthetic_ident);
                }
            }
        }
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BraceCtx {
    MatchOrElse,
    Record,
    Block,
}

fn update_brace_ctx(raw: &str, stack: &mut Vec<BraceCtx>, prev_kw: &mut String) {
    let mut word = String::new();
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            word.push(ch);
            continue;
        }
        if !word.is_empty() {
            prev_kw.clone_from(&word);
            word.clear();
        }
        match ch {
            '{' => {
                let ctx = if prev_kw == "match" || prev_kw == "else" {
                    BraceCtx::MatchOrElse
                } else if prev_kw == "with" {
                    BraceCtx::Record
                } else {
                    BraceCtx::Block
                };
                stack.push(ctx);
            }
            '}' => {
                stack.pop();
            }
            _ => {}
        }
    }
    if !word.is_empty() {
        prev_kw.clone_from(&word);
    }
}

fn next_raw_trimmed_from_slice(tokens: &[super::pattern_lex::PatToken], idx: usize) -> &str {
    for t in tokens.iter().skip(idx + 1) {
        if let PatTokenKind::Raw(s) = &t.kind {
            let tr = s.trim_start();
            if !tr.is_empty() {
                return tr;
            }
        }
    }
    ""
}
