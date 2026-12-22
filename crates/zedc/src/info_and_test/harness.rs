//! Materialize executable test expressions as named zero-argument functions.
#![forbid(unsafe_code)]
use crate::repl::native;
use anyhow::{Context, Result};
use std::{fmt::Write, path::Path};
use zed_driver::{CompiledUnit, SyntaxMode};
use zed_syntax::ast::{Decl, Expr};

struct Planned {
    pub label: String,
    pub actual: String,
    pub expected: String,
}

pub(crate) struct Case {
    pub label: String,
    pub names: [zed_intern::SymId; 2],
}

pub(crate) enum CoverCase {
    BoolFn {
        label: String,
        sym: zed_intern::SymId,
    },
    Pair {
        label: String,
        actual: zed_intern::SymId,
        expected: zed_intern::SymId,
    },
}

pub(crate) struct CoverSuite {
    pub unit: CompiledUnit,
    pub rows: Vec<CoverCase>,
    pub source_len: usize,
    pub linked_source: String,
    pub span_map: Option<zed_driver::LinkedSpanMap>,
    pub orig_sources: zed_span::SourceMap,
}

pub(crate) type Origins = (
    zed_span::SourceMap,
    zed_hash::FastHashMap<zed_span::Span, zed_span::Span>,
    Vec<(zed_span::Span, zed_span::Span)>,
);

pub(crate) struct Suite {
    pub unit: CompiledUnit,
    pub rows: Vec<Case>,
    pub source_len: usize,
    pub origins: Option<Origins>,
}

pub(crate) fn open(path: &Path, mode: SyntaxMode, map_locations: bool) -> Result<Suite> {
    let ws = zed_driver::compile_workspace_file(
        path,
        zed_driver::PackageConfig {
            syntax_mode: mode,
            ..Default::default()
        },
    )?;
    ws.require_compiled()?;
    let label = path.display().to_string();
    let (source, base) = ws
        .linked_source
        .zip(ws.compiled)
        .context("incomplete checked workspace")?;
    let (base, origins) = if map_locations && ws.workspace.is_some() {
        let linked = native::check(&label, &source, mode)?;
        let (raw, mapped) = linked
            .elaborated()
            .zip(base.elaborated())
            .context("missing linked or original ZIR")?;
        let (raw, mapped) = (&raw.module, &mapped.module);
        let nodes = raw
            .node_spans
            .iter()
            .copied()
            .zip(mapped.node_spans.iter().copied());
        let mut func_ranges: Vec<(zed_span::Span, zed_span::Span)> = raw
            .funcs
            .as_slice()
            .iter()
            .zip(mapped.funcs.as_slice())
            .map(|(a, b)| (a.span, b.span))
            .collect();
        let origins = nodes.chain(func_ranges.iter().copied()).collect();
        func_ranges.sort_by_key(|(raw_s, _)| (raw_s.start, raw_s.end));
        (linked, Some((base.sources, origins, func_ranges)))
    } else {
        (base, None)
    };
    let (unit, rows) = build(&label, &source, mode, base)?;
    Ok(Suite {
        unit,
        rows,
        source_len: source.len(),
        origins,
    })
}

/// Fast single-compile workspace cover loader (kernel-only lowering when no AD
/// sites exist, direct `LinkedSpanMap` attribution, and zero re-compile when the
/// file uses zero-arg `test_*()` functions or `main()`).
pub(crate) fn open_for_cover(path: &Path, mode: SyntaxMode) -> Result<CoverSuite> {
    let (ws, span_map) = zed_driver::compile_workspace_for_cover(
        path,
        zed_driver::PackageConfig {
            syntax_mode: mode,
            middle_end: zed_driver::MiddleEndLevel::Off,
            ..Default::default()
        },
    )?;
    ws.require_compiled()?;
    let label = path.display().to_string();
    let (source, base) = ws
        .linked_source
        .zip(ws.compiled)
        .context("incomplete checked workspace")?;
    let source_len = source.len();
    let orig_sources = base.sources.clone();
    let (direct_bools, has_inline_rows) = collect_direct_bool_tests(&base, source_len);
    if !has_inline_rows {
        return Ok(CoverSuite {
            unit: base,
            rows: direct_bools,
            source_len,
            linked_source: source,
            span_map,
            orig_sources,
        });
    }
    let (text, cases) = plan(&base, &source, mode);
    let unit = native::check_kernel_cover(&label, &text, mode)?;
    let mut rows = Vec::with_capacity(cases.len());
    for c in cases {
        let (actual, expected) = unit
            .interner
            .get(&c.actual)
            .zip(unit.interner.get(&c.expected))
            .context("compiled harness is missing a test symbol")?;
        rows.push(CoverCase::Pair {
            label: c.label,
            actual,
            expected,
        });
    }
    Ok(CoverSuite {
        unit,
        rows,
        source_len,
        linked_source: source,
        span_map,
        orig_sources,
    })
}

fn collect_direct_bool_tests(base: &CompiledUnit, source_len: usize) -> (Vec<CoverCase>, bool) {
    let parsed = &base.staged.parsed;
    let ast = &parsed.arena;
    let mut direct = Vec::new();
    let mut has_inline = false;
    for &id in &parsed.top_decls {
        if ast
            .decl_span(id)
            .is_none_or(|s| s.start.as_usize() >= source_len)
        {
            continue;
        }
        let decl = ast.decl(crate::doc_commands::unwrap_annotated_id(ast, id));
        match decl {
            Some(Decl::Function {
                name,
                params,
                tests,
                ..
            }) => {
                let s = base.interner.resolve_or_empty(*name);
                if s.starts_with("__zed_u") {
                    continue;
                }
                if !tests.is_empty() {
                    has_inline = true;
                } else if params.is_empty() && s.starts_with("test_") {
                    direct.push(CoverCase::BoolFn {
                        label: s.to_owned(),
                        sym: *name,
                    });
                }
            }
            Some(Decl::Method { name, tests, .. })
                if !base.interner.resolve_or_empty(*name).starts_with("__zed_u")
                    && !tests.is_empty() =>
            {
                has_inline = true;
            }
            _ => {}
        }
    }
    (direct, has_inline)
}

pub(super) fn build(
    label: &str,
    source: &str,
    mode: SyntaxMode,
    base: CompiledUnit,
) -> Result<(CompiledUnit, Vec<Case>)> {
    let (text, cases) = plan(&base, source, mode);
    if cases.is_empty() {
        return Ok((base, Vec::new()));
    }
    let unit = native::check(label, &text, mode)?;
    let mut rows = Vec::with_capacity(cases.len());
    for c in cases {
        let (left, right) = unit
            .interner
            .get(&c.actual)
            .zip(unit.interner.get(&c.expected))
            .context("compiled harness is missing a test symbol")?;
        rows.push(Case {
            label: c.label,
            names: [left, right],
        });
    }
    Ok((unit, rows))
}

fn plan(base: &CompiledUnit, source: &str, mode: SyntaxMode) -> (String, Vec<Planned>) {
    let mut text = source.to_owned();
    let mut cases = Vec::new();
    let parsed = &base.staged.parsed;
    let ast = &parsed.arena;
    let fmt = |e| zed_syntax::format_expr_with_mode(ast, &base.interner, e, mode);
    let mut serial = 0;
    for &id in &parsed.top_decls {
        if ast
            .decl_span(id)
            .is_none_or(|s| s.start.as_usize() >= source.len())
        {
            continue;
        }
        let decl = ast.decl(crate::doc_commands::unwrap_annotated_id(ast, id));
        let (name, receiver, arity, tests) = match decl {
            Some(Decl::Function {
                name,
                params,
                tests,
                ..
            }) => (*name, None, params.len(), tests),
            Some(Decl::Method {
                receiver,
                name,
                params,
                tests,
                ..
            }) => (*name, Some(*receiver), params.len() + 1, tests),
            _ => continue,
        };
        let name = base.interner.resolve_or_empty(name);
        if name.starts_with("__zed_u") {
            continue;
        }
        if receiver.is_none() && arity == 0 && tests.is_empty() && name.starts_with("test_") {
            append(
                base,
                &mut text,
                &mut cases,
                &mut serial,
                name.into(),
                format!("{name}()"),
                "true".into(),
            );
        }
        for (i, row) in tests.iter().enumerate() {
            let mut args = match ast.expr(row.input) {
                Some(Expr::Tuple(items)) if arity > 1 && items.len() == arity => {
                    items.iter().copied().map(fmt).collect()
                }
                _ if arity == 0 => Vec::new(),
                _ => vec![fmt(row.input)],
            };
            let (prefix, call) = if let Some(receiver) = receiver {
                let recv = args.remove(0);
                (
                    format!("{}.", base.interner.resolve_or_empty(receiver)),
                    format!("({recv}).{name}({})", args.join(", ")),
                )
            } else {
                (String::new(), format!("{name}({})", args.join(", ")))
            };
            append(
                base,
                &mut text,
                &mut cases,
                &mut serial,
                format!("{prefix}{name}[{i}]"),
                call,
                fmt(row.expected),
            );
        }
    }
    (text, cases)
}

fn append(
    base: &CompiledUnit,
    text: &mut String,
    cases: &mut Vec<Planned>,
    serial: &mut usize,
    label: String,
    call: String,
    expect: String,
) {
    loop {
        let actual = format!("__zed_test_actual_{serial}");
        let expected = format!("__zed_test_expect_{serial}");
        *serial += 1;
        if base.interner.get(&actual).is_some() || base.interner.get(&expected).is_some() {
            continue;
        }
        let _ = writeln!(text, "\n{actual}() = {call};\n{expected}() = {expect};");
        cases.push(Planned {
            label,
            actual,
            expected,
        });
        break;
    }
}
