//! Execute instrumented kernel terms with isolated, committed coverage events.
#![forbid(unsafe_code)]
use super::{
    CoverArgs,
    probes::{Site, instrument, instrument_with_source},
};
use crate::info_and_test::harness;
use anyhow::{Context, Result, bail};
use serde_json::json;
use std::path::Path;
use std::{collections::BTreeMap, fmt::Write};
use zed_kernel::{MemoryPorts, Value};

const DEFAULT_COVER_FUEL: u64 = 100_000_000;

fn cover_eval_config() -> zed_kernel::EvalConfig {
    let fuel = match std::env::var("ZED_COVER_FUEL")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
    {
        Some(0) => None,
        Some(n) => Some(n),
        None => Some(DEFAULT_COVER_FUEL),
    };
    zed_kernel::EvalConfig {
        fuel,
        ..zed_kernel::EvalConfig::default()
    }
}

/// Measured coverage sites from one test file plus whether the unit fell back to
/// ZIR-AD kernel lowering (`!module.ad_sites.is_empty()`).
pub(super) struct MeasuredFile {
    pub(super) sites: Vec<Site>,
    pub(super) is_zir_lowered: bool,
}

pub(super) fn measure_file(
    file: &Path,
    mode: zed_driver::SyntaxMode,
    check_assertions: bool,
) -> Result<MeasuredFile> {
    let label = file.display().to_string();
    let harness::CoverSuite {
        mut unit,
        rows,
        source_len,
        linked_source,
        span_map,
        orig_sources,
    } = harness::open_for_cover(file, mode)?;
    let is_zir_lowered = unit
        .elaborated()
        .is_some_and(|e| !e.module.ad_sites.is_empty());
    let port = unit.interner.intern("<coverage>");
    let (arena, mut sites) = if span_map.is_some() {
        let mut linked_sm = zed_span::SourceMap::new();
        let fid = linked_sm
            .add_file_raw(&label, &linked_source)
            .map_err(|e| anyhow::anyhow!("failed to index linked source: {e}"))?;
        let sf = linked_sm.get(fid).context("missing linked source file")?;
        instrument_with_source(&unit, sf, source_len, port)?
    } else {
        instrument(&unit, source_len, port)?
    };
    if let Some(smap) = &span_map {
        remap_via_span_map(&mut sites, &orig_sources, smap, &label);
    }
    let arity = cover_main_arity(&unit);
    let mut interner = unit.interner;
    let mut kernel = unit
        .staged
        .elaborated
        .context("missing kernel oracle")?
        .kernel;
    // Drop linked source, span map, orig_sources, parsed/resolved/typed ASTs, and ZIR
    // module BEFORE evaluating tests so peak per-worker RSS stays minimal.
    drop(linked_source);
    drop(span_map);
    drop(orig_sources);
    drop(unit.staged.parsed);
    drop(unit.staged.resolved);
    drop(unit.staged.typed);
    drop(unit.sources);
    kernel.arena = arena;
    let cfg = cover_eval_config();
    let mut ports = MemoryPorts::new();
    ports.add_counter_log(port, sites.len());
    zed_check::elab::KernelOracle::register_stdio_outputs(&mut ports, &mut interner);
    if !rows.is_empty() {
        for row in &rows {
            match row {
                harness::CoverCase::BoolFn { label, sym } => {
                    let actual = kernel.eval_call_with_ports_config(
                        *sym,
                        &[],
                        &mut ports,
                        &mut interner,
                        cfg,
                    )?;
                    if check_assertions && actual != Value::Bool(true) {
                        bail!("test `{label}` failed: expected `true`, got `{actual:?}`");
                    }
                }
                harness::CoverCase::Pair {
                    label,
                    actual,
                    expected,
                } => {
                    let a = kernel.eval_call_with_ports_config(
                        *actual,
                        &[],
                        &mut ports,
                        &mut interner,
                        cfg,
                    )?;
                    let e = kernel.eval_call_with_ports_config(
                        *expected,
                        &[],
                        &mut ports,
                        &mut interner,
                        cfg,
                    )?;
                    if check_assertions && a != e {
                        bail!("test `{label}` failed: actual != expected");
                    }
                }
            }
        }
    } else if arity.is_some()
        && let Some(name) = interner.get("main")
    {
        let args = if arity == Some(1) {
            vec![zed_driver::build_kernel_main_args(&mut interner, &[&label])]
        } else {
            vec![]
        };
        kernel.eval_call_with_ports_config(name, &args, &mut ports, &mut interner, cfg)?;
    }
    for (site, &hits) in sites.iter_mut().zip(ports.counter_hits(port)) {
        site.hits += hits;
    }
    Ok(MeasuredFile {
        sites,
        is_zir_lowered,
    })
}

fn cover_main_arity(unit: &zed_driver::CompiledUnit) -> Option<usize> {
    let parsed = &unit.staged.parsed;
    let ast = &parsed.arena;
    for &id in &parsed.top_decls {
        if let Some(zed_syntax::ast::Decl::Function { name, params, .. }) =
            ast.decl(crate::doc_commands::unwrap_annotated_id(ast, id))
            && unit.interner.resolve_or_empty(*name) == "main"
        {
            return Some(params.len());
        }
    }
    zed_driver::entry_arity(unit, false)
}

fn remap_via_span_map(
    sites: &mut [Site],
    sources: &zed_span::SourceMap,
    span_map: &zed_driver::LinkedSpanMap,
    label: &str,
) {
    for site in sites {
        let linked = zed_span::Span::new(
            zed_span::FileId(0),
            zed_span::BytePos(site.start_byte),
            zed_span::BytePos(site.end_byte),
        );
        if let Some(span) = span_map.remap_linked_span(linked)
            && let Some(file) = sources.get(span.file)
        {
            site.file = file.name().to_owned();
            site.start_byte = span.start.0;
            site.end_byte = span.end.0;
            site.line = file.line_col(span.start).line;
            site.end_line = file.line_col(span.end).line;
        } else {
            site.file = format!("<linked {label}>");
        }
    }
}

pub(super) fn run(args: CoverArgs) -> Result<String> {
    let mode = crate::syntax_mode_flag(args.dot_assign);
    let label = args.file.display().to_string();
    let harness::CoverSuite {
        mut unit,
        rows,
        source_len,
        linked_source,
        span_map,
        orig_sources,
    } = harness::open_for_cover(&args.file, mode)?;
    let port = unit.interner.intern("<coverage>");
    let (arena, mut sites) = if span_map.is_some() {
        let mut linked_sm = zed_span::SourceMap::new();
        let fid = linked_sm
            .add_file_raw(&label, &linked_source)
            .map_err(|e| anyhow::anyhow!("failed to index linked source: {e}"))?;
        let sf = linked_sm.get(fid).context("missing linked source file")?;
        instrument_with_source(&unit, sf, source_len, port)?
    } else {
        instrument(&unit, source_len, port)?
    };
    if let Some(smap) = &span_map {
        remap_via_span_map(&mut sites, &orig_sources, smap, &label);
    }
    let arity = cover_main_arity(&unit);
    let atoms_owned = failure_exits_from_kernel(&unit, source_len)?;
    let mut interner = unit.interner;
    let mut kernel = unit
        .staged
        .elaborated
        .context("missing kernel oracle")?
        .kernel;
    drop(linked_source);
    drop(span_map);
    drop(orig_sources);
    drop(unit.staged.parsed);
    drop(unit.staged.resolved);
    drop(unit.staged.typed);
    drop(unit.sources);
    kernel.arena = arena;
    let cfg = cover_eval_config();
    let mut ports = MemoryPorts::new();
    ports.add_counter_log(port, sites.len());
    zed_check::elab::KernelOracle::register_stdio_outputs(&mut ports, &mut interner);
    if !rows.is_empty() {
        for row in &rows {
            match row {
                harness::CoverCase::BoolFn { sym, .. } => {
                    kernel.eval_call_with_ports_config(
                        *sym,
                        &[],
                        &mut ports,
                        &mut interner,
                        cfg,
                    )?;
                }
                harness::CoverCase::Pair {
                    actual, expected, ..
                } => {
                    kernel.eval_call_with_ports_config(
                        *actual,
                        &[],
                        &mut ports,
                        &mut interner,
                        cfg,
                    )?;
                    kernel.eval_call_with_ports_config(
                        *expected,
                        &[],
                        &mut ports,
                        &mut interner,
                        cfg,
                    )?;
                }
            }
        }
    } else if arity.is_some()
        && let Some(name) = interner.get("main")
    {
        let args = if arity == Some(1) {
            vec![zed_driver::build_kernel_main_args(&mut interner, &[&label])]
        } else {
            vec![]
        };
        kernel.eval_call_with_ports_config(name, &args, &mut ports, &mut interner, cfg)?;
    }
    for (site, &hits) in sites.iter_mut().zip(ports.counter_hits(port)) {
        site.hits += hits;
    }
    let atoms: Vec<(&str, &str)> = atoms_owned
        .iter()
        .map(|(f, a)| (f.as_str(), a.as_str()))
        .collect();
    render(&label, &sites, &atoms, 0, args.json)
}

fn failure_exits_from_kernel(
    unit: &zed_driver::CompiledUnit,
    source_len: usize,
) -> Result<Vec<(String, String)>> {
    let kernel = &unit.elaborated().context("missing kernel oracle")?.kernel;
    let owners = super::probes::Owners::of(unit, source_len);
    let mut atoms = Vec::new();
    for i in 0..kernel.arena.len() {
        let id = zed_kernel::TermId(i as u32);
        let Some(term) = kernel.arena.get(id) else {
            continue;
        };
        let atom = match term {
            zed_kernel::Term::Lit(Value::Atom { name, .. })
            | zed_kernel::Term::Atom { name, .. } => Some(*name),
            _ => None,
        };
        if let Some(a) = atom
            && let Some(span) = kernel.arena.span(id)
            && let Some((_, owner)) = owners.at(span)
        {
            atoms.push((owner.clone(), unit.interner.resolve_or_empty(a).to_owned()));
        }
    }
    Ok(atoms)
}

fn percent(taken: usize, total: usize) -> f64 {
    if total == 0 {
        100.0
    } else {
        100.0 * taken as f64 / total as f64
    }
}

fn render(
    label: &str,
    sites: &[Site],
    atoms: &[(&str, &str)],
    unreachable: usize,
    json_mode: bool,
) -> Result<String> {
    let mut counts = BTreeMap::new();
    let mut branches = 0;
    let mut reached = 0;
    let mut entries = 0;
    let mut called = 0;
    for s in sites {
        let counts = counts.entry(&s.func).or_insert((0, 0, 0));
        if s.kind == "function" {
            counts.0 += s.hits;
            entries += 1;
            called += usize::from(s.hits > 0);
        } else {
            branches += 1;
            counts.2 += 1;
            if s.hits > 0 {
                reached += 1;
                counts.1 += 1;
            }
        }
    }
    let branch_percent = percent(reached, branches);
    let functions = counts.into_iter().map(|(name, (hits, covered, total))| {
        json!({"name": name, "hits": hits, "branches": total, "branch_percent": percent(covered, total)})
    }).collect::<Vec<_>>();
    if json_mode {
        let sites = sites
            .iter()
            .map(|s| {
                let mut record = json!(s);
                record["status"] = json!(if s.hits > 0 { "reached" } else { "uncovered" });
                record["coverage_percent"] = json!(100 * usize::from(s.hits > 0));
                record["detail"] = json!(format!("lines {}-{}", s.line, s.end_line));
                record
            })
            .collect::<Vec<_>>();
        let failures = atoms
            .iter()
            .map(|(func, atom)| json!({"func":func, "atom":atom}))
            .collect::<Vec<_>>();
        return Ok(json!({"schema":"zedc.cover.v1","file":label,"reached":reached,"unreachable":unreachable,
            "uncovered":branches-reached,"branch_percent":branch_percent,"function_percent":percent(called,entries),
            "functions":functions,"sites":sites,"failure_exits":failures}).to_string());
    }
    let mut out = format!(
        "cover {label}: branches {reached}/{branches} ({branch_percent:.2}%), functions {called}/{entries} ({:.2}%)",
        percent(called, entries)
    );
    for f in functions {
        let _ = write!(
            out,
            "\n  {}: branch coverage {}%",
            f["name"], f["branch_percent"]
        );
    }
    for s in sites {
        let _ = write!(
            out,
            "\n  {} {}[{}] lines {}-{}: {} hits",
            s.func, s.kind, s.arm, s.line, s.end_line, s.hits
        );
    }
    for (func, atom) in atoms {
        let _ = write!(out, "\n  [failure-exit] {func} -> #{atom}");
    }
    Ok(out)
}
