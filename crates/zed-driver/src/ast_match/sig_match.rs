//! Phase 2 type-signature matching and typed slot constraint evaluation (Ch. VI.6 §6.5).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_check::TypedUnit;
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, is_disjoint, is_equiv};

use crate::agent_json::hash_source_hex;
use crate::pipeline::CompiledUnit;

use super::pattern_lex::lex_pattern;
use super::sig_match_util::{
    build_sig_entry, check_sig_where, match_sig_return_arms, matches_receiver_type,
    matches_return_overlaps, non_never_subtype,
};
use super::type_lower::{
    SigParamPat, is_local_decl, lower_type_str, parse_sig_params, split_top_level,
    split_top_level_arrow,
};
use super::{
    AstMatchEntry, AstMatchRequest, LineIndex, PatError, SigTypeMode, SlotConstraint,
    TypeMatchMode, WherePred,
};

/// Borrowed type-checking and name-resolution environment for Phase 2.
pub(crate) struct TypeCheckEnv<'a> {
    pub(crate) typed: &'a TypedUnit,
    pub(crate) resolved: &'a ResolvedUnit,
    pub(crate) interner: &'a Interner,
}

/// Compiled type-signature pattern supporting variadic params and union arms.
#[derive(Clone, Debug)]
pub struct CompiledSigPattern {
    /// Raw signature string.
    pub raw: String,
    /// Parameter pattern list (`None` for non-callable type signatures).
    pub params: Option<Vec<SigParamPat>>,
    /// Return (or item) type pattern arms split on top-level `|`.
    pub ret_arms: Vec<SigReturnArm>,
    /// Named symbols in declaration order.
    pub named_order: Vec<String>,
}

/// One union arm in a signature return type (`${ok:type}`, `${err:atom}`, `#outOfBounds`, `int`).
#[derive(Clone, Debug)]
pub enum SigReturnArm {
    /// Concrete type string (e.g. `#outOfBounds`, `int`).
    Concrete(String),
    /// Named or anonymous type slot (e.g. `${ok:type}`, `${err:atom}`).
    Slot {
        /// Slot name (without `$`).
        name: String,
        /// Anonymous flag.
        anonymous: bool,
        /// True if constrained to `:atom`.
        atom_only: bool,
    },
}

/// Compiles a Ch. VI.6 §6.5 type-signature pattern string.
pub fn compile_sig_pattern(
    sig: &str,
    constraints: &BTreeMap<String, SlotConstraint>,
    where_clauses: &[WherePred],
    extra_sources: &[&str],
) -> Result<CompiledSigPattern, PatError> {
    let trimmed = sig.trim();
    if trimmed.is_empty() {
        return Err(PatError::new(
            "E_PAT_SYNTAX",
            "signature pattern cannot be empty",
        ));
    }
    let where_syms: Vec<(&str, &str)> = where_clauses.iter().map(WherePred::symbols).collect();
    let lexed = lex_pattern(trimmed, constraints, extra_sources, &where_syms)?;
    let named_order: Vec<String> = lexed
        .slots
        .iter()
        .filter(|s| !s.anonymous)
        .map(|s| s.name.clone())
        .collect();
    let (params, ret_str) = if let Some((lhs, rhs)) = split_top_level_arrow(trimmed) {
        let inner = lhs
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
            .unwrap_or(lhs);
        (Some(parse_sig_params(inner, constraints)?), rhs)
    } else {
        (None, trimmed)
    };
    let ret_arms = parse_return_arms(ret_str, constraints)?;
    Ok(CompiledSigPattern {
        raw: trimmed.to_owned(),
        params,
        ret_arms,
        named_order,
    })
}

fn parse_return_arms(
    ret_str: &str,
    _constraints: &BTreeMap<String, SlotConstraint>,
) -> Result<Vec<SigReturnArm>, PatError> {
    let parts = split_top_level(ret_str, b'|');
    let mut arms = Vec::with_capacity(parts.len());
    for part in parts {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        if p.starts_with('$') {
            let lexed = lex_pattern(p, &BTreeMap::new(), &[], &[])?;
            if lexed.tokens.len() == 1
                && let Some(spec) = lexed.slots.first()
            {
                arms.push(SigReturnArm::Slot {
                    name: spec.name.clone(),
                    anonymous: spec.anonymous,
                    atom_only: spec.kind == Some(super::SlotKind::Atom),
                });
                continue;
            }
        }
        arms.push(SigReturnArm::Concrete(p.to_owned()));
    }
    Ok(arms)
}

/// Evaluates `slots["$x"].type` against the inferred type of `expr_id`.
pub(crate) fn check_slot_type_constraint(
    env: &TypeCheckEnv<'_>,
    expr_id: ExprId,
    spec_str: &str,
    mode: TypeMatchMode,
) -> bool {
    let Some(inferred) = env.typed.expr_type(expr_id) else {
        return false;
    };
    let mut arena = env.typed.arena.clone();
    let mut interner = env.interner.clone();
    let Ok(spec_ty) = lower_type_str(spec_str, &mut arena, &mut interner) else {
        return false;
    };
    compare_types(&arena, inferred, spec_ty, mode)
}

/// Compares two `TypeId`s according to [`TypeMatchMode`].
pub(crate) fn compare_types(
    arena: &TypeArena,
    inferred: TypeId,
    spec: TypeId,
    mode: TypeMatchMode,
) -> bool {
    match mode {
        TypeMatchMode::Exact => is_equiv(arena, inferred, spec).unwrap_or(false),
        TypeMatchMode::Subtype | TypeMatchMode::Assignable => {
            non_never_subtype(arena, inferred, spec)
        }
        TypeMatchMode::Supertype => non_never_subtype(arena, spec, inferred),
        TypeMatchMode::Overlaps => !is_disjoint(arena, inferred, spec).unwrap_or(true),
        TypeMatchMode::Disjoint => is_disjoint(arena, inferred, spec).unwrap_or(false),
    }
}

/// Matches all declarations in `unit` against an optional compiled signature + filters.
#[must_use]
pub fn match_signature_in_unit(
    uri: &str,
    file: &str,
    source: &str,
    unit: &CompiledUnit,
    sig: Option<&CompiledSigPattern>,
    req: &AstMatchRequest,
) -> Vec<(DeclId, AstMatchEntry)> {
    let parsed = &unit.staged.parsed;
    let resolved = &unit.staged.resolved;
    let typed = &unit.staged.typed;
    let idx = LineIndex::new(source);
    let file_hash = format!("blake3:{}", hash_source_hex(source));
    let mut work_arena = typed.arena.clone();
    let mut work_int = unit.interner.clone();
    let recv_ty = req
        .receiver_type
        .as_deref()
        .and_then(|s| lower_type_str(s, &mut work_arena, &mut work_int).ok());
    let ret_ov = req
        .return_overlaps
        .as_deref()
        .and_then(|s| lower_type_str(s, &mut work_arena, &mut work_int).ok());

    let mut out = Vec::new();
    for &did in &parsed.top_decls {
        if !decl_matches_filters(&parsed.arena, did, req) {
            continue;
        }
        let Some((decl_name, decl_kind, is_inferred_sig)) =
            decl_sig_meta(&parsed.arena, did, &unit.interner)
        else {
            continue;
        };
        let Some(sp) = parsed.arena.decl_span(did) else {
            continue;
        };
        let Some(def_id) = resolved
            .defs
            .iter_enumerated()
            .find(|(_, d)| d.span == sp)
            .map(|(id, _)| id)
        else {
            continue;
        };
        let Some(cand_ty) = typed.def_type(def_id) else {
            continue;
        };
        let eff = typed.def_effects(def_id);
        if req.pure_only && !eff.is_pure() {
            continue;
        }
        if req.no_writes && eff.writes_external {
            continue;
        }
        if let Some(rt) = recv_ty
            && !matches_receiver_type(&parsed.arena, did, &unit.interner, &work_arena, cand_ty, rt)
        {
            continue;
        }
        if let Some(ov) = ret_ov
            && !matches_return_overlaps(&work_arena, cand_ty, ov)
        {
            continue;
        }
        let mut slot_tys: BTreeMap<String, TypeId> = BTreeMap::new();
        let mut variadic_counts: BTreeMap<String, usize> = BTreeMap::new();
        if let Some(pat) = sig
            && !match_sig_type(
                pat,
                cand_ty,
                req.sig_type_mode,
                &mut work_arena,
                &mut work_int,
                &mut slot_tys,
                &mut variadic_counts,
            )
        {
            continue;
        }
        if !check_sig_where(&work_arena, &req.where_clauses, &slot_tys) {
            continue;
        }
        let entry = build_sig_entry(
            &idx,
            source,
            file,
            uri,
            &file_hash,
            sp,
            &decl_name,
            decl_kind,
            is_inferred_sig,
            cand_ty,
            &work_arena,
            &work_int,
            sig,
            &slot_tys,
            &variadic_counts,
        );
        out.push((did, entry));
    }
    out
}

fn decl_matches_filters(arena: &AstArena, did: DeclId, req: &AstMatchRequest) -> bool {
    if req.exported_only && is_local_decl(arena, did) {
        return false;
    }
    if req.decl_kinds.is_empty() {
        return true;
    }
    let tag = match unwrap_annot_decl(arena, did) {
        Some(Decl::Function { .. }) => "function",
        Some(Decl::Method { .. }) => "method",
        Some(Decl::Signature { .. }) => "signature",
        Some(Decl::TypeAlias { .. }) => "type_alias",
        Some(Decl::Bind { .. }) => "bind",
        _ => "other",
    };
    req.decl_kinds.iter().any(|k| k == tag)
}

pub(super) fn unwrap_annot_decl(arena: &AstArena, mut did: DeclId) -> Option<&Decl> {
    while let Some(Decl::Annotated { decl, .. }) = arena.decl(did) {
        did = *decl;
    }
    arena.decl(did)
}

fn decl_sig_meta(
    arena: &AstArena,
    did: DeclId,
    interner: &Interner,
) -> Option<(String, &'static str, bool)> {
    match unwrap_annot_decl(arena, did)? {
        Decl::Function { name, ret_ty, .. } => Some((
            interner.resolve_or_empty(*name).to_owned(),
            "Decl::Function",
            ret_ty.is_none(),
        )),
        Decl::Method {
            receiver,
            name,
            ret_ty,
            ..
        } => Some((
            format!(
                "{}.{}",
                interner.resolve_or_empty(*receiver),
                interner.resolve_or_empty(*name)
            ),
            "Decl::Method",
            ret_ty.is_none(),
        )),
        Decl::Signature { name, .. } => Some((
            interner.resolve_or_empty(*name).to_owned(),
            "Decl::Signature",
            false,
        )),
        Decl::Bind { .. } => Some(("bind".to_owned(), "Decl::Bind", true)),
        _ => None,
    }
}

fn match_sig_type(
    pat: &CompiledSigPattern,
    cand_ty: TypeId,
    mode: SigTypeMode,
    arena: &mut TypeArena,
    interner: &mut Interner,
    slot_tys: &mut BTreeMap<String, TypeId>,
    variadic_counts: &mut BTreeMap<String, usize>,
) -> bool {
    if let Some(p_pats) = &pat.params {
        let Some(TypeNode::Fn {
            params: c_params,
            ret: c_ret,
        }) = arena.get(cand_ty).cloned()
        else {
            return false;
        };
        if !match_sig_param_dp(
            p_pats,
            &c_params,
            mode,
            arena,
            interner,
            slot_tys,
            variadic_counts,
        ) {
            return false;
        }
        return match_sig_return_arms(&pat.ret_arms, c_ret, mode, arena, interner, slot_tys);
    }
    match_sig_return_arms(&pat.ret_arms, cand_ty, mode, arena, interner, slot_tys)
}

fn match_sig_param_dp(
    p_pats: &[SigParamPat],
    c_params: &[TypeId],
    mode: SigTypeMode,
    arena: &mut TypeArena,
    interner: &mut Interner,
    slot_tys: &mut BTreeMap<String, TypeId>,
    variadic_counts: &mut BTreeMap<String, usize>,
) -> bool {
    fn go(
        p: &[SigParamPat],
        c: &[TypeId],
        mode: SigTypeMode,
        arena: &mut TypeArena,
        interner: &mut Interner,
        slot_tys: &mut BTreeMap<String, TypeId>,
        variadic_counts: &mut BTreeMap<String, usize>,
    ) -> bool {
        let Some((first, rest_p)) = p.split_first() else {
            return c.is_empty();
        };
        match first {
            SigParamPat::Single { slot_name, raw_ty } => {
                let Some((&ct, rest_c)) = c.split_first() else {
                    return false;
                };
                if let Some(name) = slot_name {
                    slot_tys.insert(name.clone(), ct);
                } else if raw_ty != "_" {
                    let Ok(spec) = lower_type_str(raw_ty, arena, interner) else {
                        return false;
                    };
                    let ok = match mode {
                        SigTypeMode::Subtype => non_never_subtype(arena, spec, ct),
                        _ => non_never_subtype(arena, ct, spec),
                    };
                    if !ok {
                        return false;
                    }
                }
                go(
                    rest_p,
                    rest_c,
                    mode,
                    arena,
                    interner,
                    slot_tys,
                    variadic_counts,
                )
            }
            SigParamPat::Variadic {
                name,
                anonymous,
                quant,
            } => {
                let hi = quant.max.map_or(c.len(), |m| m.min(c.len()));
                for take in quant.min..=hi {
                    let saved_s = slot_tys.clone();
                    let saved_v = variadic_counts.clone();
                    if !*anonymous {
                        variadic_counts.insert(name.clone(), take);
                    }
                    if go(
                        rest_p,
                        &c[take..],
                        mode,
                        arena,
                        interner,
                        slot_tys,
                        variadic_counts,
                    ) {
                        return true;
                    }
                    *slot_tys = saved_s;
                    *variadic_counts = saved_v;
                }
                false
            }
        }
    }
    go(
        p_pats,
        c_params,
        mode,
        arena,
        interner,
        slot_tys,
        variadic_counts,
    )
}
