//! Signature `where` predicate checks, receiver/return filters, and `CaptureRecord` builder.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_types::{TypeArena, TypeId, TypeNode, is_disjoint, is_equiv, is_subtype};

use super::SigTypeMode;
use super::sig_match::CompiledSigPattern;
use super::sig_match::SigReturnArm;
use super::type_lower::lower_type_str;
use super::{AstMatchEntry, LineIndex, WherePred};

pub(super) fn check_sig_where(
    arena: &TypeArena,
    clauses: &[WherePred],
    slot_tys: &BTreeMap<String, TypeId>,
) -> bool {
    for pred in clauses {
        let (a, b) = pred.symbols();
        let (Some(&ta), Some(&tb)) = (slot_tys.get(a), slot_tys.get(b)) else {
            continue;
        };
        let ok = match pred {
            WherePred::SameType(..) => is_equiv(arena, ta, tb).unwrap_or(false),
            WherePred::NotSameType(..) => !is_equiv(arena, ta, tb).unwrap_or(true),
            WherePred::Subtype(..) => is_subtype(arena, ta, tb).unwrap_or(false),
            WherePred::DisjointType(..) => is_disjoint(arena, ta, tb).unwrap_or(false),
            WherePred::OverlapsType(..) => !is_disjoint(arena, ta, tb).unwrap_or(true),
            _ => true,
        };
        if !ok {
            return false;
        }
    }
    true
}

pub(super) fn matches_receiver_type(
    ast: &AstArena,
    did: DeclId,
    interner: &Interner,
    arena: &TypeArena,
    cand_ty: TypeId,
    recv_ty: TypeId,
) -> bool {
    if let Some(Decl::Method { receiver, .. }) = super::sig_match::unwrap_annot_decl(ast, did) {
        let rname = interner.resolve_or_empty(*receiver);
        if arena.format_type(recv_ty, interner) == rname {
            return true;
        }
    }
    if let Some(TypeNode::Fn { params, .. }) = arena.get(cand_ty)
        && let Some(&first) = params.first()
    {
        return is_subtype(arena, first, recv_ty).unwrap_or(false);
    }
    false
}

pub(super) fn matches_return_overlaps(
    arena: &TypeArena,
    cand_ty: TypeId,
    overlap_ty: TypeId,
) -> bool {
    let ret = match arena.get(cand_ty) {
        Some(TypeNode::Fn { ret, .. }) => *ret,
        _ => cand_ty,
    };
    !is_disjoint(arena, ret, overlap_ty).unwrap_or(true)
}

#[expect(
    clippy::too_many_arguments,
    reason = "constructs complete CaptureRecord map for signature hit"
)]
pub(super) fn build_sig_entry(
    idx: &LineIndex,
    source: &str,
    file: &str,
    uri: &str,
    file_hash: &str,
    sp: zed_span::Span,
    decl_name: &str,
    decl_kind: &str,
    is_inferred: bool,
    cand_ty: TypeId,
    arena: &TypeArena,
    interner: &Interner,
    sig: Option<&CompiledSigPattern>,
    slot_tys: &BTreeMap<String, TypeId>,
    variadic_counts: &BTreeMap<String, usize>,
) -> AstMatchEntry {
    let mut root = idx.capture_record(
        source,
        file,
        uri,
        sp.start.as_usize(),
        sp.end.as_usize(),
        decl_kind,
    );
    root.enclosing_symbol = Some(decl_name.to_owned());
    root.file_hash = Some(file_hash.to_owned());
    root.inferred_type = Some(arena.format_type(cand_ty, interner));
    root.inferred = Some(is_inferred);
    let mut entries = vec![("$match".to_owned(), root)];
    if let Some(pat) = sig {
        for name in &pat.named_order {
            let mut rec = idx.capture_record(
                source,
                file,
                uri,
                sp.start.as_usize(),
                sp.start.as_usize(),
                "Type",
            );
            if let Some(&ty) = slot_tys.get(name) {
                rec.inferred_type = Some(arena.format_type(ty, interner));
                rec.inferred = Some(is_inferred);
            }
            if let Some(&cnt) = variadic_counts.get(name) {
                rec.matched_count = Some(cnt);
                rec.elements = Some(Vec::new());
            }
            entries.push((format!("${name}"), rec));
        }
    }
    AstMatchEntry { entries }
}

pub(super) fn non_never_subtype(arena: &TypeArena, sub: TypeId, sup: TypeId) -> bool {
    if matches!(arena.get(sub), Some(TypeNode::Never))
        && !matches!(arena.get(sup), Some(TypeNode::Never))
    {
        return false;
    }
    is_subtype(arena, sub, sup).unwrap_or(false)
}

pub(super) fn match_sig_return_arms(
    arms: &[SigReturnArm],
    c_ret: TypeId,
    mode: SigTypeMode,
    arena: &mut TypeArena,
    interner: &mut Interner,
    slot_tys: &mut BTreeMap<String, TypeId>,
) -> bool {
    let mut cand_members = Vec::new();
    flatten_union_members(arena, c_ret, &mut cand_members);
    let mut used = vec![false; cand_members.len()];

    // Match concrete arms first (e.g. `#outOfBounds`).
    for arm in arms {
        if let SigReturnArm::Concrete(raw) = arm {
            let Ok(spec) = lower_type_str(raw, arena, interner) else {
                return false;
            };
            if let Some(pos) = cand_members.iter().enumerate().position(|(i, &cm)| {
                !used[i]
                    && match mode {
                        SigTypeMode::UnionContains => !is_disjoint(arena, cm, spec).unwrap_or(true),
                        _ => non_never_subtype(arena, cm, spec),
                    }
            }) {
                used[pos] = true;
            } else if arms.len() == 1 {
                return match mode {
                    SigTypeMode::UnionContains => !is_disjoint(arena, c_ret, spec).unwrap_or(true),
                    _ => non_never_subtype(arena, c_ret, spec),
                };
            } else {
                return false;
            }
        }
    }
    // Match slot arms (e.g. `${ok:type}`, `${err:atom}`).
    let slot_arms: Vec<_> = arms
        .iter()
        .filter_map(|a| match a {
            SigReturnArm::Slot {
                name,
                anonymous,
                atom_only,
            } => Some((name, *anonymous, *atom_only)),
            SigReturnArm::Concrete(_) => None,
        })
        .collect();
    if slot_arms.is_empty() {
        return mode == SigTypeMode::UnionContains || used.iter().all(|&u| u);
    }
    let mut remaining: Vec<TypeId> = cand_members
        .iter()
        .enumerate()
        .filter(|(i, _)| !used[*i])
        .map(|(_, &t)| t)
        .collect();
    for (idx_s, (name, anon, atom_only)) in slot_arms.iter().enumerate() {
        if remaining.is_empty() {
            return false;
        }
        if *atom_only {
            let Some(pos) = remaining.iter().position(|&t| {
                matches!(
                    arena.get(t),
                    Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. })
                )
            }) else {
                return false;
            };
            let t = remaining.remove(pos);
            if !*anon {
                slot_tys.insert((*name).clone(), t);
            }
        } else if idx_s + 1 == slot_arms.len() {
            let rem_ty = if remaining.len() == 1 {
                remaining[0]
            } else {
                arena.union(remaining.iter().copied())
            };
            remaining.clear();
            if !*anon {
                slot_tys.insert((*name).clone(), rem_ty);
            }
        } else {
            let t = remaining.remove(0);
            if !*anon {
                slot_tys.insert((*name).clone(), t);
            }
        }
    }
    true
}

fn flatten_union_members(arena: &TypeArena, ty: TypeId, out: &mut Vec<TypeId>) {
    match arena.get(ty).cloned() {
        Some(TypeNode::Union(parts)) => {
            for p in parts {
                flatten_union_members(arena, p, out);
            }
        }
        _ => out.push(ty),
    }
}
