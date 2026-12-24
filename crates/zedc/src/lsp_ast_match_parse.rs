//! JSON parsing helpers for `zed/astSearch` and `lsp_ast_match` slot/where clauses.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_driver::ast_match::{
    AstMatchRequest, DotExposedFilter, IfStyleFilter, PatError, SlotConstraint, SlotKind,
    TypeMatchMode, WherePred,
};
use zed_hash::FastHashMap;

use crate::lsp_json::JsonVal;

pub(crate) fn parse_slots_val(val: &JsonVal) -> Result<BTreeMap<String, SlotConstraint>, PatError> {
    let Some(map) = val.as_obj() else {
        return Err(PatError::new(
            "E_PAT_SYNTAX",
            "`slots` must be a JSON object",
        ));
    };
    let mut out = BTreeMap::new();
    for (k, v) in map {
        let sym = AstMatchRequest::norm_sym_key(k);
        out.insert(sym, parse_one_slot_constraint(v)?);
    }
    Ok(out)
}

fn parse_one_slot_constraint(val: &JsonVal) -> Result<SlotConstraint, PatError> {
    let Some(obj) = val.as_obj() else {
        return Err(PatError::new(
            "E_PAT_SYNTAX",
            "each entry in `slots` must be a JSON object",
        ));
    };
    let mut sc = SlotConstraint::default();
    if let Some(k) = obj.get("kind").and_then(JsonVal::as_str) {
        sc.kind =
            Some(SlotKind::parse(k).ok_or_else(|| {
                PatError::new("E_PAT_SYNTAX", format!("unknown slot kind `{k}`"))
            })?);
    }
    sc.min = obj.get("min").and_then(JsonVal::as_usize);
    sc.max = obj.get("max").and_then(JsonVal::as_usize);
    if let Some(arr) = obj.get("in").and_then(JsonVal::as_arr) {
        sc.in_values = collect_str_arr(arr);
    }
    if let Some(arr) = obj.get("not_in").and_then(JsonVal::as_arr) {
        sc.not_in_values = collect_str_arr(arr);
    }
    sc.regex = obj
        .get("regex")
        .and_then(JsonVal::as_str)
        .map(str::to_owned);
    sc.ty = obj.get("type").and_then(JsonVal::as_str).map(str::to_owned);
    if let Some(tm) = obj.get("type_mode").and_then(JsonVal::as_str) {
        sc.type_mode = TypeMatchMode::parse(tm).ok_or_else(|| {
            PatError::new("E_PAT_SYNTAX", format!("unknown slot type_mode `{tm}`"))
        })?;
    }
    if let Some(arr) = obj.get("has_annot").and_then(JsonVal::as_arr) {
        sc.has_annot = collect_str_arr(arr);
    }
    if let Some(arr) = obj.get("lacks_annot").and_then(JsonVal::as_arr) {
        sc.lacks_annot = collect_str_arr(arr);
    }
    sc.pure = obj.get("pure").and_then(JsonVal::as_bool);
    sc.primed = obj.get("primed").and_then(JsonVal::as_bool);
    sc.has_payload = obj.get("has_payload").and_then(JsonVal::as_bool);
    parse_slot_style_filters(obj, &mut sc)?;
    Ok(sc)
}

fn parse_slot_style_filters(
    obj: &FastHashMap<String, JsonVal>,
    sc: &mut SlotConstraint,
) -> Result<(), PatError> {
    if let Some(de) = obj.get("dot_exposed") {
        sc.dot_exposed = Some(match de {
            JsonVal::Bool(true) => DotExposedFilter::True,
            JsonVal::Bool(false) => DotExposedFilter::False,
            JsonVal::Str(s) if s == "any" => DotExposedFilter::Any,
            _ => {
                return Err(PatError::new(
                    "E_PAT_SYNTAX",
                    "`dot_exposed` must be true, false, or \"any\"",
                ));
            }
        });
    }
    if let Some(s) = obj.get("if_style").and_then(JsonVal::as_str) {
        sc.if_style = Some(match s {
            "block" => IfStyleFilter::Block,
            "then_else" => IfStyleFilter::ThenElse,
            "any" => IfStyleFilter::Any,
            _ => {
                return Err(PatError::new(
                    "E_PAT_SYNTAX",
                    format!("unknown if_style `{s}`"),
                ));
            }
        });
    }
    Ok(())
}

pub(crate) fn parse_where_val(val: &JsonVal) -> Result<Vec<WherePred>, PatError> {
    let Some(arr) = val.as_arr() else {
        return Err(PatError::new(
            "E_PAT_SYNTAX",
            "`where` must be a JSON array",
        ));
    };
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(obj) = item.as_obj() else {
            return Err(PatError::new(
                "E_PAT_SYNTAX",
                "each `where` entry must be a JSON object",
            ));
        };
        let pred = parse_one_where(obj)?;
        out.push(pred);
    }
    Ok(out)
}

fn parse_one_where(obj: &FastHashMap<String, JsonVal>) -> Result<WherePred, PatError> {
    let pair = |k: &str| -> Option<(String, String)> {
        let arr = obj.get(k)?.as_arr()?;
        if arr.len() != 2 {
            return None;
        }
        Some((
            AstMatchRequest::norm_sym_key(arr[0].as_str()?),
            AstMatchRequest::norm_sym_key(arr[1].as_str()?),
        ))
    };
    if let Some((a, b)) = pair("same_symbol") {
        return Ok(WherePred::SameSymbol(a, b));
    }
    if let Some((a, b)) = pair("not_same_symbol") {
        return Ok(WherePred::NotSameSymbol(a, b));
    }
    if let Some((a, b)) = pair("same_ast") {
        return Ok(WherePred::SameAst(a, b));
    }
    if let Some((a, b)) = pair("not_same_ast") {
        return Ok(WherePred::NotSameAst(a, b));
    }
    if let Some((a, b)) = pair("same_def") {
        return Ok(WherePred::SameDef(a, b));
    }
    if let Some((a, b)) = pair("not_same_def") {
        return Ok(WherePred::NotSameDef(a, b));
    }
    if let Some((a, b)) = pair("same_type") {
        return Ok(WherePred::SameType(a, b));
    }
    if let Some((a, b)) = pair("not_same_type") {
        return Ok(WherePred::NotSameType(a, b));
    }
    if let Some((a, b)) = pair("subtype") {
        return Ok(WherePred::Subtype(a, b));
    }
    if let Some((a, b)) = pair("disjoint_type") {
        return Ok(WherePred::DisjointType(a, b));
    }
    if let Some((a, b)) = pair("overlaps_type") {
        return Ok(WherePred::OverlapsType(a, b));
    }
    if let Some((a, b)) = pair("in_scope_of") {
        return Ok(WherePred::InScopeOf(a, b));
    }
    Err(PatError::new(
        "E_PAT_SYNTAX",
        "invalid `where` predicate (expected 2-element array for same_symbol/same_ast/same_def/same_type/subtype/disjoint_type/overlaps_type/in_scope_of)",
    ))
}

pub(crate) fn collect_str_arr(arr: &[JsonVal]) -> Vec<String> {
    arr.iter()
        .filter_map(JsonVal::as_str)
        .map(str::to_owned)
        .collect()
}
