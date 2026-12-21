//! Iterative worklist AST traversal helpers (zero recursion, Ch. VI.6 §6.4).

#![forbid(unsafe_code)]

use zed_syntax::ast::{
    AstArena, Decl, DeclId, Expr, ExprId, PatId, Stmt, StmtId, TypeId as SurfTypeId,
};

pub(super) enum WalkItem<'a> {
    Decl(DeclId, Option<&'a str>),
    Stmt(StmtId, Option<&'a str>),
    Expr(ExprId, Option<&'a str>),
    Pat(PatId, Option<&'a str>),
    Type(SurfTypeId, Option<&'a str>),
}

/// Matches `pat` against a single parsed `(AstArena, Interner)` (Phase 1, no type-checking).
pub(super) fn push_decl_children<'a>(
    arena: &AstArena,
    did: DeclId,
    enc: Option<&'a str>,
    stack: &mut Vec<WalkItem<'a>>,
) {
    match arena.decl(did) {
        Some(
            Decl::Function {
                params,
                ret_ty,
                body,
                ..
            }
            | Decl::Method {
                params,
                ret_ty,
                body,
                ..
            },
        ) => {
            stack.push(WalkItem::Expr(*body, enc));
            if let Some(rt) = ret_ty {
                stack.push(WalkItem::Type(*rt, enc));
            }
            for p in params.iter().rev() {
                if let Some(t) = p.ty {
                    stack.push(WalkItem::Type(t, enc));
                }
            }
        }
        Some(Decl::Bind { value, ty, .. }) => {
            stack.push(WalkItem::Expr(*value, enc));
            if let Some(t) = ty {
                stack.push(WalkItem::Type(*t, enc));
            }
        }
        Some(Decl::TypeAlias { ty, .. }) => stack.push(WalkItem::Type(*ty, enc)),
        Some(Decl::Annotated { decl, .. }) => stack.push(WalkItem::Decl(*decl, enc)),
        Some(Decl::Law { body, .. }) => stack.push(WalkItem::Expr(*body, enc)),
        _ => {}
    }
}

pub(super) fn push_stmt_children<'a>(
    arena: &AstArena,
    sid: StmtId,
    enc: Option<&'a str>,
    stack: &mut Vec<WalkItem<'a>>,
) {
    match arena.stmt(sid) {
        Some(Stmt::Expr(e) | Stmt::Emit { value: e, .. } | Stmt::While(e) | Stmt::Until(e)) => {
            stack.push(WalkItem::Expr(*e, enc));
        }
        Some(Stmt::Return(es)) => {
            for &e in es.iter().rev() {
                stack.push(WalkItem::Expr(e, enc));
            }
        }
        Some(Stmt::Bind { value, ty, .. }) => {
            stack.push(WalkItem::Expr(*value, enc));
            if let Some(t) = ty {
                stack.push(WalkItem::Type(*t, enc));
            }
        }
        Some(Stmt::Push { value, .. } | Stmt::Initial { value, .. }) => {
            stack.push(WalkItem::Expr(*value, enc))
        }
        Some(Stmt::Decl(d)) => stack.push(WalkItem::Decl(*d, enc)),
        _ => {}
    }
}

pub(super) fn push_expr_children<'a>(
    arena: &AstArena,
    eid: ExprId,
    enc: Option<&'a str>,
    stack: &mut Vec<WalkItem<'a>>,
) {
    let Some(expr) = arena.expr(eid) else { return };
    match expr {
        Expr::Unary { operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        }
        | Expr::Annotated { expr: operand, .. }
        | Expr::Lambda { body: operand, .. }
        | Expr::Loop { body: operand, .. }
        | Expr::Without { base: operand, .. } => stack.push(WalkItem::Expr(*operand, enc)),
        Expr::Is {
            expr: operand, ty, ..
        } => {
            stack.push(WalkItem::Type(*ty, enc));
            stack.push(WalkItem::Expr(*operand, enc));
        }
        Expr::Binary { lhs, rhs, .. }
        | Expr::InfixCall { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            stack.push(WalkItem::Expr(*rhs, enc));
            stack.push(WalkItem::Expr(*lhs, enc));
        }
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                stack.push(WalkItem::Expr(*e, enc));
            }
            stack.push(WalkItem::Expr(*start, enc));
        }
        Expr::Call { callee, args } => {
            for a in args.iter().rev() {
                if let Some(v) = a.value {
                    stack.push(WalkItem::Expr(v, enc));
                }
            }
            stack.push(WalkItem::Expr(*callee, enc));
        }
        Expr::MethodCall { receiver, args, .. }
        | Expr::MutMethodCall { receiver, args, .. }
        | Expr::WithFacet {
            base: receiver,
            args,
            ..
        } => {
            for a in args.iter().rev() {
                if let Some(v) = a.value {
                    stack.push(WalkItem::Expr(v, enc));
                }
            }
            stack.push(WalkItem::Expr(*receiver, enc));
        }
        Expr::Tuple(es) | Expr::Array(es) | Expr::ParBool { operands: es, .. } => {
            for &e in es.iter().rev() {
                stack.push(WalkItem::Expr(e, enc));
            }
        }
        Expr::Record(fs) => {
            for f in fs.iter().rev() {
                if let Some(v) = f.value {
                    stack.push(WalkItem::Expr(v, enc));
                }
            }
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                stack.push(WalkItem::Expr(*t, enc));
            }
            for &s in stmts.iter().rev() {
                stack.push(WalkItem::Stmt(s, enc));
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(eb) = else_branch {
                stack.push(WalkItem::Expr(*eb, enc));
            }
            stack.push(WalkItem::Expr(*then_branch, enc));
            stack.push(WalkItem::Expr(*cond, enc));
        }
        Expr::Else { expr: base, arms } => {
            for a in arms.iter().rev() {
                stack.push(WalkItem::Expr(a.body, enc));
                if let Some(ap) = a.pat {
                    stack.push(WalkItem::Pat(ap, enc));
                }
            }
            stack.push(WalkItem::Expr(*base, enc));
        }
        Expr::Match { scrutinee, arms } => {
            for a in arms.iter().rev() {
                stack.push(WalkItem::Expr(a.body, enc));
                if let Some(g) = a.guard {
                    stack.push(WalkItem::Expr(g, enc));
                }
                stack.push(WalkItem::Pat(a.pat, enc));
            }
            stack.push(WalkItem::Expr(*scrutinee, enc));
        }
        Expr::For { gens, guard, body } => {
            stack.push(WalkItem::Expr(*body, enc));
            if let Some(g) = guard {
                stack.push(WalkItem::Expr(*g, enc));
            }
            for g in gens.iter().rev() {
                stack.push(WalkItem::Expr(g.iter, enc));
            }
        }
        Expr::With { base, updates } => {
            for u in updates.iter().rev() {
                stack.push(WalkItem::Expr(u.value, enc));
            }
            stack.push(WalkItem::Expr(*base, enc));
        }
        _ => {}
    }
}
