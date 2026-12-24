//! Consuming accessors that extract owned payloads from a [`Value`].
//!
//! [`Value`] implements [`Drop`] (iterative heap-worklist destruction), so
//! payloads cannot be moved out by pattern destructuring. These helpers swap
//! the payload out in `O(1)` and return the original value on a variant
//! mismatch so callers can keep handling it.

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_num::{Int, Rat};

use crate::closure_gc::{ClosurePool, ClosureSlot};
use crate::value::{Closure, IntRange, Value};

/// Compact `Copy` handle for an arena-allocated lexical closure inside `EvalSession`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClosureId(pub u32);

/// Returns `true` iff `root` contains any session-internal [`Value::ClosureRef`].
#[must_use]
pub(crate) fn value_has_closure_ref(root: &Value) -> bool {
    match root {
        Value::Unit
        | Value::Bool(_)
        | Value::Int(_)
        | Value::Rat(_)
        | Value::F64(_)
        | Value::Str(_)
        | Value::Bytes(_)
        | Value::Range(_)
        | Value::IntervalSet(_)
        | Value::Lazy(_)
        | Value::UnboundKey => return false,
        Value::ClosureRef(_) => return true,
        _ => {}
    }
    let mut stack = vec![root];
    while let Some(v) = stack.pop() {
        match v {
            Value::ClosureRef(_) => return true,
            Value::Atom { payload, .. } | Value::Tuple(payload) | Value::KeyPath(payload) => {
                stack.extend(payload);
            }
            Value::Record(xs) => stack.extend(xs.values()),
            Value::Family(xs) => stack.extend(xs.iter().flat_map(|(k, v)| [k, v])),
            Value::Closure(cl) => stack.extend(cl.captures.values()),
            _ => {}
        }
    }
    false
}

enum MatFrame {
    Atom {
        name: SymId,
        rem: std::vec::IntoIter<Value>,
        out: Vec<Value>,
    },
    Tuple {
        rem: std::vec::IntoIter<Value>,
        out: Vec<Value>,
    },
    KeyPath {
        rem: std::vec::IntoIter<Value>,
        out: Vec<Value>,
    },
    Record {
        rem: std::collections::btree_map::IntoIter<SymId, Value>,
        cur_k: Option<SymId>,
        out: BTreeMap<SymId, Value>,
    },
    Family {
        rem: std::collections::btree_map::IntoIter<Value, Value>,
        pending_v: Option<Value>,
        done_k: Option<Value>,
        out: Vec<(Value, Value)>,
    },
    Closure {
        params: Vec<SymId>,
        body: crate::term::TermId,
        rem: std::collections::btree_map::IntoIter<SymId, Value>,
        cur_k: Option<SymId>,
        out: BTreeMap<SymId, Value>,
    },
}

fn enter_mat(mut val: Value, closures: &ClosurePool, stack: &mut Vec<MatFrame>) -> Option<Value> {
    match &mut val {
        Value::ClosureRef(cid) => {
            let cl = closures.get(*cid)?;
            if cl.captures.is_empty() {
                return Some(Value::Closure(Closure {
                    params: cl.params.clone(),
                    body: cl.body,
                    captures: BTreeMap::new(),
                }));
            }
            stack.push(MatFrame::Closure {
                params: cl.params.clone(),
                body: cl.body,
                rem: cl.captures.clone().into_iter(),
                cur_k: None,
                out: BTreeMap::new(),
            });
            None
        }
        Value::Closure(cl) if cl.captures.values().any(value_has_closure_ref) => {
            let taken = take_closure(cl);
            stack.push(MatFrame::Closure {
                params: taken.params,
                body: taken.body,
                rem: taken.captures.into_iter(),
                cur_k: None,
                out: BTreeMap::new(),
            });
            None
        }
        Value::Atom { name, payload } if payload.iter().any(value_has_closure_ref) => {
            let name = *name;
            let payload = std::mem::take(payload);
            let cap = payload.len();
            stack.push(MatFrame::Atom {
                name,
                rem: payload.into_iter(),
                out: Vec::with_capacity(cap),
            });
            None
        }
        Value::Tuple(xs) if xs.iter().any(value_has_closure_ref) => {
            let xs = std::mem::take(xs);
            let cap = xs.len();
            stack.push(MatFrame::Tuple {
                rem: xs.into_iter(),
                out: Vec::with_capacity(cap),
            });
            None
        }
        Value::KeyPath(xs) if xs.iter().any(value_has_closure_ref) => {
            let xs = std::mem::take(xs);
            let cap = xs.len();
            stack.push(MatFrame::KeyPath {
                rem: xs.into_iter(),
                out: Vec::with_capacity(cap),
            });
            None
        }
        Value::Record(fs) if fs.values().any(value_has_closure_ref) => {
            let fs = std::mem::take(fs);
            stack.push(MatFrame::Record {
                rem: fs.into_iter(),
                cur_k: None,
                out: BTreeMap::new(),
            });
            None
        }
        Value::Family(ms)
            if ms
                .iter()
                .any(|(k, v)| value_has_closure_ref(k) || value_has_closure_ref(v)) =>
        {
            let ms = std::mem::take(ms);
            let cap = ms.len();
            stack.push(MatFrame::Family {
                rem: ms.into_iter(),
                pending_v: None,
                done_k: None,
                out: Vec::with_capacity(cap),
            });
            None
        }
        _ => Some(val),
    }
}

/// Iteratively replaces any session-internal [`Value::ClosureRef`] in `root`
/// with standalone owned [`Value::Closure`] values before returning from `eval`.
pub(crate) fn materialize_value_closures(root: Value, closures: &ClosurePool) -> Value {
    let mut stack = Vec::new();
    let mut cur = match enter_mat(root, closures, &mut stack) {
        Some(done) => return done,
        None => None,
    };
    while let Some(frame) = stack.last_mut() {
        if let Some(val) = cur.take() {
            match frame {
                MatFrame::Atom { out, .. }
                | MatFrame::Tuple { out, .. }
                | MatFrame::KeyPath { out, .. } => out.push(val),
                MatFrame::Record { cur_k, out, .. } | MatFrame::Closure { cur_k, out, .. } => {
                    if let Some(k) = cur_k.take() {
                        out.insert(k, val);
                    }
                }
                MatFrame::Family { done_k, out, .. } => {
                    if let Some(k) = done_k.take() {
                        out.push((k, val));
                    } else {
                        *done_k = Some(val);
                    }
                }
            }
        }
        let next = match frame {
            MatFrame::Atom { rem, .. }
            | MatFrame::Tuple { rem, .. }
            | MatFrame::KeyPath { rem, .. } => rem.next(),
            MatFrame::Record { rem, cur_k, .. } | MatFrame::Closure { rem, cur_k, .. } => {
                rem.next().map(|(k, v)| {
                    *cur_k = Some(k);
                    v
                })
            }
            MatFrame::Family {
                rem,
                pending_v,
                done_k,
                ..
            } => {
                if done_k.is_some()
                    && let Some(v) = pending_v.take()
                {
                    Some(v)
                } else {
                    rem.next().map(|(k, v)| {
                        *pending_v = Some(v);
                        k
                    })
                }
            }
        };
        if let Some(child) = next {
            cur = enter_mat(child, closures, &mut stack);
        } else if let Some(done_frame) = stack.pop() {
            let built = match done_frame {
                MatFrame::Atom { name, out, .. } => Value::Atom { name, payload: out },
                MatFrame::Tuple { out, .. } => Value::Tuple(out),
                MatFrame::KeyPath { out, .. } => Value::KeyPath(out),
                MatFrame::Record { out, .. } => Value::Record(out),
                MatFrame::Family { out, .. } => Value::Family(out.into_iter().collect()),
                MatFrame::Closure {
                    params, body, out, ..
                } => Value::Closure(Closure {
                    params,
                    body,
                    captures: out,
                }),
            };
            if stack.is_empty() {
                return built;
            }
            cur = Some(built);
        }
    }
    Value::Unit
}

impl Value {
    /// Extracts the integer payload, or returns `self` unchanged.
    pub fn into_int(mut self) -> Result<Int, Self> {
        if let Self::Int(n) = &mut self {
            return Ok(std::mem::take(n));
        }
        Err(self)
    }

    /// Extracts the rational payload, or returns `self` unchanged.
    pub fn into_rat(mut self) -> Result<Rat, Self> {
        if let Self::Rat(r) = &mut self {
            return Ok(std::mem::take(r));
        }
        Err(self)
    }

    /// Extracts the string payload, or returns `self` unchanged.
    pub fn into_str(mut self) -> Result<String, Self> {
        if let Self::Str(s) = &mut self {
            return Ok(std::mem::take(s));
        }
        Err(self)
    }

    /// Extracts the byte payload, or returns `self` unchanged.
    pub fn into_bytes(mut self) -> Result<Vec<u8>, Self> {
        if let Self::Bytes(b) = &mut self {
            return Ok(std::mem::take(b));
        }
        Err(self)
    }

    /// Extracts the tuple elements, or returns `self` unchanged.
    pub fn into_tuple(mut self) -> Result<Vec<Self>, Self> {
        if let Self::Tuple(xs) = &mut self {
            return Ok(std::mem::take(xs));
        }
        Err(self)
    }

    /// Extracts the keypath components, or returns `self` unchanged.
    pub fn into_keypath(mut self) -> Result<Vec<Self>, Self> {
        if let Self::KeyPath(xs) = &mut self {
            return Ok(std::mem::take(xs));
        }
        Err(self)
    }

    /// Extracts the record fields, or returns `self` unchanged.
    pub fn into_record(mut self) -> Result<BTreeMap<SymId, Self>, Self> {
        if let Self::Record(fields) = &mut self {
            return Ok(std::mem::take(fields));
        }
        Err(self)
    }

    /// Extracts the materialized family entries, or returns `self` unchanged.
    pub fn into_family(mut self) -> Result<BTreeMap<Self, Self>, Self> {
        if let Self::Family(entries) = &mut self {
            return Ok(std::mem::take(entries));
        }
        Err(self)
    }

    /// Extracts the closure, or returns `self` unchanged.
    pub fn into_closure(mut self) -> Result<Closure, Self> {
        if let Self::Closure(cl) = &mut self {
            return Ok(take_closure(cl));
        }
        Err(self)
    }

    /// Extracts the integer range, or returns `self` unchanged.
    pub fn into_range(mut self) -> Result<IntRange, Self> {
        if let Self::Range(r) = &mut self {
            return Ok(std::mem::replace(r, IntRange::open(Int::zero())));
        }
        Err(self)
    }

    /// Extracts `(name, payload)` from an atom, or returns `self` unchanged.
    pub fn into_atom(mut self) -> Result<(SymId, Vec<Self>), Self> {
        if let Self::Atom { name, payload } = &mut self {
            return Ok((*name, std::mem::take(payload)));
        }
        Err(self)
    }
}

pub(crate) fn materialize_env_closures(
    mut env: BTreeMap<SymId, Value>,
    closures: &ClosurePool,
) -> BTreeMap<SymId, Value> {
    if !closures.is_empty() && env.values().any(value_has_closure_ref) {
        for val in env.values_mut() {
            if value_has_closure_ref(val) {
                let old = std::mem::replace(val, Value::Unit);
                *val = materialize_value_closures(old, closures);
            }
        }
    }
    env
}

impl crate::eval::EvalSession<'_, '_> {
    pub(crate) fn alloc_closure(&mut self, cl: Closure) -> Value {
        self.closures.alloc(ClosureSlot {
            closure: cl,
            self_bind: None,
        })
    }

    pub(crate) fn borrow_closure<'b>(&'b self, val: &'b Value) -> Option<&'b Closure> {
        match val {
            Value::Closure(c) => Some(c),
            Value::ClosureRef(cid) => self.closures.get(*cid),
            _ => None,
        }
    }

    pub(crate) fn extract_closure_with_meta(
        &self,
        val: Value,
    ) -> Result<(Closure, Option<ClosureId>, Option<SymId>), Value> {
        match val {
            Value::ClosureRef(cid) => self
                .closures
                .get_slot(cid)
                .map(|s| (s.closure.clone(), Some(cid), s.self_bind))
                .ok_or(Value::ClosureRef(cid)),
            other => other.into_closure().map(|c| (c, None, None)),
        }
    }
}

/// Moves the contents out of `cl`, leaving an empty closure with the same body.
pub(crate) fn take_closure(cl: &mut Closure) -> Closure {
    Closure {
        params: std::mem::take(&mut cl.params),
        body: cl.body,
        captures: std::mem::take(&mut cl.captures),
    }
}
