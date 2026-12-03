//! Cheap checks before a parallel grouping takes a tuple list's id lists: a `dense_group_by` path that moves the lists into
//! an `Arc` for its worker tasks and then does not apply must copy them back for the next path (no `Arc` unwrapping
//! is available), a pass over every id on the calling thread plus the page faults of the new lists. `dense_group_by` compiles
//! no CASE expression (`compiled_expressions::compile_num`), so an aggregate argument holding one (e.g. `SUM(CASE WHEN ..)`, which
//! `computed_key_group_by` takes) sends the list on untouched. The check decides nothing about results (it only routes the list
//! to the next path).
use vstd::prelude::*;
use crate::exec::ast::*;

verus! {

/// `e` holds a CASE expression (`If`) outside subqueries.
pub fn has_case(e: &EExpr) -> (r: bool)
    decreases e, 0nat,
{
    match e {
        EExpr::If { .. } => true,
        EExpr::Neg { arg, .. } => has_case(arg),
        EExpr::Arith { a, b, .. } => has_case(a) || has_case(b),
        EExpr::Cast { arg, .. } => has_case(arg),
        EExpr::AddInterval { arg, .. } => has_case(arg),
        EExpr::Call { args, .. } => has_case_list(args),
        _ => false,
    }
}

pub fn has_case_list(es: &Vec<EExpr>) -> (r: bool)
    decreases es, 1nat,
{
    let n = es.len();
    let mut i: usize = 0;
    while i < n
        invariant n == es@.len(), i <= n,
        decreases n - i,
    {
        if has_case(&es[i]) {
            return true;
        }
        i = i + 1;
    }
    false
}

pub fn aggs_case(aggs: &Vec<EAgg>) -> (r: bool)
{
    let mut j: usize = 0;
    while j < aggs.len()
        decreases aggs.len() - j,
    {
        let c = match &aggs[j] {
            EAgg::Count(e) => has_case(e),
            EAgg::Sum { arg, .. } => has_case(arg),
            EAgg::Min(e) => has_case(e),
            EAgg::Max(e) => has_case(e),
            EAgg::Avg { arg, .. } => has_case(arg),
            _ => false,
        };
        if c {
            return true;
        }
        j = j + 1;
    }
    false
}

} // verus!
