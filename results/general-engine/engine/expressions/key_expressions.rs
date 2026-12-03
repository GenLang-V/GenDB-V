//! Group-key expressions (`KFn`): how a GROUP BY key maps a tuple to its key integer (a compiled value, a date or
//! its year, a dictionary code, a row id, a SUBSTRING numeral, a CASE branch, a table code), the integer's meaning
//! (`kf_int`) and when a key is well formed (`kf_wf`). The block evaluator of these keys is `block_evaluation`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::engine_link::order_free::*;
use crate::agent::expressions::compiled_expressions::{
    NExpr, NTy, NCond, nc_spec, nx_spec, year_of, nx_wf, flat_text, bytes_fit, nc_wf
};
use crate::agent::storage_access::base_tables::{TCol, Codes, codes_at, tcol_wf, tcol_value, dk_wf};
use crate::agent::expressions::text::substring_keys::sub_kint;
use crate::agent::values::sql_values::has_tag;
use crate::agent::expressions::bounded_block_evaluation::{cspan, MAX_SPAN};
use crate::agent::expressions::text::like_and_substring::sub_par_ok;

verus! {

/// Largest input whose row id may serve as a key integer.
pub const DRID_MAX: usize = 256;

/// How a GROUP BY key maps a tuple to its key integer.
pub enum KFn {
    /// A compiled integer or numeric value: its coefficient.
    Num { ne: NExpr, ty: NTy },
    /// A stored date column (days since 1970) of input `k`: the stored day.
    Date { k: usize, col: &'static [i32], len: usize },
    /// `EXTRACT(YEAR ..)` of a stored date column of input `k`: the year.
    Year { k: usize, col: &'static [i32], len: usize },
    /// A dictionary-coded text column of input `k` whose entries are distinct: the code.
    Dict { k: usize, codes: &'static [u8], len: usize, offs: &'static [u32], bytes: &'static [u8] },
    /// A text column of input `k` (`len <= DRID_MAX` rows) whose rows have distinct values: the row id.
    Rid { k: usize, col: TCol, len: usize },
    /// `SUBSTRING` of a flat text column of input `k`: the numeral of the substring (`substring_keys`).
    Sub { k: usize, col: TCol, len: usize, start: i128, end: Option<i128> },
    /// `CASE WHEN c0 THEN v0 WHEN c1 THEN v1 .. ELSE vm END` with constant results: the index of the branch taken
    /// (the first condition that holds, `cs.len()` for ELSE); `vals` the branches' values (distinct, of one tag
    /// `tag`, not NULL); `sp` the stack need of the block evaluation of a condition.
    Case { cs: Arc<Vec<NCond>>, n: usize, tag: (u8, u32), sp: usize, vals: Ghost<Seq<Val>> },
    /// A compiled integer or numeric value with few distinct values over a wide range: the code of the value in a
    /// table (`tab[v - lo]`, `vals[code] == v`; a value without a code has no key integer).
    Tab { ne: NExpr, ty: NTy, lo: i128, tab: Arc<Vec<u32>>, vals: Arc<Vec<i128>> },
    /// `Year` with the years of the days `dlo ..` in a table (`tab[d - dlo]`; other days computed).
    YearT { k: usize, col: &'static [i32], len: usize, dlo: i32, tab: Arc<Vec<i32>> },
    /// A sorted-dictionary text column of input `k` (`base_tables::TCol::Dk`): the code (the entry count for NULL).
    Dk { k: usize, codes: Codes, len: usize, offs: &'static [u64], bytes: &'static [u8] },
}

/// Largest table of a `Tab` key.
pub const TAB_MAX: usize = 0x10_0000;

/// The code of value `v` in a key table (`None`: no code).
pub open spec fn tab_code(lo: int, tab: Seq<u32>, nv: int, v: int) -> Option<int> {
    if lo <= v < lo + tab.len() && (tab[v - lo] as int) < nv { Some(tab[v - lo] as int) } else { None }
}

/// The branch a chain of conditions takes from condition `i` on (`None`: a condition without a truth).
pub open spec fn case_from(cs: Seq<NCond>, tup: Seq<u32>, i: int) -> Option<int>
    decreases cs.len() - i,
{
    if i < 0 || i >= cs.len() {
        Some(cs.len() as int)
    } else {
        match nc_spec(cs[i], tup) {
            Some(true) => Some(i),
            Some(false) => case_from(cs, tup, i + 1),
            None => None,
        }
    }
}

pub open spec fn dict_entry(offs: &'static [u32], bytes: &'static [u8], d: int) -> Seq<u8> {
    bytes@.subrange(offs@[d] as int, offs@[d + 1] as int)
}

/// The key integer of a tuple (`None`: an id out of range or no compiled value).
pub open spec fn kf_int(kf: KFn, tup: Seq<u32>) -> Option<int> {
    match kf {
        KFn::Num { ne, ty } => nx_spec(ne, tup),
        KFn::Tab { ne, ty, lo, tab, vals } => match nx_spec(ne, tup) {
            Some(v) => tab_code(lo as int, (*tab)@, (*vals)@.len() as int, v),
            None => None,
        },
        KFn::Date { k, col, len } =>
            if k < tup.len() && (tup[k as int] as int) < len { Some(col@[tup[k as int] as int] as int) } else { None },
        KFn::Year { k, col, len } =>
            if k < tup.len() && (tup[k as int] as int) < len { Some(year_of(col@[tup[k as int] as int] as int)) } else { None },
        KFn::YearT { k, col, len, dlo, tab } =>
            if k < tup.len() && (tup[k as int] as int) < len { Some(year_of(col@[tup[k as int] as int] as int)) } else { None },
        KFn::Dict { k, codes, len, offs, bytes } =>
            if k < tup.len() && (tup[k as int] as int) < len { Some(codes@[tup[k as int] as int] as int) } else { None },
        KFn::Rid { k, col, len } =>
            if k < tup.len() && (tup[k as int] as int) < len { Some(tup[k as int] as int) } else { None },
        KFn::Sub { k, col, len, start, end } =>
            if k < tup.len() && (tup[k as int] as int) < len { sub_kint(col, tup[k as int] as int, start, end) } else { None },
        KFn::Case { cs, n, tag, sp, vals } => case_from((*cs)@, tup, 0),
        KFn::Dk { k, codes, len, offs, bytes } =>
            if k < tup.len() && (tup[k as int] as int) < len { Some(codes_at(codes, tup[k as int] as int)) } else { None },
    }
}

pub open spec fn kf_wf(kf: KFn) -> bool {
    match kf {
        KFn::Num { ne, ty } => nx_wf(ne),
        KFn::Tab { ne, ty, lo, tab, vals } => {
            &&& nx_wf(ne)
            &&& (*tab)@.len() <= TAB_MAX
            &&& (*vals)@.len() <= TAB_MAX
            &&& -0x1_0000_0000_0000_0000i128 <= lo <= 0x1_0000_0000_0000_0000i128
            &&& forall|o: int| 0 <= o < (*tab)@.len() && ((*tab)@[o] as int) < (*vals)@.len() ==>
                    #[trigger] (*vals)@[(*tab)@[o] as int] as int == lo + o
        },
        KFn::Date { k, col, len } => col@.len() == len,
        KFn::Year { k, col, len } => col@.len() == len,
        KFn::YearT { k, col, len, dlo, tab } => {
            &&& col@.len() == len
            &&& (*tab)@.len() <= TAB_MAX
            &&& -0x4000_0000 <= dlo <= 0x4000_0000
            &&& forall|o: int| 0 <= o < (*tab)@.len() ==> #[trigger] (*tab)@[o] as int == year_of(dlo + o)
        },
        KFn::Dict { k, codes, len, offs, bytes } => {
            &&& tcol_wf(TCol::Dict { codes, offs, bytes }, len as int)
            &&& forall|d1: int, d2: int| 0 <= d1 < d2 < offs@.len() - 1 ==>
                    #[trigger] dict_entry(offs, bytes, d1) != #[trigger] dict_entry(offs, bytes, d2)
        },
        KFn::Rid { k, col, len } => {
            &&& tcol_wf(col, len as int)
            &&& (flat_text(col) || col is Dict)
            &&& len <= DRID_MAX
            &&& forall|i: int, j: int| 0 <= i < j < len ==> #[trigger] tcol_value(col, i) != #[trigger] tcol_value(col, j)
        },
        KFn::Sub { k, col, len, start, end } => tcol_wf(col, len as int) && flat_text(col) && bytes_fit(col) && sub_par_ok(start, end),
        KFn::Case { cs, n, tag, sp, vals } => {
            &&& n == (*cs)@.len() + 1
            &&& n <= CASE_MAX
            &&& vals@.len() == n
            &&& forall|i: int| 0 <= i < (*cs)@.len() ==> nc_wf(#[trigger] (*cs)@[i]) && cspan((*cs)@[i]) <= sp
            &&& sp <= MAX_SPAN
            &&& forall|i: int| 0 <= i < n ==> !(#[trigger] vals@[i] is Null) && has_tag(vals@[i], tag)
            &&& forall|i: int, j: int| 0 <= i < j < n ==> #[trigger] vals@[i] != #[trigger] vals@[j]
        },
        KFn::Dk { k, codes, len, offs, bytes } => dk_wf(codes, offs@, bytes@, len as int),
    }
}

/// Largest number of branches of a CASE key.
pub const CASE_MAX: usize = 256;

pub fn tab_eval(lo: i128, tab: &Vec<u32>, nv: usize, v: i128) -> (r: Option<i128>)
    requires -0x1_0000_0000_0000_0000i128 <= lo <= 0x1_0000_0000_0000_0000i128, tab@.len() <= TAB_MAX,
    ensures r matches Some(x) ==> tab_code(lo as int, tab@, nv as int, v as int) == Some(x as int),
    no_unwind
{
    if v < lo || v >= lo + (tab.len() as i128) {
        return None;
    }
    let c = tab[(v - lo) as usize];
    if (c as usize) < nv { Some(c as i128) } else { None }
}

pub open spec fn tscale(ty: NTy) -> int {
    match ty {
        NTy::Int => 0,
        NTy::Num(s) => s as int,
    }
}

} // verus!
