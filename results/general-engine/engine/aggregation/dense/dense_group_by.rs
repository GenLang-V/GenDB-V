//! Parallel dense GROUP BY and aggregation over a tuple list: the fast path of `general_group_by::eval_group_by` /
//! `general_group_by::eval_aggregate` for keys that are base-table columns of a bounded domain (dictionary codes, or integers,
//! dates and numerics inside a run-time range) and aggregates COUNT(*), COUNT, SUM, AVG, MIN, MAX of compiled
//! numeric expressions (`compiled_expressions::compile_num`). Every tuple gets a dense group index (the mixed-radix number of its
//! key digits, no hashing). Tuples may be NULL-padded (LEFT JOIN): a key over a NULL-padded input has its own NULL
//! digit, and an aggregate over a bare column of such an input skips its NULL arguments.
//!
//! Contiguous chunks of the list run on `fork_join` workers. Each task accumulates exact counts and sums into its
//! own preallocated arrays over a window of dense groups (the whole digit space when it is small, otherwise the
//! chunk's own group range, found by a parallel pre-pass), then compacts the groups present into sorted lists. A task
//! walks its chunk in blocks of `BLK` tuples, column at a time into buffers preallocated on the calling thread: the
//! blocks' dense group indices key column by key column (`blk_groups`), every aggregate argument as one `i64` column
//! per expression node (`blk_eval`: gathers, constants applied in place, checked elementwise operations; an overflow
//! or a value outside `i64` falls back to the per-tuple `i128` evaluation of that argument), then one accumulation
//! pass over the block (`columnar_accumulation::acc_block`); `slots_ok` states that a block slot holds `nx_spec` of each tuple. The
//! calling thread merges the lists: by concatenation when the chunks' groups are ordered (keys stored in order),
//! otherwise into one dense array over their union range; the cost is proportional to the groups present. One
//! output row per present group; its aggregate values come straight from the list's accumulators (`agg_columns`,
//! `cell_value`). A GROUP BY over a materialized input with one small-range integer key and COUNT(*) aggregates
//! takes `derived_table_counts::mat_count_group` first.
//!
//! Keys over an input without value digits (text, wide numerics, a dictionary with repeated entries, a value range
//! over the bound) or whose value digits span more combinations than its rows read the input's row id instead
//! (`KeyCol::Rid`, one digit for all keys of that input; `compile_keys2`). Tuples of one dense group then have equal
//! key values, but two groups may too: the calling thread merges the groups present by their key rows (rebuilt from
//! the digits, `kdec2`), hashed in a `general_group_by::KeySet`; a merged entry holds the set of dense groups of its key row
//! (`scount`, `snn`, `sacc` over a set, `lemma_s_union`), whose rows are exactly the key's members (`selk`,
//! `lemma_merged_keys`).
//!
//! Meaning: `gcount`, `gnn` and `gacc` are the row count, the non-NULL argument count and the accumulated value of
//! a dense group over a range of the list; ranges merge (`lemma_merge`). The members of a group in SQLSpec's
//! `group_members` are exactly the rows of its dense index (`lemma_key_match`), so the accumulators are general_group_by.rs's
//! cells over them (`lemma_cellv_prefix`); the output rows are a permutation of `group_rows` (both duplicate-free
//! with the same rows), and the bag congruence of `engine_link::congruence` carries them to the canonical outcome.
use vstd::prelude::*;
use std::sync::Arc;
use vstd::slice::slice_subrange;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::numeric::*;
use crate::spec::scalar::*;
use crate::spec::int::*;
use crate::spec::relation::*;
use crate::spec::equality::*;
use crate::spec::aggs::minmax::*;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{
    NExpr, NTy, nx_wf, nx_spec, int_range_ck, bin_of, bop, nval, compiled, compile_num
};
use crate::agent::aggregation::general_group_by::{
    lemma_grid, lemma_grid_inj, lemma_tag_not_distinct, lemma_env_row_src, sum_rel, vals_tagged, lemma_push_split,
    lemma_sum_step, lemma_members_step, lemma_column_push, cell_ok, Accs, ks_wf, lemma_grid_succ, ks_new, accs_inv,
    ks_keys, agg_supported, acc_cell, gcol_of, keys_of, gargs_of, args_of, rows_tagged, lemma_rows_tagged_exact,
    one_col, lemma_aggregate_link, KeySet, ks_key, lemma_ks_facts, tuple_hash_exec, ks_find_or_insert, ks_val,
    cell_final, lemma_accs_order_free, lemma_tagged_exact, lemma_tagged_ordered
};
use crate::agent::aggregation::dense::columnar_accumulation::{acc_rows_win, acc_rows_run};
use crate::engine_link::order_free::*;
use crate::bridge::collect::lemma_collect_all;
use crate::link::join::keep;
use crate::engine_link::ops::{lemma_eval_op, uniform, group_by_op, aggregate_op};
use crate::engine_link::congruence::{lemma_group_by_bag, lemma_group_by_op_values, groups_order_free, lemma_aggregate_bag, group_key, group_args};
use crate::exec::relational::domain::{agg_value_results, agg_args_results, group_input_results, lemma_group_input_results};
use crate::agent::expressions::bounded_block_evaluation::{bop_ck, cval, fill, BLK, lemma_span_ge, max2, nx_span};
use crate::agent::expressions::block_evaluation::lemma_bin_val;
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_cbnd};
use crate::agent::support::zeroed_buffers::{
    zero_i128, zero_i128_fresh, zero_i64, zero_i64_fresh, zero_u32, zero_usize, zero_usize_fresh, zeros_i128, zeros_i64
};
use crate::agent::support::checked_arithmetic::lemma_abs_prod;
use crate::agent::storage_access::typed_column_reads::{NCol, ncol_len, ncol_val};

verus! {

// =========================================================================================== plan

/// Most rows of an input whose keys read its row id rather than a sparse sorted-dictionary digit space (its
/// row-id space fits the tasks' whole-space windows).
pub const RID_SMALL: usize = 0x2_0000;

/// Tuples per column row above which a key's value range is taken over its whole column (`range_col`).
pub const RANGE_SHORT: usize = 16;

/// Largest digit space (the number of dense group indices).
pub const MAX_SPACE: usize = usize::MAX / 4;

/// Largest number of cells of one dense array on the calling thread (a whole digit space, or a merged range).
pub const MAX_CELLS: usize = 0x100_0000;

/// Largest number of cells of all tasks together when every task covers the whole digit space.
pub const MAX_TASK_CELLS: usize = 0x80_0000;

/// Largest number of cells of all tasks together when every task covers its own group range.
pub const MAX_RANGE_CELLS: usize = 0x200_0000;

pub const CHUNK_ROWS: usize = 0x1_0000;

/// How the digit of one GROUP BY key is read from a tuple: the column of input `k` (`len` rows).
#[derive(Clone, Copy)]
pub enum KeyCol {
    /// Dictionary codes: the digit is the code.
    Dict { k: usize, codes: &'static [u8], len: usize },
    /// 32-bit values (integers, dates, numeric coefficients): the digit is the value minus `lo`.
    I32 { k: usize, v: &'static [i32], len: usize, lo: i64 },
    /// 64-bit values: the digit is the value minus `lo`.
    I64 { k: usize, w: &'static [i64], len: usize, lo: i64 },
    /// Row ids of input `k`: the digit is the id (every key over a column of that input reads it).
    Rid { k: usize, len: usize },
    /// 16-bit dictionary codes: the digit is the code.
    C16 { k: usize, codes: &'static [u16], len: usize },
    /// 32-bit dictionary codes: the digit is the code.
    C32 { k: usize, codes: &'static [u32], len: usize },
}

pub open spec fn kc_wf(kc: KeyCol) -> bool {
    match kc {
        KeyCol::Dict { k, codes, len } => codes@.len() == len,
        KeyCol::I32 { k, v, len, lo } => v@.len() == len,
        KeyCol::I64 { k, w: v, len, lo } => v@.len() == len,
        KeyCol::Rid { k, len } => true,
        KeyCol::C16 { k, codes, len } => codes@.len() == len,
        KeyCol::C32 { k, codes, len } => codes@.len() == len,
    }
}

pub open spec fn kc_k(kc: KeyCol) -> usize {
    match kc {
        KeyCol::Dict { k, .. } => k,
        KeyCol::I32 { k, .. } => k,
        KeyCol::I64 { k, .. } => k,
        KeyCol::Rid { k, .. } => k,
        KeyCol::C16 { k, .. } => k,
        KeyCol::C32 { k, .. } => k,
    }
}

pub open spec fn kcnull(kc: KeyCol, tup: Seq<u32>) -> bool {
    kc_k(kc) < tup.len() && tup[kc_k(kc) as int] == NULL_ID
}

/// The value digit of key column `kc` of value radix `rad` on a tuple (`None`: an id out of range, NULL padding
/// included, or a value outside the radix).
pub open spec fn kdigit(kc: KeyCol, rad: int, tup: Seq<u32>) -> Option<int> {
    match kc {
        KeyCol::Dict { k, codes, len } =>
            if k < tup.len() && (tup[k as int] as int) < len {
                let d = codes@[tup[k as int] as int] as int;
                if d < rad { Some(d) } else { None }
            } else { None },
        KeyCol::I32 { k, v, len, lo } =>
            if k < tup.len() && (tup[k as int] as int) < len {
                let d = v@[tup[k as int] as int] as int - lo as int;
                if 0 <= d < rad { Some(d) } else { None }
            } else { None },
        KeyCol::I64 { k, w: v, len, lo } =>
            if k < tup.len() && (tup[k as int] as int) < len {
                let d = v@[tup[k as int] as int] as int - lo as int;
                if 0 <= d < rad { Some(d) } else { None }
            } else { None },
        KeyCol::Rid { k, len } =>
            if k < tup.len() && (tup[k as int] as int) < len && (tup[k as int] as int) < rad {
                Some(tup[k as int] as int)
            } else { None },
        KeyCol::C16 { k, codes, len } =>
            if k < tup.len() && (tup[k as int] as int) < len {
                let d = codes@[tup[k as int] as int] as int;
                if d < rad { Some(d) } else { None }
            } else { None },
        KeyCol::C32 { k, codes, len } =>
            if k < tup.len() && (tup[k as int] as int) < len {
                let d = codes@[tup[k as int] as int] as int;
                if d < rad { Some(d) } else { None }
            } else { None },
    }
}

/// The compiled grouping: key digits of radices `radix` (`ng` dense groups; a key with `knul` has the NULL digit
/// `radix - 1`), one compiled argument per aggregate (`exprs`, of type `tys`) with its accumulation `ops` (0: none
/// (COUNT(*)), 1: sum, 2: min, 3: max, 4: none (COUNT)), over `n` tuples. `anul[j]`: argument `j` is a bare column
/// that is NULL where its input is NULL-padded. `nulls`: NULL-padded tuples are accumulated (every aggregate is
/// COUNT(*) or has `anul`). `vc`: the arrays keep per-aggregate non-NULL counts (needed when some `anul`).
pub struct Shape {
    pub keys: Vec<KeyCol>,
    pub knul: Vec<bool>,
    pub radix: Vec<usize>,
    pub ng: usize,
    pub exprs: Vec<NExpr>,
    pub tys: Vec<NTy>,
    pub ops: Vec<u8>,
    pub anul: Vec<bool>,
    pub nulls: bool,
    pub vc: bool,
    pub na: usize,
    pub n: usize,
}

pub open spec fn rads(sh: Shape) -> Seq<int> {
    sh.radix@.map_values(|x: usize| x as int)
}

pub open spec fn shape_wf(sh: Shape) -> bool {
    &&& sh.radix@.len() == sh.keys@.len()
    &&& sh.knul@.len() == sh.keys@.len()
    &&& forall|p: int| 0 <= p < sh.keys@.len() ==> kc_wf(#[trigger] sh.keys@[p])
    &&& rad_ok(rads(sh), sh.keys@.len() as int)
    &&& sh.ng as int == prodr(rads(sh), sh.keys@.len() as int)
    &&& 1 <= sh.ng <= MAX_SPACE
    &&& sh.na == sh.exprs@.len()
    &&& sh.tys@.len() == sh.na
    &&& sh.ops@.len() == sh.na
    &&& sh.anul@.len() == sh.na
    &&& sh.na < 0x1_0000
    &&& forall|j: int| 0 <= j < sh.na ==> nx_wf(#[trigger] sh.exprs@[j])
    &&& forall|j: int| 0 <= j < sh.na ==> #[trigger] sh.ops@[j] <= 4
    &&& forall|j: int| 0 <= j < sh.na && #[trigger] sh.anul@[j] ==> sh.ops@[j] != 0 && sh.exprs@[j] is Col && sh.vc
    &&& sh.nulls ==> forall|j: int| 0 <= j < sh.na ==> sh.ops@[j] == 0 || #[trigger] sh.anul@[j]
}

/// The value radix of key `p` (its digits below it are values; a key with a NULL digit has one more).
pub open spec fn vrad(sh: Shape, p: int) -> int {
    vrad_of(sh.knul@[p], rads(sh)[p])
}

/// The value radix of a key of radix `r` (`nul`: with a NULL digit).
pub open spec fn vrad_of(nul: bool, r: int) -> int {
    if nul { r - 1 } else { r }
}

/// The digit of key `p` on a tuple: the NULL digit for a NULL-padded input of a key with one, else the value digit.
pub open spec fn kd(sh: Shape, p: int, tup: Seq<u32>) -> Option<int> {
    if sh.knul@[p] && kcnull(sh.keys@[p], tup) { Some(rads(sh)[p] - 1) } else { kdigit(sh.keys@[p], vrad(sh, p), tup) }
}

// =========================================================================================== mixed radix

pub open spec fn rad_ok(rad: Seq<int>, p: int) -> bool {
    &&& 0 <= p <= rad.len()
    &&& forall|q: int| 0 <= q < p ==> #[trigger] rad[q] >= 1
}

pub open spec fn prodr(rad: Seq<int>, p: int) -> int
    decreases p,
{
    if p <= 0 { 1 } else { prodr(rad, p - 1) * rad[p - 1] }
}

/// The dense index of digits `ds` (the first digit most significant).
pub open spec fn enc(ds: Seq<int>, rad: Seq<int>) -> int
    decreases ds.len(),
{
    if ds.len() == 0 { 0 } else { enc(ds.drop_last(), rad) * rad[ds.len() - 1] + ds.last() }
}

pub open spec fn dec(i: int, rad: Seq<int>, p: int) -> Seq<int>
    decreases p,
{
    if p <= 0 { Seq::empty() } else { dec(i / rad[p - 1], rad, p - 1).push(i % rad[p - 1]) }
}

pub open spec fn digits_ok(ds: Seq<int>, rad: Seq<int>) -> bool {
    &&& ds.len() <= rad.len()
    &&& forall|p: int| 0 <= p < ds.len() ==> 0 <= #[trigger] ds[p] < rad[p]
}

pub proof fn lemma_prodr_mono(rad: Seq<int>, p: int, q: int)
    requires rad_ok(rad, q), 0 <= p <= q,
    ensures 1 <= prodr(rad, p) <= prodr(rad, q),
    decreases q,
{
    if q > p {
        lemma_prodr_mono(rad, p, q - 1);
        let a = prodr(rad, q - 1);
        let r = rad[q - 1];
        assert(a <= a * r) by (nonlinear_arith) requires a >= 1, r >= 1;
    } else if p > 0 {
        lemma_prodr_mono(rad, p - 1, p - 1);
        let a = prodr(rad, p - 1);
        let r = rad[p - 1];
        assert(1 <= a * r) by (nonlinear_arith) requires a >= 1, r >= 1;
    }
}

pub proof fn lemma_enc_range(ds: Seq<int>, rad: Seq<int>)
    requires digits_ok(ds, rad), rad_ok(rad, ds.len() as int),
    ensures 0 <= enc(ds, rad) < prodr(rad, ds.len() as int),
    decreases ds.len(),
{
    if ds.len() > 0 {
        let p = ds.len() - 1;
        let init = ds.drop_last();
        assert(digits_ok(init, rad)) by {
            assert forall|q: int| 0 <= q < init.len() implies 0 <= #[trigger] init[q] < rad[q] by {
                assert(init[q] == ds[q]);
            }
        }
        lemma_enc_range(init, rad);
        let e = enc(init, rad);
        let pr = prodr(rad, p);
        let r = rad[p];
        let d = ds[p];
        assert(0 <= e * r + d < pr * r) by (nonlinear_arith) requires 0 <= e < pr, 0 <= d < r;
    }
}

pub proof fn lemma_dec_enc(ds: Seq<int>, rad: Seq<int>)
    requires digits_ok(ds, rad), rad_ok(rad, ds.len() as int),
    ensures dec(enc(ds, rad), rad, ds.len() as int) == ds,
    decreases ds.len(),
{
    if ds.len() > 0 {
        let p = ds.len() - 1;
        let init = ds.drop_last();
        assert(digits_ok(init, rad)) by {
            assert forall|q: int| 0 <= q < init.len() implies 0 <= #[trigger] init[q] < rad[q] by {
                assert(init[q] == ds[q]);
            }
        }
        lemma_dec_enc(init, rad);
        let e = enc(init, rad);
        let r = rad[p];
        let d = ds[p];
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(e * r + d, r, e, d);
        assert(dec(enc(ds, rad), rad, ds.len() as int) =~= init.push(d));
        assert(init.push(d) =~= ds);
    }
}

pub proof fn lemma_enc_dec(i: int, rad: Seq<int>, p: int)
    requires rad_ok(rad, p), 0 <= i < prodr(rad, p),
    ensures
        dec(i, rad, p).len() == p,
        digits_ok(dec(i, rad, p), rad),
        enc(dec(i, rad, p), rad) == i,
    decreases p,
{
    if p > 0 {
        let r = rad[p - 1];
        let i1 = i / r;
        let d = i % r;
        let pr = prodr(rad, p - 1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, r);
        vstd::arithmetic::div_mod::lemma_mod_bound(i, r);
        assert(0 <= i1 < pr) by (nonlinear_arith) requires i == r * i1 + d, 0 <= d < r, 0 <= i < pr * r, r >= 1;
        lemma_enc_dec(i1, rad, p - 1);
        let ds = dec(i, rad, p);
        assert(ds.drop_last() =~= dec(i1, rad, p - 1));
        assert(ds.last() == d);
        assert(digits_ok(ds, rad)) by {
            assert forall|q: int| 0 <= q < ds.len() implies 0 <= #[trigger] ds[q] < rad[q] by {
                if q < p - 1 {
                    assert(ds[q] == dec(i1, rad, p - 1)[q]);
                }
            }
        }
        assert(enc(ds, rad) == i1 * r + d);
    }
}

// =========================================================================================== chunk semantics

pub open spec fn idv(ids: Seq<Vec<u32>>) -> Seq<Seq<u32>> {
    ids.map_values(|v: Vec<u32>| v@)
}

pub open spec fn ids_ok(ids: Seq<Seq<u32>>, n: int) -> bool {
    forall|k: int| 0 <= k < ids.len() ==> (#[trigger] ids[k]).len() == n
}

pub open spec fn rtup(ids: Seq<Seq<u32>>, r: int) -> Seq<u32> {
    Seq::new(ids.len(), |k: int| ids[k][r])
}

pub open spec fn digits(sh: Shape, tup: Seq<u32>) -> Seq<int> {
    Seq::new(sh.keys@.len(), |p: int| kd(sh, p, tup)->Some_0)
}

pub open spec fn alldig(sh: Shape, tup: Seq<u32>) -> bool {
    forall|p: int| 0 <= p < sh.keys@.len() ==> #[trigger] kd(sh, p, tup) is Some
}

pub open spec fn gidx(sh: Shape, tup: Seq<u32>) -> Option<int> {
    if alldig(sh, tup) { Some(enc(digits(sh, tup), rads(sh))) } else { None }
}

pub open spec fn colnull(ne: NExpr, tup: Seq<u32>) -> bool {
    match ne {
        NExpr::Col { k, col, len } => k < tup.len() && tup[k as int] == NULL_ID,
        _ => false,
    }
}

pub open spec fn anull(sh: Shape, j: int, tup: Seq<u32>) -> bool {
    sh.anul@[j] && colnull(sh.exprs@[j], tup)
}

pub open spec fn rfull(ids: Seq<Seq<u32>>, r: int) -> bool {
    forall|k: int| 0 <= k < ids.len() ==> #[trigger] ids[k][r] != NULL_ID
}

/// Row `r` is accumulated: NULL padding only where the shape allows it, a group index, and every aggregate
/// argument (or a NULL one).
pub open spec fn rgood(sh: Shape, ids: Seq<Seq<u32>>, r: int) -> bool {
    &&& sh.nulls || rfull(ids, r)
    &&& gidx(sh, rtup(ids, r)) is Some
    &&& forall|j: int| 0 <= j < sh.na ==> anull(sh, j, rtup(ids, r)) || #[trigger] nx_spec(sh.exprs@[j], rtup(ids, r)) is Some
}

pub open spec fn rval(sh: Shape, ids: Seq<Seq<u32>>, j: int, r: int) -> int {
    nx_spec(sh.exprs@[j], rtup(ids, r))->Some_0
}

pub open spec fn ing(sh: Shape, ids: Seq<Seq<u32>>, i: int, r: int) -> bool {
    gidx(sh, rtup(ids, r)) == Some(i)
}

pub open spec fn ingv(sh: Shape, ids: Seq<Seq<u32>>, j: int, i: int, r: int) -> bool {
    ing(sh, ids, i, r) && !anull(sh, j, rtup(ids, r))
}

pub open spec fn gcount(sh: Shape, ids: Seq<Seq<u32>>, i: int, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi <= lo { 0 } else {
        gcount(sh, ids, i, lo, hi - 1) + if ing(sh, ids, i, hi - 1) { 1int } else { 0int }
    }
}

pub open spec fn gnn(sh: Shape, ids: Seq<Seq<u32>>, j: int, i: int, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi <= lo { 0 } else {
        gnn(sh, ids, j, i, lo, hi - 1) + if ingv(sh, ids, j, i, hi - 1) { 1int } else { 0int }
    }
}

/// One accumulation step of `op` (`first`: the group had no non-NULL argument yet).
pub open spec fn astep(op: u8, first: bool, prev: int, x: int) -> int {
    if op == 1 { prev + x }
    else if op == 2 { if first || x < prev { x } else { prev } }
    else if op == 3 { if first || x > prev { x } else { prev } }
    else { prev }
}

/// Two accumulations of `op` over `c1` and `c2` non-NULL arguments, merged.
pub open spec fn amerge(op: u8, c1: int, a1: int, c2: int, a2: int) -> int {
    if op == 1 { a1 + a2 }
    else if op == 2 || op == 3 {
        if c2 == 0 { a1 } else if c1 == 0 { a2 }
        else if op == 2 { if a2 < a1 { a2 } else { a1 } }
        else { if a2 > a1 { a2 } else { a1 } }
    } else { a1 }
}

pub open spec fn gacc(sh: Shape, ids: Seq<Seq<u32>>, j: int, i: int, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi <= lo { 0 } else {
        let prev = gacc(sh, ids, j, i, lo, hi - 1);
        if ingv(sh, ids, j, i, hi - 1) {
            astep(sh.ops@[j], gnn(sh, ids, j, i, lo, hi - 1) == 0, prev, rval(sh, ids, j, hi - 1))
        } else { prev }
    }
}

pub open spec fn cix(i: int, j: int, na: int) -> int {
    i * na + j
}

pub proof fn lemma_cix(ng: int, na: int)
    requires 0 <= ng, 0 <= na,
    ensures
        forall|i: int, j: int| 0 <= i < ng && 0 <= j < na ==> 0 <= #[trigger] cix(i, j, na) < ng * na,
        forall|i1: int, j1: int, i2: int, j2: int| 0 <= i1 && 0 <= i2 && 0 <= j1 < na && 0 <= j2 < na
            && #[trigger] cix(i1, j1, na) == #[trigger] cix(i2, j2, na) ==> i1 == i2 && j1 == j2,
{
    assert forall|i: int, j: int| 0 <= i < ng && 0 <= j < na implies 0 <= #[trigger] cix(i, j, na) < ng * na by {
        lemma_grid(i, j, na, ng);
    }
    assert forall|i1: int, j1: int, i2: int, j2: int| 0 <= i1 && 0 <= i2 && 0 <= j1 < na && 0 <= j2 < na
        && #[trigger] cix(i1, j1, na) == #[trigger] cix(i2, j2, na) implies i1 == i2 && j1 == j2 by {
        lemma_grid_inj(i1, j1, i2, j2, na);
    }
}

pub proof fn lemma_row_base(g: int, ng: int, na: int)
    requires 0 <= g < ng, 0 <= na,
    ensures 0 <= g * na, g * na + na <= ng * na,
{
    assert(0 <= g * na) by (nonlinear_arith) requires 0 <= g, 0 <= na;
    assert(g * na + na <= ng * na) by (nonlinear_arith) requires 0 <= g < ng, 0 <= na;
}

pub open spec fn nnlen(sh: Shape, w: int) -> int {
    if sh.vc { w * sh.na } else { 0 }
}

/// Entry `t` of the arrays holds dense group `i` over rows `lo .. hi`: its row count, accumulators and (`vc`)
/// non-NULL counts.
pub open spec fn cells_at(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>,
    t: int, i: int) -> bool {
    &&& cnt[t] as int == gcount(sh, ids, i, lo, hi)
    &&& forall|j: int| 0 <= j < sh.na ==> #[trigger] acc[cix(t, j, sh.na as int)] as int == gacc(sh, ids, j, i, lo, hi)
    &&& sh.vc ==> forall|j: int| 0 <= j < sh.na ==> #[trigger] nn[cix(t, j, sh.na as int)] as int == gnn(sh, ids, j, i, lo, hi)
}

pub open spec fn inwin(sh: Shape, ids: Seq<Seq<u32>>, r: int, gb: int, w: int) -> bool {
    gb <= gidx(sh, rtup(ids, r))->Some_0 < gb + w
}

/// Arrays over the window of dense groups `gb .. gb + w`: every row of `lo .. hi` accumulated and inside the
/// window, entry `t` holding group `gb + t`.
pub open spec fn arr_ok(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, gb: int, w: int, cnt: Seq<i64>, acc: Seq<i128>,
    nn: Seq<i64>) -> bool {
    &&& 0 <= gb
    &&& 1 <= w
    &&& gb + w <= sh.ng
    &&& cnt.len() == w
    &&& acc.len() == w * sh.na
    &&& nn.len() == nnlen(sh, w)
    &&& forall|r: int| lo <= r < hi ==> #[trigger] rgood(sh, ids, r)
    &&& forall|r: int| lo <= r < hi ==> #[trigger] inwin(sh, ids, r, gb, w)
    &&& forall|t: int| 0 <= t < w ==> #[trigger] cells_at(sh, ids, lo, hi, cnt, acc, nn, t, gb + t)
}

pub open spec fn listed(pos: Seq<usize>, m: int, i: int) -> bool {
    exists|o: int| 0 <= o < m && #[trigger] pos[o] as int == i
}

/// The compact form of rows `lo .. hi`: the first `m` entries hold, in increasing order, exactly the groups with
/// rows.
pub open spec fn cmp_ok(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, pos: Seq<usize>, cnt: Seq<i64>, acc: Seq<i128>,
    nn: Seq<i64>, m: int) -> bool {
    &&& 0 <= m <= pos.len()
    &&& m <= cnt.len()
    &&& m * sh.na <= acc.len()
    &&& nnlen(sh, m) <= nn.len()
    &&& forall|r: int| lo <= r < hi ==> #[trigger] rgood(sh, ids, r)
    &&& forall|o: int| 0 <= o < m ==> (#[trigger] pos[o] as int) < sh.ng && cnt[o] > 0
    &&& forall|o1: int, o2: int| 0 <= o1 < o2 < m ==> pos[o1] < pos[o2]
    &&& forall|o: int| 0 <= o < m ==> #[trigger] cells_at(sh, ids, lo, hi, cnt, acc, nn, o, pos[o] as int)
    &&& forall|i: int| 0 <= i < sh.ng && #[trigger] gcount(sh, ids, i, lo, hi) > 0 ==> listed(pos, m, i)
}

pub open spec fn cmp_exact(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, pos: Seq<usize>, cnt: Seq<i64>,
    acc: Seq<i128>, nn: Seq<i64>) -> bool {
    &&& cmp_ok(sh, ids, lo, hi, pos, cnt, acc, nn, pos.len() as int)
    &&& cnt.len() == pos.len()
    &&& acc.len() == pos.len() * sh.na
    &&& nn.len() == nnlen(sh, pos.len() as int)
}

pub proof fn lemma_gcount_nonneg(sh: Shape, ids: Seq<Seq<u32>>, i: int, lo: int, hi: int)
    ensures 0 <= gcount(sh, ids, i, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_gcount_nonneg(sh, ids, i, lo, hi - 1);
    }
}

pub proof fn lemma_gnn_bounds(sh: Shape, ids: Seq<Seq<u32>>, j: int, i: int, lo: int, hi: int)
    ensures 0 <= gnn(sh, ids, j, i, lo, hi) <= gcount(sh, ids, i, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_gnn_bounds(sh, ids, j, i, lo, hi - 1);
    }
}

pub proof fn lemma_gnn_full(sh: Shape, ids: Seq<Seq<u32>>, j: int, i: int, lo: int, hi: int)
    requires !sh.anul@[j],
    ensures gnn(sh, ids, j, i, lo, hi) == gcount(sh, ids, i, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_gnn_full(sh, ids, j, i, lo, hi - 1);
    }
}

pub proof fn lemma_gnn_zero(sh: Shape, ids: Seq<Seq<u32>>, j: int, i: int, lo: int, hi: int)
    requires gnn(sh, ids, j, i, lo, hi) == 0,
    ensures gacc(sh, ids, j, i, lo, hi) == 0,
    decreases hi - lo,
{
    if hi > lo {
        lemma_gnn_bounds(sh, ids, j, i, lo, hi - 1);
        lemma_gnn_zero(sh, ids, j, i, lo, hi - 1);
    }
}

pub proof fn lemma_gacc_none(sh: Shape, ids: Seq<Seq<u32>>, j: int, i: int, lo: int, hi: int)
    requires !(sh.ops@[j] == 1 || sh.ops@[j] == 2 || sh.ops@[j] == 3),
    ensures gacc(sh, ids, j, i, lo, hi) == 0,
    decreases hi - lo,
{
    if hi > lo {
        lemma_gacc_none(sh, ids, j, i, lo, hi - 1);
    }
}

pub proof fn lemma_gzero(sh: Shape, ids: Seq<Seq<u32>>, j: int, i: int, lo: int, hi: int)
    requires gcount(sh, ids, i, lo, hi) == 0,
    ensures gnn(sh, ids, j, i, lo, hi) == 0, gacc(sh, ids, j, i, lo, hi) == 0,
{
    lemma_gnn_bounds(sh, ids, j, i, lo, hi);
    lemma_gnn_zero(sh, ids, j, i, lo, hi);
}

pub proof fn lemma_merge(sh: Shape, ids: Seq<Seq<u32>>, j: int, i: int, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi,
    ensures
        gcount(sh, ids, i, lo, hi) == gcount(sh, ids, i, lo, mid) + gcount(sh, ids, i, mid, hi),
        gnn(sh, ids, j, i, lo, hi) == gnn(sh, ids, j, i, lo, mid) + gnn(sh, ids, j, i, mid, hi),
        gacc(sh, ids, j, i, lo, hi) == amerge(sh.ops@[j], gnn(sh, ids, j, i, lo, mid), gacc(sh, ids, j, i, lo, mid),
            gnn(sh, ids, j, i, mid, hi), gacc(sh, ids, j, i, mid, hi)),
    decreases hi - mid,
{
    if hi > mid {
        lemma_merge(sh, ids, j, i, lo, mid, hi - 1);
        lemma_gnn_bounds(sh, ids, j, i, lo, mid);
        lemma_gnn_bounds(sh, ids, j, i, mid, hi - 1);
    }
}

pub proof fn lemma_merge_left0(sh: Shape, ids: Seq<Seq<u32>>, j: int, i: int, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi, gcount(sh, ids, i, lo, mid) == 0,
    ensures
        gcount(sh, ids, i, lo, hi) == gcount(sh, ids, i, mid, hi),
        gnn(sh, ids, j, i, lo, hi) == gnn(sh, ids, j, i, mid, hi),
        gacc(sh, ids, j, i, lo, hi) == gacc(sh, ids, j, i, mid, hi),
{
    lemma_merge(sh, ids, j, i, lo, mid, hi);
    lemma_gzero(sh, ids, j, i, lo, mid);
    if gnn(sh, ids, j, i, mid, hi) == 0 {
        lemma_gnn_zero(sh, ids, j, i, mid, hi);
    }
    if !(sh.ops@[j] == 1 || sh.ops@[j] == 2 || sh.ops@[j] == 3) {
        lemma_gacc_none(sh, ids, j, i, mid, hi);
    }
}

pub proof fn lemma_merge_right0(sh: Shape, ids: Seq<Seq<u32>>, j: int, i: int, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi, gcount(sh, ids, i, mid, hi) == 0,
    ensures
        gcount(sh, ids, i, lo, hi) == gcount(sh, ids, i, lo, mid),
        gnn(sh, ids, j, i, lo, hi) == gnn(sh, ids, j, i, lo, mid),
        gacc(sh, ids, j, i, lo, hi) == gacc(sh, ids, j, i, lo, mid),
{
    lemma_merge(sh, ids, j, i, lo, mid, hi);
    lemma_gzero(sh, ids, j, i, mid, hi);
}

pub proof fn lemma_cells_left0(sh: Shape, ids: Seq<Seq<u32>>, lo: int, mid: int, hi: int, cnt: Seq<i64>, acc: Seq<i128>,
    nn: Seq<i64>, t: int, i: int)
    requires lo <= mid <= hi, gcount(sh, ids, i, lo, mid) == 0, cells_at(sh, ids, mid, hi, cnt, acc, nn, t, i),
    ensures cells_at(sh, ids, lo, hi, cnt, acc, nn, t, i),
{
    assert forall|j: int| 0 <= j < sh.na implies #[trigger] acc[cix(t, j, sh.na as int)] as int == gacc(sh, ids, j, i, lo, hi) by {
        lemma_merge_left0(sh, ids, j, i, lo, mid, hi);
    }
    if sh.vc {
        assert forall|j: int| 0 <= j < sh.na implies #[trigger] nn[cix(t, j, sh.na as int)] as int == gnn(sh, ids, j, i, lo, hi) by {
            lemma_merge_left0(sh, ids, j, i, lo, mid, hi);
        }
    }
    lemma_merge_left0(sh, ids, 0, i, lo, mid, hi);
}

pub proof fn lemma_cells_right0(sh: Shape, ids: Seq<Seq<u32>>, lo: int, mid: int, hi: int, cnt: Seq<i64>, acc: Seq<i128>,
    nn: Seq<i64>, t: int, i: int)
    requires lo <= mid <= hi, gcount(sh, ids, i, mid, hi) == 0, cells_at(sh, ids, lo, mid, cnt, acc, nn, t, i),
    ensures cells_at(sh, ids, lo, hi, cnt, acc, nn, t, i),
{
    assert forall|j: int| 0 <= j < sh.na implies #[trigger] acc[cix(t, j, sh.na as int)] as int == gacc(sh, ids, j, i, lo, hi) by {
        lemma_merge_right0(sh, ids, j, i, lo, mid, hi);
    }
    if sh.vc {
        assert forall|j: int| 0 <= j < sh.na implies #[trigger] nn[cix(t, j, sh.na as int)] as int == gnn(sh, ids, j, i, lo, hi) by {
            lemma_merge_right0(sh, ids, j, i, lo, mid, hi);
        }
    }
    lemma_merge_right0(sh, ids, 0, i, lo, mid, hi);
}

pub proof fn lemma_gcount_witness(sh: Shape, ids: Seq<Seq<u32>>, i: int, lo: int, hi: int) -> (q: int)
    requires gcount(sh, ids, i, lo, hi) > 0,
    ensures lo <= q < hi, gidx(sh, rtup(ids, q)) == Some(i),
    decreases hi - lo,
{
    if ing(sh, ids, i, hi - 1) {
        hi - 1
    } else {
        lemma_gcount_witness(sh, ids, i, lo, hi - 1)
    }
}

pub proof fn lemma_gcount_pos(sh: Shape, ids: Seq<Seq<u32>>, i: int, lo: int, hi: int, q: int)
    requires lo <= q < hi, gidx(sh, rtup(ids, q)) == Some(i),
    ensures gcount(sh, ids, i, lo, hi) > 0,
    decreases hi - lo,
{
    lemma_gcount_nonneg(sh, ids, i, lo, hi - 1);
    if q < hi - 1 {
        lemma_gcount_pos(sh, ids, i, lo, hi - 1, q);
    }
}

pub proof fn lemma_window_zero(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, gb: int, w: int, i: int)
    requires
        forall|r: int| lo <= r < hi ==> #[trigger] rgood(sh, ids, r),
        forall|r: int| lo <= r < hi ==> #[trigger] inwin(sh, ids, r, gb, w),
        !(gb <= i < gb + w),
    ensures gcount(sh, ids, i, lo, hi) == 0,
{
    lemma_gcount_nonneg(sh, ids, i, lo, hi);
    if gcount(sh, ids, i, lo, hi) > 0 {
        let q = lemma_gcount_witness(sh, ids, i, lo, hi);
        assert(rgood(sh, ids, q));
        assert(inwin(sh, ids, q, gb, w));
    }
}

pub proof fn lemma_arr_empty(sh: Shape, ids: Seq<Seq<u32>>, lo: int, gb: int, w: int, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>)
    requires
        0 <= gb, 1 <= w, gb + w <= sh.ng,
        cnt.len() == w,
        acc.len() == w * sh.na,
        nn.len() == nnlen(sh, w),
        forall|i: int| 0 <= i < cnt.len() ==> #[trigger] cnt[i] == 0,
        forall|c: int| 0 <= c < acc.len() ==> #[trigger] acc[c] == 0,
        forall|c: int| 0 <= c < nn.len() ==> #[trigger] nn[c] == 0,
    ensures arr_ok(sh, ids, lo, lo, gb, w, cnt, acc, nn),
{
    lemma_cix(w, sh.na as int);
    assert forall|t: int| 0 <= t < w implies #[trigger] cells_at(sh, ids, lo, lo, cnt, acc, nn, t, gb + t) by {
        assert forall|j: int| 0 <= j < sh.na implies #[trigger] acc[cix(t, j, sh.na as int)] as int == gacc(sh, ids, j, gb + t, lo, lo) by {
            assert(acc[cix(t, j, sh.na as int)] == 0);
        }
        if sh.vc {
            assert forall|j: int| 0 <= j < sh.na implies #[trigger] nn[cix(t, j, sh.na as int)] as int == gnn(sh, ids, j, gb + t, lo, lo) by {
                assert(nn[cix(t, j, sh.na as int)] == 0);
            }
        }
    }
}

// =========================================================================================== compiled expressions, fast

fn sub_ck(x: i128, y: i128) -> (r: Option<i128>)
    ensures r matches Some(z) ==> z as int == x as int - y as int,
    no_unwind
{
    if y >= 0 { if x >= i128::MIN + y { Some(x - y) } else { None } } else { if x <= i128::MAX + y { Some(x - y) } else { None } }
}

/// `x * y` when it fits `i128`: one multiplication when both factors fit 64 bits, else a checked one.
fn mul_fast(x: i128, y: i128) -> (r: Option<i128>)
    ensures r matches Some(z) ==> z as int == x as int * y as int,
    no_unwind
{
    if -0x8000_0000_0000_0000i128 <= x && x <= 0x7fff_ffff_ffff_ffffi128
        && -0x8000_0000_0000_0000i128 <= y && y <= 0x7fff_ffff_ffff_ffffi128 {
        proof {
            lemma_abs_prod(x as int, y as int);
            assert(abs(x as int) <= 0x8000_0000_0000_0000);
            assert(abs(y as int) <= 0x8000_0000_0000_0000);
            let (a, b) = (abs(x as int), abs(y as int));
            assert(a * b <= 0x8000_0000_0000_0000 * 0x8000_0000_0000_0000) by (nonlinear_arith)
                requires 0 <= a <= 0x8000_0000_0000_0000, 0 <= b <= 0x8000_0000_0000_0000;
        }
        return Some(x * y);
    }
    if x == 0 || y == 0 {
        proof { vstd::arithmetic::mul::lemma_mul_by_zero_is_zero(x as int); vstd::arithmetic::mul::lemma_mul_by_zero_is_zero(y as int); }
        return Some(0);
    }
    let ax: u128 = if x >= 0 { x as u128 } else { (-(x + 1)) as u128 + 1 };
    let ay: u128 = if y >= 0 { y as u128 } else { (-(y + 1)) as u128 + 1 };
    let neg = (x < 0) != (y < 0);
    let lim: u128 = if neg { 0x8000_0000_0000_0000_0000_0000_0000_0000u128 } else { 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 };
    if ax > lim / ay {
        return None;
    }
    proof {
        assert(ax as int * ay as int <= lim as int) by (nonlinear_arith)
            requires ax as int <= (lim as int) / (ay as int), ay > 0;
        lemma_abs_prod(x as int, y as int);
    }
    let p: u128 = ax * ay;
    if neg {
        if p == 0x8000_0000_0000_0000_0000_0000_0000_0000u128 {
            Some(i128::MIN)
        } else {
            Some(-(p as i128))
        }
    } else {
        Some(p as i128)
    }
}

/// `compiled_expressions::nx_eval` with cheaper multiplications (`None` may also stand for a value it does not compute).
pub fn fx_eval(e: &NExpr, tup: &Vec<u32>) -> (r: Option<i128>)
    requires nx_wf(*e),
    ensures r matches Some(c) ==> nx_spec(*e, tup@) == Some(c as int),
    decreases e,
    no_unwind
{
    match e {
        NExpr::Col { k, col, len } => {
            if *k >= tup.len() {
                return None;
            }
            let id = tup[*k] as usize;
            if id >= *len {
                return None;
            }
            match col {
                NCol::I32(v) => Some(v[id] as i128),
                NCol::I64(v) => Some(v[id] as i128),
                NCol::N(v) => Some(v[id]),
            }
        },
        NExpr::Const(c) => Some(*c),
        NExpr::Add(a, b) => {
            let x = fx_eval(a, tup)?;
            let y = fx_eval(b, tup)?;
            add_ck(x, y)
        },
        NExpr::Sub(a, b) => {
            let x = fx_eval(a, tup)?;
            let y = fx_eval(b, tup)?;
            sub_ck(x, y)
        },
        NExpr::Mul(a, b) => {
            let x = fx_eval(a, tup)?;
            let y = fx_eval(b, tup)?;
            mul_fast(x, y)
        },
        NExpr::Neg(a) => {
            let x = fx_eval(a, tup)?;
            sub_ck(0, x)
        },
        NExpr::Scale(a, f) => {
            let x = fx_eval(a, tup)?;
            if *f == 1 {
                Some(x)
            } else {
                mul_fast(x, *f)
            }
        },
        NExpr::IntCheck(a, kind) => {
            let x = fx_eval(a, tup)?;
            if int_range_ck(*kind, x) { Some(x) } else { None }
        },
    }
}

pub fn astep_exec(op: u8, first: bool, prev: i128, x: i128) -> (r: Option<i128>)
    ensures r matches Some(z) ==> z as int == astep(op, first, prev as int, x as int),
    no_unwind
{
    if op == 1 {
        add_ck(prev, x)
    } else if op == 2 {
        if first || x < prev { Some(x) } else { Some(prev) }
    } else if op == 3 {
        if first || x > prev { Some(x) } else { Some(prev) }
    } else {
        Some(prev)
    }
}

pub fn amerge_exec(op: u8, c1: i64, a1: i128, c2: i64, a2: i128) -> (r: Option<i128>)
    ensures r matches Some(z) ==> z as int == amerge(op, c1 as int, a1 as int, c2 as int, a2 as int),
    no_unwind
{
    if op == 1 {
        add_ck(a1, a2)
    } else if op == 2 || op == 3 {
        if c2 == 0 { Some(a1) } else if c1 == 0 { Some(a2) }
        else if op == 2 { if a2 < a1 { Some(a2) } else { Some(a1) } }
        else { if a2 > a1 { Some(a2) } else { Some(a1) } }
    } else {
        Some(a1)
    }
}


// =========================================================================================== row accumulation (no_unwind)

fn add_ck(x: i128, y: i128) -> (r: Option<i128>)
    ensures r matches Some(z) ==> z as int == x as int + y as int,
    no_unwind
{
    if y >= 0 { if x <= i128::MAX - y { Some(x + y) } else { None } } else { if x >= i128::MIN - y { Some(x + y) } else { None } }
}

#[inline(always)]
fn key_digit_id(kc: &KeyCol, rad: usize, id: u32, Ghost(tup): Ghost<Seq<u32>>) -> (r: Option<usize>)
    requires kc_wf(*kc), rad <= MAX_SPACE, kc_k(*kc) < tup.len(), tup[kc_k(*kc) as int] == id,
    ensures
        match r {
            Some(d) => kdigit(*kc, rad as int, tup) == Some(d as int),
            None => kdigit(*kc, rad as int, tup) is None,
        },
    no_unwind
{
    let i = id as usize;
    match kc {
        KeyCol::Dict { k, codes, len } => {
            if i >= *len {
                return None;
            }
            let d = codes[i] as usize;
            if d < rad { Some(d) } else { None }
        },
        KeyCol::I32 { k, v, len, lo } => {
            if i >= *len {
                return None;
            }
            let x = v[i] as i128 - *lo as i128;
            if 0 <= x && x < rad as i128 { Some(x as usize) } else { None }
        },
        KeyCol::I64 { k, w, len, lo } => {
            if i >= *len {
                return None;
            }
            let x = w[i] as i128 - *lo as i128;
            if 0 <= x && x < rad as i128 { Some(x as usize) } else { None }
        },
        KeyCol::Rid { k, len } => {
            if i >= *len || i >= rad {
                return None;
            }
            Some(i)
        },
        KeyCol::C16 { k, codes, len } => {
            if i >= *len {
                return None;
            }
            let d = codes[i] as usize;
            if d < rad { Some(d) } else { None }
        },
        KeyCol::C32 { k, codes, len } => {
            if i >= *len {
                return None;
            }
            let d = codes[i] as usize;
            if d < rad { Some(d) } else { None }
        },
    }
}

pub fn kc_input(kc: &KeyCol) -> (k: usize)
    ensures k == kc_k(*kc),
    no_unwind
{
    match kc {
        KeyCol::Dict { k, .. } => *k,
        KeyCol::I32 { k, .. } => *k,
        KeyCol::I64 { k, .. } => *k,
        KeyCol::Rid { k, .. } => *k,
        KeyCol::C16 { k, .. } => *k,
        KeyCol::C32 { k, .. } => *k,
    }
}

pub proof fn lemma_radix_bound(sh: Shape, p: int)
    requires shape_wf(sh), 0 <= p < sh.keys@.len(),
    ensures 1 <= rads(sh)[p] <= sh.ng,
{
    let rad = rads(sh);
    let nk = sh.keys@.len() as int;
    lemma_prodr_mono(rad, p + 1, nk);
    lemma_prodr_mono(rad, p, nk);
    let a = prodr(rad, p);
    let r = rad[p];
    assert(r <= a * r) by (nonlinear_arith) requires a >= 1, r >= 1;
}

proof fn lemma_kd_range(sh: Shape, p: int, tup: Seq<u32>)
    requires shape_wf(sh), 0 <= p < sh.keys@.len(), kd(sh, p, tup) is Some,
    ensures 0 <= kd(sh, p, tup)->Some_0 < rads(sh)[p],
{
    assert(rads(sh)[p] >= 1);
}

#[inline(always)]
pub fn key_dig_id(sh: &Shape, p: usize, id: u32, Ghost(tup): Ghost<Seq<u32>>) -> (r: Option<usize>)
    requires shape_wf(*sh), p < sh.keys@.len(), kc_k(sh.keys@[p as int]) < tup.len(), tup[kc_k(sh.keys@[p as int]) as int] == id,
    ensures
        match r {
            Some(d) => kd(*sh, p as int, tup) == Some(d as int),
            None => kd(*sh, p as int, tup) is None,
        },
    no_unwind
{
    let r = sh.radix[p];
    proof {
        lemma_radix_bound(*sh, p as int);
        assert(rads(*sh)[p as int] == r as int);
        assert(kc_wf(sh.keys@[p as int]));
    }
    let kc = &sh.keys[p];
    if sh.knul[p] {
        if id == NULL_ID {
            return Some(r - 1);
        }
        key_digit_id(kc, r - 1, id, Ghost(tup))
    } else {
        key_digit_id(kc, r, id, Ghost(tup))
    }
}

pub open spec fn gpre(sh: Shape, tup: Seq<u32>, p: int, g: int) -> bool {
    &&& forall|q: int| 0 <= q < p ==> #[trigger] kd(sh, q, tup) is Some
    &&& g == enc(digits(sh, tup).take(p), rads(sh))
    &&& 0 <= g < prodr(rads(sh), p)
}

pub proof fn lemma_gpre0(sh: Shape, tup: Seq<u32>)
    ensures gpre(sh, tup, 0, 0),
{
    assert(digits(sh, tup).take(0) =~= Seq::<int>::empty());
}

pub proof fn lemma_gstep(sh: Shape, tup: Seq<u32>, p: int, g: int, d: int)
    requires
        shape_wf(sh),
        0 <= p < sh.keys@.len(),
        gpre(sh, tup, p, g),
        kd(sh, p, tup) == Some(d),
    ensures
        gpre(sh, tup, p + 1, g * rads(sh)[p] + d),
        0 <= g * rads(sh)[p] + d < sh.ng,
{
    let rad = rads(sh);
    let nk = sh.keys@.len() as int;
    let ds = digits(sh, tup);
    let r = rad[p];
    lemma_prodr_mono(rad, p + 1, nk);
    lemma_prodr_mono(rad, p, nk);
    lemma_kd_range(sh, p, tup);
    let a = prodr(rad, p);
    assert(0 <= g * r + d < a * r) by (nonlinear_arith) requires 0 <= g < a, 0 <= d < r;
    assert(ds[p] == d);
    assert(ds.take(p + 1).drop_last() =~= ds.take(p));
    assert forall|q: int| 0 <= q < p + 1 implies #[trigger] kd(sh, q, tup) is Some by {}
}

pub proof fn lemma_gfin(sh: Shape, tup: Seq<u32>, g: int)
    requires shape_wf(sh), gpre(sh, tup, sh.keys@.len() as int, g),
    ensures gidx(sh, tup) == Some(g), g < sh.ng,
{
    let ds = digits(sh, tup);
    assert(ds.take(sh.keys@.len() as int) =~= ds);
}

/// The dense group indices of tuples `b .. b + len` into `gix[0 .. len]`, key column by key column (`false`: a tuple
/// without one).
pub fn blk_groups(sh: &Shape, ids: &Vec<Vec<u32>>, b: usize, len: usize, gix: &mut Vec<usize>, Ghost(n): Ghost<int>) -> (ok: bool)
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), n),
        b + len <= n,
        len <= old(gix)@.len(),
    ensures
        final(gix)@.len() == old(gix)@.len(),
        ok ==> forall|t: int| 0 <= t < len ==> #[trigger] gidx(*sh, rtup(idv(ids@), b + t)) == Some(final(gix)@[t] as int)
            && final(gix)@[t] < sh.ng,
    no_unwind
{
    let ghost iv = idv(ids@);
    let ghost s = *sh;
    let nk = sh.keys.len();
    let nin = ids.len();
    let mut t: usize = 0;
    while t < len
        invariant
            t <= len,
            len <= gix@.len(),
            gix@.len() == old(gix)@.len(),
            forall|u: int| 0 <= u < t ==> #[trigger] gpre(s, rtup(iv, b + u), 0, gix@[u] as int),
        decreases len - t,
    {
        gix[t] = 0;
        proof {
            lemma_gpre0(s, rtup(iv, b + t));
        }
        t = t + 1;
    }
    let mut p: usize = 0;
    while p < nk
        invariant
            s == *sh,
            shape_wf(s),
            iv == idv(ids@),
            ids_ok(iv, n),
            b + len <= n,
            nk == s.keys@.len(),
            nin == ids@.len(),
            p <= nk,
            len <= gix@.len(),
            gix@.len() == old(gix)@.len(),
            forall|u: int| 0 <= u < len ==> #[trigger] gpre(s, rtup(iv, b + u), p as int, gix@[u] as int),
        decreases nk - p,
    {
        let k = kc_input(&sh.keys[p]);
        if k >= nin {
            return false;
        }
        let l = &ids[k];
        let ll = l.len();
        proof {
            assert(iv[k as int] == l@);
            assert(l@.len() == n);
        }
        let r = sh.radix[p];
        proof {
            assert(rads(s)[p as int] == r as int);
        }
        let mut t: usize = 0;
        while t < len
            invariant
                s == *sh,
                shape_wf(s),
                iv == idv(ids@),
                ids_ok(iv, n),
                b + len <= n,
                nk == s.keys@.len(),
                nin == ids@.len(),
                p < nk,
                k < nin,
                k == kc_k(s.keys@[p as int]),
                l@ == iv[k as int],
                l@.len() == n,
                ll == n,
                r as int == rads(s)[p as int],
                t <= len,
                len <= gix@.len(),
                gix@.len() == old(gix)@.len(),
                forall|u: int| 0 <= u < t ==> #[trigger] gpre(s, rtup(iv, b + u), p + 1, gix@[u] as int),
                forall|u: int| t <= u < len ==> #[trigger] gpre(s, rtup(iv, b + u), p as int, gix@[u] as int),
            decreases len - t,
        {
            let id = l[b + t];
            let ghost tup = rtup(iv, b + t);
            proof {
                assert(tup[k as int] == id);
            }
            let d = match key_dig_id(sh, p, id, Ghost(tup)) {
                Some(d) => d,
                None => {
                    return false;
                },
            };
            let g = gix[t];
            proof {
                assert(gpre(s, tup, p as int, g as int));
                lemma_gstep(s, tup, p as int, g as int, d as int);
                assert(g * r + d < s.ng);
            }
            gix[t] = g * r + d;
            t = t + 1;
        }
        p = p + 1;
    }
    proof {
        assert forall|t: int| 0 <= t < len implies #[trigger] gidx(s, rtup(iv, b + t)) == Some(gix@[t] as int)
            && gix@[t] < s.ng by {
            assert(gpre(s, rtup(iv, b + t), nk as int, gix@[t] as int));
            lemma_gfin(s, rtup(iv, b + t), gix@[t] as int);
        }
    }
    true
}

pub fn blk_full(ids: &Vec<Vec<u32>>, b: usize, len: usize, Ghost(n): Ghost<int>) -> (ok: bool)
    requires ids_ok(idv(ids@), n), b + len <= n,
    ensures ok ==> forall|t: int| 0 <= t < len ==> #[trigger] rfull(idv(ids@), b + t),
    no_unwind
{
    let ghost iv = idv(ids@);
    let m = ids.len();
    let mut k: usize = 0;
    while k < m
        invariant
            iv == idv(ids@),
            ids_ok(iv, n),
            b + len <= n,
            m == ids@.len(),
            k <= m,
            forall|q: int, u: int| 0 <= q < k && 0 <= u < len ==> #[trigger] iv[q][b + u] != NULL_ID,
        decreases m - k,
    {
        let l = &ids[k];
        let ll = l.len();
        proof {
            assert(iv[k as int] == l@);
            assert(l@.len() == n);
        }
        let mut t: usize = 0;
        while t < len
            invariant
                iv == idv(ids@),
                ll == n,
                b + len <= n,
                k < m,
                m == ids@.len(),
                l@ == iv[k as int],
                l@.len() == n,
                t <= len,
                forall|q: int, u: int| 0 <= q < k && 0 <= u < len ==> #[trigger] iv[q][b + u] != NULL_ID,
                forall|u: int| 0 <= u < t ==> #[trigger] iv[k as int][b + u] != NULL_ID,
            decreases len - t,
        {
            if l[b + t] == NULL_ID {
                return false;
            }
            t = t + 1;
        }
        proof {
            assert forall|q: int, u: int| 0 <= q < k + 1 && 0 <= u < len implies #[trigger] iv[q][b + u] != NULL_ID by {
                if q == k {
                    assert(iv[k as int][b + u] != NULL_ID);
                }
            }
        }
        k = k + 1;
    }
    proof {
        assert forall|t: int| 0 <= t < len implies #[trigger] rfull(iv, b + t) by {
            assert forall|q: int| 0 <= q < iv.len() implies #[trigger] iv[q][b + t] != NULL_ID by {
                assert(iv[q][b + t] != NULL_ID);
            }
        }
    }
    true
}

/// Tuple `r` of the id lists, into `tup` (`full`: no NULL-padded id).
pub fn fill_tup(ids: &Vec<Vec<u32>>, r: usize, tup: &mut Vec<u32>, Ghost(n): Ghost<int>) -> (full: bool)
    requires
        ids_ok(idv(ids@), n),
        r < n,
        old(tup)@.len() == ids@.len(),
    ensures
        final(tup)@ == rtup(idv(ids@), r as int),
        full == rfull(idv(ids@), r as int),
    no_unwind
{
    let m = ids.len();
    let mut full = true;
    let mut k: usize = 0;
    while k < m
        invariant
            m == ids@.len(),
            ids_ok(idv(ids@), n),
            r < n,
            k <= m,
            tup@.len() == m,
            forall|q: int| 0 <= q < k ==> #[trigger] tup@[q] == idv(ids@)[q][r as int],
            full == (forall|q: int| 0 <= q < k ==> #[trigger] idv(ids@)[q][r as int] != NULL_ID),
        decreases m - k,
    {
        proof {
            assert(idv(ids@)[k as int] == ids@[k as int]@);
            assert(idv(ids@)[k as int].len() == n);
        }
        let id = ids[k][r];
        if id == NULL_ID {
            full = false;
        }
        tup[k] = id;
        k = k + 1;
    }
    proof {
        assert(tup@ =~= rtup(idv(ids@), r as int));
    }
    full
}

/// The smallest and largest group index of rows `lo .. hi` (`(0, 0)` for no row; `None`: a row without one), block
/// by block.
fn chunk_range(sh: &Shape, ids: &Vec<Vec<u32>>, lo: usize, hi: usize, gix: &mut Vec<usize>) -> (r: Option<(usize, usize)>)
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), sh.n as int),
        lo <= hi <= sh.n,
        old(gix)@.len() == 1024,
    ensures
        final(gix)@.len() == 1024,
        r matches Some((a, b)) ==> a <= b < sh.ng,
    no_unwind
{
    let mut a: usize = 0;
    let mut z: usize = 0;
    let mut seen = false;
    let mut b: usize = lo;
    while b < hi
        invariant
            shape_wf(*sh),
            ids_ok(idv(ids@), sh.n as int),
            lo <= b <= hi,
            hi <= sh.n,
            gix@.len() == 1024,
            a <= z < sh.ng,
        decreases hi - b,
    {
        let len = if hi - b > BLK { BLK } else { hi - b };
        if !blk_groups(sh, ids, b, len, gix, Ghost(sh.n as int)) {
            return None;
        }
        proof {
            assert forall|u: int| 0 <= u < len implies #[trigger] gix@[u] < sh.ng by {
                assert(gidx(*sh, rtup(idv(ids@), b + u)) == Some(gix@[u] as int));
            }
        }
        let mut t: usize = 0;
        while t < len
            invariant
                shape_wf(*sh),
                len <= 1024,
                t <= len,
                gix@.len() == 1024,
                forall|u: int| 0 <= u < len ==> #[trigger] gix@[u] < sh.ng,
                a <= z < sh.ng,
            decreases len - t,
        {
            let g = gix[t];
            if !seen {
                a = g;
                z = g;
                seen = true;
            } else {
                if g < a {
                    a = g;
                }
                if g > z {
                    z = g;
                }
            }
            t = t + 1;
        }
        b = b + len;
    }
    Some((a, z))
}

// =========================================================================================== block evaluation (no_unwind)

/// Largest evaluation stack of one argument (values); a deeper argument is evaluated per tuple.
pub const SPAN_CAP: usize = 0x4000;

/// Largest number of aggregates of the parallel path (the argument buffers hold one block per aggregate).
pub const MAX_BLK_ARGS: usize = 256;

proof fn lemma_bin_parts(e: NExpr, op: u8, a: NExpr, c: NExpr)
    requires bin_of(e, op, a, c),
    ensures
        nx_wf(e) ==> nx_wf(a) && nx_wf(c),
        nx_span(a) + 1024 <= nx_span(e),
        nx_span(c) + 1024 <= nx_span(e),
        nx_span(a) >= 1024,
        nx_span(c) >= 1024,
{
    lemma_span_ge(a);
    lemma_span_ge(c);
}

pub open spec fn slots_ok(e: NExpr, iv: Seq<Seq<u32>>, b: int, len: int, s: Seq<i64>, base: int) -> bool {
    forall|t: int| 0 <= t < len ==> #[trigger] nx_spec(e, rtup(iv, b + t)) == Some(s[base + t] as int)
}

pub fn span_of(e: &NExpr) -> (r: usize)
    ensures r <= SPAN_CAP, r < SPAN_CAP ==> r as int == nx_span(*e),
    decreases e,
    no_unwind
{
    match e {
        NExpr::Col { k, col, len } => BLK,
        NExpr::Const(_) => BLK,
        NExpr::Add(a, b) => span2(span_of(a), span_of(b)),
        NExpr::Sub(a, b) => span2(span_of(a), span_of(b)),
        NExpr::Mul(a, b) => span2(span_of(a), span_of(b)),
        NExpr::Neg(a) => span_of(a),
        NExpr::Scale(a, _) => span_of(a),
        NExpr::IntCheck(a, _) => span_of(a),
    }
}

fn span2(x: usize, y: usize) -> (r: usize)
    requires x <= SPAN_CAP, y <= SPAN_CAP,
    ensures r <= SPAN_CAP, r < SPAN_CAP ==> x < SPAN_CAP && y < SPAN_CAP && r as int == 1024 + max2(x as int, y as int),
    no_unwind
{
    let m = if x >= y { x } else { y };
    if m >= SPAN_CAP - BLK { SPAN_CAP } else { BLK + m }
}

fn vv_loop(op: u8, stk: &mut Vec<i64>, base: usize, len: usize) -> (ok: bool)
    requires base + 1024 + len <= old(stk)@.len(), len <= 1024,
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < old(stk)@.len() && !(base <= x < base + len) ==> #[trigger] final(stk)@[x] == old(stk)@[x],
        ok ==> forall|t: int| 0 <= t < len ==> #[trigger] final(stk)@[base + t] as int
            == bop(op, old(stk)@[base + t] as int, old(stk)@[base + 1024 + t] as int),
    no_unwind
{
    let ghost s0 = stk@;
    let sl = stk.len();
    let mut t: usize = 0;
    while t < len
        invariant
            s0 == old(stk)@,
            sl == s0.len(),
            base + 1024 + len <= s0.len(),
            len <= 1024,
            t <= len,
            stk@.len() == s0.len(),
            forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] stk@[x] == s0[x],
            forall|u: int| 0 <= u < t ==> #[trigger] stk@[base + u] as int == bop(op, s0[base + u] as int, s0[base + 1024 + u] as int),
        decreases len - t,
    {
        let x = stk[base + t];
        let y = stk[base + BLK + t];
        match bop_ck(op, x, y) {
            Some(z) => {
                stk[base + t] = z;
            },
            None => {
                return false;
            },
        }
        t = t + 1;
    }
    true
}

/// `stk[base + t] = c op stk[base + t]` (`cfirst`) or `stk[base + t] op c`, for `t < len` (`false`: an overflow).
fn vc_loop(op: u8, stk: &mut Vec<i64>, base: usize, len: usize, c: i64, cfirst: bool) -> (ok: bool)
    requires base + len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < old(stk)@.len() && !(base <= x < base + len) ==> #[trigger] final(stk)@[x] == old(stk)@[x],
        ok ==> forall|t: int| 0 <= t < len ==> #[trigger] final(stk)@[base + t] as int
            == if cfirst { bop(op, c as int, old(stk)@[base + t] as int) } else { bop(op, old(stk)@[base + t] as int, c as int) },
    no_unwind
{
    let ghost s0 = stk@;
    let sl = stk.len();
    let mut t: usize = 0;
    while t < len
        invariant
            s0 == old(stk)@,
            sl == s0.len(),
            base + len <= s0.len(),
            t <= len,
            stk@.len() == s0.len(),
            forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] stk@[x] == s0[x],
            forall|u: int| 0 <= u < t ==> #[trigger] stk@[base + u] as int
                == if cfirst { bop(op, c as int, s0[base + u] as int) } else { bop(op, s0[base + u] as int, c as int) },
        decreases len - t,
    {
        let x = stk[base + t];
        let r = if cfirst { bop_ck(op, c, x) } else { bop_ck(op, x, c) };
        match r {
            Some(z) => {
                stk[base + t] = z;
            },
            None => {
                return false;
            },
        }
        t = t + 1;
    }
    true
}

fn chk_loop(kind: IntKind, stk: &Vec<i64>, base: usize, len: usize) -> (ok: bool)
    requires base + len <= stk@.len(),
    ensures ok ==> forall|t: int| 0 <= t < len ==> int_in_range(kind, #[trigger] stk@[base + t] as int),
    no_unwind
{
    let sl = stk.len();
    let mut t: usize = 0;
    while t < len
        invariant
            sl == stk@.len(),
            base + len <= stk@.len(),
            t <= len,
            forall|u: int| 0 <= u < t ==> int_in_range(kind, #[trigger] stk@[base + u] as int),
        decreases len - t,
    {
        if !int_range_ck(kind, stk[base + t] as i128) {
            return false;
        }
        t = t + 1;
    }
    true
}

/// The column values at ids `l[b .. b + len]` into `stk[base .. base + len]` (`false`: an id out of range, or a
/// value outside `i64`).
fn gather(col: &NCol, cl: usize, l: &Vec<u32>, b: usize, len: usize, stk: &mut Vec<i64>, base: usize) -> (ok: bool)
    requires cl == ncol_len(*col), b + len <= l@.len(), base + len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < old(stk)@.len() && !(base <= x < base + len) ==> #[trigger] final(stk)@[x] == old(stk)@[x],
        ok ==> forall|t: int| #![trigger final(stk)@[base + t]] #![trigger l@[b + t]] 0 <= t < len ==> (l@[b + t] as int) < cl
            && final(stk)@[base + t] as int == ncol_val(*col, l@[b + t] as int),
    no_unwind
{
    let ghost s0 = stk@;
    let sl = stk.len();
    let ll = l.len();
    let mut t: usize = 0;
    match col {
        NCol::I32(v) => {
            while t < len
                invariant
                    cl == v@.len(),
                    *col == NCol::I32(*v),
                    s0 == old(stk)@,
                    sl == s0.len(),
                    ll == l@.len(),
                    b + len <= l@.len(),
                    base + len <= s0.len(),
                    t <= len,
                    stk@.len() == s0.len(),
                    forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] stk@[x] == s0[x],
                    forall|u: int| #![trigger stk@[base + u]] #![trigger l@[b + u]] 0 <= u < t ==> (l@[b + u] as int) < cl
                        && stk@[base + u] as int == ncol_val(*col, l@[b + u] as int),
                decreases len - t,
            {
                let id = l[b + t] as usize;
                if id >= cl {
                    return false;
                }
                stk[base + t] = v[id] as i64;
                t = t + 1;
            }
        },
        NCol::I64(v) => {
            while t < len
                invariant
                    cl == v@.len(),
                    *col == NCol::I64(*v),
                    s0 == old(stk)@,
                    sl == s0.len(),
                    ll == l@.len(),
                    b + len <= l@.len(),
                    base + len <= s0.len(),
                    t <= len,
                    stk@.len() == s0.len(),
                    forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] stk@[x] == s0[x],
                    forall|u: int| #![trigger stk@[base + u]] #![trigger l@[b + u]] 0 <= u < t ==> (l@[b + u] as int) < cl
                        && stk@[base + u] as int == ncol_val(*col, l@[b + u] as int),
                decreases len - t,
            {
                let id = l[b + t] as usize;
                if id >= cl {
                    return false;
                }
                stk[base + t] = v[id];
                t = t + 1;
            }
        },
        NCol::N(v) => {
            while t < len
                invariant
                    cl == v@.len(),
                    *col == NCol::N(*v),
                    s0 == old(stk)@,
                    sl == s0.len(),
                    ll == l@.len(),
                    b + len <= l@.len(),
                    base + len <= s0.len(),
                    t <= len,
                    stk@.len() == s0.len(),
                    forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] stk@[x] == s0[x],
                    forall|u: int| #![trigger stk@[base + u]] #![trigger l@[b + u]] 0 <= u < t ==> (l@[b + u] as int) < cl
                        && stk@[base + u] as int == ncol_val(*col, l@[b + u] as int),
                decreases len - t,
            {
                let id = l[b + t] as usize;
                if id >= cl {
                    return false;
                }
                let y = v[id];
                if y < -0x8000_0000_0000_0000i128 || y > 0x7fff_ffff_ffff_ffffi128 {
                    return false;
                }
                stk[base + t] = y as i64;
                t = t + 1;
            }
        },
    }
    true
}

/// The value of `e` on tuples `b .. b + len` of the id lists, column-wise in `i64` into the slot
/// `stk[base .. base + len]`, the slots below `base` kept (`false`: an overflow, or a tuple without the value).
#[verifier::spinoff_prover]
pub fn blk_eval(e: &NExpr, ids: &Vec<Vec<u32>>, b: usize, len: usize, stk: &mut Vec<i64>, base: usize, Ghost(n): Ghost<int>)
    -> (ok: bool)
    requires
        nx_wf(*e),
        ids_ok(idv(ids@), n),
        b + len <= n,
        len <= 1024,
        base + nx_span(*e) <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> #[trigger] final(stk)@[x] == old(stk)@[x],
        ok ==> slots_ok(*e, idv(ids@), b as int, len as int, final(stk)@, base as int),
    decreases e, 1int,
    no_unwind
{
    let ghost iv = idv(ids@);
    proof {
        lemma_span_ge(*e);
    }
    match e {
        NExpr::Col { k, col, len: cl } => {
            if *k >= ids.len() {
                return false;
            }
            let l = &ids[*k];
            proof {
                assert(iv[*k as int] == l@);
                assert(l@.len() == n);
            }
            let ok = gather(col, *cl, l, b, len, stk, base);
            proof {
                if ok {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rtup(iv, b + t)) == Some(stk@[base + t] as int) by {
                        let tup = rtup(iv, b + t);
                        assert(tup[*k as int] == l@[b + t]);
                        assert(stk@[base + t] as int == ncol_val(*col, l@[b + t] as int));
                    }
                }
            }
            ok
        },
        NExpr::Const(c) => {
            if *c < -0x8000_0000_0000_0000i128 || *c > 0x7fff_ffff_ffff_ffffi128 {
                return false;
            }
            fill(stk, base, len, *c as i64);
            proof {
                assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rtup(iv, b + t)) == Some(stk@[base + t] as int) by {
                    assert(stk@[base + t] == *c as i64);
                }
            }
            true
        },
        NExpr::Add(a, c) => blk_bin(e, 0, a, c, ids, b, len, stk, base, Ghost(n)),
        NExpr::Sub(a, c) => blk_bin(e, 1, a, c, ids, b, len, stk, base, Ghost(n)),
        NExpr::Mul(a, c) => blk_bin(e, 2, a, c, ids, b, len, stk, base, Ghost(n)),
        NExpr::Neg(a) => {
            if !blk_eval(a, ids, b, len, stk, base, Ghost(n)) {
                return false;
            }
            let ghost s1 = stk@;
            let ok = vc_loop(1, stk, base, len, 0, true);
            proof {
                if ok {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rtup(iv, b + t)) == Some(stk@[base + t] as int) by {
                        assert(nx_spec(**a, rtup(iv, b + t)) == Some(s1[base + t] as int));
                        assert(stk@[base + t] as int == bop(1, 0, s1[base + t] as int));
                    }
                }
            }
            ok
        },
        NExpr::Scale(a, f) => {
            if !blk_eval(a, ids, b, len, stk, base, Ghost(n)) {
                return false;
            }
            let ghost s1 = stk@;
            if *f == 1 {
                proof {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rtup(iv, b + t)) == Some(stk@[base + t] as int) by {
                        let x = s1[base + t] as int;
                        assert(nx_spec(**a, rtup(iv, b + t)) == Some(x));
                        assert(x * (*f as int) == x) by (nonlinear_arith) requires *f == 1;
                    }
                }
                return true;
            }
            if *f < -0x8000_0000_0000_0000i128 || *f > 0x7fff_ffff_ffff_ffffi128 {
                return false;
            }
            let ok = vc_loop(2, stk, base, len, *f as i64, false);
            proof {
                if ok {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rtup(iv, b + t)) == Some(stk@[base + t] as int) by {
                        assert(nx_spec(**a, rtup(iv, b + t)) == Some(s1[base + t] as int));
                        assert(stk@[base + t] as int == bop(2, s1[base + t] as int, *f as int));
                    }
                }
            }
            ok
        },
        NExpr::IntCheck(a, kind) => {
            if !blk_eval(a, ids, b, len, stk, base, Ghost(n)) {
                return false;
            }
            let ok = chk_loop(*kind, stk, base, len);
            proof {
                if ok {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rtup(iv, b + t)) == Some(stk@[base + t] as int) by {
                        assert(nx_spec(**a, rtup(iv, b + t)) == Some(stk@[base + t] as int));
                        assert(int_in_range(*kind, stk@[base + t] as int));
                    }
                }
            }
            ok
        },
    }
}

/// The binary node `e` = `a op c` on the block: a constant operand applied in place, else the operands in this slot
/// and the one above it.
#[verifier::spinoff_prover]
fn blk_bin(e: &NExpr, op: u8, a: &NExpr, c: &NExpr, ids: &Vec<Vec<u32>>, b: usize, len: usize, stk: &mut Vec<i64>,
    base: usize, Ghost(n): Ghost<int>) -> (ok: bool)
    requires
        bin_of(*e, op, *a, *c),
        nx_wf(*e),
        ids_ok(idv(ids@), n),
        b + len <= n,
        len <= 1024,
        base + nx_span(*e) <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> #[trigger] final(stk)@[x] == old(stk)@[x],
        ok ==> slots_ok(*e, idv(ids@), b as int, len as int, final(stk)@, base as int),
    decreases e, 0int,
    no_unwind
{
    let ghost iv = idv(ids@);
    let ghost s0 = stk@;
    let _sl = stk.len();
    proof {
        lemma_bin_parts(*e, op, *a, *c);
    }
    match cval(c) {
        Some(k) => {
            if !blk_eval(a, ids, b, len, stk, base, Ghost(n)) {
                return false;
            }
            let ghost s1 = stk@;
            let ok = vc_loop(op, stk, base, len, k, false);
            proof {
                if ok {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rtup(iv, b + t)) == Some(stk@[base + t] as int) by {
                        let tup = rtup(iv, b + t);
                        assert(nx_spec(*a, rtup(iv, b + t)) == Some(s1[base + t] as int));
                        assert(nx_spec(*c, tup) == Some(k as int));
                        assert(stk@[base + t] as int == bop(op, s1[base + t] as int, k as int));
                        lemma_bin_val(*e, op, *a, *c, tup, s1[base + t] as int, k as int);
                    }
                }
            }
            return ok;
        },
        None => {},
    }
    match cval(a) {
        Some(k) => {
            if !blk_eval(c, ids, b, len, stk, base, Ghost(n)) {
                return false;
            }
            let ghost s1 = stk@;
            let ok = vc_loop(op, stk, base, len, k, true);
            proof {
                if ok {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rtup(iv, b + t)) == Some(stk@[base + t] as int) by {
                        let tup = rtup(iv, b + t);
                        assert(nx_spec(*c, rtup(iv, b + t)) == Some(s1[base + t] as int));
                        assert(nx_spec(*a, tup) == Some(k as int));
                        assert(stk@[base + t] as int == bop(op, k as int, s1[base + t] as int));
                        lemma_bin_val(*e, op, *a, *c, tup, k as int, s1[base + t] as int);
                    }
                }
            }
            return ok;
        },
        None => {},
    }
    if !blk_eval(a, ids, b, len, stk, base, Ghost(n)) {
        return false;
    }
    let ghost s1 = stk@;
    if !blk_eval(c, ids, b, len, stk, base + BLK, Ghost(n)) {
        return false;
    }
    let ghost s2 = stk@;
    let ok = vv_loop(op, stk, base, len);
    proof {
        if ok {
            assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rtup(iv, b + t)) == Some(stk@[base + t] as int) by {
                let tup = rtup(iv, b + t);
                assert(nx_spec(*a, rtup(iv, b + t)) == Some(s1[base + t] as int));
                assert(nx_spec(*c, rtup(iv, b + t)) == Some(s2[base + 1024 + t] as int));
                assert(s2[base + t] == s1[base + t]);
                assert(stk@[base + t] as int == bop(op, s2[base + t] as int, s2[base + 1024 + t] as int));
                lemma_bin_val(*e, op, *a, *c, tup, s1[base + t] as int, s2[base + 1024 + t] as int);
            }
        }
    }
    ok
}

/// The column values at ids `l[b .. b + len]` into `vals[vb .. vb + len]`, skipping NULL-padded ids (`false`: an id
/// out of range).
pub fn gather_vals(col: &NCol, cl: usize, l: &Vec<u32>, b: usize, len: usize, vals: &mut Vec<i128>, vb: usize) -> (ok: bool)
    requires cl == ncol_len(*col), b + len <= l@.len(), vb + len <= old(vals)@.len(),
    ensures
        final(vals)@.len() == old(vals)@.len(),
        forall|x: int| 0 <= x < old(vals)@.len() && !(vb <= x < vb + len) ==> #[trigger] final(vals)@[x] == old(vals)@[x],
        ok ==> forall|t: int| #![trigger final(vals)@[vb + t]] #![trigger l@[b + t]] 0 <= t < len ==> (l@[b + t] == NULL_ID ==> final(vals)@[vb + t] == 0)
            && (l@[b + t] != NULL_ID ==> (l@[b + t] as int) < cl && final(vals)@[vb + t] as int == ncol_val(*col, l@[b + t] as int)),
    no_unwind
{
    let ghost s0 = vals@;
    let sl = vals.len();
    let ll = l.len();
    let mut t: usize = 0;
    while t < len
        invariant
            s0 == old(vals)@,
            sl == s0.len(),
            ll == l@.len(),
            cl == ncol_len(*col),
            b + len <= l@.len(),
            vb + len <= s0.len(),
            t <= len,
            vals@.len() == s0.len(),
            forall|x: int| 0 <= x < s0.len() && !(vb <= x < vb + t) ==> #[trigger] vals@[x] == s0[x],
            forall|u: int| #![trigger vals@[vb + u]] #![trigger l@[b + u]] 0 <= u < t ==> (l@[b + u] == NULL_ID ==> vals@[vb + u] == 0)
                && (l@[b + u] != NULL_ID ==> (l@[b + u] as int) < cl && vals@[vb + u] as int == ncol_val(*col, l@[b + u] as int)),
        decreases len - t,
    {
        let id = l[b + t];
        if id == NULL_ID {
            vals[vb + t] = 0;
        } else {
            let i = id as usize;
            if i >= cl {
                return false;
            }
            let x: i128 = match col {
                NCol::I32(v) => v[i] as i128,
                NCol::I64(v) => v[i] as i128,
                NCol::N(v) => v[i],
            };
            vals[vb + t] = x;
        }
        t = t + 1;
    }
    true
}

/// The evaluation stack of the shape's arguments: the largest `nx_span` below `SPAN_CAP`.
pub fn stack_len(sh: &Shape) -> (r: usize)
    requires shape_wf(*sh),
    ensures r <= SPAN_CAP,
{
    let mut m: usize = 0;
    let mut j: usize = 0;
    while j < sh.na
        invariant m <= SPAN_CAP, shape_wf(*sh),
        decreases sh.na - j,
    {
        let s = span_of(&sh.exprs[j]);
        if s < SPAN_CAP && s > m {
            m = s;
        }
        j = j + 1;
    }
    m
}

/// The groups with rows of window arrays, compacted into the buffers: `m` entries in increasing group order.
#[verifier::spinoff_prover]
pub fn compact(sh: &Shape, cnt: &Vec<i64>, acc: &Vec<i128>, nn: &Vec<i64>, gb: usize, w: usize, pos: &mut Vec<usize>,
    ccnt: &mut Vec<i64>, cacc: &mut Vec<i128>, cnn: &mut Vec<i64>, Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(lo): Ghost<int>,
    Ghost(hi): Ghost<int>) -> (m: usize)
    requires
        shape_wf(*sh),
        arr_ok(*sh, ids, lo, hi, gb as int, w as int, cnt@, acc@, nn@),
        old(pos)@.len() == w,
        old(ccnt)@.len() == w,
        old(cacc)@.len() == w * sh.na,
        old(cnn)@.len() == nnlen(*sh, w as int),
    ensures
        final(pos)@.len() == w,
        final(ccnt)@.len() == w,
        final(cacc)@.len() == w * sh.na,
        final(cnn)@.len() == nnlen(*sh, w as int),
        m <= w,
        cmp_ok(*sh, ids, lo, hi, final(pos)@, final(ccnt)@, final(cacc)@, final(cnn)@, m as int),
    no_unwind
{
    let ghost s = *sh;
    let na = sh.na;
    let ghost nai = na as int;
    let vc = sh.vc;
    let tot = cacc.len();
    proof {
        lemma_cix(w as int, nai);
    }
    let mut m: usize = 0;
    let mut t: usize = 0;
    while t < w
        invariant
            tot == w * na,
            s == *sh,
            shape_wf(s),
            na == s.na,
            nai == na as int,
            vc == s.vc,
            arr_ok(s, ids, lo, hi, gb as int, w as int, cnt@, acc@, nn@),
            m <= t <= w,
            pos@.len() == w,
            ccnt@.len() == w,
            cacc@.len() == w * na,
            cnn@.len() == nnlen(s, w as int),
            forall|o: int| 0 <= o < m ==> gb <= (#[trigger] pos@[o] as int) < gb + t && ccnt@[o] > 0,
            forall|o1: int, o2: int| 0 <= o1 < o2 < m ==> pos@[o1] < pos@[o2],
            forall|o: int| 0 <= o < m ==> #[trigger] cells_at(s, ids, lo, hi, ccnt@, cacc@, cnn@, o, pos@[o] as int),
            forall|i: int| gb <= i < gb + t && #[trigger] gcount(s, ids, i, lo, hi) > 0 ==> listed(pos@, m as int, i),
        decreases w - t,
    {
        let c = cnt[t];
        proof {
            assert(cells_at(s, ids, lo, hi, cnt@, acc@, nn@, t as int, gb + t));
        }
        if c > 0 {
            proof {
                lemma_row_base(m as int, w as int, nai);
                lemma_row_base(t as int, w as int, nai);
            }
            let ghost p0 = pos@;
            let ghost k0 = ccnt@;
            let ghost u0 = cacc@;
            let ghost v0 = cnn@;
            pos[m] = gb + t;
            ccnt[m] = c;
            let mb = m * na;
            let tb = t * na;
            let mut j: usize = 0;
            while j < na
                invariant
                    tot == w * na,
                    s == *sh,
                    shape_wf(s),
                    na == s.na,
                    nai == na as int,
                    vc == s.vc,
                    arr_ok(s, ids, lo, hi, gb as int, w as int, cnt@, acc@, nn@),
                    m <= t < w,
                    mb == m * na,
                    tb == t * na,
                    mb + na <= w * na,
                    tb + na <= w * na,
                    j <= na,
                    cacc@.len() == w * na,
                    cnn@.len() == nnlen(s, w as int),
                    u0.len() == w * na,
                    v0.len() == nnlen(s, w as int),
                    forall|q: int| 0 <= q < j ==> #[trigger] cacc@[mb + q] == acc@[tb + q],
                    vc ==> forall|q: int| 0 <= q < j ==> #[trigger] cnn@[mb + q] == nn@[tb + q],
                    forall|x: int| 0 <= x < u0.len() && !(mb <= x < mb + j) ==> #[trigger] cacc@[x] == u0[x],
                    forall|x: int| 0 <= x < v0.len() && !(mb <= x < mb + j) ==> #[trigger] cnn@[x] == v0[x],
                decreases na - j,
            {
                let x = acc[tb + j];
                cacc[mb + j] = x;
                if vc {
                    let y = nn[tb + j];
                    cnn[mb + j] = y;
                }
                j = j + 1;
            }
            proof {
                let mi = m as int;
                let ti = t as int;
                let i = gb + t;
                assert(cells_at(s, ids, lo, hi, cnt@, acc@, nn@, ti, i));
                assert forall|q: int| 0 <= q < s.na implies #[trigger] cacc@[cix(mi, q, nai)] as int == gacc(s, ids, q, i, lo, hi) by {
                    assert(cix(mi, q, nai) == mb + q);
                    assert(cix(ti, q, nai) == tb + q);
                }
                if vc {
                    assert forall|q: int| 0 <= q < s.na implies #[trigger] cnn@[cix(mi, q, nai)] as int == gnn(s, ids, q, i, lo, hi) by {
                        assert(cix(mi, q, nai) == mb + q);
                        assert(cix(ti, q, nai) == tb + q);
                    }
                }
                assert(cells_at(s, ids, lo, hi, ccnt@, cacc@, cnn@, mi, pos@[mi] as int));
                assert forall|o: int| 0 <= o < mi implies #[trigger] cells_at(s, ids, lo, hi, ccnt@, cacc@, cnn@, o, pos@[o] as int) by {
                    assert(cells_at(s, ids, lo, hi, k0, u0, v0, o, p0[o] as int));
                    assert(pos@[o] == p0[o]);
                    assert forall|q: int| 0 <= q < s.na implies #[trigger] cacc@[cix(o, q, nai)] as int == gacc(s, ids, q, pos@[o] as int, lo, hi) by {
                        lemma_row_base(o, mi, nai);
                        assert(cacc@[cix(o, q, nai)] == u0[cix(o, q, nai)]);
                    }
                    if vc {
                        assert forall|q: int| 0 <= q < s.na implies #[trigger] cnn@[cix(o, q, nai)] as int == gnn(s, ids, q, pos@[o] as int, lo, hi) by {
                            lemma_row_base(o, mi, nai);
                            assert(cnn@[cix(o, q, nai)] == v0[cix(o, q, nai)]);
                        }
                    }
                }
                assert forall|ii: int| gb <= ii < gb + t + 1 && #[trigger] gcount(s, ids, ii, lo, hi) > 0 implies listed(pos@, mi + 1, ii) by {
                    if ii < gb + t {
                        assert(listed(p0, mi, ii));
                        let o = choose|o: int| 0 <= o < mi && #[trigger] p0[o] as int == ii;
                        assert(pos@[o] == p0[o]);
                    } else {
                        assert(pos@[mi] as int == ii);
                    }
                }
            }
            m = m + 1;
        } else {
            proof {
                assert forall|ii: int| gb <= ii < gb + t + 1 && #[trigger] gcount(s, ids, ii, lo, hi) > 0 implies listed(pos@, m as int, ii) by {
                    if ii == gb + t {
                        assert(cells_at(s, ids, lo, hi, cnt@, acc@, nn@, t as int, gb + t));
                    }
                }
            }
        }
        t = t + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < s.ng && #[trigger] gcount(s, ids, i, lo, hi) > 0 implies listed(pos@, m as int, i) by {
            if !(gb <= i < gb + w) {
                lemma_window_zero(s, ids, lo, hi, gb as int, w as int, i);
            }
        }
        assert(m * na <= w * na) by (nonlinear_arith) requires m <= w, na >= 0;
        assert forall|o: int| 0 <= o < m implies (#[trigger] pos@[o] as int) < s.ng && ccnt@[o] > 0 by {
            assert(gb <= pos@[o] < gb + w);
        }
    }
    m
}

/// Rows `lo .. hi` accumulated into zeroed window arrays and compacted into the buffers (`(m, true)`: `m` entries).
fn run_window(sh: &Shape, ids: &Vec<Vec<u32>>, lo: usize, hi: usize, gb: usize, w: usize, tup: &mut Vec<u32>,
    gix: &mut Vec<usize>, st: &mut Vec<usize>, stk: &mut Vec<i64>, vals: &mut Vec<i128>, cnt: &mut Vec<i64>, acc: &mut Vec<i128>,
    nn: &mut Vec<i64>, pos: &mut Vec<usize>, ccnt: &mut Vec<i64>, cacc: &mut Vec<i128>, cnn: &mut Vec<i64>) -> (r: (usize, bool))
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), sh.n as int),
        lo <= hi <= sh.n,
        old(tup)@.len() == ids@.len(),
        old(gix)@.len() == 1024,
        old(st)@.len() == 1024,
        old(vals)@.len() == 1024,
        1 <= w,
        gb + w <= sh.ng,
        old(cnt)@.len() == w,
        old(acc)@.len() == w * sh.na,
        old(nn)@.len() == nnlen(*sh, w as int),
        zeros_i64(old(cnt)@),
        zeros_i128(old(acc)@),
        zeros_i64(old(nn)@),
        old(pos)@.len() == w,
        old(ccnt)@.len() == w,
        old(cacc)@.len() == w * sh.na,
        old(cnn)@.len() == nnlen(*sh, w as int),
    ensures
        final(pos)@.len() == w,
        final(ccnt)@.len() == w,
        final(cacc)@.len() == w * sh.na,
        final(cnn)@.len() == nnlen(*sh, w as int),
        r.0 <= w,
        r.1 ==> cmp_ok(*sh, idv(ids@), lo as int, hi as int, final(pos)@, final(ccnt)@, final(cacc)@, final(cnn)@, r.0 as int),
    no_unwind
{
    proof {
        lemma_arr_empty(*sh, idv(ids@), lo as int, gb as int, w as int, cnt@, acc@, nn@);
    }
    if !acc_rows_win(sh, ids, lo, hi, gb, w, tup, gix, st, stk, vals, cnt, acc, nn) {
        return (0, false);
    }
    let m = compact(sh, cnt, acc, nn, gb, w, pos, ccnt, cacc, cnn, Ghost(idv(ids@)), Ghost(lo as int), Ghost(hi as int));
    (m, true)
}

// =========================================================================================== compact lists

/// A compact list: the groups present (increasing), their row counts, accumulators and (`vc`) non-NULL counts.
pub struct CList {
    pub pos: Vec<usize>,
    pub cnt: Vec<i64>,
    pub acc: Vec<i128>,
    pub nn: Vec<i64>,
}

pub open spec fn cl_ok(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, l: CList) -> bool {
    cmp_exact(sh, ids, lo, hi, l.pos@, l.cnt@, l.acc@, l.nn@)
}

/// The entries of exact lists: each holds its group (with rows) over rows `lo .. hi`, in increasing group order.
pub open spec fn ent_ok(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, pos: Seq<usize>, cnt: Seq<i64>, acc: Seq<i128>,
    nn: Seq<i64>) -> bool {
    &&& cnt.len() == pos.len()
    &&& acc.len() == pos.len() * sh.na
    &&& nn.len() == nnlen(sh, pos.len() as int)
    &&& forall|o: int| 0 <= o < pos.len() ==> (#[trigger] pos[o] as int) < sh.ng && cnt[o] > 0
    &&& forall|o1: int, o2: int| 0 <= o1 < o2 < pos.len() ==> pos[o1] < pos[o2]
    &&& forall|o: int| 0 <= o < pos.len() ==> #[trigger] cells_at(sh, ids, lo, hi, cnt, acc, nn, o, pos[o] as int)
}

pub proof fn lemma_exact_ent(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, pos: Seq<usize>, cnt: Seq<i64>, acc: Seq<i128>,
    nn: Seq<i64>)
    requires cmp_exact(sh, ids, lo, hi, pos, cnt, acc, nn),
    ensures
        ent_ok(sh, ids, lo, hi, pos, cnt, acc, nn),
        forall|r: int| lo <= r < hi ==> #[trigger] rgood(sh, ids, r),
        forall|i: int| 0 <= i < sh.ng && #[trigger] gcount(sh, ids, i, lo, hi) > 0 ==> listed(pos, pos.len() as int, i),
{
}

pub proof fn lemma_cells_prefix(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>,
    c2: Seq<i64>, a2: Seq<i128>, n2: Seq<i64>, m: int, o: int, i: int)
    requires
        0 <= o < m,
        m <= cnt.len(),
        c2 == cnt.subrange(0, m),
        m * sh.na <= acc.len(),
        a2 == acc.subrange(0, m * sh.na),
        nnlen(sh, m) <= nn.len(),
        n2 == nn.subrange(0, nnlen(sh, m)),
        cells_at(sh, ids, lo, hi, cnt, acc, nn, o, i),
    ensures cells_at(sh, ids, lo, hi, c2, a2, n2, o, i),
{
    let na = sh.na as int;
    lemma_cix(m, na);
    assert forall|j: int| 0 <= j < sh.na implies #[trigger] a2[cix(o, j, na)] as int == gacc(sh, ids, j, i, lo, hi) by {
        assert(a2[cix(o, j, na)] == acc[cix(o, j, na)]);
    }
    if sh.vc {
        assert forall|j: int| 0 <= j < sh.na implies #[trigger] n2[cix(o, j, na)] as int == gnn(sh, ids, j, i, lo, hi) by {
            assert(n2[cix(o, j, na)] == nn[cix(o, j, na)]);
        }
    }
}

pub fn trunc_list(sh: &Shape, pos: Vec<usize>, cnt: Vec<i64>, acc: Vec<i128>, nn: Vec<i64>, m: usize,
    Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>) -> (l: CList)
    requires shape_wf(*sh), cmp_ok(*sh, ids, lo, hi, pos@, cnt@, acc@, nn@, m as int),
    ensures
        cl_ok(*sh, ids, lo, hi, l),
        l.pos@ == pos@.subrange(0, m as int),
        l.cnt@ == cnt@.subrange(0, m as int),
        l.acc@ == acc@.subrange(0, m * sh.na),
        l.nn@ == nn@.subrange(0, nnlen(*sh, m as int)),
{
    let ghost s = *sh;
    let ghost (p0, c0, a0, v0) = (pos@, cnt@, acc@, nn@);
    let na = sh.na;
    proof {
        assert(m * na <= a0.len());
    }
    let mut pos = pos;
    let mut cnt = cnt;
    let mut acc = acc;
    let mut nn = nn;
    let _al = acc.len();
    let _nl = nn.len();
    pos.truncate(m);
    cnt.truncate(m);
    acc.truncate(m * na);
    let nl: usize = if sh.vc { m * na } else { 0 };
    nn.truncate(nl);
    proof {
        assert(nl as int == nnlen(s, m as int));
        assert forall|o: int| 0 <= o < m implies #[trigger] cells_at(s, ids, lo, hi, cnt@, acc@, nn@, o, pos@[o] as int) by {
            assert(cells_at(s, ids, lo, hi, c0, a0, v0, o, p0[o] as int));
            lemma_cells_prefix(s, ids, lo, hi, c0, a0, v0, cnt@, acc@, nn@, m as int, o, p0[o] as int);
        }
        assert forall|i: int| 0 <= i < s.ng && #[trigger] gcount(s, ids, i, lo, hi) > 0 implies listed(pos@, m as int, i) by {
            assert(listed(p0, m as int, i));
            let o = choose|o: int| 0 <= o < m && #[trigger] p0[o] as int == i;
            assert(pos@[o] == p0[o]);
        }
        assert forall|o: int| 0 <= o < m implies (#[trigger] pos@[o] as int) < s.ng && cnt@[o] > 0 by {
            assert(pos@[o] == p0[o]);
        }
    }
    CList { pos, cnt, acc, nn }
}

pub proof fn lemma_trunc_view(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, pos: Seq<usize>, cnt: Seq<i64>,
    acc: Seq<i128>, nn: Seq<i64>, m: int)
    requires shape_wf(sh), cmp_ok(sh, ids, lo, hi, pos, cnt, acc, nn, m),
    ensures
        cmp_exact(sh, ids, lo, hi, pos.subrange(0, m), cnt.subrange(0, m), acc.subrange(0, m * sh.na),
            nn.subrange(0, nnlen(sh, m))),
{
    let p2 = pos.subrange(0, m);
    let c2 = cnt.subrange(0, m);
    let a2 = acc.subrange(0, m * sh.na);
    let n2 = nn.subrange(0, nnlen(sh, m));
    assert forall|o: int| 0 <= o < m implies #[trigger] cells_at(sh, ids, lo, hi, c2, a2, n2, o, p2[o] as int) by {
        assert(cells_at(sh, ids, lo, hi, cnt, acc, nn, o, pos[o] as int));
        lemma_cells_prefix(sh, ids, lo, hi, cnt, acc, nn, c2, a2, n2, m, o, pos[o] as int);
    }
    assert forall|i: int| 0 <= i < sh.ng && #[trigger] gcount(sh, ids, i, lo, hi) > 0 implies listed(p2, m, i) by {
        assert(listed(pos, m, i));
        let o = choose|o: int| 0 <= o < m && #[trigger] pos[o] as int == i;
        assert(p2[o] == pos[o]);
    }
    assert forall|o: int| 0 <= o < m implies (#[trigger] p2[o] as int) < sh.ng && c2[o] > 0 by {
        assert(p2[o] == pos[o]);
    }
    assert forall|o1: int, o2: int| 0 <= o1 < o2 < m implies p2[o1] < p2[o2] by {
        assert(p2[o1] == pos[o1] && p2[o2] == pos[o2]);
    }
}

pub fn empty_list(sh: &Shape, Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(lo): Ghost<int>) -> (l: CList)
    requires shape_wf(*sh),
    ensures cl_ok(*sh, ids, lo, lo, l), l.pos@.len() == 0,
{
    let l = CList { pos: Vec::new(), cnt: Vec::new(), acc: Vec::new(), nn: Vec::new() };
    proof {
        assert(nnlen(*sh, 0) == 0);
        assert(0 * sh.na == 0);
    }
    l
}

#[verifier::spinoff_prover]
proof fn lemma_ent_concat(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, pa: Seq<usize>, ca: Seq<i64>, aa: Seq<i128>,
    na_: Seq<i64>, pb: Seq<usize>, cb: Seq<i64>, ab: Seq<i128>, nb: Seq<i64>)
    requires
        ent_ok(sh, ids, lo, hi, pa, ca, aa, na_),
        ent_ok(sh, ids, lo, hi, pb, cb, ab, nb),
        pa.len() > 0 && pb.len() > 0 ==> pa[pa.len() - 1] < pb[0],
    ensures
        ent_ok(sh, ids, lo, hi, pa + pb, ca + cb, aa + ab, na_ + nb),
{
    let na = sh.na as int;
    let ma = pa.len() as int;
    let mb = pb.len() as int;
    let p = pa + pb;
    let c = ca + cb;
    let a = aa + ab;
    let v = na_ + nb;
    lemma_cix(ma, na);
    lemma_cix(mb, na);
    lemma_cix(ma + mb, na);
    assert((ma + mb) * na == ma * na + mb * na) by (nonlinear_arith);
    assert(nnlen(sh, ma + mb) == nnlen(sh, ma) + nnlen(sh, mb));
    assert forall|o: int| 0 <= o < p.len() implies (#[trigger] p[o] as int) < sh.ng && c[o] > 0 by {
        if o < ma {
            assert(p[o] == pa[o] && c[o] == ca[o]);
        } else {
            assert(p[o] == pb[o - ma] && c[o] == cb[o - ma]);
        }
    }
    assert forall|o1: int, o2: int| 0 <= o1 < o2 < p.len() implies p[o1] < p[o2] by {
        if o2 < ma {
        } else if o1 >= ma {
            assert(p[o1] == pb[o1 - ma] && p[o2] == pb[o2 - ma]);
        } else {
            assert(p[o1] == pa[o1] && p[o2] == pb[o2 - ma]);
            if o1 < ma - 1 {
                assert(pa[o1] < pa[ma - 1]);
            }
            if o2 - ma > 0 {
                assert(pb[0] < pb[o2 - ma]);
            }
        }
    }
    assert forall|o: int| 0 <= o < p.len() implies #[trigger] cells_at(sh, ids, lo, hi, c, a, v, o, p[o] as int) by {
        if o < ma {
            assert(cells_at(sh, ids, lo, hi, ca, aa, na_, o, pa[o] as int));
            assert(p[o] == pa[o] && c[o] == ca[o]);
            assert forall|j: int| 0 <= j < sh.na implies #[trigger] a[cix(o, j, na)] as int == gacc(sh, ids, j, p[o] as int, lo, hi) by {
                assert(a[cix(o, j, na)] == aa[cix(o, j, na)]);
            }
            if sh.vc {
                assert forall|j: int| 0 <= j < sh.na implies #[trigger] v[cix(o, j, na)] as int == gnn(sh, ids, j, p[o] as int, lo, hi) by {
                    assert(v[cix(o, j, na)] == na_[cix(o, j, na)]);
                }
            }
        } else {
            let ob = o - ma;
            assert(cells_at(sh, ids, lo, hi, cb, ab, nb, ob, pb[ob] as int));
            assert(p[o] == pb[ob] && c[o] == cb[ob]);
            assert forall|j: int| 0 <= j < sh.na implies #[trigger] a[cix(o, j, na)] as int == gacc(sh, ids, j, p[o] as int, lo, hi) by {
                assert(cix(o, j, na) == ma * na + cix(ob, j, na)) by (nonlinear_arith) requires o == ob + ma;
                assert(a[cix(o, j, na)] == ab[cix(ob, j, na)]);
            }
            if sh.vc {
                assert forall|j: int| 0 <= j < sh.na implies #[trigger] v[cix(o, j, na)] as int == gnn(sh, ids, j, p[o] as int, lo, hi) by {
                    assert(cix(o, j, na) == ma * na + cix(ob, j, na)) by (nonlinear_arith) requires o == ob + ma;
                    assert(v[cix(o, j, na)] == nb[cix(ob, j, na)]);
                }
            }
        }
    }
}

/// Entry `td` of the destination arrays becomes the merge of its cells and entry `ts` of the source arrays (one over
/// `lo .. mid`, the other over `mid .. hi`, as `dfirst` says), its cells over `lo .. hi` (`false`: an overflow).
#[verifier::spinoff_prover]
fn merge_entry(sh: &Shape, dc: &mut Vec<i64>, da: &mut Vec<i128>, dn: &mut Vec<i64>, td: usize, sc: &Vec<i64>,
    sa: &Vec<i128>, sn: &Vec<i64>, ts: usize, dfirst: bool, Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(lo): Ghost<int>,
    Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>, Ghost(i): Ghost<int>) -> (ok: bool)
    requires
        shape_wf(*sh),
        lo <= mid <= hi,
        td < old(dc)@.len(),
        td * sh.na + sh.na <= old(da)@.len(),
        sh.vc ==> td * sh.na + sh.na <= old(dn)@.len(),
        ts < sc@.len(),
        ts * sh.na + sh.na <= sa@.len(),
        sh.vc ==> ts * sh.na + sh.na <= sn@.len(),
        dfirst ==> cells_at(*sh, ids, lo, mid, old(dc)@, old(da)@, old(dn)@, td as int, i)
            && cells_at(*sh, ids, mid, hi, sc@, sa@, sn@, ts as int, i),
        !dfirst ==> cells_at(*sh, ids, mid, hi, old(dc)@, old(da)@, old(dn)@, td as int, i)
            && cells_at(*sh, ids, lo, mid, sc@, sa@, sn@, ts as int, i),
    ensures
        final(dc)@.len() == old(dc)@.len(),
        final(da)@.len() == old(da)@.len(),
        final(dn)@.len() == old(dn)@.len(),
        ok ==> cells_at(*sh, ids, lo, hi, final(dc)@, final(da)@, final(dn)@, td as int, i),
        forall|t: int| 0 <= t < old(dc)@.len() && t != td ==> #[trigger] final(dc)@[t] == old(dc)@[t],
        forall|x: int| 0 <= x < old(da)@.len() && !(td * sh.na <= x < td * sh.na + sh.na) ==> #[trigger] final(da)@[x] == old(da)@[x],
        forall|x: int| 0 <= x < old(dn)@.len() && !(td * sh.na <= x < td * sh.na + sh.na) ==> #[trigger] final(dn)@[x] == old(dn)@[x],
{
    let ghost s = *sh;
    let ghost (c0, a0, n0) = (dc@, da@, dn@);
    let ghost nai = sh.na as int;
    let na = sh.na;
    let vc = sh.vc;
    let dl = da.len();
    let sl = sa.len();
    let db = td * na;
    let sb = ts * na;
    let mut j: usize = 0;
    while j < na
        invariant
            c0 == old(dc)@,
            a0 == old(da)@,
            n0 == old(dn)@,
            dl == a0.len(),
            sl == sa@.len(),
            s == *sh,
            shape_wf(s),
            na == s.na,
            nai == na as int,
            vc == s.vc,
            lo <= mid <= hi,
            db == td * na,
            sb == ts * na,
            db + na <= a0.len(),
            vc ==> db + na <= n0.len(),
            sb + na <= sa@.len(),
            vc ==> sb + na <= sn@.len(),
            ts < sc@.len(),
            td < c0.len(),
            dc@ == c0,
            da@.len() == a0.len(),
            dn@.len() == n0.len(),
            dfirst ==> cells_at(s, ids, lo, mid, c0, a0, n0, td as int, i) && cells_at(s, ids, mid, hi, sc@, sa@, sn@, ts as int, i),
            !dfirst ==> cells_at(s, ids, mid, hi, c0, a0, n0, td as int, i) && cells_at(s, ids, lo, mid, sc@, sa@, sn@, ts as int, i),
            j <= na,
            forall|q: int| 0 <= q < j ==> #[trigger] da@[db + q] as int == gacc(s, ids, q, i, lo, hi),
            vc ==> forall|q: int| 0 <= q < j ==> #[trigger] dn@[db + q] as int == gnn(s, ids, q, i, lo, hi),
            forall|x: int| 0 <= x < a0.len() && !(db <= x < db + j) ==> #[trigger] da@[x] == a0[x],
            forall|x: int| 0 <= x < n0.len() && !(db <= x < db + j) ==> #[trigger] dn@[x] == n0[x],
        decreases na - j,
    {
        let dx = db + j;
        let sx = sb + j;
        proof {
            assert(cix(td as int, j as int, nai) == dx);
            assert(cix(ts as int, j as int, nai) == sx);
            lemma_merge(s, ids, j as int, i, lo, mid, hi);
            assert(da@[dx as int] == a0[dx as int]);
            if vc {
                assert(dn@[dx as int] == n0[dx as int]);
            } else {
                assert(!s.anul@[j as int]);
                lemma_gnn_full(s, ids, j as int, i, lo, mid);
                lemma_gnn_full(s, ids, j as int, i, mid, hi);
                lemma_gnn_full(s, ids, j as int, i, lo, hi);
            }
        }
        let dv: i64 = if vc { dn[dx] } else { dc[td] };
        let sv: i64 = if vc { sn[sx] } else { sc[ts] };
        let dacc = da[dx];
        let sacc = sa[sx];
        let y = if dfirst {
            match amerge_exec(sh.ops[j], dv, dacc, sv, sacc) {
                Some(y) => y,
                None => {
                    return false;
                },
            }
        } else {
            match amerge_exec(sh.ops[j], sv, sacc, dv, dacc) {
                Some(y) => y,
                None => {
                    return false;
                },
            }
        };
        da[dx] = y;
        if vc {
            proof {
                lemma_gnn_bounds(s, ids, j as int, i, lo, mid);
                lemma_gnn_bounds(s, ids, j as int, i, mid, hi);
            }
            if dv > i64::MAX - sv {
                return false;
            }
            dn[dx] = dv + sv;
        }
        j = j + 1;
    }
    proof {
        lemma_merge(s, ids, 0, i, lo, mid, hi);
        lemma_gcount_nonneg(s, ids, i, lo, mid);
        lemma_gcount_nonneg(s, ids, i, mid, hi);
    }
    let x1 = dc[td];
    let x2 = sc[ts];
    if x1 > i64::MAX - x2 {
        return false;
    }
    dc[td] = x1 + x2;
    proof {
        lemma_cix(td as int + 1, nai);
        assert forall|q: int| 0 <= q < s.na implies #[trigger] da@[cix(td as int, q, nai)] as int == gacc(s, ids, q, i, lo, hi) by {
            assert(cix(td as int, q, nai) == db + q);
        }
        if vc {
            assert forall|q: int| 0 <= q < s.na implies #[trigger] dn@[cix(td as int, q, nai)] as int == gnn(s, ids, q, i, lo, hi) by {
                assert(cix(td as int, q, nai) == db + q);
            }
        }
    }
    true
}

#[verifier::spinoff_prover]
pub proof fn lemma_chain_keep(s: Shape, ids: Seq<Seq<u32>>, mid: int, hi: int, p0: Seq<usize>, c0: Seq<i64>, a0: Seq<i128>,
    v0: Seq<i64>, q0: Seq<usize>, d0: Seq<i64>, b0: Seq<i128>, w0: Seq<i64>, k: int, pa: Seq<usize>, ca: Seq<i64>,
    aa: Seq<i128>, va: Seq<i64>)
    requires
        shape_wf(s),
        0 <= mid <= hi,
        cmp_exact(s, ids, 0, mid, p0, c0, a0, v0),
        cmp_exact(s, ids, mid, hi, q0, d0, b0, w0),
        0 <= k <= p0.len(),
        pa == p0.subrange(0, k),
        ca == c0.subrange(0, k),
        aa == a0.subrange(0, k * s.na),
        va == v0.subrange(0, nnlen(s, k)),
        q0.len() > 0 ==> forall|o: int| 0 <= o < k ==> #[trigger] p0[o] < q0[0],
    ensures ent_ok(s, ids, 0, hi, pa, ca, aa, va),
{
    let nai = s.na as int;
    lemma_exact_ent(s, ids, 0, mid, p0, c0, a0, v0);
    lemma_exact_ent(s, ids, mid, hi, q0, d0, b0, w0);
    assert(k * nai <= p0.len() * nai) by (nonlinear_arith) requires k <= p0.len(), nai >= 0;
    assert forall|o: int| 0 <= o < k implies #[trigger] cells_at(s, ids, 0, hi, ca, aa, va, o, pa[o] as int) by {
        assert(pa[o] == p0[o]);
        assert(cells_at(s, ids, 0, mid, c0, a0, v0, o, p0[o] as int));
        lemma_cells_prefix(s, ids, 0, mid, c0, a0, v0, ca, aa, va, k, o, p0[o] as int);
        let i = p0[o] as int;
        lemma_gcount_nonneg(s, ids, i, mid, hi);
        if gcount(s, ids, i, mid, hi) > 0 {
            assert(listed(q0, q0.len() as int, i));
            let o2 = choose|o2: int| 0 <= o2 < q0.len() && #[trigger] q0[o2] as int == i;
            if o2 > 0 {
                assert(q0[0] < q0[o2]);
            }
            assert(p0[o] < q0[0]);
        }
        lemma_cells_right0(s, ids, 0, mid, hi, ca, aa, va, o, i);
    }
    assert forall|o: int| 0 <= o < pa.len() implies (#[trigger] pa[o] as int) < s.ng && ca[o] > 0 by {
        assert(pa[o] == p0[o] && ca[o] == c0[o]);
    }
    assert forall|o1: int, o2: int| 0 <= o1 < o2 < pa.len() implies pa[o1] < pa[o2] by {
        assert(pa[o1] == p0[o1] && pa[o2] == p0[o2]);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_chain_new(s: Shape, ids: Seq<Seq<u32>>, mid: int, hi: int, p0: Seq<usize>, c0: Seq<i64>, a0: Seq<i128>,
    v0: Seq<i64>, q0: Seq<usize>, d0: Seq<i64>, b0: Seq<i128>, w0: Seq<i64>, d1: Seq<i64>, b1: Seq<i128>, w1: Seq<i64>,
    comb: bool)
    requires
        shape_wf(s),
        0 <= mid <= hi,
        cmp_exact(s, ids, 0, mid, p0, c0, a0, v0),
        cmp_exact(s, ids, mid, hi, q0, d0, b0, w0),
        d1.len() == d0.len(),
        b1.len() == b0.len(),
        w1.len() == w0.len(),
        comb ==> q0.len() > 0 && cells_at(s, ids, 0, hi, d1, b1, w1, 0, q0[0] as int),
        forall|o: int| (if comb { 1int } else { 0int }) <= o < d0.len() ==> #[trigger] d1[o] == d0[o],
        forall|x: int| (if comb { s.na as int } else { 0int }) <= x < b0.len() ==> #[trigger] b1[x] == b0[x],
        forall|x: int| (if comb { s.na as int } else { 0int }) <= x < w0.len() ==> #[trigger] w1[x] == w0[x],
        p0.len() > 0 && (if comb { 1int } else { 0int }) < q0.len() ==> p0[p0.len() - 1] < q0[if comb { 1int } else { 0int }],
    ensures ent_ok(s, ids, 0, hi, q0, d1, b1, w1),
{
    let nai = s.na as int;
    let st: int = if comb { 1int } else { 0int };
    let m1 = p0.len() as int;
    let m2 = q0.len() as int;
    lemma_exact_ent(s, ids, 0, mid, p0, c0, a0, v0);
    lemma_exact_ent(s, ids, mid, hi, q0, d0, b0, w0);
    lemma_cix(m2, nai);
    assert forall|o: int| 0 <= o < m2 implies #[trigger] cells_at(s, ids, 0, hi, d1, b1, w1, o, q0[o] as int) by {
        let i = q0[o] as int;
        if o >= st {
            lemma_gcount_nonneg(s, ids, i, 0, mid);
            if gcount(s, ids, i, 0, mid) > 0 {
                assert(listed(p0, m1, i));
                let o1 = choose|o1: int| 0 <= o1 < m1 && #[trigger] p0[o1] as int == i;
                if o1 < m1 - 1 {
                    assert(p0[o1] < p0[m1 - 1]);
                }
                if o > st {
                    assert(q0[st] < q0[o]);
                }
            }
            assert(cells_at(s, ids, mid, hi, d0, b0, w0, o, i));
            assert forall|j: int| 0 <= j < s.na implies #[trigger] b1[cix(o, j, nai)] == b0[cix(o, j, nai)] by {
                assert(cix(o, j, nai) >= st * nai) by (nonlinear_arith) requires o >= st, j >= 0, nai >= 0;
            }
            if s.vc {
                assert forall|j: int| 0 <= j < s.na implies #[trigger] w1[cix(o, j, nai)] == w0[cix(o, j, nai)] by {
                    assert(cix(o, j, nai) >= st * nai) by (nonlinear_arith) requires o >= st, j >= 0, nai >= 0;
                }
            }
            assert(cells_at(s, ids, mid, hi, d1, b1, w1, o, i));
            lemma_cells_left0(s, ids, 0, mid, hi, d1, b1, w1, o, i);
        }
    }
    assert forall|o: int| 0 <= o < m2 implies (#[trigger] q0[o] as int) < s.ng && d1[o] > 0 by {
        let i = q0[o] as int;
        assert(cells_at(s, ids, 0, hi, d1, b1, w1, o, i));
        assert(cells_at(s, ids, mid, hi, d0, b0, w0, o, i));
        lemma_merge(s, ids, 0, i, 0, mid, hi);
        lemma_gcount_nonneg(s, ids, i, 0, mid);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_chain_join(s: Shape, ids: Seq<Seq<u32>>, mid: int, hi: int, p0: Seq<usize>, c0: Seq<i64>, a0: Seq<i128>,
    v0: Seq<i64>, q0: Seq<usize>, d0: Seq<i64>, b0: Seq<i128>, w0: Seq<i64>, k: int, pa: Seq<usize>, ca: Seq<i64>,
    aa: Seq<i128>, va: Seq<i64>, d1: Seq<i64>, b1: Seq<i128>, w1: Seq<i64>)
    requires
        shape_wf(s),
        0 <= mid <= hi,
        cmp_exact(s, ids, 0, mid, p0, c0, a0, v0),
        cmp_exact(s, ids, mid, hi, q0, d0, b0, w0),
        ent_ok(s, ids, 0, hi, pa, ca, aa, va),
        ent_ok(s, ids, 0, hi, q0, d1, b1, w1),
        0 <= k <= p0.len(),
        pa == p0.subrange(0, k),
        k == p0.len() || (k == p0.len() - 1 && q0.len() > 0 && p0[k] == q0[0]),
        pa.len() > 0 && q0.len() > 0 ==> pa[pa.len() - 1] < q0[0],
    ensures cmp_exact(s, ids, 0, hi, pa + q0, ca + d1, aa + b1, va + w1),
{
    lemma_exact_ent(s, ids, 0, mid, p0, c0, a0, v0);
    lemma_exact_ent(s, ids, mid, hi, q0, d0, b0, w0);
    lemma_ent_concat(s, ids, 0, hi, pa, ca, aa, va, q0, d1, b1, w1);
    let p = pa + q0;
    assert forall|r: int| 0 <= r < hi implies #[trigger] rgood(s, ids, r) by {
        if r < mid {
            assert(rgood(s, ids, r));
        } else {
            assert(rgood(s, ids, r));
        }
    }
    assert forall|i: int| 0 <= i < s.ng && #[trigger] gcount(s, ids, i, 0, hi) > 0 implies listed(p, p.len() as int, i) by {
        lemma_merge(s, ids, 0, i, 0, mid, hi);
        if gcount(s, ids, i, 0, mid) > 0 {
            assert(listed(p0, p0.len() as int, i));
            let o = choose|o: int| 0 <= o < p0.len() && #[trigger] p0[o] as int == i;
            if o < k {
                assert(p[o] == pa[o]);
            } else {
                assert(p[k] == q0[0]);
            }
        } else {
            lemma_gcount_nonneg(s, ids, i, 0, mid);
            assert(listed(q0, q0.len() as int, i));
            let o = choose|o: int| 0 <= o < q0.len() && #[trigger] q0[o] as int == i;
            assert(p[k + o] == q0[o]);
        }
    }
}

/// Append the exact list of rows `mid .. hi` to the merged exact list of rows `0 .. mid` when its groups follow
/// (the first may continue the last merged one) (`false`: groups out of order, or an overflow).
pub fn chain_add(sh: &Shape, mp: &mut Vec<usize>, mc: &mut Vec<i64>, ma: &mut Vec<i128>, mn: &mut Vec<i64>, l2: CList,
    Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>) -> (ok: bool)
    requires
        shape_wf(*sh),
        0 <= mid <= hi,
        cmp_exact(*sh, ids, 0, mid, old(mp)@, old(mc)@, old(ma)@, old(mn)@),
        cl_ok(*sh, ids, mid, hi, l2),
    ensures
        ok ==> cmp_exact(*sh, ids, 0, hi, final(mp)@, final(mc)@, final(ma)@, final(mn)@),
{
    let ghost s = *sh;
    let ghost nai = sh.na as int;
    let CList { pos: mut p2, cnt: mut c2, acc: mut a2, nn: mut n2 } = l2;
    let ghost (p0, c0, a0, v0) = (mp@, mc@, ma@, mn@);
    let ghost (q0, d0, b0, w0) = (p2@, c2@, a2@, n2@);
    proof {
        lemma_exact_ent(s, ids, 0, mid, p0, c0, a0, v0);
        lemma_exact_ent(s, ids, mid, hi, q0, d0, b0, w0);
    }
    let m1 = mp.len();
    let m2 = p2.len();
    let na = sh.na;
    let _la = ma.len();
    let _lb = a2.len();
    let mut keep: usize = m1;
    if m1 > 0 && m2 > 0 {
        let lastp = mp[m1 - 1];
        if lastp > p2[0] {
            return false;
        }
        if lastp == p2[0] {
            proof {
                lemma_row_base((m1 - 1) as int, m1 as int, nai);
                lemma_row_base(0, m2 as int, nai);
                assert(cells_at(s, ids, 0, mid, c0, a0, v0, m1 - 1, p0[m1 - 1] as int));
                assert(cells_at(s, ids, mid, hi, d0, b0, w0, 0, q0[0] as int));
            }
            if !merge_entry(sh, &mut c2, &mut a2, &mut n2, 0, mc, ma, mn, m1 - 1, false, Ghost(ids), Ghost(0), Ghost(mid),
                Ghost(hi), Ghost(q0[0] as int)) {
                return false;
            }
            keep = m1 - 1;
        }
    }
    let ghost comb = keep < m1;
    let ghost (d1, b1, w1) = (c2@, a2@, n2@);
    proof {
        assert(keep * na <= m1 * na) by (nonlinear_arith) requires keep <= m1, na >= 0;
    }
    mp.truncate(keep);
    mc.truncate(keep);
    ma.truncate(keep * na);
    let nl: usize = if sh.vc { keep * na } else { 0 };
    mn.truncate(nl);
    let ghost (pa, ca, aa, va) = (mp@, mc@, ma@, mn@);
    proof {
        let k = keep as int;
        assert(nl as int == nnlen(s, k));
        if m2 > 0 {
            assert forall|o: int| 0 <= o < k implies #[trigger] p0[o] < q0[0] by {
                if o < m1 - 1 {
                    assert(p0[o] < p0[m1 - 1]);
                }
            }
        }
        lemma_chain_keep(s, ids, mid, hi, p0, c0, a0, v0, q0, d0, b0, w0, k, pa, ca, aa, va);
        if m1 > 0 && (if comb { 1int } else { 0int }) < m2 {
            if comb {
                assert(q0[0] < q0[1]);
            }
        }
        lemma_chain_new(s, ids, mid, hi, p0, c0, a0, v0, q0, d0, b0, w0, d1, b1, w1, comb);
        if k > 0 && m2 > 0 {
            assert(pa[k - 1] == p0[k - 1]);
        }
        lemma_chain_join(s, ids, mid, hi, p0, c0, a0, v0, q0, d0, b0, w0, k, pa, ca, aa, va, d1, b1, w1);
    }
    mp.append(&mut p2);
    mc.append(&mut c2);
    ma.append(&mut a2);
    mn.append(&mut n2);
    true
}

/// Add the exact list of rows `mid .. hi` into window arrays of rows `0 .. mid` (`false`: a group outside the
/// window, or an overflow).
#[verifier::spinoff_prover]
fn dense_add(sh: &Shape, gc: &mut Vec<i64>, ga: &mut Vec<i128>, gn: &mut Vec<i64>, gb: usize, w: usize, l2: &CList,
    Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>) -> (ok: bool)
    requires
        shape_wf(*sh),
        0 <= mid <= hi,
        arr_ok(*sh, ids, 0, mid, gb as int, w as int, old(gc)@, old(ga)@, old(gn)@),
        cl_ok(*sh, ids, mid, hi, *l2),
    ensures
        ok ==> arr_ok(*sh, ids, 0, hi, gb as int, w as int, final(gc)@, final(ga)@, final(gn)@),
{
    let ghost s = *sh;
    let ghost nai = sh.na as int;
    let ghost (c0, a0, v0) = (gc@, ga@, gn@);
    let ghost q0 = l2.pos@;
    proof {
        lemma_exact_ent(s, ids, mid, hi, l2.pos@, l2.cnt@, l2.acc@, l2.nn@);
    }
    let m2 = l2.pos.len();
    let mut o: usize = 0;
    while o < m2
        invariant
            m2 == l2.pos@.len(),
            o <= m2,
            forall|o2: int| 0 <= o2 < o ==> gb <= (#[trigger] l2.pos@[o2]) < gb + w,
        decreases m2 - o,
    {
        let p = l2.pos[o];
        if p < gb || p - gb >= w {
            return false;
        }
        o = o + 1;
    }
    let mut o: usize = 0;
    while o < m2
        invariant
            s == *sh,
            shape_wf(s),
            nai == s.na as int,
            0 <= mid <= hi,
            m2 == l2.pos@.len(),
            q0 == l2.pos@,
            cl_ok(s, ids, mid, hi, *l2),
            ent_ok(s, ids, mid, hi, l2.pos@, l2.cnt@, l2.acc@, l2.nn@),
            forall|o2: int| 0 <= o2 < m2 ==> gb <= (#[trigger] l2.pos@[o2]) < gb + w,
            o <= m2,
            arr_ok(s, ids, 0, mid, gb as int, w as int, c0, a0, v0),
            gc@.len() == w,
            ga@.len() == w * s.na,
            gn@.len() == nnlen(s, w as int),
            forall|t: int| 0 <= t < w && listed(q0, o as int, gb + t) ==> #[trigger] cells_at(s, ids, 0, hi, gc@, ga@, gn@, t, gb + t),
            forall|t: int| 0 <= t < w && !listed(q0, o as int, gb + t) ==> #[trigger] cells_at(s, ids, 0, mid, gc@, ga@, gn@, t, gb + t),
        decreases m2 - o,
    {
        let p = l2.pos[o];
        let t = p - gb;
        let ghost (cb, ab, vb) = (gc@, ga@, gn@);
        proof {
            lemma_row_base(t as int, w as int, nai);
            lemma_row_base(o as int, m2 as int, nai);
            assert(!listed(q0, o as int, gb + t)) by {
                if listed(q0, o as int, gb + t) {
                    let o1 = choose|o1: int| 0 <= o1 < o && #[trigger] q0[o1] as int == gb + t;
                    assert(q0[o1] < q0[o as int]);
                }
            }
            assert(cells_at(s, ids, 0, mid, gc@, ga@, gn@, t as int, gb + t));
            assert(cells_at(s, ids, mid, hi, l2.cnt@, l2.acc@, l2.nn@, o as int, q0[o as int] as int));
        }
        if !merge_entry(sh, gc, ga, gn, t, &l2.cnt, &l2.acc, &l2.nn, o, true, Ghost(ids), Ghost(0), Ghost(mid), Ghost(hi),
            Ghost(p as int)) {
            return false;
        }
        proof {
            lemma_cix(w as int, nai);
            assert forall|u: int| 0 <= u < w && listed(q0, o + 1, gb + u) implies #[trigger] cells_at(s, ids, 0, hi, gc@, ga@, gn@, u, gb + u) by {
                if u != t {
                    let o1 = choose|o1: int| 0 <= o1 < o + 1 && #[trigger] q0[o1] as int == gb + u;
                    assert(listed(q0, o as int, gb + u));
                    assert(cells_at(s, ids, 0, hi, cb, ab, vb, u, gb + u));
                    lemma_cells_same(s, ids, 0, hi, cb, ab, vb, gc@, ga@, gn@, u, gb + u, t as int);
                }
            }
            assert forall|u: int| 0 <= u < w && !listed(q0, o + 1, gb + u) implies #[trigger] cells_at(s, ids, 0, mid, gc@, ga@, gn@, u, gb + u) by {
                if u == t {
                    assert(q0[o as int] as int == gb + u);
                }
                assert(!listed(q0, o as int, gb + u)) by {
                    if listed(q0, o as int, gb + u) {
                        let o1 = choose|o1: int| 0 <= o1 < o && #[trigger] q0[o1] as int == gb + u;
                        assert(listed(q0, o + 1, gb + u));
                    }
                }
                assert(cells_at(s, ids, 0, mid, cb, ab, vb, u, gb + u));
                lemma_cells_same(s, ids, 0, mid, cb, ab, vb, gc@, ga@, gn@, u, gb + u, t as int);
            }
        }
        o = o + 1;
    }
    proof {
        assert forall|r: int| 0 <= r < hi implies #[trigger] rgood(s, ids, r) by {
            if r < mid {
                assert(rgood(s, ids, r));
            } else {
                assert(rgood(s, ids, r));
            }
        }
        assert forall|r: int| 0 <= r < hi implies #[trigger] inwin(s, ids, r, gb as int, w as int) by {
            if r < mid {
                assert(inwin(s, ids, r, gb as int, w as int));
            } else {
                assert(rgood(s, ids, r));
                let i = gidx(s, rtup(ids, r))->Some_0;
                lemma_gcount_pos(s, ids, i, mid, hi, r);
                lemma_enc_range_g(s, rtup(ids, r));
                assert(listed(q0, m2 as int, i));
                let o2 = choose|o2: int| 0 <= o2 < m2 && #[trigger] q0[o2] as int == i;
                assert(gb <= l2.pos@[o2] < gb + w);
            }
        }
        assert forall|t: int| 0 <= t < w implies #[trigger] cells_at(s, ids, 0, hi, gc@, ga@, gn@, t, gb + t) by {
            if !listed(q0, m2 as int, gb + t) {
                assert(cells_at(s, ids, 0, mid, gc@, ga@, gn@, t, gb + t));
                lemma_gcount_nonneg(s, ids, gb + t, mid, hi);
                lemma_cells_right0(s, ids, 0, mid, hi, gc@, ga@, gn@, t, gb + t);
            }
        }
    }
    true
}

proof fn lemma_cells_same(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, c0: Seq<i64>, a0: Seq<i128>, v0: Seq<i64>,
    c1: Seq<i64>, a1: Seq<i128>, v1: Seq<i64>, u: int, i: int, t: int)
    requires
        cells_at(sh, ids, lo, hi, c0, a0, v0, u, i),
        u != t,
        0 <= u < c0.len(),
        0 <= t,
        c1.len() == c0.len(),
        a1.len() == a0.len(),
        v1.len() == v0.len(),
        a0.len() == c0.len() * sh.na,
        v0.len() == nnlen(sh, c0.len() as int),
        forall|x: int| 0 <= x < c0.len() && x != t ==> #[trigger] c1[x] == c0[x],
        forall|x: int| 0 <= x < a0.len() && !(t * sh.na <= x < t * sh.na + sh.na) ==> #[trigger] a1[x] == a0[x],
        forall|x: int| 0 <= x < v0.len() && !(t * sh.na <= x < t * sh.na + sh.na) ==> #[trigger] v1[x] == v0[x],
    ensures cells_at(sh, ids, lo, hi, c1, a1, v1, u, i),
{
    let na = sh.na as int;
    lemma_cix(c0.len() as int, na);
    assert forall|j: int| 0 <= j < sh.na implies #[trigger] a1[cix(u, j, na)] as int == gacc(sh, ids, j, i, lo, hi) by {
        let x = cix(u, j, na);
        if t * na <= x < t * na + na {
            assert(cix(t, x - t * na, na) == x);
        }
        assert(a1[x] == a0[x]);
    }
    if sh.vc {
        assert forall|j: int| 0 <= j < sh.na implies #[trigger] v1[cix(u, j, na)] as int == gnn(sh, ids, j, i, lo, hi) by {
            let x = cix(u, j, na);
            if t * na <= x < t * na + na {
                assert(cix(t, x - t * na, na) == x);
            }
            assert(v1[x] == v0[x]);
        }
    }
}

proof fn lemma_enc_range_g(sh: Shape, tup: Seq<u32>)
    requires shape_wf(sh), gidx(sh, tup) is Some,
    ensures 0 <= gidx(sh, tup)->Some_0 < sh.ng,
{
    lemma_digits_ok(sh, tup);
    lemma_enc_range(digits(sh, tup), rads(sh));
}

pub proof fn lemma_digits_ok(sh: Shape, tup: Seq<u32>)
    requires shape_wf(sh), alldig(sh, tup),
    ensures digits_ok(digits(sh, tup), rads(sh)), digits(sh, tup).len() == sh.keys@.len(),
{
    let ds = digits(sh, tup);
    assert forall|p: int| 0 <= p < ds.len() implies 0 <= #[trigger] ds[p] < rads(sh)[p] by {
        assert(kd(sh, p, tup) is Some);
        lemma_kd_range(sh, p, tup);
    }
}

// =========================================================================================== worker tasks

/// One accumulation task: rows `lo .. hi` of the shared id lists into its own zeroed arrays over the window
/// `gb .. gb + w`, compacted into its buffers.
pub struct AggTask {
    pub sh: Arc<Shape>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub gb: usize,
    pub w: usize,
    pub tup: Vec<u32>,
    pub gix: Vec<usize>,
    pub st: Vec<usize>,
    pub stk: Vec<i64>,
    pub vals: Vec<i128>,
    pub cnt: Vec<i64>,
    pub acc: Vec<i128>,
    pub nn: Vec<i64>,
    pub pos: Vec<usize>,
    pub ccnt: Vec<i64>,
    pub cacc: Vec<i128>,
    pub cnn: Vec<i64>,
}

impl WorkerTask for AggTask {
    type Output = (Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>, usize, bool);

    open spec fn pre(&self) -> bool {
        &&& shape_wf(*self.sh)
        &&& ids_ok(idv((*self.ids)@), self.sh.n as int)
        &&& self.lo <= self.hi <= self.sh.n
        &&& self.tup@.len() == (*self.ids)@.len()
        &&& self.gix@.len() == 1024
        &&& self.st@.len() == 1024
        &&& self.vals@.len() == 1024
        &&& 1 <= self.w
        &&& self.gb + self.w <= self.sh.ng
        &&& self.cnt@.len() == self.w
        &&& self.acc@.len() == self.w * self.sh.na
        &&& self.nn@.len() == nnlen(*self.sh, self.w as int)
        &&& zeros_i64(self.cnt@)
        &&& zeros_i128(self.acc@)
        &&& zeros_i64(self.nn@)
        &&& self.pos@.len() == self.w
        &&& self.ccnt@.len() == self.w
        &&& self.cacc@.len() == self.w * self.sh.na
        &&& self.cnn@.len() == nnlen(*self.sh, self.w as int)
    }

    open spec fn post(&self, out: (Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>, usize, bool)) -> bool {
        out.5 ==> cmp_ok(*self.sh, idv((*self.ids)@), self.lo as int, self.hi as int, out.0@, out.1@, out.2@, out.3@, out.4 as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>, usize, bool)) {
        let AggTask { sh, ids, lo, hi, gb, w, tup, gix, st, stk, vals, cnt, acc, nn, pos, ccnt, cacc, cnn } = self;
        let mut tup = tup;
        let mut gix = gix;
        let mut st = st;
        let mut stk = stk;
        let mut vals = vals;
        let mut cnt = cnt;
        let mut acc = acc;
        let mut nn = nn;
        let mut pos = pos;
        let mut ccnt = ccnt;
        let mut cacc = cacc;
        let mut cnn = cnn;
        let shr: &Shape = &*sh;
        let idr: &Vec<Vec<u32>> = &*ids;
        let (m, ok) = run_window(shr, idr, lo, hi, gb, w, &mut tup, &mut gix, &mut st, &mut stk, &mut vals, &mut cnt, &mut acc, &mut nn,
            &mut pos, &mut ccnt, &mut cacc, &mut cnn);
        (pos, ccnt, cacc, cnn, m, ok)
    }
}

/// One span task: the smallest and largest group index of rows `lo .. hi`.
pub struct SpanTask {
    pub sh: Arc<Shape>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub gix: Vec<usize>,
}

impl WorkerTask for SpanTask {
    type Output = (usize, usize, bool);

    open spec fn pre(&self) -> bool {
        &&& shape_wf(*self.sh)
        &&& ids_ok(idv((*self.ids)@), self.sh.n as int)
        &&& self.lo <= self.hi <= self.sh.n
        &&& self.gix@.len() == 1024
    }

    open spec fn post(&self, out: (usize, usize, bool)) -> bool {
        out.2 ==> out.0 <= out.1 < self.sh.ng
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (usize, usize, bool)) {
        let SpanTask { sh, ids, lo, hi, gix } = self;
        let mut gix = gix;
        let shr: &Shape = &*sh;
        let idr: &Vec<Vec<u32>> = &*ids;
        match chunk_range(shr, idr, lo, hi, &mut gix) {
            Some((a, b)) => (a, b, true),
            None => (0, 0, false),
        }
    }
}

fn null_flags(ids: &Vec<Vec<u32>>, lo: usize, hi: usize, flags: &mut Vec<bool>)
    requires
        old(flags)@.len() == ids@.len(),
        forall|k: int| 0 <= k < ids@.len() ==> hi <= (#[trigger] ids@[k])@.len(),
    ensures final(flags)@.len() == ids@.len(),
    no_unwind
{
    let m = ids.len();
    let mut k: usize = 0;
    while k < m
        invariant
            m == ids@.len(),
            k <= m,
            flags@.len() == m,
            forall|k2: int| 0 <= k2 < ids@.len() ==> hi <= (#[trigger] ids@[k2])@.len(),
        decreases m - k,
    {
        let l = &ids[k];
        let mut r: usize = lo;
        while r < hi
            invariant
                flags@.len() == m,
                k < m,
                hi <= l@.len(),
            decreases hi - r,
        {
            if l[r] == NULL_ID {
                flags[k] = true;
                r = hi;
            } else {
                r = r + 1;
            }
        }
        k = k + 1;
    }
}

/// One NULL scan task: which inputs have a NULL-padded id among rows `lo .. hi`.
pub struct NullTask {
    pub ids: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub flags: Vec<bool>,
}

impl WorkerTask for NullTask {
    type Output = Vec<bool>;

    open spec fn pre(&self) -> bool {
        &&& self.flags@.len() == (*self.ids)@.len()
        &&& forall|k: int| 0 <= k < (*self.ids)@.len() ==> self.hi <= (#[trigger] (*self.ids)@[k])@.len()
    }

    open spec fn post(&self, out: Vec<bool>) -> bool {
        out@.len() == (*self.ids)@.len()
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<bool>) {
        let NullTask { ids, lo, hi, flags } = self;
        let mut flags = flags;
        let idr: &Vec<Vec<u32>> = &*ids;
        null_flags(idr, lo, hi, &mut flags);
        flags
    }
}

fn copy_lists(ids: &Vec<Vec<u32>>) -> (r: Vec<Vec<u32>>)
    ensures idv(r@) == idv(ids@), r@.len() == ids@.len(),
{
    let m = ids.len();
    let mut out: Vec<Vec<u32>> = Vec::with_capacity(m);
    let mut k: usize = 0;
    while k < m
        invariant
            m == ids@.len(),
            k <= m,
            out@.len() == k,
            forall|q: int| 0 <= q < k ==> (#[trigger] out@[q])@ == ids@[q]@,
        decreases m - k,
    {
        let l = &ids[k];
        let mut v: Vec<u32> = Vec::with_capacity(l.len());
        v.extend_from_slice(l.as_slice());
        proof {
            assert forall|j: int| 0 <= j < l@.len() implies #[trigger] v@[j] == l@[j] by {
                assert(vstd::pervasive::cloned::<u32>(l@[j], v@[j]));
            }
            assert(v@ =~= l@);
        }
        out.push(v);
        k = k + 1;
    }
    proof {
        assert(idv(out@) =~= idv(ids@));
    }
    out
}

/// The parallel context of one call: the worker bound and, for a list large enough for tasks, a shared copy of its
/// id lists.
pub struct Par {
    pub workers: usize,
    pub shared: Option<Arc<Vec<Vec<u32>>>>,
    /// The tuple list stands for every row of its inputs: value ranges are taken over whole columns.
    pub all: bool,
}

pub open spec fn shared_ok(par: &Par, ids: Seq<Vec<u32>>) -> bool {
    &&& 1 <= par.workers <= MAX_WORKERS
    &&& match par.shared {
        Some(a) => idv((*a)@) == idv(ids),
        None => true,
    }
}

/// The parallel context: a copy of the id lists when the list has enough tuples for two tasks.
fn make_par(ids: &Vec<Vec<u32>>, n: usize, workers: usize) -> (par: Par)
    requires 1 <= workers <= MAX_WORKERS,
    ensures shared_ok(&par, ids@), par.workers == workers,
{
    if workers > 1 && n >= 2 * CHUNK_ROWS {
        let c = copy_lists(ids);
        Par { workers, shared: Some(Arc::new(c)), all: false }
    } else {
        Par { workers, shared: None, all: false }
    }
}

/// An integer column whose value range a key needs.
pub enum RCol {
    I32(&'static [i32]),
    I64(&'static [i64]),
}

pub open spec fn rcol_len(c: RCol) -> nat {
    match c {
        RCol::I32(v) => v@.len(),
        RCol::I64(v) => v@.len(),
    }
}

pub open spec fn rcol_bounds(c: RCol, lo: i64, hi: i64) -> bool {
    &&& lo <= hi
    &&& match c {
        RCol::I32(_) => i32::MIN <= lo && hi <= i32::MAX,
        RCol::I64(_) => true,
    }
}

fn rcol_get(c: &RCol, id: usize) -> (r: i64)
    requires id < rcol_len(*c),
    ensures rcol_bounds(*c, r, r),
    no_unwind
{
    match c {
        RCol::I32(v) => v[id] as i64,
        RCol::I64(v) => v[id],
    }
}

/// The smallest and largest value of `col[id]` over ids `l[lo .. hi]` below `len` (`seen`: some id was).
fn range_scan(col: &RCol, len: usize, l: &Vec<u32>, lo: usize, hi: usize) -> (r: (i64, i64, bool))
    requires rcol_len(*col) == len, lo <= hi <= l@.len(),
    ensures rcol_bounds(*col, r.0, r.1),
    no_unwind
{
    let mut a: i64 = 0;
    let mut b: i64 = 0;
    let mut seen = false;
    let mut r: usize = lo;
    while r < hi
        invariant rcol_len(*col) == len, lo <= r <= hi, hi <= l@.len(), rcol_bounds(*col, a, b),
        decreases hi - r,
    {
        let id = l[r] as usize;
        if id < len {
            let x = rcol_get(col, id);
            if !seen {
                a = x;
                b = x;
                seen = true;
            } else {
                if x < a { a = x; }
                if x > b { b = x; }
            }
        }
        r = r + 1;
    }
    (a, b, seen)
}

/// The smallest and largest value of `col[id]` over the ids `lo .. hi` of the column (`seen`: some id was).
fn range_span(col: &RCol, len: usize, lo: usize, hi: usize) -> (r: (i64, i64, bool))
    requires rcol_len(*col) == len, lo <= hi <= len,
    ensures rcol_bounds(*col, r.0, r.1),
    no_unwind
{
    let mut a: i64 = 0;
    let mut b: i64 = 0;
    let mut seen = false;
    let mut id: usize = lo;
    while id < hi
        invariant rcol_len(*col) == len, lo <= id <= hi, hi <= len, rcol_bounds(*col, a, b),
        decreases hi - id,
    {
        let x = rcol_get(col, id);
        if !seen {
            a = x;
            b = x;
            seen = true;
        } else {
            if x < a { a = x; }
            if x > b { b = x; }
        }
        id = id + 1;
    }
    (a, b, seen)
}

/// One whole-column range task: the value range of a column over its ids `lo .. hi`.
pub struct ColRangeTask {
    pub col: RCol,
    pub len: usize,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for ColRangeTask {
    type Output = (i64, i64, bool);

    open spec fn pre(&self) -> bool {
        &&& rcol_len(self.col) == self.len
        &&& self.lo <= self.hi <= self.len
    }

    open spec fn post(&self, out: (i64, i64, bool)) -> bool {
        rcol_bounds(self.col, out.0, out.1)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (i64, i64, bool)) {
        let ColRangeTask { col, len, lo, hi } = self;
        range_span(&col, len, lo, hi)
    }
}

/// The value range of a whole column (`(0, 0)` without a row): on tasks for a long column.
fn range_all(col: RCol, len: usize, workers: usize, dispatch: &mut Dispatch) -> (r: (i64, i64))
    requires rcol_len(col) == len, 1 <= workers <= MAX_WORKERS,
    ensures rcol_bounds(col, r.0, r.1),
{
    let mut nt = len / CHUNK_ROWS;
    if nt > workers {
        nt = workers;
    }
    if nt < 2 {
        let (a, b, _) = range_span(&col, len, 0, len);
        return (a, b);
    }
    let size = len / nt;
    proof {
        assert(size * nt <= len) by (nonlinear_arith) requires size == len / nt, nt >= 1;
    }
    let mut tasks: Vec<ColRangeTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            nt <= MAX_WORKERS,
            size * nt <= len,
            rcol_len(col) == len,
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> (#[trigger] tasks@[q]).pre() && tasks@[q].col == col,
        decreases nt - i,
    {
        proof {
            assert(i * size <= len) by (nonlinear_arith) requires i < nt, size * nt <= len, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= len) by (nonlinear_arith) requires i + 1 < nt, size * nt <= len, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { len } else { lo + size };
        let c2 = match &col {
            RCol::I32(v) => RCol::I32(v),
            RCol::I64(v) => RCol::I64(v),
        };
        tasks.push(ColRangeTask { col: c2, len, lo, hi });
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            let (a, b, _) = range_span(&col, len, 0, len);
            return (a, b);
        },
    };
    let mut a: i64 = 0;
    let mut b: i64 = 0;
    let mut seen = false;
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            outs@.len() == nt,
            ts.len() == nt,
            forall|j: int| 0 <= j < nt ==> (#[trigger] ts[j]).post(outs@[j]) && ts[j].col == col,
            rcol_bounds(col, a, b),
        decreases nt - q,
    {
        let (x, y, s) = outs[q];
        proof {
            assert(ts[q as int].post(outs@[q as int]));
        }
        if s {
            if !seen {
                a = x;
                b = y;
                seen = true;
            } else {
                if x < a { a = x; }
                if y > b { b = y; }
            }
        }
        q = q + 1;
    }
    (a, b)
}

/// One range task: the value range of a column over ids `lo .. hi` of input `k`'s list.
pub struct RangeTask {
    pub col: RCol,
    pub len: usize,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub k: usize,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for RangeTask {
    type Output = (i64, i64, bool);

    open spec fn pre(&self) -> bool {
        &&& rcol_len(self.col) == self.len
        &&& self.k < (*self.ids)@.len()
        &&& self.lo <= self.hi <= (*self.ids)@[self.k as int]@.len()
    }

    open spec fn post(&self, out: (i64, i64, bool)) -> bool {
        rcol_bounds(self.col, out.0, out.1)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (i64, i64, bool)) {
        let RangeTask { col, len, ids, k, lo, hi } = self;
        let idr: &Vec<Vec<u32>> = &*ids;
        let l: &Vec<u32> = &idr[k];
        range_scan(&col, len, l, lo, hi)
    }
}

/// The value range of `col[id]` over the ids of input `k` in the tuple list (`(0, 0)` without one): on tasks for
/// a large list.
fn range_col(col: RCol, len: usize, ids: &Vec<Vec<u32>>, k: usize, n: usize, par: &Par, dispatch: &mut Dispatch) -> (r: (i64, i64))
    requires
        rcol_len(col) == len,
        k < ids@.len(),
        ids@[k as int]@.len() == n,
        shared_ok(par, ids@),
    ensures rcol_bounds(col, r.0, r.1),
{
    // a column much shorter than the list (a small joined input): its whole range, not one read per tuple
    if par.all || len <= n / RANGE_SHORT {
        return range_all(col, len, par.workers, dispatch);
    }
    let shared: Arc<Vec<Vec<u32>>> = match &par.shared {
        Some(a) => a.clone(),
        None => {
            let (a, b, _) = range_scan(&col, len, &ids[k], 0, n);
            return (a, b);
        },
    };
    proof {
        assert(idv((*shared)@).len() == (*shared)@.len());
        assert(idv(ids@).len() == ids@.len());
        assert(idv((*shared)@)[k as int] == (*shared)@[k as int]@);
        assert(idv(ids@)[k as int] == ids@[k as int]@);
        assert((*shared)@[k as int]@.len() == n);
    }
    let mut nt = n / CHUNK_ROWS;
    if nt > par.workers {
        nt = par.workers;
    }
    if nt < 2 {
        let (a, b, _) = range_scan(&col, len, &ids[k], 0, n);
        return (a, b);
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let mut tasks: Vec<RangeTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            nt <= MAX_WORKERS,
            size * nt <= n,
            k < (*shared)@.len(),
            (*shared)@[k as int]@.len() == n,
            rcol_len(col) == len,
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> (#[trigger] tasks@[q]).pre() && tasks@[q].col == col,
        decreases nt - i,
    {
        proof {
            assert(i * size <= n) by (nonlinear_arith) requires i < nt, size * nt <= n, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= n) by (nonlinear_arith) requires i + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { n } else { lo + size };
        let c2 = match &col {
            RCol::I32(v) => RCol::I32(v),
            RCol::I64(v) => RCol::I64(v),
        };
        tasks.push(RangeTask { col: c2, len, ids: shared.clone(), k, lo, hi });
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            let (a, b, _) = range_scan(&col, len, &ids[k], 0, n);
            return (a, b);
        },
    };
    let mut a: i64 = 0;
    let mut b: i64 = 0;
    let mut seen = false;
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            outs@.len() == nt,
            ts.len() == nt,
            forall|j: int| 0 <= j < nt ==> (#[trigger] ts[j]).post(outs@[j]) && ts[j].col == col,
            rcol_bounds(col, a, b),
        decreases nt - q,
    {
        let (x, y, s) = outs[q];
        proof {
            assert(ts[q as int].post(outs@[q as int]));
        }
        if s {
            if !seen {
                a = x;
                b = y;
                seen = true;
            } else {
                if x < a { a = x; }
                if y > b { b = y; }
            }
        }
        q = q + 1;
    }
    (a, b)
}


// =========================================================================================== running the grouping

/// Which inputs hold a NULL-padded id in the tuple list (on tasks for a large list).
fn null_scan(ids: &Vec<Vec<u32>>, n: usize, par: &Par, dispatch: &mut Dispatch) -> (r: Vec<bool>)
    requires ids_ok(idv(ids@), n as int), shared_ok(par, ids@),
    ensures r@.len() == ids@.len(),
{
    let m = ids.len();
    let mut flags: Vec<bool> = vec![false; m];
    proof {
        assert forall|k: int| 0 <= k < ids@.len() implies n <= (#[trigger] ids@[k])@.len() by {
            assert(idv(ids@)[k] == ids@[k]@);
        }
    }
    let shared: Arc<Vec<Vec<u32>>> = match &par.shared {
        Some(a) => a.clone(),
        None => {
            null_flags(ids, 0, n, &mut flags);
            return flags;
        },
    };
    let mut nt = n / CHUNK_ROWS;
    if nt > par.workers {
        nt = par.workers;
    }
    if nt < 2 {
        null_flags(ids, 0, n, &mut flags);
        return flags;
    }
    proof {
        assert(idv((*shared)@).len() == (*shared)@.len());
        assert(idv(ids@).len() == ids@.len());
        assert forall|k: int| 0 <= k < (*shared)@.len() implies n <= (#[trigger] (*shared)@[k])@.len() by {
            assert(idv((*shared)@)[k] == (*shared)@[k]@);
            assert(idv(ids@)[k] == ids@[k]@);
        }
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let mut tasks: Vec<NullTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            nt <= MAX_WORKERS,
            size * nt <= n,
            m == (*shared)@.len(),
            forall|k: int| 0 <= k < (*shared)@.len() ==> n <= (#[trigger] (*shared)@[k])@.len(),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> (#[trigger] tasks@[q]).pre() && (*tasks@[q].ids)@.len() == m,
        decreases nt - i,
    {
        proof {
            assert(i * size <= n) by (nonlinear_arith) requires i < nt, size * nt <= n, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= n) by (nonlinear_arith) requires i + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { n } else { lo + size };
        let fl: Vec<bool> = vec![false; m];
        tasks.push(NullTask { ids: shared.clone(), lo, hi, flags: fl });
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            null_flags(ids, 0, n, &mut flags);
            return flags;
        },
    };
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            outs@.len() == nt,
            ts.len() == nt,
            forall|j: int| 0 <= j < nt ==> (#[trigger] ts[j]).post(outs@[j]) && (*ts[j].ids)@.len() == m,
            flags@.len() == m,
        decreases nt - q,
    {
        let o = &outs[q];
        proof {
            assert(ts[q as int].post(outs@[q as int]));
        }
        let mut k: usize = 0;
        while k < m
            invariant
                k <= m,
                o@.len() == m,
                flags@.len() == m,
            decreases m - k,
        {
            if o[k] {
                flags[k] = true;
            }
            k = k + 1;
        }
        q = q + 1;
    }
    flags
}

/// Cells per group: the row count, the accumulators and (`vc`) the non-NULL counts.
pub fn cells_per(sh: &Shape) -> (cp: usize)
    requires shape_wf(*sh),
    ensures cp as int == 1 + sh.na + if sh.vc { sh.na as int } else { 0 }, 1 <= cp < 0x2_0000,
{
    if sh.vc { 1 + 2 * sh.na } else { 1 + sh.na }
}

pub fn window_bufs(sh: &Shape, w: usize) -> (r: (Vec<i64>, Vec<i128>, Vec<i64>, Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>))
    requires
        shape_wf(*sh),
        w * (1 + sh.na + if sh.vc { sh.na as int } else { 0 }) <= MAX_RANGE_CELLS,
    ensures
        r.0@.len() == w && zeros_i64(r.0@),
        r.1@.len() == w * sh.na && zeros_i128(r.1@),
        r.2@.len() == nnlen(*sh, w as int) && zeros_i64(r.2@),
        r.3@.len() == w,
        r.4@.len() == w,
        r.5@.len() == w * sh.na,
        r.6@.len() == nnlen(*sh, w as int),
{
    let na = sh.na;
    proof {
        let c = 1 + sh.na + if sh.vc { sh.na as int } else { 0 };
        assert(w * na <= w * c) by (nonlinear_arith) requires na <= c, w >= 0;
    }
    let wn = w * na;
    let nl: usize = if sh.vc { wn } else { 0 };
    // fresh pages for mid-size windows: the tasks fault them in, the calling thread writes no zeros
    (zero_i64_fresh(w), zero_i128_fresh(wn), zero_i64_fresh(nl), zero_usize_fresh(w), zero_i64_fresh(w), zero_i128_fresh(wn), zero_i64_fresh(nl))
}

/// Largest number of rows of a run list (its arrays are sized for one entry per row).
pub const MAX_RUN_ROWS: usize = usize::MAX / 0x2_0000;

pub fn run_bufs(sh: &Shape, cap: usize) -> (r: (Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>))
    requires shape_wf(*sh), cap <= MAX_RUN_ROWS,
    ensures
        r.0@.len() == cap,
        r.1@.len() == cap && zeros_i64(r.1@),
        r.2@.len() == cap * sh.na && zeros_i128(r.2@),
        r.3@.len() == nnlen(*sh, cap as int) && zeros_i64(r.3@),
{
    let na = sh.na;
    proof {
        assert(cap * na <= MAX_RUN_ROWS * 0x1_0000) by (nonlinear_arith) requires cap <= MAX_RUN_ROWS, na < 0x1_0000;
    }
    let cn = cap * na;
    let nl: usize = if sh.vc { cn } else { 0 };
    (zero_usize(cap), zero_i64(cap), zero_i128(cn), zero_i64(nl))
}

/// `run_bufs` in fresh pages: the arrays of a long-lived task buffer pool, zeroed by the kernel as the tasks touch them.
pub fn run_bufs_fresh(sh: &Shape, cap: usize) -> (r: (Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>))
    requires shape_wf(*sh), cap <= MAX_RUN_ROWS,
    ensures
        r.0@.len() == cap,
        r.1@.len() == cap && zeros_i64(r.1@),
        r.2@.len() == cap * sh.na && zeros_i128(r.2@),
        r.3@.len() == nnlen(*sh, cap as int) && zeros_i64(r.3@),
{
    let na = sh.na;
    proof {
        assert(cap * na <= MAX_RUN_ROWS * 0x1_0000) by (nonlinear_arith) requires cap <= MAX_RUN_ROWS, na < 0x1_0000;
    }
    let cn = cap * na;
    let nl: usize = if sh.vc { cn } else { 0 };
    (zero_usize_fresh(cap), zero_i64_fresh(cap), zero_i128_fresh(cn), zero_i64_fresh(nl))
}

/// All rows on the calling thread: over the whole digit space when it is small, else as one run list, else over
/// the list's own group range (`None`: too wide, or a row that cannot be accumulated).
fn serial_groups(sh: &Shape, ids: &Vec<Vec<u32>>) -> (r: Option<CList>)
    requires shape_wf(*sh), ids_ok(idv(ids@), sh.n as int),
    ensures r matches Some(l) ==> cl_ok(*sh, idv(ids@), 0, sh.n as int, l),
{
    let cp = cells_per(sh);
    let n = sh.n;
    let mut tup = zero_u32(ids.len());
    let mut gix = zero_usize(BLK);
    let mut st = zero_usize(BLK);
    let mut stk = zero_i64(stack_len(sh));
    let mut vals = zero_i128(BLK);
    let mut gb: usize = 0;
    let mut w: usize = sh.ng;
    if sh.ng > MAX_CELLS / cp {
        if n <= MAX_RUN_ROWS {
            let (mut pos, mut cnt, mut acc, mut nn) = run_bufs(sh, n);
            let (m, ok) = acc_rows_run(sh, ids, 0, n, &mut tup, &mut gix, &mut st, &mut stk, &mut vals, &mut pos, &mut cnt,
                &mut acc, &mut nn);
            if ok {
                return Some(trunc_list(sh, pos, cnt, acc, nn, m, Ghost(idv(ids@)), Ghost(0), Ghost(n as int)));
            }
        }
        let (a, b) = match chunk_range(sh, ids, 0, n, &mut gix) {
            Some(x) => x,
            None => {
                return None;
            },
        };
        gb = a;
        w = b - a + 1;
        if w > MAX_CELLS / cp {
            return None;
        }
    }
    proof {
        assert(w * cp <= MAX_CELLS) by (nonlinear_arith) requires w <= MAX_CELLS as int / cp as int, cp >= 1;
    }
    let (mut cnt, mut acc, mut nn, mut pos, mut ccnt, mut cacc, mut cnn) = window_bufs(sh, w);
    let (m, ok) = run_window(sh, ids, 0, n, gb, w, &mut tup, &mut gix, &mut st, &mut stk, &mut vals, &mut cnt, &mut acc, &mut nn,
        &mut pos, &mut ccnt, &mut cacc, &mut cnn);
    if !ok {
        return None;
    }
    Some(trunc_list(sh, pos, ccnt, cacc, cnn, m, Ghost(idv(ids@)), Ghost(0), Ghost(n as int)))
}

pub open spec fn out_ok(sh: Shape, iv: Seq<Seq<u32>>, o: (Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>, usize, bool), lo: int,
    hi: int) -> bool {
    o.5 ==> cmp_ok(sh, iv, lo, hi, o.0@, o.1@, o.2@, o.3@, o.4 as int)
}

/// The exact lists of the chunks' task outputs, in reverse chunk order (`None`: a task that failed).
fn rev_lists(sh: &Shape, outs: Vec<(Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>, usize, bool)>, size: usize, nt: usize,
    Ghost(iv): Ghost<Seq<Seq<u32>>>) -> (r: Option<Vec<CList>>)
    requires
        shape_wf(*sh),
        1 <= nt,
        size * nt <= sh.n,
        outs@.len() == nt,
        forall|j: int| 0 <= j < nt ==> #[trigger] out_ok(*sh, iv, outs@[j], chunk_lo(j, size as int, nt as int, sh.n as int),
            chunk_lo(j + 1, size as int, nt as int, sh.n as int)),
    ensures
        r matches Some(rev) ==> rev@.len() == nt && rev_ok(*sh, iv, rev@, size as int, nt as int, sh.n as int),
{
    let ghost s = *sh;
    let ghost n = sh.n as int;
    let mut outs = outs;
    let ghost o0 = outs@;
    let mut rev: Vec<CList> = Vec::new();
    let mut q: usize = nt;
    while q > 0
        invariant
            q <= nt,
            *sh == s,
            shape_wf(s),
            n == s.n,
            size * nt <= n,
            o0.len() == nt,
            outs@ == o0.subrange(0, q as int),
            forall|j: int| 0 <= j < nt ==> #[trigger] out_ok(s, iv, o0[j], chunk_lo(j, size as int, nt as int, n), chunk_lo(j + 1, size as int, nt as int, n)),
            rev@.len() == nt - q,
            rev_ok(s, iv, rev@, size as int, nt as int, n),
        decreases q,
    {
        let ghost before = rev@;
        let o = match outs.pop() {
            Some(o) => o,
            None => {
                return None;
            },
        };
        let (p, c, a, v, m, ok) = o;
        proof {
            let jj = q - 1;
            assert(o == o0[jj]);
            assert(out_ok(s, iv, o0[jj], chunk_lo(jj, size as int, nt as int, n), chunk_lo(jj + 1, size as int, nt as int, n)));
            assert(jj + 1 == q as int);
        }
        if !ok {
            return None;
        }
        let l = trunc_list(sh, p, c, a, v, m, Ghost(iv), Ghost(chunk_lo(q - 1, size as int, nt as int, n)),
            Ghost(chunk_lo(q as int, size as int, nt as int, n)));
        rev.push(l);
        proof {
            assert forall|x: int| 0 <= x < rev@.len() implies
                #[trigger] cl_ok(s, iv, chunk_lo(nt - 1 - x, size as int, nt as int, n), chunk_lo(nt - x, size as int, nt as int, n), rev@[x]) by {
                if x < before.len() {
                    assert(rev@[x] == before[x]);
                } else {
                    assert(x == nt - q);
                }
            }
        }
        q = q - 1;
    }
    Some(rev)
}

fn spans_of(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, nt: usize, size: usize, dispatch: &mut Dispatch)
    -> (r: Option<Vec<(usize, usize, bool)>>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        2 <= nt <= MAX_WORKERS,
        size * nt <= sha.n,
    ensures
        r matches Some(v) ==> v@.len() == nt && forall|q: int| 0 <= q < nt ==> (#[trigger] v@[q]).2 ==> v@[q].0 <= v@[q].1 < sha.ng,
{
    let n = sha.n;
    let nin = shared.len();
    let shr: &Shape = &**sha;
    let ghost s = *shr;
    let mut tasks: Vec<SpanTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            nt <= MAX_WORKERS,
            size * nt <= n,
            n == s.n,
            **sha == s,
            shape_wf(s),
            ids_ok(idv((**shared)@), n as int),
            nin == (**shared)@.len(),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> (#[trigger] tasks@[q]).pre() && *tasks@[q].sh == s,
        decreases nt - i,
    {
        proof {
            assert(i * size <= n) by (nonlinear_arith) requires i < nt, size * nt <= n, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= n) by (nonlinear_arith) requires i + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { n } else { lo + size };
        tasks.push(SpanTask { sh: sha.clone(), ids: shared.clone(), lo, hi, gix: zero_usize(BLK) });
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            return None;
        },
    };
    proof {
        assert forall|q: int| 0 <= q < nt implies (#[trigger] outs@[q]).2 ==> outs@[q].0 <= outs@[q].1 < s.ng by {
            assert(ts[q].post(outs@[q]));
        }
    }
    Some(outs)
}

/// The lists' groups follow each other in list order (the first of a list may continue the last before).
fn chained(rev: &Vec<CList>) -> bool {
    let mut have = false;
    let mut last: usize = 0;
    let mut x = rev.len();
    while x > 0
        invariant x <= rev@.len(),
        decreases x,
    {
        x = x - 1;
        let l = &rev[x];
        let m = l.pos.len();
        if m > 0 {
            if have && last > l.pos[0] {
                return false;
            }
            have = true;
            last = l.pos[m - 1];
        }
    }
    true
}

pub open spec fn rev_ok(sh: Shape, ids: Seq<Seq<u32>>, rev: Seq<CList>, size: int, nt: int, n: int) -> bool {
    forall|x: int| 0 <= x < rev.len() ==>
        #[trigger] cl_ok(sh, ids, chunk_lo(nt - 1 - x, size, nt, n), chunk_lo(nt - x, size, nt, n), rev[x])
}

/// The chunks' lists merged by concatenation (`None`: groups out of order, or an overflow).
fn chain_all(sh: &Shape, rev: Vec<CList>, size: usize, nt: usize, Ghost(ids): Ghost<Seq<Seq<u32>>>) -> (r: Option<CList>)
    requires
        shape_wf(*sh),
        1 <= nt,
        size * nt <= sh.n,
        rev@.len() == nt,
        rev_ok(*sh, ids, rev@, size as int, nt as int, sh.n as int),
    ensures r matches Some(l) ==> cl_ok(*sh, ids, 0, sh.n as int, l),
{
    let ghost n = sh.n as int;
    let e = empty_list(sh, Ghost(ids), Ghost(0));
    let CList { pos: mut mp, cnt: mut mc, acc: mut ma, nn: mut mn } = e;
    // room for every entry (the merge only appends)
    let mut tot: usize = 0;
    let mut x: usize = 0;
    while x < rev.len()
        decreases rev.len() - x,
    {
        let m = rev[x].pos.len();
        if tot <= usize::MAX - m {
            tot = tot + m;
        }
        x = x + 1;
    }
    mp.reserve(tot);
    mc.reserve(tot);
    match tot.checked_mul(sh.na) {
        Some(t) => {
            ma.reserve(t);
            if sh.vc {
                mn.reserve(t);
            }
        },
        None => {},
    }
    let mut rev = rev;
    let mut q: usize = 0;
    proof {
        assert(0 * size == 0) by (nonlinear_arith);
        assert(chunk_lo(0, size as int, nt as int, n) == 0);
    }
    while q < nt
        invariant
            shape_wf(*sh),
            n == sh.n,
            q <= nt,
            size * nt <= n,
            rev@.len() == nt - q,
            rev_ok(*sh, ids, rev@, size as int, nt as int, n),
            0 <= chunk_lo(q as int, size as int, nt as int, n) <= n,
            cmp_exact(*sh, ids, 0, chunk_lo(q as int, size as int, nt as int, n), mp@, mc@, ma@, mn@),
        decreases nt - q,
    {
        let ghost r0 = rev@;
        let l = match rev.pop() {
            Some(l) => l,
            None => {
                return None;
            },
        };
        proof {
            let x = (nt - q - 1) as int;
            assert(l == r0[x]);
            assert(cl_ok(*sh, ids, chunk_lo(nt - 1 - x, size as int, nt as int, n), chunk_lo(nt - x, size as int, nt as int, n), r0[x]));
            assert(nt - 1 - x == q);
            lemma_cbnd(q as int, size as int, nt as int, n);
            assert forall|y: int| 0 <= y < rev@.len() implies
                #[trigger] cl_ok(*sh, ids, chunk_lo(nt - 1 - y, size as int, nt as int, n), chunk_lo(nt - y, size as int, nt as int, n), rev@[y]) by {
                assert(rev@[y] == r0[y]);
            }
        }
        if !chain_add(sh, &mut mp, &mut mc, &mut ma, &mut mn, l, Ghost(ids), Ghost(chunk_lo(q as int, size as int, nt as int, n)),
            Ghost(chunk_lo(q + 1, size as int, nt as int, n))) {
            return None;
        }
        q = q + 1;
    }
    Some(CList { pos: mp, cnt: mc, acc: ma, nn: mn })
}

/// The chunks' lists merged into one dense array over their union range, compacted (`None`: too wide, or an
/// overflow).
fn dense_all(sh: &Shape, rev: Vec<CList>, size: usize, nt: usize, Ghost(ids): Ghost<Seq<Seq<u32>>>) -> (r: Option<CList>)
    requires
        shape_wf(*sh),
        1 <= nt,
        size * nt <= sh.n,
        rev@.len() == nt,
        rev_ok(*sh, ids, rev@, size as int, nt as int, sh.n as int),
    ensures r matches Some(l) ==> cl_ok(*sh, ids, 0, sh.n as int, l),
{
    let ghost n = sh.n as int;
    let cp = cells_per(sh);
    let mut have = false;
    let mut gmin: usize = 0;
    let mut gmax: usize = 0;
    let mut x: usize = 0;
    while x < rev.len()
        invariant gmin <= gmax || !have,
        decreases rev.len() - x,
    {
        let l = &rev[x];
        let m = l.pos.len();
        if m > 0 {
            let a = l.pos[0];
            let b = l.pos[m - 1];
            if !have {
                gmin = a;
                gmax = b;
                have = true;
            } else {
                if a < gmin {
                    gmin = a;
                }
                if b > gmax {
                    gmax = b;
                }
            }
            if gmin > gmax {
                return None;
            }
        }
        x = x + 1;
    }
    if gmin > gmax || gmax >= sh.ng {
        return None;
    }
    let w = gmax - gmin + 1;
    if w > MAX_CELLS / cp {
        return None;
    }
    proof {
        assert(w * cp <= MAX_CELLS) by (nonlinear_arith) requires w <= MAX_CELLS as int / cp as int, cp >= 1;
    }
    let gb = gmin;
    let (mut gc, mut ga, mut gn, mut pos, mut ccnt, mut cacc, mut cnn) = window_bufs(sh, w);
    proof {
        lemma_arr_empty(*sh, ids, 0, gb as int, w as int, gc@, ga@, gn@);
        assert(0 * size == 0) by (nonlinear_arith);
        assert(chunk_lo(0, size as int, nt as int, n) == 0);
    }
    let mut rev = rev;
    let mut q: usize = 0;
    while q < nt
        invariant
            shape_wf(*sh),
            n == sh.n,
            q <= nt,
            size * nt <= n,
            rev@.len() == nt - q,
            rev_ok(*sh, ids, rev@, size as int, nt as int, n),
            0 <= chunk_lo(q as int, size as int, nt as int, n) <= n,
            arr_ok(*sh, ids, 0, chunk_lo(q as int, size as int, nt as int, n), gb as int, w as int, gc@, ga@, gn@),
        decreases nt - q,
    {
        let ghost r0 = rev@;
        let l = match rev.pop() {
            Some(l) => l,
            None => {
                return None;
            },
        };
        proof {
            let x = (nt - q - 1) as int;
            assert(l == r0[x]);
            assert(cl_ok(*sh, ids, chunk_lo(nt - 1 - x, size as int, nt as int, n), chunk_lo(nt - x, size as int, nt as int, n), r0[x]));
            assert(nt - 1 - x == q);
            lemma_cbnd(q as int, size as int, nt as int, n);
            assert forall|y: int| 0 <= y < rev@.len() implies
                #[trigger] cl_ok(*sh, ids, chunk_lo(nt - 1 - y, size as int, nt as int, n), chunk_lo(nt - y, size as int, nt as int, n), rev@[y]) by {
                assert(rev@[y] == r0[y]);
            }
        }
        if !dense_add(sh, &mut gc, &mut ga, &mut gn, gb, w, &l, Ghost(ids), Ghost(chunk_lo(q as int, size as int, nt as int, n)),
            Ghost(chunk_lo(q + 1, size as int, nt as int, n))) {
            return None;
        }
        q = q + 1;
    }
    let m = compact(sh, &gc, &ga, &gn, gb, w, &mut pos, &mut ccnt, &mut cacc, &mut cnn, Ghost(ids), Ghost(0), Ghost(n));
    Some(trunc_list(sh, pos, ccnt, cacc, cnn, m, Ghost(ids), Ghost(0), Ghost(n)))
}

/// The compact list of all rows: on the calling thread, or on tasks over contiguous chunks, each over the whole digit
/// space when it is small or else over its own group span, merged on the calling thread (`None`: a row that cannot
/// be accumulated, an overflow, or groups too wide).
fn run_groups(sha: &Arc<Shape>, ids: &Vec<Vec<u32>>, par: &Par, dispatch: &mut Dispatch) -> (r: Option<CList>)
    requires
        shape_wf(**sha),
        ids_ok(idv(ids@), sha.n as int),
        shared_ok(par, ids@),
    ensures
        r matches Some(l) ==> cl_ok(**sha, idv(ids@), 0, sha.n as int, l),
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = idv(ids@);
    let n = sh.n;
    let ng = sh.ng;
    let cp = cells_per(sh);
    if sh.na > MAX_BLK_ARGS {
        return None;
    }
    let sl = stack_len(sh);
    let na = sh.na;
    let mut nt = n / CHUNK_ROWS;
    if nt > par.workers {
        nt = par.workers;
    }
    // many tuples per group: every task's window spans the whole group space, so fewer tasks (about four tuples
    // per group of the space per task) keep the windows' memory and their merge small
    let per = n / ng;
    if per >= 16 && nt > per / 4 {
        nt = per / 4;
    }
    if nt < 2 {
        return serial_groups(sh, ids);
    }
    let shared: Arc<Vec<Vec<u32>>> = match &par.shared {
        Some(a) => a.clone(),
        None => {
            return serial_groups(sh, ids);
        },
    };
    let nin = ids.len();
    proof {
        assert(idv((*shared)@) == iv);
        assert(idv((*shared)@).len() == (*shared)@.len());
        assert(iv.len() == ids@.len());
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let mut gbs: Vec<usize> = Vec::new();
    let mut ws: Vec<usize> = Vec::new();
    let tlim = MAX_TASK_CELLS / cp;
    proof {
        assert(tlim * cp <= MAX_TASK_CELLS) by (nonlinear_arith) requires tlim <= MAX_TASK_CELLS as int / cp as int, cp >= 1;
    }
    if ng <= tlim / nt {
        proof {
            assert(tlim / nt <= tlim) by (nonlinear_arith) requires nt >= 1, tlim >= 0;
            assert(ng * cp <= tlim * cp) by (nonlinear_arith) requires ng <= tlim, cp >= 0;
        }
        let mut q: usize = 0;
        while q < nt
            invariant
                q <= nt,
                ng == s.ng,
                1 <= ng,
                ng * cp <= MAX_TASK_CELLS,
                cp as int == 1 + s.na + if s.vc { s.na as int } else { 0 },
                gbs@.len() == q,
                ws@.len() == q,
                forall|j: int| 0 <= j < q ==> 1 <= #[trigger] ws@[j] && gbs@[j] + ws@[j] <= ng
                    && ws@[j] * cp <= MAX_RANGE_CELLS,
            decreases nt - q,
        {
            let ghost (g0, w0) = (gbs@, ws@);
            gbs.push(0);
            ws.push(ng);
            proof {
                assert forall|j2: int| 0 <= j2 < q + 1 implies 1 <= #[trigger] ws@[j2] && gbs@[j2] + ws@[j2] <= ng
                    && ws@[j2] * cp <= MAX_RANGE_CELLS by {
                    if j2 < q {
                        assert(ws@[j2] == w0[j2] && gbs@[j2] == g0[j2]);
                    } else {
                        assert(ws@[j2] == ng && gbs@[j2] == 0);
                    }
                }
            }
            q = q + 1;
        }
    } else {
        // rounds of chunk tasks (run lists or narrow windows), chained in chunk order
        if !crate::agent::aggregation::dense::chunked_accumulation::runs_doomed(sh, ids, par.workers) {
            match crate::agent::aggregation::dense::chunked_accumulation::chunk_groups(sha, &shared, par.workers, dispatch) {
                Some(l) => {
                    return Some(l);
                },
                None => {},
            }
        }
        if crate::agent::aggregation::dense::chunked_accumulation::spans_doomed(sh, ids, nt, size, cp) {
            return None;
        }
        let spans = match spans_of(sha, &shared, nt, size, dispatch) {
            Some(v) => v,
            None => {
                return None;
            },
        };
        let mut total: usize = 0;
        let mut q: usize = 0;
        while q < nt
            invariant
                q <= nt,
                ng == s.ng,
                spans@.len() == nt,
                forall|j: int| 0 <= j < nt ==> (#[trigger] spans@[j]).2 ==> spans@[j].0 <= spans@[j].1 < ng,
                cp as int == 1 + s.na + if s.vc { s.na as int } else { 0 },
                cp >= 1,
                total <= MAX_RANGE_CELLS,
                *sh == s,
                **sha == s,
                shape_wf(s),
                iv == idv(ids@),
                ids_ok(iv, n as int),
                n == s.n,
                gbs@.len() == q,
                ws@.len() == q,
                forall|j: int| 0 <= j < q ==> 1 <= #[trigger] ws@[j] && gbs@[j] + ws@[j] <= ng
                    && ws@[j] * cp <= MAX_RANGE_CELLS,
            decreases nt - q,
        {
            let (a, b, ok) = spans[q];
            proof {
                assert(spans@[q as int].2 ==> spans@[q as int].0 <= spans@[q as int].1 < ng);
            }
            if !ok {
                return None;
            }
            let w = b - a + 1;
            if w > MAX_RANGE_CELLS / cp {
                return None;
            }
            proof {
                assert(w * cp <= MAX_RANGE_CELLS) by (nonlinear_arith) requires w <= MAX_RANGE_CELLS as int / cp as int, cp >= 1;
            }
            let c = w * cp;
            if total > MAX_RANGE_CELLS - c {
                return None;
            }
            total = total + c;
            let ghost (g0, w0) = (gbs@, ws@);
            gbs.push(a);
            ws.push(w);
            proof {
                assert forall|j2: int| 0 <= j2 < q + 1 implies 1 <= #[trigger] ws@[j2] && gbs@[j2] + ws@[j2] <= ng
                    && ws@[j2] * cp <= MAX_RANGE_CELLS by {
                    if j2 < q {
                        assert(ws@[j2] == w0[j2] && gbs@[j2] == g0[j2]);
                    } else {
                        assert(ws@[j2] == w && gbs@[j2] == a);
                    }
                }
            }
            q = q + 1;
        }
    }
    let mut tasks: Vec<AggTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            nt <= MAX_WORKERS,
            size * nt <= n,
            n == s.n,
            ng == s.ng,
            na == s.na,
            **sha == s,
            *sh == s,
            shape_wf(s),
            idv((*shared)@) == iv,
            ids_ok(iv, n as int),
            nin == (*shared)@.len(),
            cp as int == 1 + s.na + if s.vc { s.na as int } else { 0 },
            gbs@.len() == nt,
            ws@.len() == nt,
            forall|j: int| 0 <= j < nt ==> 1 <= #[trigger] ws@[j] && gbs@[j] + ws@[j] <= ng && ws@[j] * cp <= MAX_RANGE_CELLS,
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& *tasks@[q].sh == s
                &&& idv((*tasks@[q].ids)@) == iv
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, n as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, n as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, n as int);
            assert(i * size <= n) by (nonlinear_arith) requires i < nt, size * nt <= n, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= n) by (nonlinear_arith) requires i + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { n } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, n as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, n as int));
            assert(1 <= ws@[i as int] && gbs@[i as int] + ws@[i as int] <= ng && ws@[i as int] * cp <= MAX_RANGE_CELLS);
        }
        let gb = gbs[i];
        let w = ws[i];
        let (cnt, acc, nn, pos, ccnt, cacc, cnn) = window_bufs(sh, w);
        let task = AggTask { sh: sha.clone(), ids: shared.clone(), lo, hi, gb, w, tup: zero_u32(nin), gix: zero_usize(BLK),
            st: zero_usize(BLK), stk: zero_i64(sl), vals: zero_i128(BLK), cnt, acc, nn, pos, ccnt, cacc, cnn };
        proof {
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            return None;
        },
    };
    proof {
        assert forall|j: int| 0 <= j < nt implies #[trigger] out_ok(s, iv, outs@[j], chunk_lo(j, size as int, nt as int, n as int),
            chunk_lo(j + 1, size as int, nt as int, n as int)) by {
            assert(ts[j].post(outs@[j]));
        }
    }
    let rev = rev_lists(sh, outs, size, nt, Ghost(iv))?;
    if chained(&rev) {
        chain_all(sh, rev, size, nt, Ghost(iv))
    } else {
        dense_all(sh, rev, size, nt, Ghost(iv))
    }
}

// =========================================================================================== compiling the keys

/// How the value of one GROUP BY key is rebuilt from its digit.
#[derive(Clone, Copy)]
pub enum KeyOut {
    /// Dictionary entry `d`: `bytes[offs[d] .. offs[d + 1]]`.
    Text { offs: &'static [u32], bytes: &'static [u8] },
    /// The integer `lo + d`.
    Int { lo: i64 },
    /// The date of stored day `lo + d` (days since 1970-01-01).
    Date { lo: i64 },
    /// The numeric of coefficient `lo + d`.
    Num { lo: i64, scale: u32 },
    /// Sorted-dictionary code `d` (`base_tables::TCol::Dk`): NULL for the entry count, else entry `d`.
    Dk { offs: &'static [u64], bytes: &'static [u8] },
}

pub open spec fn dentry(offs: Seq<u32>, bytes: Seq<u8>, d: int) -> Seq<u8> {
    bytes.subrange(offs[d] as int, offs[d + 1] as int)
}

pub open spec fn keyval(ko: KeyOut, d: int) -> Val {
    match ko {
        KeyOut::Text { offs, bytes } => Val::Text(dentry(offs@, bytes@, d)),
        KeyOut::Int { lo } => Val::Int(lo + d),
        KeyOut::Date { lo } => Val::Date(lo + d - 10957),
        KeyOut::Num { lo, scale } => Val::Num { coeff: lo + d, scale: scale as nat },
        KeyOut::Dk { offs, bytes } => if d == offs@.len() - 1 { Val::Null } else { Val::Text(dk_entry(offs@, bytes@, d)) },
    }
}

pub open spec fn ktag(ko: KeyOut) -> (u8, u32) {
    match ko {
        KeyOut::Text { .. } => (6u8, 0u32),
        KeyOut::Int { .. } => (2u8, 0u32),
        KeyOut::Date { .. } => (4u8, 0u32),
        KeyOut::Num { lo, scale } => (3u8, scale),
        KeyOut::Dk { .. } => (6u8, 0u32),
    }
}

pub open spec fn keyout_wf(ko: KeyOut, rad: int) -> bool {
    match ko {
        KeyOut::Text { offs, bytes } => {
            &&& 1 <= offs@.len()
            &&& rad <= offs@.len() - 1
            &&& forall|d: int| 0 <= d < offs@.len() - 1 ==> #[trigger] offs@[d] <= offs@[d + 1] <= bytes@.len()
        },
        KeyOut::Int { lo } => lo + rad - 1 <= i64::MAX,
        KeyOut::Date { lo } => i32::MIN <= lo - 10957 && lo + rad - 1 - 10957 <= i32::MAX,
        KeyOut::Num { lo, scale } => lo + rad - 1 <= i64::MAX,
        KeyOut::Dk { offs, bytes } => dk_dict_wf(offs@, bytes@) && rad <= offs@.len(),
    }
}

/// Key `e` reads as value digits of `kc` (radix `rad`) whose values `keyval` are its SQL values, distinct per digit.
pub open spec fn key_vbound<'a, 'b>(db: Database, env: &Env<'a, 'b>, e: Expr, kc: KeyCol, ko: KeyOut, rad: int) -> bool {
    &&& forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kdigit(kc, rad, tup) is Some ==>
            eval_expr(db, env_row(db, env, tup), e) == Ok::<Val, SqlError>(keyval(ko, kdigit(kc, rad, tup)->Some_0))
    &&& forall|d1: int, d2: int| 0 <= d1 < rad && 0 <= d2 < rad && #[trigger] keyval(ko, d1) == #[trigger] keyval(ko, d2) ==> d1 == d2
    &&& keyout_wf(ko, rad)
}

/// `key_vbound`, and key `e` is NULL where the key column's input is NULL-padded.
pub open spec fn key_bound<'a, 'b>(db: Database, env: &Env<'a, 'b>, e: Expr, kc: KeyCol, ko: KeyOut, rad: int) -> bool {
    &&& key_vbound(db, env, e, kc, ko, rad)
    &&& forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kcnull(kc, tup) ==>
            eval_expr(db, env_row(db, env, tup), e) == Ok::<Val, SqlError>(Val::Null)
}

proof fn lemma_key_null<'a, 'b>(db: Database, env: &Env<'a, 'b>, i: int, k: usize, c: usize, tup: Seq<u32>)
    requires
        env_ok(env, db),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k, c),
        tuple_ok(db, env.inputs@, tup),
        k < tup.len(),
        tup[k as int] == NULL_ID,
    ensures
        eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(Val::Null),
{
    crate::agent::relations::conjunct_reads::lemma_env_col(db, env, tup, i);
    let p = i - env.ctx@.len();
    assert(env.posmap@[p] == (k, c));
    assert(c < input_width(&env.inputs@[k as int]));
    assert(slot_row(db, &env.inputs@[k as int], NULL_ID) == null_row(input_width(&env.inputs@[k as int])));
}

proof fn lemma_key_null_all<'a, 'b>(db: Database, env: &Env<'a, 'b>, i: int, k: usize, c: usize, kc: KeyCol)
    requires
        env_ok(env, db),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k, c),
        kc_k(kc) == k,
    ensures
        forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kcnull(kc, tup) ==>
            eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(Val::Null),
{
    assert forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kcnull(kc, tup) implies
        eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(Val::Null) by {
        lemma_key_null(db, env, i, k, c, tup);
    }
}

pub proof fn lemma_keyval_tag(ko: KeyOut, d: int)
    ensures has_tag(keyval(ko, d), ktag(ko)), !(ko is Dk) ==> !(keyval(ko, d) is Null),
{
}

pub proof fn lemma_key_cell<'a, 'b>(db: Database, env: &Env<'a, 'b>, i: int, k: usize, c: usize, t: usize, tup: Seq<u32>)
    requires
        env_ok(env, db),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k, c),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        tuple_ok(db, env.inputs@, tup),
        (tup[k as int] as int) < env.tabs.rows@[t as int],
        env.tabs.rows@[t as int] > 0,
    ensures
        eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat))
            == Ok::<Val, SqlError>(tcol_value(env.tabs.cols@[t as int][c as int], tup[k as int] as int)),
{
    crate::agent::relations::conjunct_reads::lemma_env_col(db, env, tup, i);
    let p = i - env.ctx@.len();
    assert(env.posmap@[p] == (k, c));
    assert(input_wf(db, &env.inputs@[k as int]));
    assert(t < crate::flat_tables::TABLE_COUNT);
    assert(table_ok(env.tabs, db, t as int));
    assert(c < table_width(t as int));
    let id = tup[k as int];
    assert(id != NULL_ID);
    assert(slot_row(db, &env.inputs@[k as int], id) == db.tables[t as int][id as int]);
    assert(db.tables[t as int][id as int][c as int] == tcol_value(env.tabs.cols@[t as int][c as int], id as int));
}

pub fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures r == (a@ == b@),
{
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant n == a@.len(), n == b@.len(), i <= n, forall|q: int| 0 <= q < i ==> a@[q] == b@[q],
        decreases n - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

fn dict_entry(offs: &'static [u32], bytes: &'static [u8], d: usize) -> (r: &'static [u8])
    requires d + 1 < offs@.len(), offs@[d as int] <= offs@[d + 1] <= bytes@.len(),
    ensures r@ == dentry(offs@, bytes@, d as int),
{
    let _bl = bytes.len();
    let lo = offs[d] as usize;
    let hi = offs[d + 1] as usize;
    slice_subrange(bytes, lo, hi)
}

pub open spec fn offs_ok(offs: Seq<u32>, bytes: Seq<u8>) -> bool {
    forall|d: int| 0 <= d < offs.len() - 1 ==> #[trigger] offs[d] <= offs[d + 1] <= bytes.len()
}

fn dict_distinct(offs: &'static [u32], bytes: &'static [u8], rad: usize) -> (r: bool)
    requires
        rad + 1 <= offs@.len(),
        offs_ok(offs@, bytes@),
    ensures
        r ==> forall|d1: int, d2: int| 0 <= d1 < rad && 0 <= d2 < rad && d1 != d2
            ==> #[trigger] dentry(offs@, bytes@, d1) != #[trigger] dentry(offs@, bytes@, d2),
{
    let mut a: usize = 0;
    while a < rad
        invariant
            rad + 1 <= offs@.len(),
            offs_ok(offs@, bytes@),
            a <= rad,
            forall|d1: int, d2: int| 0 <= d1 < a && 0 <= d2 < rad && d1 != d2
                ==> #[trigger] dentry(offs@, bytes@, d1) != #[trigger] dentry(offs@, bytes@, d2),
        decreases rad - a,
    {
        let ea = dict_entry(offs, bytes, a);
        let mut b: usize = a + 1;
        while b < rad
            invariant
                rad + 1 <= offs@.len(),
                offs_ok(offs@, bytes@),
                a < b <= rad || (a < rad && b == a + 1),
                ea@ == dentry(offs@, bytes@, a as int),
                forall|d2: int| a < d2 < b ==> #[trigger] dentry(offs@, bytes@, d2) != dentry(offs@, bytes@, a as int),
            decreases rad - b,
        {
            let eb = dict_entry(offs, bytes, b);
            if bytes_eq(ea, eb) {
                return false;
            }
            b = b + 1;
        }
        a = a + 1;
    }
    true
}

fn range_radix(lo: i64, hi: i64) -> (r: Option<usize>)
    requires lo <= hi,
    ensures r matches Some(rad) ==> 1 <= rad <= MAX_SPACE && rad as int == hi - lo + 1,
{
    let w = hi as i128 - lo as i128;
    if w >= MAX_SPACE as i128 {
        return None;
    }
    Some((w + 1) as usize)
}

proof fn lemma_range_eval<'a, 'b>(db: Database, env: &Env<'a, 'b>, i: usize, k: usize, c: usize, t: usize, kc: KeyCol, ko: KeyOut, rad: int)
    requires
        env_ok(env, db),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k, c),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        env.tabs.rows@[t as int] > 0,
        match kc {
            KeyCol::I32 { k: k2, v, len, lo } => k2 == k && len == env.tabs.rows@[t as int] && v@.len() == len
                && forall|id: int| 0 <= id < len ==> #[trigger] tcol_value(env.tabs.cols@[t as int][c as int], id) == keyval(ko, v@[id] as int - lo as int),
            KeyCol::I64 { k: k2, w: v, len, lo } => k2 == k && len == env.tabs.rows@[t as int] && v@.len() == len
                && forall|id: int| 0 <= id < len ==> #[trigger] tcol_value(env.tabs.cols@[t as int][c as int], id) == keyval(ko, v@[id] as int - lo as int),
            _ => false,
        },
    ensures
        forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kdigit(kc, rad, tup) is Some ==>
            eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(keyval(ko, kdigit(kc, rad, tup)->Some_0)),
{
    assert forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kdigit(kc, rad, tup) is Some implies
        eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(keyval(ko, kdigit(kc, rad, tup)->Some_0)) by {
        lemma_key_cell(db, env, i as int, k, c, t, tup);
    }
}

/// The key index of column `c` of table `t` says the column is stored sorted.
fn ix_sorted(tabs: &Tables, t: usize, c: usize) -> (r: bool) {
    if t < tabs.ix.len() && c < tabs.ix[t].len() {
        match &tabs.ix[t][c] {
            Some(ix) => ix.sorted,
            None => false,
        }
    } else {
        false
    }
}

/// A 32-bit key column: digit `v[id] - lo` over the range of its values in the list.
#[verifier::spinoff_prover]
fn key_i32<'a, 'b>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, i: usize, k: usize, c: usize, t: usize, v: &'static [i32], date: bool,
    scale: Option<u32>, par: &Par, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<(KeyCol, KeyOut, usize)>)
    requires
        shared_ok(par, rs.ids@),
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k, c),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        env.tabs.rows@[t as int] > 0,
        v@.len() == env.tabs.rows@[t as int],
        forall|id: int| 0 <= id < v@.len() ==> #[trigger] tcol_value(env.tabs.cols@[t as int][c as int], id) == if date {
            Val::Date(v@[id] as int - 10957)
        } else {
            match scale {
                None => Val::Int(v@[id] as int),
                Some(s) => Val::Num { coeff: v@[id] as int, scale: s as nat },
            }
        },
    ensures
        r matches Some((kc, ko, rad)) ==> kc_wf(kc) && 1 <= rad <= MAX_SPACE && kc_k(kc) == k
            && key_vbound(db, env, Expr::Col(i as nat), kc, ko, rad as int),
{
    let len = env.tabs.rows[t];
    proof {
        assert(rs.ids@[k as int]@.len() == rs.n);
        assert(input_wf(db, &env.inputs@[k as int]));
    }
    // a whole column stored sorted (its key index says so): its first and last values, no scan (the range only
    // sizes the digits; every row's digit is checked where it is read)
    let ends: Option<(i64, i64)> = if par.all && ix_sorted(env.tabs, t, c) && v[0] <= v[len - 1] {
        Some((v[0] as i64, v[len - 1] as i64))
    } else {
        None
    };
    let (lo, hi) = match ends {
        Some(e) => e,
        None => range_col(RCol::I32(v), len, rids, k, rn, par, dispatch),
    };
    let rad = range_radix(lo, hi)?;
    let ko = if date {
        if lo - 10957 < i32::MIN as i64 || hi - 10957 > i32::MAX as i64 {
            return None;
        }
        KeyOut::Date { lo }
    } else {
        match scale {
            None => KeyOut::Int { lo },
            Some(s) => KeyOut::Num { lo, scale: s },
        }
    };
    let kc = KeyCol::I32 { k, v, len, lo };
    proof {
        lemma_range_eval(db, env, i, k, c, t, kc, ko, rad as int);
    }
    Some((kc, ko, rad))
}

/// A 64-bit key column: digit `v[id] - lo` over the range of its values in the list.
#[verifier::spinoff_prover]
fn key_i64<'a, 'b>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, i: usize, k: usize, c: usize, t: usize, v: &'static [i64],
    scale: Option<u32>, par: &Par, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<(KeyCol, KeyOut, usize)>)
    requires
        shared_ok(par, rs.ids@),
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k, c),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        env.tabs.rows@[t as int] > 0,
        v@.len() == env.tabs.rows@[t as int],
        forall|id: int| 0 <= id < v@.len() ==> #[trigger] tcol_value(env.tabs.cols@[t as int][c as int], id) == match scale {
            None => Val::Int(v@[id] as int),
            Some(s) => Val::Num { coeff: v@[id] as int, scale: s as nat },
        },
    ensures
        r matches Some((kc, ko, rad)) ==> kc_wf(kc) && 1 <= rad <= MAX_SPACE && kc_k(kc) == k
            && key_vbound(db, env, Expr::Col(i as nat), kc, ko, rad as int),
{
    let len = env.tabs.rows[t];
    proof {
        assert(rs.ids@[k as int]@.len() == rs.n);
    }
    let ends: Option<(i64, i64)> = if par.all && ix_sorted(env.tabs, t, c) && v[0] <= v[len - 1] {
        Some((v[0], v[len - 1]))
    } else {
        None
    };
    let (lo, hi) = match ends {
        Some(e) => e,
        None => range_col(RCol::I64(v), len, rids, k, rn, par, dispatch),
    };
    let rad = range_radix(lo, hi)?;
    let ko = match scale {
        None => KeyOut::Int { lo },
        Some(s) => KeyOut::Num { lo, scale: s },
    };
    let kc = KeyCol::I64 { k, w: v, len, lo };
    proof {
        lemma_range_eval(db, env, i, k, c, t, kc, ko, rad as int);
    }
    Some((kc, ko, rad))
}

/// A dictionary key column: the digit is the code (the first entries must be distinct).
fn key_dict(k: usize, n: usize, codes: &'static [u8], offs: &'static [u32], bytes: &'static [u8]) -> (r: Option<(KeyCol, KeyOut, usize)>)
    requires
        1 <= offs@.len(),
        offs_ok(offs@, bytes@),
        codes@.len() == n,
    ensures
        r matches Some((kc, ko, rad)) ==> {
            &&& kc == (KeyCol::Dict { k, codes, len: n })
            &&& ko == (KeyOut::Text { offs, bytes })
            &&& kc_wf(kc)
            &&& 1 <= rad <= 256
            &&& keyout_wf(ko, rad as int)
            &&& forall|d1: int, d2: int| 0 <= d1 < rad && 0 <= d2 < rad && d1 != d2
                ==> #[trigger] dentry(offs@, bytes@, d1) != #[trigger] dentry(offs@, bytes@, d2)
        },
{
    let no = offs.len();
    let nd = no - 1;
    let rad = if nd > 256 { 256 } else { nd };
    if rad == 0 {
        return None;
    }
    if !dict_distinct(offs, bytes, rad) {
        return None;
    }
    let kc = KeyCol::Dict { k, codes, len: n };
    let ko = KeyOut::Text { offs, bytes };
    Some((kc, ko, rad))
}

/// A sorted-dictionary key column of 8-, 16- or 32-bit codes: the digit is the code, the NULL code included.
fn key_dk(k: usize, n: usize, codes: &Codes, offs: &'static [u64], bytes: &'static [u8]) -> (r: Option<(KeyCol, KeyOut, usize)>)
    requires dk_wf(*codes, offs@, bytes@, n as int),
    ensures
        r matches Some((kc, ko, rad)) ==> {
            &&& ko == (KeyOut::Dk { offs, bytes })
            &&& kc_wf(kc)
            &&& kc_k(kc) == k
            &&& 1 <= rad <= MAX_SPACE
            &&& rad == offs@.len()
            &&& keyout_wf(ko, rad as int)
            &&& forall|tup: Seq<u32>| #[trigger] kdigit(kc, rad as int, tup) is Some ==> k < tup.len() && (tup[k as int] as int) < n
                    && kdigit(kc, rad as int, tup) == Some(codes_at(*codes, tup[k as int] as int))
        },
{
    proof {
        lemma_dk_wf(*codes, offs@, bytes@, n as int);
    }
    let rad = offs.len();
    if rad > MAX_SPACE {
        return None;
    }
    let kc = match codes {
        Codes::U8(v) => KeyCol::Dict { k, codes: *v, len: n },
        Codes::U16(v) => KeyCol::C16 { k, codes: *v, len: n },
        Codes::U32(v) => KeyCol::C32 { k, codes: *v, len: n },
        Codes::U64(_) => { return None; },
    };
    let ko = KeyOut::Dk { offs, bytes };
    Some((kc, ko, rad))
}

#[verifier::spinoff_prover]
proof fn lemma_dk_bound<'a, 'b>(db: Database, env: &Env<'a, 'b>, i: usize, k: usize, c: usize, t: usize, kc: KeyCol, ko: KeyOut,
    rad: int)
    requires
        env_ok(env, db),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k, c),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        env.tabs.rows@[t as int] > 0,
        env.tabs.cols@[t as int][c as int] matches TCol::Dk { codes, offs, bytes } && ko == (KeyOut::Dk { offs, bytes })
            && dk_wf(codes, offs@, bytes@, env.tabs.rows@[t as int] as int)
            && rad == offs@.len()
            && forall|tup: Seq<u32>| #[trigger] kdigit(kc, rad, tup) is Some ==> k < tup.len()
                && (tup[k as int] as int) < env.tabs.rows@[t as int]
                && kdigit(kc, rad, tup) == Some(codes_at(codes, tup[k as int] as int)),
        keyout_wf(ko, rad),
    ensures
        key_vbound(db, env, Expr::Col(i as nat), kc, ko, rad),
{
    let col = env.tabs.cols@[t as int][c as int];
    let (codes, offs, bytes) = match col { TCol::Dk { codes, offs, bytes } => (codes, offs, bytes), _ => arbitrary() };
    lemma_dk_wf(codes, offs@, bytes@, env.tabs.rows@[t as int] as int);
    assert forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kdigit(kc, rad, tup) is Some implies
        eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(keyval(ko, kdigit(kc, rad, tup)->Some_0)) by {
        lemma_key_cell(db, env, i as int, k, c, t, tup);
        lemma_dk_value(codes, offs@, bytes@, tup[k as int] as int);
    }
    assert forall|d1: int, d2: int| 0 <= d1 < rad && 0 <= d2 < rad && #[trigger] keyval(ko, d1) == #[trigger] keyval(ko, d2)
        implies d1 == d2 by {
        if d1 != offs@.len() - 1 && d2 != offs@.len() - 1 {
            lemma_dk_order(offs@, bytes@, d1, d2);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dict_bound<'a, 'b>(db: Database, env: &Env<'a, 'b>, i: usize, k: usize, c: usize, t: usize, kc: KeyCol, ko: KeyOut,
    rad: int, codes: &'static [u8], offs: &'static [u32], bytes: &'static [u8])
    requires
        env_ok(env, db),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k, c),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        env.tabs.rows@[t as int] > 0,
        kc == (KeyCol::Dict { k, codes, len: env.tabs.rows@[t as int] }),
        ko == (KeyOut::Text { offs, bytes }),
        env.tabs.cols@[t as int][c as int] == (TCol::Dict { codes, offs, bytes }),
        keyout_wf(ko, rad),
        forall|d1: int, d2: int| 0 <= d1 < rad && 0 <= d2 < rad && d1 != d2
            ==> #[trigger] dentry(offs@, bytes@, d1) != #[trigger] dentry(offs@, bytes@, d2),
    ensures
        key_vbound(db, env, Expr::Col(i as nat), kc, ko, rad),
{
    lemma_dict_eval(db, env, i, k, c, t, kc, ko, rad, codes, offs, bytes);
    lemma_dict_inj(offs, bytes, ko, rad);
}

proof fn lemma_dict_eval<'a, 'b>(db: Database, env: &Env<'a, 'b>, i: usize, k: usize, c: usize, t: usize, kc: KeyCol, ko: KeyOut, rad: int,
    codes: &'static [u8], offs: &'static [u32], bytes: &'static [u8])
    requires
        env_ok(env, db),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k, c),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        env.tabs.rows@[t as int] > 0,
        kc == (KeyCol::Dict { k, codes, len: env.tabs.rows@[t as int] }),
        ko == (KeyOut::Text { offs, bytes }),
        env.tabs.cols@[t as int][c as int] == (TCol::Dict { codes, offs, bytes }),
    ensures
        forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kdigit(kc, rad, tup) is Some ==>
            eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(keyval(ko, kdigit(kc, rad, tup)->Some_0)),
{
    assert forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kdigit(kc, rad, tup) is Some implies
        eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(keyval(ko, kdigit(kc, rad, tup)->Some_0)) by {
        lemma_key_cell(db, env, i as int, k, c, t, tup);
    }
}

proof fn lemma_dict_inj(offs: &'static [u32], bytes: &'static [u8], ko: KeyOut, rad: int)
    requires
        ko == (KeyOut::Text { offs, bytes }),
        forall|d1: int, d2: int| 0 <= d1 < rad && 0 <= d2 < rad && d1 != d2
            ==> #[trigger] dentry(offs@, bytes@, d1) != #[trigger] dentry(offs@, bytes@, d2),
    ensures
        forall|d1: int, d2: int| 0 <= d1 < rad && 0 <= d2 < rad && #[trigger] keyval(ko, d1) == #[trigger] keyval(ko, d2) ==> d1 == d2,
{
    assert forall|d1: int, d2: int| 0 <= d1 < rad && 0 <= d2 < rad && #[trigger] keyval(ko, d1) == #[trigger] keyval(ko, d2)
        implies d1 == d2 by {
        if d1 != d2 {
            assert(dentry(offs@, bytes@, d1) != dentry(offs@, bytes@, d2));
        }
    }
}

/// A GROUP BY key as digits: a base-table column stored as a dictionary, or of integers, dates or numerics in a
/// small range over the list (`None`: another form).
#[verifier::spinoff_prover]
fn compile_key<'a, 'b>(e: &EExpr, env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, par: &Par, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<(KeyCol, KeyOut, usize)>)
    requires
        shared_ok(par, rs.ids@),
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
    ensures
        r matches Some((kc, ko, rad)) ==> kc_wf(kc) && 1 <= rad <= MAX_SPACE
            && key_bound(db, env, view_expr(*e), kc, ko, rad as int),
{
    hide(tcol_wf);
    let i = match e {
        EExpr::Col(i) => *i,
        _ => { return None; },
    };
    let nc = env.ctx.len();
    if i < nc {
        return None;
    }
    let p = i - nc;
    if p >= env.posmap.len() {
        return None;
    }
    let (k, c) = env.posmap[p];
    proof {
        assert(env.posmap@[p as int] == (k, c));
        assert(input_wf(db, &env.inputs@[k as int]));
    }
    let t = match &env.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => { return None; },
    };
    let n = env.tabs.rows[t];
    if n == 0 {
        return None;
    }
    proof {
        assert(table_ok(env.tabs, db, t as int));
        assert(c < table_width(t as int));
        assert(tcol_wf(env.tabs.cols@[t as int][c as int], n as int));
        let tc = env.tabs.cols@[t as int][c as int];
        assert(tc matches TCol::Dict { codes, offs, bytes } ==> 1 <= offs@.len() && offs_ok(offs@, bytes@) && codes@.len() == n) by {
            reveal(tcol_wf);
        }
        assert(tc matches TCol::Dk { codes, offs, bytes } ==> dk_wf(codes, offs@, bytes@, n as int)) by {
            reveal(tcol_wf);
        }
        assert(tc matches TCol::I32(v) ==> v@.len() == n) by {
            reveal(tcol_wf);
        }
        assert(tc matches TCol::Date(v) ==> v@.len() == n) by {
            reveal(tcol_wf);
        }
        assert(tc matches TCol::N32(v, _) ==> v@.len() == n) by {
            reveal(tcol_wf);
        }
        assert(tc matches TCol::I64(v) ==> v@.len() == n) by {
            reveal(tcol_wf);
        }
        assert(tc matches TCol::N64(v, _) ==> v@.len() == n) by {
            reveal(tcol_wf);
        }
    }
    let slice = &env.tabs.cols[t][c];
    let r = match slice {
        TCol::Dict { codes, offs, bytes } => {
            let (kc, ko, rad) = key_dict(k, n, codes, offs, bytes)?;
            proof {
                lemma_dict_bound(db, env, i, k, c, t, kc, ko, rad as int, codes, offs, bytes);
            }
            Some((kc, ko, rad))
        },
        TCol::Dk { codes, offs, bytes } => {
            let (kc, ko, rad) = key_dk(k, n, codes, *offs, *bytes)?;
            proof {
                lemma_dk_bound(db, env, i, k, c, t, kc, ko, rad as int);
            }
            Some((kc, ko, rad))
        },
        TCol::I32(v) => key_i32(env, rids, rn, Ghost(rs), i, k, c, t, v, false, None, par, dispatch, Ghost(db)),
        TCol::Date(v) => {
            proof {
                assert forall|id: int| 0 <= id < v@.len() implies #[trigger] tcol_value(env.tabs.cols@[t as int][c as int], id)
                    == Val::Date(v@[id] as int - 10957) by {
                    assert(crate::gendb_entry::source_check::date32_val(v@[id]) == Val::Date(v@[id] as int - 10957));
                }
            }
            key_i32(env, rids, rn, Ghost(rs), i, k, c, t, v, true, None, par, dispatch, Ghost(db))
        },
        TCol::N32(v, sc) => key_i32(env, rids, rn, Ghost(rs), i, k, c, t, v, false, Some(*sc), par, dispatch, Ghost(db)),
        TCol::I64(v) => key_i64(env, rids, rn, Ghost(rs), i, k, c, t, v, None, par, dispatch, Ghost(db)),
        TCol::N64(v, sc) => key_i64(env, rids, rn, Ghost(rs), i, k, c, t, v, Some(*sc), par, dispatch, Ghost(db)),
        _ => None,
    };
    match r {
        Some((kc, ko, rad)) => {
            proof {
                lemma_key_null_all(db, env, i as int, k, c, kc);
            }
            Some((kc, ko, rad))
        },
        None => None,
    }
}
// =========================================================================================== compiling the aggregates

pub open spec fn kind_ok(kind: NumKind, ty: NTy) -> bool {
    match ty {
        NTy::Int => !(kind is Numeric),
        NTy::Num(_) => kind is Numeric,
    }
}

/// The accumulation `op` and argument type `ty` of aggregate `a`.
pub open spec fn agg_shape(a: Agg, ty: NTy, op: u8) -> bool {
    match a {
        Agg::CountStar => op == 0,
        Agg::Count(_) => op == 4,
        Agg::Sum { kind, arg } => op == 1 && kind_ok(kind, ty),
        Agg::Avg { kind, arg } => op == 1 && kind_ok(kind, ty),
        Agg::Min(_) => op == 2,
        Agg::Max(_) => op == 3,
        Agg::DistinctAgg(_) => false,
    }
}

pub open spec fn argval(op: u8, ty: NTy, x: int) -> Val {
    if op == 0 { Val::Null } else { nval(ty, x) }
}

/// Aggregate `a` reads its argument through `ne`: on every tuple without NULL padding, and (COUNT(*), or `an`: a
/// bare column) on every tuple, NULL where the column's input is NULL-padded.
pub open spec fn agg_bound<'a, 'b>(db: Database, env: &Env<'a, 'b>, a: Agg, ne: NExpr, ty: NTy, op: u8, an: bool) -> bool {
    &&& agg_shape(a, ty, op)
    &&& nx_wf(ne)
    &&& (an ==> op != 0 && ne is Col)
    &&& forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] nx_spec(ne, tup) is Some ==>
            agg_arg(db, env_row(db, env, tup), a) == Ok::<Val, SqlError>(argval(op, ty, nx_spec(ne, tup)->Some_0))
    &&& (op == 0 || an) ==> forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] nx_spec(ne, tup) is Some ==>
            agg_arg(db, env_row(db, env, tup), a) == Ok::<Val, SqlError>(argval(op, ty, nx_spec(ne, tup)->Some_0))
    &&& an ==> forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] colnull(ne, tup) ==>
            agg_arg(db, env_row(db, env, tup), a) == Ok::<Val, SqlError>(Val::Null)
}

/// A bare column over every tuple: its value where the id is a row, NULL where the input is NULL-padded.
pub open spec fn ncompiled<'a, 'b>(db: Database, env: &Env<'a, 'b>, e: Expr, ne: NExpr, ty: NTy) -> bool {
    &&& forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] nx_spec(ne, tup) is Some ==>
            eval_expr(db, env_row(db, env, tup), e) == Ok::<Val, SqlError>(nval(ty, nx_spec(ne, tup)->Some_0))
    &&& forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] colnull(ne, tup) ==>
            eval_expr(db, env_row(db, env, tup), e) == Ok::<Val, SqlError>(Val::Null)
}

proof fn lemma_ncompiled<'a, 'b>(db: Database, env: &Env<'a, 'b>, e: Expr, ne: NExpr, ty: NTy)
    requires ncompiled(db, env, e, ne, ty),
    ensures compiled(db, env, e, ne, ty),
{
    assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] nx_spec(ne, tup) is Some implies
        eval_expr(db, env_row(db, env, tup), e) == Ok::<Val, SqlError>(nval(ty, nx_spec(ne, tup)->Some_0)) by {
        assert(tuple_ok(db, env.inputs@, tup));
    }
}

/// The column leaf of position `i` of the environment rows over every tuple: a base-table integer or numeric column
/// of a block input.
fn compile_ncol<'a, 'b>(i: usize, env: &Env<'a, 'b>, Ghost(db): Ghost<Database>) -> (r: Option<(NExpr, NTy)>)
    requires env_ok(env, db),
    ensures r matches Some((ne, ty)) ==> nx_wf(ne) && ne is Col && ncompiled(db, env, Expr::Col(i as nat), ne, ty),
{
    let nc = env.ctx.len();
    if i < nc {
        return None;
    }
    let p = i - nc;
    if p >= env.posmap.len() {
        return None;
    }
    let (k, c) = env.posmap[p];
    proof {
        assert(env.posmap@[p as int] == (k, c));
        assert(input_wf(db, &env.inputs@[k as int]));
    }
    let t = match &env.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => { return None; },
    };
    let n = env.tabs.rows[t];
    if n == 0 {
        return None;
    }
    proof {
        assert(table_ok(env.tabs, db, t as int));
        assert(c < table_width(t as int));
    }
    let slice = &env.tabs.cols[t][c];
    let out = match slice {
        TCol::I64(v) => (NExpr::Col { k, col: NCol::I64(v), len: n }, NTy::Int),
        TCol::I32(v) => (NExpr::Col { k, col: NCol::I32(v), len: n }, NTy::Int),
        TCol::N32(v, sc) => (NExpr::Col { k, col: NCol::I32(v), len: n }, NTy::Num(*sc)),
        TCol::N64(v, sc) => (NExpr::Col { k, col: NCol::I64(v), len: n }, NTy::Num(*sc)),
        TCol::N128(v, sc) => (NExpr::Col { k, col: NCol::N(v), len: n }, NTy::Num(*sc)),
        _ => { return None; },
    };
    proof {
        assert(tcol_wf(env.tabs.cols@[t as int][c as int], n as int));
        assert forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] nx_spec(out.0, tup) is Some implies
            eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(nval(out.1, nx_spec(out.0, tup)->Some_0)) by {
            lemma_key_cell(db, env, i as int, k, c, t, tup);
        }
        assert forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] colnull(out.0, tup) implies
            eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(Val::Null) by {
            lemma_key_null(db, env, i as int, k, c, tup);
        }
    }
    Some(out)
}

/// The compiled argument of an aggregate: a bare column (NULL-aware when its input has NULL padding: `an`), else
/// `compile_num`.
fn compile_arg<'a, 'b>(e: &'a EExpr, env: &Env<'a, 'b>, hasnull: &Vec<bool>, Ghost(db): Ghost<Database>)
    -> (r: Option<(NExpr, NTy, bool)>)
    requires env_ok(env, db),
    ensures
        r matches Some((ne, ty, an)) ==> nx_wf(ne) && compiled(db, env, view_expr(*e), ne, ty)
            && (an ==> ne is Col && ncompiled(db, env, view_expr(*e), ne, ty)),
{
    match e {
        EExpr::Col(i) => {
            match compile_ncol(*i, env, Ghost(db)) {
                Some((ne, ty)) => {
                    let k = match &ne {
                        NExpr::Col { k, col, len } => *k,
                        _ => 0,
                    };
                    let an = k < hasnull.len() && hasnull[k];
                    proof {
                        lemma_ncompiled(db, env, view_expr(*e), ne, ty);
                    }
                    return Some((ne, ty, an));
                },
                None => {},
            }
        },
        _ => {},
    }
    let (ne, ty) = compile_num(e, env, Ghost(db))?;
    Some((ne, ty, false))
}

fn kind_ok_exec(kind: NumKind, ty: NTy) -> (r: bool)
    ensures r == kind_ok(kind, ty),
{
    match (kind, ty) {
        (NumKind::Numeric, NTy::Num(_)) => true,
        (NumKind::Int4, NTy::Int) => true,
        (NumKind::Int8, NTy::Int) => true,
        _ => false,
    }
}

/// Compile one aggregate (`None`: DISTINCT, or an argument that does not compile).
pub fn compile_agg<'a, 'b>(a: &'a EAgg, env: &Env<'a, 'b>, hasnull: &Vec<bool>, Ghost(db): Ghost<Database>)
    -> (r: Option<(NExpr, NTy, u8, bool)>)
    requires env_ok(env, db),
    ensures r matches Some((ne, ty, op, an)) ==> agg_bound(db, env, view_agg(*a), ne, ty, op, an),
{
    match a {
        EAgg::CountStar => {
            let ne = NExpr::Const(0);
            Some((ne, NTy::Int, 0u8, false))
        },
        EAgg::Count(e) => {
            let (ne, ty, an) = compile_arg(e, env, hasnull, Ghost(db))?;
            Some((ne, ty, 4u8, an))
        },
        EAgg::Sum { kind, arg } => {
            let (ne, ty, an) = compile_arg(arg, env, hasnull, Ghost(db))?;
            if !kind_ok_exec(*kind, ty) {
                return None;
            }
            Some((ne, ty, 1u8, an))
        },
        EAgg::Avg { kind, arg } => {
            let (ne, ty, an) = compile_arg(arg, env, hasnull, Ghost(db))?;
            if !kind_ok_exec(*kind, ty) {
                return None;
            }
            Some((ne, ty, 1u8, an))
        },
        EAgg::Min(e) => {
            let (ne, ty, an) = compile_arg(e, env, hasnull, Ghost(db))?;
            Some((ne, ty, 2u8, an))
        },
        EAgg::Max(e) => {
            let (ne, ty, an) = compile_arg(e, env, hasnull, Ghost(db))?;
            Some((ne, ty, 3u8, an))
        },
        EAgg::DistinctAgg(_) => None,
    }
}

pub open spec fn binds<'a, 'b>(db: Database, env: &Env<'a, 'b>, sh: Shape, kouts: Seq<KeyOut>, kv: Seq<Expr>, av: Seq<Agg>) -> bool {
    &&& kv.len() == sh.keys@.len()
    &&& kouts.len() == kv.len()
    &&& av.len() == sh.na
    &&& forall|p: int| 0 <= p < kv.len() ==> #[trigger] key_bound(db, env, kv[p], sh.keys@[p], kouts[p], vrad(sh, p))
    &&& forall|p: int| 0 <= p < kv.len() ==> #[trigger] kn_ok(sh.knul@[p], kouts[p])
    &&& forall|j: int| 0 <= j < av.len() ==> #[trigger] agg_bound(db, env, av[j], sh.exprs@[j], sh.tys@[j], sh.ops@[j], sh.anul@[j])
}

/// A key with a NULL digit (a NULL-padded input) has no NULL value digit: its values are not a sorted dictionary's
/// codes (whose last code is NULL).
pub open spec fn kn_ok(nul: bool, ko: KeyOut) -> bool {
    nul ==> !(ko is Dk)
}

/// Compile the aggregates of an aggregation (no key; GROUP BY keys are compiled by `compile_shape2`) over the tuple
/// list (`hasnull[k]`: input `k` has NULL-padded ids).
fn compile_shape<'a, 'b>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, hasnull: &Vec<bool>,
    par: &Par, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<(Shape, Vec<KeyOut>)>)
    requires
        shared_ok(par, rs.ids@),
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
    ensures
        r matches Some((sh, kouts)) ==> shape_wf(sh) && sh.n == rs.n
            && binds(db, env, sh, kouts@, view_exprs(keys@), view_aggs(aggs@)),
{
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
    }
    let nk = keys.len();
    if nk != 0 {
        return None;
    }
    let kcs: Vec<KeyCol> = Vec::new();
    let kos: Vec<KeyOut> = Vec::new();
    let knul: Vec<bool> = Vec::new();
    let radix: Vec<usize> = Vec::new();
    let ng: usize = 1;
    proof {
        assert(radix@.map_values(|x: usize| x as int).len() == 0);
    }
    let na = aggs.len();
    if na >= 0x1_0000 {
        return None;
    }
    let mut exprs: Vec<NExpr> = Vec::new();
    let mut tys: Vec<NTy> = Vec::new();
    let mut ops: Vec<u8> = Vec::new();
    let mut anul: Vec<bool> = Vec::new();
    let mut nulls = true;
    let mut vc = false;
    let mut j: usize = 0;
    while j < na
        invariant
            env_ok(env, db),
            na == aggs@.len(),
            av == view_aggs(aggs@),
            forall|q: int| 0 <= q < na ==> #[trigger] av[q] == view_agg(aggs@[q]),
            j <= na,
            exprs@.len() == j,
            tys@.len() == j,
            ops@.len() == j,
            anul@.len() == j,
            forall|q: int| 0 <= q < j ==> #[trigger] agg_bound(db, env, av[q], exprs@[q], tys@[q], ops@[q], anul@[q]),
            nulls ==> forall|q: int| 0 <= q < j ==> ops@[q] == 0 || #[trigger] anul@[q],
            forall|q: int| 0 <= q < j && #[trigger] anul@[q] ==> vc,
        decreases na - j,
    {
        let (ne, ty, op, an) = compile_agg(&aggs[j], env, hasnull, Ghost(db))?;
        exprs.push(ne);
        tys.push(ty);
        ops.push(op);
        anul.push(an);
        if !(op == 0 || an) {
            nulls = false;
        }
        if an || op == 2 || op == 3 {
            vc = true;
        }
        j = j + 1;
    }
    // a NULL-padded input needs every aggregate NULL-aware
    let mut anynull = false;
    let mut k: usize = 0;
    while k < hasnull.len()
        decreases hasnull.len() - k,
    {
        if hasnull[k] {
            anynull = true;
        }
        k = k + 1;
    }
    if anynull && !nulls {
        return None;
    }
    let sh = Shape { keys: kcs, knul, radix, ng, exprs, tys, ops, anul, nulls, vc, na, n: rn };
    proof {
        assert(rads(sh) == sh.radix@.map_values(|x: usize| x as int));
        assert forall|q: int| 0 <= q < na implies nx_wf(#[trigger] sh.exprs@[q]) by {
            assert(agg_bound(db, env, av[q], sh.exprs@[q], sh.tys@[q], sh.ops@[q], sh.anul@[q]));
        }
        assert forall|q: int| 0 <= q < na implies #[trigger] sh.ops@[q] <= 4 by {
            assert(agg_bound(db, env, av[q], sh.exprs@[q], sh.tys@[q], sh.ops@[q], sh.anul@[q]));
        }
        assert forall|q: int| 0 <= q < na && #[trigger] sh.anul@[q] implies sh.ops@[q] != 0 && sh.exprs@[q] is Col && sh.vc by {
            assert(agg_bound(db, env, av[q], sh.exprs@[q], sh.tys@[q], sh.ops@[q], sh.anul@[q]));
        }
        assert forall|q: int| 0 <= q < nk implies #[trigger] key_bound(db, env, kv[q], sh.keys@[q], kos@[q], vrad(sh, q)) by {
            assert(key_bound(db, env, kv[q], kcs@[q], kos@[q], vrad_of(knul@[q], radix@[q] as int)));
        }
    }
    Some((sh, kos))
}

proof fn lemma_prodr_ext(a: Seq<int>, b: Seq<int>, p: int)
    requires p <= a.len(), forall|q: int| 0 <= q < p ==> a[q] == b[q],
    ensures prodr(a, p) == prodr(b, p),
    decreases p,
{
    if p > 0 {
        lemma_prodr_ext(a, b, p - 1);
    }
}

// =========================================================================================== rows of the list

/// The value of digit `d` of key `p`: NULL for the NULL digit, else the key value.
pub open spec fn kval(sh: Shape, kouts: Seq<KeyOut>, p: int, d: int) -> Val {
    if sh.knul@[p] && d == rads(sh)[p] - 1 { Val::Null } else { keyval(kouts[p], d) }
}

pub open spec fn krow(sh: Shape, kouts: Seq<KeyOut>, tup: Seq<u32>) -> Row {
    Seq::new(sh.keys@.len(), |p: int| kval(sh, kouts, p, digits(sh, tup)[p]))
}

pub open spec fn kdec(sh: Shape, kouts: Seq<KeyOut>, i: int) -> Row {
    Seq::new(sh.keys@.len(), |p: int| kval(sh, kouts, p, dec(i, rads(sh), sh.keys@.len() as int)[p]))
}

pub open spec fn argv(sh: Shape, j: int, tup: Seq<u32>) -> Val {
    if anull(sh, j, tup) { Val::Null } else { argval(sh.ops@[j], sh.tys@[j], nx_spec(sh.exprs@[j], tup)->Some_0) }
}

pub open spec fn arow(sh: Shape, tup: Seq<u32>) -> Row {
    Seq::new(sh.na as nat, |j: int| argv(sh, j, tup))
}

pub open spec fn ktags(kouts: Seq<KeyOut>) -> Seq<(u8, u32)> {
    kouts.map_values(|ko: KeyOut| ktag(ko))
}

pub open spec fn kouts_inj(sh: Shape, kouts: Seq<KeyOut>) -> bool {
    forall|p: int, d1: int, d2: int| 0 <= p < sh.keys@.len() && 0 <= d1 < rads(sh)[p] && 0 <= d2 < rads(sh)[p]
        && #[trigger] kval(sh, kouts, p, d1) == #[trigger] kval(sh, kouts, p, d2) ==> d1 == d2
}

pub proof fn lemma_binds_inj<'a, 'b>(db: Database, env: &Env<'a, 'b>, sh: Shape, kouts: Seq<KeyOut>, kv: Seq<Expr>, av: Seq<Agg>)
    requires binds(db, env, sh, kouts, kv, av),
    ensures kouts_inj(sh, kouts),
{
    assert forall|p: int, d1: int, d2: int| 0 <= p < sh.keys@.len() && 0 <= d1 < rads(sh)[p] && 0 <= d2 < rads(sh)[p]
        && #[trigger] kval(sh, kouts, p, d1) == #[trigger] kval(sh, kouts, p, d2) implies d1 == d2 by {
        assert(key_bound(db, env, kv[p], sh.keys@[p], kouts[p], vrad(sh, p)));
        assert(kn_ok(sh.knul@[p], kouts[p]));
        lemma_keyval_tag(kouts[p], d1);
        lemma_keyval_tag(kouts[p], d2);
    }
}

pub proof fn lemma_krow_kdec(sh: Shape, kouts: Seq<KeyOut>, tup: Seq<u32>)
    requires shape_wf(sh), alldig(sh, tup),
    ensures
        0 <= gidx(sh, tup)->Some_0 < sh.ng,
        krow(sh, kouts, tup) == kdec(sh, kouts, gidx(sh, tup)->Some_0),
{
    let ds = digits(sh, tup);
    lemma_digits_ok(sh, tup);
    lemma_enc_range(ds, rads(sh));
    lemma_dec_enc(ds, rads(sh));
    assert(krow(sh, kouts, tup) =~= kdec(sh, kouts, gidx(sh, tup)->Some_0));
}

pub proof fn lemma_kdec_inj(sh: Shape, kouts: Seq<KeyOut>, i1: int, i2: int)
    requires
        shape_wf(sh),
        kouts.len() == sh.keys@.len(),
        kouts_inj(sh, kouts),
        0 <= i1 < sh.ng,
        0 <= i2 < sh.ng,
        kdec(sh, kouts, i1) == kdec(sh, kouts, i2),
    ensures i1 == i2,
{
    let nk = sh.keys@.len() as int;
    let rad = rads(sh);
    lemma_enc_dec(i1, rad, nk);
    lemma_enc_dec(i2, rad, nk);
    let a = dec(i1, rad, nk);
    let b = dec(i2, rad, nk);
    let e1 = kdec(sh, kouts, i1);
    let e2 = kdec(sh, kouts, i2);
    assert forall|p: int| 0 <= p < nk implies a[p] == b[p] by {
        assert(e1[p] == e2[p]);
        assert(e1[p] == kval(sh, kouts, p, a[p]));
        assert(e2[p] == kval(sh, kouts, p, b[p]));
        assert(0 <= a[p] < rad[p]);
        assert(0 <= b[p] < rad[p]);
    }
    assert(a =~= b);
}

/// On rows tagged position by position, SQL "not distinct" is equality.
pub proof fn lemma_rows_nd(a: Row, b: Row, tags: Seq<(u8, u32)>)
    requires
        a.len() == tags.len(),
        b.len() == tags.len(),
        forall|p: int| 0 <= p < tags.len() ==> has_tag(#[trigger] a[p], tags[p]) && has_tag(b[p], tags[p]),
    ensures row_not_distinct(a, b) <==> a == b,
{
    assert forall|p: int| 0 <= p < a.len() implies val_not_distinct(#[trigger] a[p], b[p]) == (a[p] == b[p]) by {
        lemma_tag_not_distinct(a[p], b[p], tags[p]);
    }
    if row_not_distinct(a, b) {
        assert(a =~= b);
    }
    if a == b {
        crate::bridge::equality::lemma_row_not_distinct_refl(a);
    }
}

pub proof fn lemma_kdec_tagged(sh: Shape, kouts: Seq<KeyOut>, i: int)
    requires kouts.len() == sh.keys@.len(),
    ensures
        kdec(sh, kouts, i).len() == ktags(kouts).len(),
        forall|p: int| 0 <= p < ktags(kouts).len() ==> has_tag(#[trigger] kdec(sh, kouts, i)[p], ktags(kouts)[p]),
{
    assert forall|p: int| 0 <= p < ktags(kouts).len() implies has_tag(#[trigger] kdec(sh, kouts, i)[p], ktags(kouts)[p]) by {
        lemma_keyval_tag(kouts[p], dec(i, rads(sh), sh.keys@.len() as int)[p]);
    }
}

pub proof fn lemma_key_match(sh: Shape, kouts: Seq<KeyOut>, tup: Seq<u32>, i: int)
    requires
        shape_wf(sh),
        kouts.len() == sh.keys@.len(),
        kouts_inj(sh, kouts),
        alldig(sh, tup),
        0 <= i < sh.ng,
    ensures
        row_not_distinct(krow(sh, kouts, tup), kdec(sh, kouts, i)) <==> gidx(sh, tup) == Some(i),
{
    lemma_krow_kdec(sh, kouts, tup);
    let g = gidx(sh, tup)->Some_0;
    lemma_kdec_tagged(sh, kouts, g);
    lemma_kdec_tagged(sh, kouts, i);
    lemma_rows_nd(kdec(sh, kouts, g), kdec(sh, kouts, i), ktags(kouts));
    if kdec(sh, kouts, g) == kdec(sh, kouts, i) {
        lemma_kdec_inj(sh, kouts, g, i);
    }
}

proof fn lemma_key_sem<'a, 'b>(db: Database, env: &Env<'a, 'b>, sh: Shape, kouts: Seq<KeyOut>, kv: Seq<Expr>,
    av: Seq<Agg>, tup: Seq<u32>, p: int)
    requires
        shape_wf(sh),
        binds(db, env, sh, kouts, kv, av),
        tuple_ok(db, env.inputs@, tup),
        alldig(sh, tup),
        0 <= p < sh.keys@.len(),
    ensures
        eval_expr(db, env_row(db, env, tup), kv[p]) == Ok::<Val, SqlError>(krow(sh, kouts, tup)[p]),
{
    assert(key_bound(db, env, kv[p], sh.keys@[p], kouts[p], vrad(sh, p)));
    assert(kd(sh, p, tup) is Some);
    let kc = sh.keys@[p];
    if sh.knul@[p] && kcnull(kc, tup) {
    } else {
        assert(kdigit(kc, vrad(sh, p), tup) is Some);
        let d = kdigit(kc, vrad(sh, p), tup)->Some_0;
        assert(d < vrad(sh, p));
    }
}

proof fn lemma_arg_sem<'a, 'b>(db: Database, env: &Env<'a, 'b>, sh: Shape, kouts: Seq<KeyOut>, kv: Seq<Expr>,
    av: Seq<Agg>, tup: Seq<u32>, full: bool, j: int)
    requires
        shape_wf(sh),
        binds(db, env, sh, kouts, kv, av),
        tuple_ok(db, env.inputs@, tup),
        full ==> full_tuple(db, env.inputs@, tup),
        sh.nulls || full,
        anull(sh, j, tup) || nx_spec(sh.exprs@[j], tup) is Some,
        0 <= j < sh.na,
    ensures
        agg_arg(db, env_row(db, env, tup), av[j]) == Ok::<Val, SqlError>(arow(sh, tup)[j]),
{
    assert(agg_bound(db, env, av[j], sh.exprs@[j], sh.tys@[j], sh.ops@[j], sh.anul@[j]));
    if anull(sh, j, tup) {
        assert(colnull(sh.exprs@[j], tup));
    } else if !full {
        assert(sh.ops@[j] == 0 || sh.anul@[j]);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_row_sem<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, sh: Shape, kouts: Seq<KeyOut>,
    kv: Seq<Expr>, av: Seq<Agg>, q: int)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        shape_wf(sh),
        binds(db, env, sh, kouts, kv, av),
        0 <= q < rs.n,
        rgood(sh, idv(rs.ids@), q),
    ensures
        rtup(idv(rs.ids@), q) == src_tuple(rs, q),
        group_input(db, svals_view(env.ctx@) + src_rows(db, env.inputs@, rs)[q], kv, av)
            == Ok::<(Row, Row), SqlError>((krow(sh, kouts, src_tuple(rs, q)), arow(sh, src_tuple(rs, q)))),
        agg_args(db, svals_view(env.ctx@) + src_rows(db, env.inputs@, rs)[q], av) == Ok::<Row, SqlError>(arow(sh, src_tuple(rs, q))),
{
    hide(eval_expr);
    hide(agg_arg);
    let iv = idv(rs.ids@);
    let tup = src_tuple(rs, q);
    assert(rtup(iv, q) =~= tup) by {
        assert forall|k: int| 0 <= k < tup.len() implies rtup(iv, q)[k] == tup[k] by {
            assert(iv[k] == rs.ids@[k]@);
        }
    }
    assert(tuple_ok(db, env.inputs@, tup));
    let full = rfull(iv, q);
    if full {
        assert(full_tuple(db, env.inputs@, tup)) by {
            assert forall|k: int| 0 <= k < env.inputs@.len() implies #[trigger] tup[k] < input_len(db, &env.inputs@[k]) by {
                assert(iv[k][q] != NULL_ID);
                assert(iv[k] == rs.ids@[k]@);
            }
        }
    }
    lemma_env_row_src(db, env, rs, q);
    let row = svals_view(env.ctx@) + src_rows(db, env.inputs@, rs)[q];
    assert(env_row(db, env, tup) == row);
    let kr = krow(sh, kouts, tup);
    let ar = arow(sh, tup);
    let er = expr_results(db, row, kv);
    lemma_expr_results_index(db, row, kv);
    assert forall|p: int| 0 <= p < er.len() implies #[trigger] er[p] == Ok::<Val, SqlError>(kr[p]) by {
        lemma_key_sem(db, env, sh, kouts, kv, av, tup, p);
    }
    lemma_collect_all(er, kr);
    let gr = agg_arg_results(db, row, av);
    lemma_agg_arg_results_index(db, row, av);
    assert forall|j: int| 0 <= j < gr.len() implies #[trigger] gr[j] == Ok::<Val, SqlError>(ar[j]) by {
        assert(anull(sh, j, rtup(iv, q)) || nx_spec(sh.exprs@[j], rtup(iv, q)) is Some);
        lemma_arg_sem(db, env, sh, kouts, kv, av, tup, full, j);
    }
    lemma_collect_all(gr, ar);
}

// =========================================================================================== the accumulators of a group

pub open spec fn ty_scale(ty: NTy) -> nat {
    match ty {
        NTy::Int => 0,
        NTy::Num(s) => s as nat,
    }
}

pub open spec fn ty_tag(ty: NTy) -> (u8, u32) {
    match ty {
        NTy::Int => (2u8, 0u32),
        NTy::Num(s) => (3u8, s),
    }
}

/// The accumulators of aggregate `a` (argument type `ty`) over its argument values `vs`: `c` values, `v` of them
/// non-NULL, accumulated value `s`.
pub open spec fn cellv(a: Agg, ty: NTy, c: int, v: int, s: int, vs: Seq<Val>) -> bool {
    &&& vs.len() == c
    &&& 0 <= v
    &&& (v == 0 ==> s == 0)
    &&& match a {
        Agg::CountStar => v == c,
        Agg::Count(_) => count_non_null(vs) == v,
        Agg::Sum { kind, arg } => sum_rel(kind, v, s, if v == 0 { 0 } else { ty_scale(ty) as int }, vs),
        Agg::Avg { kind, arg } => sum_rel(kind, v, s, if v == 0 { 0 } else { ty_scale(ty) as int }, vs),
        Agg::Min(_) => extremum(false, vs) == Ok::<Val, SqlError>(if v == 0 { Val::Null } else { nval(ty, s) })
            && vals_tagged(vs, ty_tag(ty)),
        Agg::Max(_) => extremum(true, vs) == Ok::<Val, SqlError>(if v == 0 { Val::Null } else { nval(ty, s) })
            && vals_tagged(vs, ty_tag(ty)),
        Agg::DistinctAgg(_) => false,
    }
}

pub proof fn lemma_nval_cmp(ty: NTy, x: int, y: int)
    ensures compare(nval(ty, x), nval(ty, y)) == Some(sign(x - y)),
{
    match ty {
        NTy::Int => {},
        NTy::Num(s) => {
            assert(pow10(0) == 1);
            assert(align(x, s as nat, s as nat) == x);
            assert(align(y, s as nat, s as nat) == y);
        },
    }
}

pub proof fn lemma_cellv_step(a: Agg, ty: NTy, op: u8, c: int, v: int, s: int, vs: Seq<Val>, x: int)
    requires cellv(a, ty, c, v, s, vs), agg_shape(a, ty, op), c >= 0,
    ensures cellv(a, ty, c + 1, v + 1, astep(op, v == 0, s, x), vs.push(argval(op, ty, x))),
{
    let w = argval(op, ty, x);
    let vs2 = vs.push(w);
    lemma_push_split(vs, w);
    let s2 = astep(op, v == 0, s, x);
    match a {
        Agg::CountStar => {},
        Agg::Count(_) => {},
        Agg::Sum { kind, arg } => {
            assert(pow10(0) == 1);
            match ty {
                NTy::Int => {
                    lemma_sum_step(kind, v, s, 0, vs, w, v + 1, s2, 0);
                },
                NTy::Num(sc) => {
                    let sc0 = if v == 0 { 0int } else { sc as int };
                    assert(align(s, sc0 as nat, sc as nat) + align(x, sc as nat, sc as nat) == s + x) by {
                        assert(((sc as nat) - (sc as nat)) as nat == 0);
                        assert(align(x, sc as nat, sc as nat) == x * pow10(0));
                        assert(x * 1 == x);
                        if v == 0 {
                            assert(s == 0);
                            let p = pow10(((sc as nat) - (sc0 as nat)) as nat);
                            assert(align(s, sc0 as nat, sc as nat) == s * p);
                            assert(0 * p == 0);
                        } else {
                            assert(sc0 == sc as int);
                            assert(align(s, sc0 as nat, sc as nat) == s * pow10(0));
                            assert(s * 1 == s);
                        }
                    }
                    lemma_sum_step(kind, v, s, sc0, vs, w, v + 1, s2, sc as int);
                },
            }
        },
        Agg::Avg { kind, arg } => {
            assert(pow10(0) == 1);
            match ty {
                NTy::Int => {
                    lemma_sum_step(kind, v, s, 0, vs, w, v + 1, s2, 0);
                },
                NTy::Num(sc) => {
                    let sc0 = if v == 0 { 0int } else { sc as int };
                    assert(align(s, sc0 as nat, sc as nat) + align(x, sc as nat, sc as nat) == s + x) by {
                        assert(((sc as nat) - (sc as nat)) as nat == 0);
                        assert(align(x, sc as nat, sc as nat) == x * pow10(0));
                        assert(x * 1 == x);
                        if v == 0 {
                            assert(s == 0);
                            let p = pow10(((sc as nat) - (sc0 as nat)) as nat);
                            assert(align(s, sc0 as nat, sc as nat) == s * p);
                            assert(0 * p == 0);
                        } else {
                            assert(sc0 == sc as int);
                            assert(align(s, sc0 as nat, sc as nat) == s * pow10(0));
                            assert(s * 1 == s);
                        }
                    }
                    lemma_sum_step(kind, v, s, sc0, vs, w, v + 1, s2, sc as int);
                },
            }
        },
        Agg::Min(_) => {
            if v > 0 {
                lemma_nval_cmp(ty, x, s);
            }
            assert(extremum(false, vs2) == extremum_step(false, if v == 0 { Val::Null } else { nval(ty, s) }, w));
            assert forall|t: int| 0 <= t < vs2.len() implies has_tag(#[trigger] vs2[t], ty_tag(ty)) by {
                if t < vs.len() {
                    assert(vs2[t] == vs[t]);
                }
            }
        },
        Agg::Max(_) => {
            if v > 0 {
                lemma_nval_cmp(ty, x, s);
            }
            assert(extremum(true, vs2) == extremum_step(true, if v == 0 { Val::Null } else { nval(ty, s) }, w));
            assert forall|t: int| 0 <= t < vs2.len() implies has_tag(#[trigger] vs2[t], ty_tag(ty)) by {
                if t < vs.len() {
                    assert(vs2[t] == vs[t]);
                }
            }
        },
        Agg::DistinctAgg(_) => {},
    }
}

pub proof fn lemma_cellv_null(a: Agg, ty: NTy, op: u8, c: int, v: int, s: int, vs: Seq<Val>)
    requires cellv(a, ty, c, v, s, vs), agg_shape(a, ty, op), op != 0,
    ensures cellv(a, ty, c + 1, v, s, vs.push(Val::Null)),
{
    let vs2 = vs.push(Val::Null);
    lemma_push_split(vs, Val::Null);
    match a {
        Agg::CountStar => {},
        Agg::Count(_) => {},
        Agg::Sum { kind, arg } => {
            let sc = if v == 0 { 0int } else { ty_scale(ty) as int };
            lemma_sum_step(kind, v, s, sc, vs, Val::Null, v, s, sc);
        },
        Agg::Avg { kind, arg } => {
            let sc = if v == 0 { 0int } else { ty_scale(ty) as int };
            lemma_sum_step(kind, v, s, sc, vs, Val::Null, v, s, sc);
        },
        Agg::Min(_) => {
            assert(extremum(false, vs2) == extremum_step(false, if v == 0 { Val::Null } else { nval(ty, s) }, Val::Null));
            assert forall|t: int| 0 <= t < vs2.len() implies has_tag(#[trigger] vs2[t], ty_tag(ty)) by {
                if t < vs.len() {
                    assert(vs2[t] == vs[t]);
                }
            }
        },
        Agg::Max(_) => {
            assert(extremum(true, vs2) == extremum_step(true, if v == 0 { Val::Null } else { nval(ty, s) }, Val::Null));
            assert forall|t: int| 0 <= t < vs2.len() implies has_tag(#[trigger] vs2[t], ty_tag(ty)) by {
                if t < vs.len() {
                    assert(vs2[t] == vs[t]);
                }
            }
        },
        Agg::DistinctAgg(_) => {},
    }
}

pub proof fn lemma_cellv_empty(a: Agg, ty: NTy, op: u8)
    requires agg_shape(a, ty, op),
    ensures cellv(a, ty, 0, 0, 0, Seq::<Val>::empty()),
{
    let e = Seq::<Val>::empty();
    assert(num_sum(e) == (0int, 0nat));
}

/// The accumulators of dense group `i` over rows `0 .. r` are those of its members' arguments (`ks`, `args`: the
/// key and argument rows of the list; `k`: a key not distinct from exactly the rows of group `i`).
pub proof fn lemma_cellv_prefix(sh: Shape, ids: Seq<Seq<u32>>, i: int, j: int, a: Agg, ks: Seq<Row>, args: Seq<Row>,
    k: Row, r: int)
    requires
        shape_wf(sh),
        0 <= j < sh.na,
        agg_shape(a, sh.tys@[j], sh.ops@[j]),
        ks.len() == args.len(),
        0 <= r <= ks.len(),
        forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], k) == (gidx(sh, rtup(ids, q)) == Some(i)),
        forall|q: int| 0 <= q < ks.len() ==> (#[trigger] args[q])[j] == argv(sh, j, rtup(ids, q)),
    ensures
        cellv(a, sh.tys@[j], gcount(sh, ids, i, 0, r), gnn(sh, ids, j, i, 0, r), gacc(sh, ids, j, i, 0, r),
            column(group_members(ks.take(r), args.take(r), k), j)),
    decreases r,
{
    if r == 0 {
        assert(ks.take(0).len() == 0);
        assert(column(group_members(ks.take(0), args.take(0), k), j) =~= Seq::<Val>::empty());
        lemma_cellv_empty(a, sh.tys@[j], sh.ops@[j]);
    } else {
        lemma_cellv_prefix(sh, ids, i, j, a, ks, args, k, r - 1);
        lemma_members_step(ks, args, r - 1, k);
        lemma_gcount_nonneg(sh, ids, i, 0, r - 1);
        let m0 = group_members(ks.take(r - 1), args.take(r - 1), k);
        if row_not_distinct(ks[r - 1], k) {
            lemma_column_push(m0, args[r - 1], j);
            assert(ing(sh, ids, i, r - 1));
            if anull(sh, j, rtup(ids, r - 1)) {
                assert(sh.ops@[j] != 0);
                lemma_cellv_null(a, sh.tys@[j], sh.ops@[j], gcount(sh, ids, i, 0, r - 1), gnn(sh, ids, j, i, 0, r - 1),
                    gacc(sh, ids, j, i, 0, r - 1), column(m0, j));
            } else {
                lemma_cellv_step(a, sh.tys@[j], sh.ops@[j], gcount(sh, ids, i, 0, r - 1), gnn(sh, ids, j, i, 0, r - 1),
                    gacc(sh, ids, j, i, 0, r - 1), column(m0, j), rval(sh, ids, j, r - 1));
            }
        } else {
            assert(!ing(sh, ids, i, r - 1));
        }
    }
}

pub proof fn lemma_cell_ok<'a>(a: Agg, ty: NTy, op: u8, c: int, v: int, s: int, vs: Seq<Val>, cnt: i64, sum: i128,
    ext: SVal<'a>, tag: (u8, u32), scl: u32)
    requires
        cellv(a, ty, c, v, s, vs),
        agg_shape(a, ty, op),
        cnt as int == v,
        sum as int == s,
        scl as int == (if v == 0 { 0 } else { ty_scale(ty) as int }),
        tag == (if op == 2 || op == 3 { ty_tag(ty) } else { (0u8, 0u32) }),
        ext@ == (if (op == 2 || op == 3) && v > 0 { nval(ty, s) } else { Val::Null }),
        sval_ok(ext),
    ensures cell_ok(a, cnt, sum, ext, tag, scl, vs),
{
}

// =========================================================================================== output cells

/// The type tag of an aggregate's cell (MIN / MAX: the argument type).
pub open spec fn ctag(op: u8, ty: NTy) -> (u8, u32) {
    if op == 2 || op == 3 { ty_tag(ty) } else { (0u8, 0u32) }
}

/// The extremum of a cell (NULL without a non-NULL argument, or for another accumulation).
pub open spec fn cext(op: u8, ty: NTy, v: int, s: int) -> Val {
    if (op == 2 || op == 3) && v > 0 { nval(ty, s) } else { Val::Null }
}

pub open spec fn cscl(ty: NTy, v: int) -> int {
    if v == 0 { 0 } else { ty_scale(ty) as int }
}

pub open spec fn vcount(sh: Shape, cnt: Seq<i64>, nn: Seq<i64>, o: int, j: int) -> int {
    if sh.vc { nn[cix(o, j, sh.na as int)] as int } else { cnt[o] as int }
}

/// Cell `(o, j)` of the general_group_by.rs vectors holds aggregate `j` of entry `o` of the list.
pub open spec fn cell_raw<'a>(sh: Shape, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, ac: Seq<i64>, su: Seq<i128>,
    sc: Seq<u32>, ex: Seq<SVal<'a>>, o: int, j: int) -> bool {
    let x = cix(o, j, sh.na as int);
    let v = vcount(sh, cnt, nn, o, j);
    let s = acc[x];
    &&& ac[x] as int == v
    &&& su[x] == s
    &&& sc[x] as int == cscl(sh.tys@[j], v)
    &&& ex[x]@ == cext(sh.ops@[j], sh.tys@[j], v, s as int)
    &&& sval_ok(ex[x])
}

pub open spec fn acc_raw<'a>(sh: Shape, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, m: int, a: &Accs<'a>) -> bool {
    &&& a.na == sh.na
    &&& a.ng == m
    &&& a.cnt@.len() == a.ng * a.na
    &&& a.sum@.len() == a.ng * a.na
    &&& a.scl@.len() == a.ng * a.na
    &&& a.ext@.len() == a.ng * a.na
    &&& a.tags@.len() == a.na
    &&& a.dk@.len() == 3
    &&& ks_wf(&a.dset)
    &&& a.dset.width == 3
    &&& a.dset.len == 0
    &&& a.ng < 0x4000_0000
    &&& forall|j: int| 0 <= j < sh.na ==> #[trigger] a.tags@[j] == ctag(sh.ops@[j], sh.tys@[j])
    &&& forall|o: int, j: int| 0 <= o < a.ng && 0 <= j < sh.na ==>
            #[trigger] cell_raw(sh, cnt, acc, nn, a.cnt@, a.sum@, a.scl@, a.ext@, o, j)
}

/// The extremum value of a cell (`None`: an integer outside `i64`).
pub fn ext_val<'a>(op: u8, ty: NTy, v: i64, s: i128) -> (r: Option<SVal<'a>>)
    ensures r matches Some(e) ==> e@ == cext(op, ty, v as int, s as int) && sval_ok(e),
{
    if (op == 2 || op == 3) && v > 0 {
        match ty {
            NTy::Int => {
                if s >= i64::MIN as i128 && s <= i64::MAX as i128 { Some(SVal::Int(s as i64)) } else { None }
            },
            NTy::Num(sc) => Some(SVal::Num(s, sc)),
        }
    } else {
        Some(SVal::Null)
    }
}

fn expand_counts(cnt: &Vec<i64>, na: usize, Ghost(total): Ghost<int>) -> (r: Vec<i64>)
    requires total == cnt@.len() * na, total <= usize::MAX,
    ensures
        r@.len() == cnt@.len() * na,
        forall|o: int, j: int| 0 <= o < cnt@.len() && 0 <= j < na ==> #[trigger] r@[cix(o, j, na as int)] == cnt@[o],
{
    let m = cnt.len();
    let mut r: Vec<i64> = Vec::with_capacity(m * na);
    let mut o: usize = 0;
    while o < m
        invariant
            m == cnt@.len(),
            total == m * na,
            total <= usize::MAX,
            o <= m,
            r@.len() == o * na,
            forall|o2: int, j: int| 0 <= o2 < o && 0 <= j < na ==> #[trigger] r@[cix(o2, j, na as int)] == cnt@[o2],
        decreases m - o,
    {
        let c = cnt[o];
        let ghost r0 = r@;
        proof {
            lemma_grid_succ(o as int, na as int);
            assert((o + 1) * na <= m * na) by (nonlinear_arith) requires o + 1 <= m, na >= 0;
        }
        let mut j: usize = 0;
        while j < na
            invariant
                r@.len() == o * na + j,
                (o + 1) * na <= total,
                total <= usize::MAX,
                j <= na,
                o < m,
                r0.len() == o * na,
                forall|x: int| 0 <= x < r0.len() ==> #[trigger] r@[x] == r0[x],
                forall|x: int| r0.len() <= x < r@.len() ==> #[trigger] r@[x] == c,
            decreases na - j,
        {
            r.push(c);
            j = j + 1;
        }
        proof {
            lemma_cix(o as int + 1, na as int);
            assert forall|o2: int, j2: int| 0 <= o2 < o + 1 && 0 <= j2 < na implies #[trigger] r@[cix(o2, j2, na as int)] == cnt@[o2] by {
                if o2 < o {
                    lemma_grid(o2, j2, na as int, o as int);
                    assert(r@[cix(o2, j2, na as int)] == r0[cix(o2, j2, na as int)]);
                } else {
                    assert(cix(o2, j2, na as int) == o * na + j2);
                }
            }
        }
        o = o + 1;
    }
    r
}

/// general_group_by.rs accumulators of the entries of an exact list (`None`: an extremum outside `i64`, or too many groups).
fn build_accs<'a>(sh: &Shape, cnt: Vec<i64>, acc: Vec<i128>, nn: Vec<i64>) -> (r: Option<Accs<'a>>)
    requires
        shape_wf(*sh),
        acc@.len() == cnt@.len() * sh.na,
        nn@.len() == nnlen(*sh, cnt@.len() as int),
    ensures
        r matches Some(a) ==> acc_raw(*sh, cnt@, acc@, nn@, cnt@.len() as int, &a),
{
    let ghost s = *sh;
    let ghost a0 = acc@;
    let ghost n0 = nn@;
    let m = cnt.len();
    let ghost c0 = cnt@;
    if m >= 0x4000_0000 {
        return None;
    }
    let na = sh.na;
    let ghost nai = na as int;
    let total = acc.len();
    let ac: Vec<i64> = if sh.vc {
        nn
    } else if na == 1 {
        proof {
            assert forall|o: int| 0 <= o < m implies cix(o, 0, nai) == o by {}
            assert(m * na == m) by (nonlinear_arith) requires na == 1;
        }
        cnt
    } else {
        expand_counts(&cnt, na, Ghost(total as int))
    };
    proof {
        assert forall|o: int, j: int| 0 <= o < m && 0 <= j < na implies #[trigger] ac@[cix(o, j, nai)] as int == vcount(s, c0, n0, o, j) by {
        }
    }
    let mut scl: Vec<u32> = Vec::with_capacity(total);
    let mut ext: Vec<SVal<'a>> = Vec::with_capacity(total);
    let mut o: usize = 0;
    while o < m
        invariant
            s == *sh,
            shape_wf(s),
            m == c0.len(),
            na == s.na,
            nai == na as int,
            total == m * na,
            acc@ == a0,
            a0.len() == m * na,
            ac@.len() == m * na,
            forall|o2: int, j2: int| 0 <= o2 < m && 0 <= j2 < na ==> #[trigger] ac@[cix(o2, j2, nai)] as int == vcount(s, c0, n0, o2, j2),
            o <= m,
            scl@.len() == o * na,
            ext@.len() == o * na,
            forall|o2: int, j2: int| 0 <= o2 < o && 0 <= j2 < na ==> #[trigger] cell_raw(s, c0, a0, n0, ac@, acc@, scl@, ext@, o2, j2),
        decreases m - o,
    {
        proof {
            lemma_row_base(o as int, m as int, nai);
            assert forall|o2: int, j2: int| 0 <= o2 && 0 <= j2 < na && cix(o2, j2, nai) < o * na + 0 implies
                #[trigger] cell_raw(s, c0, a0, n0, ac@, acc@, scl@, ext@, o2, j2) by {
                if o2 >= o {
                    assert(o2 * na >= o * na) by (nonlinear_arith) requires o2 >= o, na >= 0;
                }
            }
        }
        let base = o * na;
        let mut j: usize = 0;
        while j < na
            invariant
                s == *sh,
                shape_wf(s),
                m == c0.len(),
                na == s.na,
                nai == na as int,
                acc@ == a0,
                a0.len() == m * na,
                total == m * na,
                ac@.len() == m * na,
                forall|o2: int, j2: int| 0 <= o2 < m && 0 <= j2 < na ==> #[trigger] ac@[cix(o2, j2, nai)] as int == vcount(s, c0, n0, o2, j2),
                o < m,
                base == o * na,
                o * na + na <= m * na,
                j <= na,
                scl@.len() == o * na + j,
                ext@.len() == o * na + j,
                forall|o2: int, j2: int| 0 <= o2 && 0 <= j2 < na && cix(o2, j2, nai) < o * na + j ==>
                    #[trigger] cell_raw(s, c0, a0, n0, ac@, acc@, scl@, ext@, o2, j2),
            decreases na - j,
        {
            proof {
                assert(cix(o as int, j as int, nai) == base + j);
            }
            let v = ac[base + j];
            let x = acc[base + j];
            let op = sh.ops[j];
            let ty = sh.tys[j];
            let ev = ext_val(op, ty, v, x)?;
            let sc: u32 = if v == 0 { 0 } else {
                match ty {
                    NTy::Int => 0,
                    NTy::Num(sv) => sv,
                }
            };
            let ghost (l0, e0) = (scl@, ext@);
            scl.push(sc);
            ext.push(ev);
            proof {
                lemma_cix(m as int, nai);
                assert forall|o2: int, j2: int| 0 <= o2 && 0 <= j2 < na && cix(o2, j2, nai) < o * na + j + 1 implies
                    #[trigger] cell_raw(s, c0, a0, n0, ac@, acc@, scl@, ext@, o2, j2) by {
                    let y = cix(o2, j2, nai);
                    if y < o * na + j {
                        assert(cell_raw(s, c0, a0, n0, ac@, acc@, l0, e0, o2, j2));
                        assert(scl@[y] == l0[y] && ext@[y] == e0[y]);
                    } else {
                        assert(o2 == o && j2 == j);
                    }
                }
            }
            j = j + 1;
        }
        proof {
            assert((o + 1) * na == o * na + na) by (nonlinear_arith);
            assert forall|o2: int, j2: int| 0 <= o2 < o + 1 && 0 <= j2 < na implies
                #[trigger] cell_raw(s, c0, a0, n0, ac@, acc@, scl@, ext@, o2, j2) by {
                lemma_row_base(o2, o as int + 1, nai);
                assert(cix(o2, j2, nai) < o * na + na);
            }
        }
        o = o + 1;
    }
    let mut tags: Vec<(u8, u32)> = Vec::new();
    let mut j: usize = 0;
    while j < na
        invariant
            s == *sh,
            shape_wf(s),
            na == s.na,
            j <= na,
            tags@.len() == j,
            forall|q: int| 0 <= q < j ==> #[trigger] tags@[q] == ctag(s.ops@[q], s.tys@[q]),
        decreases na - j,
    {
        let op = sh.ops[j];
        let t = if op == 2 || op == 3 {
            match sh.tys[j] {
                NTy::Int => (2u8, 0u32),
                NTy::Num(sv) => (3u8, sv),
            }
        } else {
            (0u8, 0u32)
        };
        tags.push(t);
        j = j + 1;
    }
    let mut dk: Vec<SVal<'a>> = Vec::new();
    dk.push(SVal::Null);
    dk.push(SVal::Null);
    dk.push(SVal::Null);
    let a = Accs { na, ng: m, cnt: ac, sum: acc, scl, ext, tags, dset: ks_new(3), dk };
    Some(a)
}

pub proof fn lemma_accs_inv<'a>(a: &Accs<'a>, av: Seq<Agg>, f: spec_fn(int, int) -> Seq<Val>, sh: Shape, cnt: Seq<i64>,
    acc: Seq<i128>, nn: Seq<i64>, m: int)
    requires
        acc_raw(sh, cnt, acc, nn, m, a),
        av.len() == sh.na,
        sh.na < 0x1_0000,
        sh.ops@.len() == sh.na,
        sh.tys@.len() == sh.na,
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(av[j], sh.tys@[j], sh.ops@[j]),
        forall|o: int, j: int| 0 <= o < m && 0 <= j < sh.na ==> #[trigger] cellv(av[j], sh.tys@[j],
            cnt[o] as int, vcount(sh, cnt, nn, o, j), acc[cix(o, j, sh.na as int)] as int, f(o, j)),
    ensures accs_inv(a, av, f),
{
    let na = sh.na as int;
    assert(ks_keys(&a.dset) =~= Seq::<Seq<Val>>::empty());
    assert forall|j: int| 0 <= j < a.na implies agg_supported(#[trigger] av[j]) by {
        assert(agg_shape(av[j], sh.tys@[j], sh.ops@[j]));
    }
    assert forall|j: int| 0 <= j < a.na implies ((av[j] is Min || av[j] is Max) ==> (#[trigger] a.tags@[j]).0 != 1) by {
        assert(agg_shape(av[j], sh.tys@[j], sh.ops@[j]));
        assert(a.tags@[j] == ctag(sh.ops@[j], sh.tys@[j]));
    }
    assert forall|g: int, j: int| 0 <= g < a.ng && 0 <= j < a.na implies #[trigger] acc_cell(a, av, g, j, f(g, j)) by {
        assert(cell_raw(sh, cnt, acc, nn, a.cnt@, a.sum@, a.scl@, a.ext@, g, j));
        assert(agg_shape(av[j], sh.tys@[j], sh.ops@[j]));
        assert(a.tags@[j] == ctag(sh.ops@[j], sh.tys@[j]));
        let x = cix(g, j, na);
        assert(x == g * a.na + j);
        assert(cellv(av[j], sh.tys@[j], cnt[g] as int, vcount(sh, cnt, nn, g, j), acc[x] as int, f(g, j)));
        lemma_cell_ok(av[j], sh.tys@[j], sh.ops@[j], cnt[g] as int, vcount(sh, cnt, nn, g, j), acc[x] as int, f(g, j),
            a.cnt@[x], a.sum@[x], a.ext@[x], a.tags@[j], a.scl@[x]);
    }
}

// =========================================================================================== output keys

pub proof fn lemma_dec_len(i: int, rad: Seq<int>, p: int)
    requires p >= 0,
    ensures dec(i, rad, p).len() == p,
    decreases p,
{
    if p > 0 {
        lemma_dec_len(i / rad[p - 1], rad, p - 1);
    }
}

pub fn dec_digit(radix: &Vec<usize>, i: usize, p: usize, Ghost(nk): Ghost<int>) -> (r: usize)
    requires
        nk == radix@.len(),
        rad_ok(radix@.map_values(|x: usize| x as int), nk),
        p < nk,
        i < prodr(radix@.map_values(|x: usize| x as int), nk),
    ensures
        r as int == dec(i as int, radix@.map_values(|x: usize| x as int), nk)[p as int],
        r < radix@[p as int],
    no_unwind
{
    let ghost rad = radix@.map_values(|x: usize| x as int);
    let mut cur = i;
    let mut q = radix.len();
    while q > p + 1
        invariant
            rad == radix@.map_values(|x: usize| x as int),
            nk == radix@.len(),
            rad_ok(rad, nk),
            p + 1 <= q <= nk,
            cur < prodr(rad, q as int),
            dec(i as int, rad, nk)[p as int] == dec(cur as int, rad, q as int)[p as int],
        decreases q,
    {
        let r = radix[q - 1];
        proof {
            assert(rad[q - 1] == r as int);
            let pr = prodr(rad, q - 1);
            let c1 = cur as int / r as int;
            let d = cur as int % r as int;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(cur as int, r as int);
            vstd::arithmetic::div_mod::lemma_mod_bound(cur as int, r as int);
            assert(0 <= c1 < pr) by (nonlinear_arith) requires cur as int == r * c1 + d, 0 <= d < r, 0 <= cur < pr * r, r >= 1;
            lemma_dec_len(c1, rad, q - 1);
            assert(dec(cur as int, rad, q as int) == dec(c1, rad, q - 1).push(d));
            assert(dec(cur as int, rad, q as int)[p as int] == dec(c1, rad, q - 1)[p as int]);
        }
        cur = cur / r;
        q = q - 1;
    }
    let r = radix[p];
    proof {
        assert(rad[p as int] == r as int);
        lemma_dec_len(cur as int / r as int, rad, p as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(cur as int, r as int);
    }
    cur % r
}

pub fn keyval_exec<'a>(ko: &KeyOut, d: usize, Ghost(rad): Ghost<int>) -> (v: SVal<'a>)
    requires keyout_wf(*ko, rad), d < rad, rad <= MAX_SPACE,
    ensures v@ == keyval(*ko, d as int), sval_ok(v),
{
    match ko {
        KeyOut::Text { offs, bytes } => SVal::Text(dict_entry(offs, bytes, d)),
        KeyOut::Int { lo } => SVal::Int(*lo + d as i64),
        KeyOut::Date { lo } => SVal::Date((*lo + d as i64 - 10957) as i32),
        KeyOut::Num { lo, scale } => SVal::Num((*lo + d as i64) as i128, *scale),
        KeyOut::Dk { offs, bytes } => {
            if d == offs.len() - 1 {
                SVal::Null
            } else {
                let _bl = bytes.len();
                proof { assert(offs@[d as int] <= offs@[d + 1] <= bytes@.len()); }
                let lo = offs[d] as usize;
                let hi = offs[d + 1] as usize;
                SVal::Text(slice_subrange(*bytes, lo, hi))
            }
        },
    }
}

pub fn ident_key<'a>(sh: &Shape, kouts: &Vec<KeyOut>, i: usize, p: usize) -> (v: SVal<'a>)
    requires
        shape_wf(*sh),
        kouts@.len() == sh.keys@.len(),
        forall|q: int| 0 <= q < sh.keys@.len() ==> keyout_wf(#[trigger] kouts@[q], vrad(*sh, q)),
        i < sh.ng,
        p < sh.keys@.len(),
    ensures
        v@ == kdec(*sh, kouts@, i as int)[p as int] && sval_ok(v),
{
    let ghost s = *sh;
    let nk = sh.keys.len();
    proof {
        assert(rads(s) == s.radix@.map_values(|x: usize| x as int));
    }
    let d = dec_digit(&sh.radix, i, p, Ghost(nk as int));
    proof {
        assert(rads(s)[p as int] == s.radix@[p as int] as int);
        assert(keyout_wf(kouts@[p as int], vrad(s, p as int)));
        lemma_radix_bound(s, p as int);
    }
    if sh.knul[p] && d == sh.radix[p] - 1 {
        SVal::Null
    } else {
        keyval_exec(&kouts[p], d, Ghost(vrad(s, p as int)))
    }
}

fn key_columns<'a>(sh: &Shape, kouts: &Vec<KeyOut>, pos: &Vec<usize>) -> (cols: Vec<Vec<SVal<'a>>>)
    requires
        shape_wf(*sh),
        kouts@.len() == sh.keys@.len(),
        forall|p: int| 0 <= p < sh.keys@.len() ==> keyout_wf(#[trigger] kouts@[p], vrad(*sh, p)),
        forall|o: int| 0 <= o < pos@.len() ==> (#[trigger] pos@[o]) < sh.ng,
    ensures
        cols@.len() == sh.keys@.len(),
        forall|p: int| 0 <= p < sh.keys@.len() ==> (#[trigger] cols@[p])@.len() == pos@.len(),
        forall|p: int, o: int| 0 <= p < sh.keys@.len() && 0 <= o < pos@.len() ==>
            (#[trigger] cols@[p]@[o])@ == kdec(*sh, kouts@, pos@[o] as int)[p] && sval_ok(cols@[p]@[o]),
{
    let ghost s = *sh;
    let nk = sh.keys.len();
    let m = pos.len();
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::new();
    let mut p: usize = 0;
    while p < nk
        invariant
            s == *sh,
            shape_wf(s),
            nk == s.keys@.len(),
            m == pos@.len(),
            kouts@.len() == nk,
            forall|q: int| 0 <= q < nk ==> keyout_wf(#[trigger] kouts@[q], vrad(s, q)),
            forall|o: int| 0 <= o < m ==> (#[trigger] pos@[o]) < s.ng,
            p <= nk,
            cols@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] cols@[q])@.len() == m,
            forall|q: int, o: int| 0 <= q < p && 0 <= o < m ==>
                (#[trigger] cols@[q]@[o])@ == kdec(s, kouts@, pos@[o] as int)[q] && sval_ok(cols@[q]@[o]),
        decreases nk - p,
    {
        let mut col: Vec<SVal<'a>> = Vec::with_capacity(m);
        let mut o: usize = 0;
        while o < m
            invariant
                s == *sh,
                shape_wf(s),
                nk == s.keys@.len(),
                m == pos@.len(),
                kouts@.len() == nk,
                forall|q: int| 0 <= q < nk ==> keyout_wf(#[trigger] kouts@[q], vrad(s, q)),
                forall|o2: int| 0 <= o2 < m ==> (#[trigger] pos@[o2]) < s.ng,
                p < nk,
                o <= m,
                col@.len() == o,
                forall|o2: int| 0 <= o2 < o ==> (#[trigger] col@[o2])@ == kdec(s, kouts@, pos@[o2] as int)[p as int] && sval_ok(col@[o2]),
            decreases m - o,
        {
            let i = pos[o];
            proof {
                assert(rads(s) == s.radix@.map_values(|x: usize| x as int));
            }
            let d = dec_digit(&sh.radix, i, p, Ghost(nk as int));
            proof {
                assert(rads(s)[p as int] == s.radix@[p as int] as int);
                assert(keyout_wf(kouts@[p as int], vrad(s, p as int)));
                lemma_radix_bound(s, p as int);
            }
            let v = if sh.knul[p] && d == sh.radix[p] - 1 {
                SVal::Null
            } else {
                keyval_exec(&kouts[p], d, Ghost(vrad(s, p as int)))
            };
            col.push(v);
            o = o + 1;
        }
        cols.push(col);
        p = p + 1;
    }
    cols
}

// =========================================================================================== cells of the output groups

/// Every listed group's cells are its members' accumulators (`ks`, `args`: the list's key and argument rows;
/// `outkeys[o]` is not distinct from exactly the rows of dense group `pos[o]`).
#[verifier::spinoff_prover]
pub proof fn lemma_cells(sh: Shape, iv: Seq<Seq<u32>>, ks: Seq<Row>, args: Seq<Row>, outkeys: Seq<Row>, pos: Seq<usize>,
    cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, av: Seq<Agg>, n: int)
    requires
        shape_wf(sh),
        cnt.len() == pos.len(),
        forall|o: int| 0 <= o < pos.len() ==> #[trigger] cells_at(sh, iv, 0, n, cnt, acc, nn, o, pos[o] as int),
        ks.len() == n,
        args.len() == n,
        outkeys.len() == pos.len(),
        av.len() == sh.na,
        forall|q: int| 0 <= q < n ==> #[trigger] args[q] == arow(sh, rtup(iv, q)),
        forall|o: int, q: int| 0 <= o < pos.len() && 0 <= q < n ==>
            #[trigger] row_not_distinct(ks[q], outkeys[o]) == (gidx(sh, rtup(iv, q)) == Some(pos[o] as int)),
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(av[j], sh.tys@[j], sh.ops@[j]),
    ensures
        forall|o: int, j: int| 0 <= o < pos.len() && 0 <= j < sh.na ==> #[trigger] cellv(av[j], sh.tys@[j],
            cnt[o] as int, vcount(sh, cnt, nn, o, j), acc[cix(o, j, sh.na as int)] as int, gcol_of(ks, args, outkeys, n)(o, j)),
{
    assert forall|o: int, j: int| 0 <= o < pos.len() && 0 <= j < sh.na implies #[trigger] cellv(av[j], sh.tys@[j],
        cnt[o] as int, vcount(sh, cnt, nn, o, j), acc[cix(o, j, sh.na as int)] as int, gcol_of(ks, args, outkeys, n)(o, j)) by {
        let i = pos[o] as int;
        assert(cells_at(sh, iv, 0, n, cnt, acc, nn, o, i));
        assert forall|q: int| 0 <= q < ks.len() implies #[trigger] row_not_distinct(ks[q], outkeys[o]) == (gidx(sh, rtup(iv, q)) == Some(i)) by {
            assert(row_not_distinct(ks[q], outkeys[o]) == (gidx(sh, rtup(iv, q)) == Some(pos[o] as int)));
        }
        assert forall|q: int| 0 <= q < ks.len() implies (#[trigger] args[q])[j] == argv(sh, j, rtup(iv, q)) by {
            assert(args[q] == arow(sh, rtup(iv, q)));
        }
        lemma_cellv_prefix(sh, iv, i, j, av[j], ks, args, outkeys[o], n);
        assert(ks.take(n) =~= ks);
        assert(args.take(n) =~= args);
        if !sh.vc {
            assert(!sh.anul@[j]);
            lemma_gnn_full(sh, iv, j, i, 0, n);
        }
    }
}

// =========================================================================================== the rows of the output

pub proof fn lemma_nodup_bag<A>(a: Seq<A>, b: Seq<A>)
    requires a.no_duplicates(), b.no_duplicates(), forall|x: A| a.contains(x) <==> b.contains(x),
    ensures a.to_multiset() == b.to_multiset(),
{
    a.lemma_multiset_has_no_duplicates();
    b.lemma_multiset_has_no_duplicates();
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    assert forall|x: A| a.to_multiset().count(x) == b.to_multiset().count(x) by {
        if a.contains(x) {
            assert(a.to_multiset().contains(x));
            assert(b.to_multiset().contains(x));
        }
    }
    assert(a.to_multiset() =~= b.to_multiset());
}

#[verifier::spinoff_prover]
pub proof fn lemma_rows_facts<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, sh: Shape, kouts: Seq<KeyOut>,
    kv: Seq<Expr>, av: Seq<Agg>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        shape_wf(sh),
        binds(db, env, sh, kouts, kv, av),
        forall|r: int| 0 <= r < rs.n ==> #[trigger] rgood(sh, idv(rs.ids@), r),
    ensures
        ({
            let c = svals_view(env.ctx@);
            let rows = src_rows(db, env.inputs@, rs);
            let iv = idv(rs.ids@);
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(arow(sh, rtup(iv, q)))
            &&& keys_of(db, c, rows, kv, av).len() == rs.n
            &&& gargs_of(db, c, rows, kv, av).len() == rs.n
            &&& args_of(db, c, rows, av).len() == rs.n
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] keys_of(db, c, rows, kv, av)[q] == krow(sh, kouts, rtup(iv, q))
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] gargs_of(db, c, rows, kv, av)[q] == arow(sh, rtup(iv, q))
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] args_of(db, c, rows, av)[q] == arow(sh, rtup(iv, q))
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] alldig(sh, rtup(iv, q))
        }),
{
    hide(group_input);
    hide(agg_args);
    let c = svals_view(env.ctx@);
    let rows = src_rows(db, env.inputs@, rs);
    let iv = idv(rs.ids@);
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {
        assert(rgood(sh, iv, q));
        lemma_row_sem(db, env, rs, sh, kouts, kv, av, q);
    }
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(arow(sh, rtup(iv, q))) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem(db, env, rs, sh, kouts, kv, av, q);
    }
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] keys_of(db, c, rows, kv, av)[q] == krow(sh, kouts, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem(db, env, rs, sh, kouts, kv, av, q);
    }
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] gargs_of(db, c, rows, kv, av)[q] == arow(sh, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem(db, env, rs, sh, kouts, kv, av, q);
    }
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] args_of(db, c, rows, av)[q] == arow(sh, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem(db, env, rs, sh, kouts, kv, av, q);
    }
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] alldig(sh, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_group_keys(sh: Shape, kouts: Seq<KeyOut>, iv: Seq<Seq<u32>>, ks: Seq<Row>, n: int, pos: Seq<usize>,
    cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, outkeys: Seq<Row>)
    requires
        shape_wf(sh),
        kouts.len() == sh.keys@.len(),
        kouts_inj(sh, kouts),
        cmp_exact(sh, iv, 0, n, pos, cnt, acc, nn),
        ks.len() == n,
        forall|q: int| 0 <= q < n ==> #[trigger] ks[q] == krow(sh, kouts, rtup(iv, q)),
        outkeys == Seq::new(pos.len(), |o: int| kdec(sh, kouts, pos[o] as int)),
    ensures
        outkeys.no_duplicates(),
        forall|o: int| 0 <= o < outkeys.len() ==> ks.contains(#[trigger] outkeys[o]),
        forall|q: int| 0 <= q < n ==> outkeys.contains(#[trigger] ks[q]),
        rows_tagged(ks, n, ktags(kouts)),
        ktags(kouts).len() == sh.keys@.len(),
        forall|o: int, q: int| 0 <= o < pos.len() && 0 <= q < n ==>
            #[trigger] row_not_distinct(ks[q], outkeys[o]) == (gidx(sh, rtup(iv, q)) == Some(pos[o] as int)),
{
    lemma_exact_ent(sh, iv, 0, n, pos, cnt, acc, nn);
    assert forall|q: int| 0 <= q < n implies alldig(sh, #[trigger] rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
    }
    assert forall|o1: int, o2: int| 0 <= o1 < outkeys.len() && 0 <= o2 < outkeys.len() && o1 != o2 implies outkeys[o1] != outkeys[o2] by {
        if outkeys[o1] == outkeys[o2] {
            lemma_kdec_inj(sh, kouts, pos[o1] as int, pos[o2] as int);
            if o1 < o2 {
                assert(pos[o1] < pos[o2]);
            } else {
                assert(pos[o2] < pos[o1]);
            }
        }
    }
    assert forall|o: int| 0 <= o < outkeys.len() implies ks.contains(#[trigger] outkeys[o]) by {
        let i = pos[o] as int;
        assert(cells_at(sh, iv, 0, n, cnt, acc, nn, o, i));
        let q = lemma_gcount_witness(sh, iv, i, 0, n);
        lemma_krow_kdec(sh, kouts, rtup(iv, q));
        assert(ks[q] == outkeys[o]);
    }
    assert forall|q: int| 0 <= q < n implies outkeys.contains(#[trigger] ks[q]) by {
        let tup = rtup(iv, q);
        lemma_krow_kdec(sh, kouts, tup);
        let i = gidx(sh, tup)->Some_0;
        lemma_gcount_pos(sh, iv, i, 0, n, q);
        assert(listed(pos, pos.len() as int, i));
        let o = choose|o: int| 0 <= o < pos.len() && #[trigger] pos[o] as int == i;
        assert(outkeys[o] == ks[q]);
    }
    assert forall|q: int, p: int| 0 <= q < n && 0 <= p < ktags(kouts).len() implies has_tag(#[trigger] ks[q][p], ktags(kouts)[p]) by {
        let tup = rtup(iv, q);
        lemma_krow_kdec(sh, kouts, tup);
        lemma_kdec_tagged(sh, kouts, gidx(sh, tup)->Some_0);
    }
    assert forall|o: int, q: int| 0 <= o < pos.len() && 0 <= q < n implies
        #[trigger] row_not_distinct(ks[q], outkeys[o]) == (gidx(sh, rtup(iv, q)) == Some(pos[o] as int)) by {
        lemma_key_match(sh, kouts, rtup(iv, q), pos[o] as int);
    }
}

pub open spec fn agg_tail<'a>(m: &MRel<'a>, nk: int, na: int, o: int) -> Row {
    Seq::new(na as nat, |j: int| m.cols@[nk + j]@[o]@)
}

pub proof fn lemma_out_rows<'a>(m: &MRel<'a>, outkeys: Seq<Row>, av: Seq<Agg>, ks: Seq<Row>, args: Seq<Row>, n: int, nk: int)
    requires
        m.width == nk + av.len(),
        m.len == outkeys.len(),
        m.cols@.len() == m.width,
        ks.len() == n,
        args.len() == n,
        forall|o: int| 0 <= o < outkeys.len() ==> (#[trigger] outkeys[o]).len() == nk,
        forall|p: int, o: int| 0 <= p < nk && 0 <= o < outkeys.len() ==> (#[trigger] m.cols@[p]@[o])@ == outkeys[o][p],
        forall|j: int, o: int| 0 <= j < av.len() && 0 <= o < outkeys.len() ==>
            agg_value(av[j], gcol_of(ks, args, outkeys, n)(o, j)) == Ok::<Val, SqlError>((#[trigger] m.cols@[nk + j]@[o])@),
    ensures
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] mrel_rows(m)[o] == outkeys[o] + agg_tail(m, nk, av.len() as int, o),
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] agg_row(av, group_members(ks, args, outkeys[o]))
            == Ok::<Row, SqlError>(agg_tail(m, nk, av.len() as int, o)),
{
    assert(ks.take(n) =~= ks);
    assert(args.take(n) =~= args);
    assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] mrel_rows(m)[o] == outkeys[o] + agg_tail(m, nk, av.len() as int, o) by {
        let row = mrel_row(m, o);
        assert(mrel_rows(m)[o] == row);
        assert forall|x: int| 0 <= x < row.len() implies row[x] == (outkeys[o] + agg_tail(m, nk, av.len() as int, o))[x] by {
            if x < nk {
                assert(row[x] == m.cols@[x]@[o]@);
            } else {
                assert(m.cols@[nk + (x - nk)] == m.cols@[x]);
            }
        }
        assert(row =~= outkeys[o] + agg_tail(m, nk, av.len() as int, o));
    }
    assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] agg_row(av, group_members(ks, args, outkeys[o]))
        == Ok::<Row, SqlError>(agg_tail(m, nk, av.len() as int, o)) by {
        let mg = group_members(ks, args, outkeys[o]);
        let row = agg_tail(m, nk, av.len() as int, o);
        let vr = agg_value_results(av, mg);
        assert forall|j: int| 0 <= j < vr.len() implies #[trigger] vr[j] == Ok::<Val, SqlError>(row[j]) by {
            assert(gcol_of(ks, args, outkeys, n)(o, j) == column(mg, j));
            assert(agg_value(av[j], gcol_of(ks, args, outkeys, n)(o, j)) == Ok::<Val, SqlError>((m.cols@[nk + j]@[o])@));
        }
        lemma_collect_all(vr, row);
        crate::bridge::collect::lemma_collect_pointwise::<Val>();
        assert(agg_row(av, mg) == collect(vr));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_group_link(db: Database, c: Row, rows: Seq<Row>, input: Query, kv: Seq<Expr>, av: Seq<Agg>,
    tags: Seq<(u8, u32)>, outkeys: Seq<Row>, aggrows: Seq<Row>, mrows: Seq<Row>)
    requires
        bag_ok(db, c, input, rows),
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok,
        rows_tagged(keys_of(db, c, rows, kv, av), rows.len() as int, tags),
        tags.len() == kv.len(),
        outkeys.no_duplicates(),
        forall|o: int| 0 <= o < outkeys.len() ==> keys_of(db, c, rows, kv, av).contains(#[trigger] outkeys[o]),
        forall|q: int| 0 <= q < rows.len() ==> outkeys.contains(#[trigger] keys_of(db, c, rows, kv, av)[q]),
        mrows.len() == outkeys.len(),
        aggrows.len() == outkeys.len(),
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] mrows[o] == outkeys[o] + aggrows[o],
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] agg_row(av, group_members(keys_of(db, c, rows, kv, av),
            gargs_of(db, c, rows, kv, av), outkeys[o])) == Ok::<Row, SqlError>(aggrows[o]),
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] aggs_order_free(av, group_members(keys_of(db, c, rows, kv, av),
            gargs_of(db, c, rows, kv, av), outkeys[o])),
    ensures
        bag_ok(db, c, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, mrows),
{
    hide(group_input);
    hide(eval_exprs);
    hide(agg_args);
    hide(group_by_op);
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    let n = rows.len() as int;
    let w = kv.len() as int;
    lemma_rows_tagged_exact(ks, n, tags);
    assert(ks.take(n) =~= ks);
    let d = distinct_rows(ks);
    lemma_distinct_rows_exact(ks);
    assert forall|o: int| 0 <= o < outkeys.len() implies (#[trigger] outkeys[o]).len() == w by {
        assert(ks.contains(outkeys[o]));
        let q = choose|q: int| 0 <= q < ks.len() && ks[q] == outkeys[o];
    }
    // every class representative is an output key
    assert forall|g: int| 0 <= g < d.len() implies #[trigger] outkeys.contains(d[g]) by {
        assert(d.contains(d[g]));
        assert(ks.contains(d[g]));
        let q = choose|q: int| 0 <= q < ks.len() && ks[q] == d[g];
        assert(outkeys.contains(ks[q]));
    }
    assert forall|g: int| 0 <= g < d.len() implies (#[trigger] d[g]).len() == w by {
        assert(d.contains(d[g]));
        assert(ks.contains(d[g]));
        let q = choose|q: int| 0 <= q < ks.len() && ks[q] == d[g];
    }
    let ofk = |k: Row| choose|o: int| 0 <= o < outkeys.len() && outkeys[o] == k;
    assert forall|g: int| 0 <= g < d.len() implies 0 <= #[trigger] ofk(d[g]) < outkeys.len() && outkeys[ofk(d[g])] == d[g] by {
        assert(outkeys.contains(d[g]));
    }
    let grows = Seq::new(d.len(), |g: int| d[g] + aggrows[ofk(d[g])]);
    let outs = Seq::new(d.len(), |g: int| match agg_row(av, group_members(ks, args, d[g])) {
        Ok(a) => Ok(d[g] + a),
        Err(e) => Err(e),
    });
    assert forall|g: int| 0 <= g < outs.len() implies #[trigger] outs[g] == Ok::<Row, SqlError>(grows[g]) by {
        let o = ofk(d[g]);
        assert(0 <= ofk(d[g]) < outkeys.len() && outkeys[ofk(d[g])] == d[g]);
        assert(agg_row(av, group_members(ks, args, outkeys[o])) == Ok::<Row, SqlError>(aggrows[o]));
    }
    lemma_collect_all(outs, grows);
    assert(group_rows(av, ks, args) == Ok::<Seq<Row>, SqlError>(grows));
    let gi = group_input_results(db, c, rows, kv, av);
    assert forall|i: int| 0 <= i < gi.len() implies #[trigger] gi[i] is Ok by {
        lemma_group_input_results(db, c, rows, kv, av, i);
    }
    crate::bridge::collect::lemma_collect_ok(gi);
    lemma_group_by_op_values(db, c, rows, kv, av);
    assert(group_by_op(db, c, rows, kv, av) == Ok::<Relation, SqlError>(grows));
    // the two row lists: duplicate-free, same rows
    assert forall|g1: int, g2: int| 0 <= g1 < grows.len() && 0 <= g2 < grows.len() && g1 != g2 implies grows[g1] != grows[g2] by {
        assert(d[g1].len() == w && d[g2].len() == w);
        if grows[g1] == grows[g2] {
            assert(grows[g1].subrange(0, w) =~= d[g1]);
            assert(grows[g2].subrange(0, w) =~= d[g2]);
        }
    }
    assert forall|o1: int, o2: int| 0 <= o1 < mrows.len() && 0 <= o2 < mrows.len() && o1 != o2 implies mrows[o1] != mrows[o2] by {
        if mrows[o1] == mrows[o2] {
            assert(mrows[o1].subrange(0, w) =~= outkeys[o1]);
            assert(mrows[o2].subrange(0, w) =~= outkeys[o2]);
        }
    }
    assert forall|x: Row| grows.contains(x) <==> mrows.contains(x) by {
        if grows.contains(x) {
            let g = choose|g: int| 0 <= g < grows.len() && grows[g] == x;
            let o = ofk(d[g]);
            assert(0 <= ofk(d[g]) < outkeys.len() && outkeys[ofk(d[g])] == d[g]);
            assert(mrows[o] == x);
        }
        if mrows.contains(x) {
            let o = choose|o: int| 0 <= o < mrows.len() && mrows[o] == x;
            assert(ks.contains(outkeys[o]));
            assert(d.contains(outkeys[o]));
            let g = choose|g: int| 0 <= g < d.len() && d[g] == outkeys[o];
            let o2 = ofk(d[g]);
            assert(0 <= ofk(d[g]) < outkeys.len() && outkeys[ofk(d[g])] == d[g]);
            assert(outkeys[o2] == outkeys[o]);
            assert(o2 == o);
            assert(grows[g] == x);
        }
    }
    lemma_nodup_bag(grows, mrows);
    // the hazard conditions of the congruence
    assert(groups_order_free(db, c, rows, kv, av, SqlError::TypeError)) by {
        assert forall|i: int| 0 <= i < rows.len() implies {
            let m = group_members(ks, args, #[trigger] ks[i]);
            aggs_order_free(av, m) && (agg_row(av, m) is Ok || agg_row(av, m) == Err::<Row, SqlError>(SqlError::TypeError))
        } by {
            assert(outkeys.contains(ks[i]));
            let o = choose|o: int| 0 <= o < outkeys.len() && outkeys[o] == ks[i];
            assert(aggs_order_free(av, group_members(ks, args, outkeys[o])));
            assert(agg_row(av, group_members(ks, args, outkeys[o])) == Ok::<Row, SqlError>(aggrows[o]));
        }
    }
    assert(uniform(gi, SqlError::TypeError));
    let canon = eval_query(db, c, input)->Ok_0;
    lemma_group_by_bag(db, c, rows, canon, kv, av, SqlError::TypeError, SqlError::TypeError);
    lemma_eval_op(db, c, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) });
}

proof fn lemma_members_all(ks0: Seq<Row>, args: Seq<Row>, r: int)
    requires
        ks0.len() == args.len(),
        0 <= r <= args.len(),
        forall|q: int| 0 <= q < ks0.len() ==> #[trigger] ks0[q] == Seq::<Val>::empty(),
    ensures group_members(ks0.take(r), args.take(r), Seq::<Val>::empty()) == args.take(r),
    decreases r,
{
    if r > 0 {
        lemma_members_all(ks0, args, r - 1);
        lemma_members_step(ks0, args, r - 1, Seq::<Val>::empty());
        assert(row_not_distinct(ks0[r - 1], Seq::<Val>::empty()));
        assert(args.take(r) =~= args.take(r - 1).push(args[r - 1]));
    } else {
        assert(ks0.take(0).len() == 0);
        assert(args.take(0) =~= Seq::<Row>::empty());
    }
}

#[verifier::spinoff_prover]
proof fn lemma_agg_cells<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, s: Shape, kouts: Seq<KeyOut>, kv: Seq<Expr>,
    av: Seq<Agg>, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, a: &Accs<'a>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        shape_wf(s),
        s.n == rs.n,
        s.keys@.len() == 0,
        binds(db, env, s, kouts, kv, av),
        forall|r: int| 0 <= r < rs.n ==> #[trigger] rgood(s, idv(rs.ids@), r),
        cells_at(s, idv(rs.ids@), 0, rs.n as int, cnt, acc, nn, 0, 0),
        cnt.len() == 1,
        acc_raw(s, cnt, acc, nn, 1, a),
    ensures
        accs_inv(a, av, one_col(args_of(db, svals_view(env.ctx@), src_rows(db, env.inputs@, rs), av), rs.n as int)),
        forall|q: int| 0 <= q < rs.n ==> #[trigger] agg_args(db, svals_view(env.ctx@) + src_rows(db, env.inputs@, rs)[q], av) is Ok,
{
    let c = svals_view(env.ctx@);
    let rows = src_rows(db, env.inputs@, rs);
    let iv = idv(rs.ids@);
    let n = rs.n as int;
    let args = args_of(db, c, rows, av);
    let ks0 = Seq::new(rs.n as nat, |q: int| Seq::<Val>::empty());
    let outkeys = seq![Seq::<Val>::empty()];
    let pos = seq![0usize];
    let fin = one_col(args, n);
    lemma_rows_facts(db, env, rs, s, kouts, kv, av);
    assert forall|j: int| 0 <= j < s.na implies #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]) by {
        assert(agg_bound(db, env, av[j], s.exprs@[j], s.tys@[j], s.ops@[j], s.anul@[j]));
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] args[q] == arow(s, rtup(iv, q)) by {}
    assert forall|o: int, q: int| 0 <= o < pos.len() && 0 <= q < n implies
        #[trigger] row_not_distinct(ks0[q], outkeys[o]) == (gidx(s, rtup(iv, q)) == Some(pos[o] as int)) by {
        assert(digits(s, rtup(iv, q)) =~= Seq::<int>::empty());
        assert(alldig(s, rtup(iv, q)));
    }
    assert forall|o: int| 0 <= o < pos.len() implies #[trigger] cells_at(s, iv, 0, n, cnt, acc, nn, o, pos[o] as int) by {}
    lemma_cells(s, iv, ks0, args, outkeys, pos, cnt, acc, nn, av, n);
    lemma_members_all(ks0, args, n);
    assert forall|o: int, j: int| 0 <= o < pos.len() && 0 <= j < s.na implies
        #[trigger] gcol_of(ks0, args, outkeys, n)(o, j) == fin(o, j) by {}
    assert forall|o: int, j: int| 0 <= o < 1 && 0 <= j < s.na implies #[trigger] cellv(av[j], s.tys@[j],
        cnt[o] as int, vcount(s, cnt, nn, o, j), acc[cix(o, j, s.na as int)] as int, fin(o, j)) by {
        assert(cellv(av[j], s.tys@[j], cnt[o] as int, vcount(s, cnt, nn, o, j), acc[cix(o, j, s.na as int)] as int,
            gcol_of(ks0, args, outkeys, n)(o, j)));
    }
    lemma_accs_inv(a, av, fin, s, cnt, acc, nn, 1);
}

#[verifier::spinoff_prover]
proof fn lemma_agg_out<'a>(db: Database, c: Row, rows: Seq<Row>, input: Query, av: Seq<Agg>, args: Seq<Row>, out: &MRel<'a>)
    requires
        bag_ok(db, c, input, rows),
        args == args_of(db, c, rows, av),
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] agg_args(db, c + rows[q], av) is Ok,
        forall|q: int| 0 <= q < av.len() ==> #[trigger] agg_order_free(av[q], one_col(args, rows.len() as int)(0, q)),
        out.width == av.len(),
        out.len == 1,
        out.cols@.len() == av.len(),
        forall|q: int| 0 <= q < av.len() ==> (#[trigger] out.cols@[q])@.len() == 1
            && agg_value(av[q], one_col(args, rows.len() as int)(0, q)) == Ok::<Val, SqlError>(out.cols@[q]@[0]@) && sval_ok(out.cols@[q]@[0]),
    ensures
        mrel_wf(out),
        bag_ok(db, c, Query::Aggregate { aggs: av, input: Box::new(input) }, mrel_rows(out)),
{
    hide(agg_value);
    hide(agg_args);
    let n = rows.len() as int;
    let fin = one_col(args, n);
    assert(args.take(n) =~= args);
    assert forall|q: int| 0 <= q < av.len() implies #[trigger] agg_order_free(av[q], column(args, q)) by {
        assert(fin(0, q) == column(args, q));
    }
    let row = mrel_row(out, 0);
    assert forall|q: int| 0 <= q < av.len() implies agg_value(av[q], column(args, q)) == Ok::<Val, SqlError>(#[trigger] row[q]) by {
        assert(row[q] == out.cols@[q]@[0]@);
        assert(fin(0, q) == column(args, q));
    }
    lemma_aggregate_link(db, c, rows, input, av, args, row);
    assert(mrel_rows(out) =~= seq![row]);
}

// =========================================================================================== row-id keys

/// How the value of a GROUP BY key is rebuilt from the digit it reads.
#[derive(Clone, Copy)]
pub enum KOut {
    /// A value digit: `keyval` of the digit.
    Val(KeyOut),
    /// A row-id digit of an input over table `t`: column `c` of that row.
    Cell { t: usize, c: usize },
}

/// One GROUP BY key of a shape that may have row-id digits: the digit it reads (`dix`), how its value is rebuilt,
/// and the type tag of its non-NULL values.
#[derive(Clone, Copy)]
pub struct KSrc {
    pub dix: usize,
    pub out: KOut,
    pub tag: (u8, u32),
}

/// The digit of a key column of radix `rad` (`nul`: with the NULL digit `rad - 1`) on a tuple.
pub open spec fn kdig(kc: KeyCol, nul: bool, rad: int, tup: Seq<u32>) -> Option<int> {
    if nul && kcnull(kc, tup) { Some(rad - 1) } else { kdigit(kc, vrad_of(nul, rad), tup) }
}

/// The key value of digit `d` of radix `rad` (`nul`: with the NULL digit).
pub open spec fn ksv(db: Database, out: KOut, nul: bool, rad: int, d: int) -> Val {
    if nul && d == rad - 1 {
        Val::Null
    } else {
        match out {
            KOut::Val(ko) => keyval(ko, d),
            KOut::Cell { t, c } => db.tables[t as int][d][c as int],
        }
    }
}

pub open spec fn kout_wf(db: Database, out: KOut, vr: int) -> bool {
    match out {
        KOut::Val(ko) => keyout_wf(ko, vr),
        KOut::Cell { t, c } => t < crate::flat_tables::TABLE_COUNT && c < table_width(t as int) && vr <= db.tables[t as int].len(),
    }
}

/// Key `e` reads the digit of `kc` (radix `rad`, `nul`): its SQL value is `ksv` of the digit, NULL or of tag `tag`.
pub open spec fn kbind<'a, 'b>(db: Database, env: &Env<'a, 'b>, e: Expr, kc: KeyCol, nul: bool, rad: int, out: KOut,
    tag: (u8, u32)) -> bool {
    &&& 1 <= rad <= MAX_SPACE
    &&& kout_wf(db, out, vrad_of(nul, rad))
    &&& forall|d: int| 0 <= d < rad ==> has_tag(#[trigger] ksv(db, out, nul, rad, d), tag)
    &&& forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kdig(kc, nul, rad, tup) is Some ==>
            eval_expr(db, env_row(db, env, tup), e) == Ok::<Val, SqlError>(ksv(db, out, nul, rad, kdig(kc, nul, rad, tup)->Some_0))
}

pub open spec fn kb_of<'a, 'b>(db: Database, env: &Env<'a, 'b>, kv: Seq<Expr>, kcs: Seq<KeyCol>, knul: Seq<bool>,
    radix: Seq<usize>, ksrc: Seq<KSrc>, p: int) -> bool {
    let x = ksrc[p].dix as int;
    &&& 0 <= x < kcs.len()
    &&& kbind(db, env, kv[p], kcs[x], knul[x], radix[x] as int, ksrc[p].out, ksrc[p].tag)
}

pub open spec fn abinds<'a, 'b>(db: Database, env: &Env<'a, 'b>, sh: Shape, av: Seq<Agg>) -> bool {
    &&& av.len() == sh.na
    &&& forall|j: int| 0 <= j < av.len() ==> #[trigger] agg_bound(db, env, av[j], sh.exprs@[j], sh.tys@[j], sh.ops@[j], sh.anul@[j])
}

/// The keys (each reading one digit of the shape, several keys possibly one digit) and the aggregates of a shape.
pub open spec fn binds2<'a, 'b>(db: Database, env: &Env<'a, 'b>, sh: Shape, ksrc: Seq<KSrc>, kv: Seq<Expr>, av: Seq<Agg>) -> bool {
    &&& kv.len() == ksrc.len()
    &&& abinds(db, env, sh, av)
    &&& forall|p: int| 0 <= p < kv.len() ==> #[trigger] kb_of(db, env, kv, sh.keys@, sh.knul@, sh.radix@, ksrc, p)
}

/// The keys compiled: digit columns `kcs` of radices `radix` (`ng` dense groups), the keys' sources `ksrc`;
/// `ident`: one value digit per key, in key order (`kos`, the form of `binds`).
pub open spec fn keys_ok2<'a, 'b>(db: Database, env: &Env<'a, 'b>, kv: Seq<Expr>, kcs: Seq<KeyCol>, knul: Seq<bool>,
    radix: Seq<usize>, ng: usize, kos: Seq<KeyOut>, ksrc: Seq<KSrc>, ident: bool) -> bool {
    let rv = radix.map_values(|x: usize| x as int);
    &&& radix.len() == kcs.len()
    &&& knul.len() == kcs.len()
    &&& forall|q: int| 0 <= q < kcs.len() ==> kc_wf(#[trigger] kcs[q])
    &&& rad_ok(rv, kcs.len() as int)
    &&& ng as int == prodr(rv, kcs.len() as int)
    &&& 1 <= ng <= MAX_SPACE
    &&& ksrc.len() == kv.len()
    &&& forall|p: int| 0 <= p < kv.len() ==> #[trigger] kb_of(db, env, kv, kcs, knul, radix, ksrc, p)
    &&& ident ==> kcs.len() == kv.len() && kos.len() == kv.len()
        && (forall|q: int| 0 <= q < kv.len() ==> #[trigger] key_bound(db, env, kv[q], kcs[q], kos[q], vrad_of(knul[q], radix[q] as int)))
        && (forall|q: int| 0 <= q < kv.len() ==> #[trigger] kn_ok(knul[q], kos[q]))
}

pub open spec fn tcol_tag(col: TCol) -> (u8, u32) {
    match col {
        TCol::I32(_) => (2u8, 0u32),
        TCol::I64(_) => (2u8, 0u32),
        TCol::N32(_, s) => (3u8, s),
        TCol::N64(_, s) => (3u8, s),
        TCol::N128(_, s) => (3u8, s),
        TCol::Date(_) => (4u8, 0u32),
        TCol::Nul(s, _) => slice_tag(s),
        _ => (6u8, 0u32),
    }
}

pub open spec fn slice_tag(s: crate::flat_tables::ColumnSlice) -> (u8, u32) {
    match s {
        crate::flat_tables::ColumnSlice::Int32(_) => (2u8, 0u32),
        crate::flat_tables::ColumnSlice::Int64(_) => (2u8, 0u32),
        crate::flat_tables::ColumnSlice::Numeric(_, sc) => (3u8, sc),
        crate::flat_tables::ColumnSlice::Date(_) => (4u8, 0u32),
        crate::flat_tables::ColumnSlice::Text(_, _) => (6u8, 0u32),
    }
}

pub proof fn lemma_tcol_tag(col: TCol, d: int)
    ensures has_tag(tcol_value(col, d), tcol_tag(col)),
{
    match col {
        TCol::Date(v) => {
            assert(crate::gendb_entry::source_check::date32_val(v@[d]) == Val::Date(v@[d] as int - 10957));
        },
        TCol::Nul(s, valid) => {
            lemma_nul_value(s, valid@, d);
            match s {
                crate::flat_tables::ColumnSlice::Date(v) => {
                    assert(crate::gendb_entry::source_check::date32_val(v@[d]) == Val::Date(v@[d] as int - 10957));
                },
                _ => {},
            }
        },
        TCol::Dk { codes, offs, bytes } => {
            lemma_dk_value(codes, offs@, bytes@, d);
        },
        _ => {},
    }
}

fn tcol_tag_exec(col: &TCol) -> (r: (u8, u32))
    ensures r == tcol_tag(*col),
{
    match col {
        TCol::I32(_) => (2u8, 0u32),
        TCol::I64(_) => (2u8, 0u32),
        TCol::N32(_, s) => (3u8, *s),
        TCol::N64(_, s) => (3u8, *s),
        TCol::N128(_, s) => (3u8, *s),
        TCol::Date(_) => (4u8, 0u32),
        TCol::Nul(s, _) => match s {
            crate::flat_tables::ColumnSlice::Int32(_) => (2u8, 0u32),
            crate::flat_tables::ColumnSlice::Int64(_) => (2u8, 0u32),
            crate::flat_tables::ColumnSlice::Numeric(_, sc) => (3u8, *sc),
            crate::flat_tables::ColumnSlice::Date(_) => (4u8, 0u32),
            crate::flat_tables::ColumnSlice::Text(_, _) => (6u8, 0u32),
        },
        _ => (6u8, 0u32),
    }
}

fn ktag_exec(ko: &KeyOut) -> (r: (u8, u32))
    ensures r == ktag(*ko),
{
    match ko {
        KeyOut::Text { .. } => (6u8, 0u32),
        KeyOut::Int { .. } => (2u8, 0u32),
        KeyOut::Date { .. } => (4u8, 0u32),
        KeyOut::Num { lo, scale } => (3u8, *scale),
        KeyOut::Dk { .. } => (6u8, 0u32),
    }
}

/// A stored column that may give value digits (a dictionary, integers, dates or numerics of at most 64 bits).
fn value_col(col: &TCol) -> bool {
    match col {
        TCol::Dict { .. } => true,
        TCol::I32(_) => true,
        TCol::Date(_) => true,
        TCol::N32(_, _) => true,
        TCol::I64(_) => true,
        TCol::N64(_, _) => true,
        TCol::Dk { codes, .. } => match codes {
            Codes::U64(_) => false,
            _ => true,
        },
        _ => false,
    }
}

/// `(i, k, c, t)`: key `e` is position `i` of the environment row, column `c` of input `k`, a non-empty table `t`.
pub open spec fn src_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, e: Expr, s: (usize, usize, usize, usize)) -> bool {
    let (i, k, c, t) = s;
    &&& e == Expr::Col(i as nat)
    &&& env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len()
    &&& env.posmap@[i - env.ctx@.len()] == (k, c)
    &&& k < env.inputs@.len()
    &&& env.inputs@[k as int] == Input::<'a>::Base(t)
    &&& t < crate::flat_tables::TABLE_COUNT
    &&& 0 < env.tabs.rows@[t as int] < NULL_ID
    &&& c < table_width(t as int)
    &&& c < env.tabs.cols@[t as int].len()
}

/// The column a key reads (`None`: not a column of a non-empty base input).
pub fn key_src<'a, 'b>(e: &EExpr, env: &Env<'a, 'b>, Ghost(db): Ghost<Database>) -> (r: Option<(usize, usize, usize, usize)>)
    requires env_ok(env, db),
    ensures r matches Some(s) ==> src_ok(db, env, view_expr(*e), s),
{
    let i = match e {
        EExpr::Col(i) => *i,
        _ => { return None; },
    };
    let nc = env.ctx.len();
    if i < nc {
        return None;
    }
    let p = i - nc;
    if p >= env.posmap.len() {
        return None;
    }
    let (k, c) = env.posmap[p];
    proof {
        assert(env.posmap@[p as int] == (k, c));
        assert(input_wf(db, &env.inputs@[k as int]));
    }
    let t = match &env.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => { return None; },
    };
    let n = env.tabs.rows[t];
    if n == 0 {
        return None;
    }
    proof {
        assert(table_ok(env.tabs, db, t as int));
        assert(c < table_width(t as int));
    }
    Some((i, k, c, t))
}

pub open spec fn vres_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, e: Expr, r: Option<(KeyCol, KeyOut, usize)>) -> bool {
    r matches Some((kc, ko, rad)) ==> kc_wf(kc) && 1 <= rad <= MAX_SPACE && key_bound(db, env, e, kc, ko, rad as int)
}

proof fn lemma_kdigit_range(kc: KeyCol, r: int, tup: Seq<u32>)
    requires kdigit(kc, r, tup) is Some,
    ensures 0 <= kdigit(kc, r, tup)->Some_0 < r,
{
}

proof fn lemma_val_bind<'a, 'b>(db: Database, env: &Env<'a, 'b>, e: Expr, kc: KeyCol, ko: KeyOut, vr: int, nul: bool, rad: int)
    requires
        key_bound(db, env, e, kc, ko, vr),
        1 <= vr,
        rad == vr + (if nul { 1int } else { 0int }),
        rad <= MAX_SPACE,
    ensures kbind(db, env, e, kc, nul, rad, KOut::Val(ko), ktag(ko)),
{
    assert(vrad_of(nul, rad) == vr);
    assert forall|d: int| 0 <= d < rad implies has_tag(#[trigger] ksv(db, KOut::Val(ko), nul, rad, d), ktag(ko)) by {
        lemma_keyval_tag(ko, d);
    }
    assert forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kdig(kc, nul, rad, tup) is Some implies
        eval_expr(db, env_row(db, env, tup), e) == Ok::<Val, SqlError>(ksv(db, KOut::Val(ko), nul, rad, kdig(kc, nul, rad, tup)->Some_0)) by {
        if nul && kcnull(kc, tup) {
        } else {
            assert(kdigit(kc, vr, tup) is Some);
            lemma_kdigit_range(kc, vr, tup);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_rid_bind<'a, 'b>(db: Database, env: &Env<'a, 'b>, i: usize, k: usize, c: usize, t: usize, nul: bool, rad: int)
    requires
        env_ok(env, db),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (k, c),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        env.tabs.rows@[t as int] > 0,
        rad == env.tabs.rows@[t as int] + (if nul { 1int } else { 0int }),
        rad <= MAX_SPACE,
    ensures
        kbind(db, env, Expr::Col(i as nat), KeyCol::Rid { k, len: env.tabs.rows@[t as int] }, nul, rad,
            KOut::Cell { t, c }, tcol_tag(env.tabs.cols@[t as int][c as int])),
{
    let p = i - env.ctx@.len();
    assert(env.posmap@[p] == (k, c));
    assert(input_wf(db, &env.inputs@[k as int]));
    assert(t < crate::flat_tables::TABLE_COUNT);
    assert(table_ok(env.tabs, db, t as int));
    assert(c < table_width(t as int));
    let len = env.tabs.rows@[t as int];
    let kc = KeyCol::Rid { k, len };
    let out = KOut::Cell { t, c };
    let col = env.tabs.cols@[t as int][c as int];
    assert(vrad_of(nul, rad) == len);
    assert forall|d: int| 0 <= d < rad implies has_tag(#[trigger] ksv(db, out, nul, rad, d), tcol_tag(col)) by {
        if !(nul && d == rad - 1) {
            assert(db.tables[t as int][d][c as int] == tcol_value(col, d));
            lemma_tcol_tag(col, d);
        }
    }
    assert forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) && #[trigger] kdig(kc, nul, rad, tup) is Some implies
        eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(ksv(db, out, nul, rad, kdig(kc, nul, rad, tup)->Some_0)) by {
        if nul && kcnull(kc, tup) {
            lemma_key_null(db, env, i as int, k, c, tup);
        } else {
            lemma_key_cell(db, env, i as int, k, c, t, tup);
            let id = tup[k as int] as int;
            assert(db.tables[t as int][id][c as int] == tcol_value(col, id));
        }
    }
}

/// The digits of the keys of a GROUP BY: an input with a key column without value digits (text, wide numerics, a
/// dictionary with repeated entries or a value range over the bound), or whose keys' value digits span more
/// combinations than its rows, is read by row id (one digit for all its keys); the other keys get value digits.
#[verifier::spinoff_prover]
fn compile_keys2<'a, 'b>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, keys: &Vec<EExpr>, hasnull: &Vec<bool>, par: &Par,
    dkv: bool, rid_all: bool, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<(Vec<KeyCol>, Vec<bool>, Vec<usize>, usize, Vec<KeyOut>, Vec<KSrc>, bool)>)
    requires
        shared_ok(par, rs.ids@),
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
    ensures
        r matches Some((kcs, knul, radix, ng, kos, ksrc, ident)) ==>
            keys_ok2(db, env, view_exprs(keys@), kcs@, knul@, radix@, ng, kos@, ksrc@, ident),
{
    let ghost kv = view_exprs(keys@);
    proof {
        lemma_view_exprs_index(keys@);
    }
    let nk = keys.len();
    let nin = env.inputs.len();
    let mut rid: Vec<bool> = Vec::new();
    let mut prod: Vec<usize> = Vec::new();
    let mut dkin: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < nin
        invariant k <= nin, rid@.len() == k, prod@.len() == k, dkin@.len() == k,
            forall|q: int| 0 <= q < k ==> #[trigger] prod@[q] <= MAX_SPACE + 1,
        decreases nin - k,
    {
        rid.push(false);
        prod.push(1);
        dkin.push(false);
        k = k + 1;
    }
    // the key columns; an input with a column without value digits is read by row id
    let mut srcs: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut p: usize = 0;
    while p < nk
        invariant
            env_ok(env, db),
            nk == keys@.len(),
            kv == view_exprs(keys@),
            kv.len() == nk,
            forall|q: int| 0 <= q < nk ==> #[trigger] kv[q] == view_expr(keys@[q]),
            nin == env.inputs@.len(),
            rid@.len() == nin,
            dkin@.len() == nin,
            p <= nk,
            srcs@.len() == p,
            forall|q: int| 0 <= q < p ==> #[trigger] src_ok(db, env, kv[q], srcs@[q]),
        decreases nk - p,
    {
        let s = match key_src(&keys[p], env, Ghost(db)) {
            Some(s) => s,
            None => { return None; },
        };
        let (_i, k, c, t) = s;
        if rid_all || !value_col(&env.tabs.cols[t][c]) {
            rid[k] = true;
        }
        // a sorted-dictionary key: value digits (codes) also beyond the input's rows, but not on a NULL-padded input
        let dk = match &env.tabs.cols[t][c] {
            TCol::Dk { .. } => true,
            _ => false,
        };
        if dk {
            if k < hasnull.len() && hasnull[k] {
                rid[k] = true;
            }
            dkin[k] = true;
        }
        srcs.push(s);
        p = p + 1;
    }
    let mut vres: Vec<Option<(KeyCol, KeyOut, usize)>> = Vec::new();
    let mut p: usize = 0;
    while p < nk
        invariant
            shared_ok(par, rs.ids@),
            env_ok(env, db),
            rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
            nk == keys@.len(),
            kv == view_exprs(keys@),
            kv.len() == nk,
            forall|q: int| 0 <= q < nk ==> #[trigger] kv[q] == view_expr(keys@[q]),
            nin == env.inputs@.len(),
            rid@.len() == nin,
            srcs@.len() == nk,
            forall|q: int| 0 <= q < nk ==> #[trigger] src_ok(db, env, kv[q], srcs@[q]),
            p <= nk,
            vres@.len() == p,
            forall|q: int| 0 <= q < p ==> #[trigger] vres_ok(db, env, kv[q], vres@[q]),
        decreases nk - p,
    {
        let (_i, k, _c, _t) = srcs[p];
        proof {
            assert(src_ok(db, env, kv[p as int], srcs@[p as int]));
        }
        if rid[k] {
            vres.push(None);
        } else {
            let r = compile_key(&keys[p], env, rids, rn, Ghost(rs), par, dispatch, Ghost(db));
            match r {
                None => { rid[k] = true; },
                Some(_) => {},
            }
            vres.push(r);
        }
        proof {
            assert forall|q: int| 0 <= q < p + 1 implies #[trigger] vres_ok(db, env, kv[q], vres@[q]) by {}
        }
        p = p + 1;
    }
    // the value digit combinations of every input: read by row id when they exceed its rows
    let mut p: usize = 0;
    while p < nk
        invariant
            env_ok(env, db),
            nk == keys@.len(),
            kv.len() == nk,
            nin == env.inputs@.len(),
            rid@.len() == nin,
            prod@.len() == nin,
            forall|q: int| 0 <= q < nin ==> #[trigger] prod@[q] <= MAX_SPACE + 1,
            srcs@.len() == nk,
            forall|q: int| 0 <= q < nk ==> #[trigger] src_ok(db, env, kv[q], srcs@[q]),
            vres@.len() == nk,
            forall|q: int| 0 <= q < nk ==> #[trigger] vres_ok(db, env, kv[q], vres@[q]),
            p <= nk,
        decreases nk - p,
    {
        let (_i, k, _c, _t) = srcs[p];
        proof {
            assert(src_ok(db, env, kv[p as int], srcs@[p as int]));
            assert(vres_ok(db, env, kv[p as int], vres@[p as int]));
        }
        if !rid[k] {
            match vres[p] {
                Some((_, _, vr)) => {
                    let r = if k < hasnull.len() && hasnull[k] { vr + 1 } else { vr };
                    let cur = prod[k];
                    if cur > MAX_SPACE / r {
                        prod[k] = MAX_SPACE + 1;
                    } else {
                        proof {
                            assert(cur * r <= MAX_SPACE) by (nonlinear_arith) requires cur <= MAX_SPACE as int / r as int, r >= 1;
                        }
                        prod[k] = cur * r;
                    }
                },
                None => {},
            }
        }
        p = p + 1;
    }
    let mut p: usize = 0;
    while p < nk
        invariant
            env_ok(env, db),
            nk == keys@.len(),
            kv.len() == nk,
            nin == env.inputs@.len(),
            rid@.len() == nin,
            prod@.len() == nin,
            dkin@.len() == nin,
            srcs@.len() == nk,
            forall|q: int| 0 <= q < nk ==> #[trigger] src_ok(db, env, kv[q], srcs@[q]),
            p <= nk,
        decreases nk - p,
    {
        let (_i, k, _c, t) = srcs[p];
        proof {
            assert(src_ok(db, env, kv[p as int], srcs@[p as int]));
        }
        let lim = if k < hasnull.len() && hasnull[k] { env.tabs.rows[t] + 1 } else { env.tabs.rows[t] };
        if prod[k] > lim && !(dkv && dkin[k] && prod[k] <= MAX_SPACE && lim > RID_SMALL) {
            rid[k] = true;
        }
        p = p + 1;
    }
    let (d, ksrc, ident) = build_digits(env, Ghost(kv), &srcs, &vres, &rid, hasnull, Ghost(db))?;
    let Digits { kcs, knul, radix, kos, ng } = d;
    Some((kcs, knul, radix, ng, kos, ksrc, ident))
}

/// Digit columns under construction: their radices, NULL digits and value forms, `ng` combinations.
pub struct Digits {
    pub kcs: Vec<KeyCol>,
    pub knul: Vec<bool>,
    pub radix: Vec<usize>,
    pub kos: Vec<KeyOut>,
    pub ng: usize,
}

pub open spec fn dig_ok(d: &Digits) -> bool {
    let rv = d.radix@.map_values(|x: usize| x as int);
    &&& d.radix@.len() == d.kcs@.len()
    &&& d.knul@.len() == d.kcs@.len()
    &&& d.kos@.len() == d.kcs@.len()
    &&& forall|q: int| 0 <= q < d.kcs@.len() ==> kc_wf(#[trigger] d.kcs@[q])
    &&& forall|q: int| 0 <= q < d.kcs@.len() ==> 1 <= #[trigger] d.radix@[q] <= MAX_SPACE
    &&& rad_ok(rv, d.kcs@.len() as int)
    &&& d.ng as int == prodr(rv, d.kcs@.len() as int)
    &&& 1 <= d.ng <= MAX_SPACE
}

/// One more digit (`false`: the digit space would exceed `MAX_SPACE`).
fn push_digit(d: &mut Digits, kc: KeyCol, nul: bool, rad: usize, ko: KeyOut) -> (ok: bool)
    requires dig_ok(old(d)), kc_wf(kc), 1 <= rad <= MAX_SPACE,
    ensures
        ok ==> dig_ok(final(d)),
        ok ==> final(d).kcs@ == old(d).kcs@.push(kc) && final(d).knul@ == old(d).knul@.push(nul)
            && final(d).radix@ == old(d).radix@.push(rad) && final(d).kos@ == old(d).kos@.push(ko),
{
    let ng = d.ng;
    if rad > MAX_SPACE / ng {
        return false;
    }
    proof {
        assert(ng * rad <= MAX_SPACE) by (nonlinear_arith) requires rad <= MAX_SPACE as int / ng as int, ng >= 1;
        assert(1 <= ng * rad) by (nonlinear_arith) requires ng >= 1, rad >= 1;
    }
    let ghost r0 = d.radix@;
    let ghost c0 = d.kcs@;
    d.kcs.push(kc);
    d.knul.push(nul);
    d.radix.push(rad);
    d.kos.push(ko);
    d.ng = ng * rad;
    proof {
        let rv = d.radix@.map_values(|x: usize| x as int);
        let rv0 = r0.map_values(|x: usize| x as int);
        assert forall|q: int| 0 <= q < c0.len() implies rv[q] == rv0[q] by {}
        lemma_prodr_ext(rv0, rv, c0.len() as int);
        assert forall|q: int| 0 <= q < d.kcs@.len() implies kc_wf(#[trigger] d.kcs@[q]) by {
            if q < c0.len() {
                assert(d.kcs@[q] == old(d).kcs@[q]);
            }
        }
        assert forall|q: int| 0 <= q < d.kcs@.len() implies 1 <= #[trigger] d.radix@[q] <= MAX_SPACE by {
            if q < c0.len() {
                assert(d.radix@[q] == r0[q]);
            }
        }
    }
    true
}

pub open spec fn dig_prefix(d0: &Digits, d1: &Digits) -> bool {
    &&& d0.kcs@.len() <= d1.kcs@.len()
    &&& forall|x: int| 0 <= x < d0.kcs@.len() ==> d1.kcs@[x] == d0.kcs@[x] && d1.knul@[x] == d0.knul@[x]
            && d1.radix@[x] == d0.radix@[x] && d1.kos@[x] == d0.kos@[x]
}

/// The row-id digit of input `k` for a key over its column `c`: the input's digit when it has one (`ridix[k]`),
/// else a new one.
fn rid_key<'a, 'b>(env: &Env<'a, 'b>, d: &mut Digits, ridix: &mut Vec<usize>, s: (usize, usize, usize, usize), nul: bool,
    Ghost(db): Ghost<Database>, Ghost(e): Ghost<Expr>) -> (r: Option<KSrc>)
    requires
        env_ok(env, db),
        dig_ok(old(d)),
        src_ok(db, env, e, s),
        s.1 < old(ridix)@.len(),
    ensures
        final(ridix)@.len() == old(ridix)@.len(),
        r matches Some(ks) ==> {
            &&& dig_ok(final(d))
            &&& dig_prefix(old(d), final(d))
            &&& 0 <= ks.dix < final(d).kcs@.len()
            &&& kbind(db, env, e, final(d).kcs@[ks.dix as int], final(d).knul@[ks.dix as int], final(d).radix@[ks.dix as int] as int,
                    ks.out, ks.tag)
        },
{
    let (i, k, c, t) = s;
    let len = env.tabs.rows[t];
    let rad = if nul { len + 1 } else { len };
    if rad > MAX_SPACE {
        return None;
    }
    let ghost d0 = *d;
    let x0 = ridix[k];
    let x = if x0 < d.kcs.len() {
        let same = match d.kcs[x0] {
            KeyCol::Rid { k: k2, len: l2 } => k2 == k && l2 == len,
            _ => false,
        };
        if !same || d.knul[x0] != nul || d.radix[x0] != rad {
            return None;
        }
        x0
    } else {
        if !push_digit(d, KeyCol::Rid { k, len }, nul, rad, KeyOut::Int { lo: 0 }) {
            return None;
        }
        let x = d.kcs.len() - 1;
        ridix[k] = x;
        x
    };
    let tag = tcol_tag_exec(&env.tabs.cols[t][c]);
    proof {
        assert(d.kcs@[x as int] == KeyCol::Rid { k, len: env.tabs.rows@[t as int] });
        lemma_rid_bind(db, env, i, k, c, t, nul, rad as int);
    }
    Some(KSrc { dix: x, out: KOut::Cell { t, c }, tag })
}

/// The value digit `(kc, ko, vr)` of a key, appended (with a NULL digit when `nul`).
fn val_key<'a, 'b>(env: &Env<'a, 'b>, d: &mut Digits, kc: KeyCol, ko: KeyOut, vr: usize, nul: bool, Ghost(db): Ghost<Database>,
    Ghost(e): Ghost<Expr>) -> (r: Option<KSrc>)
    requires
        dig_ok(old(d)),
        vres_ok(db, env, e, Some((kc, ko, vr))),
    ensures
        r matches Some(ks) ==> {
            &&& dig_ok(final(d))
            &&& dig_prefix(old(d), final(d))
            &&& final(d).kcs@.len() == old(d).kcs@.len() + 1
            &&& ks.dix == old(d).kcs@.len()
            &&& kbind(db, env, e, final(d).kcs@[ks.dix as int], final(d).knul@[ks.dix as int], final(d).radix@[ks.dix as int] as int,
                    ks.out, ks.tag)
            &&& key_bound(db, env, e, final(d).kcs@[ks.dix as int], final(d).kos@[ks.dix as int],
                    vrad_of(final(d).knul@[ks.dix as int], final(d).radix@[ks.dix as int] as int))
            &&& kn_ok(final(d).knul@[ks.dix as int], final(d).kos@[ks.dix as int])
        },
{
    if nul {
        match ko {
            KeyOut::Dk { .. } => { return None; },
            _ => {},
        }
    }
    let mut rad = vr;
    if nul {
        if vr >= MAX_SPACE {
            return None;
        }
        rad = vr + 1;
    }
    let x = d.kcs.len();
    if !push_digit(d, kc, nul, rad, ko) {
        return None;
    }
    let tag = ktag_exec(&ko);
    proof {
        lemma_val_bind(db, env, e, kc, ko, vr as int, nul, rad as int);
        assert(vrad_of(nul, rad as int) == vr as int);
        assert(d.kcs@[x as int] == kc && d.knul@[x as int] == nul && d.radix@[x as int] == rad && d.kos@[x as int] == ko);
    }
    Some(KSrc { dix: x, out: KOut::Val(ko), tag })
}

proof fn lemma_kb_keep<'a, 'b>(db: Database, env: &Env<'a, 'b>, kv: Seq<Expr>, d0: &Digits, d1: &Digits, s0: Seq<KSrc>,
    s1: Seq<KSrc>, q: int)
    requires
        kb_of(db, env, kv, d0.kcs@, d0.knul@, d0.radix@, s0, q),
        dig_prefix(d0, d1),
        s1[q] == s0[q],
    ensures kb_of(db, env, kv, d1.kcs@, d1.knul@, d1.radix@, s1, q),
{
    let x = s0[q].dix as int;
    assert(d1.kcs@[x] == d0.kcs@[x] && d1.knul@[x] == d0.knul@[x] && d1.radix@[x] == d0.radix@[x]);
}

/// The digits of the keys: the row-id digit of input `k` for the keys of a `rid` input (one per input), value
/// digits `vres` for the others.
#[verifier::spinoff_prover]
fn build_digits<'a, 'b>(env: &Env<'a, 'b>, Ghost(kv): Ghost<Seq<Expr>>, srcs: &Vec<(usize, usize, usize, usize)>,
    vres: &Vec<Option<(KeyCol, KeyOut, usize)>>, rid: &Vec<bool>, hasnull: &Vec<bool>, Ghost(db): Ghost<Database>)
    -> (r: Option<(Digits, Vec<KSrc>, bool)>)
    requires
        env_ok(env, db),
        rid@.len() == env.inputs@.len(),
        srcs@.len() == kv.len(),
        vres@.len() == kv.len(),
        forall|q: int| 0 <= q < kv.len() ==> #[trigger] src_ok(db, env, kv[q], srcs@[q]),
        forall|q: int| 0 <= q < kv.len() ==> #[trigger] vres_ok(db, env, kv[q], vres@[q]),
    ensures
        r matches Some((d, ksrc, ident)) ==> {
            &&& dig_ok(&d)
            &&& ksrc@.len() == kv.len()
            &&& forall|p: int| 0 <= p < kv.len() ==> #[trigger] kb_of(db, env, kv, d.kcs@, d.knul@, d.radix@, ksrc@, p)
            &&& ident ==> d.kcs@.len() == kv.len() && (forall|q: int| 0 <= q < kv.len() ==>
                    #[trigger] key_bound(db, env, kv[q], d.kcs@[q], d.kos@[q], vrad_of(d.knul@[q], d.radix@[q] as int)))
                && (forall|q: int| 0 <= q < kv.len() ==> #[trigger] kn_ok(d.knul@[q], d.kos@[q]))
        },
{
    let nk = srcs.len();
    let nin = rid.len();
    let mut ridix: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < nin
        invariant k <= nin, ridix@.len() == k,
        decreases nin - k,
    {
        ridix.push(usize::MAX);
        k = k + 1;
    }
    let mut d = Digits { kcs: Vec::new(), knul: Vec::new(), radix: Vec::new(), kos: Vec::new(), ng: 1 };
    proof {
        assert(d.radix@.map_values(|x: usize| x as int).len() == 0);
    }
    let mut ksrc: Vec<KSrc> = Vec::new();
    let mut ident = true;
    let mut p: usize = 0;
    while p < nk
        invariant
            env_ok(env, db),
            nk == kv.len(),
            nin == env.inputs@.len(),
            rid@.len() == nin,
            ridix@.len() == nin,
            srcs@.len() == nk,
            vres@.len() == nk,
            forall|q: int| 0 <= q < nk ==> #[trigger] src_ok(db, env, kv[q], srcs@[q]),
            forall|q: int| 0 <= q < nk ==> #[trigger] vres_ok(db, env, kv[q], vres@[q]),
            p <= nk,
            dig_ok(&d),
            ksrc@.len() == p,
            forall|q: int| 0 <= q < p ==> #[trigger] kb_of(db, env, kv, d.kcs@, d.knul@, d.radix@, ksrc@, q),
            ident ==> d.kcs@.len() == p && (forall|q: int| 0 <= q < p ==>
                #[trigger] key_bound(db, env, kv[q], d.kcs@[q], d.kos@[q], vrad_of(d.knul@[q], d.radix@[q] as int)))
                && (forall|q: int| 0 <= q < p ==> #[trigger] kn_ok(d.knul@[q], d.kos@[q])),
        decreases nk - p,
    {
        let s = srcs[p];
        let k = s.1;
        proof {
            assert(src_ok(db, env, kv[p as int], srcs@[p as int]));
            assert(vres_ok(db, env, kv[p as int], vres@[p as int]));
        }
        let nul = k < hasnull.len() && hasnull[k];
        let ghost d0 = d;
        let ghost s0 = ksrc@;
        let ks = if rid[k] {
            ident = false;
            match rid_key(env, &mut d, &mut ridix, s, nul, Ghost(db), Ghost(kv[p as int])) {
                Some(ks) => ks,
                None => { return None; },
            }
        } else {
            let (kc, ko, vr) = match vres[p] {
                Some(v) => v,
                None => { return None; },
            };
            match val_key(env, &mut d, kc, ko, vr, nul, Ghost(db), Ghost(kv[p as int])) {
                Some(ks) => ks,
                None => { return None; },
            }
        };
        ksrc.push(ks);
        proof {
            assert forall|q: int| 0 <= q < p + 1 implies #[trigger] kb_of(db, env, kv, d.kcs@, d.knul@, d.radix@, ksrc@, q) by {
                if q < p {
                    assert(kb_of(db, env, kv, d0.kcs@, d0.knul@, d0.radix@, s0, q));
                    lemma_kb_keep(db, env, kv, &d0, &d, s0, ksrc@, q);
                }
            }
            if ident {
                assert forall|q: int| 0 <= q < p + 1 implies
                    #[trigger] key_bound(db, env, kv[q], d.kcs@[q], d.kos@[q], vrad_of(d.knul@[q], d.radix@[q] as int)) by {
                    if q < p {
                        assert(key_bound(db, env, kv[q], d0.kcs@[q], d0.kos@[q], vrad_of(d0.knul@[q], d0.radix@[q] as int)));
                    }
                }
                assert forall|q: int| 0 <= q < p + 1 implies #[trigger] kn_ok(d.knul@[q], d.kos@[q]) by {
                    if q < p {
                        assert(kn_ok(d0.knul@[q], d0.kos@[q]));
                    }
                }
            }
        }
        p = p + 1;
    }
    Some((d, ksrc, ident))
}

/// The shape of a GROUP BY whose keys may read row-id digits (`ident`: none does, the shape is `binds`'s).
pub fn compile_shape2<'a, 'b>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, hasnull: &Vec<bool>,
    par: &Par, dkv: bool, rid_all: bool, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<(Shape, Vec<KeyOut>, Vec<KSrc>, bool)>)
    requires
        shared_ok(par, rs.ids@),
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
    ensures
        r matches Some((sh, kouts, ksrc, ident)) ==> shape_wf(sh) && sh.n == rs.n
            && binds2(db, env, sh, ksrc@, view_exprs(keys@), view_aggs(aggs@))
            && (ident ==> binds(db, env, sh, kouts@, view_exprs(keys@), view_aggs(aggs@))),
{
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    let nokeys: Vec<EExpr> = Vec::new();
    proof {
        lemma_view_exprs_index(nokeys@);
        lemma_view_exprs_index(keys@);
    }
    let (s0, k0) = compile_shape(env, rids, rn, Ghost(rs), &nokeys, aggs, hasnull, par, dispatch, Ghost(db))?;
    let (kcs, knul, radix, ng, kos, ksrc, ident) = compile_keys2(env, rids, rn, Ghost(rs), keys, hasnull, par, dkv, rid_all, dispatch, Ghost(db))?;
    let ghost g0 = s0;
    proof {
        assert(binds(db, env, g0, k0@, view_exprs(nokeys@), av));
    }
    let Shape { keys: _k, knul: _n, radix: _r, ng: _g, exprs, tys, ops, anul, nulls, vc, na, n } = s0;
    let sh = Shape { keys: kcs, knul, radix, ng, exprs, tys, ops, anul, nulls, vc, na, n };
    proof {
        assert(rads(sh) == sh.radix@.map_values(|x: usize| x as int));
        assert(sh.exprs == g0.exprs && sh.tys == g0.tys && sh.ops == g0.ops && sh.anul == g0.anul);
        assert(shape_wf(sh));
        assert forall|j: int| 0 <= j < av.len() implies
            #[trigger] agg_bound(db, env, av[j], sh.exprs@[j], sh.tys@[j], sh.ops@[j], sh.anul@[j]) by {
            assert(agg_bound(db, env, av[j], g0.exprs@[j], g0.tys@[j], g0.ops@[j], g0.anul@[j]));
        }
        assert(abinds(db, env, sh, av));
        if ident {
            assert forall|q: int| 0 <= q < kv.len() implies #[trigger] key_bound(db, env, kv[q], sh.keys@[q], kos@[q], vrad(sh, q)) by {
                assert(key_bound(db, env, kv[q], sh.keys@[q], kos@[q], vrad_of(sh.knul@[q], sh.radix@[q] as int)));
            }
            assert forall|q: int| 0 <= q < kv.len() implies #[trigger] kn_ok(sh.knul@[q], kos@[q]) by {
                assert(kn_ok(knul@[q], kos@[q]));
            }
        }
    }
    Some((sh, kos, ksrc, ident))
}

/// `compile_shape2` letting sorted-dictionary keys get value digits beyond their input's rows (a sparse space, for
/// partition-sorted lists); a space too wide for the partitions takes the row-id digits instead.
fn compile_shape_dk<'a, 'b>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, keys: &Vec<EExpr>,
    aggs: &'a Vec<EAgg>, hasnull: &Vec<bool>, par: &Par, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<(Shape, Vec<KeyOut>, Vec<KSrc>, bool)>)
    requires
        shared_ok(par, rs.ids@),
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
    ensures
        r matches Some((sh, kouts, ksrc, ident)) ==> shape_wf(sh) && sh.n == rs.n
            && binds2(db, env, sh, ksrc@, view_exprs(keys@), view_aggs(aggs@))
            && (ident ==> binds(db, env, sh, kouts@, view_exprs(keys@), view_aggs(aggs@))),
{
    let r = compile_shape2(env, rids, rn, Ghost(rs), keys, aggs, hasnull, par, true, false, dispatch, Ghost(db))?;
    if has_dk_out(&r.1) && r.0.ng > SPARSE_MAX {
        compile_shape2(env, rids, rn, Ghost(rs), keys, aggs, hasnull, par, false, false, dispatch, Ghost(db))
    } else {
        Some(r)
    }
}

// =========================================================================================== rows of a shape with row-id keys

pub open spec fn ksrc_val(db: Database, sh: Shape, ks: KSrc, ds: Seq<int>) -> Val {
    let x = ks.dix as int;
    ksv(db, ks.out, sh.knul@[x], rads(sh)[x], ds[x])
}

pub open spec fn krow2(db: Database, sh: Shape, ksrc: Seq<KSrc>, tup: Seq<u32>) -> Row {
    Seq::new(ksrc.len(), |p: int| ksrc_val(db, sh, ksrc[p], digits(sh, tup)))
}

pub open spec fn kdec2(db: Database, sh: Shape, ksrc: Seq<KSrc>, i: int) -> Row {
    Seq::new(ksrc.len(), |p: int| ksrc_val(db, sh, ksrc[p], dec(i, rads(sh), sh.keys@.len() as int)))
}

pub open spec fn ktags2(ksrc: Seq<KSrc>) -> Seq<(u8, u32)> {
    ksrc.map_values(|ks: KSrc| ks.tag)
}

pub proof fn lemma_krow2_kdec2(db: Database, sh: Shape, ksrc: Seq<KSrc>, tup: Seq<u32>)
    requires shape_wf(sh), alldig(sh, tup),
    ensures
        0 <= gidx(sh, tup)->Some_0 < sh.ng,
        krow2(db, sh, ksrc, tup) == kdec2(db, sh, ksrc, gidx(sh, tup)->Some_0),
{
    let ds = digits(sh, tup);
    lemma_digits_ok(sh, tup);
    lemma_enc_range(ds, rads(sh));
    lemma_dec_enc(ds, rads(sh));
    assert(krow2(db, sh, ksrc, tup) =~= kdec2(db, sh, ksrc, gidx(sh, tup)->Some_0));
}

pub proof fn lemma_kdec2_tagged<'a, 'b>(db: Database, env: &Env<'a, 'b>, sh: Shape, ksrc: Seq<KSrc>, kv: Seq<Expr>,
    av: Seq<Agg>, i: int)
    requires shape_wf(sh), binds2(db, env, sh, ksrc, kv, av), 0 <= i < sh.ng,
    ensures
        kdec2(db, sh, ksrc, i).len() == ktags2(ksrc).len(),
        forall|p: int| 0 <= p < ktags2(ksrc).len() ==> has_tag(#[trigger] kdec2(db, sh, ksrc, i)[p], ktags2(ksrc)[p]),
{
    let nd = sh.keys@.len() as int;
    lemma_enc_dec(i, rads(sh), nd);
    let ds = dec(i, rads(sh), nd);
    assert forall|p: int| 0 <= p < ktags2(ksrc).len() implies has_tag(#[trigger] kdec2(db, sh, ksrc, i)[p], ktags2(ksrc)[p]) by {
        assert(kb_of(db, env, kv, sh.keys@, sh.knul@, sh.radix@, ksrc, p));
        let x = ksrc[p].dix as int;
        assert(rads(sh)[x] == sh.radix@[x] as int);
        assert(0 <= ds[x] < rads(sh)[x]);
        assert(has_tag(ksv(db, ksrc[p].out, sh.knul@[x], sh.radix@[x] as int, ds[x]), ksrc[p].tag));
    }
}

pub proof fn lemma_key_sem2<'a, 'b>(db: Database, env: &Env<'a, 'b>, sh: Shape, ksrc: Seq<KSrc>, kv: Seq<Expr>,
    av: Seq<Agg>, tup: Seq<u32>, p: int)
    requires
        shape_wf(sh),
        binds2(db, env, sh, ksrc, kv, av),
        tuple_ok(db, env.inputs@, tup),
        alldig(sh, tup),
        0 <= p < kv.len(),
    ensures
        eval_expr(db, env_row(db, env, tup), kv[p]) == Ok::<Val, SqlError>(krow2(db, sh, ksrc, tup)[p]),
{
    assert(kb_of(db, env, kv, sh.keys@, sh.knul@, sh.radix@, ksrc, p));
    let x = ksrc[p].dix as int;
    assert(kd(sh, x, tup) is Some);
    assert(rads(sh)[x] == sh.radix@[x] as int);
    assert(kdig(sh.keys@[x], sh.knul@[x], sh.radix@[x] as int, tup) == kd(sh, x, tup));
}

pub proof fn lemma_arg_sem2<'a, 'b>(db: Database, env: &Env<'a, 'b>, sh: Shape, av: Seq<Agg>, tup: Seq<u32>, full: bool, j: int)
    requires
        shape_wf(sh),
        abinds(db, env, sh, av),
        tuple_ok(db, env.inputs@, tup),
        full ==> full_tuple(db, env.inputs@, tup),
        sh.nulls || full,
        anull(sh, j, tup) || nx_spec(sh.exprs@[j], tup) is Some,
        0 <= j < sh.na,
    ensures
        agg_arg(db, env_row(db, env, tup), av[j]) == Ok::<Val, SqlError>(arow(sh, tup)[j]),
{
    assert(agg_bound(db, env, av[j], sh.exprs@[j], sh.tys@[j], sh.ops@[j], sh.anul@[j]));
    if anull(sh, j, tup) {
        assert(colnull(sh.exprs@[j], tup));
    } else if !full {
        assert(sh.ops@[j] == 0 || sh.anul@[j]);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_row_sem2<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, sh: Shape, ksrc: Seq<KSrc>,
    kv: Seq<Expr>, av: Seq<Agg>, q: int)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        shape_wf(sh),
        binds2(db, env, sh, ksrc, kv, av),
        0 <= q < rs.n,
        rgood(sh, idv(rs.ids@), q),
    ensures
        rtup(idv(rs.ids@), q) == src_tuple(rs, q),
        group_input(db, svals_view(env.ctx@) + src_rows(db, env.inputs@, rs)[q], kv, av)
            == Ok::<(Row, Row), SqlError>((krow2(db, sh, ksrc, src_tuple(rs, q)), arow(sh, src_tuple(rs, q)))),
        agg_args(db, svals_view(env.ctx@) + src_rows(db, env.inputs@, rs)[q], av) == Ok::<Row, SqlError>(arow(sh, src_tuple(rs, q))),
{
    hide(eval_expr);
    hide(agg_arg);
    let iv = idv(rs.ids@);
    let tup = src_tuple(rs, q);
    assert(rtup(iv, q) =~= tup) by {
        assert forall|k: int| 0 <= k < tup.len() implies rtup(iv, q)[k] == tup[k] by {
            assert(iv[k] == rs.ids@[k]@);
        }
    }
    assert(tuple_ok(db, env.inputs@, tup));
    let full = rfull(iv, q);
    if full {
        assert(full_tuple(db, env.inputs@, tup)) by {
            assert forall|k: int| 0 <= k < env.inputs@.len() implies #[trigger] tup[k] < input_len(db, &env.inputs@[k]) by {
                assert(iv[k][q] != NULL_ID);
                assert(iv[k] == rs.ids@[k]@);
            }
        }
    }
    lemma_env_row_src(db, env, rs, q);
    let row = svals_view(env.ctx@) + src_rows(db, env.inputs@, rs)[q];
    assert(env_row(db, env, tup) == row);
    let kr = krow2(db, sh, ksrc, tup);
    let ar = arow(sh, tup);
    let er = expr_results(db, row, kv);
    lemma_expr_results_index(db, row, kv);
    assert forall|p: int| 0 <= p < er.len() implies #[trigger] er[p] == Ok::<Val, SqlError>(kr[p]) by {
        lemma_key_sem2(db, env, sh, ksrc, kv, av, tup, p);
    }
    lemma_collect_all(er, kr);
    let gr = agg_arg_results(db, row, av);
    lemma_agg_arg_results_index(db, row, av);
    assert forall|j: int| 0 <= j < gr.len() implies #[trigger] gr[j] == Ok::<Val, SqlError>(ar[j]) by {
        assert(anull(sh, j, rtup(iv, q)) || nx_spec(sh.exprs@[j], rtup(iv, q)) is Some);
        lemma_arg_sem2(db, env, sh, av, tup, full, j);
    }
    lemma_collect_all(gr, ar);
}

// =========================================================================================== sets of dense groups

pub open spec fn ins(sh: Shape, ids: Seq<Seq<u32>>, sel: spec_fn(int) -> bool, r: int) -> bool {
    gidx(sh, rtup(ids, r)) is Some && sel(gidx(sh, rtup(ids, r))->Some_0)
}

pub open spec fn insv(sh: Shape, ids: Seq<Seq<u32>>, sel: spec_fn(int) -> bool, j: int, r: int) -> bool {
    ins(sh, ids, sel, r) && !anull(sh, j, rtup(ids, r))
}

pub open spec fn scount(sh: Shape, ids: Seq<Seq<u32>>, sel: spec_fn(int) -> bool, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi <= lo { 0 } else {
        scount(sh, ids, sel, lo, hi - 1) + if ins(sh, ids, sel, hi - 1) { 1int } else { 0int }
    }
}

pub open spec fn snn(sh: Shape, ids: Seq<Seq<u32>>, sel: spec_fn(int) -> bool, j: int, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi <= lo { 0 } else {
        snn(sh, ids, sel, j, lo, hi - 1) + if insv(sh, ids, sel, j, hi - 1) { 1int } else { 0int }
    }
}

pub open spec fn sacc(sh: Shape, ids: Seq<Seq<u32>>, sel: spec_fn(int) -> bool, j: int, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi <= lo { 0 } else {
        let prev = sacc(sh, ids, sel, j, lo, hi - 1);
        if insv(sh, ids, sel, j, hi - 1) {
            astep(sh.ops@[j], snn(sh, ids, sel, j, lo, hi - 1) == 0, prev, rval(sh, ids, j, hi - 1))
        } else { prev }
    }
}

pub proof fn lemma_scount_nonneg(sh: Shape, ids: Seq<Seq<u32>>, sel: spec_fn(int) -> bool, lo: int, hi: int)
    ensures 0 <= scount(sh, ids, sel, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_scount_nonneg(sh, ids, sel, lo, hi - 1);
    }
}

pub proof fn lemma_snn_bounds(sh: Shape, ids: Seq<Seq<u32>>, sel: spec_fn(int) -> bool, j: int, lo: int, hi: int)
    ensures 0 <= snn(sh, ids, sel, j, lo, hi) <= scount(sh, ids, sel, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_snn_bounds(sh, ids, sel, j, lo, hi - 1);
    }
}

pub proof fn lemma_snn_full(sh: Shape, ids: Seq<Seq<u32>>, sel: spec_fn(int) -> bool, j: int, lo: int, hi: int)
    requires !sh.anul@[j],
    ensures snn(sh, ids, sel, j, lo, hi) == scount(sh, ids, sel, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_snn_full(sh, ids, sel, j, lo, hi - 1);
    }
}

pub proof fn lemma_s_single(sh: Shape, ids: Seq<Seq<u32>>, sel: spec_fn(int) -> bool, i0: int, j: int, lo: int, hi: int)
    requires forall|i: int| #[trigger] sel(i) == (i == i0),
    ensures
        scount(sh, ids, sel, lo, hi) == gcount(sh, ids, i0, lo, hi),
        snn(sh, ids, sel, j, lo, hi) == gnn(sh, ids, j, i0, lo, hi),
        sacc(sh, ids, sel, j, lo, hi) == gacc(sh, ids, j, i0, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_s_single(sh, ids, sel, i0, j, lo, hi - 1);
        let g = gidx(sh, rtup(ids, hi - 1));
        if g is Some {
            assert(sel(g->Some_0) == (g->Some_0 == i0));
        }
        assert(ins(sh, ids, sel, hi - 1) == ing(sh, ids, i0, hi - 1));
    }
}

pub proof fn lemma_s_ext(sh: Shape, ids: Seq<Seq<u32>>, s1: spec_fn(int) -> bool, s2: spec_fn(int) -> bool, j: int, lo: int, hi: int)
    requires forall|i: int| #[trigger] s1(i) == s2(i),
    ensures
        scount(sh, ids, s1, lo, hi) == scount(sh, ids, s2, lo, hi),
        snn(sh, ids, s1, j, lo, hi) == snn(sh, ids, s2, j, lo, hi),
        sacc(sh, ids, s1, j, lo, hi) == sacc(sh, ids, s2, j, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_s_ext(sh, ids, s1, s2, j, lo, hi - 1);
        let g = gidx(sh, rtup(ids, hi - 1));
        if g is Some {
            assert(s1(g->Some_0) == s2(g->Some_0));
        }
        assert(ins(sh, ids, s1, hi - 1) == ins(sh, ids, s2, hi - 1));
    }
}

proof fn lemma_amerge_left(op: u8, n0: int, a0: int, g0: int, ga: int, x: int)
    requires n0 >= 0, g0 >= 0,
    ensures astep(op, n0 + g0 == 0, amerge(op, n0, a0, g0, ga), x) == amerge(op, n0 + 1, astep(op, n0 == 0, a0, x), g0, ga),
{
}

proof fn lemma_amerge_right(op: u8, n0: int, a0: int, g0: int, ga: int, x: int)
    requires n0 >= 0, g0 >= 0,
    ensures astep(op, n0 + g0 == 0, amerge(op, n0, a0, g0, ga), x) == amerge(op, n0, a0, g0 + 1, astep(op, g0 == 0, ga, x)),
{
}

pub proof fn lemma_s_union(sh: Shape, ids: Seq<Seq<u32>>, s0: spec_fn(int) -> bool, s1: spec_fn(int) -> bool, i0: int, j: int,
    lo: int, hi: int)
    requires
        forall|i: int| #[trigger] s1(i) == (s0(i) || i == i0),
        !s0(i0),
    ensures
        scount(sh, ids, s1, lo, hi) == scount(sh, ids, s0, lo, hi) + gcount(sh, ids, i0, lo, hi),
        snn(sh, ids, s1, j, lo, hi) == snn(sh, ids, s0, j, lo, hi) + gnn(sh, ids, j, i0, lo, hi),
        sacc(sh, ids, s1, j, lo, hi) == amerge(sh.ops@[j], snn(sh, ids, s0, j, lo, hi), sacc(sh, ids, s0, j, lo, hi),
            gnn(sh, ids, j, i0, lo, hi), gacc(sh, ids, j, i0, lo, hi)),
    decreases hi - lo,
{
    if hi > lo {
        let r = hi - 1;
        lemma_s_union(sh, ids, s0, s1, i0, j, lo, r);
        lemma_snn_bounds(sh, ids, s0, j, lo, r);
        lemma_gnn_bounds(sh, ids, j, i0, lo, r);
        let g = gidx(sh, rtup(ids, r));
        if g is Some {
            let i = g->Some_0;
            assert(s1(i) == (s0(i) || i == i0));
            if i == i0 {
                assert(!s0(i));
            }
        }
        let n0 = snn(sh, ids, s0, j, lo, r);
        let a0 = sacc(sh, ids, s0, j, lo, r);
        let g0 = gnn(sh, ids, j, i0, lo, r);
        let ga = gacc(sh, ids, j, i0, lo, r);
        let x = rval(sh, ids, j, r);
        lemma_amerge_left(sh.ops@[j], n0, a0, g0, ga, x);
        lemma_amerge_right(sh.ops@[j], n0, a0, g0, ga, x);
    }
}

/// The accumulators of the dense groups `sel` over rows `0 .. r` are those of their members' arguments (`k`: a key
/// not distinct from exactly the rows of those groups).
pub proof fn lemma_cellv_prefix_s(sh: Shape, ids: Seq<Seq<u32>>, sel: spec_fn(int) -> bool, j: int, a: Agg, ks: Seq<Row>,
    args: Seq<Row>, k: Row, r: int)
    requires
        shape_wf(sh),
        0 <= j < sh.na,
        agg_shape(a, sh.tys@[j], sh.ops@[j]),
        ks.len() == args.len(),
        0 <= r <= ks.len(),
        forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], k) == ins(sh, ids, sel, q),
        forall|q: int| 0 <= q < ks.len() ==> (#[trigger] args[q])[j] == argv(sh, j, rtup(ids, q)),
    ensures
        cellv(a, sh.tys@[j], scount(sh, ids, sel, 0, r), snn(sh, ids, sel, j, 0, r), sacc(sh, ids, sel, j, 0, r),
            column(group_members(ks.take(r), args.take(r), k), j)),
    decreases r,
{
    if r == 0 {
        assert(ks.take(0).len() == 0);
        assert(column(group_members(ks.take(0), args.take(0), k), j) =~= Seq::<Val>::empty());
        lemma_cellv_empty(a, sh.tys@[j], sh.ops@[j]);
    } else {
        lemma_cellv_prefix_s(sh, ids, sel, j, a, ks, args, k, r - 1);
        lemma_members_step(ks, args, r - 1, k);
        lemma_scount_nonneg(sh, ids, sel, 0, r - 1);
        let m0 = group_members(ks.take(r - 1), args.take(r - 1), k);
        if row_not_distinct(ks[r - 1], k) {
            lemma_column_push(m0, args[r - 1], j);
            assert(ins(sh, ids, sel, r - 1));
            if anull(sh, j, rtup(ids, r - 1)) {
                assert(sh.ops@[j] != 0);
                lemma_cellv_null(a, sh.tys@[j], sh.ops@[j], scount(sh, ids, sel, 0, r - 1), snn(sh, ids, sel, j, 0, r - 1),
                    sacc(sh, ids, sel, j, 0, r - 1), column(m0, j));
            } else {
                lemma_cellv_step(a, sh.tys@[j], sh.ops@[j], scount(sh, ids, sel, 0, r - 1), snn(sh, ids, sel, j, 0, r - 1),
                    sacc(sh, ids, sel, j, 0, r - 1), column(m0, j), rval(sh, ids, j, r - 1));
            }
        } else {
            assert(!ins(sh, ids, sel, r - 1));
        }
    }
}

/// Entry `t` of merged arrays holds the dense groups `sel` over rows `0 .. n`.
pub open spec fn scells(sh: Shape, ids: Seq<Seq<u32>>, n: int, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, t: int,
    sel: spec_fn(int) -> bool) -> bool {
    &&& cnt[t] as int == scount(sh, ids, sel, 0, n)
    &&& forall|j: int| 0 <= j < sh.na ==> #[trigger] acc[cix(t, j, sh.na as int)] as int == sacc(sh, ids, sel, j, 0, n)
    &&& sh.vc ==> forall|j: int| 0 <= j < sh.na ==> #[trigger] nn[cix(t, j, sh.na as int)] as int == snn(sh, ids, sel, j, 0, n)
}

proof fn lemma_scells_frame(sh: Shape, ids: Seq<Seq<u32>>, n: int, c0: Seq<i64>, a0: Seq<i128>, n0: Seq<i64>, c1: Seq<i64>,
    a1: Seq<i128>, n1: Seq<i64>, t: int, s0: spec_fn(int) -> bool, s1: spec_fn(int) -> bool)
    requires
        scells(sh, ids, n, c0, a0, n0, t, s0),
        c1[t] == c0[t],
        forall|j: int| 0 <= j < sh.na ==> #[trigger] a1[cix(t, j, sh.na as int)] == a0[cix(t, j, sh.na as int)],
        sh.vc ==> forall|j: int| 0 <= j < sh.na ==> #[trigger] n1[cix(t, j, sh.na as int)] == n0[cix(t, j, sh.na as int)],
        forall|i: int| #[trigger] s0(i) == s1(i),
    ensures scells(sh, ids, n, c1, a1, n1, t, s1),
{
    lemma_s_ext(sh, ids, s0, s1, 0, 0, n);
    assert forall|j: int| 0 <= j < sh.na implies #[trigger] a1[cix(t, j, sh.na as int)] as int == sacc(sh, ids, s1, j, 0, n) by {
        lemma_s_ext(sh, ids, s0, s1, j, 0, n);
        assert(a0[cix(t, j, sh.na as int)] as int == sacc(sh, ids, s0, j, 0, n));
    }
    if sh.vc {
        assert forall|j: int| 0 <= j < sh.na implies #[trigger] n1[cix(t, j, sh.na as int)] as int == snn(sh, ids, s1, j, 0, n) by {
            lemma_s_ext(sh, ids, s0, s1, j, 0, n);
            assert(n0[cix(t, j, sh.na as int)] as int == snn(sh, ids, s0, j, 0, n));
        }
    }
}

/// A new merged entry: the cells of entry `ts` of an exact list (group `i0`, the set `sel`), appended.
#[verifier::spinoff_prover]
fn push_entry(sh: &Shape, dc: &mut Vec<i64>, da: &mut Vec<i128>, dn: &mut Vec<i64>, sc: &Vec<i64>, sa: &Vec<i128>,
    sn: &Vec<i64>, ts: usize, Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(n): Ghost<int>, Ghost(sel): Ghost<spec_fn(int) -> bool>,
    Ghost(i0): Ghost<int>)
    requires
        shape_wf(*sh),
        old(da)@.len() == old(dc)@.len() * sh.na,
        old(dn)@.len() == nnlen(*sh, old(dc)@.len() as int),
        ts < sc@.len(),
        ts * sh.na + sh.na <= sa@.len(),
        sh.vc ==> ts * sh.na + sh.na <= sn@.len(),
        cells_at(*sh, ids, 0, n, sc@, sa@, sn@, ts as int, i0),
        forall|i: int| #[trigger] sel(i) == (i == i0),
    ensures
        final(dc)@.len() == old(dc)@.len() + 1,
        final(da)@.len() == final(dc)@.len() * sh.na,
        final(dn)@.len() == nnlen(*sh, final(dc)@.len() as int),
        forall|t: int| 0 <= t < old(dc)@.len() ==> #[trigger] final(dc)@[t] == old(dc)@[t],
        forall|x: int| 0 <= x < old(da)@.len() ==> #[trigger] final(da)@[x] == old(da)@[x],
        forall|x: int| 0 <= x < old(dn)@.len() ==> #[trigger] final(dn)@[x] == old(dn)@[x],
        scells(*sh, ids, n, final(dc)@, final(da)@, final(dn)@, old(dc)@.len() as int, sel),
{
    let ghost s = *sh;
    let ghost (c0, a0, n0) = (dc@, da@, dn@);
    let ghost nai = sh.na as int;
    let ghost gn = dc@.len() as int;
    let na = sh.na;
    let vc = sh.vc;
    let sl = sa.len();
    let sb = ts * na;
    dc.push(sc[ts]);
    let mut j: usize = 0;
    while j < na
        invariant
            s == *sh,
            na == s.na,
            nai == na as int,
            vc == s.vc,
            sl == sa@.len(),
            sb == ts * na,
            sb + na <= sl,
            vc ==> sb + na <= sn@.len(),
            a0.len() == gn * na,
            n0.len() == nnlen(s, gn),
            j <= na,
            da@.len() == a0.len() + j,
            dn@.len() == if vc { n0.len() + j } else { n0.len() as int },
            forall|x: int| 0 <= x < a0.len() ==> #[trigger] da@[x] == a0[x],
            forall|x: int| 0 <= x < n0.len() ==> #[trigger] dn@[x] == n0[x],
            forall|q: int| 0 <= q < j ==> #[trigger] da@[a0.len() + q] == sa@[sb + q],
            vc ==> forall|q: int| 0 <= q < j ==> #[trigger] dn@[n0.len() + q] == sn@[sb + q],
        decreases na - j,
    {
        da.push(sa[sb + j]);
        if vc {
            dn.push(sn[sb + j]);
        }
        j = j + 1;
    }
    proof {
        lemma_grid_succ(gn, nai);
        lemma_s_single(s, ids, sel, i0, 0, 0, n);
        assert forall|j2: int| 0 <= j2 < s.na implies #[trigger] da@[cix(gn, j2, nai)] as int == sacc(s, ids, sel, j2, 0, n) by {
            lemma_s_single(s, ids, sel, i0, j2, 0, n);
            assert(cix(gn, j2, nai) == a0.len() + j2);
            assert(cix(ts as int, j2, nai) == sb + j2);
        }
        if vc {
            assert(n0.len() == gn * nai);
            assert forall|j2: int| 0 <= j2 < s.na implies #[trigger] dn@[cix(gn, j2, nai)] as int == snn(s, ids, sel, j2, 0, n) by {
                lemma_s_single(s, ids, sel, i0, j2, 0, n);
                assert(cix(gn, j2, nai) == n0.len() + j2);
                assert(cix(ts as int, j2, nai) == sb + j2);
            }
        }
    }
}

/// Merged entry `td` (the set `s0`) and entry `ts` of an exact list (group `i0`) merged into the set `s1`
/// (`false`: an overflow).
#[verifier::spinoff_prover]
fn merge_sel(sh: &Shape, dc: &mut Vec<i64>, da: &mut Vec<i128>, dn: &mut Vec<i64>, td: usize, sc: &Vec<i64>,
    sa: &Vec<i128>, sn: &Vec<i64>, ts: usize, Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(n): Ghost<int>,
    Ghost(s0): Ghost<spec_fn(int) -> bool>, Ghost(s1): Ghost<spec_fn(int) -> bool>, Ghost(i0): Ghost<int>) -> (ok: bool)
    requires
        shape_wf(*sh),
        td < old(dc)@.len(),
        td * sh.na + sh.na <= old(da)@.len(),
        sh.vc ==> td * sh.na + sh.na <= old(dn)@.len(),
        ts < sc@.len(),
        ts * sh.na + sh.na <= sa@.len(),
        sh.vc ==> ts * sh.na + sh.na <= sn@.len(),
        scells(*sh, ids, n, old(dc)@, old(da)@, old(dn)@, td as int, s0),
        cells_at(*sh, ids, 0, n, sc@, sa@, sn@, ts as int, i0),
        forall|i: int| #[trigger] s1(i) == (s0(i) || i == i0),
        !s0(i0),
    ensures
        final(dc)@.len() == old(dc)@.len(),
        final(da)@.len() == old(da)@.len(),
        final(dn)@.len() == old(dn)@.len(),
        ok ==> scells(*sh, ids, n, final(dc)@, final(da)@, final(dn)@, td as int, s1),
        forall|t: int| 0 <= t < old(dc)@.len() && t != td ==> #[trigger] final(dc)@[t] == old(dc)@[t],
        forall|x: int| 0 <= x < old(da)@.len() && !(td * sh.na <= x < td * sh.na + sh.na) ==> #[trigger] final(da)@[x] == old(da)@[x],
        forall|x: int| 0 <= x < old(dn)@.len() && !(td * sh.na <= x < td * sh.na + sh.na) ==> #[trigger] final(dn)@[x] == old(dn)@[x],
{
    let ghost s = *sh;
    let ghost (c0, a0, n0) = (dc@, da@, dn@);
    let ghost nai = sh.na as int;
    let na = sh.na;
    let vc = sh.vc;
    let dl = da.len();
    let sl = sa.len();
    let db = td * na;
    let sb = ts * na;
    let mut j: usize = 0;
    while j < na
        invariant
            c0 == old(dc)@,
            a0 == old(da)@,
            n0 == old(dn)@,
            dl == a0.len(),
            sl == sa@.len(),
            s == *sh,
            shape_wf(s),
            na == s.na,
            nai == na as int,
            vc == s.vc,
            db == td * na,
            sb == ts * na,
            db + na <= a0.len(),
            vc ==> db + na <= n0.len(),
            sb + na <= sa@.len(),
            vc ==> sb + na <= sn@.len(),
            ts < sc@.len(),
            td < c0.len(),
            dc@ == c0,
            da@.len() == a0.len(),
            dn@.len() == n0.len(),
            scells(s, ids, n, c0, a0, n0, td as int, s0),
            cells_at(s, ids, 0, n, sc@, sa@, sn@, ts as int, i0),
            forall|i: int| #[trigger] s1(i) == (s0(i) || i == i0),
            !s0(i0),
            j <= na,
            forall|q: int| 0 <= q < j ==> #[trigger] da@[db + q] as int == sacc(s, ids, s1, q, 0, n),
            vc ==> forall|q: int| 0 <= q < j ==> #[trigger] dn@[db + q] as int == snn(s, ids, s1, q, 0, n),
            forall|x: int| 0 <= x < a0.len() && !(db <= x < db + j) ==> #[trigger] da@[x] == a0[x],
            forall|x: int| 0 <= x < n0.len() && !(db <= x < db + j) ==> #[trigger] dn@[x] == n0[x],
        decreases na - j,
    {
        let dx = db + j;
        let sx = sb + j;
        proof {
            assert(cix(td as int, j as int, nai) == dx);
            assert(cix(ts as int, j as int, nai) == sx);
            lemma_s_union(s, ids, s0, s1, i0, j as int, 0, n);
            assert(da@[dx as int] == a0[dx as int]);
            if vc {
                assert(dn@[dx as int] == n0[dx as int]);
            } else {
                assert(!s.anul@[j as int]);
                lemma_snn_full(s, ids, s0, j as int, 0, n);
                lemma_gnn_full(s, ids, j as int, i0, 0, n);
                lemma_snn_full(s, ids, s1, j as int, 0, n);
            }
        }
        let dv: i64 = if vc { dn[dx] } else { dc[td] };
        let sv: i64 = if vc { sn[sx] } else { sc[ts] };
        let dacc = da[dx];
        let sacc_v = sa[sx];
        let y = match amerge_exec(sh.ops[j], dv, dacc, sv, sacc_v) {
            Some(y) => y,
            None => {
                return false;
            },
        };
        da[dx] = y;
        if vc {
            proof {
                lemma_snn_bounds(s, ids, s0, j as int, 0, n);
                lemma_gnn_bounds(s, ids, j as int, i0, 0, n);
            }
            if dv > i64::MAX - sv {
                return false;
            }
            dn[dx] = dv + sv;
        }
        j = j + 1;
    }
    proof {
        lemma_s_union(s, ids, s0, s1, i0, 0, 0, n);
        lemma_scount_nonneg(s, ids, s0, 0, n);
        lemma_gcount_nonneg(s, ids, i0, 0, n);
    }
    let x1 = dc[td];
    let x2 = sc[ts];
    if x1 > i64::MAX - x2 {
        return false;
    }
    dc[td] = x1 + x2;
    proof {
        lemma_cix(td as int + 1, nai);
        assert forall|q: int| 0 <= q < s.na implies #[trigger] da@[cix(td as int, q, nai)] as int == sacc(s, ids, s1, q, 0, n) by {
            assert(cix(td as int, q, nai) == db + q);
        }
        if vc {
            assert forall|q: int| 0 <= q < s.na implies #[trigger] dn@[cix(td as int, q, nai)] as int == snn(s, ids, s1, q, 0, n) by {
                assert(cix(td as int, q, nai) == db + q);
            }
        }
    }
    true
}

// =========================================================================================== merging dense groups by key values

/// The dense groups among the first `o` entries of `pos` whose key row is `key`.
pub open spec fn selk(db: Database, sh: Shape, ksrc: Seq<KSrc>, pos: Seq<usize>, o: int, key: Row) -> spec_fn(int) -> bool {
    |i: int| listed(pos, o, i) && kdec2(db, sh, ksrc, i) == key
}

/// The merge of the first `o` entries of an exact list: one merged entry per distinct key row `keys[g]` (the key row
/// of entry `wit[g]`), holding the dense groups of the first `o` entries with that key row.
pub open spec fn mstate(db: Database, sh: Shape, ksrc: Seq<KSrc>, ids: Seq<Seq<u32>>, n: int, pos: Seq<usize>, o: int,
    keys: Seq<Row>, wit: Seq<int>, mc: Seq<i64>, ma: Seq<i128>, mn: Seq<i64>) -> bool {
    &&& mc.len() == keys.len()
    &&& ma.len() == keys.len() * sh.na
    &&& mn.len() == nnlen(sh, keys.len() as int)
    &&& wit.len() == keys.len()
    &&& keys.len() <= o
    &&& forall|g: int| 0 <= g < keys.len() ==> 0 <= #[trigger] wit[g] < o && keys[g] == kdec2(db, sh, ksrc, pos[wit[g]] as int)
    &&& forall|o2: int| 0 <= o2 < o ==> keys.contains(#[trigger] kdec2(db, sh, ksrc, pos[o2] as int))
    &&& forall|g: int| 0 <= g < keys.len() ==> #[trigger] scells(sh, ids, n, mc, ma, mn, g, selk(db, sh, ksrc, pos, o, keys[g]))
}

pub proof fn lemma_ks_distinct<'a>(s: &KeySet<'a>)
    requires ks_wf(s),
    ensures
        ks_keys(s).len() == s.len,
        forall|g1: int, g2: int| 0 <= g1 < s.len && 0 <= g2 < s.len && g1 != g2 ==> ks_keys(s)[g1] != ks_keys(s)[g2],
        forall|g: int| 0 <= g < s.len ==> (#[trigger] ks_keys(s)[g]).len() == s.width,
{
    reveal(ks_wf);
    assert forall|g1: int, g2: int| 0 <= g1 < s.len && 0 <= g2 < s.len && g1 != g2 implies ks_keys(s)[g1] != ks_keys(s)[g2] by {
        assert(ks_keys(s)[g1] == ks_key(s, g1));
        assert(ks_keys(s)[g2] == ks_key(s, g2));
    }
}

proof fn lemma_listed_step(pos: Seq<usize>, o: int, i: int)
    requires 0 <= o < pos.len(),
    ensures listed(pos, o + 1, i) == (listed(pos, o, i) || pos[o] as int == i),
{
    if listed(pos, o + 1, i) && !(pos[o] as int == i) {
        let o2 = choose|o2: int| 0 <= o2 < o + 1 && #[trigger] pos[o2] as int == i;
        assert(o2 < o);
    }
    if pos[o] as int == i {
        assert(0 <= o < o + 1 && pos[o] as int == i);
    }
    if listed(pos, o, i) {
        let o2 = choose|o2: int| 0 <= o2 < o && #[trigger] pos[o2] as int == i;
        assert(0 <= o2 < o + 1);
    }
}

proof fn lemma_selk_step(db: Database, sh: Shape, ksrc: Seq<KSrc>, pos: Seq<usize>, o: int, key: Row)
    requires 0 <= o < pos.len(),
    ensures
        forall|i: int| #[trigger] selk(db, sh, ksrc, pos, o + 1, key)(i) == (selk(db, sh, ksrc, pos, o, key)(i)
            || (i == pos[o] as int && kdec2(db, sh, ksrc, pos[o] as int) == key)),
{
    assert forall|i: int| #[trigger] selk(db, sh, ksrc, pos, o + 1, key)(i) == (selk(db, sh, ksrc, pos, o, key)(i)
        || (i == pos[o] as int && kdec2(db, sh, ksrc, pos[o] as int) == key)) by {
        lemma_listed_step(pos, o, i);
    }
}

proof fn lemma_selk_none(db: Database, sh: Shape, ksrc: Seq<KSrc>, pos: Seq<usize>, o: int, keys: Seq<Row>, key: Row)
    requires
        o <= pos.len(),
        forall|o2: int| 0 <= o2 < o ==> keys.contains(#[trigger] kdec2(db, sh, ksrc, pos[o2] as int)),
        !keys.contains(key),
    ensures forall|i: int| !#[trigger] selk(db, sh, ksrc, pos, o, key)(i),
{
    assert forall|i: int| !#[trigger] selk(db, sh, ksrc, pos, o, key)(i) by {
        if listed(pos, o, i) && kdec2(db, sh, ksrc, i) == key {
            let o2 = choose|o2: int| 0 <= o2 < o && #[trigger] pos[o2] as int == i;
            assert(keys.contains(kdec2(db, sh, ksrc, pos[o2] as int)));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_mstate_fresh(db: Database, sh: Shape, ksrc: Seq<KSrc>, ids: Seq<Seq<u32>>, n: int, pos: Seq<usize>, o: int,
    keys: Seq<Row>, wit: Seq<int>, c0: Seq<i64>, a0: Seq<i128>, n0: Seq<i64>, c1: Seq<i64>, a1: Seq<i128>, n1: Seq<i64>, key: Row)
    requires
        0 <= o < pos.len(),
        mstate(db, sh, ksrc, ids, n, pos, o, keys, wit, c0, a0, n0),
        key == kdec2(db, sh, ksrc, pos[o] as int),
        !keys.contains(key),
        c1.len() == c0.len() + 1,
        a1.len() == c1.len() * sh.na,
        n1.len() == nnlen(sh, c1.len() as int),
        forall|t: int| 0 <= t < c0.len() ==> #[trigger] c1[t] == c0[t],
        forall|x: int| 0 <= x < a0.len() ==> #[trigger] a1[x] == a0[x],
        forall|x: int| 0 <= x < n0.len() ==> #[trigger] n1[x] == n0[x],
        scells(sh, ids, n, c1, a1, n1, c0.len() as int, selk(db, sh, ksrc, pos, o + 1, key)),
    ensures
        mstate(db, sh, ksrc, ids, n, pos, o + 1, keys.push(key), wit.push(o), c1, a1, n1),
{
    let k1 = keys.push(key);
    let w1 = wit.push(o);
    let gn = keys.len() as int;
    let nai = sh.na as int;
    lemma_cix(gn, nai);
    assert forall|g: int| 0 <= g < k1.len() implies 0 <= #[trigger] w1[g] < o + 1 && k1[g] == kdec2(db, sh, ksrc, pos[w1[g]] as int) by {
        if g < gn {
            assert(w1[g] == wit[g] && k1[g] == keys[g]);
        }
    }
    assert forall|o2: int| 0 <= o2 < o + 1 implies k1.contains(#[trigger] kdec2(db, sh, ksrc, pos[o2] as int)) by {
        if o2 < o {
            assert(keys.contains(kdec2(db, sh, ksrc, pos[o2] as int)));
            let g = choose|g: int| 0 <= g < keys.len() && keys[g] == kdec2(db, sh, ksrc, pos[o2] as int);
            assert(k1[g] == keys[g]);
        } else {
            assert(k1[gn] == key);
        }
    }
    lemma_selk_step(db, sh, ksrc, pos, o, key);
    assert forall|g: int| 0 <= g < k1.len() implies #[trigger] scells(sh, ids, n, c1, a1, n1, g, selk(db, sh, ksrc, pos, o + 1, k1[g])) by {
        if g < gn {
            assert(k1[g] == keys[g]);
            assert(keys[g] != key);
            lemma_selk_step(db, sh, ksrc, pos, o, keys[g]);
            assert(scells(sh, ids, n, c0, a0, n0, g, selk(db, sh, ksrc, pos, o, keys[g])));
            assert forall|j: int| 0 <= j < sh.na implies #[trigger] a1[cix(g, j, nai)] == a0[cix(g, j, nai)] by {}
            if sh.vc {
                assert forall|j: int| 0 <= j < sh.na implies #[trigger] n1[cix(g, j, nai)] == n0[cix(g, j, nai)] by {}
            }
            lemma_scells_frame(sh, ids, n, c0, a0, n0, c1, a1, n1, g, selk(db, sh, ksrc, pos, o, keys[g]),
                selk(db, sh, ksrc, pos, o + 1, k1[g]));
        } else {
            assert(k1[g] == key);
        }
    }
}

proof fn lemma_cix_outside(g: int, td: int, j: int, na: int)
    requires 0 <= g, 0 <= td, g != td, 0 <= j < na,
    ensures !(td * na <= cix(g, j, na) < td * na + na),
{
    if td * na <= cix(g, j, na) < td * na + na {
        lemma_grid_inj(g, j, td, cix(g, j, na) - td * na, na);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_mstate_found(db: Database, sh: Shape, ksrc: Seq<KSrc>, ids: Seq<Seq<u32>>, n: int, pos: Seq<usize>, o: int,
    keys: Seq<Row>, wit: Seq<int>, c0: Seq<i64>, a0: Seq<i128>, n0: Seq<i64>, c1: Seq<i64>, a1: Seq<i128>, n1: Seq<i64>, td: int)
    requires
        0 <= o < pos.len(),
        mstate(db, sh, ksrc, ids, n, pos, o, keys, wit, c0, a0, n0),
        0 <= td < keys.len(),
        keys[td] == kdec2(db, sh, ksrc, pos[o] as int),
        forall|g1: int, g2: int| 0 <= g1 < keys.len() && 0 <= g2 < keys.len() && g1 != g2 ==> keys[g1] != keys[g2],
        c1.len() == c0.len(),
        a1.len() == a0.len(),
        n1.len() == n0.len(),
        forall|t: int| 0 <= t < c0.len() && t != td ==> #[trigger] c1[t] == c0[t],
        forall|x: int| 0 <= x < a0.len() && !(td * sh.na <= x < td * sh.na + sh.na) ==> #[trigger] a1[x] == a0[x],
        forall|x: int| 0 <= x < n0.len() && !(td * sh.na <= x < td * sh.na + sh.na) ==> #[trigger] n1[x] == n0[x],
        scells(sh, ids, n, c1, a1, n1, td, selk(db, sh, ksrc, pos, o + 1, keys[td])),
    ensures
        mstate(db, sh, ksrc, ids, n, pos, o + 1, keys, wit, c1, a1, n1),
{
    let gn = keys.len() as int;
    let nai = sh.na as int;
    lemma_cix(gn, nai);
    assert forall|o2: int| 0 <= o2 < o + 1 implies keys.contains(#[trigger] kdec2(db, sh, ksrc, pos[o2] as int)) by {
        if o2 == o {
            assert(keys[td] == kdec2(db, sh, ksrc, pos[o2] as int));
        }
    }
    assert forall|g: int| 0 <= g < keys.len() implies #[trigger] scells(sh, ids, n, c1, a1, n1, g, selk(db, sh, ksrc, pos, o + 1, keys[g])) by {
        if g != td {
            assert(keys[g] != keys[td]);
            lemma_selk_step(db, sh, ksrc, pos, o, keys[g]);
            assert(scells(sh, ids, n, c0, a0, n0, g, selk(db, sh, ksrc, pos, o, keys[g])));
            assert forall|j: int| 0 <= j < sh.na implies #[trigger] a1[cix(g, j, nai)] == a0[cix(g, j, nai)] by {
                lemma_cix_outside(g, td, j, nai);
            }
            if sh.vc {
                assert forall|j: int| 0 <= j < sh.na implies #[trigger] n1[cix(g, j, nai)] == n0[cix(g, j, nai)] by {
                    lemma_cix_outside(g, td, j, nai);
                }
            }
            lemma_scells_frame(sh, ids, n, c0, a0, n0, c1, a1, n1, g, selk(db, sh, ksrc, pos, o, keys[g]),
                selk(db, sh, ksrc, pos, o + 1, keys[g]));
        }
    }
}

pub fn null_keys<'a>(nk: usize) -> (r: Vec<SVal<'a>>)
    ensures r@.len() == nk,
{
    let mut r: Vec<SVal<'a>> = Vec::with_capacity(nk);
    let mut p: usize = 0;
    while p < nk
        invariant p <= nk, r@.len() == p,
        decreases nk - p,
    {
        r.push(SVal::Null);
        p = p + 1;
    }
    r
}

pub fn key_row<'a, 'b>(env: &Env<'a, 'b>, sh: &Shape, ksrc: &Vec<KSrc>, i: usize, kr: &mut Vec<SVal<'a>>, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>)
    requires
        env_ok(env, db),
        shape_wf(*sh),
        binds2(db, env, *sh, ksrc@, kv, av),
        i < sh.ng,
        old(kr)@.len() == ksrc@.len(),
    ensures
        final(kr)@.len() == ksrc@.len(),
        svals_ok(final(kr)@),
        svals_view(final(kr)@) == kdec2(db, *sh, ksrc@, i as int),
{
    let ghost s = *sh;
    let nk = ksrc.len();
    let nd = sh.keys.len();
    let ghost ds = dec(i as int, rads(s), nd as int);
    proof {
        assert(rads(s) == s.radix@.map_values(|x: usize| x as int));
    }
    let mut p: usize = 0;
    while p < nk
        invariant
            s == *sh,
            env_ok(env, db),
            shape_wf(s),
            binds2(db, env, s, ksrc@, kv, av),
            nk == ksrc@.len(),
            nd == s.keys@.len(),
            i < s.ng,
            ds == dec(i as int, rads(s), nd as int),
            rads(s) == s.radix@.map_values(|x: usize| x as int),
            p <= nk,
            kr@.len() == nk,
            forall|q: int| 0 <= q < p ==> (#[trigger] kr@[q])@ == kdec2(db, s, ksrc@, i as int)[q] && sval_ok(kr@[q]),
        decreases nk - p,
    {
        let ks = ksrc[p];
        let x = ks.dix;
        proof {
            assert(kv.len() == nk);
            assert(kb_of(db, env, kv, s.keys@, s.knul@, s.radix@, ksrc@, p as int));
        }
        let d = dec_digit(&sh.radix, i, x, Ghost(nd as int));
        let r = sh.radix[x];
        let ghost vr = vrad_of(s.knul@[x as int], r as int);
        let v: SVal<'a> = if sh.knul[x] && d == r - 1 {
            SVal::Null
        } else {
            match ks.out {
                KOut::Val(ko) => keyval_exec(&ko, d, Ghost(vr)),
                KOut::Cell { t, c } => cell(env.tabs, t, c, d, Ghost(db)),
            }
        };
        let ghost k0 = kr@;
        kr[p] = v;
        proof {
            assert(v@ == kdec2(db, s, ksrc@, i as int)[p as int]);
            assert forall|q: int| 0 <= q < p + 1 implies (#[trigger] kr@[q])@ == kdec2(db, s, ksrc@, i as int)[q] && sval_ok(kr@[q]) by {
                if q < p {
                    assert(kr@[q] == k0[q]);
                }
            }
        }
        p = p + 1;
    }
    proof {
        assert(svals_view(kr@) =~= kdec2(db, s, ksrc@, i as int));
    }
}

/// The merge of the entries of an exact list with equal key rows.
#[verifier::spinoff_prover]
pub fn merge_groups<'a, 'b>(env: &Env<'a, 'b>, sh: &Shape, ksrc: &Vec<KSrc>, l: &CList, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>, Ghost(iv): Ghost<Seq<Seq<u32>>>,
    Ghost(n): Ghost<int>) -> (r: Option<(Vec<i64>, Vec<i128>, Vec<i64>, KeySet<'a>, Ghost<Seq<int>>)>)
    requires
        env_ok(env, db),
        shape_wf(*sh),
        binds2(db, env, *sh, ksrc@, kv, av),
        cl_ok(*sh, iv, 0, n, *l),
    ensures
        r matches Some((mc, ma, mn, set, wit)) ==> ks_wf(&set) && set.width == ksrc@.len() && set.len == mc@.len()
            && mstate(db, *sh, ksrc@, iv, n, l.pos@, l.pos@.len() as int, ks_keys(&set), wit@, mc@, ma@, mn@),
{
    let ghost s = *sh;
    let ghost pv = l.pos@;
    let ghost ksv0 = ksrc@;
    proof {
        lemma_exact_ent(s, iv, 0, n, l.pos@, l.cnt@, l.acc@, l.nn@);
    }
    let nk = ksrc.len();
    let m = l.pos.len();
    let mut set: KeySet<'a> = ks_new(nk);
    let mut mc: Vec<i64> = Vec::new();
    let mut ma: Vec<i128> = Vec::new();
    let mut mn: Vec<i64> = Vec::new();
    let ghost mut wit: Seq<int> = Seq::empty();
    let mut kr: Vec<SVal<'a>> = null_keys(nk);
    proof {
        lemma_ks_facts(&set);
        assert(ks_keys(&set) =~= Seq::<Row>::empty());
        assert(0 * s.na == 0) by (nonlinear_arith);
    }
    let mut o: usize = 0;
    while o < m
        invariant
            s == *sh,
            env_ok(env, db),
            shape_wf(s),
            binds2(db, env, s, ksrc@, kv, av),
            pv == l.pos@,
            m == pv.len(),
            ent_ok(s, iv, 0, n, l.pos@, l.cnt@, l.acc@, l.nn@),
            nk == ksrc@.len(),
            o <= m,
            ks_wf(&set),
            set.width == nk,
            set.len == mc@.len(),
            kr@.len() == nk,
            mstate(db, s, ksrc@, iv, n, pv, o as int, ks_keys(&set), wit, mc@, ma@, mn@),
        decreases m - o,
    {
        let i = l.pos[o];
        proof {
            assert((pv[o as int] as int) < s.ng && l.cnt@[o as int] > 0);
            assert(cells_at(s, iv, 0, n, l.cnt@, l.acc@, l.nn@, o as int, i as int));
            lemma_row_base(o as int, m as int, s.na as int);
            lemma_ks_distinct(&set);
            lemma_ks_facts(&set);
        }
        key_row(env, sh, ksrc, i, &mut kr, Ghost(db), Ghost(kv), Ghost(av));
        let h = tuple_hash_exec(&kr);
        let ghost keys0 = ks_keys(&set);
        let ghost key = kdec2(db, s, ksrc@, i as int);
        let ghost (c0, a0, n0) = (mc@, ma@, mn@);
        let (g, fresh) = match ks_find_or_insert(&mut set, &kr, h) {
            Some(x) => x,
            None => { return None; },
        };
        proof {
            lemma_selk_step(db, s, ksrc@, pv, o as int, key);
        }
        if fresh {
            proof {
                lemma_selk_none(db, s, ksrc@, pv, o as int, keys0, key);
                assert forall|i2: int| #[trigger] selk(db, s, ksrc@, pv, o + 1, key)(i2) == (i2 == i as int) by {
                    assert(!selk(db, s, ksrc@, pv, o as int, key)(i2));
                }
            }
            push_entry(sh, &mut mc, &mut ma, &mut mn, &l.cnt, &l.acc, &l.nn, o, Ghost(iv), Ghost(n),
                Ghost(selk(db, s, ksrc@, pv, o + 1, key)), Ghost(i as int));
            proof {
                lemma_mstate_fresh(db, s, ksrc@, iv, n, pv, o as int, keys0, wit, c0, a0, n0, mc@, ma@, mn@, key);
                wit = wit.push(o as int);
            }
        } else {
            proof {
                assert(keys0[g as int] == key);
                assert(scells(s, iv, n, c0, a0, n0, g as int, selk(db, s, ksrc@, pv, o as int, key)));
                lemma_row_base(g as int, keys0.len() as int, s.na as int);
                if !(selk(db, s, ksrc@, pv, o as int, key)(i as int)) {
                } else {
                    let o2 = choose|o2: int| 0 <= o2 < o && #[trigger] pv[o2] as int == i as int;
                    assert(pv[o2] < pv[o as int]);
                }
                assert forall|i2: int| #[trigger] selk(db, s, ksrc@, pv, o + 1, key)(i2)
                    == (selk(db, s, ksrc@, pv, o as int, key)(i2) || i2 == i as int) by {}
            }
            if !merge_sel(sh, &mut mc, &mut ma, &mut mn, g, &l.cnt, &l.acc, &l.nn, o, Ghost(iv), Ghost(n),
                Ghost(selk(db, s, ksrc@, pv, o as int, key)), Ghost(selk(db, s, ksrc@, pv, o + 1, key)), Ghost(i as int)) {
                return None;
            }
            proof {
                lemma_mstate_found(db, s, ksrc@, iv, n, pv, o as int, keys0, wit, c0, a0, n0, mc@, ma@, mn@, g as int);
            }
        }
        o = o + 1;
    }
    Some((mc, ma, mn, set, Ghost(wit)))
}

// =========================================================================================== the rows of a merged output

#[verifier::spinoff_prover]
pub proof fn lemma_merged_keys<'a, 'b>(db: Database, env: &Env<'a, 'b>, sh: Shape, ksrc: Seq<KSrc>, kv: Seq<Expr>, av: Seq<Agg>,
    iv: Seq<Seq<u32>>, ks: Seq<Row>, n: int, pos: Seq<usize>, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, keys: Seq<Row>,
    wit: Seq<int>, mc: Seq<i64>, ma: Seq<i128>, mn: Seq<i64>)
    requires
        shape_wf(sh),
        binds2(db, env, sh, ksrc, kv, av),
        cmp_exact(sh, iv, 0, n, pos, cnt, acc, nn),
        mstate(db, sh, ksrc, iv, n, pos, pos.len() as int, keys, wit, mc, ma, mn),
        forall|g1: int, g2: int| 0 <= g1 < keys.len() && 0 <= g2 < keys.len() && g1 != g2 ==> keys[g1] != keys[g2],
        ks.len() == n,
        forall|q: int| 0 <= q < n ==> #[trigger] ks[q] == krow2(db, sh, ksrc, rtup(iv, q)),
    ensures
        keys.no_duplicates(),
        forall|g: int| 0 <= g < keys.len() ==> ks.contains(#[trigger] keys[g]),
        forall|q: int| 0 <= q < n ==> keys.contains(#[trigger] ks[q]),
        rows_tagged(ks, n, ktags2(ksrc)),
        ktags2(ksrc).len() == kv.len(),
        forall|g: int| 0 <= g < keys.len() ==> (#[trigger] keys[g]).len() == kv.len(),
        forall|g: int, q: int| 0 <= g < keys.len() && 0 <= q < n ==>
            #[trigger] row_not_distinct(ks[q], keys[g]) == ins(sh, iv, selk(db, sh, ksrc, pos, pos.len() as int, keys[g]), q),
{
    let m = pos.len() as int;
    let tags = ktags2(ksrc);
    lemma_exact_ent(sh, iv, 0, n, pos, cnt, acc, nn);
    assert forall|q: int| 0 <= q < n implies alldig(sh, #[trigger] rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
    }
    assert forall|g: int| 0 <= g < keys.len() implies ks.contains(#[trigger] keys[g]) by {
        let o = wit[g];
        let i = pos[o] as int;
        assert(cells_at(sh, iv, 0, n, cnt, acc, nn, o, i));
        let q = lemma_gcount_witness(sh, iv, i, 0, n);
        lemma_krow2_kdec2(db, sh, ksrc, rtup(iv, q));
        assert(ks[q] == keys[g]);
    }
    assert forall|g: int| 0 <= g < keys.len() implies (#[trigger] keys[g]).len() == kv.len() by {
        assert(keys[g] == kdec2(db, sh, ksrc, pos[wit[g]] as int));
    }
    assert forall|q: int| 0 <= q < n implies keys.contains(#[trigger] ks[q]) by {
        let tup = rtup(iv, q);
        lemma_krow2_kdec2(db, sh, ksrc, tup);
        let i = gidx(sh, tup)->Some_0;
        lemma_gcount_pos(sh, iv, i, 0, n, q);
        assert(listed(pos, m, i));
        let o = choose|o: int| 0 <= o < m && #[trigger] pos[o] as int == i;
        assert(keys.contains(kdec2(db, sh, ksrc, pos[o] as int)));
    }
    assert forall|q: int, p: int| 0 <= q < n && 0 <= p < tags.len() implies has_tag(#[trigger] ks[q][p], tags[p]) by {
        let tup = rtup(iv, q);
        lemma_krow2_kdec2(db, sh, ksrc, tup);
        lemma_kdec2_tagged(db, env, sh, ksrc, kv, av, gidx(sh, tup)->Some_0);
    }
    assert forall|g: int, q: int| 0 <= g < keys.len() && 0 <= q < n implies
        #[trigger] row_not_distinct(ks[q], keys[g]) == ins(sh, iv, selk(db, sh, ksrc, pos, m, keys[g]), q) by {
        let tup = rtup(iv, q);
        lemma_krow2_kdec2(db, sh, ksrc, tup);
        let i = gidx(sh, tup)->Some_0;
        lemma_gcount_pos(sh, iv, i, 0, n, q);
        assert(listed(pos, m, i));
        let o = wit[g];
        assert(0 <= o < m);
        assert((pos[o] as int) < sh.ng);
        lemma_kdec2_tagged(db, env, sh, ksrc, kv, av, i);
        lemma_kdec2_tagged(db, env, sh, ksrc, kv, av, pos[o] as int);
        lemma_rows_nd(ks[q], keys[g], tags);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_merged_cells(db: Database, sh: Shape, ksrc: Seq<KSrc>, iv: Seq<Seq<u32>>, ks: Seq<Row>, args: Seq<Row>,
    n: int, pos: Seq<usize>, keys: Seq<Row>, wit: Seq<int>, mc: Seq<i64>, ma: Seq<i128>, mn: Seq<i64>, av: Seq<Agg>)
    requires
        shape_wf(sh),
        mstate(db, sh, ksrc, iv, n, pos, pos.len() as int, keys, wit, mc, ma, mn),
        ks.len() == n,
        args.len() == n,
        av.len() == sh.na,
        forall|q: int| 0 <= q < n ==> #[trigger] args[q] == arow(sh, rtup(iv, q)),
        forall|g: int, q: int| 0 <= g < keys.len() && 0 <= q < n ==>
            #[trigger] row_not_distinct(ks[q], keys[g]) == ins(sh, iv, selk(db, sh, ksrc, pos, pos.len() as int, keys[g]), q),
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(av[j], sh.tys@[j], sh.ops@[j]),
    ensures
        forall|g: int, j: int| 0 <= g < keys.len() && 0 <= j < sh.na ==> #[trigger] cellv(av[j], sh.tys@[j],
            mc[g] as int, vcount(sh, mc, mn, g, j), ma[cix(g, j, sh.na as int)] as int, gcol_of(ks, args, keys, n)(g, j)),
{
    let m = pos.len() as int;
    assert forall|g: int, j: int| 0 <= g < keys.len() && 0 <= j < sh.na implies #[trigger] cellv(av[j], sh.tys@[j],
        mc[g] as int, vcount(sh, mc, mn, g, j), ma[cix(g, j, sh.na as int)] as int, gcol_of(ks, args, keys, n)(g, j)) by {
        let sel = selk(db, sh, ksrc, pos, m, keys[g]);
        assert(scells(sh, iv, n, mc, ma, mn, g, sel));
        assert forall|q: int| 0 <= q < ks.len() implies #[trigger] row_not_distinct(ks[q], keys[g]) == ins(sh, iv, sel, q) by {
            assert(row_not_distinct(ks[q], keys[g]) == ins(sh, iv, selk(db, sh, ksrc, pos, m, keys[g]), q));
        }
        assert forall|q: int| 0 <= q < ks.len() implies (#[trigger] args[q])[j] == argv(sh, j, rtup(iv, q)) by {
            assert(args[q] == arow(sh, rtup(iv, q)));
        }
        lemma_cellv_prefix_s(sh, iv, sel, j, av[j], ks, args, keys[g], n);
        assert(ks.take(n) =~= ks);
        assert(args.take(n) =~= args);
        if !sh.vc {
            assert(!sh.anul@[j]);
            lemma_snn_full(sh, iv, sel, j, 0, n);
        }
    }
}

pub fn set_columns<'a>(set: &KeySet<'a>, nk: usize) -> (cols: Vec<Vec<SVal<'a>>>)
    requires ks_wf(set), set.width == nk,
    ensures
        cols@.len() == nk,
        forall|p: int| 0 <= p < nk ==> (#[trigger] cols@[p])@.len() == set.len,
        forall|p: int, g: int| 0 <= p < nk && 0 <= g < set.len ==>
            (#[trigger] cols@[p]@[g])@ == ks_keys(set)[g][p] && sval_ok(cols@[p]@[g]),
{
    let m = set.len;
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::new();
    let mut p: usize = 0;
    while p < nk
        invariant
            ks_wf(set),
            set.width == nk,
            m == set.len,
            p <= nk,
            cols@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] cols@[q])@.len() == m,
            forall|q: int, g: int| 0 <= q < p && 0 <= g < m ==> (#[trigger] cols@[q]@[g])@ == ks_keys(set)[g][q] && sval_ok(cols@[q]@[g]),
        decreases nk - p,
    {
        let mut col: Vec<SVal<'a>> = Vec::with_capacity(m);
        let mut g: usize = 0;
        while g < m
            invariant
                ks_wf(set),
                set.width == nk,
                m == set.len,
                p < nk,
                g <= m,
                col@.len() == g,
                forall|g2: int| 0 <= g2 < g ==> (#[trigger] col@[g2])@ == ks_keys(set)[g2][p as int] && sval_ok(col@[g2]),
            decreases m - g,
        {
            col.push(ks_val(set, g, p));
            g = g + 1;
        }
        let ghost before = cols@;
        cols.push(col);
        proof {
            assert forall|q: int, g2: int| 0 <= q < p + 1 && 0 <= g2 < m implies
                (#[trigger] cols@[q]@[g2])@ == ks_keys(set)[g2][q] && sval_ok(cols@[q]@[g2]) by {
                if q < p {
                    assert(cols@[q] == before[q]);
                }
            }
        }
        p = p + 1;
    }
    cols
}

// =========================================================================================== permuted tuple lists

pub open spec fn perm_n(pi: Seq<int>, n: int) -> bool {
    &&& pi.len() == n
    &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] pi[i] < n
    &&& forall|i: int, j: int| 0 <= i < n && 0 <= j < n && i != j ==> #[trigger] pi[i] != #[trigger] pi[j]
}

pub open spec fn perm_id(n: int) -> Seq<int> {
    Seq::new(n as nat, |i: int| i)
}

/// The rows of the tuple list in the order `pi`: row `q` is row `pi[q]` of the list.
pub open spec fn prows<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet, pi: Seq<int>) -> Seq<Row> {
    Seq::new(pi.len(), |q: int| src_rows(db, inputs, rs)[pi[q]])
}

pub proof fn lemma_perm_id_rows(iv: Seq<Seq<u32>>, n: int)
    requires ids_ok(iv, n), 0 <= n,
    ensures perm_n(perm_id(n), n), crate::agent::aggregation::dense::partition_local_grouping::piv(iv, perm_id(n)) == iv,
{
    let pi = perm_id(n);
    let pv = crate::agent::aggregation::dense::partition_local_grouping::piv(iv, pi);
    assert forall|k: int| 0 <= k < iv.len() implies #[trigger] pv[k] == iv[k] by {
        assert(pv[k] =~= iv[k]);
    }
    assert(pv =~= iv);
}

pub proof fn lemma_prows<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet, pi: Seq<int>, c: Row, input: Query)
    requires
        rowset_wf(db, inputs, rs),
        perm_n(pi, rs.n as int),
        bag_ok(db, c, input, src_rows(db, inputs, rs)),
    ensures
        bag_ok(db, c, input, prows(db, inputs, rs, pi)),
        ids_ok(crate::agent::aggregation::dense::partition_local_grouping::piv(idv(rs.ids@), pi), rs.n as int),
{
    let a = src_rows(db, inputs, rs);
    let b = prows(db, inputs, rs, pi);
    assert(crate::engine_link::bag::perm_of(pi, a, b));
    crate::engine_link::bag::lemma_perm_bag(pi, a, b);
    let pv = crate::agent::aggregation::dense::partition_local_grouping::piv(idv(rs.ids@), pi);
    assert forall|k: int| 0 <= k < pv.len() implies (#[trigger] pv[k]).len() == rs.n by {}
}

/// `lemma_row_sem2` for row `q` of the rows in the order `pi`.
pub proof fn lemma_row_sem2p<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, pi: Seq<int>, sh: Shape, ksrc: Seq<KSrc>,
    kv: Seq<Expr>, av: Seq<Agg>, q: int)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        perm_n(pi, rs.n as int),
        shape_wf(sh),
        binds2(db, env, sh, ksrc, kv, av),
        0 <= q < rs.n,
        rgood(sh, crate::agent::aggregation::dense::partition_local_grouping::piv(idv(rs.ids@), pi), q),
    ensures
        ({
            let iv = crate::agent::aggregation::dense::partition_local_grouping::piv(idv(rs.ids@), pi);
            let row = svals_view(env.ctx@) + prows(db, env.inputs@, rs, pi)[q];
            &&& group_input(db, row, kv, av) == Ok::<(Row, Row), SqlError>((krow2(db, sh, ksrc, rtup(iv, q)), arow(sh, rtup(iv, q))))
            &&& agg_args(db, row, av) == Ok::<Row, SqlError>(arow(sh, rtup(iv, q)))
        }),
{
    let iv0 = idv(rs.ids@);
    let iv = crate::agent::aggregation::dense::partition_local_grouping::piv(iv0, pi);
    let x = pi[q];
    crate::agent::aggregation::dense::partition_local_grouping::lemma_piv_row(iv0, pi, q);
    crate::agent::aggregation::dense::partition_local_grouping::lemma_rgood_eq(sh, iv, q, iv0, x);
    lemma_row_sem2(db, env, rs, sh, ksrc, kv, av, x);
    assert(prows(db, env.inputs@, rs, pi)[q] == src_rows(db, env.inputs@, rs)[x]);
}

/// `lemma_rows_facts` over the rows of the tuple list in the order `pi`, for a shape with row-id digits (`binds2`).
#[verifier::spinoff_prover]
pub proof fn lemma_rows_facts2p<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, pi: Seq<int>, sh: Shape, ksrc: Seq<KSrc>,
    kv: Seq<Expr>, av: Seq<Agg>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        perm_n(pi, rs.n as int),
        shape_wf(sh),
        binds2(db, env, sh, ksrc, kv, av),
        forall|r: int| 0 <= r < rs.n ==> #[trigger] rgood(sh, crate::agent::aggregation::dense::partition_local_grouping::piv(idv(rs.ids@), pi), r),
    ensures
        ({
            let c = svals_view(env.ctx@);
            let rows = prows(db, env.inputs@, rs, pi);
            let iv = crate::agent::aggregation::dense::partition_local_grouping::piv(idv(rs.ids@), pi);
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
            &&& keys_of(db, c, rows, kv, av).len() == rs.n
            &&& gargs_of(db, c, rows, kv, av).len() == rs.n
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] keys_of(db, c, rows, kv, av)[q] == krow2(db, sh, ksrc, rtup(iv, q))
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] gargs_of(db, c, rows, kv, av)[q] == arow(sh, rtup(iv, q))
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] alldig(sh, rtup(iv, q))
        }),
{
    hide(group_input);
    hide(agg_args);
    let c = svals_view(env.ctx@);
    let rows = prows(db, env.inputs@, rs, pi);
    let iv = crate::agent::aggregation::dense::partition_local_grouping::piv(idv(rs.ids@), pi);
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {
        assert(rgood(sh, iv, q));
        lemma_row_sem2p(db, env, rs, pi, sh, ksrc, kv, av, q);
    }
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] keys_of(db, c, rows, kv, av)[q] == krow2(db, sh, ksrc, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem2p(db, env, rs, pi, sh, ksrc, kv, av, q);
    }
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] gargs_of(db, c, rows, kv, av)[q] == arow(sh, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem2p(db, env, rs, pi, sh, ksrc, kv, av, q);
    }
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] alldig(sh, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
    }
}

/// GROUP BY over a shape with row-id digits: the dense groups merged by their key rows, then one output row per
/// distinct key row.
#[verifier::spinoff_prover]
pub fn merged_out<'a, 'b>(env: &Env<'a, 'b>, Ghost(rsv): Ghost<RowSet>, Ghost(pi): Ghost<Seq<int>>, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, sh: &Shape, ksrc: &Vec<KSrc>,
    l: CList, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rsv),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rsv)),
        shape_wf(*sh),
        sh.n == rsv.n,
        binds2(db, env, *sh, ksrc@, view_exprs(keys@), view_aggs(aggs@)),
        perm_n(pi, rsv.n as int),
        cl_ok(*sh, crate::agent::aggregation::dense::partition_local_grouping::piv(idv(rsv.ids@), pi), 0, rsv.n as int, l),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    let ghost c = svals_view(env.ctx@);
    let ghost rows = prows(db, env.inputs@, &rsv, pi);
    proof {
        lemma_prows(db, env.inputs@, &rsv, pi, c, input);
    }
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    let ghost iv = crate::agent::aggregation::dense::partition_local_grouping::piv(idv(rsv.ids@), pi);
    let ghost s = *sh;
    let ghost n = rsv.n as int;
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
    }
    let ghost (pv, cv, avv, nv) = (l.pos@, l.cnt@, l.acc@, l.nn@);
    let nk = keys.len();
    // the merged entries: the list's own entries when distinct groups have distinct key rows, else by key set
    let (mc, ma, mn, kcols, okeys, wit) = if crate::agent::aggregation::dense::injective_row_id_keys::check_inj(env, sh, ksrc, Ghost(db), Ghost(kv), Ghost(av)) {
        proof {
            lemma_exact_ent(s, iv, 0, n, pv, cv, avv, nv);
            crate::agent::aggregation::dense::injective_row_id_keys::lemma_mstate_id(db, s, ksrc@, iv, n, pv, cv, avv, nv);
        }
        let CList { pos, cnt: mc, acc: ma, nn: mn } = l;
        // the key columns: row-id keys on tasks when there are many entries
        let posa = Arc::new(pos);
        let kcols = match crate::agent::aggregation::dense::injective_row_id_keys::key_cols_par(env, sh, ksrc, &posa, workers, dispatch, Ghost(db), Ghost(kv),
            Ghost(av)) {
            Some(k) => k,
            None => crate::agent::aggregation::dense::injective_row_id_keys::key_cols2(env, sh, ksrc, &*posa, Ghost(db), Ghost(kv), Ghost(av)),
        };
        let ghost keys2 = Seq::new(pv.len(), |o: int| kdec2(db, s, ksrc@, pv[o] as int));
        let ghost wit2 = Seq::new(pv.len(), |o: int| o);
        proof {
            assert forall|p: int, o: int| 0 <= p < nk && 0 <= o < keys2.len() implies
                (#[trigger] kcols@[p]@[o])@ == keys2[o][p] && sval_ok(kcols@[p]@[o]) by {}
            assert(mstate(db, s, ksrc@, iv, n, pv, pv.len() as int, keys2, wit2, mc@, ma@, mn@));
            assert(mc@.len() == keys2.len());
            assert forall|p: int| 0 <= p < nk implies (#[trigger] kcols@[p])@.len() == keys2.len() by {}
        }
        (mc, ma, mn, kcols, Ghost(keys2), Ghost(wit2))
    } else {
        let (mc, ma, mn, set, wit) = merge_groups(env, sh, ksrc, &l, Ghost(db), Ghost(kv), Ghost(av), Ghost(iv), Ghost(n))?;
        proof {
            lemma_ks_distinct(&set);
        }
        let kcols = set_columns(&set, nk);
        proof {
            assert(mc@.len() == ks_keys(&set).len());
        }
        (mc, ma, mn, kcols, Ghost(ks_keys(&set)), wit)
    };
    proof {
        assert(mstate(db, s, ksrc@, iv, n, pv, pv.len() as int, okeys@, wit@, mc@, ma@, mn@));
        assert(mc@.len() == okeys@.len());
        assert(kcols@.len() == nk);
        assert(forall|p: int| 0 <= p < nk ==> (#[trigger] kcols@[p])@.len() == okeys@.len());
        assert(forall|p: int, o: int| 0 <= p < nk && 0 <= o < okeys@.len() ==>
            (#[trigger] kcols@[p]@[o])@ == okeys@[o][p] && sval_ok(kcols@[p]@[o]));
        assert(forall|g1: int, g2: int| 0 <= g1 < okeys@.len() && 0 <= g2 < okeys@.len() && g1 != g2 ==> okeys@[g1] != okeys@[g2]);
    }
    let ghost wv = wit@;
    let ghost (mcv, mav, mnv) = (mc@, ma@, mn@);
    let ghost outkeys = okeys@;
    let m = mc.len();
    if m >= 0x4000_0000 {
        return None;
    }
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost args = gargs_of(db, c, rows, kv, av);
    let ghost f = gcol_of(ks, args, outkeys, n);
    proof {
        lemma_exact_ent(s, iv, 0, n, pv, cv, avv, nv);
        assert(mav.len() == mcv.len() * s.na);
        assert(mnv.len() == nnlen(s, mcv.len() as int));
    }
    proof {
        lemma_rows_facts2p(db, env, &rsv, pi, s, ksrc@, kv, av);
        lemma_merged_keys(db, env, s, ksrc@, kv, av, iv, ks, n, pv, cv, avv, nv, outkeys, wv, mcv, mav, mnv);
        assert forall|j: int| 0 <= j < s.na implies #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]) by {
            assert(agg_bound(db, env, av[j], s.exprs@[j], s.tys@[j], s.ops@[j], s.anul@[j]));
        }
        assert forall|q: int| 0 <= q < n implies #[trigger] args[q] == arow(s, rtup(iv, q)) by {}
        lemma_merged_cells(db, s, ksrc@, iv, ks, args, n, pv, outkeys, wv, mcv, mav, mnv, av);
        assert(cells_all(s, av, mcv, mav, mnv, f, mcv.len() as int));
    }
    let na = aggs.len();
    let mut cols = kcols;
    let ghost kc = cols@;
    if !agg_columns(sh, aggs, &mc, &ma, &mn, &mut cols, nk, Ghost(f)) {
        return None;
    }
    proof {
        assert forall|p: int, o: int| 0 <= p < nk && 0 <= o < m implies
            (#[trigger] cols@[p]@[o])@ == outkeys[o][p] && sval_ok(cols@[p]@[o]) by {
            assert(cols@[p] == kc[p]);
        }
        assert forall|q: int| 0 <= q < nk + na implies (#[trigger] cols@[q])@.len() == m by {
            if q >= nk {
                assert(cols@[nk + (q - nk)] == cols@[q]);
            } else {
                assert(cols@[q] == kc[q]);
            }
        }
    }
    let width = cols.len();
    let out = MRel { width, len: m, cols };
    proof {
        assert(m < 0x4000_0000);
        assert forall|q: int, o: int| 0 <= q < out.width && 0 <= o < out.len implies sval_ok(#[trigger] out.cols@[q]@[o]) by {
            if q >= nk {
                assert(out.cols@[nk + (q - nk)] == out.cols@[q]);
            }
        }
        assert(mrel_wf(&out));
        assert forall|p: int, o: int| 0 <= p < nk && 0 <= o < outkeys.len() implies (#[trigger] out.cols@[p]@[o])@ == outkeys[o][p] by {}
        lemma_out_rows(&out, outkeys, av, ks, args, n, nk as int);
        assert(ks.take(n) =~= ks);
        assert(args.take(n) =~= args);
        assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] aggs_order_free(av, group_members(ks, args, outkeys[o])) by {
            lemma_cells_order_free(s, av, mcv, mav, mnv, f, mcv.len() as int, o);
            assert forall|q: int| 0 <= q < av.len() implies #[trigger] agg_order_free(av[q], column(group_members(ks, args, outkeys[o]), q)) by {
                assert(f(o, q) == column(group_members(ks, args, outkeys[o]), q));
            }
        }
        let aggrows = Seq::new(outkeys.len(), |o: int| agg_tail(&out, nk as int, na as int, o));
        lemma_group_link(db, c, rows, input, kv, av, ktags2(ksrc@), outkeys, aggrows, mrel_rows(&out));
    }
    Some(out)
}

// =========================================================================================== merged groups, key columns on demand

/// The merged groups of a GROUP BY with their key columns not built: entry `o` is dense group `pos[o]` (its key
/// values read through the shape and key sources), with aggregate `j` computed on demand from the entry's
/// accumulators (`cnt`, `acc`, `nn`, as `agg_columns` reads them; every value checked to exist when the groups were
/// made). A caller that needs only some groups' rows (a top-k under ORDER BY .. LIMIT) builds the values of those
/// alone (`gtop_col`), and no column of all the groups' aggregate values is allocated.
/// With `ident` the dense groups are the key rows themselves: key values decoded from the dense index through the
/// key outputs `kouts` (as `key_columns` builds them), `ksrc` unused.
pub struct GTop<'a> {
    pub sha: Arc<Shape>,
    pub ksrc: Vec<KSrc>,
    pub kouts: Vec<KeyOut>,
    pub ident: bool,
    pub pos: Vec<usize>,
    pub aggs: &'a Vec<EAgg>,
    pub cnt: Vec<i64>,
    pub acc: Vec<i128>,
    pub nn: Vec<i64>,
    /// The values aggregated by each entry's cells (`cells_all`).
    pub f: Ghost<spec_fn(int, int) -> Seq<Val>>,
}

/// A grouping's output: rows, or merged groups with key columns on demand.
pub enum GOut<'a> {
    Rel(MRel<'a>),
    Top(GTop<'a>),
}

pub open spec fn gtop_row<'a>(db: Database, g: &GTop<'a>, o: int) -> Row {
    gtop_keys(db, g, o) + grp_aggs(view_aggs(g.aggs@), g.f@, o)
}

pub open spec fn gtop_keys<'a>(db: Database, g: &GTop<'a>, o: int) -> Row {
    if g.ident { kdec(*g.sha, g.kouts@, g.pos@[o] as int) } else { kdec2(db, *g.sha, g.ksrc@, g.pos@[o] as int) }
}

pub open spec fn gtop_nk<'a>(g: &GTop<'a>) -> int {
    if g.ident { g.sha.keys@.len() as int } else { g.ksrc@.len() as int }
}

/// The key outputs decode every key of the shape (`key_columns`' precondition).
pub open spec fn kouts_ok(sh: Shape, kouts: Seq<KeyOut>, nk: int) -> bool {
    &&& sh.keys@.len() == nk
    &&& kouts.len() == nk
    &&& forall|p: int| 0 <= p < nk ==> keyout_wf(#[trigger] kouts[p], vrad(sh, p))
}

pub open spec fn gtop_rows<'a>(db: Database, g: &GTop<'a>) -> Seq<Row> {
    Seq::new(g.pos@.len(), |o: int| gtop_row(db, g, o))
}

/// The groups are readable: shape and key sources bound to the keys, every entry a dense group, its cells the
/// accumulators of its aggregates, every aggregate valued.
pub open spec fn gtop_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, kv: Seq<Expr>, av: Seq<Agg>, g: &GTop<'a>) -> bool {
    &&& shape_wf(*g.sha)
    &&& g.ident ==> kouts_ok(*g.sha, g.kouts@, kv.len() as int)
    &&& !g.ident ==> binds2(db, env, *g.sha, g.ksrc@, kv, av) && g.ksrc@.len() == kv.len()
    &&& gtop_nk(g) == kv.len()
    &&& view_aggs(g.aggs@) == av
    &&& g.aggs@.len() == g.sha.na
    &&& g.pos@.len() < 0x4000_0000
    &&& forall|o: int| 0 <= o < g.pos@.len() ==> (#[trigger] g.pos@[o] as int) < g.sha.ng
    &&& cells_wf(*g.sha, av, g.cnt@, g.acc@, g.nn@, g.f@, g.pos@.len() as int)
}

/// The cells of `m` entries: accumulators of the values `f`, every aggregate of every entry valued.
#[verifier::opaque]
pub open spec fn cells_wf(sh: Shape, av: Seq<Agg>, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>,
    f: spec_fn(int, int) -> Seq<Val>, m: int) -> bool {
    &&& av.len() == sh.na
    &&& forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(av[j], sh.tys@[j], sh.ops@[j])
    &&& cnt.len() == m
    &&& acc.len() == cnt.len() * sh.na
    &&& nn.len() == nnlen(sh, cnt.len() as int)
    &&& cells_all(sh, av, cnt, acc, nn, f, m)
    &&& forall|o: int| 0 <= o < m ==> #[trigger] grp_ok(av, f, o)
}

pub proof fn lemma_cells_wf(sh: Shape, av: Seq<Agg>, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>,
    f: spec_fn(int, int) -> Seq<Val>, m: int)
    requires
        av.len() == sh.na,
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(av[j], sh.tys@[j], sh.ops@[j]),
        cnt.len() == m,
        acc.len() == cnt.len() * sh.na,
        nn.len() == nnlen(sh, cnt.len() as int),
        cells_all(sh, av, cnt, acc, nn, f, m),
        forall|o: int| 0 <= o < m ==> #[trigger] grp_ok(av, f, o),
    ensures cells_wf(sh, av, cnt, acc, nn, f, m),
{
    reveal(cells_wf);
}

/// Whether every aggregate of every entry has a value in the representation (`cell_value`), nothing allocated.
fn cells_valued<'a>(sh: &Shape, aggs: &'a Vec<EAgg>, cnt: &Vec<i64>, acc: &Vec<i128>, nn: &Vec<i64>,
    Ghost(f): Ghost<spec_fn(int, int) -> Seq<Val>>) -> (ok: bool)
    requires
        shape_wf(*sh),
        aggs@.len() == sh.na,
        acc@.len() == cnt@.len() * sh.na,
        nn@.len() == nnlen(*sh, cnt@.len() as int),
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(view_aggs(aggs@)[j], sh.tys@[j], sh.ops@[j]),
        cells_all(*sh, view_aggs(aggs@), cnt@, acc@, nn@, f, cnt@.len() as int),
    ensures
        ok ==> forall|o: int| 0 <= o < cnt@.len() ==> #[trigger] grp_ok(view_aggs(aggs@), f, o),
{
    let ghost av = view_aggs(aggs@);
    proof {
        lemma_view_aggs_index(aggs@);
    }
    let na = aggs.len();
    let m = cnt.len();
    let mut o: usize = 0;
    while o < m
        invariant
            shape_wf(*sh),
            na == aggs@.len(),
            na == sh.na,
            av == view_aggs(aggs@),
            av.len() == na,
            m == cnt@.len(),
            acc@.len() == cnt@.len() * sh.na,
            nn@.len() == nnlen(*sh, cnt@.len() as int),
            forall|j2: int| 0 <= j2 < sh.na ==> #[trigger] agg_shape(av[j2], sh.tys@[j2], sh.ops@[j2]),
            cells_all(*sh, av, cnt@, acc@, nn@, f, m as int),
            o <= m,
            forall|o2: int| 0 <= o2 < o ==> #[trigger] grp_ok(av, f, o2),
        decreases m - o,
    {
        let mut j: usize = 0;
        while j < na
            invariant
                shape_wf(*sh),
                na == aggs@.len(),
                na == sh.na,
                av == view_aggs(aggs@),
                av.len() == na,
                m == cnt@.len(),
                acc@.len() == cnt@.len() * sh.na,
                nn@.len() == nnlen(*sh, cnt@.len() as int),
                forall|j2: int| 0 <= j2 < sh.na ==> #[trigger] agg_shape(av[j2], sh.tys@[j2], sh.ops@[j2]),
                cells_all(*sh, av, cnt@, acc@, nn@, f, m as int),
                o < m,
                j <= na,
                forall|j2: int| 0 <= j2 < j ==> #[trigger] agg_value(av[j2], f(o as int, j2)) is Ok,
            decreases na - j,
        {
            proof {
                assert(cellv(av[j as int], sh.tys@[j as int], cnt@[o as int] as int, vcount(*sh, cnt@, nn@, o as int, j as int),
                    acc@[cix(o as int, j as int, sh.na as int)] as int, f(o as int, j as int)));
                assert(agg_shape(av[j as int], sh.tys@[j as int], sh.ops@[j as int]));
            }
            if cell_value(sh, aggs, cnt, acc, nn, o, j, Ghost(f)).is_none() {
                return false;
            }
            j = j + 1;
        }
        proof {
            assert(grp_ok(av, f, o as int));
        }
        o = o + 1;
    }
    true
}

/// Aggregate `j` of entry `o` from its cell (`None`: a value outside the representation).
fn gtop_agg<'a>(g: &GTop<'a>, o: usize, j: usize, Ghost(av): Ghost<Seq<Agg>>) -> (r: Option<SVal<'a>>)
    requires
        shape_wf(*g.sha),
        view_aggs(g.aggs@) == av,
        g.aggs@.len() == g.sha.na,
        cells_wf(*g.sha, av, g.cnt@, g.acc@, g.nn@, g.f@, g.pos@.len() as int),
        o < g.pos@.len(),
        j < av.len(),
    ensures
        r matches Some(v) ==> v@ == grp_aggs(av, g.f@, o as int)[j as int] && sval_ok(v),
{
    let sh: &Shape = &*g.sha;
    let ghost s = *sh;
    let ghost f = g.f@;
    proof {
        reveal(cells_wf);
        assert(cellv(av[j as int], s.tys@[j as int], g.cnt@[o as int] as int, vcount(s, g.cnt@, g.nn@, o as int, j as int),
            g.acc@[cix(o as int, j as int, s.na as int)] as int, f(o as int, j as int)));
        assert(agg_shape(av[j as int], s.tys@[j as int], s.ops@[j as int]));
    }
    cell_value(sh, g.aggs, &g.cnt, &g.acc, &g.nn, o, j, Ghost(f))
}

pub proof fn lemma_agg_rows_lazy(f: spec_fn(int, int) -> Seq<Val>, outkeys: Seq<Row>, av: Seq<Agg>, ks: Seq<Row>, args: Seq<Row>, n: int)
    requires
        ks.len() == n,
        args.len() == n,
        f == gcol_of(ks, args, outkeys, n),
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] grp_ok(av, f, o),
    ensures
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] agg_row(av, group_members(ks, args, outkeys[o]))
            == Ok::<Row, SqlError>(grp_aggs(av, f, o)),
{
    assert(ks.take(n) =~= ks);
    assert(args.take(n) =~= args);
    assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] agg_row(av, group_members(ks, args, outkeys[o]))
        == Ok::<Row, SqlError>(grp_aggs(av, f, o)) by {
        let mg = group_members(ks, args, outkeys[o]);
        let row = grp_aggs(av, f, o);
        let vr = agg_value_results(av, mg);
        assert(grp_ok(av, f, o));
        assert forall|j: int| 0 <= j < vr.len() implies #[trigger] vr[j] == Ok::<Val, SqlError>(row[j]) by {
            assert(f(o, j) == column(mg, j));
            assert(agg_value(av[j], f(o, j)) is Ok);
        }
        lemma_collect_all(vr, row);
        crate::bridge::collect::lemma_collect_pointwise::<Val>();
        assert(agg_row(av, mg) == collect(vr));
    }
}

pub proof fn lemma_lazy_link(db: Database, c: Row, rows: Seq<Row>, input: Query, kv: Seq<Expr>, av: Seq<Agg>,
    tags: Seq<(u8, u32)>, outkeys: Seq<Row>, n: int, sh: Shape, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>,
    f: spec_fn(int, int) -> Seq<Val>, mrows: Seq<Row>)
    requires
        bag_ok(db, c, input, rows),
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok,
        rows_tagged(keys_of(db, c, rows, kv, av), rows.len() as int, tags),
        tags.len() == kv.len(),
        outkeys.no_duplicates(),
        forall|o: int| 0 <= o < outkeys.len() ==> keys_of(db, c, rows, kv, av).contains(#[trigger] outkeys[o]),
        forall|q: int| 0 <= q < rows.len() ==> outkeys.contains(#[trigger] keys_of(db, c, rows, kv, av)[q]),
        n == rows.len(),
        keys_of(db, c, rows, kv, av).len() == n,
        gargs_of(db, c, rows, kv, av).len() == n,
        f == gcol_of(keys_of(db, c, rows, kv, av), gargs_of(db, c, rows, kv, av), outkeys, n),
        cells_wf(sh, av, cnt, acc, nn, f, outkeys.len() as int),
        mrows.len() == outkeys.len(),
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] mrows[o] == outkeys[o] + grp_aggs(av, f, o),
    ensures
        bag_ok(db, c, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, mrows),
{
    reveal(cells_wf);
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    lemma_agg_rows_lazy(f, outkeys, av, ks, args, n);
    let aggrows = Seq::new(outkeys.len(), |o: int| grp_aggs(av, f, o));
    assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] mrows[o] == outkeys[o] + aggrows[o] by {}
    assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] agg_row(av, group_members(ks, args, outkeys[o]))
        == Ok::<Row, SqlError>(aggrows[o]) by {}
    assert(ks.take(n) =~= ks);
    assert(args.take(n) =~= args);
    assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] aggs_order_free(av, group_members(ks, args, outkeys[o])) by {
        lemma_cells_order_free(sh, av, cnt, acc, nn, f, outkeys.len() as int, o);
        assert forall|q: int| 0 <= q < av.len() implies #[trigger] agg_order_free(av[q], column(group_members(ks, args, outkeys[o]), q)) by {
            assert(f(o, q) == column(group_members(ks, args, outkeys[o]), q));
        }
    }
    lemma_group_link(db, c, rows, input, kv, av, tags, outkeys, aggrows, mrows);
}

fn copy_ksrc(ksrc: &Vec<KSrc>) -> (r: Vec<KSrc>)
    ensures r@ == ksrc@,
{
    let n = ksrc.len();
    let mut r: Vec<KSrc> = Vec::with_capacity(n);
    let mut p: usize = 0;
    while p < n
        invariant p <= n, n == ksrc@.len(), r@ == ksrc@.subrange(0, p as int),
        decreases n - p,
    {
        r.push(ksrc[p]);
        p = p + 1;
        proof {
            assert(r@ =~= ksrc@.subrange(0, p as int));
        }
    }
    proof {
        assert(r@ =~= ksrc@);
    }
    r
}

/// `merged_out` without key columns when distinct dense groups have distinct key rows (`injective_row_id_keys::check_inj`): the
/// list's entries are the merged groups, with their aggregate values. `Err`: the keys are not known injective, the
/// list back; `Ok(None)`: an aggregate value outside the representation.
fn merged_top<'a, 'b>(env: &Env<'a, 'b>, Ghost(rsv): Ghost<RowSet>, Ghost(pi): Ghost<Seq<int>>, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, sha: &Arc<Shape>,
    ksrc: &Vec<KSrc>, l: CList, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Result<Option<GTop<'a>>, CList>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rsv),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rsv)),
        shape_wf(**sha),
        sha.n == rsv.n,
        binds2(db, env, **sha, ksrc@, view_exprs(keys@), view_aggs(aggs@)),
        perm_n(pi, rsv.n as int),
        cl_ok(**sha, crate::agent::aggregation::dense::partition_local_grouping::piv(idv(rsv.ids@), pi), 0, rsv.n as int, l),
    ensures
        r matches Err(l2) ==> l2 == l,
        r matches Ok(Some(g)) ==> gtop_ok(db, env, view_exprs(keys@), view_aggs(aggs@), &g)
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, gtop_rows(db, &g)),
{
    let ghost c = svals_view(env.ctx@);
    let ghost rows = prows(db, env.inputs@, &rsv, pi);
    proof {
        lemma_prows(db, env.inputs@, &rsv, pi, c, input);
    }
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    let ghost iv = crate::agent::aggregation::dense::partition_local_grouping::piv(idv(rsv.ids@), pi);
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost n = rsv.n as int;
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
    }
    if !crate::agent::aggregation::dense::injective_row_id_keys::check_inj(env, sh, ksrc, Ghost(db), Ghost(kv), Ghost(av)) {
        return Err(l);
    }
    let ghost (pv, cv, avv, nv) = (l.pos@, l.cnt@, l.acc@, l.nn@);
    proof {
        lemma_exact_ent(s, iv, 0, n, pv, cv, avv, nv);
        crate::agent::aggregation::dense::injective_row_id_keys::lemma_mstate_id(db, s, ksrc@, iv, n, pv, cv, avv, nv);
    }
    let CList { pos, cnt: mc, acc: ma, nn: mn } = l;
    let ghost outkeys = Seq::new(pv.len(), |o: int| kdec2(db, s, ksrc@, pv[o] as int));
    let ghost wv = Seq::new(pv.len(), |o: int| o);
    proof {
        assert(mstate(db, s, ksrc@, iv, n, pv, pv.len() as int, outkeys, wv, mc@, ma@, mn@));
        assert(mc@.len() == outkeys.len());
    }
    let ghost (mcv, mav, mnv) = (mc@, ma@, mn@);
    let m = mc.len();
    if m >= 0x4000_0000 {
        return Ok(None);
    }
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost args = gargs_of(db, c, rows, kv, av);
    let ghost f = gcol_of(ks, args, outkeys, n);
    proof {
        assert(mav.len() == mcv.len() * s.na);
        assert(mnv.len() == nnlen(s, mcv.len() as int));
        lemma_rows_facts2p(db, env, &rsv, pi, s, ksrc@, kv, av);
        lemma_merged_keys(db, env, s, ksrc@, kv, av, iv, ks, n, pv, cv, avv, nv, outkeys, wv, mcv, mav, mnv);
        assert forall|j: int| 0 <= j < s.na implies #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]) by {
            assert(agg_bound(db, env, av[j], s.exprs@[j], s.tys@[j], s.ops@[j], s.anul@[j]));
        }
        assert forall|q: int| 0 <= q < n implies #[trigger] args[q] == arow(s, rtup(iv, q)) by {}
        lemma_merged_cells(db, s, ksrc@, iv, ks, args, n, pv, outkeys, wv, mcv, mav, mnv, av);
        assert(cells_all(s, av, mcv, mav, mnv, f, mcv.len() as int));
    }
    if !cells_valued(sh, aggs, &mc, &ma, &mn, Ghost(f)) {
        return Ok(None);
    }
    let ks2 = copy_ksrc(ksrc);
    let g = GTop { sha: sha.clone(), ksrc: ks2, kouts: Vec::new(), ident: false, pos, aggs, cnt: mc, acc: ma, nn: mn, f: Ghost(f) };
    proof {
        lemma_cells_wf(s, av, mcv, mav, mnv, f, pv.len() as int);
        let grows = gtop_rows(db, &g);
        assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] grows[o] == outkeys[o] + grp_aggs(av, f, o) by {
            assert(grows[o] == gtop_row(db, &g, o));
        }
        lemma_lazy_link(db, c, rows, input, kv, av, ktags2(ksrc@), outkeys, n, s, mcv, mav, mnv, f, grows);
        assert(kv.len() == ksrc@.len());
    }
    Ok(Some(g))
}

/// Column `c` of the groups' output rows at the entries `sel`: key values read through the key sources, aggregate
/// values computed from the entries' cells (`None`: a value outside the representation).
pub fn gtop_col<'a, 'b>(env: &Env<'a, 'b>, g: &GTop<'a>, c: usize, sel: &Vec<usize>, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>) -> (r: Option<Vec<SVal<'a>>>)
    requires
        env_ok(env, db),
        gtop_ok(db, env, kv, av, g),
        c < kv.len() + av.len(),
        forall|t: int| 0 <= t < sel@.len() ==> (#[trigger] sel@[t] as int) < g.pos@.len(),
    ensures
        r matches Some(col) ==> col@.len() == sel@.len()
            && forall|t: int| 0 <= t < sel@.len() ==> (#[trigger] col@[t])@ == gtop_row(db, g, sel@[t] as int)[c as int]
                && sval_ok(col@[t]),
{
    let m = sel.len();
    let mut col: Vec<SVal<'a>> = Vec::with_capacity(m);
    let mut t: usize = 0;
    while t < m
        invariant
            env_ok(env, db),
            gtop_ok(db, env, kv, av, g),
            c < kv.len() + av.len(),
            m == sel@.len(),
            forall|t2: int| 0 <= t2 < sel@.len() ==> (#[trigger] sel@[t2] as int) < g.pos@.len(),
            t <= m,
            col@.len() == t,
            forall|t2: int| 0 <= t2 < t ==> (#[trigger] col@[t2])@ == gtop_row(db, g, sel@[t2] as int)[c as int]
                && sval_ok(col@[t2]),
        decreases m - t,
    {
        let o = sel[t];
        let v = match gtop_val(env, g, c, o, Ghost(db), Ghost(kv), Ghost(av)) {
            Some(v) => v,
            None => { return None; },
        };
        col.push(v);
        t = t + 1;
    }
    Some(col)
}

/// Column `c` of entry `o`'s output row (`gtop_col` at one entry, nothing allocated). `None`: a value outside the
/// representation.
pub fn gtop_val<'a, 'b>(env: &Env<'a, 'b>, g: &GTop<'a>, c: usize, o: usize, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>) -> (r: Option<SVal<'a>>)
    requires
        env_ok(env, db),
        gtop_ok(db, env, kv, av, g),
        c < kv.len() + av.len(),
        o < g.pos@.len(),
    ensures
        r matches Some(v) ==> v@ == gtop_row(db, g, o as int)[c as int] && sval_ok(v),
{
    let nk = if g.ident { g.kouts.len() } else { g.ksrc.len() };
    let ghost row = gtop_row(db, g, o as int);
    let ghost kr = gtop_keys(db, g, o as int);
    proof {
        assert(kr.len() == nk);
        assert(row == kr + grp_aggs(av, g.f@, o as int));
    }
    if c < nk {
        let pg = g.pos[o];
        if g.ident {
            Some(ident_key(&*g.sha, &g.kouts, pg, c))
        } else {
            Some(crate::agent::aggregation::dense::injective_row_id_keys::key_val(env, &*g.sha, &g.ksrc, c, pg, Ghost(db), Ghost(kv), Ghost(av)))
        }
    } else {
        gtop_agg(g, o, c - nk, Ghost(av))
    }
}

// =========================================================================================== entry points

pub proof fn lemma_ids_ok<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet)
    requires rowset_wf(db, inputs, rs),
    ensures ids_ok(idv(rs.ids@), rs.n as int),
{
    assert forall|k: int| 0 <= k < idv(rs.ids@).len() implies (#[trigger] idv(rs.ids@)[k]).len() == rs.n by {
        assert(rs.ids@[k]@.len() == rs.n);
    }
}

/// Largest digit space of sorted-dictionary value digits beyond their inputs' rows (the partitions of
/// `partition_local_grouping::part_groups` sort 32-bit offsets in at most `range_partitioning::MAX_PARTS` partitions).
pub const SPARSE_MAX: usize = usize::MAX / 0x20_0000;

fn has_dk_out(kouts: &Vec<KeyOut>) -> bool {
    let n = kouts.len();
    let mut p: usize = 0;
    while p < n
        invariant n == kouts@.len(), p <= n,
        decreases n - p,
    {
        match &kouts[p] {
            KeyOut::Dk { .. } => { return true; },
            _ => {},
        }
        p = p + 1;
    }
    false
}

/// A syntactic pre-check of the shapes this fast path handles (before any copy): column keys, no DISTINCT aggregate.
fn quick_shape_ok(keys: &Vec<EExpr>, aggs: &Vec<EAgg>) -> bool {
    let mut p: usize = 0;
    while p < keys.len()
        decreases keys.len() - p,
    {
        match &keys[p] {
            EExpr::Col(_) => {},
            _ => { return false; },
        }
        p = p + 1;
    }
    let mut j: usize = 0;
    while j < aggs.len()
        decreases aggs.len() - j,
    {
        match &aggs[j] {
            EAgg::DistinctAgg(_) => { return false; },
            _ => {},
        }
        j = j + 1;
    }
    true
}

/// Some aggregate is a DISTINCT aggregate, beside at least one other aggregate.
pub fn distinct_mixed(aggs: &Vec<EAgg>) -> bool {
    if aggs.len() < 2 {
        return false;
    }
    let mut j: usize = 0;
    while j < aggs.len()
        decreases aggs.len() - j,
    {
        match &aggs[j] {
            EAgg::DistinctAgg(_) => { return true; },
            _ => {},
        }
        j = j + 1;
    }
    false
}

/// The exact list of the tuple list's rows (`run_groups`), or, for a list whose groups do not follow each other, of
/// a permutation of them into group-range partitions (`range_partitioning::part_rows`, the same bag of rows), with the tuple
/// list it is over. With `perm`, the list may instead be over the rows of that tuple list in an order `pi`
/// (`partition_local_grouping::part_groups`: partitions grouped inside their gather tasks, no permuted copy of the list).
fn group_list<'a, 'b>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, sha: &Arc<Shape>, par: &Par, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>, perm: bool, sparse: bool) -> (r: Option<(CList, Ghost<RowSet>, Ghost<Seq<int>>)>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        shape_wf(**sha),
        sha.n == rs.n,
        shared_ok(par, rs.ids@),
        ids_ok(idv(rs.ids@), rs.n as int),
    ensures
        r matches Some((l, g, pi)) ==> {
            &&& rowset_wf(db, env.inputs@, &g@)
            &&& bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &g@))
            &&& g@.n == rs.n
            &&& perm_n(pi@, rs.n as int)
            &&& cl_ok(**sha, crate::agent::aggregation::dense::partition_local_grouping::piv(idv(g@.ids@), pi@), 0, rs.n as int, l)
            &&& !perm ==> cl_ok(**sha, idv(g@.ids@), 0, rs.n as int, l)
        },
{
    let ghost pid = perm_id(rs.n as int);
    proof {
        lemma_perm_id_rows(idv(rs.ids@), rs.n as int);
    }
    // a sparse digit space (sorted-dictionary codes, more combinations than rows) goes to the partitions directly
    if !sparse {
        match run_groups(sha, rids, par, dispatch) {
            Some(l) => {
                return Some((l, Ghost(rs), Ghost(pid)));
            },
            None => {},
        }
    }
    let shared: Arc<Vec<Vec<u32>>> = match &par.shared {
        Some(a) => a.clone(),
        None => {
            // no shared copy (one worker or a short list): the partitioned grouping still beats the general
            // hash grouping on a long list, its tasks then running one at a time
            if rn < 2 * CHUNK_ROWS {
                return None;
            }
            Arc::new(copy_lists(rids))
        },
    };
    proof {
        assert(idv((*shared)@) == idv(rs.ids@));
    }
    let (g0, g1) = crate::agent::aggregation::dense::range_partitioning::span_all(sha, &shared, par.workers, dispatch)?;
    if perm {
        // the partitions grouped inside their gather tasks: a list over the rows in the order `pi`
        match crate::agent::aggregation::dense::partition_local_grouping::part_groups(sha, &shared, g0, g1, par.workers, dispatch) {
            Some((l, pi)) => {
                return Some((l, Ghost(rs), pi));
            },
            None => {},
        }
    }
    let (ids2, bs2, pi) = crate::agent::aggregation::dense::range_partitioning::part_rows(sha, &shared, g0, g1, par.workers, dispatch)?;
    let shared2 = Arc::new(ids2);
    proof {
        assert(idv((*shared2)@).len() == (*shared2)@.len());
    }
    let l = crate::agent::aggregation::dense::chunked_accumulation::chunk_groups_b(sha, &shared2, &bs2, par.workers, dispatch)?;
    let r2: &Vec<Vec<u32>> = &*shared2;
    let ghost rs2 = RowSet { n: rs.n, ids: *r2 };
    proof {
        crate::agent::aggregation::dense::range_partitioning::lemma_perm_rowset(db, env.inputs@, &rs, &rs2, pi@, svals_view(env.ctx@), input);
        lemma_ids_ok(db, env.inputs@, &rs2);
        lemma_perm_id_rows(idv(rs2.ids@), rs.n as int);
    }
    Some((l, Ghost(rs2), Ghost(pid)))
}

/// `GROUP BY keys` with `aggs` over the rows of the tuple list, on up to `workers` threads (keys of an input read by
/// row id: the dense groups merged by key values, `merged_out`). `None` (the caller then uses `general_group_by::eval_group_by`):
/// a key that is not a column of a non-empty base input of the block, a digit space over `MAX_SPACE`, a DISTINCT
/// aggregate or an argument `compile_num` does not compile, more merged groups than the key set holds,
/// NULL-padded tuples with an aggregate whose argument is not a bare column, groups too wide for the cell bounds
/// (the chunks' own group ranges over `MAX_RANGE_CELLS` and the digit space or the list's group range over
/// `MAX_CELLS`), an extremum outside `i64`, or an `i128` / count overflow.
/// (The core of `par_group_by` / `par_group_by_own`: over the id lists `rids` of the ghost tuple list `rs`, in the parallel context `par`.)
fn par_group_by_core<'a, 'b>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, par: &Par, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        shared_ok(par, rs.ids@),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    match par_group_core2(env, rids, rn, Ghost(rs), par, keys, aggs, false, dispatch, Ghost(db), Ghost(input)) {
        Some(GOut::Rel(m)) => Some(m),
        _ => None,
    }
}

/// `par_group_by_core`, or with `top` its merged groups without key columns (`GOut::Top`, columns on demand) when
/// distinct dense groups have distinct key rows.
#[verifier::spinoff_prover]
fn par_group_core2<'a, 'b>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, par: &Par, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, top: bool, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<GOut<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        shared_ok(par, rs.ids@),
    ensures
        r matches Some(GOut::Rel(m)) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
        r matches Some(GOut::Top(g)) ==> gtop_ok(db, env, view_exprs(keys@), view_aggs(aggs@), &g)
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, gtop_rows(db, &g)),
{
    let ghost c = svals_view(env.ctx@);
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
        lemma_ids_ok(db, env.inputs@, &rs);
    }
    let hasnull = null_scan(rids, rn, par, dispatch);
    let (shp, kouts, ksrc, ident) = compile_shape_dk(env, rids, rn, Ghost(rs), keys, aggs, &hasnull, par, dispatch, Ghost(db))?;
    let sha = Arc::new(shp);
    // the exact list over the tuple list, or over a permutation of it (the same bag of rows); sorted-dictionary
    // keys (sparse code combinations) take the permuted, partition-sorted lists too
    let dk = has_dk_out(&kouts);
    let perm = !ident || dk;
    let sparse = dk && sha.ng > rn;
    let (l, rsg, pig) = group_list(env, rids, rn, Ghost(rs), &sha, par, dispatch, Ghost(db), Ghost(input), perm, sparse)?;
    let ghost rs2 = rsg@;
    let ghost pi = pig@;
    let ghost rows = src_rows(db, env.inputs@, &rs2);
    let ghost iv = idv(rs2.ids@);
    let sh: &Shape = &*sha;
    let ghost s = *sh;
    proof {
        lemma_ids_ok(db, env.inputs@, &rs2);
    }
    if perm {
        let l = if top {
            match merged_top(env, Ghost(rs2), Ghost(pi), keys, aggs, &sha, &ksrc, l, Ghost(db), Ghost(input)) {
                Ok(Some(g)) => { return Some(GOut::Top(g)); },
                Ok(None) => { return None; },
                Err(l2) => l2,
            }
        } else {
            l
        };
        let m = merged_out(env, Ghost(rs2), Ghost(pi), keys, aggs, sh, &ksrc, l, par.workers, dispatch, Ghost(db), Ghost(input))?;
        return Some(GOut::Rel(m));
    }
    proof {
        assert(binds(db, env, *sh, kouts@, kv, av));
    }
    exact_groups(env, Ghost(rs2), &sha, kouts, keys, aggs, l, top, Ghost(db), Ghost(input))
}

/// The groups of an exact list `l` over the tuple list `rs2` itself (a shape whose key digits identify the groups):
/// key and aggregate columns, or with `top` the aggregate columns only (`GOut::Top`, keys decoded on demand).
#[verifier::spinoff_prover]
fn exact_groups<'a, 'b>(env: &Env<'a, 'b>, Ghost(rs2): Ghost<RowSet>, sha: &Arc<Shape>, kouts: Vec<KeyOut>, keys: &Vec<EExpr>,
    aggs: &'a Vec<EAgg>, l: CList, top: bool, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<GOut<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs2),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs2)),
        shape_wf(**sha),
        sha.n == rs2.n,
        binds(db, env, **sha, kouts@, view_exprs(keys@), view_aggs(aggs@)),
        cl_ok(**sha, idv(rs2.ids@), 0, rs2.n as int, l),
    ensures
        r matches Some(GOut::Rel(m)) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
        r matches Some(GOut::Top(g)) ==> gtop_ok(db, env, view_exprs(keys@), view_aggs(aggs@), &g)
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, gtop_rows(db, &g)),
{
    hide(kdec);
    let ghost c = svals_view(env.ctx@);
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
        lemma_ids_ok(db, env.inputs@, &rs2);
    }
    let ghost rows = src_rows(db, env.inputs@, &rs2);
    let ghost iv = idv(rs2.ids@);
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let CList { pos, cnt, acc, nn } = l;
    let ghost (pv, cv, avv, nv) = (pos@, cnt@, acc@, nn@);
    proof {
        lemma_exact_ent(s, iv, 0, rs2.n as int, pv, cv, avv, nv);
    }
    let ghost n = rs2.n as int;
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost args = gargs_of(db, c, rows, kv, av);
    let ghost outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts@, pv[o] as int));
    let ghost f = gcol_of(ks, args, outkeys, n);
    proof {
        lemma_rows_facts(db, env, &rs2, s, kouts@, kv, av);
        lemma_binds_inj(db, env, s, kouts@, kv, av);
        lemma_group_keys(s, kouts@, iv, ks, n, pv, cv, avv, nv, outkeys);
        assert forall|j: int| 0 <= j < s.na implies #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]) by {
            assert(agg_bound(db, env, av[j], s.exprs@[j], s.tys@[j], s.ops@[j], s.anul@[j]));
        }
        assert forall|q: int| 0 <= q < n implies #[trigger] args[q] == arow(s, rtup(iv, q)) by {}
        lemma_cells(s, iv, ks, args, outkeys, pv, cv, avv, nv, av, n);
        assert forall|p: int| 0 <= p < s.keys@.len() implies keyout_wf(#[trigger] kouts@[p], vrad(s, p)) by {
            assert(key_bound(db, env, kv[p], s.keys@[p], kouts@[p], vrad(s, p)));
        }
    }
    let nk = keys.len();
    let na = aggs.len();
    let m = pos.len();
    if m >= 0x4000_0000 {
        return None;
    }
    if top {
        // the groups with their aggregate columns only: key values decoded on demand (`gtop_col`)
        if !cells_valued(sh, aggs, &cnt, &acc, &nn, Ghost(f)) {
            return None;
        }
        let ghost kov = kouts@;
        let g = GTop { sha: sha.clone(), ksrc: Vec::new(), kouts, ident: true, pos, aggs, cnt, acc, nn, f: Ghost(f) };
        proof {
            assert(g.kouts@ == kov);
            assert(s.keys@.len() == kv.len());
            lemma_cells_wf(s, av, cv, avv, nv, f, pv.len() as int);
            let grows = gtop_rows(db, &g);
            assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] grows[o] == outkeys[o] + grp_aggs(av, f, o) by {
                assert(grows[o] == gtop_row(db, &g, o));
            }
            lemma_lazy_link(db, c, rows, input, kv, av, ktags(kov), outkeys, n, s, cv, avv, nv, f, grows);
            assert(kouts_ok(*g.sha, g.kouts@, kv.len() as int));
        }
        return Some(GOut::Top(g));
    }
    let mut cols = key_columns(sh, &kouts, &pos);
    let ghost kc = cols@;
    if !agg_columns(sh, aggs, &cnt, &acc, &nn, &mut cols, nk, Ghost(f)) {
        return None;
    }
    proof {
        assert forall|p: int, o: int| 0 <= p < nk && 0 <= o < m implies
            (#[trigger] cols@[p]@[o])@ == kdec(s, kouts@, pos@[o] as int)[p] && sval_ok(cols@[p]@[o]) by {
            assert(cols@[p] == kc[p]);
        }
        assert forall|q: int| 0 <= q < nk + na implies (#[trigger] cols@[q])@.len() == m by {
            if q >= nk {
                assert(cols@[nk + (q - nk)] == cols@[q]);
            } else {
                assert(cols@[q] == kc[q]);
            }
        }
    }
    let width = cols.len();
    let out = MRel { width, len: m, cols };
    proof {
        assert(m < 0x4000_0000);
        assert forall|q: int, o: int| 0 <= q < out.width && 0 <= o < out.len implies sval_ok(#[trigger] out.cols@[q]@[o]) by {
            if q >= nk {
                assert(out.cols@[nk + (q - nk)] == out.cols@[q]);
            }
        }
        assert(mrel_wf(&out));
        assert forall|p: int, o: int| 0 <= p < nk && 0 <= o < outkeys.len() implies (#[trigger] out.cols@[p]@[o])@ == outkeys[o][p] by {}
        lemma_out_rows(&out, outkeys, av, ks, args, n, nk as int);
        assert(ks.take(n) =~= ks);
        assert(args.take(n) =~= args);
        assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] aggs_order_free(av, group_members(ks, args, outkeys[o])) by {
            lemma_cells_order_free(s, av, cv, avv, nv, f, pv.len() as int, o);
            assert forall|q: int| 0 <= q < av.len() implies #[trigger] agg_order_free(av[q], column(group_members(ks, args, outkeys[o]), q)) by {
                assert(f(o, q) == column(group_members(ks, args, outkeys[o]), q));
            }
        }
        let aggrows = Seq::new(outkeys.len(), |o: int| agg_tail(&out, nk as int, na as int, o));
        lemma_group_link(db, c, rows, input, kv, av, ktags(kouts@), outkeys, aggrows, mrel_rows(&out));
    }
    Some(GOut::Rel(out))
}

/// Aggregation without GROUP BY (`aggs`, exactly one row) over the rows of the tuple list, on up to `workers`
/// threads (`None`, as for `par_group_by`: an aggregate or NULL padding this fast path does not handle, or an
/// overflow; the caller then uses `general_group_by::eval_aggregate`).
/// (The core of `par_aggregate` / `par_aggregate_own`: over the id lists `rids` of the ghost tuple list `rs`, in the parallel context `par`.)
fn par_aggregate_core<'a, 'b>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, par: &Par, aggs: &'a Vec<EAgg>, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        shared_ok(par, rs.ids@),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::Aggregate { aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    let ghost c = svals_view(env.ctx@);
    let ghost rows = src_rows(db, env.inputs@, &rs);
    let ghost av = view_aggs(aggs@);
    let ghost iv = idv(rs.ids@);
    let nokeys: Vec<EExpr> = Vec::new();
    let ghost kv = view_exprs(nokeys@);
    proof {
        lemma_view_exprs_index(nokeys@);
        lemma_view_aggs_index(aggs@);
        lemma_ids_ok(db, env.inputs@, &rs);
    }
    let hasnull = null_scan(rids, rn, par, dispatch);
    let (shp, kouts) = compile_shape(env, rids, rn, Ghost(rs), &nokeys, aggs, &hasnull, par, dispatch, Ghost(db))?;
    let sha = Arc::new(shp);
    let l = run_groups(&sha, rids, par, dispatch)?;
    let sh: &Shape = &*sha;
    let ghost s = *sh;
    proof {
        assert(s.keys@.len() == 0);
        assert(s.ng == 1);
    }
    let CList { pos, cnt, acc, nn } = l;
    proof {
        lemma_exact_ent(s, iv, 0, rs.n as int, pos@, cnt@, acc@, nn@);
    }
    let nag = sh.na;
    let nl1: usize = if sh.vc { nag } else { 0 };
    let ghost n = rs.n as int;
    let (c1, a1, n1) = if pos.len() == 1 {
        proof {
            assert(pos@[0] == 0usize);
            assert(cells_at(s, iv, 0, n, cnt@, acc@, nn@, 0, 0));
        }
        (cnt, acc, nn)
    } else if pos.len() == 0 {
        let c1 = zero_i64(1);
        let a1 = zero_i128(nag);
        let n1 = zero_i64(nl1);
        proof {
            lemma_gcount_nonneg(s, iv, 0, 0, n);
            if gcount(s, iv, 0, 0, n) > 0 {
                assert(listed(pos@, 0, 0));
            }
            lemma_cix(1, nag as int);
            assert forall|j: int| 0 <= j < s.na implies #[trigger] a1@[cix(0, j, s.na as int)] as int == gacc(s, iv, j, 0, 0, n) by {
                lemma_gzero(s, iv, j, 0, 0, n);
            }
            if s.vc {
                assert forall|j: int| 0 <= j < s.na implies #[trigger] n1@[cix(0, j, s.na as int)] as int == gnn(s, iv, j, 0, 0, n) by {
                    lemma_gzero(s, iv, j, 0, 0, n);
                }
            }
            assert(cells_at(s, iv, 0, n, c1@, a1@, n1@, 0, 0));
        }
        (c1, a1, n1)
    } else {
        return None;
    };
    proof {
        assert(c1@.len() == 1);
        assert(a1@.len() == 1 * s.na);
        assert(n1@.len() == nnlen(s, 1));
    }
    let ghost (c1v, a1v, n1v) = (c1@, a1@, n1@);
    let acc = build_accs(sh, c1, a1, n1)?;
    let ghost args = args_of(db, c, rows, av);
    let ghost fin = one_col(args, n);
    proof {
        lemma_agg_cells(db, env, &rs, s, kouts@, kv, av, c1v, a1v, n1v, &acc);
    }
    let na = aggs.len();
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::new();
    let mut j: usize = 0;
    while j < na
        invariant
            j <= na,
            na == aggs@.len(),
            av.len() == na,
            acc.ng == 1,
            acc.na == na,
            accs_inv(&acc, av, fin),
            av == view_aggs(aggs@),
            fin == one_col(args, n),
            cols@.len() == j,
            forall|q: int| 0 <= q < j ==> (#[trigger] cols@[q])@.len() == 1
                && agg_value(av[q], fin(0, q)) == Ok::<Val, SqlError>(cols@[q]@[0]@) && sval_ok(cols@[q]@[0]),
        decreases na - j,
    {
        let v = cell_final(&acc, aggs, 0, j, Ghost(fin))?;
        let mut col: Vec<SVal<'a>> = Vec::new();
        col.push(v);
        cols.push(col);
        j = j + 1;
    }
    let out = MRel { width: na, len: 1, cols };
    proof {
        lemma_accs_order_free(&acc, av, fin, 0);
        lemma_agg_out(db, c, rows, input, av, args, &out);
    }
    Some(out)
}

// =========================================================================================== keys of the groups passing a HAVING comparison

/// A HAVING comparison of aggregate `j` with the constant `c`: `agg op c` (`c op agg` when `flip`).
#[derive(Clone, Copy)]
pub struct HavingCmp<'c> {
    pub j: usize,
    pub op: CmpOp,
    pub c: SVal<'c>,
    pub flip: bool,
}

pub open spec fn hv_truth<'c>(h: HavingCmp<'c>, v: Val) -> Result<Truth, SqlError> {
    if h.flip { cmp_truth(h.op, h.c@, v) } else { cmp_truth(h.op, v, h.c@) }
}

/// The outcome of the optional HAVING comparison on a group row (keys first, `nk` of them; none: `True`).
pub open spec fn hv_pass<'c>(hv: Option<HavingCmp<'c>>, nk: int, row: Row) -> Result<Truth, SqlError> {
    match hv {
        None => Ok(Truth::True),
        Some(h) => hv_truth(h, row[nk + h.j]),
    }
}

pub open spec fn key_has(vals: Seq<i64>, x: int) -> bool {
    exists|i: int| 0 <= i < vals.len() && #[trigger] vals[i] as int == x
}

pub open spec fn row_passes<'c>(rows: Seq<Row>, nk: int, p: int, hv: Option<HavingCmp<'c>>, g: int, x: int) -> bool {
    &&& 0 <= g < rows.len()
    &&& hv_pass(hv, nk, rows[g]) == Ok::<Truth, SqlError>(Truth::True)
    &&& rows[g][p] == Val::Int(x)
}

pub open spec fn some_passes<'c>(rows: Seq<Row>, nk: int, p: int, hv: Option<HavingCmp<'c>>, x: int) -> bool {
    exists|g: int| #[trigger] row_passes(rows, nk, p, hv, g, x)
}

/// The group rows (width `w`) have a total comparison, and `vals` are exactly the (integer) values of key `p` of
/// the rows passing it.
pub open spec fn key_set_ok<'c>(rows: Seq<Row>, w: int, nk: int, p: int, hv: Option<HavingCmp<'c>>, vals: Seq<i64>) -> bool {
    &&& forall|g: int| 0 <= g < rows.len() ==> (#[trigger] rows[g]).len() == w && hv_pass(hv, nk, rows[g]) is Ok
    &&& forall|g: int| 0 <= g < rows.len() && hv_pass(hv, nk, #[trigger] rows[g]) == Ok::<Truth, SqlError>(Truth::True) ==>
            rows[g][p] is Int && key_has(vals, rows[g][p]->Int_0)
    &&& forall|i: int| 0 <= i < vals.len() ==> some_passes(rows, nk, p, hv, #[trigger] vals[i] as int)
}

proof fn lemma_key_set_bag<'c>(rows: Seq<Row>, mrows: Seq<Row>, w: int, nk: int, p: int, hv: Option<HavingCmp<'c>>, vals: Seq<i64>)
    requires
        rows.to_multiset() == mrows.to_multiset(),
        key_set_ok(mrows, w, nk, p, hv, vals),
    ensures
        key_set_ok(rows, w, nk, p, hv, vals),
{
    assert forall|g: int| 0 <= g < rows.len() implies (#[trigger] rows[g]).len() == w && hv_pass(hv, nk, rows[g]) is Ok
        && (hv_pass(hv, nk, rows[g]) == Ok::<Truth, SqlError>(Truth::True) ==> rows[g][p] is Int && key_has(vals, rows[g][p]->Int_0)) by {
        let i = crate::engine_link::bag::lemma_bag_contains(mrows, rows, g);
        assert(mrows[i] == rows[g]);
    }
    assert forall|i: int| 0 <= i < vals.len() implies some_passes(rows, nk, p, hv, #[trigger] vals[i] as int) by {
        let x = vals[i] as int;
        assert(some_passes(mrows, nk, p, hv, x));
        let g = choose|g: int| #[trigger] row_passes(mrows, nk, p, hv, g, x);
        let j = crate::engine_link::bag::lemma_bag_contains(rows, mrows, g);
        assert(row_passes(rows, nk, p, hv, j, x));
    }
}

/// The value of an aggregate from its accumulators (`v` non-NULL arguments, or rows for COUNT(*); accumulated
/// value `s`), as `general_group_by::cell_final` (`None`: outside the representation or the value domain).
pub fn raw_final<'a>(agg: &EAgg, ty: NTy, op: u8, v: i64, s: i128, Ghost(c): Ghost<int>, Ghost(vs): Ghost<Seq<Val>>)
    -> (r: Option<SVal<'a>>)
    requires
        cellv(view_agg(*agg), ty, c, v as int, s as int, vs),
        agg_shape(view_agg(*agg), ty, op),
    ensures
        r matches Some(x) ==> agg_value(view_agg(*agg), vs) == Ok::<Val, SqlError>(x@) && sval_ok(x),
{
    match agg {
        EAgg::CountStar => Some(SVal::Int(v)),
        EAgg::Count(_) => Some(SVal::Int(v)),
        EAgg::Sum { kind, arg } => {
            if v == 0 {
                return Some(SVal::Null);
            }
            match kind {
                NumKind::Int4 => {
                    if s >= -0x8000_0000_0000_0000i128 && s <= 0x7fff_ffff_ffff_ffffi128 {
                        Some(SVal::Int(s as i64))
                    } else {
                        None
                    }
                },
                NumKind::Int8 => {
                    proof {
                        lemma_num_in_range_small(s as int, 0);
                    }
                    Some(SVal::Num(s, 0))
                },
                NumKind::Numeric => {
                    let sc: u32 = match ty {
                        NTy::Int => 0,
                        NTy::Num(x) => x,
                    };
                    proof {
                        lemma_num_in_range_small(s as int, sc as nat);
                    }
                    Some(SVal::Num(s, sc))
                },
            }
        },
        EAgg::Avg { kind, arg } => {
            if v == 0 {
                return Some(SVal::Null);
            }
            let ds: u32 = match kind {
                NumKind::Numeric => match ty {
                    NTy::Int => 0,
                    NTy::Num(x) => x,
                },
                _ => 0,
            };
            proof {
                lemma_num_in_range_small(s as int, ds as nat);
                assert((v as i128) as int == v as int);
            }
            match crate::exec::fns::div::num_div_exec(s, ds, v as i128, 0) {
                Ok(Ok(ev)) => match scalar_from_eval(&ev) {
                    Some(sv) => if is_ts(sv) { None } else { Some(sv) },
                    None => None,
                },
                _ => None,
            }
        },
        EAgg::Min(_) => ext_val(op, ty, v, s),
        EAgg::Max(_) => ext_val(op, ty, v, s),
        EAgg::DistinctAgg(_) => None,
    }
}

/// An aggregate over values whose accumulators are known is order-free (MIN / MAX values carry one type tag).
pub proof fn lemma_cellv_order_free(a: Agg, ty: NTy, op: u8, c: int, v: int, s: int, vs: Seq<Val>)
    requires cellv(a, ty, c, v, s, vs), agg_shape(a, ty, op),
    ensures agg_order_free(a, vs),
{
    match a {
        Agg::Min(_) | Agg::Max(_) => {
            lemma_tagged_exact(vs, ty_tag(ty));
            match ty {
                NTy::Int => {},
                NTy::Num(_) => {},
            }
            lemma_tagged_ordered(vs, ty_tag(ty));
        },
        _ => {},
    }
}

/// Entry `o` of the list: the accumulators of every aggregate are those of the values `f(o, j)`.
#[verifier::opaque]
pub open spec fn grp_cells(sh: Shape, av: Seq<Agg>, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>,
    f: spec_fn(int, int) -> Seq<Val>, o: int) -> bool {
    forall|j: int| 0 <= j < sh.na ==> #[trigger] cellv(av[j], sh.tys@[j], cnt[o] as int, vcount(sh, cnt, nn, o, j),
        acc[cix(o, j, sh.na as int)] as int, f(o, j))
}

pub open spec fn grp_aggs(av: Seq<Agg>, f: spec_fn(int, int) -> Seq<Val>, o: int) -> Row {
    Seq::new(av.len(), |j: int| agg_value(av[j], f(o, j))->Ok_0)
}

pub open spec fn grp_ok(av: Seq<Agg>, f: spec_fn(int, int) -> Seq<Val>, o: int) -> bool {
    forall|j: int| 0 <= j < av.len() ==> #[trigger] agg_value(av[j], f(o, j)) is Ok
}

/// The output row of entry `o`: its key row, then its aggregate values.
pub open spec fn grp_row(sh: Shape, kouts: Seq<KeyOut>, pos: Seq<usize>, av: Seq<Agg>, f: spec_fn(int, int) -> Seq<Val>,
    o: int) -> Row {
    kdec(sh, kouts, pos[o] as int) + grp_aggs(av, f, o)
}

pub open spec fn grp_rows(sh: Shape, kouts: Seq<KeyOut>, pos: Seq<usize>, av: Seq<Agg>, f: spec_fn(int, int) -> Seq<Val>) -> Seq<Row> {
    Seq::new(pos.len(), |o: int| grp_row(sh, kouts, pos, av, f, o))
}

fn cell_value<'a>(sh: &Shape, aggs: &'a Vec<EAgg>, cnt: &Vec<i64>, acc: &Vec<i128>, nn: &Vec<i64>, o: usize, j: usize,
    Ghost(f): Ghost<spec_fn(int, int) -> Seq<Val>>) -> (r: Option<SVal<'a>>)
    requires
        shape_wf(*sh),
        aggs@.len() == sh.na,
        o < cnt@.len(),
        j < sh.na,
        acc@.len() == cnt@.len() * sh.na,
        nn@.len() == nnlen(*sh, cnt@.len() as int),
        agg_shape(view_aggs(aggs@)[j as int], sh.tys@[j as int], sh.ops@[j as int]),
        cellv(view_aggs(aggs@)[j as int], sh.tys@[j as int], cnt@[o as int] as int, vcount(*sh, cnt@, nn@, o as int, j as int),
            acc@[cix(o as int, j as int, sh.na as int)] as int, f(o as int, j as int)),
    ensures
        r matches Some(v) ==> agg_value(view_aggs(aggs@)[j as int], f(o as int, j as int)) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    let na = sh.na;
    let total = acc.len();
    proof {
        lemma_view_aggs_index(aggs@);
        lemma_grid(o as int, j as int, na as int, cnt@.len() as int);
        assert(cix(o as int, j as int, na as int) == o * na + j);
    }
    let x = o * na + j;
    let vc: i64 = if sh.vc { nn[x] } else { cnt[o] };
    let s = acc[x];
    raw_final(&aggs[j], sh.tys[j], sh.ops[j], vc, s, Ghost(cnt@[o as int] as int), Ghost(f(o as int, j as int)))
}

pub open spec fn cells_all(sh: Shape, av: Seq<Agg>, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>,
    f: spec_fn(int, int) -> Seq<Val>, m: int) -> bool {
    forall|o: int, j: int| 0 <= o < m && 0 <= j < sh.na ==> #[trigger] cellv(av[j], sh.tys@[j], cnt[o] as int,
        vcount(sh, cnt, nn, o, j), acc[cix(o, j, sh.na as int)] as int, f(o, j))
}

/// The aggregate columns of the entries appended to the `nk` key columns `cols`, every value computed directly from
/// the entries' accumulators (`cell_value`, no general_group_by.rs accumulators). `false`: a value outside the representation.
pub fn agg_columns<'a>(sh: &Shape, aggs: &'a Vec<EAgg>, cnt: &Vec<i64>, acc: &Vec<i128>, nn: &Vec<i64>,
    cols: &mut Vec<Vec<SVal<'a>>>, nk: usize, Ghost(f): Ghost<spec_fn(int, int) -> Seq<Val>>) -> (ok: bool)
    requires
        shape_wf(*sh),
        aggs@.len() == sh.na,
        acc@.len() == cnt@.len() * sh.na,
        nn@.len() == nnlen(*sh, cnt@.len() as int),
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(view_aggs(aggs@)[j], sh.tys@[j], sh.ops@[j]),
        cells_all(*sh, view_aggs(aggs@), cnt@, acc@, nn@, f, cnt@.len() as int),
        old(cols)@.len() == nk,
    ensures
        ok ==> {
            &&& final(cols)@.len() == nk + sh.na
            &&& forall|q: int| 0 <= q < nk ==> #[trigger] final(cols)@[q] == old(cols)@[q]
            &&& forall|q: int| 0 <= q < sh.na ==> (#[trigger] final(cols)@[nk + q])@.len() == cnt@.len()
            &&& forall|q: int, o: int| 0 <= q < sh.na && 0 <= o < cnt@.len() ==>
                agg_value(view_aggs(aggs@)[q], f(o, q)) == Ok::<Val, SqlError>((#[trigger] final(cols)@[nk + q]@[o])@)
                && sval_ok(final(cols)@[nk + q]@[o])
        },
{
    let ghost av = view_aggs(aggs@);
    let ghost c0 = cols@;
    let na = aggs.len();
    let m = cnt.len();
    let mut j: usize = 0;
    while j < na
        invariant
            shape_wf(*sh),
            na == aggs@.len(),
            na == sh.na,
            av == view_aggs(aggs@),
            m == cnt@.len(),
            acc@.len() == cnt@.len() * sh.na,
            nn@.len() == nnlen(*sh, cnt@.len() as int),
            forall|j2: int| 0 <= j2 < sh.na ==> #[trigger] agg_shape(av[j2], sh.tys@[j2], sh.ops@[j2]),
            cells_all(*sh, av, cnt@, acc@, nn@, f, m as int),
            j <= na,
            cols@.len() == nk + j,
            forall|q: int| 0 <= q < nk ==> #[trigger] cols@[q] == c0[q],
            forall|q: int| 0 <= q < j ==> (#[trigger] cols@[nk + q])@.len() == m,
            forall|q: int, o: int| 0 <= q < j && 0 <= o < m ==>
                agg_value(av[q], f(o, q)) == Ok::<Val, SqlError>((#[trigger] cols@[nk + q]@[o])@) && sval_ok(cols@[nk + q]@[o]),
        decreases na - j,
    {
        let mut col: Vec<SVal<'a>> = Vec::with_capacity(m);
        let mut o: usize = 0;
        while o < m
            invariant
                shape_wf(*sh),
                na == aggs@.len(),
                na == sh.na,
                av == view_aggs(aggs@),
                m == cnt@.len(),
                acc@.len() == cnt@.len() * sh.na,
                nn@.len() == nnlen(*sh, cnt@.len() as int),
                agg_shape(av[j as int], sh.tys@[j as int], sh.ops@[j as int]),
                cells_all(*sh, av, cnt@, acc@, nn@, f, m as int),
                j < na,
                o <= m,
                col@.len() == o,
                forall|o2: int| 0 <= o2 < o ==> agg_value(av[j as int], f(o2, j as int)) == Ok::<Val, SqlError>((#[trigger] col@[o2])@)
                    && sval_ok(col@[o2]),
            decreases m - o,
        {
            proof {
                assert(cellv(av[j as int], sh.tys@[j as int], cnt@[o as int] as int, vcount(*sh, cnt@, nn@, o as int, j as int),
                    acc@[cix(o as int, j as int, sh.na as int)] as int, f(o as int, j as int)));
            }
            let v = match cell_value(sh, aggs, cnt, acc, nn, o, j, Ghost(f)) {
                Some(v) => v,
                None => {
                    return false;
                },
            };
            col.push(v);
            o = o + 1;
        }
        let ghost before = cols@;
        cols.push(col);
        proof {
            assert forall|q: int| 0 <= q < nk implies #[trigger] cols@[q] == c0[q] by {
                assert(cols@[q] == before[q]);
            }
            assert forall|q: int| 0 <= q < j + 1 implies (#[trigger] cols@[nk + q])@.len() == m by {
                if q < j {
                    assert(cols@[nk + q] == before[nk + q]);
                }
            }
            assert forall|q: int, o2: int| 0 <= q < j + 1 && 0 <= o2 < m implies
                agg_value(av[q], f(o2, q)) == Ok::<Val, SqlError>((#[trigger] cols@[nk + q]@[o2])@) && sval_ok(cols@[nk + q]@[o2]) by {
                if q < j {
                    assert(cols@[nk + q] == before[nk + q]);
                }
            }
        }
        j = j + 1;
    }
    true
}

pub proof fn lemma_cells_order_free(sh: Shape, av: Seq<Agg>, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>,
    f: spec_fn(int, int) -> Seq<Val>, m: int, o: int)
    requires
        cells_all(sh, av, cnt, acc, nn, f, m),
        0 <= o < m,
        av.len() == sh.na,
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(av[j], sh.tys@[j], sh.ops@[j]),
    ensures forall|j: int| 0 <= j < av.len() ==> #[trigger] agg_order_free(av[j], f(o, j)),
{
    assert forall|j: int| 0 <= j < av.len() implies #[trigger] agg_order_free(av[j], f(o, j)) by {
        assert(agg_shape(av[j], sh.tys@[j], sh.ops@[j]));
        assert(cellv(av[j], sh.tys@[j], cnt[o] as int, vcount(sh, cnt, nn, o, j), acc[cix(o, j, sh.na as int)] as int, f(o, j)));
        lemma_cellv_order_free(av[j], sh.tys@[j], sh.ops@[j], cnt[o] as int, vcount(sh, cnt, nn, o, j),
            acc[cix(o, j, sh.na as int)] as int, f(o, j));
    }
}

/// Entry `o` of the list: every aggregate's value, the comparison on its row, and (when it passes) the integer
/// value of key `p`. `Some(None)`: the row does not pass; `None`: a value outside the representation, an error of
/// the comparison, or a passing key that is NULL or not an integer.
#[verifier::spinoff_prover]
fn group_pass<'a, 'c>(sh: &Shape, kouts: &Vec<KeyOut>, aggs: &'a Vec<EAgg>, hv: &Option<HavingCmp<'c>>, cnt: &Vec<i64>,
    acc: &Vec<i128>, nn: &Vec<i64>, pos: &Vec<usize>, o: usize, p: usize, Ghost(f): Ghost<spec_fn(int, int) -> Seq<Val>>)
    -> (r: Option<Option<i64>>)
    requires
        shape_wf(*sh),
        kouts@.len() == sh.keys@.len(),
        forall|q: int| 0 <= q < sh.keys@.len() ==> keyout_wf(#[trigger] kouts@[q], vrad(*sh, q)),
        aggs@.len() == sh.na,
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(view_aggs(aggs@)[j], sh.tys@[j], sh.ops@[j]),
        cnt@.len() == pos@.len(),
        acc@.len() == pos@.len() * sh.na,
        nn@.len() == nnlen(*sh, pos@.len() as int),
        o < pos@.len(),
        pos@[o as int] < sh.ng,
        p < sh.keys@.len(),
        grp_cells(*sh, view_aggs(aggs@), cnt@, acc@, nn@, f, o as int),
        hv matches Some(h) ==> h.j < sh.na,
    ensures
        r matches Some(res) ==> {
            let av = view_aggs(aggs@);
            let row = grp_row(*sh, kouts@, pos@, av, f, o as int);
            &&& grp_ok(av, f, o as int)
            &&& hv_pass(*hv, sh.keys@.len() as int, row) is Ok
            &&& (res is Some) == (hv_pass(*hv, sh.keys@.len() as int, row) == Ok::<Truth, SqlError>(Truth::True))
            &&& (res matches Some(x) ==> row[p as int] == Val::Int(x as int))
        },
{
    let ghost s = *sh;
    let ghost av = view_aggs(aggs@);
    let ghost nk = s.keys@.len() as int;
    let ghost row = grp_row(s, kouts@, pos@, av, f, o as int);
    proof {
        lemma_view_aggs_index(aggs@);
        assert(row.len() == nk + av.len());
    }
    let na = sh.na;
    let mut hval: SVal<'a> = SVal::Null;
    let mut j: usize = 0;
    while j < na
        invariant
            s == *sh,
            shape_wf(s),
            av == view_aggs(aggs@),
            av.len() == na,
            na == s.na,
            aggs@.len() == na,
            forall|j2: int| 0 <= j2 < s.na ==> #[trigger] agg_shape(av[j2], s.tys@[j2], s.ops@[j2]),
            cnt@.len() == pos@.len(),
            acc@.len() == pos@.len() * s.na,
            nn@.len() == nnlen(s, pos@.len() as int),
            o < pos@.len(),
            grp_cells(s, av, cnt@, acc@, nn@, f, o as int),
            j <= na,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] agg_value(av[j2], f(o as int, j2)) is Ok,
            *hv matches Some(h) ==> (h.j < j ==> agg_value(av[h.j as int], f(o as int, h.j as int)) == Ok::<Val, SqlError>(hval@)),
        decreases na - j,
    {
        proof {
            reveal(grp_cells);
            assert(cellv(av[j as int], s.tys@[j as int], cnt@[o as int] as int, vcount(s, cnt@, nn@, o as int, j as int),
                acc@[cix(o as int, j as int, s.na as int)] as int, f(o as int, j as int)));
            assert(agg_shape(av[j as int], s.tys@[j as int], s.ops@[j as int]));
        }
        let v = cell_value(sh, aggs, cnt, acc, nn, o, j, Ghost(f))?;
        match hv {
            Some(h) => {
                if h.j == j {
                    hval = v;
                }
            },
            None => {},
        }
        j = j + 1;
    }
    proof {
        assert forall|j2: int| 0 <= j2 < av.len() implies row[nk + j2] == agg_value(av[j2], f(o as int, j2))->Ok_0 by {
            assert(row[nk + j2] == grp_aggs(av, f, o as int)[j2]);
        }
    }
    let pass = match hv {
        None => true,
        Some(h) => {
            let t = if h.flip { cmp_truth_sval(h.op, h.c, hval) } else { cmp_truth_sval(h.op, hval, h.c) };
            match t {
                Ok(Truth::True) => true,
                Ok(_) => false,
                Err(_) => { return None; },
            }
        },
    };
    if !pass {
        return Some(None);
    }
    let nkx = sh.keys.len();
    let i = pos[o];
    proof {
        assert(rads(s) == s.radix@.map_values(|x: usize| x as int));
    }
    let d = dec_digit(&sh.radix, i, p, Ghost(nkx as int));
    proof {
        assert(rads(s)[p as int] == s.radix@[p as int] as int);
        assert(keyout_wf(kouts@[p as int], vrad(s, p as int)));
        lemma_radix_bound(s, p as int);
    }
    if sh.knul[p] && d == sh.radix[p] - 1 {
        return None;
    }
    let kv = keyval_exec(&kouts[p], d, Ghost(vrad(s, p as int)));
    match kv {
        SVal::Int(x) => {
            proof {
                assert(row[p as int] == kdec(s, kouts@, i as int)[p as int]);
            }
            Some(Some(x))
        },
        _ => None,
    }
}

/// After the first `o` entries: every aggregate has a value and the comparison is total on their rows, and `vals`
/// are exactly the keys `p` of those passing it.
#[verifier::opaque]
pub open spec fn vals_inv<'c>(rows: Seq<Row>, av: Seq<Agg>, f: spec_fn(int, int) -> Seq<Val>, hv: Option<HavingCmp<'c>>,
    nk: int, p: int, o: int, vals: Seq<i64>) -> bool {
    &&& forall|o2: int| 0 <= o2 < o ==> #[trigger] grp_ok(av, f, o2) && hv_pass(hv, nk, rows[o2]) is Ok
    &&& forall|o2: int| 0 <= o2 < o && hv_pass(hv, nk, #[trigger] rows[o2]) == Ok::<Truth, SqlError>(Truth::True) ==>
            rows[o2][p] is Int && key_has(vals, rows[o2][p]->Int_0)
    &&& forall|i: int| 0 <= i < vals.len() ==> passes_before(rows, nk, p, hv, o, #[trigger] vals[i] as int)
}

pub open spec fn passes_before<'c>(rows: Seq<Row>, nk: int, p: int, hv: Option<HavingCmp<'c>>, o: int, x: int) -> bool {
    exists|g: int| 0 <= g < o && #[trigger] row_passes(rows, nk, p, hv, g, x)
}

#[verifier::spinoff_prover]
pub proof fn lemma_vals_step<'c>(rows: Seq<Row>, av: Seq<Agg>, f: spec_fn(int, int) -> Seq<Val>, hv: Option<HavingCmp<'c>>,
    nk: int, p: int, o: int, v0: Seq<i64>, vals: Seq<i64>, res: Option<i64>)
    requires
        0 <= o < rows.len(),
        vals_inv(rows, av, f, hv, nk, p, o, v0),
        grp_ok(av, f, o),
        hv_pass(hv, nk, rows[o]) is Ok,
        (res is Some) == (hv_pass(hv, nk, rows[o]) == Ok::<Truth, SqlError>(Truth::True)),
        res matches Some(x) ==> rows[o][p] == Val::Int(x as int) && vals == v0.push(x),
        res is None ==> vals == v0,
    ensures
        vals_inv(rows, av, f, hv, nk, p, o + 1, vals),
{
    reveal(vals_inv);
    assert forall|o2: int| 0 <= o2 < o + 1 implies #[trigger] grp_ok(av, f, o2) && hv_pass(hv, nk, rows[o2]) is Ok by {
        if o2 < o {
            assert(grp_ok(av, f, o2));
        }
    }
    assert forall|o2: int| 0 <= o2 < o + 1 && hv_pass(hv, nk, #[trigger] rows[o2]) == Ok::<Truth, SqlError>(Truth::True) implies
        rows[o2][p] is Int && key_has(vals, rows[o2][p]->Int_0) by {
        if o2 < o {
            assert(key_has(v0, rows[o2][p]->Int_0));
            let i = choose|i: int| 0 <= i < v0.len() && #[trigger] v0[i] as int == rows[o2][p]->Int_0;
            assert(vals[i] == v0[i]);
            assert(vals[i] as int == rows[o2][p]->Int_0);
        } else {
            let x = res->Some_0;
            assert(vals[vals.len() - 1] == x);
            assert(vals[vals.len() - 1] as int == rows[o2][p]->Int_0);
        }
    }
    assert forall|i: int| 0 <= i < vals.len() implies passes_before(rows, nk, p, hv, o + 1, #[trigger] vals[i] as int) by {
        if i < v0.len() {
            assert(vals[i] == v0[i]);
            assert(passes_before(rows, nk, p, hv, o, v0[i] as int));
            let o2 = choose|o2: int| 0 <= o2 < o && #[trigger] row_passes(rows, nk, p, hv, o2, v0[i] as int);
            assert(row_passes(rows, nk, p, hv, o2, vals[i] as int));
        } else {
            assert(row_passes(rows, nk, p, hv, o, vals[i] as int));
        }
    }
    assert(forall|o2: int| 0 <= o2 < o + 1 ==> #[trigger] grp_ok(av, f, o2) && hv_pass(hv, nk, rows[o2]) is Ok);
    assert(forall|o2: int| 0 <= o2 < o + 1 && hv_pass(hv, nk, #[trigger] rows[o2]) == Ok::<Truth, SqlError>(Truth::True) ==>
            rows[o2][p] is Int && key_has(vals, rows[o2][p]->Int_0));
    assert(forall|i: int| 0 <= i < vals.len() ==> passes_before(rows, nk, p, hv, o + 1, #[trigger] vals[i] as int));
}

pub proof fn lemma_having_prep<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, s: Shape, kouts: Seq<KeyOut>,
    kv: Seq<Expr>, av: Seq<Agg>, pv: Seq<usize>, cv: Seq<i64>, avv: Seq<i128>, nv: Seq<i64>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        shape_wf(s),
        s.n == rs.n,
        binds(db, env, s, kouts, kv, av),
        cmp_exact(s, idv(rs.ids@), 0, rs.n as int, pv, cv, avv, nv),
        av.len() == s.na,
    ensures
        ({
            let c = svals_view(env.ctx@);
            let rows = src_rows(db, env.inputs@, rs);
            let n = rs.n as int;
            let ks = keys_of(db, c, rows, kv, av);
            let args = gargs_of(db, c, rows, kv, av);
            let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
            let f = gcol_of(ks, args, outkeys, n);
            &&& ent_ok(s, idv(rs.ids@), 0, n, pv, cv, avv, nv)
            &&& forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
            &&& rows_tagged(ks, rows.len() as int, ktags(kouts))
            &&& ktags(kouts).len() == kv.len()
            &&& outkeys.no_duplicates()
            &&& forall|o: int| 0 <= o < outkeys.len() ==> ks.contains(#[trigger] outkeys[o])
            &&& forall|q: int| 0 <= q < rows.len() ==> outkeys.contains(#[trigger] ks[q])
            &&& forall|j: int| 0 <= j < s.na ==> #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j])
            &&& forall|p2: int| 0 <= p2 < s.keys@.len() ==> keyout_wf(#[trigger] kouts[p2], vrad(s, p2))
            &&& forall|o: int| 0 <= o < pv.len() ==> #[trigger] grp_cells(s, av, cv, avv, nv, f, o)
        }),
{
    let c = svals_view(env.ctx@);
    let rows = src_rows(db, env.inputs@, rs);
    let iv = idv(rs.ids@);
    let n = rs.n as int;
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
    let f = gcol_of(ks, args, outkeys, n);
    lemma_exact_ent(s, iv, 0, n, pv, cv, avv, nv);
    lemma_rows_facts(db, env, rs, s, kouts, kv, av);
    lemma_binds_inj(db, env, s, kouts, kv, av);
    lemma_group_keys(s, kouts, iv, ks, n, pv, cv, avv, nv, outkeys);
    assert forall|j: int| 0 <= j < s.na implies #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]) by {
        assert(agg_bound(db, env, av[j], s.exprs@[j], s.tys@[j], s.ops@[j], s.anul@[j]));
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] args[q] == arow(s, rtup(iv, q)) by {}
    lemma_cells(s, iv, ks, args, outkeys, pv, cv, avv, nv, av, n);
    assert forall|p2: int| 0 <= p2 < s.keys@.len() implies keyout_wf(#[trigger] kouts[p2], vrad(s, p2)) by {
        assert(key_bound(db, env, kv[p2], s.keys@[p2], kouts[p2], vrad(s, p2)));
    }
    assert forall|o: int| 0 <= o < pv.len() implies #[trigger] grp_cells(s, av, cv, avv, nv, f, o) by {
        reveal(grp_cells);
    }
}

proof fn lemma_grp_agg_rows(ks: Seq<Row>, args: Seq<Row>, outkeys: Seq<Row>, n: int, av: Seq<Agg>)
    requires
        ks.len() == n,
        args.len() == n,
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] grp_ok(av, gcol_of(ks, args, outkeys, n), o),
    ensures
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] agg_row(av, group_members(ks, args, outkeys[o]))
            == Ok::<Row, SqlError>(grp_aggs(av, gcol_of(ks, args, outkeys, n), o)),
{
    let f = gcol_of(ks, args, outkeys, n);
    assert(ks.take(n) =~= ks);
    assert(args.take(n) =~= args);
    assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] agg_row(av, group_members(ks, args, outkeys[o]))
        == Ok::<Row, SqlError>(grp_aggs(av, f, o)) by {
        assert(grp_ok(av, f, o));
        let mg = group_members(ks, args, outkeys[o]);
        let vr = agg_value_results(av, mg);
        let ar = grp_aggs(av, f, o);
        assert forall|j: int| 0 <= j < vr.len() implies #[trigger] vr[j] == Ok::<Val, SqlError>(ar[j]) by {
            assert(f(o, j) == column(mg, j));
            assert(agg_value(av[j], f(o, j)) is Ok);
        }
        lemma_collect_all(vr, ar);
        crate::bridge::collect::lemma_collect_pointwise::<Val>();
        assert(agg_row(av, mg) == collect(vr));
    }
}

proof fn lemma_grp_order_free(s: Shape, ks: Seq<Row>, args: Seq<Row>, outkeys: Seq<Row>, n: int, av: Seq<Agg>,
    cv: Seq<i64>, avv: Seq<i128>, nv: Seq<i64>)
    requires
        ks.len() == n,
        args.len() == n,
        av.len() == s.na,
        forall|j: int| 0 <= j < s.na ==> #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]),
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] grp_cells(s, av, cv, avv, nv, gcol_of(ks, args, outkeys, n), o),
    ensures
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] aggs_order_free(av, group_members(ks, args, outkeys[o])),
{
    let f = gcol_of(ks, args, outkeys, n);
    assert(ks.take(n) =~= ks);
    assert(args.take(n) =~= args);
    reveal(grp_cells);
    assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] aggs_order_free(av, group_members(ks, args, outkeys[o])) by {
        let mg = group_members(ks, args, outkeys[o]);
        assert(grp_cells(s, av, cv, avv, nv, f, o));
        assert forall|j: int| 0 <= j < av.len() implies #[trigger] agg_order_free(av[j], column(mg, j)) by {
            assert(f(o, j) == column(mg, j));
            assert(cellv(av[j], s.tys@[j], cv[o] as int, vcount(s, cv, nv, o, j), avv[cix(o, j, s.na as int)] as int, f(o, j)));
            lemma_cellv_order_free(av[j], s.tys@[j], s.ops@[j], cv[o] as int, vcount(s, cv, nv, o, j),
                avv[cix(o, j, s.na as int)] as int, f(o, j));
        }
    }
}

proof fn lemma_vals_final<'c>(mrows: Seq<Row>, av: Seq<Agg>, f: spec_fn(int, int) -> Seq<Val>, hv: Option<HavingCmp<'c>>,
    nk: int, p: int, vals: Seq<i64>, w: int)
    requires
        vals_inv(mrows, av, f, hv, nk, p, mrows.len() as int, vals),
        forall|g: int| 0 <= g < mrows.len() ==> (#[trigger] mrows[g]).len() == w,
    ensures
        key_set_ok(mrows, w, nk, p, hv, vals),
{
    reveal(vals_inv);
    let m = mrows.len() as int;
    assert forall|g: int| 0 <= g < mrows.len() implies (#[trigger] mrows[g]).len() == w && hv_pass(hv, nk, mrows[g]) is Ok by {
        assert(grp_ok(av, f, g));
    }
    assert forall|i: int| 0 <= i < vals.len() implies some_passes(mrows, nk, p, hv, #[trigger] vals[i] as int) by {
        assert(passes_before(mrows, nk, p, hv, m, vals[i] as int));
        let o2 = choose|o2: int| 0 <= o2 < m && #[trigger] row_passes(mrows, nk, p, hv, o2, vals[i] as int);
    }
}

pub proof fn lemma_having_out<'c>(db: Database, c: Row, rows: Seq<Row>, input: Query, kv: Seq<Expr>, av: Seq<Agg>,
    s: Shape, kouts: Seq<KeyOut>, pv: Seq<usize>, cv: Seq<i64>, avv: Seq<i128>, nv: Seq<i64>, n: int,
    hv: Option<HavingCmp<'c>>, p: int, vals: Seq<i64>)
    requires
        bag_ok(db, c, input, rows),
        n == rows.len(),
        kv.len() == s.keys@.len(),
        av.len() == s.na,
        0 <= p < kv.len(),
        ({
            let ks = keys_of(db, c, rows, kv, av);
            let args = gargs_of(db, c, rows, kv, av);
            let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
            let f = gcol_of(ks, args, outkeys, n);
            &&& forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
            &&& rows_tagged(ks, rows.len() as int, ktags(kouts))
            &&& ktags(kouts).len() == kv.len()
            &&& outkeys.no_duplicates()
            &&& forall|o: int| 0 <= o < outkeys.len() ==> ks.contains(#[trigger] outkeys[o])
            &&& forall|q: int| 0 <= q < rows.len() ==> outkeys.contains(#[trigger] ks[q])
            &&& forall|j: int| 0 <= j < s.na ==> #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j])
            &&& forall|o: int| 0 <= o < pv.len() ==> #[trigger] grp_cells(s, av, cv, avv, nv, f, o)
            &&& vals_inv(grp_rows(s, kouts, pv, av, f), av, f, hv, kv.len() as int, p, pv.len() as int, vals)
        }),
    ensures
        ({
            let gq = Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) };
            &&& eval_query(db, c, gq) is Ok
            &&& key_set_ok(eval_query(db, c, gq)->Ok_0, (kv.len() + av.len()) as int, kv.len() as int, p, hv, vals)
        }),
{
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
    let f = gcol_of(ks, args, outkeys, n);
    let m = pv.len() as int;
    let nk = kv.len() as int;
    let mrows = grp_rows(s, kouts, pv, av, f);
    let aggrows = Seq::new(m as nat, |o2: int| grp_aggs(av, f, o2));
    assert forall|o2: int| 0 <= o2 < outkeys.len() implies #[trigger] grp_ok(av, f, o2) by {
        reveal(vals_inv);
        assert(grp_ok(av, f, o2));
    }
    lemma_grp_agg_rows(ks, args, outkeys, n, av);
    lemma_grp_order_free(s, ks, args, outkeys, n, av, cv, avv, nv);
    assert forall|o2: int| 0 <= o2 < outkeys.len() implies #[trigger] mrows[o2] == outkeys[o2] + aggrows[o2] by {}
    assert forall|o2: int| 0 <= o2 < outkeys.len() implies #[trigger] agg_row(av, group_members(ks, args, outkeys[o2]))
        == Ok::<Row, SqlError>(aggrows[o2]) by {
        assert(agg_row(av, group_members(ks, args, outkeys[o2])) == Ok::<Row, SqlError>(grp_aggs(av, f, o2)));
    }
    lemma_group_link(db, c, rows, input, kv, av, ktags(kouts), outkeys, aggrows, mrows);
    let gq = Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) };
    let canon = eval_query(db, c, gq)->Ok_0;
    let w = nk + av.len();
    assert forall|g: int| 0 <= g < mrows.len() implies (#[trigger] mrows[g]).len() == w by {
        assert(mrows[g] == outkeys[g] + aggrows[g]);
    }
    lemma_vals_final(mrows, av, f, hv, nk, p, vals, w);
    lemma_key_set_bag(canon, mrows, w, nk, p, hv, vals);
}

/// The values of key `p` of the groups of `GROUP BY keys` with `aggs` over the rows of the tuple list that pass
/// the optional HAVING comparison `hv` (on up to `workers` threads; the dense groups of `par_group_by`, every
/// group's aggregates computed from its accumulators, no output relation). `None` as for `par_group_by`, and also:
/// keys read by row id, an error of the comparison, or a passing key that is NULL or not an integer.
/// (The core of `par_having_keys_own`: over the id lists `rids` of the ghost tuple list `rs`, in the parallel context `par`.)
fn par_having_keys_core<'a, 'b, 'c>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, par: &Par, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, p: usize,
    hv: Option<HavingCmp<'c>>, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>)
    -> (r: Option<Vec<i64>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        shared_ok(par, rs.ids@),
        p < keys@.len(),
        hv matches Some(h) ==> h.j < aggs@.len(),
    ensures
        r matches Some(vals) ==> {
            let gq = Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) };
            &&& eval_query(db, svals_view(env.ctx@), gq) is Ok
            &&& key_set_ok(eval_query(db, svals_view(env.ctx@), gq)->Ok_0, (keys@.len() + aggs@.len()) as int, keys@.len() as int,
                    p as int, hv, vals@)
        },
{
    let ghost c = svals_view(env.ctx@);
    let ghost rows = src_rows(db, env.inputs@, &rs);
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
        lemma_ids_ok(db, env.inputs@, &rs);
    }
    let hasnull = null_scan(rids, rn, par, dispatch);
    let (shp, kouts, _ksrc, ident) = compile_shape2(env, rids, rn, Ghost(rs), keys, aggs, &hasnull, par, false, false, dispatch, Ghost(db))?;
    if !ident {
        return None;
    }
    let sha = Arc::new(shp);
    // the comparison decided on chunk tasks (lists in key order)
    match crate::agent::aggregation::dense::parallel_having::having_fast(env, Ghost(rs), keys, aggs, p, &hv, &sha, &kouts, par, dispatch, Ghost(db),
        Ghost(input)) {
        Some(v) => {
            return Some(v);
        },
        None => {},
    }
    let l = run_groups(&sha, rids, par, dispatch)?;
    let sh: &Shape = &*sha;
    let ghost s = *sh;
    let CList { pos, cnt, acc, nn } = l;
    let ghost (pv, cv, avv, nv) = (pos@, cnt@, acc@, nn@);
    let ghost n = rs.n as int;
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost args = gargs_of(db, c, rows, kv, av);
    let ghost outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts@, pv[o] as int));
    let ghost f = gcol_of(ks, args, outkeys, n);
    proof {
        lemma_having_prep(db, env, &rs, s, kouts@, kv, av, pv, cv, avv, nv);
    }
    let nk = keys.len();
    let m = pos.len();
    let ghost nki = nk as int;
    let ghost mrows = grp_rows(s, kouts@, pv, av, f);
    let mut vals: Vec<i64> = Vec::new();
    proof {
        reveal(vals_inv);
    }
    let mut o: usize = 0;
    while o < m
        invariant
            s == *sh,
            shape_wf(s),
            nk == s.keys@.len(),
            nki == nk as int,
            p < nk,
            m == pos@.len(),
            pv == pos@,
            cv == cnt@,
            avv == acc@,
            nv == nn@,
            av == view_aggs(aggs@),
            aggs@.len() == s.na,
            kouts@.len() == s.keys@.len(),
            forall|q: int| 0 <= q < s.keys@.len() ==> keyout_wf(#[trigger] kouts@[q], vrad(s, q)),
            forall|j: int| 0 <= j < s.na ==> #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]),
            cv.len() == pv.len(),
            avv.len() == pv.len() * s.na,
            nv.len() == nnlen(s, pv.len() as int),
            forall|o2: int| 0 <= o2 < pv.len() ==> (#[trigger] pv[o2] as int) < s.ng,
            forall|o2: int| 0 <= o2 < m ==> #[trigger] grp_cells(s, av, cv, avv, nv, f, o2),
            hv matches Some(h) ==> h.j < s.na,
            mrows == grp_rows(s, kouts@, pv, av, f),
            o <= m,
            vals_inv(mrows, av, f, hv, nki, p as int, o as int, vals@),
        decreases m - o,
    {
        proof {
            assert(grp_cells(s, av, cv, avv, nv, f, o as int));
            assert(pv[o as int] < s.ng);
        }
        let r = group_pass(sh, &kouts, aggs, &hv, &cnt, &acc, &nn, &pos, o, p, Ghost(f))?;
        let ghost v0 = vals@;
        match r {
            Some(x) => {
                vals.push(x);
            },
            None => {},
        }
        proof {
            assert(mrows[o as int] == grp_row(s, kouts@, pv, av, f, o as int));
            lemma_vals_step(mrows, av, f, hv, nki, p as int, o as int, v0, vals@, r);
        }
        o = o + 1;
    }
    proof {
        lemma_having_out(db, c, rows, input, kv, av, s, kouts@, pv, cv, avv, nv, n, hv, p as int, vals@);
    }
    Some(vals)
}

// =========================================================================================== aggregate values

pub open spec fn vals_col(rows: Seq<Row>, p: int, vals: Seq<i64>) -> bool {
    &&& rows.len() == vals.len()
    &&& forall|o: int| 0 <= o < rows.len() ==> p < (#[trigger] rows[o]).len() && rows[o][p] == Val::Int(vals[o] as int)
}

/// The integer value of aggregate `jsel` of entry `o`, every aggregate of the entry computed (`None`: a value
/// outside the representation, or a selected value that is not an integer).
fn grp_val<'a>(sh: &Shape, aggs: &'a Vec<EAgg>, cnt: &Vec<i64>, acc: &Vec<i128>, nn: &Vec<i64>, o: usize, jsel: usize,
    Ghost(f): Ghost<spec_fn(int, int) -> Seq<Val>>) -> (r: Option<i64>)
    requires
        shape_wf(*sh),
        aggs@.len() == sh.na,
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(view_aggs(aggs@)[j], sh.tys@[j], sh.ops@[j]),
        acc@.len() == cnt@.len() * sh.na,
        nn@.len() == nnlen(*sh, cnt@.len() as int),
        o < cnt@.len(),
        jsel < sh.na,
        grp_cells(*sh, view_aggs(aggs@), cnt@, acc@, nn@, f, o as int),
    ensures
        r matches Some(x) ==> grp_ok(view_aggs(aggs@), f, o as int)
            && agg_value(view_aggs(aggs@)[jsel as int], f(o as int, jsel as int)) == Ok::<Val, SqlError>(Val::Int(x as int)),
{
    let ghost av = view_aggs(aggs@);
    proof {
        lemma_view_aggs_index(aggs@);
    }
    let na = sh.na;
    let mut x: i64 = 0;
    let mut j: usize = 0;
    while j < na
        invariant
            shape_wf(*sh),
            av == view_aggs(aggs@),
            av.len() == na,
            na == sh.na,
            aggs@.len() == na,
            forall|j2: int| 0 <= j2 < sh.na ==> #[trigger] agg_shape(av[j2], sh.tys@[j2], sh.ops@[j2]),
            acc@.len() == cnt@.len() * sh.na,
            nn@.len() == nnlen(*sh, cnt@.len() as int),
            o < cnt@.len(),
            jsel < na,
            grp_cells(*sh, av, cnt@, acc@, nn@, f, o as int),
            j <= na,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] agg_value(av[j2], f(o as int, j2)) is Ok,
            jsel < j ==> agg_value(av[jsel as int], f(o as int, jsel as int)) == Ok::<Val, SqlError>(Val::Int(x as int)),
        decreases na - j,
    {
        proof {
            reveal(grp_cells);
            assert(cellv(av[j as int], sh.tys@[j as int], cnt@[o as int] as int, vcount(*sh, cnt@, nn@, o as int, j as int),
                acc@[cix(o as int, j as int, sh.na as int)] as int, f(o as int, j as int)));
            assert(agg_shape(av[j as int], sh.tys@[j as int], sh.ops@[j as int]));
        }
        let v = cell_value(sh, aggs, cnt, acc, nn, o, j, Ghost(f))?;
        if j == jsel {
            match v {
                SVal::Int(y) => {
                    x = y;
                },
                _ => {
                    return None;
                },
            }
        }
        j = j + 1;
    }
    Some(x)
}

pub proof fn lemma_vals_out(db: Database, c: Row, rows: Seq<Row>, input: Query, kv: Seq<Expr>, av: Seq<Agg>,
    s: Shape, kouts: Seq<KeyOut>, pv: Seq<usize>, cv: Seq<i64>, avv: Seq<i128>, nv: Seq<i64>, n: int)
    requires
        bag_ok(db, c, input, rows),
        n == rows.len(),
        kv.len() == s.keys@.len(),
        av.len() == s.na,
        ({
            let ks = keys_of(db, c, rows, kv, av);
            let args = gargs_of(db, c, rows, kv, av);
            let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
            let f = gcol_of(ks, args, outkeys, n);
            &&& forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
            &&& rows_tagged(ks, rows.len() as int, ktags(kouts))
            &&& ktags(kouts).len() == kv.len()
            &&& outkeys.no_duplicates()
            &&& forall|o: int| 0 <= o < outkeys.len() ==> ks.contains(#[trigger] outkeys[o])
            &&& forall|q: int| 0 <= q < rows.len() ==> outkeys.contains(#[trigger] ks[q])
            &&& forall|j: int| 0 <= j < s.na ==> #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j])
            &&& forall|o: int| 0 <= o < pv.len() ==> #[trigger] grp_cells(s, av, cv, avv, nv, f, o)
            &&& forall|o: int| 0 <= o < pv.len() ==> #[trigger] grp_ok(av, f, o)
        }),
    ensures
        ({
            let ks = keys_of(db, c, rows, kv, av);
            let args = gargs_of(db, c, rows, kv, av);
            let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
            let f = gcol_of(ks, args, outkeys, n);
            bag_ok(db, c, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, grp_rows(s, kouts, pv, av, f))
        }),
{
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
    let f = gcol_of(ks, args, outkeys, n);
    let m = pv.len() as int;
    let mrows = grp_rows(s, kouts, pv, av, f);
    let aggrows = Seq::new(m as nat, |o2: int| grp_aggs(av, f, o2));
    assert forall|o2: int| 0 <= o2 < outkeys.len() implies #[trigger] grp_ok(av, f, o2) by {
        assert(grp_ok(av, f, o2));
    }
    lemma_grp_agg_rows(ks, args, outkeys, n, av);
    lemma_grp_order_free(s, ks, args, outkeys, n, av, cv, avv, nv);
    assert forall|o2: int| 0 <= o2 < outkeys.len() implies #[trigger] mrows[o2] == outkeys[o2] + aggrows[o2] by {}
    assert forall|o2: int| 0 <= o2 < outkeys.len() implies #[trigger] agg_row(av, group_members(ks, args, outkeys[o2]))
        == Ok::<Row, SqlError>(aggrows[o2]) by {
        assert(agg_row(av, group_members(ks, args, outkeys[o2])) == Ok::<Row, SqlError>(grp_aggs(av, f, o2)));
    }
    lemma_group_link(db, c, rows, input, kv, av, ktags(kouts), outkeys, aggrows, mrows);
}

/// The integer values of aggregate `jsel` of the groups of `GROUP BY keys` with `aggs` over the rows of the tuple
/// list (one per group, on up to `workers` threads), with the groups' output rows as a ghost list bag-equal to the
/// GROUP BY outcome: no output relation is built. `None` as for `par_group_by`, and also: keys read by row id, or
/// a selected value that is not an integer.
/// (The core of `par_group_vals_own`: over the id lists `rids` of the ghost tuple list `rs`, in the parallel context `par`.)
#[verifier::spinoff_prover]
fn par_group_vals_core<'a, 'b>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, par: &Par,
    keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, jsel: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(input): Ghost<Query>) -> (r: Option<(Vec<i64>, Ghost<Seq<Row>>)>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        shared_ok(par, rs.ids@),
        jsel < aggs@.len(),
    ensures
        r matches Some((vals, g)) ==> {
            let gq = Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) };
            &&& bag_ok(db, svals_view(env.ctx@), gq, g@)
            &&& vals_col(g@, (keys@.len() + jsel) as int, vals@)
        },
{
    let ghost c = svals_view(env.ctx@);
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
        lemma_ids_ok(db, env.inputs@, &rs);
    }
    let hasnull = null_scan(rids, rn, par, dispatch);
    let (shp, kouts, _ksrc, ident) = compile_shape2(env, rids, rn, Ghost(rs), keys, aggs, &hasnull, par, false, false, dispatch, Ghost(db))?;
    if !ident {
        return None;
    }
    let sha = Arc::new(shp);
    let (l, rsg, _) = group_list(env, rids, rn, Ghost(rs), &sha, par, dispatch, Ghost(db), Ghost(input), false, false)?;
    let ghost rs2 = rsg@;
    let ghost rows = src_rows(db, env.inputs@, &rs2);
    let sh: &Shape = &*sha;
    let ghost s = *sh;
    let CList { pos, cnt, acc, nn } = l;
    let ghost (pv, cv, avv, nv) = (pos@, cnt@, acc@, nn@);
    let ghost n = rs2.n as int;
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost args = gargs_of(db, c, rows, kv, av);
    let ghost outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts@, pv[o] as int));
    let ghost f = gcol_of(ks, args, outkeys, n);
    proof {
        lemma_having_prep(db, env, &rs2, s, kouts@, kv, av, pv, cv, avv, nv);
    }
    let m = pos.len();
    let mut vals: Vec<i64> = Vec::with_capacity(m);
    let mut o: usize = 0;
    while o < m
        invariant
            s == *sh,
            shape_wf(s),
            m == pos@.len(),
            pv == pos@,
            cv == cnt@,
            avv == acc@,
            nv == nn@,
            av == view_aggs(aggs@),
            aggs@.len() == s.na,
            jsel < s.na,
            forall|j: int| 0 <= j < s.na ==> #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]),
            cv.len() == pv.len(),
            avv.len() == pv.len() * s.na,
            nv.len() == nnlen(s, pv.len() as int),
            forall|o2: int| 0 <= o2 < m ==> #[trigger] grp_cells(s, av, cv, avv, nv, f, o2),
            o <= m,
            vals@.len() == o,
            forall|o2: int| 0 <= o2 < o ==> #[trigger] grp_ok(av, f, o2)
                && agg_value(av[jsel as int], f(o2, jsel as int)) == Ok::<Val, SqlError>(Val::Int(vals@[o2] as int)),
        decreases m - o,
    {
        proof {
            assert(grp_cells(s, av, cv, avv, nv, f, o as int));
        }
        let x = grp_val(sh, aggs, &cnt, &acc, &nn, o, jsel, Ghost(f))?;
        let ghost v0 = vals@;
        vals.push(x);
        proof {
            assert forall|o2: int| 0 <= o2 < o + 1 implies #[trigger] grp_ok(av, f, o2)
                && agg_value(av[jsel as int], f(o2, jsel as int)) == Ok::<Val, SqlError>(Val::Int(vals@[o2] as int)) by {
                if o2 < o {
                    assert(vals@[o2] == v0[o2]);
                } else {
                    assert(o2 == o);
                    assert(vals@[o2] == x);
                }
            }
        }
        o = o + 1;
    }
    let ghost mrows = grp_rows(s, kouts@, pv, av, f);
    proof {
        lemma_vals_out(db, c, rows, input, kv, av, s, kouts@, pv, cv, avv, nv, n);
        let nk = kv.len() as int;
        assert forall|o2: int| 0 <= o2 < mrows.len() implies (nk + jsel) < (#[trigger] mrows[o2]).len()
            && mrows[o2][nk + jsel] == Val::Int(vals@[o2] as int) by {
            assert(grp_ok(av, f, o2));
            assert(mrows[o2] == kdec(s, kouts@, pv[o2] as int) + grp_aggs(av, f, o2));
            assert(kdec(s, kouts@, pv[o2] as int).len() == nk);
            assert(grp_aggs(av, f, o2)[jsel as int] == agg_value(av[jsel as int], f(o2, jsel as int))->Ok_0);
        }
    }
    Some((vals, Ghost(mrows)))
}

/// `par_group_vals_core` over a tuple list the caller gives up (no copy of its id lists).
pub fn par_group_vals_own<'a, 'b>(env: &Env<'a, 'b>, rs: RowSet, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, jsel: usize,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>)
    -> (r: Option<(Vec<i64>, Ghost<Seq<Row>>)>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
        jsel < aggs@.len(),
    ensures
        r matches Some((vals, g)) ==> {
            let gq = Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) };
            &&& bag_ok(db, svals_view(env.ctx@), gq, g@)
            &&& vals_col(g@, (keys@.len() + jsel) as int, vals@)
        },
{
    if !quick_shape_ok(keys, aggs) {
        return None;
    }
    let ghost rsg = rs;
    let n = rs.n;
    if workers > 1 && n >= 2 * CHUNK_ROWS {
        let shared = Arc::new(rs.ids);
        let par = Par { workers, shared: Some(shared.clone()), all: false };
        let idr: &Vec<Vec<u32>> = &*shared;
        par_group_vals_core(env, idr, n, Ghost(rsg), &par, keys, aggs, jsel, dispatch, Ghost(db), Ghost(input))
    } else {
        let par = Par { workers, shared: None, all: false };
        par_group_vals_core(env, &rs.ids, n, Ghost(rsg), &par, keys, aggs, jsel, dispatch, Ghost(db), Ghost(input))
    }
}

// =========================================================================================== entry points

pub proof fn lemma_rowset_copy<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet, r2: &RowSet)
    requires
        r2.n == rs.n,
        r2.ids@.len() == rs.ids@.len(),
        idv(r2.ids@) == idv(rs.ids@),
    ensures
        rowset_wf(db, inputs, rs) ==> rowset_wf(db, inputs, r2),
        src_rows(db, inputs, r2) == src_rows(db, inputs, rs),
{
    assert forall|k: int| 0 <= k < rs.ids@.len() implies (#[trigger] r2.ids@[k])@ == rs.ids@[k]@ by {
        assert(idv(r2.ids@)[k] == idv(rs.ids@)[k]);
    }
    assert forall|r: int| #![trigger src_tuple(r2, r)] 0 <= r < rs.n implies src_tuple(r2, r) == src_tuple(rs, r) by {
        assert(src_tuple(r2, r) =~= src_tuple(rs, r));
    }
    assert(src_rows(db, inputs, r2) =~= src_rows(db, inputs, rs));
}

/// `GROUP BY keys` with `aggs` over the rows of the tuple list, on up to `workers` threads (the id lists copied for
/// the tasks; see `par_group_by_own`). `None` (the caller then uses `general_group_by::eval_group_by`): a key that is not a
/// column of a non-empty base input of the block, a digit space over `MAX_SPACE`, a DISTINCT aggregate or an
/// argument `compile_num` does not compile, more merged groups than the key set holds, NULL-padded tuples with an
/// aggregate whose argument is not a bare column, groups too wide for the cell bounds, an extremum outside `i64`,
/// or an `i128` / count overflow.
pub fn par_group_by<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    match crate::agent::aggregation::derived_table_counts::mat_count_group(env, rs, keys, aggs, Ghost(db), Ghost(input)) {
        Some(m) => {
            return Some(m);
        },
        None => {},
    }
    if !quick_shape_ok(keys, aggs) || crate::agent::aggregation::dense::case_argument_check::aggs_case(aggs) {
        return None;
    }
    let par = make_par(&rs.ids, rs.n, workers);
    par_group_by_core(env, &rs.ids, rs.n, Ghost(*rs), &par, keys, aggs, dispatch, Ghost(db), Ghost(input))
}

/// `par_group_by` over a tuple list the caller gives up: its id lists move to the tasks without a copy (a list of
/// hundreds of millions of tuples costs seconds to copy on the calling thread). `Err`: the fast path does not
/// apply, the list back (the same rows; a copy when it had moved) for the caller's general path.
pub fn par_group_by_own<'a, 'b>(env: &Env<'a, 'b>, rs: RowSet, keys: &'a Vec<EExpr>, aggs: &'a Vec<EAgg>, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Result<MRel<'a>, RowSet>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
        r matches Err(r2) ==> rowset_wf(db, env.inputs@, &r2)
            && bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &r2)),
{
    match crate::agent::aggregation::derived_table_counts::mat_count_group(env, &rs, keys, aggs, Ghost(db), Ghost(input)) {
        Some(m) => {
            return Ok(m);
        },
        None => {},
    }
    let hw = crate::agent::support::worker_counts::hg_workers(workers, rs.n);
    if distinct_mixed(aggs) {
        // few dictionary-keyed groups: the dense grouping first (count_distinct_with_aggregates), then the hash-partitioned one
        let rs = if crate::agent::aggregation::count_distinct::count_distinct_with_aggregates::dict_few(env, keys, Ghost(db)) {
            match crate::agent::aggregation::aggregation_routing::dgroup_block_own(env, rs, Some(keys), aggs, workers, dispatch, Ghost(db), Ghost(input)) {
                Ok(m) => { return Ok(m); },
                Err(r2) => r2,
            }
        } else {
            rs
        };
        // GROUP BY with COUNT(DISTINCT x) beside other aggregates: hash-partitioned groups (partitioned_hash_group_by)
        return match crate::agent::aggregation::hash::hash_group_by_driver::hgroup_out(env, rs, keys, aggs, hw, false, dispatch, Ghost(db), Ghost(input)) {
            Ok(GOut::Rel(m)) => Ok(m),
            Ok(GOut::Top(_)) => Err(RowSet { n: 0, ids: Vec::new() }),
            Err(r2) => Err(r2),
        };
    }
    // many dictionary-keyed groups likely: hash-partitioned groups first
    let rs = if crate::agent::aggregation::hash::partitioned_hash_group_by::hg_prefer(env, keys, Ghost(db)) {
        match crate::agent::aggregation::hash::hash_group_by_driver::hgroup_out(env, rs, keys, aggs, hw, false, dispatch, Ghost(db), Ghost(input)) {
            Ok(GOut::Rel(m)) => { return Ok(m); },
            Ok(GOut::Top(_)) => { return Err(RowSet { n: 0, ids: Vec::new() }); },
            Err(r2) => r2,
        }
    } else {
        rs
    };
    if !quick_shape_ok(keys, aggs) || crate::agent::aggregation::dense::case_argument_check::aggs_case(aggs) {
        return Err(rs);
    }
    let ghost rsg = rs;
    let n = rs.n;
    if workers > 1 && n >= 2 * CHUNK_ROWS {
        let shared = Arc::new(rs.ids);
        let par = Par { workers, shared: Some(shared.clone()), all: false };
        let idr: &Vec<Vec<u32>> = &*shared;
        match par_group_by_core(env, idr, n, Ghost(rsg), &par, keys, aggs, dispatch, Ghost(db), Ghost(input)) {
            Some(m) => Ok(m),
            None => {
                let r2 = RowSet { n, ids: copy_lists(idr) };
                proof {
                    lemma_rowset_copy(db, env.inputs@, &rsg, &r2);
                }
                Err(r2)
            },
        }
    } else {
        let par = Par { workers, shared: None, all: false };
        match par_group_by_core(env, &rs.ids, n, Ghost(rsg), &par, keys, aggs, dispatch, Ghost(db), Ghost(input)) {
            Some(m) => Ok(m),
            None => Err(rs),
        }
    }
}

/// `par_group_by_own` keeping the merged groups without key columns when it can (`GOut::Top`: distinct dense groups
/// with distinct key rows), for a caller that needs the rows of only some groups.
pub fn par_group_top_own<'a, 'b>(env: &Env<'a, 'b>, rs: RowSet, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Result<GOut<'a>, RowSet>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(GOut::Rel(m)) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
        r matches Ok(GOut::Top(g)) ==> gtop_ok(db, env, view_exprs(keys@), view_aggs(aggs@), &g)
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, gtop_rows(db, &g)),
        r matches Err(r2) ==> rowset_wf(db, env.inputs@, &r2)
            && bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &r2)),
{
    match crate::agent::aggregation::derived_table_counts::mat_count_group(env, &rs, keys, aggs, Ghost(db), Ghost(input)) {
        Some(m) => {
            return Ok(GOut::Rel(m));
        },
        None => {},
    }
    let hw = crate::agent::support::worker_counts::hg_workers(workers, rs.n);
    if distinct_mixed(aggs) {
        // GROUP BY with COUNT(DISTINCT x) beside other aggregates: hash-partitioned groups (partitioned_hash_group_by)
        return crate::agent::aggregation::hash::hash_group_by_driver::hgroup_out(env, rs, keys, aggs, hw, true, dispatch, Ghost(db), Ghost(input));
    }
    // many dictionary-keyed groups likely: hash-partitioned groups first
    let rs = if crate::agent::aggregation::hash::partitioned_hash_group_by::hg_prefer(env, keys, Ghost(db)) {
        match crate::agent::aggregation::hash::hash_group_by_driver::hgroup_out(env, rs, keys, aggs, hw, true, dispatch, Ghost(db), Ghost(input)) {
            Ok(o) => { return Ok(o); },
            Err(r2) => r2,
        }
    } else {
        rs
    };
    if !quick_shape_ok(keys, aggs) || crate::agent::aggregation::dense::case_argument_check::aggs_case(aggs) {
        return Err(rs);
    }
    let ghost rsg = rs;
    let n = rs.n;
    if workers > 1 && n >= 2 * CHUNK_ROWS {
        let shared = Arc::new(rs.ids);
        let par = Par { workers, shared: Some(shared.clone()), all: false };
        let idr: &Vec<Vec<u32>> = &*shared;
        match par_group_core2(env, idr, n, Ghost(rsg), &par, keys, aggs, true, dispatch, Ghost(db), Ghost(input)) {
            Some(o) => Ok(o),
            None => {
                let r2 = RowSet { n, ids: copy_lists(idr) };
                proof {
                    lemma_rowset_copy(db, env.inputs@, &rsg, &r2);
                }
                Err(r2)
            },
        }
    } else {
        let par = Par { workers, shared: None, all: false };
        match par_group_core2(env, &rs.ids, n, Ghost(rsg), &par, keys, aggs, true, dispatch, Ghost(db), Ghost(input)) {
            Some(o) => Ok(o),
            None => Err(rs),
        }
    }
}

/// Aggregation without GROUP BY (`aggs`, exactly one row) over the rows of the tuple list, on up to `workers`
/// threads (`None`, as for `par_group_by`: an aggregate or NULL padding this fast path does not handle, or an
/// overflow; the caller then uses `general_group_by::eval_aggregate`).
pub fn par_aggregate<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, aggs: &'a Vec<EAgg>, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::Aggregate { aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    let nokeys: Vec<EExpr> = Vec::new();
    if !quick_shape_ok(&nokeys, aggs) || crate::agent::aggregation::dense::case_argument_check::aggs_case(aggs) {
        return None;
    }
    let par = make_par(&rs.ids, rs.n, workers);
    par_aggregate_core(env, &rs.ids, rs.n, Ghost(*rs), &par, aggs, dispatch, Ghost(db), Ghost(input))
}

/// `par_aggregate` over a tuple list the caller gives up (no copy of its id lists, as `par_group_by_own`).
pub fn par_aggregate_own<'a, 'b>(env: &Env<'a, 'b>, rs: RowSet, aggs: &'a Vec<EAgg>, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Result<MRel<'a>, RowSet>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(m) ==> mrel_wf(&m) && m.width == aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::Aggregate { aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
        r matches Err(r2) ==> rowset_wf(db, env.inputs@, &r2)
            && bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &r2)),
{
    let nokeys: Vec<EExpr> = Vec::new();
    if !quick_shape_ok(&nokeys, aggs) || crate::agent::aggregation::dense::case_argument_check::aggs_case(aggs) {
        return Err(rs);
    }
    let ghost rsg = rs;
    let n = rs.n;
    if workers > 1 && n >= 2 * CHUNK_ROWS {
        let shared = Arc::new(rs.ids);
        let par = Par { workers, shared: Some(shared.clone()), all: false };
        let idr: &Vec<Vec<u32>> = &*shared;
        match par_aggregate_core(env, idr, n, Ghost(rsg), &par, aggs, dispatch, Ghost(db), Ghost(input)) {
            Some(m) => Ok(m),
            None => {
                let r2 = RowSet { n, ids: copy_lists(idr) };
                proof {
                    lemma_rowset_copy(db, env.inputs@, &rsg, &r2);
                }
                Err(r2)
            },
        }
    } else {
        let par = Par { workers, shared: None, all: false };
        match par_aggregate_core(env, &rs.ids, n, Ghost(rsg), &par, aggs, dispatch, Ghost(db), Ghost(input)) {
            Some(m) => Ok(m),
            None => Err(rs),
        }
    }
}

/// `par_having_keys_core` over a tuple list the caller gives up (no copy of its id lists; nothing to give back).
pub fn par_having_keys_own<'a, 'b, 'c>(env: &Env<'a, 'b>, rs: RowSet, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, p: usize,
    hv: Option<HavingCmp<'c>>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>)
    -> (r: Option<Vec<i64>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
        p < keys@.len(),
        hv matches Some(h) ==> h.j < aggs@.len(),
    ensures
        r matches Some(vals) ==> {
            let gq = Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) };
            &&& eval_query(db, svals_view(env.ctx@), gq) is Ok
            &&& key_set_ok(eval_query(db, svals_view(env.ctx@), gq)->Ok_0, (keys@.len() + aggs@.len()) as int, keys@.len() as int,
                    p as int, hv, vals@)
        },
{
    if !quick_shape_ok(keys, aggs) {
        return None;
    }
    let ghost rsg = rs;
    let n = rs.n;
    // the move costs nothing: chunk tasks (arrays reused round to round) even for one worker
    if n >= 2 * CHUNK_ROWS {
        let shared = Arc::new(rs.ids);
        let par = Par { workers, shared: Some(shared.clone()), all: false };
        let idr: &Vec<Vec<u32>> = &*shared;
        par_having_keys_core(env, idr, n, Ghost(rsg), &par, keys, aggs, p, hv, dispatch, Ghost(db), Ghost(input))
    } else {
        let par = Par { workers, shared: None, all: false };
        par_having_keys_core(env, &rs.ids, n, Ghost(rsg), &par, keys, aggs, p, hv, dispatch, Ghost(db), Ghost(input))
    }
}

// =========================================================================================== every row of one input

/// The identity tuple list of `n` rows of one input: tuple `r` is row `r` (no list of ids is ever built for it).
pub open spec fn ident_iv(n: int) -> Seq<Seq<u32>> {
    seq![Seq::new(n as nat, |r: int| r as u32)]
}

pub open spec fn iv_rows<'a>(db: Database, inputs: Seq<Input<'a>>, iv: Seq<Seq<u32>>, n: int) -> Seq<Row> {
    Seq::new(n as nat, |r: int| tuple_row(db, inputs, rtup(iv, r)))
}

pub open spec fn iv_wf<'a>(db: Database, inputs: Seq<Input<'a>>, iv: Seq<Seq<u32>>, n: int) -> bool {
    &&& iv.len() == inputs.len()
    &&& ids_ok(iv, n)
    &&& forall|r: int| 0 <= r < n ==> tuple_ok(db, inputs, #[trigger] rtup(iv, r))
}

pub proof fn lemma_ident_wf<'a>(db: Database, inputs: Seq<Input<'a>>, n: int)
    requires inputs.len() == 1, input_len(db, &inputs[0]) == n, 0 <= n < NULL_ID,
    ensures iv_wf(db, inputs, ident_iv(n), n),
{
    let iv = ident_iv(n);
    assert forall|k: int| 0 <= k < iv.len() implies (#[trigger] iv[k]).len() == n by {
        assert(iv[0] == Seq::new(n as nat, |r: int| r as u32));
    }
    assert forall|r: int| 0 <= r < n implies tuple_ok(db, inputs, #[trigger] rtup(iv, r)) by {
        let tup = rtup(iv, r);
        assert(tup[0] == iv[0][r]);
        assert(iv[0][r] == r as u32);
        assert((r as u32) as int == r);
    }
}

pub open spec fn rows_shift(a: Seq<Seq<u32>>, b: Seq<Seq<u32>>, d: int, lo: int, hi: int) -> bool {
    forall|r: int| lo <= r < hi ==> #[trigger] rtup(a, r) == rtup(b, r + d)
}

pub proof fn lemma_shift_counts(sh: Shape, a: Seq<Seq<u32>>, b: Seq<Seq<u32>>, d: int, j: int, i: int, lo: int, hi: int)
    requires rows_shift(a, b, d, lo, hi),
    ensures
        gcount(sh, a, i, lo, hi) == gcount(sh, b, i, lo + d, hi + d),
        gnn(sh, a, j, i, lo, hi) == gnn(sh, b, j, i, lo + d, hi + d),
        gacc(sh, a, j, i, lo, hi) == gacc(sh, b, j, i, lo + d, hi + d),
    decreases hi - lo,
{
    if hi > lo {
        assert(rows_shift(a, b, d, lo, hi - 1));
        lemma_shift_counts(sh, a, b, d, j, i, lo, hi - 1);
        let r = hi - 1;
        assert(rtup(a, r) == rtup(b, r + d));
        assert((hi + d) - 1 == r + d);
        assert(ing(sh, a, i, r) == ing(sh, b, i, r + d));
        assert(ingv(sh, a, j, i, r) == ingv(sh, b, j, i, r + d));
        assert(rval(sh, a, j, r) == rval(sh, b, j, r + d));
    }
}

pub proof fn lemma_cmp_shift(sh: Shape, a: Seq<Seq<u32>>, b: Seq<Seq<u32>>, d: int, lo: int, hi: int, pos: Seq<usize>,
    cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, m: int)
    requires
        rows_shift(a, b, d, lo, hi),
        cmp_ok(sh, a, lo, hi, pos, cnt, acc, nn, m),
    ensures
        cmp_ok(sh, b, lo + d, hi + d, pos, cnt, acc, nn, m),
{
    let na = sh.na as int;
    assert forall|r: int| lo + d <= r < hi + d implies #[trigger] rgood(sh, b, r) by {
        let r0 = r - d;
        assert(rtup(a, r0) == rtup(b, r0 + d));
        assert(r0 + d == r);
        assert(rgood(sh, a, r0));
        if !sh.nulls {
            assert(rfull(a, r0));
            assert(rtup(a, r0).len() == a.len());
            assert(rtup(b, r).len() == b.len());
            assert forall|k: int| 0 <= k < b.len() implies #[trigger] b[k][r] != NULL_ID by {
                assert(rtup(b, r)[k] == b[k][r]);
                assert(rtup(a, r0)[k] == a[k][r0]);
            }
        }
    }
    assert forall|o: int| 0 <= o < m implies #[trigger] cells_at(sh, b, lo + d, hi + d, cnt, acc, nn, o, pos[o] as int) by {
        assert(cells_at(sh, a, lo, hi, cnt, acc, nn, o, pos[o] as int));
        lemma_shift_counts(sh, a, b, d, 0, pos[o] as int, lo, hi);
        assert forall|j: int| 0 <= j < sh.na implies #[trigger] acc[cix(o, j, na)] as int
            == gacc(sh, b, j, pos[o] as int, lo + d, hi + d) by {
            lemma_shift_counts(sh, a, b, d, j, pos[o] as int, lo, hi);
        }
        if sh.vc {
            assert forall|j: int| 0 <= j < sh.na implies #[trigger] nn[cix(o, j, na)] as int
                == gnn(sh, b, j, pos[o] as int, lo + d, hi + d) by {
                lemma_shift_counts(sh, a, b, d, j, pos[o] as int, lo, hi);
            }
        }
    }
    assert forall|i: int| 0 <= i < sh.ng && #[trigger] gcount(sh, b, i, lo + d, hi + d) > 0 implies listed(pos, m, i) by {
        lemma_shift_counts(sh, a, b, d, 0, i, lo, hi);
    }
}

/// `lemma_row_sem` over id lists.
#[verifier::spinoff_prover]
pub proof fn lemma_row_sem_iv<'a, 'b>(db: Database, env: &Env<'a, 'b>, iv: Seq<Seq<u32>>, n: int, sh: Shape, kouts: Seq<KeyOut>,
    kv: Seq<Expr>, av: Seq<Agg>, q: int)
    requires
        env_ok(env, db),
        iv_wf(db, env.inputs@, iv, n),
        shape_wf(sh),
        binds(db, env, sh, kouts, kv, av),
        0 <= q < n,
        rgood(sh, iv, q),
    ensures
        group_input(db, svals_view(env.ctx@) + iv_rows(db, env.inputs@, iv, n)[q], kv, av)
            == Ok::<(Row, Row), SqlError>((krow(sh, kouts, rtup(iv, q)), arow(sh, rtup(iv, q)))),
        agg_args(db, svals_view(env.ctx@) + iv_rows(db, env.inputs@, iv, n)[q], av) == Ok::<Row, SqlError>(arow(sh, rtup(iv, q))),
{
    hide(eval_expr);
    hide(agg_arg);
    let tup = rtup(iv, q);
    assert(tuple_ok(db, env.inputs@, tup));
    let full = rfull(iv, q);
    if full {
        assert(full_tuple(db, env.inputs@, tup)) by {
            assert forall|k: int| 0 <= k < env.inputs@.len() implies #[trigger] tup[k] < input_len(db, &env.inputs@[k]) by {
                assert(iv[k][q] != NULL_ID);
            }
        }
    }
    let row = svals_view(env.ctx@) + iv_rows(db, env.inputs@, iv, n)[q];
    assert(env_row(db, env, tup) == row);
    let kr = krow(sh, kouts, tup);
    let ar = arow(sh, tup);
    let er = expr_results(db, row, kv);
    lemma_expr_results_index(db, row, kv);
    assert forall|p: int| 0 <= p < er.len() implies #[trigger] er[p] == Ok::<Val, SqlError>(kr[p]) by {
        lemma_key_sem(db, env, sh, kouts, kv, av, tup, p);
    }
    lemma_collect_all(er, kr);
    let gr = agg_arg_results(db, row, av);
    lemma_agg_arg_results_index(db, row, av);
    assert forall|j: int| 0 <= j < gr.len() implies #[trigger] gr[j] == Ok::<Val, SqlError>(ar[j]) by {
        assert(anull(sh, j, rtup(iv, q)) || nx_spec(sh.exprs@[j], rtup(iv, q)) is Some);
        lemma_arg_sem(db, env, sh, kouts, kv, av, tup, full, j);
    }
    lemma_collect_all(gr, ar);
}

/// `lemma_rows_facts` over id lists.
#[verifier::spinoff_prover]
pub proof fn lemma_rows_facts_iv<'a, 'b>(db: Database, env: &Env<'a, 'b>, iv: Seq<Seq<u32>>, n: int, sh: Shape, kouts: Seq<KeyOut>,
    kv: Seq<Expr>, av: Seq<Agg>)
    requires
        0 <= n,
        env_ok(env, db),
        iv_wf(db, env.inputs@, iv, n),
        shape_wf(sh),
        binds(db, env, sh, kouts, kv, av),
        forall|r: int| 0 <= r < n ==> #[trigger] rgood(sh, iv, r),
    ensures
        ({
            let c = svals_view(env.ctx@);
            let rows = iv_rows(db, env.inputs@, iv, n);
            &&& forall|q: int| 0 <= q < n ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
            &&& forall|q: int| 0 <= q < n ==> #[trigger] agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(arow(sh, rtup(iv, q)))
            &&& keys_of(db, c, rows, kv, av).len() == n
            &&& gargs_of(db, c, rows, kv, av).len() == n
            &&& args_of(db, c, rows, av).len() == n
            &&& forall|q: int| 0 <= q < n ==> #[trigger] keys_of(db, c, rows, kv, av)[q] == krow(sh, kouts, rtup(iv, q))
            &&& forall|q: int| 0 <= q < n ==> #[trigger] gargs_of(db, c, rows, kv, av)[q] == arow(sh, rtup(iv, q))
            &&& forall|q: int| 0 <= q < n ==> #[trigger] args_of(db, c, rows, av)[q] == arow(sh, rtup(iv, q))
            &&& forall|q: int| 0 <= q < n ==> #[trigger] alldig(sh, rtup(iv, q))
        }),
{
    hide(group_input);
    hide(agg_args);
    let c = svals_view(env.ctx@);
    let rows = iv_rows(db, env.inputs@, iv, n);
    assert forall|q: int| 0 <= q < n implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {
        assert(rgood(sh, iv, q));
        lemma_row_sem_iv(db, env, iv, n, sh, kouts, kv, av, q);
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(arow(sh, rtup(iv, q))) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem_iv(db, env, iv, n, sh, kouts, kv, av, q);
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] keys_of(db, c, rows, kv, av)[q] == krow(sh, kouts, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem_iv(db, env, iv, n, sh, kouts, kv, av, q);
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] gargs_of(db, c, rows, kv, av)[q] == arow(sh, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem_iv(db, env, iv, n, sh, kouts, kv, av, q);
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] args_of(db, c, rows, av)[q] == arow(sh, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
        lemma_row_sem_iv(db, env, iv, n, sh, kouts, kv, av, q);
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] alldig(sh, rtup(iv, q)) by {
        assert(rgood(sh, iv, q));
    }
}

/// `lemma_having_prep` over id lists.
pub proof fn lemma_having_prep_iv<'a, 'b>(db: Database, env: &Env<'a, 'b>, iv: Seq<Seq<u32>>, n: int, s: Shape, kouts: Seq<KeyOut>,
    kv: Seq<Expr>, av: Seq<Agg>, pv: Seq<usize>, cv: Seq<i64>, avv: Seq<i128>, nv: Seq<i64>)
    requires
        0 <= n,
        env_ok(env, db),
        iv_wf(db, env.inputs@, iv, n),
        shape_wf(s),
        binds(db, env, s, kouts, kv, av),
        cmp_exact(s, iv, 0, n, pv, cv, avv, nv),
        av.len() == s.na,
    ensures
        ({
            let c = svals_view(env.ctx@);
            let rows = iv_rows(db, env.inputs@, iv, n);
            let ks = keys_of(db, c, rows, kv, av);
            let args = gargs_of(db, c, rows, kv, av);
            let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
            let f = gcol_of(ks, args, outkeys, n);
            &&& ent_ok(s, iv, 0, n, pv, cv, avv, nv)
            &&& forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
            &&& rows_tagged(ks, rows.len() as int, ktags(kouts))
            &&& ktags(kouts).len() == kv.len()
            &&& outkeys.no_duplicates()
            &&& forall|o: int| 0 <= o < outkeys.len() ==> ks.contains(#[trigger] outkeys[o])
            &&& forall|q: int| 0 <= q < rows.len() ==> outkeys.contains(#[trigger] ks[q])
            &&& forall|j: int| 0 <= j < s.na ==> #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j])
            &&& forall|p2: int| 0 <= p2 < s.keys@.len() ==> keyout_wf(#[trigger] kouts[p2], vrad(s, p2))
            &&& forall|o: int| 0 <= o < pv.len() ==> #[trigger] grp_cells(s, av, cv, avv, nv, f, o)
        }),
{
    let c = svals_view(env.ctx@);
    let rows = iv_rows(db, env.inputs@, iv, n);
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
    let f = gcol_of(ks, args, outkeys, n);
    lemma_exact_ent(s, iv, 0, n, pv, cv, avv, nv);
    lemma_rows_facts_iv(db, env, iv, n, s, kouts, kv, av);
    lemma_binds_inj(db, env, s, kouts, kv, av);
    lemma_group_keys(s, kouts, iv, ks, n, pv, cv, avv, nv, outkeys);
    assert forall|j: int| 0 <= j < s.na implies #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]) by {
        assert(agg_bound(db, env, av[j], s.exprs@[j], s.tys@[j], s.ops@[j], s.anul@[j]));
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] args[q] == arow(s, rtup(iv, q)) by {}
    lemma_cells(s, iv, ks, args, outkeys, pv, cv, avv, nv, av, n);
    assert forall|p2: int| 0 <= p2 < s.keys@.len() implies keyout_wf(#[trigger] kouts[p2], vrad(s, p2)) by {
        assert(key_bound(db, env, kv[p2], s.keys@[p2], kouts[p2], vrad(s, p2)));
    }
    assert forall|o: int| 0 <= o < pv.len() implies #[trigger] grp_cells(s, av, cv, avv, nv, f, o) by {
        reveal(grp_cells);
    }
}

/// `par_having_keys_core` over every row of a one-input environment of `n` rows, as the identity tuple list (tuple `r` is
/// row `r`; no list of ids is built): the shape compiled over an empty list with value ranges over whole columns
/// (`Par::all`), then the HAVING scan on chunk tasks (`parallel_having::having_all`). `None`: a case these do not handle
/// (the caller lists the rows instead).
pub fn par_having_keys_all<'a, 'b, 'c>(env: &Env<'a, 'b>, n: usize, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, p: usize,
    hv: Option<HavingCmp<'c>>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>)
    -> (r: Option<Vec<i64>>)
    requires
        env_ok(env, db),
        1 <= workers <= MAX_WORKERS,
        env.inputs@.len() == 1,
        input_len(db, &env.inputs@[0]) == n,
        n < NULL_ID,
        bag_ok(db, svals_view(env.ctx@), input, iv_rows(db, env.inputs@, ident_iv(n as int), n as int)),
        p < keys@.len(),
        hv matches Some(h) ==> h.j < aggs@.len(),
    ensures
        r matches Some(vals) ==> {
            let gq = Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) };
            &&& eval_query(db, svals_view(env.ctx@), gq) is Ok
            &&& key_set_ok(eval_query(db, svals_view(env.ctx@), gq)->Ok_0, (keys@.len() + aggs@.len()) as int, keys@.len() as int,
                    p as int, hv, vals@)
        },
{
    if !quick_shape_ok(keys, aggs) {
        return None;
    }
    // the shape: an empty list over the same inputs (every key and argument check is per row; the value ranges
    // are those of whole columns)
    let mut l0: Vec<Vec<u32>> = Vec::new();
    l0.push(Vec::new());
    let proxy = RowSet { n: 0, ids: l0 };
    let par = Par { workers, shared: None, all: true };
    let mut hasnull: Vec<bool> = Vec::new();
    hasnull.push(false);
    proof {
        assert(proxy.ids@.len() == env.inputs@.len());
        assert forall|k: int| 0 <= k < env.inputs@.len() implies (#[trigger] proxy.ids@[k])@.len() == proxy.n by {
            assert(k == 0);
        }
        assert(rowset_wf(db, env.inputs@, &proxy));
        lemma_ident_wf(db, env.inputs@, n as int);
    }
    let (shp, kouts, _ksrc, ident) = compile_shape2(env, &proxy.ids, 0, Ghost(proxy), keys, aggs, &hasnull, &par, false, false, dispatch,
        Ghost(db))?;
    if !ident {
        return None;
    }
    crate::agent::aggregation::dense::parallel_having::having_all(env, n, keys, aggs, p, &hv, shp, &kouts, workers, dispatch, Ghost(db), Ghost(input))
}

/// `par_having_keys_core` over an unfiltered base table `q` (`FROM t` without a condition): its rows as the identity tuple
/// list (`par_having_keys_all`, no list of the table's ids). `None`: another input, an empty table, or a case that
/// path does not handle.
pub fn having_keys_table<'a, 'c>(q: &'a EQuery, ctx: &Vec<SVal<'a>>, tabs: &Tables, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>,
    p: usize, hv: Option<HavingCmp<'c>>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<Vec<i64>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        p < keys@.len(),
        hv matches Some(h) ==> h.j < aggs@.len(),
    ensures
        r matches Some(vals) ==> {
            let gq = Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(view_query(*q)) };
            &&& eval_query(db, svals_view(ctx@), gq) is Ok
            &&& key_set_ok(eval_query(db, svals_view(ctx@), gq)->Ok_0, (keys@.len() + aggs@.len()) as int, keys@.len() as int,
                    p as int, hv, vals@)
        },
{
    let t = match q {
        EQuery::Table(t) => *t,
        _ => {
            return None;
        },
    };
    if t >= crate::flat_tables::TABLE_COUNT {
        return None;
    }
    let n = tabs.rows[t];
    if n == 0 || n >= NULL_ID as usize {
        return None;
    }
    let mut inputs: Vec<Input<'a>> = Vec::new();
    inputs.push(Input::Base(t));
    proof {
        assert(table_ok(tabs, db, t as int));
        assert(input_wf(db, &inputs@[0]));
        assert forall|k: int| 0 <= k < inputs@.len() implies input_wf(db, #[trigger] &inputs@[k]) by {
            assert(k == 0);
        }
    }
    let posmap = crate::agent::relations::from_block_shape::make_posmap(&inputs, tabs, Ghost(db));
    let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
    proof {
        let c = svals_view(ctx@);
        let iv = ident_iv(n as int);
        let rows = iv_rows(db, inputs@, iv, n as int);
        let tt = db.tables[t as int];
        assert(tt.len() == n);
        assert forall|r: int| 0 <= r < n implies #[trigger] rows[r] == tt[r] by {
            let tup = rtup(iv, r);
            assert(tup[0] == iv[0][r]);
            assert(iv[0][r] == r as u32);
            assert((r as u32) as int == r);
            assert(tup[0] != NULL_ID);
            assert(tuple_row_k(db, inputs@, tup, 0) == Seq::<Val>::empty());
            assert(slot_row(db, &inputs@[0], tup[0]) == tt[r]);
            assert(tuple_row(db, inputs@, tup) == tuple_row_k(db, inputs@, tup, 0) + slot_row(db, &inputs@[0], tup[0]));
            assert(Seq::<Val>::empty() + tt[r] =~= tt[r]);
        }
        assert(rows =~= tt);
        assert(eval_query(db, c, view_query(*q)) == Ok::<Seq<Row>, SqlError>(tt));
        assert(bag_ok(db, c, view_query(*q), rows));
    }
    par_having_keys_all(&env, n, keys, aggs, p, hv, workers, dispatch, Ghost(db), Ghost(view_query(*q)))
}


// =========================================================================================== HAVING rows

pub open spec fn hv_keeps<'c>(h: HavingCmp<'c>, nk: int) -> spec_fn(Row) -> bool {
    |r: Row| hv_truth(h, r[nk + h.j]) == Ok::<Truth, SqlError>(Truth::True)
}

pub proof fn lemma_keep_take(g: Seq<Row>, f: spec_fn(Row) -> bool, o: int)
    requires 0 <= o < g.len(),
    ensures keep(g.take(o + 1), f) == if f(g[o]) { keep(g.take(o), f).push(g[o]) } else { keep(g.take(o), f) },
{
    assert(g.take(o + 1).drop_last() =~= g.take(o));
    assert(g.take(o + 1).last() == g[o]);
}

pub proof fn lemma_having_filter<'c>(db: Database, c: Row, gq: Query, pred: Pred, g: Seq<Row>, nk: int, w: int, h: HavingCmp<'c>)
    requires
        bag_ok(db, c, gq, g),
        having_view(db, c, pred, nk, w, h),
        forall|o: int| 0 <= o < g.len() ==> (#[trigger] g[o]).len() == w && hv_truth(h, g[o][nk + h.j]) is Ok,
    ensures
        bag_ok(db, c, Query::Filter { pred, input: Box::new(gq) }, keep(g, hv_keeps(h, nk))),
{
    let canon = eval_query(db, c, gq)->Ok_0;
    let fp = hv_keeps(h, nk);
    lemma_eval_op(db, c, Query::Filter { pred, input: Box::new(gq) });
    assert forall|i: int| 0 <= i < canon.len() implies {
        &&& #[trigger] eval_pred(db, c + canon[i], pred) is Ok
        &&& (eval_pred(db, c + canon[i], pred)->Ok_0 is True) == fp(canon[i])
    } by {
        let o = crate::engine_link::bag::lemma_bag_contains(g, canon, i);
        assert(g[o].len() == w);
        assert(eval_pred(db, c + canon[i], pred) == hv_truth(h, canon[i][nk + h.j]));
    }
    crate::engine_link::ops::lemma_filter_keeps(db, c, canon, pred, fp);
    crate::engine_link::bag::lemma_keep_bag(canon, g, fp);
}

proof fn lemma_grp_bag(db: Database, c: Row, rows: Seq<Row>, input: Query, kv: Seq<Expr>, av: Seq<Agg>,
    s: Shape, kouts: Seq<KeyOut>, pv: Seq<usize>, cv: Seq<i64>, avv: Seq<i128>, nv: Seq<i64>, n: int)
    requires
        bag_ok(db, c, input, rows),
        n == rows.len(),
        kv.len() == s.keys@.len(),
        av.len() == s.na,
        ({
            let ks = keys_of(db, c, rows, kv, av);
            let args = gargs_of(db, c, rows, kv, av);
            let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
            let f = gcol_of(ks, args, outkeys, n);
            &&& forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
            &&& rows_tagged(ks, rows.len() as int, ktags(kouts))
            &&& ktags(kouts).len() == kv.len()
            &&& outkeys.no_duplicates()
            &&& forall|o: int| 0 <= o < outkeys.len() ==> ks.contains(#[trigger] outkeys[o])
            &&& forall|q: int| 0 <= q < rows.len() ==> outkeys.contains(#[trigger] ks[q])
            &&& forall|j: int| 0 <= j < s.na ==> #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j])
            &&& forall|o: int| 0 <= o < pv.len() ==> #[trigger] grp_cells(s, av, cv, avv, nv, f, o)
            &&& forall|o: int| 0 <= o < pv.len() ==> #[trigger] grp_ok(av, f, o)
        }),
    ensures
        ({
            let ks = keys_of(db, c, rows, kv, av);
            let args = gargs_of(db, c, rows, kv, av);
            let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
            let f = gcol_of(ks, args, outkeys, n);
            let g = grp_rows(s, kouts, pv, av, f);
            &&& bag_ok(db, c, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, g)
            &&& forall|o: int| 0 <= o < g.len() ==> (#[trigger] g[o]).len() == kv.len() + av.len()
        }),
{
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    let outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts, pv[o] as int));
    let f = gcol_of(ks, args, outkeys, n);
    let m = pv.len() as int;
    let mrows = grp_rows(s, kouts, pv, av, f);
    let aggrows = Seq::new(m as nat, |o2: int| grp_aggs(av, f, o2));
    lemma_grp_agg_rows(ks, args, outkeys, n, av);
    lemma_grp_order_free(s, ks, args, outkeys, n, av, cv, avv, nv);
    assert forall|o2: int| 0 <= o2 < outkeys.len() implies #[trigger] mrows[o2] == outkeys[o2] + aggrows[o2] by {}
    assert forall|o2: int| 0 <= o2 < outkeys.len() implies #[trigger] agg_row(av, group_members(ks, args, outkeys[o2]))
        == Ok::<Row, SqlError>(aggrows[o2]) by {
        assert(agg_row(av, group_members(ks, args, outkeys[o2])) == Ok::<Row, SqlError>(grp_aggs(av, f, o2)));
    }
    lemma_group_link(db, c, rows, input, kv, av, ktags(kouts), outkeys, aggrows, mrows);
    assert forall|o: int| 0 <= o < mrows.len() implies (#[trigger] mrows[o]).len() == kv.len() + av.len() by {
        assert(mrows[o] == outkeys[o] + aggrows[o]);
    }
}

/// The entries of the exact list passing the HAVING comparison `h`, in list order (`None`: an aggregate value
/// outside the representation, or an error of the comparison). Every entry's aggregates are computed from its
/// accumulators; only the passing entries' indices are kept.
#[verifier::spinoff_prover]
fn having_sel<'a, 'c>(sh: &Shape, kouts: &Vec<KeyOut>, aggs: &'a Vec<EAgg>, h: &HavingCmp<'c>, cnt: &Vec<i64>,
    acc: &Vec<i128>, nn: &Vec<i64>, pos: &Vec<usize>, Ghost(f): Ghost<spec_fn(int, int) -> Seq<Val>>)
    -> (r: Option<Vec<usize>>)
    requires
        shape_wf(*sh),
        kouts@.len() == sh.keys@.len(),
        aggs@.len() == sh.na,
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(view_aggs(aggs@)[j], sh.tys@[j], sh.ops@[j]),
        cnt@.len() == pos@.len(),
        acc@.len() == pos@.len() * sh.na,
        nn@.len() == nnlen(*sh, pos@.len() as int),
        forall|o: int| 0 <= o < pos@.len() ==> #[trigger] grp_cells(*sh, view_aggs(aggs@), cnt@, acc@, nn@, f, o),
        forall|o: int| 0 <= o < pos@.len() ==> (#[trigger] pos@[o]) < sh.ng,
        forall|q: int| 0 <= q < sh.keys@.len() ==> keyout_wf(#[trigger] kouts@[q], vrad(*sh, q)),
        h.j < sh.na,
    ensures
        r matches Some(selo) ==> {
            let av = view_aggs(aggs@);
            let nk = sh.keys@.len() as int;
            let g = grp_rows(*sh, kouts@, pos@, av, f);
            &&& forall|o: int| 0 <= o < pos@.len() ==> #[trigger] grp_ok(av, f, o)
            &&& forall|o: int| 0 <= o < pos@.len() ==> hv_truth(*h, (#[trigger] g[o])[nk + h.j]) is Ok
            &&& forall|t: int| 0 <= t < selo@.len() ==> (#[trigger] selo@[t] as int) < pos@.len()
            &&& keep(g, hv_keeps(*h, nk)) == Seq::new(selo@.len(), |t: int| g[selo@[t] as int])
        },
{
    let ghost s = *sh;
    let ghost av = view_aggs(aggs@);
    let ghost nk = s.keys@.len() as int;
    let ghost g = grp_rows(s, kouts@, pos@, av, f);
    let ghost fp = hv_keeps(*h, nk);
    proof {
        lemma_view_aggs_index(aggs@);
        assert(keep(g.take(0), fp) =~= Seq::<Row>::empty());
    }
    let na = sh.na;
    let m = pos.len();
    let hj = h.j;
    let mut selo: Vec<usize> = Vec::new();
    // the comparison as an integer test of the accumulators (parallel_having), when it compiles
    let hvo: Option<HavingCmp<'c>> = Some(*h);
    let tst = if sh.keys.len() > 0 {
        crate::agent::aggregation::dense::parallel_having::compile_hv(sh, kouts, aggs, 0, &hvo)
    } else {
        None
    };
    match tst {
        Some(t) => {
            let mut o: usize = 0;
            while o < m
                invariant
                    s == *sh,
                    shape_wf(s),
                    av == view_aggs(aggs@),
                    av.len() == na,
                    na == s.na,
                    aggs@.len() == na,
                    nk == s.keys@.len() as int,
                    g == grp_rows(s, kouts@, pos@, av, f),
                    fp == hv_keeps(*h, nk),
                    hvo == Some(*h),
                    forall|j2: int| 0 <= j2 < s.na ==> #[trigger] agg_shape(av[j2], s.tys@[j2], s.ops@[j2]),
                    forall|j2: int| 0 <= j2 < s.na ==> #[trigger] crate::agent::aggregation::dense::parallel_having::fin_agg(av[j2]),
                    crate::agent::aggregation::dense::parallel_having::hvt_ok(t, s, if t.all { Agg::CountStar } else { av[t.j as int] }, h.c@, kouts@),
                    !t.all && h.j == t.j && h.op == t.op && h.flip == t.flip,
                    m == pos@.len(),
                    cnt@.len() == m,
                    acc@.len() == m * s.na,
                    nn@.len() == nnlen(s, m as int),
                    forall|o2: int| 0 <= o2 < m ==> #[trigger] grp_cells(s, av, cnt@, acc@, nn@, f, o2),
                    forall|o2: int| 0 <= o2 < m ==> (#[trigger] pos@[o2]) < s.ng,
                    o <= m,
                    forall|o2: int| 0 <= o2 < o ==> #[trigger] grp_ok(av, f, o2),
                    forall|o2: int| 0 <= o2 < o ==> hv_truth(*h, (#[trigger] g[o2])[nk + h.j]) is Ok,
                    forall|t2: int| 0 <= t2 < selo@.len() ==> (#[trigger] selo@[t2] as int) < o,
                    keep(g.take(o as int), fp) == Seq::new(selo@.len(), |t2: int| g[selo@[t2] as int]),
                decreases m - o,
            {
                let pass = crate::agent::aggregation::dense::parallel_having::hv_eval(&t, sh, cnt, acc, nn, o);
                proof {
                    assert(grp_cells(s, av, cnt@, acc@, nn@, f, o as int));
                    assert(pos@[o as int] < s.ng);
                    crate::agent::aggregation::dense::parallel_having::lemma_entry(t, s, kouts@, av, f, pos@, cnt@, acc@, nn@, o as int, hvo, h.c@);
                    assert(g[o as int] == grp_row(s, kouts@, pos@, av, f, o as int));
                    assert(fp(g[o as int]) == pass);
                    lemma_keep_take(g, fp, o as int);
                }
                if pass {
                    selo.push(o);
                    proof {
                        assert(keep(g.take(o + 1), fp) =~= Seq::new(selo@.len(), |t2: int| g[selo@[t2] as int]));
                    }
                }
                o = o + 1;
            }
            proof {
                assert(g.take(m as int) =~= g);
            }
            return Some(selo);
        },
        None => {},
    }
    let mut o: usize = 0;
    while o < m
        invariant
            s == *sh,
            shape_wf(s),
            av == view_aggs(aggs@),
            av.len() == na,
            na == s.na,
            aggs@.len() == na,
            hj == h.j,
            hj < na,
            nk == s.keys@.len() as int,
            g == grp_rows(s, kouts@, pos@, av, f),
            fp == hv_keeps(*h, nk),
            forall|j2: int| 0 <= j2 < s.na ==> #[trigger] agg_shape(av[j2], s.tys@[j2], s.ops@[j2]),
            m == pos@.len(),
            cnt@.len() == m,
            acc@.len() == m * s.na,
            nn@.len() == nnlen(s, m as int),
            forall|o2: int| 0 <= o2 < m ==> #[trigger] grp_cells(s, av, cnt@, acc@, nn@, f, o2),
            o <= m,
            forall|o2: int| 0 <= o2 < o ==> #[trigger] grp_ok(av, f, o2),
            forall|o2: int| 0 <= o2 < o ==> hv_truth(*h, (#[trigger] g[o2])[nk + h.j]) is Ok,
            forall|t: int| 0 <= t < selo@.len() ==> (#[trigger] selo@[t] as int) < o,
            keep(g.take(o as int), fp) == Seq::new(selo@.len(), |t: int| g[selo@[t] as int]),
        decreases m - o,
    {
        let mut hval: SVal<'a> = SVal::Null;
        let mut j: usize = 0;
        while j < na
            invariant
                s == *sh,
                shape_wf(s),
                av == view_aggs(aggs@),
                av.len() == na,
                na == s.na,
                aggs@.len() == na,
                hj < na,
                forall|j2: int| 0 <= j2 < s.na ==> #[trigger] agg_shape(av[j2], s.tys@[j2], s.ops@[j2]),
                cnt@.len() == m,
                acc@.len() == m * s.na,
                nn@.len() == nnlen(s, m as int),
                o < m,
                grp_cells(s, av, cnt@, acc@, nn@, f, o as int),
                j <= na,
                forall|j2: int| 0 <= j2 < j ==> #[trigger] agg_value(av[j2], f(o as int, j2)) is Ok,
                hj < j ==> agg_value(av[hj as int], f(o as int, hj as int)) == Ok::<Val, SqlError>(hval@),
            decreases na - j,
        {
            proof {
                reveal(grp_cells);
                assert(cellv(av[j as int], s.tys@[j as int], cnt@[o as int] as int, vcount(s, cnt@, nn@, o as int, j as int),
                    acc@[cix(o as int, j as int, s.na as int)] as int, f(o as int, j as int)));
                assert(agg_shape(av[j as int], s.tys@[j as int], s.ops@[j as int]));
            }
            let v = cell_value(sh, aggs, cnt, acc, nn, o, j, Ghost(f))?;
            if j == hj {
                hval = v;
            }
            j = j + 1;
        }
        let t = if h.flip { cmp_truth_sval(h.op, h.c, hval) } else { cmp_truth_sval(h.op, hval, h.c) };
        let pass = match t {
            Ok(Truth::True) => true,
            Ok(_) => false,
            Err(_) => { return None; },
        };
        proof {
            assert(grp_ok(av, f, o as int));
            assert(g[o as int] == grp_row(s, kouts@, pos@, av, f, o as int));
            assert(g[o as int][nk + h.j] == grp_aggs(av, f, o as int)[h.j as int]);
            assert(g[o as int][nk + h.j] == hval@);
            assert(hv_truth(*h, g[o as int][nk + h.j]) == t);
            assert(fp(g[o as int]) == pass);
            lemma_keep_take(g, fp, o as int);
        }
        let ghost s0 = selo@;
        if pass {
            selo.push(o);
            proof {
                assert(keep(g.take(o + 1), fp) =~= Seq::new(selo@.len(), |t: int| g[selo@[t] as int]));
            }
        }
        o = o + 1;
    }
    proof {
        assert(g.take(m as int) =~= g);
    }
    Some(selo)
}

/// The output rows of the selected entries `selo` of the exact list: key columns of their dense groups, then their
/// aggregate values from the accumulators (`None`: too many rows, or a value outside the representation).
#[verifier::spinoff_prover]
fn having_out<'a>(sh: &Shape, kouts: &Vec<KeyOut>, aggs: &'a Vec<EAgg>, cnt: &Vec<i64>, acc: &Vec<i128>, nn: &Vec<i64>,
    pos: &Vec<usize>, selo: &Vec<usize>, Ghost(f): Ghost<spec_fn(int, int) -> Seq<Val>>) -> (r: Option<MRel<'a>>)
    requires
        shape_wf(*sh),
        kouts@.len() == sh.keys@.len(),
        forall|q: int| 0 <= q < sh.keys@.len() ==> keyout_wf(#[trigger] kouts@[q], vrad(*sh, q)),
        aggs@.len() == sh.na,
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(view_aggs(aggs@)[j], sh.tys@[j], sh.ops@[j]),
        cnt@.len() == pos@.len(),
        acc@.len() == pos@.len() * sh.na,
        nn@.len() == nnlen(*sh, pos@.len() as int),
        forall|o: int| 0 <= o < pos@.len() ==> #[trigger] grp_cells(*sh, view_aggs(aggs@), cnt@, acc@, nn@, f, o),
        forall|o: int| 0 <= o < pos@.len() ==> (#[trigger] pos@[o]) < sh.ng,
        forall|t: int| 0 <= t < selo@.len() ==> (#[trigger] selo@[t] as int) < pos@.len(),
    ensures
        r matches Some(out) ==> {
            let g = grp_rows(*sh, kouts@, pos@, view_aggs(aggs@), f);
            &&& mrel_wf(&out)
            &&& out.width == sh.keys@.len() + sh.na
            &&& mrel_rows(&out) == Seq::new(selo@.len(), |t: int| g[selo@[t] as int])
        },
{
    let ghost s = *sh;
    let ghost av = view_aggs(aggs@);
    let ghost pv = pos@;
    let ghost g = grp_rows(s, kouts@, pv, av, f);
    proof {
        lemma_view_aggs_index(aggs@);
    }
    let k = selo.len();
    if k >= 0x4000_0000 {
        return None;
    }
    // the passing entries' dense groups and aggregate columns
    let mut selp: Vec<usize> = Vec::with_capacity(k);
    let mut t: usize = 0;
    while t < k
        invariant
            k == selo@.len(),
            pv == pos@,
            forall|t2: int| 0 <= t2 < k ==> (#[trigger] selo@[t2] as int) < pos@.len(),
            t <= k,
            selp@.len() == t,
            forall|t2: int| 0 <= t2 < t ==> #[trigger] selp@[t2] == pv[selo@[t2] as int],
        decreases k - t,
    {
        selp.push(pos[selo[t]]);
        t = t + 1;
    }
    let mut cols = key_columns(sh, kouts, &selp);
    let ghost kc = cols@;
    let nk = sh.keys.len();
    let na = aggs.len();
    let mut j: usize = 0;
    while j < na
        invariant
            s == *sh,
            shape_wf(s),
            na == s.na,
            av == view_aggs(aggs@),
            aggs@.len() == na,
            nk == s.keys@.len(),
            k == selo@.len(),
            forall|t2: int| 0 <= t2 < k ==> (#[trigger] selo@[t2] as int) < pos@.len(),
            forall|j2: int| 0 <= j2 < s.na ==> #[trigger] agg_shape(av[j2], s.tys@[j2], s.ops@[j2]),
            cnt@.len() == pos@.len(),
            acc@.len() == pos@.len() * s.na,
            nn@.len() == nnlen(s, pos@.len() as int),
            forall|o2: int| 0 <= o2 < pos@.len() ==> #[trigger] grp_cells(s, av, cnt@, acc@, nn@, f, o2),
            j <= na,
            cols@.len() == nk + j,
            forall|q: int| 0 <= q < nk ==> #[trigger] cols@[q] == kc[q],
            forall|q: int| 0 <= q < j ==> (#[trigger] cols@[nk + q])@.len() == k,
            forall|q: int, t2: int| 0 <= q < j && 0 <= t2 < k ==>
                agg_value(av[q], f(selo@[t2] as int, q)) == Ok::<Val, SqlError>((#[trigger] cols@[nk + q]@[t2])@)
                && sval_ok(cols@[nk + q]@[t2]),
        decreases na - j,
    {
        let mut col: Vec<SVal<'a>> = Vec::with_capacity(k);
        let mut t: usize = 0;
        while t < k
            invariant
                s == *sh,
                shape_wf(s),
                na == s.na,
                av == view_aggs(aggs@),
                aggs@.len() == na,
                j < na,
                k == selo@.len(),
                forall|t2: int| 0 <= t2 < k ==> (#[trigger] selo@[t2] as int) < pos@.len(),
                forall|j2: int| 0 <= j2 < s.na ==> #[trigger] agg_shape(av[j2], s.tys@[j2], s.ops@[j2]),
                cnt@.len() == pos@.len(),
                acc@.len() == pos@.len() * s.na,
                nn@.len() == nnlen(s, pos@.len() as int),
                forall|o2: int| 0 <= o2 < pos@.len() ==> #[trigger] grp_cells(s, av, cnt@, acc@, nn@, f, o2),
                t <= k,
                col@.len() == t,
                forall|t2: int| 0 <= t2 < t ==> agg_value(av[j as int], f(selo@[t2] as int, j as int))
                    == Ok::<Val, SqlError>((#[trigger] col@[t2])@) && sval_ok(col@[t2]),
            decreases k - t,
        {
            let o = selo[t];
            proof {
                lemma_view_aggs_index(aggs@);
                assert(grp_cells(s, av, cnt@, acc@, nn@, f, o as int));
                reveal(grp_cells);
                assert(cellv(av[j as int], s.tys@[j as int], cnt@[o as int] as int, vcount(s, cnt@, nn@, o as int, j as int),
                    acc@[cix(o as int, j as int, s.na as int)] as int, f(o as int, j as int)));
                assert(agg_shape(av[j as int], s.tys@[j as int], s.ops@[j as int]));
            }
            let v = match cell_value(sh, aggs, cnt, acc, nn, o, j, Ghost(f)) {
                Some(v) => v,
                None => { return None; },
            };
            col.push(v);
            t = t + 1;
        }
        let ghost c0 = cols@;
        cols.push(col);
        proof {
            assert forall|q: int| 0 <= q < nk implies #[trigger] cols@[q] == kc[q] by {
                assert(cols@[q] == c0[q]);
            }
            assert forall|q: int| 0 <= q < j + 1 implies (#[trigger] cols@[nk + q])@.len() == k by {
                if q < j {
                    assert(cols@[nk + q] == c0[nk + q]);
                }
            }
            assert forall|q: int, t2: int| 0 <= q < j + 1 && 0 <= t2 < k implies
                agg_value(av[q], f(selo@[t2] as int, q)) == Ok::<Val, SqlError>((#[trigger] cols@[nk + q]@[t2])@)
                && sval_ok(cols@[nk + q]@[t2]) by {
                if q < j {
                    assert(cols@[nk + q] == c0[nk + q]);
                }
            }
        }
        j = j + 1;
    }
    let width = cols.len();
    let out = MRel { width, len: k, cols };
    proof {
        assert forall|q: int| 0 <= q < out.width implies (#[trigger] out.cols@[q])@.len() == out.len by {
            if q >= nk {
                assert(out.cols@[nk + (q - nk)] == out.cols@[q]);
            } else {
                assert(out.cols@[q] == kc[q]);
            }
        }
        assert forall|q: int, t2: int| 0 <= q < out.width && 0 <= t2 < out.len implies sval_ok(#[trigger] out.cols@[q]@[t2]) by {
            if q >= nk {
                assert(out.cols@[nk + (q - nk)] == out.cols@[q]);
            } else {
                assert(out.cols@[q] == kc[q]);
            }
        }
        assert(mrel_wf(&out));
        let kept = Seq::new(selo@.len(), |t2: int| g[selo@[t2] as int]);
        assert forall|t2: int| 0 <= t2 < k implies #[trigger] mrel_rows(&out)[t2] == kept[t2] by {
            let o = selo@[t2] as int;
            let r1 = mrel_rows(&out)[t2];
            let r2 = g[o];
            assert(r2 == kdec(s, kouts@, pv[o] as int) + grp_aggs(av, f, o));
            assert(r1 == mrel_row(&out, t2));
            assert forall|q: int| 0 <= q < out.width implies #[trigger] r1[q] == r2[q] by {
                if q >= nk {
                    assert(out.cols@[nk + (q - nk)] == out.cols@[q]);
                    assert(agg_value(av[q - nk], f(o, q - nk)) == Ok::<Val, SqlError>((out.cols@[nk + (q - nk)]@[t2])@));
                } else {
                    assert(out.cols@[q] == kc[q]);
                    assert(selp@[t2] == pv[o]);
                }
            }
            assert(r1 =~= r2);
        }
        assert(mrel_rows(&out) =~= kept);
    }
    Some(out)
}

/// `GROUP BY keys` with `aggs` over the rows of the tuple list, then the HAVING condition `pred` (the comparison
/// `h` of an aggregate with a constant): only the passing groups' rows are built (`having_sel`, then their key and
/// aggregate columns). `None`: as `par_group_by_core`, and also keys read by row id or an error of the comparison.
#[verifier::spinoff_prover]
fn par_group_having_core<'a, 'b, 'c>(env: &Env<'a, 'b>, rids: &Vec<Vec<u32>>, rn: usize, Ghost(rs): Ghost<RowSet>, par: &Par,
    keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, h: &HavingCmp<'c>, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(input): Ghost<Query>, Ghost(pred): Ghost<Pred>) -> (r: Result<MRel<'a>, bool>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), rids@ == rs.ids@, rn == rs.n,
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        shared_ok(par, rs.ids@),
        h.j < aggs@.len(),
        having_view(db, svals_view(env.ctx@), pred, keys@.len() as int, (keys@.len() + aggs@.len()) as int, *h),
    ensures
        r matches Ok(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::Filter { pred, input: Box::new(Query::GroupBy { keys: view_exprs(keys@),
                aggs: view_aggs(aggs@), input: Box::new(input) }) }, mrel_rows(&m)),
{
    let ghost c = svals_view(env.ctx@);
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
        lemma_ids_ok(db, env.inputs@, &rs);
    }
    let hasnull = null_scan(rids, rn, par, dispatch);
    // `Err(false)`: the plain grouping fails the same way (no retry); `Err(true)`: it may still apply
    let (shp, kouts, _ksrc, ident) = match compile_shape2(env, rids, rn, Ghost(rs), keys, aggs, &hasnull, par, false, false, dispatch, Ghost(db)) {
        Some(x) => x,
        None => { return Err(false); },
    };
    if !ident {
        return Err(true);
    }
    let sha = Arc::new(shp);
    let (l, rsg, _) = match group_list(env, rids, rn, Ghost(rs), &sha, par, dispatch, Ghost(db), Ghost(input), false, false) {
        Some(x) => x,
        None => { return Err(false); },
    };
    let ghost rs2 = rsg@;
    let ghost rows = src_rows(db, env.inputs@, &rs2);
    let sh: &Shape = &*sha;
    let ghost s = *sh;
    let CList { pos, cnt, acc, nn } = l;
    let ghost (pv, cv, avv, nv) = (pos@, cnt@, acc@, nn@);
    let ghost n = rs2.n as int;
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost args = gargs_of(db, c, rows, kv, av);
    let ghost outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts@, pv[o] as int));
    let ghost f = gcol_of(ks, args, outkeys, n);
    proof {
        lemma_having_prep(db, env, &rs2, s, kouts@, kv, av, pv, cv, avv, nv);
    }
    let selo = match having_sel(sh, &kouts, aggs, h, &cnt, &acc, &nn, &pos, Ghost(f)) {
        Some(x) => x,
        None => { return Err(true); },
    };
    let ghost g = grp_rows(s, kouts@, pv, av, f);
    let ghost nki = kv.len() as int;
    let ghost w = (kv.len() + av.len()) as int;
    let out = match having_out(sh, &kouts, aggs, &cnt, &acc, &nn, &pos, &selo, Ghost(f)) {
        Some(o) => o,
        None => { return Err(true); },
    };
    proof {
        lemma_grp_bag(db, c, rows, input, kv, av, s, kouts@, pv, cv, avv, nv, n);
        assert forall|o: int| 0 <= o < g.len() implies (#[trigger] g[o]).len() == w && hv_truth(*h, g[o][nki + h.j]) is Ok by {}
        lemma_having_filter(db, c, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, pred, g, nki, w, *h);
    }
    Ok(out)
}

/// `par_group_by_own` followed by the HAVING comparison `h` (the condition `pred`), only the passing groups' rows
/// built (`Err`: the tuple list back, this path does not apply).
pub fn par_group_having_own<'a, 'b, 'c>(env: &Env<'a, 'b>, rs: RowSet, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>,
    h: &HavingCmp<'c>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>,
    Ghost(pred): Ghost<Pred>) -> (r: Result<MRel<'a>, (RowSet, bool)>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
        h.j < aggs@.len(),
        having_view(db, svals_view(env.ctx@), pred, keys@.len() as int, (keys@.len() + aggs@.len()) as int, *h),
    ensures
        r matches Ok(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::Filter { pred, input: Box::new(Query::GroupBy { keys: view_exprs(keys@),
                aggs: view_aggs(aggs@), input: Box::new(input) }) }, mrel_rows(&m)),
        r matches Err((r2, _)) ==> rowset_wf(db, env.inputs@, &r2)
            && bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &r2)),
{
    if !quick_shape_ok(keys, aggs) || crate::agent::aggregation::dense::case_argument_check::aggs_case(aggs) {
        return Err((rs, true));
    }
    let ghost rsg = rs;
    let n = rs.n;
    // the shared list even for one worker: the partitioned grouping then applies to wide group ranges too
    if n >= 2 * CHUNK_ROWS {
        let shared = Arc::new(rs.ids);
        let par = Par { workers, shared: Some(shared.clone()), all: false };
        let idr: &Vec<Vec<u32>> = &*shared;
        match par_group_having_core(env, idr, n, Ghost(rsg), &par, keys, aggs, h, dispatch, Ghost(db), Ghost(input), Ghost(pred)) {
            Ok(m) => Ok(m),
            Err(retry) => {
                let r2 = RowSet { n, ids: copy_lists(idr) };
                proof {
                    lemma_rowset_copy(db, env.inputs@, &rsg, &r2);
                }
                Err((r2, retry))
            },
        }
    } else {
        let par = Par { workers, shared: None, all: false };
        match par_group_having_core(env, &rs.ids, n, Ghost(rsg), &par, keys, aggs, h, dispatch, Ghost(db), Ghost(input), Ghost(pred)) {
            Ok(m) => Ok(m),
            Err(retry) => Err((rs, retry)),
        }
    }
}

/// `par_group_by` over the shared id lists of the tuple list `rs` (they are not copied; `None`: as `par_group_by`).
pub fn par_group_by_shared<'a, 'b>(env: &Env<'a, 'b>, shared: &Arc<Vec<Vec<u32>>>, n: usize, Ghost(rs): Ghost<RowSet>,
    keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), (**shared)@ == rs.ids@, n == rs.n,
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    if !quick_shape_ok(keys, aggs) {
        return None;
    }
    let par = Par { workers, shared: Some(shared.clone()), all: false };
    let idr: &Vec<Vec<u32>> = &**shared;
    par_group_by_core(env, idr, n, Ghost(rs), &par, keys, aggs, dispatch, Ghost(db), Ghost(input))
}

/// `par_group_having_own` over the shared id lists of the tuple list `rs` (`Err(retry)`: as there; the lists kept).
pub fn par_group_having_shared<'a, 'b, 'c>(env: &Env<'a, 'b>, shared: &Arc<Vec<Vec<u32>>>, n: usize, Ghost(rs): Ghost<RowSet>,
    keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, h: &HavingCmp<'c>, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>, Ghost(pred): Ghost<Pred>) -> (r: Result<MRel<'a>, bool>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), (**shared)@ == rs.ids@, n == rs.n,
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
        h.j < aggs@.len(),
        having_view(db, svals_view(env.ctx@), pred, keys@.len() as int, (keys@.len() + aggs@.len()) as int, *h),
    ensures
        r matches Ok(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::Filter { pred, input: Box::new(Query::GroupBy { keys: view_exprs(keys@),
                aggs: view_aggs(aggs@), input: Box::new(input) }) }, mrel_rows(&m)),
{
    if !quick_shape_ok(keys, aggs) {
        return Err(true);
    }
    let par = Par { workers, shared: Some(shared.clone()), all: false };
    let idr: &Vec<Vec<u32>> = &**shared;
    par_group_having_core(env, idr, n, Ghost(rs), &par, keys, aggs, h, dispatch, Ghost(db), Ghost(input), Ghost(pred))
}

pub open spec fn having_view<'c>(db: Database, c: Row, pred: Pred, nk: int, w: int, hv: HavingCmp<'c>) -> bool {
    forall|r: Row| r.len() == w ==> #[trigger] eval_pred(db, c + r, pred) == hv_truth(hv, r[nk + hv.j])
}

} // verus!

