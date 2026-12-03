//! The plan kinds of a WHERE conjunct with subqueries (`SubEntry`: a constant, an IN set, a comparison with a
//! constant, a decorrelated lookup, a semi-join, lazy index scans and aggregates, aggregates indexed by key, a
//! memoized subquery) and what each plan must satisfy (`sub_entry_ok`, `subs_ok`). The plans are built and
//! evaluated in `subqueries`; filters, joins and the totality check read them.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::link::join::keep;
use crate::spec::relation::agg_value;
use crate::flat_tables::TABLE_COUNT;
use crate::agent::values::sql_values::{SVal, svals_ok, svals_view};
use crate::agent::relations::inputs_and_tuples::{
    Env, full_tuple, env_row, Input, posmap_ok, conj_views, RowSet, src_rows, inputs_wf, rowset_wf, input_len
};
use crate::agent::storage_access::key_indexes::{KIx, kix_ok};
use crate::agent::storage_access::base_tables::table_width;
use crate::agent::storage_access::typed_column_reads::{TyCol, TyChk, tycol_of, chks_wf, chk_holds};

verus! {

/// Largest value range of a dense integer set (one byte per value of the range).
pub const SET_RANGE_MAX: i128 = 0x4000_0000;

/// A dense set of integers: `bits[k]` holds for the member `lo + k`.
pub struct IntSet {
    pub lo: i64,
    pub bits: Arc<Vec<bool>>,
}

pub open spec fn set_has(s: IntSet, x: int) -> bool {
    s.lo as int <= x < s.lo as int + (*s.bits)@.len() && (*s.bits)@[x - s.lo as int]
}

pub open spec fn vals_has(vals: Seq<i64>, n: int, x: int) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] vals[i] as int == x
}

/// The set of the values (`None`: their range exceeds `SET_RANGE_MAX`).
pub fn build_set(vals: &Vec<i64>) -> (r: Option<IntSet>)
    ensures r matches Some(s) ==> forall|x: int| set_has(s, x) == vals_has(vals@, vals@.len() as int, x),
{
    let n = vals.len();
    if n == 0 {
        let s = IntSet { lo: 0, bits: Arc::new(Vec::new()) };
        return Some(s);
    }
    let mut lo = vals[0];
    let mut hi = vals[0];
    let mut i: usize = 1;
    while i < n
        invariant
            n == vals@.len(),
            1 <= i <= n,
            lo <= hi,
            forall|j: int| 0 <= j < i ==> lo <= #[trigger] vals@[j] <= hi,
        decreases n - i,
    {
        let v = vals[i];
        if v < lo {
            lo = v;
        }
        if v > hi {
            hi = v;
        }
        i = i + 1;
    }
    let range: i128 = hi as i128 - lo as i128 + 1;
    if range > SET_RANGE_MAX {
        return None;
    }
    let size = range as usize;
    let mut bits: Vec<bool> = vec![false; size];
    proof {
        assert forall|x: int| 0 <= x < size implies !(#[trigger] bits@[x]) by {}
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == vals@.len(),
            i <= n,
            size as int == hi as int - lo as int + 1,
            bits@.len() == size,
            forall|j: int| 0 <= j < n ==> lo <= #[trigger] vals@[j] <= hi,
            forall|x: int| 0 <= x < size ==> #[trigger] bits@[x] == vals_has(vals@, i as int, lo as int + x),
        decreases n - i,
    {
        let v = vals[i];
        proof { assert(lo <= vals@[i as int] <= hi); }
        let d = (v as i128 - lo as i128) as usize;
        let ghost before = bits@;
        bits.set(d, true);
        proof {
            assert forall|x: int| 0 <= x < size implies #[trigger] bits@[x] == vals_has(vals@, i as int + 1, lo as int + x) by {
                if x == d as int {
                    assert(vals@[i as int] as int == lo as int + x);
                } else {
                    assert(bits@[x] == before[x]);
                    if vals_has(vals@, i as int + 1, lo as int + x) {
                        let j = choose|j: int| 0 <= j < i as int + 1 && #[trigger] vals@[j] as int == lo as int + x;
                        assert(j < i);
                    }
                    if vals_has(vals@, i as int, lo as int + x) {
                        let j = choose|j: int| 0 <= j < i as int && #[trigger] vals@[j] as int == lo as int + x;
                        assert(0 <= j < i as int + 1);
                    }
                }
            }
        }
        i = i + 1;
    }
    let s = IntSet { lo, bits: Arc::new(bits) };
    proof {
        assert forall|x: int| set_has(s, x) == vals_has(vals@, n as int, x) by {
            if vals_has(vals@, n as int, x) {
                let j = choose|j: int| 0 <= j < n as int && #[trigger] vals@[j] as int == x;
                assert(lo <= vals@[j] <= hi);
                assert(bits@[x - lo as int] == vals_has(vals@, n as int, lo as int + (x - lo as int)));
            }
            if set_has(s, x) {
                assert(bits@[x - lo as int] == vals_has(vals@, n as int, lo as int + (x - lo as int)));
            }
        }
    }
    Some(s)
}

/// How one conjunct of a block is evaluated.
pub enum SubEntry<'a> {
    /// By `ev_pred` on the conjunct itself.
    Plain,
    /// A constant truth value (the conjunct's outcome on every full tuple).
    Const(Truth),
    /// Membership of the integer value of `key` in `set` (negated when `neg`), two-valued.
    InSet { key: &'a EExpr, set: IntSet, neg: bool },
    /// The comparison `e op c` (`c op e` when `flip`) of the value of `e` with the constant `c`.
    CmpConst { op: CmpOp, e: &'a EExpr, c: SVal<'a>, flip: bool },
    /// The comparison of the value of `e` with the scalar the lookup gives for the tuple's outer key values.
    Lookup { op: CmpOp, e: &'a EExpr, flip: bool, lk: Lookup<'a> },
    /// The existence (negated when `neg`) of an inner row of the outer key `key` passing the residuals `res`.
    Semi { key: &'a EExpr, ix: KeyIndex, res: Vec<Resid<'a>>, neg: bool },
    /// The existence (negated when `neg`) of a row of the scan's bucket of the outer key that matches (lazy;
    /// `pre`: the answers precomputed for some rows of one input, `candidate_row_answers`).
    IxSemi { sc: IxScan<'a>, neg: bool, pre: Option<SemiPre> },
    /// The comparison of the value of `e` with the scalar of the lazy aggregate over the outer key's bucket (`pre`:
    /// the scalars precomputed for some rows of one input).
    IxAgg { op: CmpOp, e: &'a EExpr, flip: bool, la: IxAggPlan<'a>, pre: Option<AggPre<'a>> },
    /// The comparison of the value of `e` with the scalar of the aggregate over the materialized inner block's rows
    /// of the outer key (`indexed_correlated_aggregates`).
    MAgg { op: CmpOp, e: &'a EExpr, flip: bool, ma: MAggPlan<'a> },
    /// The comparison of the value of `e` with the scalar of the subquery for the group of the tuple's row of one
    /// input (`memoized_subqueries`: the subquery evaluated once per group).
    MemoCmp { op: CmpOp, e: &'a EExpr, flip: bool, mm: Memo<'a> },
}

/// The answers of a lazy EXISTS plan precomputed for rows of base input `k`: `st[r]` is 0 (not computed), 1 (the
/// conjunct is `False`) or 2 (`True`) on every full tuple whose row of input `k` is `r`.
pub struct SemiPre {
    pub k: usize,
    pub st: Vec<u8>,
}

pub open spec fn semi_pre_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, pr: SemiPre) -> bool {
    forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && pr.k < tup.len() && (tup[pr.k as int] as int) < pr.st@.len()
        && pr.st@[tup[pr.k as int] as int] != 0 ==>
        #[trigger] eval_pred(db, env_row(db, env, tup), p) == Ok::<Truth, SqlError>(truth_of(pr.st@[tup[pr.k as int] as int] == 2))
}

/// The scalars of a lazy aggregate plan precomputed for rows of base input `k`: `vals[x]` on every full tuple whose
/// row of input `k` is `ids[x]`.
pub struct AggPre<'a> {
    pub k: usize,
    pub ids: Vec<u32>,
    pub vals: Vec<SVal<'a>>,
}

/// The scalar a lazy aggregate plan compares with on the row.
pub open spec fn ixagg_scalar<'a>(db: Database, la: IxAggPlan<'a>, row: Row) -> Result<Val, SqlError> {
    match agg_value(view_agg(*la.agg), ix_args(db, la.sc, view_agg(*la.agg), row)) {
        Ok(v) => mul_scalar(la.mul, v),
        Err(x) => Err::<Val, SqlError>(x),
    }
}

pub open spec fn agg_pre_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, la: IxAggPlan<'a>, pr: AggPre<'a>) -> bool {
    &&& pr.ids@.len() == pr.vals@.len()
    &&& forall|tup: Seq<u32>, x: int|
            #![trigger ixagg_scalar(db, la, env_row(db, env, tup)), pr.vals@[x]]
            full_tuple(db, env.inputs@, tup) && 0 <= x < pr.ids@.len() && pr.k < tup.len()
            && tup[pr.k as int] == pr.ids@[x] ==>
            ixagg_scalar(db, la, env_row(db, env, tup)) == Ok::<Val, SqlError>(pr.vals@[x]@)
}

/// The per-conjunct evaluation plans of a block (`entries[j]` for conjunct `j`).
pub struct Subs<'a> {
    pub entries: Vec<SubEntry<'a>>,
}

pub open spec fn int_key(db: Database, row: Row, key: EExpr) -> bool {
    eval_expr(db, row, view_expr(key)) matches Ok(Val::Int(_))
}

pub open spec fn key_val(db: Database, row: Row, key: EExpr) -> int {
    eval_expr(db, row, view_expr(key))->Ok_0->Int_0
}

pub open spec fn in_set_ok(db: Database, row: Row, p: Pred, key: EExpr, set: IntSet, neg: bool) -> bool {
    &&& int_key(db, row, key)
    &&& eval_pred(db, row, p) == Ok::<Truth, SqlError>(truth_of(set_has(set, key_val(db, row, key)) != neg))
}

#[verifier::opaque]
pub open spec fn cmp_const_ok<'a>(db: Database, row: Row, p: Pred, op: CmpOp, e: EExpr, c: SVal<'a>, flip: bool) -> bool {
    &&& eval_expr(db, row, view_expr(e)) is Ok
    &&& eval_pred(db, row, p) == if flip {
            cmp_truth(op, c@, eval_expr(db, row, view_expr(e))->Ok_0)
        } else {
            cmp_truth(op, eval_expr(db, row, view_expr(e))->Ok_0, c@)
        }
}

/// The plan of conjunct `j` answers it on every full tuple of the block.
pub open spec fn sub_entry_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, e: SubEntry<'a>) -> bool {
    match e {
        SubEntry::Plain => true,
        SubEntry::Const(t) => forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==>
            #[trigger] eval_pred(db, env_row(db, env, tup), p) == Ok::<Truth, SqlError>(t),
        SubEntry::InSet { key, set, neg } => forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==>
            #[trigger] in_set_ok(db, env_row(db, env, tup), p, *key, set, neg),
        SubEntry::CmpConst { op, e, c, flip } => forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==>
            #[trigger] cmp_const_ok(db, env_row(db, env, tup), p, op, *e, c, flip),
        SubEntry::Lookup { op, e, flip, lk } => lookup_wf(lk) && forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==>
            #[trigger] lookup_ok(db, env_row(db, env, tup), p, op, *e, flip, lk),
        SubEntry::Semi { key, ix, res, neg } => kix_wf(ix) && res_wf(ix, res@) && forall|tup: Seq<u32>|
            full_tuple(db, env.inputs@, tup) ==> #[trigger] semi_ok(db, env_row(db, env, tup), p, *key, ix, res@, neg),
        SubEntry::IxSemi { sc, neg, pre } => scan_wf(db, sc) && (forall|tup: Seq<u32>|
            full_tuple(db, env.inputs@, tup) ==> #[trigger] ixsemi_ok(db, env_row(db, env, tup), p, sc, neg))
            && (pre matches Some(pr) ==> semi_pre_ok(db, env, p, pr)),
        SubEntry::IxAgg { op, e, flip, la, pre } => scan_wf(db, la.sc) && (forall|tup: Seq<u32>|
            full_tuple(db, env.inputs@, tup) ==> #[trigger] ixagg_ok(db, env_row(db, env, tup), p, op, *e, flip, la))
            && (pre matches Some(pr) ==> agg_pre_ok(db, env, la, pr)),
        SubEntry::MAgg { op, e, flip, ma } => magg_wf(db, ma) && forall|tup: Seq<u32>|
            full_tuple(db, env.inputs@, tup) ==> #[trigger] magg_ok(db, env_row(db, env, tup), p, op, *e, flip, ma),
        SubEntry::MemoCmp { op, e, flip, mm } => memo_wf(db, env, mm) && forall|tup: Seq<u32>|
            full_tuple(db, env.inputs@, tup) ==> #[trigger] cmp_const_ok(db, env_row(db, env, tup), p, op, *e,
                mm.vals@[gid_of(mm.mode, mm.k, tup)], flip),
    }
}

/// A precomputed plan (anything but `Plain`) stands for a conjunct that evaluates without error on every full tuple.
pub open spec fn entry_total<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, e: SubEntry<'a>) -> bool {
    e is Plain || forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] eval_pred(db, env_row(db, env, tup), p) is Ok
}

pub open spec fn subs_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<&'a EPred>, subs: &Subs<'a>) -> bool {
    &&& subs.entries@.len() == conjs.len()
    &&& forall|j: int| 0 <= j < conjs.len() ==> sub_entry_ok(db, env, view_pred(*conjs[j]), #[trigger] subs.entries@[j])
    &&& forall|j: int| 0 <= j < conjs.len() ==> entry_total(db, env, view_pred(*conjs[j]), #[trigger] subs.entries@[j])
}

/// Conjunct `j` is evaluated by `ev_pred` (so it may be evaluated on any tuple, not only full ones).
pub open spec fn conj_plain<'a>(subs: &Subs<'a>, j: int) -> bool {
    subs.entries@[j] is Plain
}

pub fn plain_subs<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, Ghost(db): Ghost<Database>) -> (s: Subs<'a>)
    ensures
        subs_ok(db, env, conjs@, &s),
        forall|j: int| 0 <= j < conjs@.len() ==> conj_plain(&s, j),
{
    let n = conjs.len();
    let mut entries: Vec<SubEntry<'a>> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < n
        invariant
            n == conjs@.len(),
            j <= n,
            entries@.len() == j,
            forall|x: int| 0 <= x < j ==> (#[trigger] entries@[x]) is Plain,
        decreases n - j,
    {
        entries.push(SubEntry::Plain);
        j = j + 1;
    }
    Subs { entries }
}

pub open spec fn conjs_true(db: Database, env: Row, cs: Seq<Pred>) -> bool {
    forall|k: int| 0 <= k < cs.len() ==> #[trigger] eval_pred(db, env, cs[k]) == Ok::<Truth, SqlError>(Truth::True)
}

pub open spec fn rest_true(db: Database, ctx: Row, cs: Seq<Pred>) -> spec_fn(Row) -> bool {
    |r: Row| conjs_true(db, ctx + r, cs)
}

pub open spec fn key_is(ip: int, x: int) -> spec_fn(Row) -> bool {
    |r: Row| r[ip] == Val::Int(x)
}

/// A lookup from outer key values to per-group scalars: group `q` has the integer keys `gk[m][q]` and the scalar
/// `scal[q]`; an outer row with no group gets `dflt`. `ix` chains the groups by their first key (`ix.keys == gk[0]`).
pub struct Lookup<'a> {
    /// Environment positions of the outer key values.
    pub opos: Vec<usize>,
    pub gk: Vec<Vec<i64>>,
    pub scal: Vec<SVal<'a>>,
    pub dflt: SVal<'a>,
    pub ix: KeyIndex,
}

pub open spec fn lookup_wf<'a>(lk: Lookup<'a>) -> bool {
    let nk = lk.opos@.len();
    let ng = lk.scal@.len();
    &&& nk >= 1
    &&& lk.gk@.len() == nk
    &&& forall|m: int| 0 <= m < nk ==> (#[trigger] lk.gk@[m])@.len() == ng
    &&& kix_wf(lk.ix)
    &&& lk.ix.keys@ == lk.gk@[0]@
}

pub open spec fn group_hit<'a>(lk: Lookup<'a>, q: int, row: Row) -> bool {
    forall|m: int| 0 <= m < lk.opos@.len() ==> row[#[trigger] lk.opos@[m] as int] == Val::Int(lk.gk@[m]@[q] as int)
}

pub open spec fn cmp3(op: CmpOp, a: Val, b: Val, flip: bool) -> Result<Truth, SqlError> {
    if flip { cmp_truth(op, b, a) } else { cmp_truth(op, a, b) }
}

/// On the row, `p` compares the value of `e` with the scalar of the row's group (or the default).
#[verifier::opaque]
pub open spec fn lookup_ok<'a>(db: Database, row: Row, p: Pred, op: CmpOp, e: EExpr, flip: bool, lk: Lookup<'a>) -> bool {
    let ng = lk.scal@.len();
    let va = eval_expr(db, row, view_expr(e))->Ok_0;
    &&& forall|m: int| 0 <= m < lk.opos@.len() ==> (#[trigger] lk.opos@[m]) < row.len()
    &&& eval_expr(db, row, view_expr(e)) is Ok
    &&& forall|q: int| 0 <= q < ng && #[trigger] group_hit(lk, q, row) ==>
            eval_pred(db, row, p) == cmp3(op, va, lk.scal@[q]@, flip)
    &&& (forall|q: int| 0 <= q < ng ==> !#[trigger] group_hit(lk, q, row)) ==>
            eval_pred(db, row, p) == cmp3(op, va, lk.dflt@, flip)
}

/// No row (the end of a chain).
pub const NONE_IX: u32 = 0xffff_ffff;

/// Row `t` is on the chain starting at `cur` (each step goes to a smaller row).
pub open spec fn in_chain(next: Seq<u32>, cur: u32, t: int) -> bool
    decreases cur,
{
    if cur == NONE_IX || cur as int >= next.len() {
        false
    } else if cur as int == t {
        true
    } else {
        let nx = next[cur as int];
        if nx != NONE_IX && nx < cur { in_chain(next, nx, t) } else { false }
    }
}

/// The inner rows by key: `keys[t]` is row `t`'s key; the chain from `head[x - lo]` lists exactly the rows of key `x`.
pub struct KeyIndex {
    pub keys: Vec<i64>,
    pub lo: i64,
    pub head: Vec<u32>,
    pub next: Vec<u32>,
}

pub open spec fn kix_wf(ix: KeyIndex) -> bool {
    let n = ix.keys@.len();
    &&& ix.next@.len() == n
    &&& n < NONE_IX
    &&& forall|r: int| 0 <= r < n ==> (#[trigger] ix.next@[r]) == NONE_IX || ix.next@[r] < r
    &&& forall|s: int| 0 <= s < ix.head@.len() ==> (#[trigger] ix.head@[s]) == NONE_IX || ix.head@[s] < n
    &&& forall|r: int| 0 <= r < n ==> ix.lo as int <= #[trigger] ix.keys@[r] < ix.lo as int + ix.head@.len()
            && in_chain(ix.next@, ix.head@[ix.keys@[r] - ix.lo], r)
    &&& forall|s: int, t: int| 0 <= s < ix.head@.len() && #[trigger] in_chain(ix.next@, ix.head@[s], t) ==>
            0 <= t < n && ix.keys@[t] as int == ix.lo as int + s
}

pub open spec fn resid_cmps_true(rops: Seq<CmpOp>, ris: Seq<usize>, ros: Seq<usize>, rfl: Seq<bool>, row: Row, r: Row) -> bool {
    forall|q: int| 0 <= q < rops.len() ==>
        #[trigger] cmp3(rops[q], r[ris[q] - row.len()], row[ros[q] as int], rfl[q]) == Ok::<Truth, SqlError>(Truth::True)
}

pub open spec fn key_resid(ip: int, x: int, rops: Seq<CmpOp>, ris: Seq<usize>, ros: Seq<usize>, rfl: Seq<bool>, row: Row)
    -> spec_fn(Row) -> bool {
    |r: Row| r[ip] == Val::Int(x) && resid_cmps_true(rops, ris, ros, rfl, row, r)
}

pub open spec fn semi_match(db: Database, ctx: Row, rv: Seq<Pred>, ip: int, x: int, rops: Seq<CmpOp>, ris: Seq<usize>,
    ros: Seq<usize>, rfl: Seq<bool>, row: Row) -> spec_fn(Row) -> bool {
    |r: Row| rest_true(db, ctx, rv)(r) && key_resid(ip, x, rops, ris, ros, rfl, row)(r)
}

/// One residual of a semi-join plan: the comparison of the outer value at `opos` with the inner rows' values `vals`.
pub struct Resid<'a> {
    pub op: CmpOp,
    pub opos: usize,
    pub flip: bool,
    pub vals: Vec<SVal<'a>>,
}

pub open spec fn semi_good<'a>(res: Seq<Resid<'a>>, row: Row, t: int) -> bool {
    forall|q: int| 0 <= q < res.len() ==>
        #[trigger] cmp3(res[q].op, res[q].vals@[t]@, row[res[q].opos as int], res[q].flip) == Ok::<Truth, SqlError>(Truth::True)
}

pub open spec fn semi_has<'a>(ix: KeyIndex, res: Seq<Resid<'a>>, row: Row, x: int) -> bool {
    exists|t: int| 0 <= t < ix.keys@.len() && ix.keys@[t] as int == x && #[trigger] semi_good(res, row, t)
}

pub open spec fn res_wf<'a>(ix: KeyIndex, res: Seq<Resid<'a>>) -> bool {
    forall|q: int| 0 <= q < res.len() ==> (#[trigger] res[q]).vals@.len() == ix.keys@.len()
}

pub open spec fn semi_ok<'a>(db: Database, row: Row, p: Pred, key: EExpr, ix: KeyIndex, res: Seq<Resid<'a>>, neg: bool) -> bool {
    &&& int_key(db, row, key)
    &&& forall|q: int| 0 <= q < res.len() ==> (#[trigger] res[q]).opos < row.len()
    &&& eval_pred(db, row, p) == Ok::<Truth, SqlError>(truth_of(semi_has(ix, res, row, key_val(db, row, key)) != neg))
}

/// A lazy scan of one base table through a key index of the inner key column: the rows of a correlated subquery
/// `[SELECT ..] FROM t WHERE t.k = outer AND residuals AND rest` are, per outer row, the rows of the index bucket
/// of the outer key value, checked one by one against the residual comparisons of an inner and an outer column and
/// the other conjuncts (which read no outer position: they are evaluated in the null context `ctx2`).
pub struct IxScan<'a> {
    /// The inner base table.
    pub t: usize,
    /// Environment position of the indexed inner key column (column `kpos - ctx2.len()` of `t`).
    pub kpos: usize,
    /// The key index of that column.
    pub kix: KIx,
    /// Environment position of the outer key.
    pub opos: usize,
    /// The residual comparisons `Col(ris[q]) rops[q] Col(ros[q])` (operands swapped when `rfl[q]`).
    pub rops: Vec<CmpOp>,
    pub ris: Vec<usize>,
    pub ros: Vec<usize>,
    pub rfl: Vec<bool>,
    /// The conjuncts reading no outer position.
    pub rest: Vec<&'a EPred>,
    /// The inner evaluation environment: the null context and the one base-table input.
    pub ctx2: Vec<SVal<'a>>,
    pub inputs: Vec<Input<'a>>,
    pub posmap: Vec<(usize, usize)>,
    /// The typed form of the residuals' inner columns and of the rest, when every part has one.
    pub ty: Option<TyScan>,
}

pub open spec fn scan_wf<'a>(db: Database, sc: IxScan<'a>) -> bool {
    let hi = sc.ctx2@.len();
    let t = sc.t as int;
    &&& sc.t < TABLE_COUNT
    &&& hi <= sc.kpos < hi + table_width(t)
    &&& kix_ok(sc.kix, db.tables[t], sc.kpos - hi)
    &&& svals_ok(sc.ctx2@)
    &&& sc.inputs@ == seq![Input::<'a>::Base(sc.t)]
    &&& posmap_ok(sc.posmap@, sc.inputs@)
    &&& sc.ris@.len() == sc.rops@.len() && sc.ros@.len() == sc.rops@.len() && sc.rfl@.len() == sc.rops@.len()
    &&& forall|q: int| 0 <= q < sc.ris@.len() ==> hi <= #[trigger] sc.ris@[q] < hi + table_width(t)
    &&& (sc.ty matches Some(ty) ==> ty_ok(db, sc, ty))
}

pub open spec fn scan_match<'a>(db: Database, sc: IxScan<'a>, row: Row) -> spec_fn(Row) -> bool {
    semi_match(db, svals_view(sc.ctx2@), conj_views(sc.rest@), sc.kpos - sc.ctx2@.len(), row[sc.opos as int]->Int_0,
        sc.rops@, sc.ris@, sc.ros@, sc.rfl@, row)
}

pub open spec fn ix_has<'a>(db: Database, sc: IxScan<'a>, row: Row) -> bool {
    exists|j: int| 0 <= j < db.tables[sc.t as int].len() && #[trigger] scan_match(db, sc, row)(db.tables[sc.t as int][j])
}

pub open spec fn scan_row_ok<'a>(sc: IxScan<'a>, row: Row) -> bool {
    &&& row.len() == sc.ctx2@.len()
    &&& sc.opos < row.len()
    &&& row[sc.opos as int] is Int
    &&& forall|q: int| 0 <= q < sc.ros@.len() ==> #[trigger] sc.ros@[q] < row.len()
}

pub open spec fn ixsemi_ok<'a>(db: Database, row: Row, p: Pred, sc: IxScan<'a>, neg: bool) -> bool {
    &&& scan_row_ok(sc, row)
    &&& eval_pred(db, row, p) == Ok::<Truth, SqlError>(truth_of(ix_has(db, sc, row) != neg))
}

/// The typed form of a lazy scan (`typed_column_reads`): `rcols[q]` holds the inner column of residual `q`, and `chks[k]`
/// decides conjunct `k` of the rest on every row of the inner table (`n` rows).
pub struct TyScan {
    pub rcols: Vec<TyCol>,
    pub chks: Vec<TyChk>,
    pub n: usize,
}

pub open spec fn ty_parts_ok(db: Database, c2: Row, t: int, hi: int, ris: Seq<usize>, rv: Seq<Pred>, ty: TyScan) -> bool {
    let rows = db.tables[t];
    &&& ty.n == rows.len()
    &&& ty.rcols@.len() == ris.len()
    &&& forall|q: int| 0 <= q < ris.len() ==> tycol_of(db, #[trigger] ty.rcols@[q], t, ris[q] - hi)
    &&& ty.chks@.len() == rv.len()
    &&& chks_wf(ty.chks@, ty.n as nat)
    &&& forall|k: int, rid: int|
            #![trigger eval_pred(db, c2 + rows[rid], rv[k])]
            #![trigger chk_holds(ty.chks@[k], rid)]
            0 <= k < rv.len() && 0 <= rid < rows.len() ==>
            eval_pred(db, c2 + rows[rid], rv[k]) == Ok::<Truth, SqlError>(truth_of(chk_holds(ty.chks@[k], rid)))
}

pub open spec fn ty_ok<'a>(db: Database, sc: IxScan<'a>, ty: TyScan) -> bool {
    ty_parts_ok(db, svals_view(sc.ctx2@), sc.t as int, sc.ctx2@.len() as int, sc.ris@, conj_views(sc.rest@), ty)
}

/// A comparison with a correlated scalar aggregate evaluated lazily: per outer row, the aggregate `agg` over the
/// matching rows of the scan's bucket (in table order), then the scalar (`mul`: times the numeric literal
/// `c0 * 10^-s0`, on the left when the flag is set; `None`: the aggregate itself).
pub struct IxAggPlan<'a> {
    pub sc: IxScan<'a>,
    pub agg: &'a EAgg,
    pub mul: Option<(i128, u32, bool)>,
}

pub open spec fn ix_args<'a>(db: Database, sc: IxScan<'a>, a: Agg, row: Row) -> Seq<Val> {
    args_of_rows(db, svals_view(sc.ctx2@), a, keep(db.tables[sc.t as int], scan_match(db, sc, row)))
}

pub open spec fn args_of_rows(db: Database, c2: Row, a: Agg, rows: Seq<Row>) -> Seq<Val> {
    rows.map_values(|r: Row| agg_arg(db, c2 + r, a)->Ok_0)
}

pub open spec fn mul_scalar(mul: Option<(i128, u32, bool)>, v: Val) -> Result<Val, SqlError> {
    match mul {
        None => Ok(v),
        Some((c0, s0, left)) => {
            let k = Val::Num { coeff: c0 as int, scale: s0 as nat };
            if left { arith(ArithOp::Mul, NumKind::Numeric, k, v) } else { arith(ArithOp::Mul, NumKind::Numeric, v, k) }
        },
    }
}

pub open spec fn ixagg_ok<'a>(db: Database, row: Row, p: Pred, op: CmpOp, e: EExpr, flip: bool, la: IxAggPlan<'a>) -> bool {
    &&& scan_row_ok(la.sc, row)
    &&& eval_expr(db, row, view_expr(e)) is Ok
    &&& eval_pred(db, row, p) == match agg_value(view_agg(*la.agg), ix_args(db, la.sc, view_agg(*la.agg), row)) {
            Ok(v) => match mul_scalar(la.mul, v) {
                Ok(s) => cmp3(op, eval_expr(db, row, view_expr(e))->Ok_0, s, flip),
                Err(x) => Err::<Truth, SqlError>(x),
            },
            Err(x) => Err::<Truth, SqlError>(x),
        }
}

/// The plan: the inner block's rows (`inputs`, `posmap`, `rs` in context `ctx2`), their keys at row position `ip`
/// indexed by `ix`, the outer key's environment position `opos`, the aggregate and the scalar's literal factor.
pub struct MAggPlan<'a> {
    pub opos: usize,
    pub ip: usize,
    pub ix: KeyIndex,
    /// The rows indexed on worker tasks (`ix` then unused).
    pub pix: Option<crate::agent::storage_access::parallel_row_index::PIx>,
    /// The keys the inner block was restricted to (`semi_join_reduction`): tuples of other outer keys are undecided.
    pub dom: Option<Vec<i64>>,
    pub agg: &'a EAgg,
    pub mul: Option<(i128, u32, bool)>,
    pub ctx2: Vec<SVal<'a>>,
    pub inputs: Vec<Input<'a>>,
    pub posmap: Vec<(usize, usize)>,
    pub rs: RowSet,
}

pub open spec fn mkeys<'a>(ma: MAggPlan<'a>) -> Seq<i64> {
    match ma.pix {
        Some(p) => p.keys@,
        None => ma.ix.keys@,
    }
}

pub open spec fn mrows<'a>(db: Database, ma: MAggPlan<'a>) -> Seq<Row> {
    src_rows(db, ma.inputs@, &ma.rs)
}

pub open spec fn mkeep<'a>(db: Database, ma: MAggPlan<'a>, x: int) -> Seq<Row> {
    keep(mrows(db, ma), key_is(ma.ip as int, x))
}

pub open spec fn margs<'a>(db: Database, ma: MAggPlan<'a>, x: int) -> Seq<Val> {
    args_of_rows(db, svals_view(ma.ctx2@), view_agg(*ma.agg), mkeep(db, ma, x))
}

/// The plan's shape: the inner environment, the keys of the rows indexed (opaque: plans are carried through
/// contexts that do not look inside).
#[verifier::opaque]
pub open spec fn magg_wf<'a>(db: Database, ma: MAggPlan<'a>) -> bool {
    &&& svals_ok(ma.ctx2@)
    &&& inputs_wf(db, ma.inputs@)
    &&& posmap_ok(ma.posmap@, ma.inputs@)
    &&& rowset_wf(db, ma.inputs@, &ma.rs)
    &&& match ma.pix {
            Some(p) => crate::agent::storage_access::parallel_row_index::pix_wf(p),
            None => kix_wf(ma.ix),
        }
    &&& mkeys(ma).len() == ma.rs.n
    &&& forall|j: int| 0 <= j < ma.rs.n ==> ma.ip < (#[trigger] mrows(db, ma)[j]).len()
            && mrows(db, ma)[j][ma.ip as int] == Val::Int(mkeys(ma)[j] as int)
}

/// On the row, `p` compares the value of `e` with the scalar of the aggregate over the inner rows of the row's outer
/// key (when the aggregate does not depend on their order).
#[verifier::opaque]
pub open spec fn magg_ok<'a>(db: Database, row: Row, p: Pred, op: CmpOp, e: EExpr, flip: bool, ma: MAggPlan<'a>) -> bool {
    let ag = view_agg(*ma.agg);
    let x = row[ma.opos as int]->Int_0;
    &&& ma.opos < row.len()
    &&& row[ma.opos as int] is Int
    &&& eval_expr(db, row, view_expr(e)) is Ok
    &&& (crate::engine_link::order_free::agg_order_free(ag, margs(db, ma, x))
            && (ma.dom matches Some(dd) ==> dom_has(dd@, x))) ==>
            eval_pred(db, row, p) == match agg_value(ag, margs(db, ma, x)) {
                Ok(v) => match mul_scalar(ma.mul, v) {
                    Ok(s) => cmp3(op, eval_expr(db, row, view_expr(e))->Ok_0, s, flip),
                    Err(x) => Err::<Truth, SqlError>(x),
                },
                Err(x) => Err::<Truth, SqlError>(x),
            }
}

/// How a row of the input is mapped to its group.
pub enum GMode {
    /// Every row is its own group.
    Id,
    /// Row `r` is in group `codes[r]`.
    Codes(&'static [u8]),
}

/// One scalar per group of the rows of input `k`.
pub struct Memo<'a> {
    pub k: usize,
    pub mode: GMode,
    pub vals: Vec<SVal<'a>>,
}

pub open spec fn gid_of(mode: GMode, k: usize, tup: Seq<u32>) -> int {
    match mode {
        GMode::Id => tup[k as int] as int,
        GMode::Codes(c) => c@[tup[k as int] as int] as int,
    }
}

pub open spec fn mode_wf<'a, 'b>(db: Database, env: &Env<'a, 'b>, mode: GMode, k: usize, g: nat) -> bool {
    &&& k < env.inputs@.len()
    &&& match mode {
        GMode::Id => g == input_len(db, &env.inputs@[k as int]),
        GMode::Codes(c) => c@.len() == input_len(db, &env.inputs@[k as int])
            && forall|r: int| 0 <= r < c@.len() ==> (#[trigger] c@[r] as int) < g,
    }
}

pub open spec fn memo_wf<'a, 'b, 'c>(db: Database, env: &Env<'a, 'b>, mm: Memo<'c>) -> bool {
    mode_wf(db, env, mm.mode, mm.k, mm.vals@.len())
}

pub open spec fn dom_has(d: Seq<i64>, x: int) -> bool {
    exists|q: int| 0 <= q < d.len() && d[q] as int == x
}

pub proof fn lemma_cmpc_plan<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<&'a EPred>, subs: &Subs<'a>, j: int,
    op: CmpOp, e: &'a EExpr, c: SVal<'a>, flip: bool)
    requires
        subs_ok(db, env, conjs, subs),
        0 <= j < conjs.len(),
        subs.entries@[j] == (SubEntry::CmpConst { op, e, c, flip }),
    ensures
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==>
            #[trigger] cmp_const_ok(db, env_row(db, env, tup), view_pred(*conjs[j]), op, *e, c, flip),
{
    let p = view_pred(*conjs[j]);
    assert(sub_entry_ok(db, env, p, subs.entries@[j]));
    assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
        #[trigger] cmp_const_ok(db, env_row(db, env, tup), p, op, *e, c, flip) by {
        let en = SubEntry::CmpConst { op, e, c, flip };
        match en {
            SubEntry::CmpConst { op: o2, e: e2, c: c2, flip: f2 } => {
                assert(o2 == op && e2 == e && c2 == c && f2 == flip);
                assert(cmp_const_ok(db, env_row(db, env, tup), p, o2, *e2, c2, f2));
            },
            _ => {},
        }
    }
}

} // verus!
