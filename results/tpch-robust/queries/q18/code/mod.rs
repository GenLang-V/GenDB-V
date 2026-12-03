//! TPC-H Q18 (large volume customer) over the flat storages: the orders whose lineitems' total quantity exceeds
//! `$1`, with their customer's name and key, the order's key, date and total price and the quantity sum, top 100
//! by total price descending, then date.
//!
//! Plan of a call (`query`):
//! 1. read `l_orderkey`, `l_quantity`, `o_orderkey`, `o_custkey`, `o_totalprice`, `o_orderdate`, `c_custkey` and
//!    the `c_name` parts as whole stored parts (`read_cols`; nothing is copied);
//! 2. the price cutoff, tried first (`pushdown::price_pushdown`): `o_totalprice DESC` is the first ORDER BY key, so
//!    when 100 qualifying orders are found among the highest-priced orders (one scan of `o_totalprice`, their sums
//!    from one scan of `l_orderkey`; at most two rounds), they are the answer's selection and steps 3 and 4 are
//!    skipped; when fewer are found, the scans of the rounds are spent and the full subquery follows;
//! 3. the full subquery's second stage produces, per task, a top-100 selection of the task's qualifying orders
//!    (`cands::StageRes`):
//!    - when `l_orderkey` is in ascending runs (checked by the scan itself), the run scan
//!      (`common::runplan::scan_runs_sized`) yields the subquery's keys with their sums directly, and a probe of
//!      every orders row against them (`probe`) yields the candidates; when it is a sorted prefix followed by an
//!      ascending tail of at most 1/8 of the rows (rows appended later), `common::twoseg` combines run scans of both
//!      with the prefix sums of the tail's keys;
//!    - otherwise (any other row order: one row out of place before the last 1/8 of the rows is enough), or when the
//!      scan found many keys, the hash-partitioned aggregate-join (`general`, `aggjoin`) computes every order's sum
//!      from the lineitem rows of its partition, over the whole table;
//! 4. the tasks' selections are merged into one (`topk::merge_block`);
//! 5. the selected orders' customer rows are found by one parallel scan of `c_custkey` (`custs`), and the output
//!    rows are built.
//! No row order, key position, key range or key density is assumed for correctness or for the general path's
//! speed.
//!
//! Proof: the subquery's IN condition is `subquery::in_sub` (`subquery`), the statement's body is the normal form
//! of `denotation`, whose groups are the qualifying orders with their per-key sums (`groups`); the merged blocks
//! are exactly those orders (`cands::blocks_ok`) and the selection a sorted top 100 (`topk::topk_of`), which
//! `answer` turns into the fixed claim. No `Capacity` outcome is possible: every SUM's absolute mass is at most
//! `n_l * 10^15 < i128::MAX`.
use vstd::prelude::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_entry::stores::{Stores, StoresView};
use crate::gendb_entry::{answer_meets, stores_ready, bound_db, outcome_ok, Answer};
use crate::gendb_params::Params;
use crate::query::{param_domain, query_spec_at};
use crate::exec::value::{EVal, view_row};
use crate::spec::value::*;
use crate::spec::ast::Literal;
use crate::spec::order::sorted_by;
use crate::link::query::{view_rows, text_wf};
use crate::stores::flat_customer::interface as ci;
use crate::stores::flat_orders::interface as oi;
use crate::stores::flat_lineitem::interface as li;

pub mod common;
pub mod tables;
pub mod subquery;
pub mod denotation;
pub mod groups;
pub mod answer;
pub mod topk;
pub mod cands;
pub mod split;
pub mod probe;
pub mod aggjoin;
pub mod general;
pub mod custs;
pub mod pushdown;

use tables::*;
use common::runscan::{Hit, vals_bounded, val_bound};
use common::runplan::{scan_runs_sized, RunsResult};
use common::twoseg::two_segment_hits;
use subquery::{thr_of, p_of, small};
use groups::*;
use answer::*;
use topk::*;
use cands::*;
use probe::{fast_stage, ocols_ok};
use general::general_stage;
use custs::find_customers;

verus! {

/// The stored columns the query reads (whole parts).
pub struct Cols {
    pub lkey: &'static [i64],
    pub lqty: &'static [i128],
    pub nl: usize,
    pub okey: &'static [i64],
    pub ocust: &'static [i64],
    pub oprice: &'static [i128],
    pub odate: &'static [i32],
    pub no: usize,
    pub ckey: &'static [i64],
    pub coffs: &'static [i64],
    pub cbytes: &'static [u8],
    pub nbytes: usize,
    pub nc: usize,
}

/// The handles are the stored columns of `sv`.
pub open spec fn cols_ok(c: Cols, sv: StoresView) -> bool {
    &&& c.lkey@ == lk(sv) && c.lqty@ == lq(sv) && c.nl as int == n_l(sv)
    &&& c.okey@ == ok(sv) && c.ocust@ == oc(sv) && c.oprice@ == otp(sv) && c.odate@ == od(sv) && c.ckey@ == ck(sv)
    &&& c.no as int == n_o(sv) && c.nc as int == n_c(sv)
    &&& cols_facts(sv)
    &&& c.coffs@ == cname_col(sv).offsets && c.cbytes@ == cname_col(sv).bytes && c.cbytes@.len() == c.nbytes
    &&& text_wf(cname_col(sv), n_c(sv))
}

/// Read the columns (one extent per part, the whole part).
fn read_cols(stores: &mut Stores, Ghost(sv): Ghost<StoresView>) -> (c: Cols)
    requires old(stores)@ == sv, cols_facts(sv),
    ensures final(stores)@ == sv, cols_ok(c, sv),
{
    proof {
        assert(li::parts_wf(sv.flat_lineitem, n_l(sv)));
        assert(oi::parts_wf(sv.flat_orders, n_o(sv)));
        assert(ci::parts_wf(sv.flat_customer, n_c(sv)));
    }
    let nl = stores.flat_lineitem.part_len(li::L_ORDERKEY);
    let lkey = stores.flat_lineitem.extent_i64(li::L_ORDERKEY, 0, nl);
    let lqty = stores.flat_lineitem.extent_i128(li::L_QUANTITY, 0, nl);
    let no = stores.flat_orders.part_len(oi::O_ORDERKEY);
    let okey = stores.flat_orders.extent_i64(oi::O_ORDERKEY, 0, no);
    let ocust = stores.flat_orders.extent_i64(oi::O_CUSTKEY, 0, no);
    let oprice = stores.flat_orders.extent_i128(oi::O_TOTALPRICE, 0, no);
    let odate = stores.flat_orders.extent_i32(oi::O_ORDERDATE, 0, no);
    let nc = stores.flat_customer.part_len(ci::C_CUSTKEY);
    let ckey = stores.flat_customer.extent_i64(ci::C_CUSTKEY, 0, nc);
    let noffs = stores.flat_customer.part_len(ci::C_NAME_OFFSETS);
    let coffs = stores.flat_customer.extent_i64(ci::C_NAME_OFFSETS, 0, noffs);
    let nbytes = stores.flat_customer.part_len(ci::C_NAME_BYTES);
    let cbytes = stores.flat_customer.extent_u8(ci::C_NAME_BYTES, 0, nbytes);
    proof {
        assert(lkey@ =~= lk(sv) && lqty@ =~= lq(sv));
        assert(okey@ =~= ok(sv) && ocust@ =~= oc(sv) && oprice@ =~= otp(sv) && odate@ =~= od(sv));
        assert(ckey@ =~= ck(sv) && coffs@ =~= cname_col(sv).offsets && cbytes@ =~= cname_col(sv).bytes);
    }
    Cols { lkey, lqty, nl, okey, ocust, oprice, odate, no, ckey, coffs, cbytes, nbytes, nc }
}

/// `b[s..e]` as a vector.
fn slice_sub(b: &'static [u8], s: usize, e: usize) -> (v: Vec<u8>)
    requires s <= e <= b@.len(),
    ensures v@ == b@.subrange(s as int, e as int),
{
    let mut v: Vec<u8> = Vec::with_capacity(e - s);
    let mut i = s;
    while i < e
        invariant s <= i <= e, e <= b@.len(), v@ == b@.subrange(s as int, i as int),
        decreases e - i,
    {
        v.push(b[i]);
        i = i + 1;
        assert(v@ =~= b@.subrange(s as int, i as int));
    }
    v
}

/// Most subquery keys for which the probe of a sorted run scan is used (beyond, the aggregate-join is cheaper).
pub const PROBE_MAX_HITS: usize = 1048576;

/// The output row of candidate `x` with customer row `a`: `c_name, c_custkey, o_orderkey, o_orderdate,
/// o_totalprice, sum_qty`.
fn output_row(c: &Cols, x: Cand, a: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (row: Vec<EVal>)
    requires cols_ok(*c, sv), cand_ok(x, sv, ps), (a as int) < n_c(sv), ck(sv)[a as int] == oc(sv)[x.o as int],
    ensures view_row(row@) == group_row(sv, x.o as int),
{
    let ghost o = x.o as int;
    proof {
        let a0 = cust_of(sv, o);
        assert(has_key(ck(sv), oc(sv)[o]));
        assert(0 <= a0 < n_c(sv) && ck(sv)[a0] == oc(sv)[o]);
        assert(ck(sv)[a as int] == ck(sv)[a0]);
        assert(a as int == a0);
        let t = cname_col(sv);
        assert(0 <= t.offsets[a as int] <= t.offsets[a + 1] <= t.bytes.len());
        assert(od(sv)[o] as int - 10957 >= -2451545);
        denotation::lemma_date32(od(sv)[o]);
    }
    let s = c.coffs[a] as usize;
    let e = c.coffs[a + 1] as usize;
    let name = slice_sub(c.cbytes, s, e);
    let mut row: Vec<EVal> = Vec::new();
    row.push(EVal::Text(name));
    row.push(EVal::Int(c.ckey[a]));
    row.push(EVal::Int(c.okey[x.o]));
    row.push(EVal::Date(c.odate[x.o] - 10957));
    row.push(EVal::Num { coeff: x.price, scale: 2 });
    row.push(EVal::Num { coeff: x.sum, scale: 2 });
    proof {
        assert(view_row(row@) =~= group_row(sv, o));
    }
    row
}

/// The merged blocks are the groups, the selection their sorted top 100.
proof fn lemma_selection(sv: StoresView, ps: Seq<Literal>, all: Seq<Cand>, sel: Seq<Cand>)
    requires blocks_ok(all, sv, ps), topk_of(all, sel),
    ensures ({
        let groups = all.map_values(|x: Cand| x.o as int);
        let sel_o = sel.map_values(|x: Cand| x.o as int);
        &&& groups_complete(sv, ps, groups)
        &&& top_rows_ok(sv, groups, sel_o)
    }),
{
    let groups = all.map_values(|x: Cand| x.o as int);
    let sel_o = sel.map_values(|x: Cand| x.o as int);
    let rows = sel_o.map_values(|j: int| group_row(sv, j));
    // a selected candidate is a candidate of all
    assert forall|t: int| 0 <= t < sel.len() implies exists|u: int| 0 <= u < all.len() && all[u] == #[trigger] sel[t] by {
        assert(all.contains(sel[t]));
    }
    assert(groups.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < groups.len() && 0 <= b < groups.len() && a != b implies groups[a] != groups[b] by {
            if a < b { assert(all[a].o != all[b].o); } else { assert(all[b].o != all[a].o); }
        }
    }
    assert forall|t: int| 0 <= t < groups.len() implies 0 <= #[trigger] groups[t] < n_o(sv) && ord_ok(sv, ps, groups[t]) by {
        assert(cand_ok(all[t], sv, ps));
    }
    assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] ord_ok(sv, ps, j) implies groups.contains(j) by {
        let u = choose|u: int| 0 <= u < all.len() && all[u].o == j;
        assert(groups[u] == j);
    }
    assert forall|t: int| 0 <= t < sel_o.len() implies groups.contains(#[trigger] sel_o[t]) by {
        let u = choose|u: int| 0 <= u < all.len() && all[u] == sel[t];
        assert(groups[u] == sel_o[t]);
    }
    // distinct selected candidates are distinct orders
    assert(sel_o.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < sel_o.len() && 0 <= b < sel_o.len() && a != b implies sel_o[a] != sel_o[b] by {
            let ua = choose|u: int| 0 <= u < all.len() && all[u] == sel[a];
            let ub = choose|u: int| 0 <= u < all.len() && all[u] == sel[b];
            assert(sel[a] != sel[b]);
            assert(ua != ub);
            if ua < ub { assert(all[ua].o != all[ub].o); } else { assert(all[ub].o != all[ua].o); }
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < rows.len() implies
        crate::spec::order::keys_cmp(denotation::q_order_keys(), #[trigger] rows[a], #[trigger] rows[b]) <= 0 by {
        let ua = choose|u: int| 0 <= u < all.len() && all[u] == sel[a];
        let ub = choose|u: int| 0 <= u < all.len() && all[u] == sel[b];
        assert(cand_ok(all[ua], sv, ps) && cand_ok(all[ub], sv, ps));
        lemma_group_row_cmp(sv, sel[a].o as int, sel[b].o as int);
        assert(ccmp(sel[a], sel[b]) <= 0);
    }
    if sel_o.len() > 0 {
        let last = sel[sel.len() - 1];
        let ul = choose|u: int| 0 <= u < all.len() && all[u] == last;
        assert(cand_ok(all[ul], sv, ps));
        assert(rows.last() == group_row(sv, last.o as int));
        assert forall|j: int| #[trigger] groups.contains(j) && !sel_o.contains(j)
            implies crate::spec::order::keys_cmp(denotation::q_order_keys(), rows.last(), group_row(sv, j)) <= 0 by {
            let x = choose|x: int| 0 <= x < groups.len() && groups[x] == j;
            let y = all[x];
            assert(all.contains(y));
            assert(!sel.contains(y)) by {
                if sel.contains(y) {
                    let t = choose|t: int| 0 <= t < sel.len() && sel[t] == y;
                    assert(sel_o[t] == j);
                }
            }
            assert(ccmp(last, y) <= 0);
            assert(cand_ok(y, sv, ps));
            lemma_group_row_cmp(sv, last.o as int, j);
        }
    }
}

/// Merge the tasks' selections: a selection of all qualifying orders.
fn merge_stage(st: &StageRes, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: (Vec<Cand>, Ghost<Seq<Cand>>))
    requires stage_res_ok(*st, sv, ps),
    ensures blocks_ok(r.1@, sv, ps), topk_of(r.1@, r.0@),
{
    let nt = st.tops.len();
    let ghost seens = st.seens@;
    let ghost owner = st.owner@;
    let mut tb = TopBuf::new();
    let ghost mut acc: Seq<Cand> = Seq::empty();
    proof { lemma_topk_empty(); }
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, nt == st.tops@.len(), stage_res_ok(*st, sv, ps), seens == st.seens@, owner == st.owner@,
            tb_wf(tb), topk_of(acc, tb_view(tb)),
            owned_upto(acc, sv, ps, owner, t as int),
        decreases nt - t,
    {
        proof {
            assert(topk_of(seens[t as int], st.tops@[t as int]@) && block_ok(seens[t as int], sv, ps, owner, t as int));
            lemma_owned_append(acc, seens[t as int], sv, ps, owner, t as int);
        }
        merge_block(&mut tb, &st.tops[t], Ghost(acc), Ghost(seens[t as int]));
        proof { acc = acc + seens[t as int]; }
        t = t + 1;
    }
    proof { lemma_owned_all(acc, sv, ps, owner, nt as int); }
    (tb.to_vec(), Ghost(acc))
}

pub fn query(stores: &mut Stores, params: &Params, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Answer, QueryError>)
    requires
        stores_ready(old(stores)@),
        param_domain(params@),
        1 <= workers <= MAX_WORKERS,
    ensures
        answer_meets(old(stores)@, params@, r),
{
    let ghost sv = stores@;
    let ghost ps = params@;
    let ghost db0 = choose|db: Database| bound_db(sv, db);
    proof {
        lemma_cols_facts(sv, db0);
    }
    let c = read_cols(stores, Ghost(sv));
    // $1 as a quantity coefficient (scale 2)
    let thr: i128 = (params.p0 as i128) * 100;
    proof {
        assert(p_of(ps) == params.p0 as int);
        assert(thr as int == thr_of(ps));
        assert(small(sv));
        assert forall|j: int| 0 <= j < c.lqty@.len() implies -val_bound() <= #[trigger] c.lqty@[j] <= val_bound() by {
            assert(num15(lq(sv)[j]));
        }
    }
    // the top-100 by price cutoffs (`pushdown`): only the sums of the orders priced at least a cutoff
    let pushed = match pushdown::price_pushdown(c.lkey, c.lqty, c.okey, c.oprice, c.odate, thr, workers, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(p) => p,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    let (sel, Ghost(all)) = if let Some(p) = pushed { p } else {
        // otherwise the whole subquery, then per second-stage task a selection of its qualifying orders:
        // the subquery's keys by run scans: of the whole column in ascending runs, else of a sorted prefix and an
        // ascending tail (`common::twoseg`); otherwise, or when there are many keys, the aggregate-join
        let runs = scan_runs_sized(c.lkey, c.lqty, c.nl, thr, workers, PROBE_MAX_HITS, dispatch);
        let runs = match runs {
            Ok(RunsResult::Prefix(ph, p)) => two_segment_hits(c.lkey, c.lqty, c.nl, thr, workers, PROBE_MAX_HITS, Some((ph, p)), dispatch),
            Ok(RunsResult::Unsorted) => two_segment_hits(c.lkey, c.lqty, c.nl, thr, workers, PROBE_MAX_HITS, None, dispatch),
            other => other,
        };
        let stage = match runs {
            Ok(RunsResult::Hits(hits)) => {
                if hits.len() <= PROBE_MAX_HITS {
                    fast_stage(&hits, c.okey, c.oprice, c.odate, workers, dispatch, Ghost(sv), Ghost(ps))
                } else {
                    general_stage(c.lkey, c.lqty, c.okey, c.oprice, c.odate, thr, workers, dispatch, Ghost(sv), Ghost(ps))
                }
            },
            Ok(_) => general_stage(c.lkey, c.lqty, c.okey, c.oprice, c.odate, thr, workers, dispatch, Ghost(sv), Ghost(ps)),
            Err(e) => Err(e),
        };
        let stage = match stage {
            Ok(s) => s,
            Err(e) => { return Err(QueryError::WorkerFailed(e)); },
        };
        merge_stage(&stage, Ghost(sv), Ghost(ps))
    };
    // the selected orders' customers
    let ns = sel.len();
    let mut sk: Vec<i64> = Vec::with_capacity(ns);
    let mut i: usize = 0;
    while i < ns
        invariant
            ns == sel@.len(), i <= ns, sk@.len() == i, cols_ok(c, sv), blocks_ok(all, sv, ps), topk_of(all, sel@),
            forall|j: int| 0 <= j < i ==> #[trigger] sk@[j] == oc(sv)[sel@[j].o as int],
        decreases ns - i,
    {
        proof {
            assert(all.contains(sel@[i as int]));
            let u = choose|u: int| 0 <= u < all.len() && all[u] == sel@[i as int];
            assert(cand_ok(all[u], sv, ps));
        }
        sk.push(c.ocust[sel[i].o]);
        i = i + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < sk@.len() implies has_key(c.ckey@, #[trigger] sk@[j]) by {
            assert(all.contains(sel@[j]));
            let u = choose|u: int| 0 <= u < all.len() && all[u] == sel@[j];
            assert(cand_ok(all[u], sv, ps));
            assert(has_key(ck(sv), oc(sv)[sel@[j].o as int]));
        }
    }
    let crows = match find_customers(c.ckey, &sk, workers, dispatch) {
        Ok(r) => r,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    let ghost sel_o = sel@.map_values(|x: Cand| x.o as int);
    let mut rows: Vec<Vec<EVal>> = Vec::new();
    let mut k: usize = 0;
    while k < ns
        invariant
            ns == sel@.len(), k <= ns, rows@.len() == k, crows@.len() == ns, sk@.len() == ns,
            cols_ok(c, sv), blocks_ok(all, sv, ps), topk_of(all, sel@),
            sel_o == sel@.map_values(|x: Cand| x.o as int),
            forall|j: int| 0 <= j < ns ==> #[trigger] sk@[j] == oc(sv)[sel@[j].o as int],
            forall|j: int| 0 <= j < ns ==> (#[trigger] crows@[j] as int) < n_c(sv) && ck(sv)[crows@[j] as int] == sk@[j],
            forall|q: int| 0 <= q < k ==> view_row(#[trigger] rows@[q]@) == group_row(sv, sel_o[q]),
        decreases ns - k,
    {
        let x = sel[k];
        proof {
            assert(all.contains(sel@[k as int]));
            let u = choose|u: int| 0 <= u < all.len() && all[u] == sel@[k as int];
            assert(cand_ok(all[u], sv, ps));
        }
        let row = output_row(&c, x, crows[k], Ghost(sv), Ghost(ps));
        rows.push(row);
        k = k + 1;
    }
    proof {
        let groups = all.map_values(|x: Cand| x.o as int);
        lemma_selection(sv, ps, all, sel@);
        let out = sel_o.map_values(|j: int| group_row(sv, j));
        assert(view_rows(rows@) =~= out) by {
            assert forall|q: int| 0 <= q < out.len() implies view_rows(rows@)[q] == out[q] by {
                assert(view_rows(rows@)[q] == view_row(rows@[q]@));
            }
        }
        assert forall|db: Database| #[trigger] bound_db(sv, db) implies
            outcome_ok(db, query_spec_at(ps), Ok::<Answer, QueryError>(Answer::Rows(rows))) by {
            lemma_answer(sv, db, ps, groups, sel_o);
        }
    }
    Ok(Answer::Rows(rows))
}

} // verus!
