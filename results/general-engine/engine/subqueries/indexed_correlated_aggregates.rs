//! A correlated scalar aggregate over a FROM block evaluated lazily over the block's materialized rows
//! (`subquery_conjunct_plans::SubEntry::MAgg`): for `a op (SELECT [k *] agg(..) FROM tree WHERE inner = outer AND rest)` with one
//! aggregate and one correlation equality, the inner block (`tree` under `rest`, in the null context) is evaluated
//! once and its rows are indexed by their inner key (`subquery_conjunct_plans::KeyIndex`); per tuple, the rows of the outer key's chain
//! are aggregated (the arguments evaluated on the inner rows). No GROUP BY over the whole inner block is built.
//! The rows of the block are a bag of the inner query's rows, so the aggregate is related to the SQL one through
//! `engine_link::order_free` (COUNT, SUM, AVG always; MIN / MAX when the chain's argument values are exact and of
//! one family, checked per tuple).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::subqueries::subquery_plans::{
    ix_agg_arg, agg_step, agg_final, agg_res_spec, null_ctx_ok, decor_split_ok, outer_reads, mul_shape, sq_shape,
    block_query, cmp_view, lemma_row_agree, lemma_rest_filter, lemma_once, keyf, okey, lemma_agg_keeps, lemma_args_kept,
    lemma_key_tuples, key_tuple, lemma_agg_total, lemma_agg_one, lemma_mul_shape, lemma_mul_total, agg_scalar,
    lemma_scalar, lemma_cmp_value, null_ctx, total_info, opt_view, split_conjs, agg_res_exec, mul_of,
    lemma_and_all_right, key_values, build_kix
};
use crate::agent::expressions::row_evaluation::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use std::sync::Arc;
use crate::engine_link::classes::{VClass, VKind, Errs, row_in};
use crate::link::join::keep;
use crate::spec::relation::agg_value;
use crate::agent::planning::column_references::query_avoids;
use crate::agent::storage_access::parallel_row_index::rows_of_key;
use crate::agent::relations::from_block_shape::{block_spec, collect_conjs};
use crate::agent::planning::subquery_conjunct_plans::{
    KeyIndex, MAggPlan, NONE_IX, SubEntry, args_of_rows, cmp3, entry_total, in_chain, key_is, kix_wf, magg_ok, magg_wf,
    margs, mkeep, mkeys, mrows, mul_scalar, rest_true, sub_entry_ok
};

verus! {

pub open spec fn argfn(db: Database, c2: Row, a: Agg) -> spec_fn(Row) -> Val {
    |r: Row| agg_arg(db, c2 + r, a)->Ok_0
}

// ------------------------------------------------------------------------------------------- evaluation

/// The rows of key `x`, in decreasing order (the chain of `x`).
fn chain_rows(ix: &KeyIndex, x: i64) -> (r: Vec<u32>)
    requires kix_wf(*ix),
    ensures rows_of_key(ix.keys@, x as int, r@),
{
    let mut out: Vec<u32> = Vec::new();
    if x < ix.lo || (x as i128 - ix.lo as i128) >= ix.head.len() as i128 {
        proof {
            assert forall|j: int| 0 <= j < ix.keys@.len() && ix.keys@[j] == x implies
                exists|y: int| 0 <= y < out@.len() && #[trigger] out@[y] as int == j by {
                assert(ix.lo as int <= ix.keys@[j] < ix.lo as int + ix.head@.len());
            }
        }
        return out;
    }
    let s = (x as i128 - ix.lo as i128) as usize;
    let start = ix.head[s];
    let mut cur = start;
    while cur != NONE_IX
        invariant
            kix_wf(*ix),
            s < ix.head@.len(),
            s as int == x as int - ix.lo as int,
            start == ix.head@[s as int],
            cur == NONE_IX || (cur as int) < ix.keys@.len(),
            cur == NONE_IX || in_chain(ix.next@, start, cur as int),
            forall|t: int| in_chain(ix.next@, cur, t) ==> #[trigger] in_chain(ix.next@, start, t),
            forall|t: int| #[trigger] in_chain(ix.next@, start, t) && !in_chain(ix.next@, cur, t) ==>
                exists|y: int| 0 <= y < out@.len() && #[trigger] out@[y] as int == t,
            forall|y: int| 0 <= y < out@.len() ==> (#[trigger] out@[y] as int) < ix.keys@.len() && ix.keys@[out@[y] as int] == x
                && in_chain(ix.next@, start, out@[y] as int),
            forall|y1: int, y2: int| 0 <= y1 < y2 < out@.len() ==> #[trigger] out@[y1] > #[trigger] out@[y2],
            cur != NONE_IX ==> forall|y: int| 0 <= y < out@.len() ==> #[trigger] out@[y] > cur,
        decreases (if cur == NONE_IX { 0 } else { cur as int + 1 }),
    {
        let ghost o0 = out@;
        proof {
            assert(in_chain(ix.next@, ix.head@[s as int], cur as int));
            assert(ix.keys@[cur as int] as int == ix.lo as int + s);
        }
        out.push(cur);
        let nx = ix.next[cur as usize];
        proof {
            assert(ix.next@[cur as int] == NONE_IX || ix.next@[cur as int] < cur);
            assert forall|t: int| #[trigger] in_chain(ix.next@, cur, t) == (t == cur as int || in_chain(ix.next@, nx, t)) by {}
            assert forall|t: int| #[trigger] in_chain(ix.next@, start, t) && !in_chain(ix.next@, nx, t) implies
                exists|y: int| 0 <= y < out@.len() && #[trigger] out@[y] as int == t by {
                if in_chain(ix.next@, cur, t) {
                    assert(t == cur as int);
                    assert(out@[o0.len() as int] as int == t);
                } else {
                    let y = choose|y: int| 0 <= y < o0.len() && #[trigger] o0[y] as int == t;
                    assert(out@[y] == o0[y]);
                }
            }
            assert forall|t: int| in_chain(ix.next@, nx, t) implies #[trigger] in_chain(ix.next@, start, t) by {
                assert(in_chain(ix.next@, cur, t));
            }
            assert forall|y: int| 0 <= y < out@.len() implies (#[trigger] out@[y] as int) < ix.keys@.len()
                && ix.keys@[out@[y] as int] == x && in_chain(ix.next@, start, out@[y] as int) by {
                if y < o0.len() { assert(out@[y] == o0[y]); }
            }
            assert forall|y1: int, y2: int| 0 <= y1 < y2 < out@.len() implies #[trigger] out@[y1] > #[trigger] out@[y2] by {
                if y2 < o0.len() { assert(out@[y1] == o0[y1] && out@[y2] == o0[y2]); } else { assert(out@[y1] == o0[y1]); }
            }
            if nx != NONE_IX {
                assert(in_chain(ix.next@, nx, nx as int));
                assert(in_chain(ix.next@, start, nx as int));
                assert forall|y: int| 0 <= y < out@.len() implies #[trigger] out@[y] > nx by {
                    if y < o0.len() { assert(out@[y] == o0[y]); }
                }
            }
        }
        cur = nx;
    }
    proof {
        assert forall|j: int| 0 <= j < ix.keys@.len() && ix.keys@[j] == x implies
            exists|y: int| 0 <= y < out@.len() && #[trigger] out@[y] as int == j by {
            assert(in_chain(ix.next@, ix.head@[ix.keys@[j] - ix.lo], j));
            assert(!in_chain(ix.next@, NONE_IX, j));
        }
    }
    out
}

/// Positions `nr - m .. nr` of the chain, as rows in increasing order.
pub open spec fn asc_ids(rows: Seq<u32>, m: int) -> Seq<int> {
    Seq::new(m as nat, |q: int| rows[rows.len() - 1 - q] as int)
}

pub open spec fn at_ids(rs: Seq<Row>, ids: Seq<int>) -> Seq<Row> {
    ids.map_values(|i: int| rs[i])
}

proof fn lemma_keep_all(rows: Seq<Row>, f: spec_fn(Row) -> bool)
    requires forall|i: int| 0 <= i < rows.len() ==> f(#[trigger] rows[i]),
    ensures keep(rows, f) == rows,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let d = rows.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies f(#[trigger] d[i]) by {
            assert(d[i] == rows[i]);
        }
        lemma_keep_all(d, f);
        assert(f(rows.last()));
        assert(d.push(rows.last()) =~= rows);
    }
}

/// The values are exact and ordered when they are of one family (`fam` 1: integers, 2: dates, 3: numerics of
/// scale `fsc`; 0: all NULL).
pub open spec fn fam_ok(vs: Seq<Val>, fam: u8, fsc: u32) -> bool {
    forall|i: int| 0 <= i < vs.len() && !(#[trigger] vs[i] is Null) ==> match fam {
        1 => vs[i] is Int,
        2 => vs[i] is Date,
        3 => vs[i] matches Val::Num { coeff, scale } && scale == fsc as nat,
        255 => true,
        _ => false,
    }
}

pub proof fn lemma_fam_order_free(vs: Seq<Val>, fam: u8, fsc: u32)
    requires fam_ok(vs, fam, fsc), fam != 255,
    ensures
        crate::engine_link::order_free::vals_exact(vs),
        crate::engine_link::order_free::vals_ordered(vs),
{
    assert forall|i: int, j: int| 0 <= i < vs.len() && 0 <= j < vs.len()
        && crate::spec::equality::val_not_distinct(#[trigger] vs[i], #[trigger] vs[j]) implies vs[i] == vs[j] by {
        if !(vs[i] is Null) && !(vs[j] is Null) {
            match (vs[i], vs[j]) {
                (Val::Num { coeff: c1, scale: s1 }, Val::Num { coeff: c2, scale: s2 }) => {
                    assert(s1 == fsc as nat && s2 == fsc as nat);
                    crate::agent::storage_access::typed_column_reads::lemma_kval_cmp(crate::agent::storage_access::typed_column_reads::TyFam::Num(fsc), CmpOp::Eq, c1, c2);
                    assert(vs[i] == crate::agent::storage_access::typed_column_reads::kval(crate::agent::storage_access::typed_column_reads::TyFam::Num(fsc), c1));
                    assert(vs[j] == crate::agent::storage_access::typed_column_reads::kval(crate::agent::storage_access::typed_column_reads::TyFam::Num(fsc), c2));
                },
                _ => {},
            }
        }
    }
    assert forall|i: int, j: int| 0 <= i < vs.len() && 0 <= j < vs.len() && !(vs[i] is Null) && !(vs[j] is Null)
        implies crate::bridge::typing::val_family(#[trigger] vs[i]) == crate::bridge::typing::val_family(#[trigger] vs[j]) by {
    }
}

proof fn lemma_chain_args<'a>(db: Database, ma: MAggPlan<'a>, x: int, rows: Seq<u32>, vs: Seq<Val>)
    requires
        magg_wf(db, ma),
        rows_of_key(mkeys(ma), x, rows),
        vs == args_of_rows(db, svals_view(ma.ctx2@), view_agg(*ma.agg), at_ids(mrows(db, ma), asc_ids(rows, rows.len() as int))),
    ensures
        vs == margs(db, ma, x),
{
    reveal(magg_wf);
    let mr = mrows(db, ma);
    let nr = rows.len();
    let ids = asc_ids(rows, nr as int);
    let f = key_is(ma.ip as int, x);
    assert forall|m: int| 0 <= m < ids.len() implies 0 <= #[trigger] ids[m] < mr.len() by {
        assert((rows[nr - 1 - m] as int) < mkeys(ma).len());
    }
    assert forall|m1: int, m2: int| 0 <= m1 < m2 < ids.len() implies #[trigger] ids[m1] < #[trigger] ids[m2] by {
        assert(rows[nr - 1 - m2] > rows[nr - 1 - m1]);
    }
    assert forall|i: int| 0 <= i < mr.len() && f(#[trigger] mr[i]) implies exists|m: int| 0 <= m < ids.len() && #[trigger] ids[m] == i by {
        assert(mr[i][ma.ip as int] == Val::Int(mkeys(ma)[i] as int));
        assert(mkeys(ma)[i] == x);
        let yy = choose|yy: int| 0 <= yy < rows.len() && #[trigger] rows[yy] as int == i;
        assert(ids[nr - 1 - yy] == i);
    }
    crate::agent::subqueries::subquery_plans::lemma_keep_sub(mr, ids, f);
    let sub = at_ids(mr, ids);
    assert(ids.map_values(|i: int| mr[i]) =~= sub);
    assert forall|m: int| 0 <= m < sub.len() implies f(#[trigger] sub[m]) by {
        let jj = rows[nr - 1 - m] as int;
        assert(sub[m] == mr[jj]);
        assert(mr[jj][ma.ip as int] == Val::Int(mkeys(ma)[jj] as int));
    }
    lemma_keep_all(sub, f);
}

pub proof fn lemma_fam_push(vs0: Seq<Val>, v: Val, fam0: u8, fsc0: u32, fam: u8, fsc: u32)
    requires
        fam_ok(vs0, fam0, fsc0),
        fam0 == 0 ==> forall|i: int| 0 <= i < vs0.len() ==> (#[trigger] vs0[i]) is Null,
        fam0 == 0 || fam0 == 1 || fam0 == 2 || fam0 == 3 || fam0 == 255,
        v is Null ==> fam == fam0 && fsc == fsc0,
        !(v is Null) ==> (
            (fam == 255)
            || (fam == 1 && v is Int && (fam0 == 0 || fam0 == 1))
            || (fam == 2 && v is Date && (fam0 == 0 || fam0 == 2))
            || (fam == 3 && (v matches Val::Num { coeff, scale } && scale == fsc as nat)
                && (fam0 == 0 || (fam0 == 3 && fsc0 == fsc)))),
    ensures
        fam_ok(vs0.push(v), fam, fsc),
        fam == 0 ==> forall|i: int| 0 <= i < vs0.push(v).len() ==> (#[trigger] vs0.push(v)[i]) is Null,
{
    let vs = vs0.push(v);
    assert forall|i: int| 0 <= i < vs.len() && !(#[trigger] vs[i] is Null) implies match fam {
        1 => vs[i] is Int,
        2 => vs[i] is Date,
        3 => vs[i] matches Val::Num { coeff, scale } && scale == fsc as nat,
        255 => true,
        _ => false,
    } by {
        if i < vs0.len() {
            assert(vs[i] == vs0[i]);
            if fam0 == 0 {
                assert(vs0[i] is Null);
            }
        } else {
            assert(vs[i] == v);
        }
    }
    if fam == 0 {
        assert forall|i: int| 0 <= i < vs.len() implies (#[trigger] vs[i]) is Null by {
            if i < vs0.len() { assert(vs[i] == vs0[i]); } else { assert(vs[i] == v); }
        }
    }
}

fn fill_tuple(rs: &RowSet, j: usize, itup: &mut Vec<u32>)
    requires
        old(itup)@.len() == rs.ids@.len(),
        j < rs.n,
        forall|k: int| 0 <= k < rs.ids@.len() ==> (#[trigger] rs.ids@[k])@.len() == rs.n,
    ensures
        final(itup)@ == src_tuple(rs, j as int),
{
    let ni = itup.len();
    let mut k: usize = 0;
    while k < ni
        invariant
            ni == rs.ids@.len(),
            itup@.len() == ni,
            j < rs.n,
            forall|k: int| 0 <= k < rs.ids@.len() ==> (#[trigger] rs.ids@[k])@.len() == rs.n,
            k <= ni,
            forall|z: int| 0 <= z < k ==> #[trigger] itup@[z] == rs.ids@[z]@[j as int],
        decreases ni - k,
    {
        proof { assert(rs.ids@[k as int]@.len() == rs.n); }
        itup.set(k, rs.ids[k][j]);
        k = k + 1;
    }
    proof { assert(itup@ =~= src_tuple(rs, j as int)); }
}

/// The accumulator of the plan's aggregate over the inner rows of key `x` (in increasing row order), with the
/// family bookkeeping of their values (`None`: not computed here).
fn chain_agg<'c, 'd>(ma: &MAggPlan<'c>, ienv: &Env<'c, 'd>, x: i64, Ghost(db): Ghost<Database>)
    -> (r: Option<(i64, i128, u32, SVal<'c>, u8, u32, Ghost<Seq<Val>>)>)
    requires
        magg_wf(db, *ma),
        env_ok(ienv, db),
        ienv.ctx@ == ma.ctx2@,
        ienv.inputs@ == ma.inputs@,
    ensures
        r matches Some((c, s, scl, ext, fam, fsc, vs)) ==> {
            &&& vs@ == margs(db, *ma, x as int)
            &&& crate::agent::aggregation::general_group_by::cell_rel(view_agg(*ma.agg), c as int, s as int, ext@, scl as int, vs@)
            &&& c >= 0
            &&& sval_ok(ext)
            &&& (fam == 0 || fam == 1 || fam == 2 || fam == 3 || fam == 255)
            &&& fam_ok(vs@, fam, fsc)
            &&& (fam == 0 ==> forall|i: int| 0 <= i < vs@.len() ==> (#[trigger] vs@[i]) is Null)
        },
{
    proof { reveal(magg_wf); }
    let ghost ag = view_agg(*ma.agg);
    let ghost c2 = svals_view(ma.ctx2@);
    let ghost mr = mrows(db, *ma);
    let rows = match &ma.pix {
        Some(p) => crate::agent::storage_access::parallel_row_index::pix_rows(p, x),
        None => chain_rows(&ma.ix, x),
    };
    let ni = ma.inputs.len();
    let mut itup: Vec<u32> = vec![0u32; ni];
    let mut c: i64 = 0;
    let mut s: i128 = 0;
    let mut scl: u32 = 0;
    let mut ext: SVal<'c> = SVal::Null;
    let ghost mut vs: Seq<Val> = Seq::empty();
    let mut fam: u8 = 0;
    let mut fsc: u32 = 0;
    let nr = rows.len();
    proof {
        assert(crate::spec::relation::num_sum(Seq::<Val>::empty()) == (0int, 0nat));
        assert(args_of_rows(db, c2, ag, at_ids(mr, asc_ids(rows@, 0))) =~= Seq::<Val>::empty());
        assert(rowset_wf(db, ma.inputs@, &ma.rs));
    }
    let mut y: usize = nr;
    while y > 0
        invariant
            env_ok(ienv, db),
            ienv.ctx@ == ma.ctx2@,
            ienv.inputs@ == ma.inputs@,
            ni == ma.inputs@.len(),
            ma.rs.ids@.len() == ni,
            forall|k: int| 0 <= k < ma.rs.ids@.len() ==> (#[trigger] ma.rs.ids@[k])@.len() == ma.rs.n,
            forall|r: int| 0 <= r < ma.rs.n ==> tuple_ok(db, ma.inputs@, #[trigger] src_tuple(&ma.rs, r)),
            mkeys(*ma).len() == ma.rs.n,
            itup@.len() == ni,
            c2 == svals_view(ma.ctx2@),
            mr == mrows(db, *ma),
            ag == view_agg(*ma.agg),
            rows_of_key(mkeys(*ma), x as int, rows@),
            nr == rows@.len(),
            y <= nr,
            vs == args_of_rows(db, c2, ag, at_ids(mr, asc_ids(rows@, nr - y))),
            crate::agent::aggregation::general_group_by::cell_rel(ag, c as int, s as int, ext@, scl as int, vs),
            c >= 0,
            sval_ok(ext),
            fam == 0 || fam == 1 || fam == 2 || fam == 3 || fam == 255,
            fam_ok(vs, fam, fsc),
            fam == 0 ==> forall|i: int| 0 <= i < vs.len() ==> (#[trigger] vs[i]) is Null,
        decreases y,
    {
        y = y - 1;
        let j = rows[y] as usize;
        proof {
            assert((rows@[y as int] as int) < mkeys(*ma).len());
        }
        fill_tuple(&ma.rs, j, &mut itup);
        proof {
            assert(tuple_ok(db, ma.inputs@, src_tuple(&ma.rs, j as int)));
        }
        let v = match ix_agg_arg(ma.agg, ienv, &itup, Ghost(db)) {
            Some(v) => v,
            None => { return None; },
        };
        let ghost fam0 = fam;
        let ghost fsc0 = fsc;
        let (f2, s2) = match v {
            SVal::Null => (fam, fsc),
            SVal::Int(_) => (1u8, 0u32),
            SVal::Date(_) => (2u8, 0u32),
            SVal::Num(_, sc) => (3u8, sc),
            _ => (255u8, 0u32),
        };
        match v {
            SVal::Null => {},
            _ => {
                if fam != 0 && (f2 != fam || s2 != fsc) {
                    fam = 255;
                } else {
                    fam = f2;
                    fsc = s2;
                }
            },
        }
        let (c2n, sn, sc2, x2) = match agg_step(ma.agg, c, s, scl, ext, v, Ghost(vs)) {
            Some(st) => st,
            None => { return None; },
        };
        proof {
            let m = nr - y;
            let ids0 = asc_ids(rows@, (m - 1) as int);
            let ids1 = asc_ids(rows@, m as int);
            assert(ids1 =~= ids0.push(j as int));
            assert(at_ids(mr, ids1) =~= at_ids(mr, ids0).push(mr[j as int]));
            assert(env_row(db, ienv, itup@) == c2 + mr[j as int]);
            assert(args_of_rows(db, c2, ag, at_ids(mr, ids1)) =~= args_of_rows(db, c2, ag, at_ids(mr, ids0)).push(v@));
            lemma_fam_push(vs, v@, fam0, fsc0, fam, fsc);
            vs = vs.push(v@);
        }
        c = c2n;
        s = sn;
        scl = sc2;
        ext = x2;
    }
    proof {
        lemma_chain_args(db, *ma, x as int, rows@, vs);
    }
    Some((c, s, scl, ext, fam, fsc, Ghost(vs)))
}

/// The scalar of the aggregate from its accumulator (`None`: not computed here, or MIN / MAX over values whose order
/// may matter).
pub fn final_scalar<'c>(agg: &EAgg, mul: Option<(i128, u32, bool)>, c: i64, s: i128, scl: u32, ext: SVal<'c>, fam: u8, fsc: u32,
    Ghost(vs): Ghost<Seq<Val>>) -> (r: Option<SVal<'c>>)
    requires
        crate::agent::aggregation::general_group_by::cell_rel(view_agg(*agg), c as int, s as int, ext@, scl as int, vs),
        c >= 0,
        sval_ok(ext),
        fam == 0 || fam == 1 || fam == 2 || fam == 3 || fam == 255,
        fam_ok(vs, fam, fsc),
    ensures
        r matches Some(sv) ==> crate::engine_link::order_free::agg_order_free(view_agg(*agg), vs)
            && (agg_value(view_agg(*agg), vs) matches Ok(v) && mul_scalar(mul, v) == Ok::<Val, SqlError>(sv@)),
{
    let minmax = match agg {
        EAgg::Min(_) => true,
        EAgg::Max(_) => true,
        EAgg::DistinctAgg(_) => { return None; },
        _ => false,
    };
    if minmax && fam == 255 {
        return None;
    }
    proof {
        if minmax {
            lemma_fam_order_free(vs, fam, fsc);
        }
        match agg {
            EAgg::Min(_) => { assert(view_agg(*agg) is Min); },
            EAgg::Max(_) => { assert(view_agg(*agg) is Max); },
            EAgg::DistinctAgg(_) => {},
            EAgg::CountStar => { assert(view_agg(*agg) is CountStar); },
            EAgg::Count(_) => { assert(view_agg(*agg) is Count); },
            EAgg::Sum { .. } => { assert(view_agg(*agg) is Sum); },
            EAgg::Avg { .. } => { assert(view_agg(*agg) is Avg); },
        }
    }
    let v = agg_final(agg, c, s, scl, ext, Ghost(vs))?;
    proof {
        assert(crate::engine_link::order_free::agg_order_free(view_agg(*agg), vs));
        assert(agg_value(view_agg(*agg), vs) == Ok::<Val, SqlError>(v@));
    }
    match mul {
        None => Some(v),
        Some((c0, s0, left)) => {
            let kv = SVal::Num(c0, s0);
            let r = if left { arith_sval(ArithOp::Mul, NumKind::Numeric, kv, v) } else { arith_sval(ArithOp::Mul, NumKind::Numeric, v, kv) };
            proof {
                assert(kv@ == Val::Num { coeff: c0 as int, scale: s0 as nat });
            }
            r
        },
    }
}

proof fn lemma_ienv<'a, 'b, 'c, 'd>(db: Database, ma: MAggPlan<'c>, env: &Env<'a, 'b>, ienv: &Env<'c, 'd>)
    requires
        env_ok(env, db),
        magg_wf(db, ma),
        ienv.ctx@ == ma.ctx2@,
        ienv.inputs@ == ma.inputs@,
        ienv.posmap@ == ma.posmap@,
        ienv.tabs == env.tabs,
    ensures
        env_ok(ienv, db),
{
    reveal(magg_wf);
}

/// The comparison of the value of `e` with the plan's scalar on the tuple (`None`: undecided).
pub fn magg_eval<'a, 'b, 'c>(ma: &MAggPlan<'c>, op: CmpOp, e: &'a EExpr, flip: bool, env: &Env<'a, 'b>, tup: &Vec<u32>,
    Ghost(db): Ghost<Database>, Ghost(p): Ghost<Pred>) -> (r: Option<Truth>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        magg_wf(db, *ma),
        magg_ok(db, env_row(db, env, tup@), p, op, *e, flip, *ma),
    ensures
        r matches Some(t) ==> eval_pred(db, env_row(db, env, tup@), p) == Ok::<Truth, SqlError>(t),
{
    let ghost row = env_row(db, env, tup@);
    let x = match read_col(env, tup, ma.opos, Ghost(db)) {
        Some(SVal::Int(x)) => x,
        _ => { return None; },
    };
    match &ma.dom {
        Some(dd) => {
            if !crate::agent::subqueries::semi_join_reduction::dom_find(dd, x) {
                return None;
            }
        },
        None => {},
    }
    let ienv = Env { ctx: &ma.ctx2, tabs: env.tabs, inputs: &ma.inputs, posmap: &ma.posmap };
    proof {
        lemma_ienv(db, *ma, env, &ienv);
    }
    let (c, s, scl, ext, fam, fsc, Ghost(vs)) = match chain_agg(ma, &ienv, x, Ghost(db)) {
        Some(t) => t,
        None => { return None; },
    };
    let sv = match final_scalar(ma.agg, ma.mul, c, s, scl, ext, fam, fsc, Ghost(vs)) {
        Some(sv) => sv,
        None => { return None; },
    };
    let va = match ev_expr(e, env, tup, Ghost(db)) {
        Some(va) => va,
        None => { return None; },
    };
    proof {
        reveal(magg_ok);
        assert(row[ma.opos as int] == Val::Int(x as int));
        assert(vs == margs(db, *ma, x as int));
        assert(eval_pred(db, row, p) == cmp3(op, va@, sv@, flip));
    }
    let r = if flip { cmp_truth_sval(op, sv, va) } else { cmp_truth_sval(op, va, sv) };
    match r {
        Ok(t) => Some(t),
        Err(_) => None,
    }
}

// ------------------------------------------------------------------------------------------- the plan's meaning

/// The static facts of the plan of `a op (sq)` over the block `env`: the subquery is `[Project(pe)] Aggregate([ag])`
/// over `Filter(p, tree)`, `p` splits into the rest `rv` and the correlation equality of inner position `i` and
/// outer position `o`, the classes make the aggregate, its scalar and the comparison total, and the plan's rows are a
/// bag of the inner block's rows in the null context `ctx2`.
pub open spec fn magg_facts<'a, 'b>(db: Database, env: &Env<'a, 'b>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    qi_cols: Seq<VClass>, sq: Query, p: Pred, tree: Query, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>, kc: Seq<int>,
    i: usize, o: usize, ma: MAggPlan<'a>, pe: Option<Expr>, ac: VClass, op: CmpOp, a: EExpr, flip: bool) -> bool {
    let hi = ctx2.len();
    let ag = view_agg(*ma.agg);
    let aq = Query::Aggregate { aggs: seq![ag], input: Box::new(Query::Filter { pred: p, input: Box::new(tree) }) };
    let rc = agg_res_spec(ag, ac)->Some_0.0;
    let numb = agg_res_spec(ag, ac)->Some_0.1;
    let scls = if ma.mul is Some { VClass { kind: VKind::NumAny, nullable: true } } else { rc };
    &&& env_ok(env, db)
    &&& null_ctx_ok(env, ctx2)
    &&& forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls)
    &&& decor_split_ok(and_conjs(p), rv, rmap, slot, kc, seq![i], seq![o])
    &&& o < hi <= i < hi + qi_cols.len()
    &&& o < cls.len()
    &&& cls[o as int].kind is Int
    &&& !cls[o as int].nullable
    &&& qi_cols[i - hi].kind is Int
    &&& crate::engine_link::classes::query_info(db.schema, cls, tree) matches Some(qi) && qi.cols == qi_cols
    &&& crate::engine_link::locality::query_reads(tree, outer_reads(env))
    &&& crate::engine_link::locality::agg_reads(ag, outer_reads(env))
    &&& forall|k: int| 0 <= k < rv.len() ==> crate::engine_link::locality::pred_reads(#[trigger] rv[k], outer_reads(env))
    &&& forall|k: int| 0 <= k < rv.len() ==> !(#[trigger] rv[k] is And)
    &&& crate::engine_link::classes::agg_arg_info(db.schema, cls + qi_cols, ag) matches Some(ai) && ai.errs is Never && ai.cls == ac
    &&& agg_res_spec(ag, ac) is Some
    &&& mul_shape(pe, hi as nat, ma.mul)
    &&& (ma.mul is Some ==> numb && (rc.kind is NumAny || rc.kind is Num))
    &&& sq_shape(sq, aq, pe, hi as nat)
    &&& crate::engine_link::classes::expr_info(db.schema, cls, view_expr(a)) matches Some(info) && info.errs is Never
            && (if flip { crate::engine_link::classes::comparable(scls.kind, info.cls.kind) }
                else { crate::engine_link::classes::comparable(info.cls.kind, scls.kind) })
    &&& match ma.dom {
            None => bag_ok(db, svals_view(ctx2), block_query(tree, rv), mrows(db, ma)),
            Some(dd) => dd@.len() >= 1 && ma.mul is None && (ag is Min || ag is Max)
                && bag_ok(db, svals_view(ctx2), block_query(tree, rv.push(crate::agent::subqueries::semi_join_reduction::dom_pred(i as nat, dd@))), mrows(db, ma)),
        }
    &&& ma.ctx2@ == ctx2
    &&& ma.opos == o
    &&& ma.ip == i - hi
}

pub proof fn lemma_keep_split(t: Seq<Row>, f: spec_fn(Row) -> bool, g: spec_fn(Row) -> bool, h: spec_fn(Row) -> bool)
    requires forall|j: int| 0 <= j < t.len() ==> #[trigger] h(t[j]) == (f(t[j]) && g(t[j])),
    ensures keep(t, h) == keep(keep(t, f), g),
    decreases t.len(),
{
    if t.len() > 0 {
        let d = t.drop_last();
        assert forall|j: int| 0 <= j < d.len() implies #[trigger] h(d[j]) == (f(d[j]) && g(d[j])) by {
            assert(d[j] == t[j]);
        }
        lemma_keep_split(d, f, g, h);
        assert(h(t.last()) == (f(t.last()) && g(t.last())));
        if f(t.last()) {
            crate::link::join::lemma_keep_push(keep(d, f), t.last(), g);
        }
    }
}

proof fn lemma_keep_len(t: Seq<Row>, f: spec_fn(Row) -> bool)
    ensures keep(t, f).len() <= t.len(),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_keep_len(t.drop_last(), f);
    }
}

proof fn lemma_magg_tuple<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    qi_cols: Seq<VClass>, sq: Query, p: Pred, tree: Query, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>, kc: Seq<int>,
    i: usize, o: usize, ma: MAggPlan<'a>, pe: Option<Expr>, ac: VClass, op: CmpOp, a: EExpr, flip: bool)
    requires
        magg_facts(db, env, ctx2, cls, qi_cols, sq, p, tree, rv, rmap, slot, kc, i, o, ma, pe, ac, op, a, flip),
        magg_wf(db, ma),
        full_tuple(db, env.inputs@, tup),
    ensures
        magg_ok(db, env_row(db, env, tup), cmp_view(op, view_expr(a), sq, flip), op, a, flip, ma),
        eval_pred(db, env_row(db, env, tup), cmp_view(op, view_expr(a), sq, flip)) is Ok,
{
    reveal(magg_ok);
    reveal(magg_wf);
    let row = env_row(db, env, tup);
    let c2 = svals_view(ctx2);
    let hi = ctx2.len();
    let rd = outer_reads(env);
    let ag = view_agg(*ma.agg);
    let ki = seq![i];
    let ko = seq![o];
    let pv = cmp_view(op, view_expr(a), sq, flip);
    let fq = Query::Filter { pred: p, input: Box::new(tree) };
    let aq = Query::Aggregate { aggs: seq![ag], input: Box::new(fq) };
    let (rc, numb) = agg_res_spec(ag, ac)->Some_0;
    let scls = if ma.mul is Some { VClass { kind: VKind::NumAny, nullable: true } } else { rc };
    lemma_row_agree(db, env, tup, ctx2);
    assert(row_in(row, cls));
    assert(crate::engine_link::classes::in_class(row[o as int], cls[o as int]));
    let x = row[o as int]->Int_0;
    assert(row[o as int] == Val::Int(x));
    let qb = block_query(tree, rv);
    match ma.dom {
        None => { lemma_rest_filter(db, c2, tree, rv); },
        Some(dd) => {
            crate::agent::subqueries::semi_join_reduction::lemma_dom_not_and(i as nat, dd@);
            crate::agent::subqueries::semi_join_reduction::lemma_dom_filter(db, c2, tree, rv, crate::agent::subqueries::semi_join_reduction::dom_pred(i as nat, dd@));
        },
    }
    lemma_once(db, env, tup, ctx2, tree);
    let t = eval_query(db, row, tree)->Ok_0;
    assert(crate::spec::typing::db_wf(db)) by { assert(crate::agent::storage_access::base_tables::tables_ok(env.tabs, db)); }
    crate::engine_link::classes_sound::lemma_query_sound(db, row, cls, tree);
    assert(crate::engine_link::classes::rows_in(t, qi_cols));
    let resid = rest_true(db, c2, rv);
    let kf = keyf(ki, hi as nat);
    let k = okey(row, ko);
    let kk = crate::engine_link::decorrelate::key_keeps(resid, kf, k);
    assert forall|m: int| 0 <= m < ki.len() implies (#[trigger] ko[m]) < row.len() <= ki[m] < row.len() + qi_cols.len()
        && row[ko[m] as int] is Int && qi_cols[ki[m] - row.len()].kind is Int by {
        assert(m == 0);
    }
    lemma_agg_keeps(db, row, c2, t, p, rv, rmap, slot, kc, ki, ko, rd, qi_cols);
    crate::engine_link::ops::lemma_filter_keeps(db, row, t, p, kk);
    crate::engine_link::ops::lemma_eval_op(db, row, fq);
    let kept = keep(t, kk);
    assert(eval_query(db, row, fq) == Ok::<Relation, SqlError>(kept));
    crate::link::join::lemma_keep_members(t, kk);
    assert forall|j: int| 0 <= j < kept.len() implies t.contains(#[trigger] kept[j]) by {}
    lemma_args_kept(db, row, c2, cls, qi_cols, ag, ac, t, kept, rd);
    let vs = args_of_rows(db, c2, ag, kept);
    // The kept rows are, as a bag, the plan's rows of key `x`.
    let s0 = keep(t, resid);
    let kmx = key_is(ma.ip as int, x);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] kk(t[j]) == (resid(t[j]) && kmx(t[j])) by {
        let r = t[j];
        assert(crate::engine_link::classes::row_in(r, qi_cols));
        assert(crate::engine_link::classes::in_class(r[i - hi], qi_cols[i - hi]));
        lemma_key_tuples(ki, hi as nat, r, row, ko);
        assert(kf(r) == key_tuple(ki, hi as nat, r));
        assert(key_tuple(ki, hi as nat, r)[0] == r[i - hi]);
        assert(k[0] == row[o as int]);
        assert(crate::spec::equality::row_not_distinct(kf(r), k) == crate::spec::equality::val_not_distinct(r[i - hi], Val::Int(x)));
    }
    lemma_keep_split(t, resid, kmx, kk);
    let mk = mkeep(db, ma, x);
    assert(eval_query(db, c2, qb)->Ok_0 == s0);
    let known = match ma.dom {
        Some(dd) => crate::agent::planning::subquery_conjunct_plans::dom_has(dd@, x),
        None => true,
    };
    if known {
        match ma.dom {
            None => { crate::engine_link::bag::lemma_keep_bag(s0, mrows(db, ma), kmx); },
            Some(dd) => {
                assert(forall|j: int| 0 <= j < t.len() ==> (#[trigger] t[j]).len() == qi_cols.len());
                lemma_dom_keep(db, c2, t, s0, resid, dd@, i as int, hi as int, x, mrows(db, ma));
            },
        }
        let af = argfn(db, c2, ag);
        crate::engine_link::bag::lemma_map_bag(keep(s0, kmx), mk, af);
        assert(vs =~= kept.map_values(af));
        assert(margs(db, ma, x) =~= mk.map_values(af));
        assert(vs.to_multiset() == margs(db, ma, x).to_multiset());
        vs.to_multiset_ensures();
        margs(db, ma, x).to_multiset_ensures();
        lemma_keep_len(mrows(db, ma), kmx);
        assert(mrows(db, ma).len() == ma.rs.n);
        assert(vs.len() < 0x1_0000_0000);
        lemma_agg_total(ag, vs, ac);
    } else {
        // Undecided tuples: only the comparison's totality (MIN / MAX need no bound on the number of rows).
        crate::agent::subqueries::semi_join_reduction::lemma_minmax_total(ag, vs, ac);
    }
    let v = agg_value(ag, vs)->Ok_0;
    lemma_agg_one(ag, vs, v);
    crate::engine_link::ops::lemma_eval_op(db, row, aq);
    assert(eval_query(db, row, aq) == Ok::<Relation, SqlError>(seq![seq![v]]));
    lemma_mul_shape(db, pe, hi as nat, ma.mul, v);
    match ma.mul {
        Some((c0, s0m, left)) => { lemma_mul_total(c0, s0m, left, v); },
        None => {},
    }
    let sv = mul_scalar(ma.mul, v)->Ok_0;
    assert(crate::engine_link::classes::in_class(sv, scls));
    assert(agg_scalar(db, pe, row.len(), seq![v]) == Ok::<Val, SqlError>(sv));
    lemma_scalar(db, row, sq, aq, pe, seq![v], sv);
    let info = crate::engine_link::classes::expr_info(db.schema, cls, view_expr(a))->Some_0;
    crate::engine_link::classes_sound::lemma_expr_sound(db, row, cls, view_expr(a));
    let va = eval_expr(db, row, view_expr(a))->Ok_0;
    lemma_cmp_value(db, row, op, view_expr(a), sq, flip, va, sv);
    if flip {
        crate::engine_link::classes_values::lemma_comparable(op, sv, scls, va, info.cls);
    } else {
        crate::engine_link::classes_values::lemma_comparable(op, va, info.cls, sv, scls);
    }
    if known && crate::engine_link::order_free::agg_order_free(ag, margs(db, ma, x)) {
        crate::engine_link::order_free::lemma_agg_value_bag(ag, margs(db, ma, x), vs);
    }
}

proof fn lemma_dom_keep(db: Database, c2: Row, t: Seq<Row>, s0: Seq<Row>, resid: spec_fn(Row) -> bool, d: Seq<i64>,
    i: int, hi: int, x: int, mr: Seq<Row>)
    requires
        s0 == keep(t, resid),
        hi == c2.len(),
        hi <= i,
        forall|j: int| 0 <= j < t.len() ==> i - hi < (#[trigger] t[j]).len(),
        d.len() >= 1,
        crate::agent::planning::subquery_conjunct_plans::dom_has(d, x),
        keep(s0, crate::agent::relations::inputs_and_tuples::where_pass(db, c2, crate::agent::subqueries::semi_join_reduction::dom_pred(i as nat, d))).to_multiset() == mr.to_multiset(),
    ensures
        keep(s0, key_is(i - hi, x)).to_multiset() == keep(mr, key_is(i - hi, x)).to_multiset(),
{
    let pd = crate::agent::subqueries::semi_join_reduction::dom_pred(i as nat, d);
    let g = crate::agent::relations::inputs_and_tuples::where_pass(db, c2, pd);
    let kmx = key_is(i - hi, x);
    crate::link::join::lemma_keep_members(t, resid);
    assert forall|j: int| 0 <= j < s0.len() implies #[trigger] kmx(s0[j]) == (g(s0[j]) && kmx(s0[j])) by {
        let r = s0[j];
        assert(t.contains(r));
        if kmx(r) {
            let e = c2 + r;
            assert(e[i] == r[i - hi]);
            crate::agent::subqueries::semi_join_reduction::lemma_dom_pred(db, e, i as nat, d);
        }
    }
    lemma_keep_split(s0, g, kmx, kmx);
    crate::engine_link::bag::lemma_keep_bag(keep(s0, g), mr, kmx);
}

// ------------------------------------------------------------------------------------------- planning

/// The plan of `a op (sq)` (`flip`: `(sq) op a`) as a lazy aggregate over the materialized inner block (`Plain`
/// when it does not apply).
pub fn plan_magg<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, op: CmpOp, a: &'a EExpr,
    sq: &'a EQuery, flip: bool, ctx2: &Vec<SVal<'a>>, cls: &Vec<VClass>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Pred>)
    -> (r: SubEntry<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        null_ctx_ok(env, ctx2@),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        pv == cmp_view(op, view_expr(*a), view_query(*sq), flip),
    ensures
        sub_entry_ok(db, env, pv, r),
        entry_total(db, env, pv, r),
    decreases fuel, 2nat,
{
    plan_magg_x(fuel, env, workers, dispatch, op, a, sq, flip, ctx2, cls, None, Ghost(db), Ghost(pv))
}

/// The plan of conjunct `j` of the block when it compares with a correlated scalar aggregate (`plan_magg`), with the
/// inner block restricted to the outer keys of the block's candidate rows when they are few (`semi_join_reduction`); `Plain`
/// when the conjunct is not a comparison with a correlated subquery over a product (the caller plans it as usual).
pub fn plan_magg_dom<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, conjs: &Vec<&'a EPred>,
    j: usize, cls: &Vec<VClass>, Ghost(db): Ghost<Database>) -> (r: SubEntry<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        j < conjs@.len(),
    ensures
        sub_entry_ok(db, env, view_pred(*conjs@[j as int]), r),
        entry_total(db, env, view_pred(*conjs@[j as int]), r),
    decreases fuel, 3nat,
{
    let p = conjs[j];
    let c = env.ctx.len();
    match p {
        EPred::Cmp { op, a, b } => {
            match b {
                EExpr::Subquery(q) => {
                    proof { assert(view_expr(*b) == Expr::Subquery(Box::new(view_query(**q)))); }
                    let ctx2 = null_ctx(env);
                    let hi = ctx2.len();
                    if query_avoids(q, c, hi) {
                        return SubEntry::Plain;
                    }
                    return plan_magg_x(fuel, env, workers, dispatch, *op, a, q, false, &ctx2, cls, Some((conjs, j)), Ghost(db), Ghost(view_pred(*p)));
                },
                _ => {},
            }
            match a {
                EExpr::Subquery(q) => {
                    proof { assert(view_expr(*a) == Expr::Subquery(Box::new(view_query(**q)))); }
                    let ctx2 = null_ctx(env);
                    let hi = ctx2.len();
                    if query_avoids(q, c, hi) {
                        return SubEntry::Plain;
                    }
                    plan_magg_x(fuel, env, workers, dispatch, *op, b, q, true, &ctx2, cls, Some((conjs, j)), Ghost(db), Ghost(view_pred(*p)))
                },
                _ => SubEntry::Plain,
            }
        },
        _ => SubEntry::Plain,
    }
}

/// The inner block's rows: with `dctx` and `allow`, restricted to the outer keys of the block's candidate rows
/// (`semi_join_reduction`, with the keys), else the whole block (`None`: the block does not evaluate).
fn inner_src<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, tree: &'a EQuery,
    rest: Vec<&'a EPred>, ctx2: &Vec<SVal<'a>>, i: usize, o: usize, allow: bool, dctx: Option<(&Vec<&'a EPred>, usize)>,
    Ghost(db): Ghost<Database>, Ghost(qspec): Ghost<Query>)
    -> (r: Option<(crate::agent::relations::sources::Src<'a>, Option<Vec<i64>>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        svals_ok(ctx2@),
        fuel >= 2,
        ctx2@.len() <= i,
        forall|k: int| 0 <= k < rest@.len() ==> !(#[trigger] conj_views(rest@)[k] is And),
        qspec == block_query(view_query(*tree), conj_views(rest@)),
        block_spec(qspec, view_query(*tree), conj_views(rest@)),
    ensures
        r matches Some((s, dom)) ==> match dom {
            None => crate::agent::relations::sources::src_ok(db, env.tabs, ctx2@, &s, qspec),
            Some(d) => allow && d@.len() >= 1 && crate::agent::relations::sources::src_ok(db, env.tabs, ctx2@, &s,
                block_query(view_query(*tree), conj_views(rest@).push(crate::agent::subqueries::semi_join_reduction::dom_pred(i as nat, d@)))),
        },
    decreases fuel, 0nat,
{
    let hi = ctx2.len();
    if allow {
        match dctx {
            Some((oconjs, j)) => {
                match crate::agent::subqueries::semi_join_reduction::outer_keys(env, oconjs, j, o, workers, dispatch, Ghost(db)) {
                    Some(d) => {
                        match crate::agent::subqueries::semi_join_reduction::eval_block_dom(fuel - 1, tree, &rest, ctx2, env.tabs, i - hi, &d,
                            workers, dispatch, Ghost(db)) {
                            Some(s) => { return Some((s, Some(d))); },
                            None => {},
                        }
                    },
                    None => {},
                }
            },
            None => {},
        }
    }
    match crate::agent::execution::query_evaluator::eval_block_q(fuel - 1, tree, rest, ctx2, env.tabs, workers, dispatch, Ghost(db), Ghost(qspec)) {
        Some(s) => Some((s, None)),
        None => None,
    }
}

/// `plan_magg`; with `dctx` (the block's conjuncts and this conjunct's index) the inner block is first tried
/// restricted to the outer keys of the block's candidate rows (`semi_join_reduction`; MIN / MAX without a factor only).
#[verifier::spinoff_prover]
fn plan_magg_x<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, op: CmpOp, a: &'a EExpr,
    sq: &'a EQuery, flip: bool, ctx2: &Vec<SVal<'a>>, cls: &Vec<VClass>, dctx: Option<(&Vec<&'a EPred>, usize)>,
    Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Pred>)
    -> (r: SubEntry<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        null_ctx_ok(env, ctx2@),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        pv == cmp_view(op, view_expr(*a), view_query(*sq), flip),
    ensures
        sub_entry_ok(db, env, pv, r),
        entry_total(db, env, pv, r),
    decreases fuel, 1nat,
{
    if fuel < 2 {
        return SubEntry::Plain;
    }
    let c = env.ctx.len();
    let hi = ctx2.len();
    let info = match total_info(cls, a) {
        Some(i) => i,
        None => { return SubEntry::Plain; },
    };
    let aq: &'a EQuery = match sq {
        EQuery::Project { input, .. } => &**input,
        _ => sq,
    };
    let (aggs, filt): (&'a Vec<EAgg>, &'a EQuery) = match aq {
        EQuery::Aggregate { aggs, input } => (aggs, &**input),
        _ => { return SubEntry::Plain; },
    };
    let (pred, tree): (&'a EPred, &'a EQuery) = match filt {
        EQuery::Filter { pred, input } => (pred, &**input),
        _ => { return SubEntry::Plain; },
    };
    if aggs.len() != 1 {
        return SubEntry::Plain;
    }
    let agg: &'a EAgg = &aggs[0];
    let pe: Option<&'a EExpr> = match sq {
        EQuery::Project { exprs, .. } => {
            if exprs.len() != 1 || !crate::agent::planning::column_references::expr_avoids(&exprs[0], 0, hi) {
                return SubEntry::Plain;
            }
            Some(&exprs[0])
        },
        _ => None,
    };
    let ghost tv = view_query(*tree);
    let ghost ag = view_agg(*agg);
    let ghost gaq = Query::Aggregate { aggs: seq![ag], input: Box::new(Query::Filter { pred: view_pred(*pred), input: Box::new(tv) }) };
    proof {
        assert(view_aggs(aggs@) =~= seq![ag]);
        assert(view_query(*filt) == Query::Filter { pred: view_pred(*pred), input: Box::new(tv) });
        assert(view_query(*aq) == gaq);
        match sq {
            EQuery::Project { exprs, input } => {
                assert(view_exprs(exprs@) =~= seq![view_expr(exprs@[0])]);
                assert(view_query(*sq) == Query::Project { exprs: view_exprs(exprs@), input: Box::new(view_query(*aq)) });
            },
            _ => { assert(aq == sq); },
        }
        assert(sq_shape(view_query(*sq), gaq, opt_view(pe), hi as nat));
    }
    let is_tree = match tree {
        EQuery::Product { .. } => true,
        _ => false,
    };
    if !is_tree || !query_avoids(tree, c, hi) || !crate::agent::planning::column_references::agg_avoids(agg, c, hi) {
        return SubEntry::Plain;
    }
    let mut conjs: Vec<&'a EPred> = Vec::new();
    collect_conjs(pred, &mut conjs);
    let ghost pc = and_conjs(view_pred(*pred));
    proof {
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(conj_views(conjs@) =~= pc);
    }
    let (rest, ki, ko, Ghost(rmap), Ghost(slot), Ghost(kc)) = match split_conjs(&conjs, c, hi) {
        Some(t) => t,
        None => { return SubEntry::Plain; },
    };
    if ki.len() != 1 {
        return SubEntry::Plain;
    }
    let i = ki[0];
    let o = ko[0];
    proof {
        assert(ki@ =~= seq![i]);
        assert(ko@ =~= seq![o]);
    }
    // Classes: the outer key a non-NULL integer, the inner key an integer, the aggregate total and comparable.
    if o >= cls.len() {
        return SubEntry::Plain;
    }
    let ok_o = match cls[o] {
        VClass { kind: VKind::Int { .. }, nullable: false } => true,
        _ => false,
    };
    if !ok_o {
        return SubEntry::Plain;
    }
    let sch = crate::gendb_entry::schema_exec::schema_exec();
    let qi = match crate::engine_link::classes_exec::query_info_exec(&sch, cls, tree) {
        Some(q) => q,
        None => { return SubEntry::Plain; },
    };
    if i < hi || i - hi >= qi.cols.len() {
        return SubEntry::Plain;
    }
    let ok_i = match qi.cols[i - hi].kind {
        VKind::Int { .. } => true,
        _ => false,
    };
    if !ok_i {
        return SubEntry::Plain;
    }
    let icls = crate::engine_link::classes_exec_ops::concat_classes(cls, &qi.cols);
    let ai = match crate::engine_link::classes_exec::agg_arg_info_exec(&sch, &icls, agg) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    let never = match ai.errs {
        Errs::Never => true,
        _ => false,
    };
    if !never {
        return SubEntry::Plain;
    }
    let (rc, numb) = match agg_res_exec(agg, ai.cls) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    let mul = match mul_of(pe, hi) {
        Some(m) => m,
        None => { return SubEntry::Plain; },
    };
    let scls = match mul {
        Some(_) => {
            let numk = match rc.kind {
                VKind::NumAny => true,
                VKind::Num { .. } => true,
                _ => false,
            };
            if !numb || !numk {
                return SubEntry::Plain;
            }
            VClass { kind: VKind::NumAny, nullable: true }
        },
        None => rc,
    };
    let okc = if flip {
        crate::engine_link::classes_exec_ops::comparable_exec(scls.kind, info.cls.kind)
    } else {
        crate::engine_link::classes_exec_ops::comparable_exec(info.cls.kind, scls.kind)
    };
    if !okc {
        return SubEntry::Plain;
    }
    let ghost rv = conj_views(rest@);
    let ghost qspec = block_query(tv, rv);
    proof {
        lemma_conjs_atoms(view_pred(*pred));
        assert forall|x: int| 0 <= x < rv.len() implies !(#[trigger] rv[x] is And) by {
            assert(rv[x] == pc[rmap[x]]);
        }
        if rv.len() > 0 {
            lemma_and_all_right(rv);
        }
        assert(block_spec(qspec, tv, conj_views(rest@)));
    }
    // The inner block restricted to the outer candidates' keys, else whole.
    let minmax = match agg {
        EAgg::Min(_) => true,
        EAgg::Max(_) => true,
        _ => false,
    };
    let nomul = match mul {
        None => true,
        Some(_) => false,
    };
    let (s, dom) = match inner_src(fuel, env, workers, dispatch, tree, rest, ctx2, i, o, minmax && nomul, dctx, Ghost(db),
        Ghost(qspec)) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    proof {
        if dom is Some {
            match agg {
                EAgg::Min(_) => { assert(view_agg(*agg) is Min); },
                EAgg::Max(_) => { assert(view_agg(*agg) is Max); },
                _ => {},
            }
        }
    }
    let pix = if workers > 1 {
        let ienv = Env { ctx: ctx2, tabs: env.tabs, inputs: &s.inputs, posmap: &s.posmap };
        typed_pix(&ienv, &s.rs, i, workers, dispatch, Ghost(db))
    } else {
        None
    };
    let ix = match pix {
        Some(_) => KeyIndex { keys: Vec::new(), lo: 0, head: Vec::new(), next: Vec::new() },
        None => {
            let keys = {
                let ienv = Env { ctx: ctx2, tabs: env.tabs, inputs: &s.inputs, posmap: &s.posmap };
                match typed_keys(&ienv, &s.rs, i, workers, dispatch, Ghost(db)) {
                    Some(v) => v,
                    None => match key_values(&ienv, &s.rs, i, Ghost(db)) {
                        Some(v) => v,
                        None => { return SubEntry::Plain; },
                    },
                }
            };
            match build_kix(keys) {
                Some(ix) => ix,
                None => { return SubEntry::Plain; },
            }
        },
    };
    let ctx2c = copy_svals(ctx2);
    let ghost s_inputs = s.inputs@;
    let ghost s_rs = s.rs;
    let crate::agent::relations::sources::Src { inputs, posmap, rs } = s;
    let ma = MAggPlan { opos: o, ip: i - hi, ix, pix, dom, agg, mul, ctx2: ctx2c, inputs, posmap, rs };
    proof {
        let c2 = svals_view(ctx2@);
        let mr = mrows(db, ma);
        assert(mr == src_rows(db, s_inputs, &s_rs));
        assert forall|j: int| 0 <= j < ma.rs.n implies ma.ip < (#[trigger] mrows(db, ma)[j]).len()
            && mrows(db, ma)[j][ma.ip as int] == Val::Int(mkeys(ma)[j] as int) by {
            let tp = src_tuple(&ma.rs, j);
            assert(svals_view(ctx2@).len() == hi);
            assert(mr[j] == tuple_row(db, ma.inputs@, tp));
        }
        reveal(magg_wf);
        assert(magg_wf(db, ma));
        assert(outer_reads(env) == crate::agent::planning::column_references::skip_range(c as nat, hi as nat));
        assert(magg_facts(db, env, ctx2@, cls@, qi.cols@, view_query(*sq), view_pred(*pred), tv, rv, rmap, slot, kc, i, o, ma,
            opt_view(pe), ai.cls, op, *a, flip));
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] magg_ok(db, env_row(db, env, tup), pv, op, *a, flip, ma) by {
            lemma_magg_tuple(db, env, tup, ctx2@, cls@, qi.cols@, view_query(*sq), view_pred(*pred), tv, rv, rmap, slot, kc,
                i, o, ma, opt_view(pe), ai.cls, op, *a, flip);
        }
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] eval_pred(db, env_row(db, env, tup), pv) is Ok by {
            lemma_magg_tuple(db, env, tup, ctx2@, cls@, qi.cols@, view_query(*sq), view_pred(*pred), tv, rv, rmap, slot, kc,
                i, o, ma, opt_view(pe), ai.cls, op, *a, flip);
        }
    }
    SubEntry::MAgg { op, e: a, flip, ma }
}

/// The keys `col[ids[i]]` of rows `lo .. hi` of an id list (`ok`: every id is a row of the column).
pub struct KeyTask {
    pub ids: Arc<Vec<u32>>,
    pub col: crate::agent::storage_access::typed_column_reads::TyCol,
    pub lo: usize,
    pub hi: usize,
    pub n: usize,
    pub out: Vec<i64>,
}

pub open spec fn keys_out(ids: Seq<u32>, col: crate::agent::storage_access::typed_column_reads::TyCol, lo: int, hi: int, out: Seq<i64>, ok: bool) -> bool {
    &&& out.len() == hi - lo
    &&& ok ==> forall|i: int| lo <= i < hi ==> (#[trigger] ids[i] as int) < col.n
    &&& ok ==> forall|i: int| lo <= i < hi ==> #[trigger] out[i - lo] as int == crate::agent::storage_access::typed_column_reads::ty_raw(col.data, ids[i] as int)
}

impl WorkerTask for KeyTask {
    type Output = (Vec<i64>, bool);

    open spec fn pre(&self) -> bool {
        &&& self.lo <= self.hi <= self.n
        &&& self.n == (*self.ids)@.len()
        &&& self.out@.len() == self.hi - self.lo
        &&& crate::agent::storage_access::typed_column_reads::tycol_wf(self.col)
        &&& !(self.col.data is W128)
    }

    open spec fn post(&self, o: (Vec<i64>, bool)) -> bool {
        keys_out((*self.ids)@, self.col, self.lo as int, self.hi as int, o.0@, o.1)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: (Vec<i64>, bool)) {
        let KeyTask { ids, col, lo, hi, n, out } = self;
        let mut out = out;
        let ir: &Vec<u32> = &*ids;
        let mut ok = true;
        let mut i = lo;
        while i < hi && ok
            invariant
                lo <= i <= hi <= n,
                n == ir@.len(),
                out@.len() == hi - lo,
                crate::agent::storage_access::typed_column_reads::tycol_wf(col),
                !(col.data is W128),
                ok ==> forall|y: int| lo <= y < i ==> (#[trigger] ir@[y] as int) < col.n,
                ok ==> forall|y: int| lo <= y < i ==> #[trigger] out@[y - lo] as int == crate::agent::storage_access::typed_column_reads::ty_raw(col.data, ir@[y] as int),
            decreases hi - i + (if ok { 1int } else { 0int }),
        {
            let id = ir[i] as usize;
            if id >= col.n {
                ok = false;
            } else {
                let v = crate::agent::storage_access::typed_column_reads::ty_get(&col, id);
                if v < i64::MIN as i128 || v > i64::MAX as i128 {
                    ok = false;
                } else {
                    let ghost before = out@;
                    put(&mut out, i - lo, v as i64);
                    proof {
                        assert(out@[i - lo] == v as i64);
                        assert(v as int == crate::agent::storage_access::typed_column_reads::ty_raw(col.data, id as int));
                        assert(id as int == ir@[i as int] as int);
                        assert forall|y: int| lo <= y < i + 1 implies (#[trigger] ir@[y] as int) < col.n by {
                            if y == i as int { assert(ir@[y] as int == id as int); }
                        }
                        assert forall|y: int| lo <= y < i + 1 implies #[trigger] out@[y - lo] as int == crate::agent::storage_access::typed_column_reads::ty_raw(col.data, ir@[y] as int) by {
                            if y < i {
                                assert(out@[y - lo] == before[y - lo]);
                            } else {
                                assert(y == i as int);
                            }
                        }
                    }
                    i = i + 1;
                }
            }
        }
        proof {
            assert(keys_out(ir@, col, lo as int, hi as int, out@, ok));
        }
        (out, ok)
    }
}

/// The keys `col[ids[i]]` of every id, on up to `workers` tasks (`None`: an id outside the column, or the workers
/// failed).
fn par_keys(ids: &Vec<u32>, col: crate::agent::storage_access::typed_column_reads::TyCol, workers: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<i64>>)
    requires
        1 <= workers <= MAX_WORKERS,
        crate::agent::storage_access::typed_column_reads::tycol_wf(col),
        !(col.data is W128),
    ensures
        r matches Some(keys) ==> keys@.len() == ids@.len()
            && (forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < col.n)
            && (forall|i: int| 0 <= i < ids@.len() ==> #[trigger] keys@[i] as int == crate::agent::storage_access::typed_column_reads::ty_raw(col.data, ids@[i] as int)),
{
    let n = ids.len();
    let mut idc: Vec<u32> = Vec::with_capacity(n);
    idc.extend_from_slice(ids.as_slice());
    proof {
        assert forall|j: int| 0 <= j < ids@.len() implies #[trigger] idc@[j] == ids@[j] by {
            assert(vstd::pervasive::cloned::<u32>(ids@[j], idc@[j]));
        }
        assert(idc@ =~= ids@);
    }
    let ghost ig = ids@;
    let chunk: usize = 65536;
    let mut nt: usize = n / chunk;
    if nt > workers {
        nt = workers;
    }
    if nt < 1 {
        nt = 1;
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1, n >= 0;
    }
    let ia = Arc::new(idc);
    let mut tasks: Vec<KeyTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n == ig.len(),
            (*ia)@ == ig,
            crate::agent::storage_access::typed_column_reads::tycol_wf(col),
            !(col.data is W128),
            tasks@.len() == i,
            forall|y: int| 0 <= y < i ==> {
                &&& (#[trigger] tasks@[y]).pre()
                &&& (*tasks@[y].ids)@ == ig
                &&& tasks@[y].col == col
                &&& tasks@[y].lo == y * size
                &&& tasks@[y].hi == if y + 1 == nt { n as int } else { (y + 1) * size }
            },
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
        let out: Vec<i64> = crate::gendb_entry::work::filled(hi - lo, 0i64);
        let task = KeyTask { ids: ia.clone(), col, lo, hi, n, out };
        tasks.push(task);
        i = i + 1;
    }
    let ghost tg = tasks@;
    let outs: Vec<(Vec<i64>, bool)> = if nt == 1 {
        let mut tasks = tasks;
        let task = tasks.pop().unwrap();
        proof { assert(task == tg[0]); }
        let o = task.run();
        let mut v: Vec<(Vec<i64>, bool)> = Vec::with_capacity(1);
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(v) => v,
            Err(_) => { return None; },
        }
    };
    proof {
        assert(outs@.len() == nt);
        assert forall|y: int| 0 <= y < nt implies #[trigger] tg[y].post(outs@[y]) by {}
    }
    let mut keys: Vec<i64> = Vec::with_capacity(n);
    let mut y: usize = 0;
    while y < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n == ig.len(),
            outs@.len() == nt,
            tg.len() == nt,
            y <= nt,
            y < nt ==> keys@.len() == y * size,
            y == nt ==> keys@.len() == n,
            forall|z: int| 0 <= z < nt ==> {
                &&& #[trigger] tg[z].post(outs@[z])
                &&& (*tg[z].ids)@ == ig
                &&& tg[z].col == col
                &&& tg[z].lo == z * size
                &&& tg[z].hi == if z + 1 == nt { n as int } else { (z + 1) * size }
            },
            keys@.len() <= n,
            forall|i2: int| 0 <= i2 < keys@.len() ==> (#[trigger] ig[i2] as int) < col.n,
            forall|i2: int| 0 <= i2 < keys@.len() ==> #[trigger] keys@[i2] as int == crate::agent::storage_access::typed_column_reads::ty_raw(col.data, ig[i2] as int),
        decreases nt - y,
    {
        let (o, ok) = (&outs[y].0, outs[y].1);
        proof {
            assert(tg[y as int].post(outs@[y as int]));
            assert((y + 1) * size == y * size + size) by (nonlinear_arith);
            if y + 1 < nt {
                assert((y + 1) * size <= n) by (nonlinear_arith) requires y + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        if !ok {
            return None;
        }
        let m = o.len();
        let ghost k0 = keys@.len();
        proof {
            assert(m == tg[y as int].hi - tg[y as int].lo);
            assert(k0 + m <= n);
        }
        let mut z: usize = 0;
        while z < m
            invariant
                m == o@.len(),
                z <= m,
                keys@.len() == k0 + z,
                k0 == y * size,
                *o == outs@[y as int].0,
                outs@[y as int].1,
                tg[y as int].post(outs@[y as int]),
                tg[y as int].lo == k0,
                (*tg[y as int].ids)@ == ig,
                tg[y as int].col == col,
                k0 + m <= n,
                forall|i2: int| 0 <= i2 < keys@.len() ==> (#[trigger] ig[i2] as int) < col.n,
                forall|i2: int| 0 <= i2 < keys@.len() ==> #[trigger] keys@[i2] as int == crate::agent::storage_access::typed_column_reads::ty_raw(col.data, ig[i2] as int),
            decreases m - z,
        {
            let kv = o[z];
            proof {
                let lo = tg[y as int].lo as int;
                let hi = tg[y as int].hi as int;
                assert(lo <= k0 + z < hi);
                assert(o@[(k0 + z) - lo] as int == crate::agent::storage_access::typed_column_reads::ty_raw(col.data, ig[k0 + z] as int));
                assert((ig[k0 + z] as int) < col.n);
            }
            let ghost kb = keys@;
            keys.push(kv);
            proof {
                assert forall|i2: int| 0 <= i2 < keys@.len() implies (#[trigger] ig[i2] as int) < col.n by {
                    if i2 == kb.len() {
                        let lo = tg[y as int].lo as int;
                        assert(ig[k0 + z] == ig[(k0 + z - lo) + lo]);
                    }
                }
                assert forall|i2: int| 0 <= i2 < keys@.len() implies #[trigger] keys@[i2] as int == crate::agent::storage_access::typed_column_reads::ty_raw(col.data, ig[i2] as int) by {
                    if i2 < kb.len() { assert(keys@[i2] == kb[i2]); }
                }
            }
            z = z + 1;
        }
        proof {
            if y + 1 < nt {
                assert(keys@.len() == (y + 1) * size);
            } else {
                assert(keys@.len() == n);
            }
        }
        y = y + 1;
    }
    Some(keys)
}

/// The integer values of environment position `i` on every tuple of the list, read as typed keys when `i` is an
/// integer column of a base input (`None`: otherwise, or a NULL id).
fn typed_keys<'a, 'b>(ienv: &Env<'a, 'b>, rs: &RowSet, i: usize, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>) -> (r: Option<Vec<i64>>)
    requires
        env_ok(ienv, db),
        rowset_wf(db, ienv.inputs@, rs),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(vals) ==> vals@.len() == rs.n && forall|k: int| 0 <= k < rs.n ==>
            i < env_row(db, ienv, #[trigger] src_tuple(rs, k)).len()
            && env_row(db, ienv, src_tuple(rs, k))[i as int] == Val::Int(vals@[k] as int),
{
    let c = ienv.ctx.len();
    if i < c || i - c >= ienv.posmap.len() {
        return None;
    }
    proof { assert(posmap_ok(ienv.posmap@, ienv.inputs@)); }
    let (k, col) = ienv.posmap[i - c];
    let t = match &ienv.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => { return None; },
    };
    proof {
        assert(inputs_wf(db, ienv.inputs@));
        assert(input_wf(db, &ienv.inputs@[k as int]));
        assert(col < input_width(&ienv.inputs@[k as int]));
    }
    let tc = match crate::agent::storage_access::typed_column_reads::ty_col(ienv.tabs, t, col, Ghost(db)) {
        Some(tc) => tc,
        None => { return None; },
    };
    let ok = match (tc.fam, tc.data) {
        (crate::agent::storage_access::typed_column_reads::TyFam::Int, crate::agent::storage_access::typed_column_reads::TyData::W32(_)) => true,
        (crate::agent::storage_access::typed_column_reads::TyFam::Int, crate::agent::storage_access::typed_column_reads::TyData::W64(_)) => true,
        _ => false,
    };
    if !ok {
        return None;
    }
    proof { assert(rs.ids@[k as int]@.len() == rs.n); }
    let vals = par_keys(&rs.ids[k], tc, workers, dispatch)?;
    proof {
        assert forall|x: int| 0 <= x < rs.n implies i < env_row(db, ienv, #[trigger] src_tuple(rs, x)).len()
            && env_row(db, ienv, src_tuple(rs, x))[i as int] == Val::Int(vals@[x] as int) by {
            let tp = src_tuple(rs, x);
            let id = rs.ids@[k as int]@[x];
            assert(tuple_ok(db, ienv.inputs@, tp));
            assert(tp[k as int] == id);
            assert(vals@[x] as int == crate::agent::storage_access::typed_column_reads::ty_raw(tc.data, id as int));
            assert((id as int) < tc.n);
            assert(id != NULL_ID) by {
                assert(tc.n == db.tables[t as int].len());
                assert(db.tables[t as int].len() < NULL_ID) by {
                    assert(input_wf(db, &ienv.inputs@[k as int]));
                }
            }
            crate::agent::relations::conjunct_reads::lemma_env_col(db, ienv, tp, i as int);
            assert(slot_row(db, &ienv.inputs@[k as int], id) == db.tables[t as int][id as int]);
            assert(crate::agent::storage_access::typed_column_reads::ty_val(tc, id as int) == db.tables[t as int][id as int][col as int]);
        }
    }
    Some(vals)
}

/// The key index (on worker tasks) of the integer values of environment position `i` on every tuple of the list, read
/// as typed keys when `i` is an integer column of a base input (`None`: otherwise, a NULL id, or `parallel_row_index` declined).
fn typed_pix<'a, 'b>(ienv: &Env<'a, 'b>, rs: &RowSet, i: usize, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>) -> (r: Option<crate::agent::storage_access::parallel_row_index::PIx>)
    requires
        env_ok(ienv, db),
        rowset_wf(db, ienv.inputs@, rs),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(px) ==> crate::agent::storage_access::parallel_row_index::pix_wf(px) && px.keys@.len() == rs.n && forall|k: int| 0 <= k < rs.n ==>
            i < env_row(db, ienv, #[trigger] src_tuple(rs, k)).len()
            && env_row(db, ienv, src_tuple(rs, k))[i as int] == Val::Int(px.keys@[k] as int),
{
    let c = ienv.ctx.len();
    if i < c || i - c >= ienv.posmap.len() {
        return None;
    }
    proof { assert(posmap_ok(ienv.posmap@, ienv.inputs@)); }
    let (k, col) = ienv.posmap[i - c];
    let t = match &ienv.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => { return None; },
    };
    proof {
        assert(inputs_wf(db, ienv.inputs@));
        assert(input_wf(db, &ienv.inputs@[k as int]));
        assert(col < input_width(&ienv.inputs@[k as int]));
    }
    let tc = match crate::agent::storage_access::typed_column_reads::ty_col(ienv.tabs, t, col, Ghost(db)) {
        Some(tc) => tc,
        None => { return None; },
    };
    let ok = match (tc.fam, tc.data) {
        (crate::agent::storage_access::typed_column_reads::TyFam::Int, crate::agent::storage_access::typed_column_reads::TyData::W32(_)) => true,
        (crate::agent::storage_access::typed_column_reads::TyFam::Int, crate::agent::storage_access::typed_column_reads::TyData::W64(_)) => true,
        _ => false,
    };
    if !ok {
        return None;
    }
    proof { assert(rs.ids@[k as int]@.len() == rs.n); }
    let px = crate::agent::storage_access::parallel_row_index::par_index(&rs.ids[k], tc, workers, dispatch)?;
    let ghost vals = px.keys@;
    proof {
        assert forall|x: int| 0 <= x < rs.n implies i < env_row(db, ienv, #[trigger] src_tuple(rs, x)).len()
            && env_row(db, ienv, src_tuple(rs, x))[i as int] == Val::Int(vals[x] as int) by {
            let tp = src_tuple(rs, x);
            let id = rs.ids@[k as int]@[x];
            assert(tuple_ok(db, ienv.inputs@, tp));
            assert(tp[k as int] == id);
            assert(vals[x] as int == crate::agent::storage_access::typed_column_reads::ty_raw(tc.data, id as int));
            assert((id as int) < tc.n);
            assert(id != NULL_ID) by {
                assert(tc.n == db.tables[t as int].len());
                assert(db.tables[t as int].len() < NULL_ID) by {
                    assert(input_wf(db, &ienv.inputs@[k as int]));
                }
            }
            crate::agent::relations::conjunct_reads::lemma_env_col(db, ienv, tp, i as int);
            assert(slot_row(db, &ienv.inputs@[k as int], id) == db.tables[t as int][id as int]);
            assert(crate::agent::storage_access::typed_column_reads::ty_val(tc, id as int) == db.tables[t as int][id as int][col as int]);
        }
    }
    Some(px)
}

fn copy_svals<'a>(v: &Vec<SVal<'a>>) -> (r: Vec<SVal<'a>>)
    ensures r@ == v@,
{
    let n = v.len();
    let mut r: Vec<SVal<'a>> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == v@.len(),
            i <= n,
            r@ == v@.subrange(0, i as int),
        decreases n - i,
    {
        r.push(v[i]);
        i = i + 1;
    }
    proof { assert(r@ =~= v@); }
    r
}

} // verus!
