//! `WHERE p` over `t0 LEFT JOIN t ON <key equalities>` when the keys are dictionary-coded text columns and the
//! WHERE condition makes it an anti-join: every conjunct reads the left row alone (pushed into the left table's
//! block evaluation) or is `#y IS NULL` for a right key position `y` (at least one). The left rows passing the left
//! conjuncts are the left block's tuple list; the keys of both sides become exact packed codes in the right side's
//! code space (`dictionary_join_keys`, `dictionary_translation`); the right codes are put in an open-addressing hash set (`open_addressing_code_set::build_oset`) and the
//! left rows probed on worker tasks (`open_addressing_code_set::anti_probe_o`); the output is the unmatched left tuples with a NULL
//! right id, proved to be a bag-equal outcome of the statement (`anti_join_correctness::lemma_anti_link`). Any other shape
//! answers `None` (the caller evaluates generally).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::scalar::*;
use crate::spec::relation::null_row;
use crate::schema::schema_spec;
use crate::exec::ast::*;
use crate::flat_tables::TABLE_COUNT;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::engine_link::bag::flat_by;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::execution::query_evaluator::eval_block_q;
use crate::agent::joins::left::left_join::{NO_CODE, key_eq_pred, is_key_eq, concat_posmap, lemma_tuple_concat, lemma_null_tuple,
    lemma_prefix_right};
use crate::agent::relations::inputs_and_tuples::lemma_and_conjs;
use crate::agent::joins::left::index_left_join::{table_posmap, lemma_base_tuple};
use crate::agent::storage_access::dictionary_translation::*;
use crate::agent::joins::left::dictionary_join_keys::*;
use crate::agent::joins::anti::unmatched_rows::*;
use crate::agent::joins::anti::open_addressing_code_set::{build_oset, anti_probe_o};
use crate::agent::storage_access::parallel_dictionary_translation::dk_map_par;
use crate::agent::joins::left::left_side_conditions::*;
use crate::agent::joins::anti::anti_join_correctness::*;
use crate::agent::relations::tuple_lists::null_tuple;
use crate::agent::relations::sources::{Src, src_ok};
use crate::agent::relations::from_block_shape::{block_spec, collect_conjs};
use crate::agent::planning::column_references::{pred_short, pshort};

verus! {

// ------------------------------------------------------------------------------------------- shapes

/// The key conjuncts of an ON condition: every conjunct `#x = #y` with `lo <= x < mid <= y < hi` (`None`: another
/// conjunct).
pub fn on_keys(on: &EPred, lo: usize, mid: usize, hi: usize) -> (r: Option<Vec<(usize, usize)>>)
    ensures r matches Some(ks) ==> on_keys_ok(view_pred(*on), ks@, lo as nat, mid as nat, hi as nat),
{
    let mut conjs: Vec<&EPred> = Vec::new();
    collect_conjs(on, &mut conjs);
    proof {
        assert(conj_views(Seq::<&EPred>::empty()) =~= Seq::<Pred>::empty());
    }
    let ghost cs = conj_views(conjs@);
    let nc = conjs.len();
    if nc == 0 {
        return None;
    }
    let mut ks: Vec<(usize, usize)> = Vec::new();
    let mut k: usize = 0;
    while k < nc
        invariant
            nc == conjs@.len(),
            cs == conj_views(conjs@),
            cs == and_conjs(view_pred(*on)),
            k <= nc,
            ks@.len() == k,
            forall|q: int| 0 <= q < k ==> {
                &&& lo <= (#[trigger] ks@[q]).0 < mid
                &&& mid <= ks@[q].1 < hi
                &&& key_eq_pred(cs[q], ks@[q].0 as nat, ks@[q].1 as nat)
            },
        decreases nc - k,
    {
        let p = conjs[k];
        let (i, j) = match p {
            EPred::Cmp { op, a, b } => match (a, b) {
                (EExpr::Col(i), EExpr::Col(j)) => (*i, *j),
                _ => { return None; },
            },
            _ => { return None; },
        };
        let (x, y) = if lo <= i && i < mid && mid <= j && j < hi {
            (i, j)
        } else if lo <= j && j < mid && mid <= i && i < hi {
            (j, i)
        } else {
            return None;
        };
        if !is_key_eq(p, x, y) {
            return None;
        }
        proof {
            assert(cs[k as int] == view_pred(*conjs@[k as int]));
        }
        let ghost k0 = ks@;
        ks.push((x, y));
        proof {
            assert forall|q: int| 0 <= q < k + 1 implies {
                &&& lo <= (#[trigger] ks@[q]).0 < mid
                &&& mid <= ks@[q].1 < hi
                &&& key_eq_pred(cs[q], ks@[q].0 as nat, ks@[q].1 as nat)
            } by {
                if q < k {
                    assert(ks@[q] == k0[q]);
                }
            }
        }
        k = k + 1;
    }
    Some(ks)
}

/// The WHERE conjuncts split: the left conjuncts (short), every other conjunct a key `IS NULL` test; the flag tells
/// whether there is one (the anti-join shape), else every conjunct is a left conjunct (`None`: another shape).
pub fn split_where<'a>(conjs: &Vec<&'a EPred>, n: usize, ks: &Vec<(usize, usize)>) -> (r: Option<(Vec<&'a EPred>, bool)>)
    ensures
        r matches Some(cb) ==> (cb.1 ==> where_ok(conj_views(conjs@), conj_views(cb.0@), n as nat, ks@))
            && (!cb.1 ==> push_ok(conj_views(conjs@), conj_views(cb.0@), n as nat)),
{
    let ghost cs = conj_views(conjs@);
    let mut cl: Vec<&'a EPred> = Vec::new();
    let mut any = false;
    let nc = conjs.len();
    let nk = ks.len();
    // src[q]: the conjunct of left conjunct q; pos[m]: the left conjunct of conjunct m (-1: a key IS NULL test)
    let ghost mut src: Seq<int> = Seq::empty();
    let ghost mut pos: Seq<int> = Seq::empty();
    let ghost mut nkw: int = 0;
    let mut m: usize = 0;
    while m < nc
        invariant
            nc == conjs@.len(),
            nk == ks@.len(),
            m <= nc,
            cs == conj_views(conjs@),
            src.len() == cl@.len(),
            pos.len() == m,
            forall|q: int| 0 <= q < cl@.len() ==> 0 <= #[trigger] src[q] < m && cs[src[q]] == conj_views(cl@)[q]
                && pshort(conj_views(cl@)[q], n as nat),
            forall|mm: int| 0 <= mm < m ==> (#[trigger] pos[mm] == -1 && is_nk(cs[mm], ks@))
                || (0 <= pos[mm] < cl@.len() && conj_views(cl@)[pos[mm]] == cs[mm] && pshort(cs[mm], n as nat)),
            any ==> 0 <= nkw < m && is_nk(cs[nkw], ks@),
            !any ==> forall|mm: int| 0 <= mm < m ==> #[trigger] pos[mm] >= 0,
        decreases nc - m,
    {
        let p = conjs[m];
        proof {
            assert(cs[m as int] == view_pred(*conjs@[m as int]));
        }
        if pred_short(p, n) {
            let ghost c0 = conj_views(cl@);
            let ghost s0 = src;
            let ghost p0 = pos;
            cl.push(p);
            proof {
                let c1 = conj_views(cl@);
                assert(c1 =~= c0.push(view_pred(*p)));
                src = src.push(m as int);
                pos = pos.push(c0.len() as int);
                assert forall|q: int| 0 <= q < c1.len() implies 0 <= #[trigger] src[q] < m + 1 && cs[src[q]] == c1[q]
                    && pshort(c1[q], n as nat) by {
                    if q < c0.len() {
                        assert(c1[q] == c0[q] && src[q] == s0[q]);
                    }
                }
                assert forall|mm: int| 0 <= mm < m + 1 implies (#[trigger] pos[mm] == -1 && is_nk(cs[mm], ks@))
                    || (0 <= pos[mm] < c1.len() && c1[pos[mm]] == cs[mm] && pshort(cs[mm], n as nat)) by {
                    if mm < m {
                        assert(pos[mm] == p0[mm]);
                        if p0[mm] != -1 {
                            assert(c1[p0[mm]] == c0[p0[mm]]);
                        }
                    }
                }
                if !any {
                    assert forall|mm: int| 0 <= mm < m + 1 implies #[trigger] pos[mm] >= 0 by {
                        if mm < m { assert(pos[mm] == p0[mm]); }
                    }
                }
            }
        } else {
            let y = match p {
                EPred::IsNull(e) => match e {
                    EExpr::Col(y) => {
                        proof {
                            assert(*p == EPred::IsNull(*e));
                            assert(view_expr(*e) == Expr::Col(*y as nat));
                            assert(view_pred(*p) == Pred::IsNull(view_expr(*e)));
                        }
                        *y
                    },
                    _ => { return None; },
                },
                _ => { return None; },
            };
            let mut k: usize = 0;
            let mut found = false;
            while k < nk && !found
                invariant
                    nk == ks@.len(),
                    k <= nk,
                    found ==> k >= 1 && ks@[k - 1].1 == y,
                decreases nk - k,
            {
                if ks[k].1 == y {
                    found = true;
                }
                k = k + 1;
            }
            if !found {
                return None;
            }
            let ghost p0 = pos;
            proof {
                assert(is_nk(cs[m as int], ks@)) by {
                    assert(cs[m as int] == Pred::IsNull(Expr::Col((ks@[k - 1]).1 as nat)));
                }
                pos = pos.push(-1);
                assert forall|mm: int| 0 <= mm < m + 1 implies (#[trigger] pos[mm] == -1 && is_nk(cs[mm], ks@))
                    || (0 <= pos[mm] < cl@.len() && conj_views(cl@)[pos[mm]] == cs[mm] && pshort(cs[mm], n as nat)) by {
                    if mm < m { assert(pos[mm] == p0[mm]); }
                }
                nkw = m as int;
            }
            any = true;
        }
        m = m + 1;
    }
    let ghost cv = conj_views(cl@);
    proof {
        assert forall|q: int| 0 <= q < cv.len() implies pshort(#[trigger] cv[q], n as nat)
            && exists|mm: int| 0 <= mm < cs.len() && cs[mm] == cv[q] by {
            assert(cs[src[q]] == cv[q]);
        }
        assert forall|mm: int| 0 <= mm < cs.len() implies is_nk(#[trigger] cs[mm], ks@)
            || (pshort(cs[mm], n as nat) && exists|q: int| 0 <= q < cv.len() && cv[q] == cs[mm]) by {
            if pos[mm] != -1 {
                assert(cv[pos[mm]] == cs[mm]);
            }
        }
    }
    if !any {
        proof {
            assert forall|mm: int| 0 <= mm < cs.len() implies pshort(#[trigger] cs[mm], n as nat)
                && exists|q: int| 0 <= q < cv.len() && cv[q] == cs[mm] by {
                assert(pos[mm] >= 0);
                assert(cv[pos[mm]] == cs[mm]);
            }
            assert(push_ok(cs, cv, n as nat));
        }
        return Some((cl, false));
    }
    proof {
        assert(is_nk(cs[nkw], ks@));
        assert(where_ok(cs, cv, n as nat, ks@));
    }
    Some((cl, true))
}

// ------------------------------------------------------------------------------------------- key columns

/// Key `k`'s columns: dictionary columns `cx` of `t0` and `cy` of `t`, the left codes translated into the right
/// dictionary, the right entry count as radix.
pub open spec fn kcol_ok(tabs: &Tables, t0: int, t: int, cx: int, cy: int, pk: PKey, bk: BKey) -> bool {
    match (tabs.cols@[t0][cx], tabs.cols@[t][cy]) {
        (TCol::Dk { codes: lc, offs: lo, bytes: lb }, TCol::Dk { codes: rc, offs: ro, bytes: rb }) => {
            &&& pk.codes == lc
            &&& bk.codes == rc
            &&& dmap_ok(pk.map@, lo@, lb@, ro@, rb@)
            &&& pk.radix as int == ro@.len() - 1
            &&& bk.radix == pk.radix
        },
        _ => false,
    }
}

pub open spec fn kcols_ok(tabs: &Tables, t0: int, t: int, nctx: int, wl: int, ks: Seq<(usize, usize)>, pk: Seq<PKey>,
    bk: Seq<BKey>) -> bool {
    &&& pk.len() == ks.len()
    &&& bk.len() == ks.len()
    &&& forall|k: int| 0 <= k < ks.len() ==> kcol_ok(tabs, t0, t, (#[trigger] ks[k]).0 - nctx, ks[k].1 - nctx - wl, pk[k], bk[k])
}

/// The keys of both sides from the key positions (`None`: a key column that is not a dictionary column, an empty
/// right dictionary, or radixes whose product exceeds 2^63).
pub fn key_setup(tabs: &Tables, t0: usize, t: usize, nctx: usize, wl: usize, wr: usize, ks: &Vec<(usize, usize)>,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<(Vec<PKey>, Vec<BKey>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        t0 < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[t0 as int] > 0,
        tabs.rows@[t as int] > 0,
        wl == table_width(t0 as int),
        wr == table_width(t as int),
        forall|k: int| 0 <= k < ks@.len() ==> nctx <= (#[trigger] ks@[k]).0 < nctx + wl && nctx + wl <= ks@[k].1 < nctx + wl + wr,
    ensures
        r matches Some(pb) ==> {
            &&& kcols_ok(tabs, t0 as int, t as int, nctx as int, wl as int, ks@, pb.0@, pb.1@)
            &&& pkeys_wf(pb.0@, tabs.rows@[t0 as int] as int)
            &&& bkeys_wf(pb.1@, tabs.rows@[t as int] as int)
            &&& keys_agree(pb.0@, pb.1@)
        },
{
    proof {
        assert(table_ok(tabs, db, t0 as int));
        assert(table_ok(tabs, db, t as int));
    }
    let n0 = tabs.rows[t0];
    let nr = tabs.rows[t];
    let nk = ks.len();
    let mut pk: Vec<PKey> = Vec::new();
    let mut bk: Vec<BKey> = Vec::new();
    let mut prod: u64 = 1;
    let mut k: usize = 0;
    while k < nk
        invariant
            1 <= workers <= MAX_WORKERS,
            tables_ok(tabs, db),
            t0 < TABLE_COUNT,
            t < TABLE_COUNT,
            table_ok(tabs, db, t0 as int),
            table_ok(tabs, db, t as int),
            n0 == tabs.rows@[t0 as int],
            nr == tabs.rows@[t as int],
            n0 > 0,
            nr > 0,
            wl == table_width(t0 as int),
            wr == table_width(t as int),
            nk == ks@.len(),
            forall|q: int| 0 <= q < ks@.len() ==> nctx <= (#[trigger] ks@[q]).0 < nctx + wl && nctx + wl <= ks@[q].1 < nctx + wl + wr,
            k <= nk,
            pk@.len() == k,
            bk@.len() == k,
            prod as int == prod_p(pk@, k as int),
            1 <= prod <= 0x8000_0000_0000_0000,
            forall|q: int| 0 <= q < k ==> kcol_ok(tabs, t0 as int, t as int, (#[trigger] ks@[q]).0 - nctx, ks@[q].1 - nctx - wl, pk@[q], bk@[q]),
            pkeys_wf(pk@, n0 as int),
            bkeys_wf(bk@, nr as int),
            keys_agree(pk@, bk@),
        decreases nk - k,
    {
        let cx = ks[k].0 - nctx;
        let cy = ks[k].1 - nctx - wl;
        let lcol = &tabs.cols[t0][cx];
        let rcol = &tabs.cols[t][cy];
        proof {
            assert(tcol_wf(tabs.cols@[t0 as int][cx as int], n0 as int));
            assert(tcol_wf(tabs.cols@[t as int][cy as int], nr as int));
        }
        match (lcol, rcol) {
            (TCol::Dk { codes: lc, offs: lo, bytes: lb }, TCol::Dk { codes: rc, offs: ro, bytes: rb }) => {
                proof {
                    lemma_dk_wf(*lc, lo@, lb@, n0 as int);
                    lemma_dk_wf(*rc, ro@, rb@, nr as int);
                }
                let nre = ro.len() - 1;
                if nre == 0 || ro.len() >= NO_ENTRY as usize || nre as u64 > 0x8000_0000_0000_0000u64 / prod {
                    return None;
                }
                let rad = nre as u64;
                proof {
                    let d = 0x8000_0000_0000_0000int;
                    let pp = prod as int;
                    let q = d / pp;
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d, pp);
                    assert((rad as int) * pp <= d) by (nonlinear_arith)
                        requires rad as int <= q, pp > 0, d == pp * q + d % pp, d % pp >= 0;
                    assert(pp * (rad as int) == (rad as int) * pp) by (nonlinear_arith);
                    assert(pp * (rad as int) >= 1) by (nonlinear_arith) requires pp >= 1, rad >= 1;
                }
                let map = dk_map_par(lo, lb, ro, rb, workers, dispatch);
                let p = PKey { codes: codes_copy(lc), map, radix: rad };
                let b = BKey { codes: codes_copy(rc), radix: rad };
                let ghost pk0 = pk@;
                let ghost bk0 = bk@;
                pk.push(p);
                bk.push(b);
                proof {
                    assert(pk@[k as int] == p);
                    assert(prod_p(pk@, k as int) == prod_p(pk0, k as int)) by {
                        lemma_prod_prefix(pk0, pk@, k as int);
                    }
                    assert forall|q: int| 0 <= q < k + 1 implies kcol_ok(tabs, t0 as int, t as int, (#[trigger] ks@[q]).0 - nctx,
                        ks@[q].1 - nctx - wl, pk@[q], bk@[q]) by {
                        if q < k {
                            assert(pk@[q] == pk0[q] && bk@[q] == bk0[q]);
                        }
                    }
                    assert forall|kk: int| 0 <= kk < pk@.len() implies codes_len((#[trigger] pk@[kk]).codes) == n0 && pk@[kk].radix >= 1 by {
                        if kk < k { assert(pk@[kk] == pk0[kk]); }
                    }
                    assert forall|kk: int, i: int| 0 <= kk < pk@.len() && 0 <= i < n0 implies
                        #[trigger] codes_at(pk@[kk].codes, i) < pk@[kk].map@.len() by {
                        if kk < k {
                            assert(pk@[kk] == pk0[kk]);
                        } else {
                            assert(codes_at(*lc, i) <= lo@.len() - 1);
                        }
                    }
                    assert forall|kk: int, dd: int| 0 <= kk < pk@.len() && 0 <= dd < pk@[kk].map@.len() implies
                        #[trigger] pk@[kk].map@[dd] == NO_ENTRY || (pk@[kk].map@[dd] as int) < pk@[kk].radix by {
                        if kk < k {
                            assert(pk@[kk] == pk0[kk]);
                        } else if dd < lo@.len() - 1 {
                            assert(dmap_one(p.map@[dd], dd, lo@, lb@, ro@, rb@));
                        }
                    }
                    assert forall|kk: int| 0 <= kk < bk@.len() implies codes_len((#[trigger] bk@[kk]).codes) == nr by {
                        if kk < k { assert(bk@[kk] == bk0[kk]); }
                    }
                    assert forall|kk: int, j: int| 0 <= kk < bk@.len() && 0 <= j < nr implies
                        #[trigger] codes_at(bk@[kk].codes, j) <= bk@[kk].radix by {
                        if kk < k {
                            assert(bk@[kk] == bk0[kk]);
                        } else {
                            assert(codes_at(*rc, j) <= ro@.len() - 1);
                        }
                    }
                    assert forall|kk: int| 0 <= kk < pk@.len() implies (#[trigger] pk@[kk]).radix == bk@[kk].radix by {
                        if kk < k { assert(pk@[kk] == pk0[kk] && bk@[kk] == bk0[kk]); }
                    }
                }
                prod = prod * rad;
            },
            _ => { return None; },
        }
        k = k + 1;
    }
    Some((pk, bk))
}

pub proof fn lemma_prod_prefix(a: Seq<PKey>, b: Seq<PKey>, k: int)
    requires
        0 <= k <= a.len(),
        k <= b.len(),
        forall|q: int| 0 <= q < k ==> a[q] == b[q],
    ensures
        prod_p(a, k) == prod_p(b, k),
    decreases k,
{
    if k > 0 {
        lemma_prod_prefix(a, b, k - 1);
        assert(a[k - 1] == b[k - 1]);
    }
}

// ------------------------------------------------------------------------------------------- one pair

pub open spec fn lrow_of(db: Database, t0: int, id: u32) -> Row {
    if id == NULL_ID { null_row(table_width(t0)) } else { db.tables[t0][id as int] }
}

pub proof fn lemma_col_val(db: Database, tabs: &Tables, t: usize, c: int, i: int)
    requires
        tables_ok(tabs, db),
        t < TABLE_COUNT,
        tabs.rows@[t as int] > 0,
        0 <= c < table_width(t as int),
        0 <= i < tabs.rows@[t as int],
    ensures
        db.tables[t as int][i][c] == tcol_value(tabs.cols@[t as int][c], i),
        tcol_wf(tabs.cols@[t as int][c], tabs.rows@[t as int] as int),
{
    assert(table_ok(tabs, db, t as int));
}

pub proof fn lemma_eq_eval(db: Database, e: Row, q: Pred, x: nat, y: nat)
    requires
        key_eq_pred(q, x, y),
        x < e.len(),
        y < e.len(),
    ensures
        eval_pred(db, e, q) == cmp_truth(CmpOp::Eq, e[x as int], e[y as int])
            || eval_pred(db, e, q) == cmp_truth(CmpOp::Eq, e[y as int], e[x as int]),
{
    assert(eval_expr(db, e, Expr::Col(x)) == Ok::<Val, SqlError>(e[x as int]));
    assert(eval_expr(db, e, Expr::Col(y)) == Ok::<Val, SqlError>(e[y as int]));
}

#[verifier::spinoff_prover]
pub proof fn lemma_pair_key(db: Database, tabs: &Tables, c: Row, on: Pred, ks: Seq<(usize, usize)>, t0: usize, t: usize,
    pk: Seq<PKey>, bk: Seq<BKey>, id: u32, j: int, k: int)
    requires
        tables_ok(tabs, db),
        t0 < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[t0 as int] > 0,
        tabs.rows@[t as int] > 0,
        on_keys_ok(on, ks, c.len(), c.len() + table_width(t0 as int), c.len() + table_width(t0 as int) + table_width(t as int)),
        kcols_ok(tabs, t0 as int, t as int, c.len() as int, table_width(t0 as int) as int, ks, pk, bk),
        id == NULL_ID || (id as int) < tabs.rows@[t0 as int],
        0 <= j < tabs.rows@[t as int],
        0 <= k < ks.len(),
    ensures ({
        let e = c + lrow_of(db, t0 as int, id) + db.tables[t as int][j];
        &&& eval_pred(db, e, and_conjs(on)[k]) is Ok
        &&& (eval_pred(db, e, and_conjs(on)[k]) == Ok::<Truth, SqlError>(Truth::True))
            == (id != NULL_ID && pcomp(pk, k, id as int) != NO_ENTRY && pcomp(pk, k, id as int) as int == bcomp(bk, k, j))
    }),
{
    assert(table_ok(tabs, db, t0 as int));
    assert(table_ok(tabs, db, t as int));
    let wl = table_width(t0 as int);
    let l = lrow_of(db, t0 as int, id);
    let rr = db.tables[t as int][j];
    let e = c + l + rr;
    if id != NULL_ID {
        lemma_table_row(db, t0 as int, id as int);
    }
    lemma_table_row(db, t as int, j);
    let (x, y) = (ks[k].0 as int, ks[k].1 as int);
    let cx = x - c.len();
    let cy = y - c.len() - wl;
    assert(kcol_ok(tabs, t0 as int, t as int, cx, cy, pk[k], bk[k]));
    let q = and_conjs(on)[k];
    assert(key_eq_pred(q, x as nat, y as nat));
    assert(e[x] == l[cx]);
    assert(e[y] == rr[cy]);
    lemma_eq_eval(db, e, q, x as nat, y as nat);
    lemma_col_val(db, tabs, t, cy, j);
    if id != NULL_ID {
        lemma_col_val(db, tabs, t0, cx, id as int);
    }
    match (tabs.cols@[t0 as int][cx], tabs.cols@[t as int][cy]) {
        (TCol::Dk { codes: lc, offs: lo, bytes: lb }, TCol::Dk { codes: rc, offs: ro, bytes: rb }) => {
            let n0 = tabs.rows@[t0 as int] as int;
            let nr = tabs.rows@[t as int] as int;
            assert(e[y] == dk_value(rc, ro@, rb@, j));
            if id == NULL_ID {
                assert(e[x] == Val::Null);
            } else {
                assert(e[x] == dk_value(lc, lo@, lb@, id as int));
                lemma_dk_key(lc, lo@, lb@, n0, rc, ro@, rb@, nr, pk[k].map@, id as int, j);
            }
        },
        _ => {},
    }
}

pub proof fn lemma_pair(db: Database, tabs: &Tables, c: Row, on: Pred, ks: Seq<(usize, usize)>, t0: usize, t: usize,
    pk: Seq<PKey>, bk: Seq<BKey>, id: u32, j: int)
    requires
        tables_ok(tabs, db),
        t0 < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[t0 as int] > 0,
        tabs.rows@[t as int] > 0,
        tabs.rows@[t0 as int] < NULL_ID,
        on_keys_ok(on, ks, c.len(), c.len() + table_width(t0 as int), c.len() + table_width(t0 as int) + table_width(t as int)),
        kcols_ok(tabs, t0 as int, t as int, c.len() as int, table_width(t0 as int) as int, ks, pk, bk),
        pkeys_wf(pk, tabs.rows@[t0 as int] as int),
        bkeys_wf(bk, tabs.rows@[t as int] as int),
        keys_agree(pk, bk),
        id == NULL_ID || (id as int) < tabs.rows@[t0 as int],
        0 <= j < tabs.rows@[t as int],
    ensures ({
        let e = c + lrow_of(db, t0 as int, id) + db.tables[t as int][j];
        &&& eval_pred(db, e, on) is Ok
        &&& (eval_pred(db, e, on) == Ok::<Truth, SqlError>(Truth::True)) == (pcode(pk, id) != NO_CODE && pcode(pk, id) == bcode(bk, j))
    }),
{
    let e = c + lrow_of(db, t0 as int, id) + db.tables[t as int][j];
    let cs = and_conjs(on);
    assert forall|k: int| 0 <= k < cs.len() implies {
        &&& #[trigger] eval_pred(db, e, cs[k]) is Ok
        &&& (eval_pred(db, e, cs[k]) == Ok::<Truth, SqlError>(Truth::True))
            == (id != NULL_ID && pcomp(pk, k, id as int) != NO_ENTRY && pcomp(pk, k, id as int) as int == bcomp(bk, k, j))
    } by {
        lemma_pair_key(db, tabs, c, on, ks, t0, t, pk, bk, id, j, k);
    }
    lemma_and_conjs(db, e, on);
    lemma_code_match(pk, bk, tabs.rows@[t0 as int] as int, tabs.rows@[t as int] as int, id, j);
    let kk = pk.len() as int;
    if eval_pred(db, e, on) == Ok::<Truth, SqlError>(Truth::True) {
        assert forall|k: int| 0 <= k < kk implies #[trigger] pcomp(pk, k, id as int) != NO_ENTRY && pcomp(pk, k, id as int) as int == bcomp(bk, k, j) by {
            assert(eval_pred(db, e, cs[k]) == Ok::<Truth, SqlError>(Truth::True));
        }
        assert(eval_pred(db, e, cs[0]) == Ok::<Truth, SqlError>(Truth::True));
        assert(comps_match(pk, bk, id as int, j, kk));
    }
    if pcode(pk, id) != NO_CODE && pcode(pk, id) == bcode(bk, j) {
        assert(comps_match(pk, bk, id as int, j, kk));
        assert forall|k: int| 0 <= k < cs.len() implies #[trigger] eval_pred(db, e, cs[k]) == Ok::<Truth, SqlError>(Truth::True) by {
            assert(pcomp(pk, k, id as int) != NO_ENTRY && pcomp(pk, k, id as int) as int == bcomp(bk, k, j));
        }
    }
}

// ------------------------------------------------------------------------------------------- output rows

pub proof fn lemma_anti_rows(lrows: Seq<Row>, h: spec_fn(Row) -> Seq<Row>, lc: Seq<u64>, rc: Seq<u64>, w: nat, k: int)
    requires
        0 <= k <= lrows.len(),
        lc.len() == lrows.len(),
        forall|i: int| 0 <= i < lrows.len() ==> h(#[trigger] lrows[i])
            == if unm(lc, rc, i) { seq![lrows[i] + null_row(w)] } else { Seq::<Row>::empty() },
    ensures
        flat_by(lrows.take(k), h) == Seq::new(anti_idx(lc, rc, 0, k).len(), |r: int| lrows[anti_idx(lc, rc, 0, k)[r]] + null_row(w)),
    decreases k,
{
    let a = anti_idx(lc, rc, 0, k);
    if k == 0 {
        assert(lrows.take(0) =~= Seq::<Row>::empty());
        assert(Seq::new(a.len(), |r: int| lrows[a[r]] + null_row(w)) =~= Seq::<Row>::empty());
    } else {
        lemma_anti_rows(lrows, h, lc, rc, w, k - 1);
        let s = lrows.take(k);
        assert(s.drop_last() =~= lrows.take(k - 1));
        assert(s.last() == lrows[k - 1]);
        let a0 = anti_idx(lc, rc, 0, k - 1);
        let p0 = Seq::new(a0.len(), |r: int| lrows[a0[r]] + null_row(w));
        if unm(lc, rc, k - 1) {
            assert(a == a0 + seq![k - 1]);
            assert(Seq::new(a.len(), |r: int| lrows[a[r]] + null_row(w)) =~= p0 + seq![lrows[k - 1] + null_row(w)]);
        } else {
            assert(a =~= a0);
            assert(p0 + Seq::<Row>::empty() =~= p0);
        }
    }
}

pub proof fn lemma_out_rows<'a>(db: Database, tabs: &Tables, tl: usize, t: usize, lin: Seq<Input<'a>>, lrs: &RowSet,
    lids: Seq<u32>, a: Seq<int>, inputs: Seq<Input<'a>>, out: &RowSet)
    requires
        tables_ok(tabs, db),
        tl < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[t as int] < NULL_ID,
        lin == seq![Input::<'a>::Base(tl)],
        inputs == lin + seq![Input::<'a>::Base(t)],
        inputs_wf(db, lin),
        rowset_wf(db, lin, lrs),
        lrs.ids@.len() == 1,
        lrs.ids@[0]@ == lids,
        forall|r: int| 0 <= r < a.len() ==> 0 <= #[trigger] a[r] < lrs.n,
        out.n == a.len(),
        out.ids@.len() == 2,
        out.ids@[0]@ == emit_ids(lids, a),
        out.ids@[1]@ == Seq::new(out.n as nat, |r: int| NULL_ID),
    ensures
        inputs_wf(db, inputs),
        rowset_wf(db, inputs, out),
        src_rows(db, inputs, out) == Seq::new(a.len(), |r: int| src_rows(db, lin, lrs)[a[r]] + null_row(table_width(t as int))),
{
    let rin = seq![Input::<'a>::Base(t)];
    let lrows = src_rows(db, lin, lrs);
    let wr = table_width(t as int);
    assert(table_ok(tabs, db, t as int));
    assert forall|k: int| 0 <= k < inputs.len() implies input_wf(db, #[trigger] &inputs[k]) by {
        if k == 0 { assert(inputs[0] == lin[0]); } else { assert(inputs[1] == Input::<'a>::Base(t)); }
    }
    lemma_null_tuple(db, rin);
    assert(null_tuple(1) =~= seq![NULL_ID]);
    assert(rin[0] == Input::<'a>::Base(t));
    assert(prefix_width(rin, 0) == 0);
    assert(input_width(&rin[0]) == wr);
    assert(prefix_width(rin, 1) == wr);
    let orows = Seq::new(a.len(), |r: int| lrows[a[r]] + null_row(wr));
    assert forall|r: int| 0 <= r < out.n implies tuple_ok(db, inputs, #[trigger] src_tuple(out, r))
        && tuple_row(db, inputs, src_tuple(out, r)) == orows[r] by {
        let i = a[r];
        let lt = src_tuple(lrs, i);
        assert(lt =~= seq![lids[i]]);
        assert(src_tuple(out, r) =~= lt + seq![NULL_ID]);
        assert(tuple_ok(db, lin, lt));
        assert(tuple_ok(db, rin, seq![NULL_ID]));
        lemma_tuple_concat(db, lin, rin, lt, seq![NULL_ID]);
        assert(lrows[i] == tuple_row(db, lin, lt));
    }
    assert(rowset_wf(db, inputs, out));
    assert(src_rows(db, inputs, out) =~= orows);
}

pub proof fn lemma_rows_anti<'a>(db: Database, tabs: &Tables, c: Row, onp: Pred, tl: usize, t: usize, ks: Seq<(usize, usize)>,
    lin: Seq<Input<'a>>, lrs: &RowSet, lids: Seq<u32>, pks: Seq<PKey>, bks: Seq<BKey>, rcs: Seq<u64>)
    requires
        tables_ok(tabs, db),
        tl < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[tl as int] > 0,
        tabs.rows@[t as int] > 0,
        tabs.rows@[tl as int] < NULL_ID,
        lin == seq![Input::<'a>::Base(tl)],
        rowset_wf(db, lin, lrs),
        lrs.ids@.len() == 1,
        lrs.ids@[0]@ == lids,
        on_keys_ok(onp, ks, c.len(), c.len() + table_width(tl as int), c.len() + table_width(tl as int) + table_width(t as int)),
        kcols_ok(tabs, tl as int, t as int, c.len() as int, table_width(tl as int) as int, ks, pks, bks),
        pkeys_wf(pks, tabs.rows@[tl as int] as int),
        bkeys_wf(bks, tabs.rows@[t as int] as int),
        keys_agree(pks, bks),
        rcs == Seq::new(tabs.rows@[t as int] as nat, |j: int| bcode(bks, j)),
    ensures ({
        let lrows = src_rows(db, lin, lrs);
        let lc = lcs(pks, lids);
        let ha = anti_block(db, c, db.tables[t as int], onp, table_width(t as int));
        &&& lc.len() == lrows.len()
        &&& forall|i: int| 0 <= i < lrows.len() ==> ha(#[trigger] lrows[i])
            == if unm(lc, rcs, i) { seq![lrows[i] + null_row(table_width(t as int))] } else { Seq::<Row>::empty() }
    }),
{
    let lrows = src_rows(db, lin, lrs);
    let lc = lcs(pks, lids);
    let rr = db.tables[t as int];
    let wr = table_width(t as int);
    let ha = anti_block(db, c, rr, onp, wr);
    assert(table_ok(tabs, db, tl as int));
    assert(table_ok(tabs, db, t as int));
    assert forall|i: int| 0 <= i < lrows.len() implies ha(#[trigger] lrows[i])
        == if unm(lc, rcs, i) { seq![lrows[i] + null_row(wr)] } else { Seq::<Row>::empty() } by {
        let id = lids[i];
        assert(tuple_ok(db, lin, src_tuple(lrs, i)));
        assert(src_tuple(lrs, i) =~= seq![id]);
        lemma_base_tuple(db, lin, tl, id);
        assert(lrows[i] == lrow_of(db, tl as int, id));
        assert(lc[i] == pcode(pks, id));
        assert forall|j: int| 0 <= j < rr.len() implies
            (#[trigger] eval_pred(db, c + lrows[i] + rr[j], onp) == Ok::<Truth, SqlError>(Truth::True)) == (lc[i] != NO_CODE && rcs[j] == lc[i]) by {
            lemma_pair(db, tabs, c, onp, ks, tl, t, pks, bks, id, j);
        }
        if unm(lc, rcs, i) {
            assert(!exists|j: int| 0 <= j < rr.len() && #[trigger] eval_pred(db, c + lrows[i] + rr[j], onp) == Ok::<Truth, SqlError>(Truth::True));
        } else {
            let j = choose|j: int| 0 <= j < rcs.len() && #[trigger] rcs[j] == lc[i];
            assert(eval_pred(db, c + lrows[i] + rr[j], onp) == Ok::<Truth, SqlError>(Truth::True));
        }
    }
}

pub proof fn lemma_out_ok<'a>(db: Database, tabs: &Tables, c: Row, pv: Pred, onp: Pred, tl: usize, t: usize, ks: Seq<(usize, usize)>,
    cv: Seq<Pred>, lin: Seq<Input<'a>>, lrs: &RowSet, lids: Seq<u32>, pks: Seq<PKey>, bks: Seq<BKey>, rcs: Seq<u64>,
    inputs: Seq<Input<'a>>, out: &RowSet)
    requires
        tables_ok(tabs, db),
        tl < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[tl as int] > 0,
        tabs.rows@[t as int] > 0,
        tabs.rows@[tl as int] < NULL_ID,
        tabs.rows@[t as int] < NULL_ID,
        lin == seq![Input::<'a>::Base(tl)],
        inputs == lin + seq![Input::<'a>::Base(t)],
        inputs_wf(db, lin),
        rowset_wf(db, lin, lrs),
        lrs.ids@.len() == 1,
        lrs.ids@[0]@ == lids,
        on_keys_ok(onp, ks, c.len(), c.len() + table_width(tl as int), c.len() + table_width(tl as int) + table_width(t as int)),
        kcols_ok(tabs, tl as int, t as int, c.len() as int, table_width(tl as int) as int, ks, pks, bks),
        pkeys_wf(pks, tabs.rows@[tl as int] as int),
        bkeys_wf(bks, tabs.rows@[t as int] as int),
        keys_agree(pks, bks),
        rcs == Seq::new(tabs.rows@[t as int] as nat, |j: int| bcode(bks, j)),
        where_ok(and_conjs(pv), cv, c.len() + table_width(tl as int), ks),
        bag_ok(db, c, qleft(cv, tl as nat), src_rows(db, lin, lrs)),
        out.n == anti_idx(lcs(pks, lids), rcs, 0, lids.len() as int).len(),
        out.ids@.len() == 2,
        out.ids@[0]@ == emit_ids(lids, anti_idx(lcs(pks, lids), rcs, 0, lids.len() as int)),
        out.ids@[1]@ == Seq::new(out.n as nat, |r: int| NULL_ID),
    ensures
        inputs_wf(db, inputs),
        rowset_wf(db, inputs, out),
        bag_ok(db, c, Query::Filter { pred: pv, input: Box::new(Query::LeftJoin { left: Box::new(Query::Table(tl as nat)),
            right: Box::new(Query::Table(t as nat)), on: onp }) }, src_rows(db, inputs, out)),
{
    let lc = lcs(pks, lids);
    let nl = lids.len() as int;
    assert(lrs.n == nl);
    let a = anti_idx(lc, rcs, 0, nl);
    let lrows = src_rows(db, lin, lrs);
    let rr = db.tables[t as int];
    let wr = table_width(t as int);
    let ha = anti_block(db, c, rr, onp, wr);
    lemma_anti_range(lc, rcs, 0, nl);
    lemma_out_rows(db, tabs, tl, t, lin, lrs, lids, a, inputs, out);
    lemma_rows_anti(db, tabs, c, onp, tl, t, ks, lin, lrs, lids, pks, bks, rcs);
    lemma_anti_rows(lrows, ha, lc, rcs, wr, nl);
    assert(lrows.take(nl) =~= lrows);
    // the ON condition is total on every pair of table rows
    assert(table_ok(tabs, db, tl as int));
    assert(table_ok(tabs, db, t as int));
    assert forall|i: int, j: int| 0 <= i < db.tables[tl as int].len() && 0 <= j < rr.len() implies
        #[trigger] eval_pred(db, c + db.tables[tl as int][i] + rr[j], onp) is Ok by {
        lemma_pair(db, tabs, c, onp, ks, tl, t, pks, bks, i as u32, j);
        assert(lrow_of(db, tl as int, i as u32) == db.tables[tl as int][i]);
    }
    lemma_anti_link(db, c, pv, tl as nat, t as nat, onp, cv, ks, lrows, src_rows(db, inputs, out));
}

// ------------------------------------------------------------------------------------------- the statement

/// `WHERE pred` over `left LEFT JOIN right ON on` in the anti-join shape over dictionary-coded keys (see the module
/// header); `None`: another shape or a check failed.
#[verifier::spinoff_prover]
pub fn filter_left_join<'a>(fuel: u64, pred: &'a EPred, left: &'a EQuery, right: &'a EQuery, on: &'a EPred,
    ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        fuel > 0,
    ensures
        r matches Some(s) ==> src_ok(db, tabs, ctx@, &s, Query::Filter { pred: view_pred(*pred), input: Box::new(Query::LeftJoin {
                left: Box::new(view_query(*left)), right: Box::new(view_query(*right)), on: view_pred(*on) }) })
            && s.posmap@.len() == query_arity(db.schema, view_query(*left)) + query_arity(db.schema, view_query(*right)),
    decreases fuel, 1nat,
{
    let tl = match left { EQuery::Table(x) => *x, _ => { return None; } };
    let t = match right { EQuery::Table(x) => *x, _ => { return None; } };
    if tl >= TABLE_COUNT || t >= TABLE_COUNT {
        return None;
    }
    proof {
        assert(table_ok(tabs, db, tl as int));
        assert(table_ok(tabs, db, t as int));
    }
    let n0 = tabs.rows[tl];
    let nr = tabs.rows[t];
    if n0 == 0 || nr == 0 || n0 >= NULL_ID as usize || nr >= NULL_ID as usize || nr > (usize::MAX - 1) / 2 {
        return None;
    }
    let wl = tabs.ncols[tl];
    let wr = tabs.ncols[t];
    let nctx = ctx.len();
    if nctx > usize::MAX - wl || nctx + wl > usize::MAX - wr {
        return None;
    }
    let n = nctx + wl;
    let ghost c = svals_view(ctx@);
    let ghost onp = view_pred(*on);
    let ghost pv = view_pred(*pred);
    let ks = on_keys(on, nctx, n, n + wr)?;
    let mut conjs: Vec<&'a EPred> = Vec::new();
    collect_conjs(pred, &mut conjs);
    proof {
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(conj_views(conjs@) =~= and_conjs(pv));
    }
    let (cl, anti) = split_where(&conjs, n, &ks)?;
    let ghost cv = conj_views(cl@);
    let ghost ql = qleft(cv, tl as nat);
    proof {
        assert(c.len() == nctx);
        assert(view_query(*left) == Query::Table(tl as nat));
        assert(view_query(*right) == Query::Table(t as nat));
        lemma_conjs_atoms(pv);
        if cv.len() > 0 {
            assert forall|q: int| 0 <= q < cv.len() implies !(#[trigger] cv[q] is And) by {
                let m = choose|m: int| 0 <= m < and_conjs(pv).len() && and_conjs(pv)[m] == cv[q];
            }
            lemma_and_all_left(cv);
        }
        assert(block_spec(ql, view_query(*left), cv));
    }
    // the left filter fused into the anti probe when its conjuncts compile into one kernel (on worker tasks; one
    // worker evaluates the left block's list first, measured faster there)
    if anti && workers > 1 {
        match crate::agent::joins::anti::scan_fused_anti_join::anti_fused(&cl, tl, t, wl, wr, &ks, ctx, tabs, workers, dispatch, Ghost(db),
            Ghost(pv), Ghost(onp)) {
            Some(s) => { return Some(s); },
            None => {},
        }
    }
    let ls = eval_block_q(fuel, left, cl, ctx, tabs, workers, dispatch, Ghost(db), Ghost(ql))?;
    if ls.inputs.len() != 1 || ls.rs.ids.len() != 1 || ls.rs.n >= NULL_ID as usize {
        return None;
    }
    let t0 = match &ls.inputs[0] { Input::Base(x) => *x, _ => { return None; } };
    if t0 != tl {
        return None;
    }
    let ghost lin = ls.inputs@;
    let ghost lrows = src_rows(db, lin, &ls.rs);
    proof {
        assert(lin =~= seq![Input::<'a>::Base(tl)]);
    }
    let (pk, bk) = key_setup(tabs, tl, t, nctx, wl, wr, &ks, workers, dispatch, Ghost(db))?;
    if anti {
        return anti_run(ls, tl, t, wr, &ks, pk, bk, tabs, workers, dispatch, Ghost(db), Ghost(c), Ghost(pv), Ghost(onp), Ghost(cv));
    }
    // left conjuncts only: the LEFT JOIN of the filtered left rows
    push_run(ls, tl, t, wl, wr, &ks, pk, bk, on, ctx, tabs, workers, dispatch, Ghost(db), Ghost(pv), Ghost(cv))
}

#[verifier::spinoff_prover]
fn push_run<'a>(ls: Src<'a>, tl: usize, t: usize, wl: usize, wr: usize, ks: &Vec<(usize, usize)>, pk: Vec<PKey>, bk: Vec<BKey>,
    on: &'a EPred, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(pv): Ghost<Pred>, Ghost(cv): Ghost<Seq<Pred>>) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        src_ok(db, tabs, ctx@, &ls, qleft(cv, tl as nat)),
        ls.inputs@ == seq![Input::<'a>::Base(tl)],
        ls.rs.ids@.len() == 1,
        ls.rs.n < NULL_ID,
        tl < TABLE_COUNT,
        t < TABLE_COUNT,
        0 < tabs.rows@[tl as int] < NULL_ID,
        0 < tabs.rows@[t as int] < NULL_ID,
        wl == table_width(tl as int),
        wr == table_width(t as int),
        on_keys_ok(view_pred(*on), ks@, ctx@.len() as nat, (ctx@.len() + wl) as nat, (ctx@.len() + wl + wr) as nat),
        kcols_ok(tabs, tl as int, t as int, ctx@.len() as int, wl as int, ks@, pk@, bk@),
        pkeys_wf(pk@, tabs.rows@[tl as int] as int),
        bkeys_wf(bk@, tabs.rows@[t as int] as int),
        keys_agree(pk@, bk@),
        push_ok(and_conjs(pv), cv, (ctx@.len() + wl) as nat),
    ensures
        r matches Some(s) ==> src_ok(db, tabs, ctx@, &s, Query::Filter { pred: pv, input: Box::new(Query::LeftJoin {
                left: Box::new(Query::Table(tl as nat)), right: Box::new(Query::Table(t as nat)), on: view_pred(*on) }) })
            && s.posmap@.len() == wl + wr,
{
    let ghost c = svals_view(ctx@);
    let ghost onp = view_pred(*on);
    proof {
        assert(c.len() == ctx@.len());
        lemma_push_ok(db, tabs, c, pv, onp, tl, t, ks@, cv, pk@, bk@);
    }
    let s = crate::agent::joins::left::dictionary_key_left_join::dk_join_run(ls, Ghost(qleft(cv, tl as nat)), tl, t, wl, wr, ks, pk, bk, on, ctx, tabs,
        workers, dispatch, Ghost(db))?;
    Some(s)
}

pub proof fn lemma_push_ok(db: Database, tabs: &Tables, c: Row, pv: Pred, onp: Pred, tl: usize, t: usize, ks: Seq<(usize, usize)>,
    cv: Seq<Pred>, pks: Seq<PKey>, bks: Seq<BKey>)
    requires
        tables_ok(tabs, db),
        tl < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[tl as int] > 0,
        tabs.rows@[t as int] > 0,
        tabs.rows@[tl as int] < NULL_ID,
        on_keys_ok(onp, ks, c.len(), c.len() + table_width(tl as int), c.len() + table_width(tl as int) + table_width(t as int)),
        kcols_ok(tabs, tl as int, t as int, c.len() as int, table_width(tl as int) as int, ks, pks, bks),
        pkeys_wf(pks, tabs.rows@[tl as int] as int),
        bkeys_wf(bks, tabs.rows@[t as int] as int),
        keys_agree(pks, bks),
        push_ok(and_conjs(pv), cv, c.len() + table_width(tl as int)),
    ensures
        eval_query(db, c, qleft(cv, tl as nat)) is Ok ==>
            eval_query(db, c, Query::Filter { pred: pv, input: Box::new(Query::LeftJoin { left: Box::new(Query::Table(tl as nat)),
                right: Box::new(Query::Table(t as nat)), on: onp }) })
            == eval_query(db, c, Query::LeftJoin { left: Box::new(qleft(cv, tl as nat)), right: Box::new(Query::Table(t as nat)), on: onp }),
{
    assert(table_ok(tabs, db, tl as int));
    assert(table_ok(tabs, db, t as int));
    let rr = db.tables[t as int];
    assert forall|i: int, j: int| 0 <= i < db.tables[tl as int].len() && 0 <= j < rr.len() implies
        #[trigger] eval_pred(db, c + db.tables[tl as int][i] + rr[j], onp) is Ok by {
        lemma_pair(db, tabs, c, onp, ks, tl, t, pks, bks, i as u32, j);
        assert(lrow_of(db, tl as int, i as u32) == db.tables[tl as int][i]);
    }
    if eval_query(db, c, qleft(cv, tl as nat)) is Ok {
        lemma_push_link(db, c, pv, tl as nat, t as nat, onp, cv);
    }
}

#[verifier::spinoff_prover]
fn anti_run<'a>(ls: Src<'a>, tl: usize, t: usize, wr: usize, ks: &Vec<(usize, usize)>, pk: Vec<PKey>, bk: Vec<BKey>,
    tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(c): Ghost<Row>,
    Ghost(pv): Ghost<Pred>, Ghost(onp): Ghost<Pred>, Ghost(cv): Ghost<Seq<Pred>>) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        tl < TABLE_COUNT,
        t < TABLE_COUNT,
        tabs.rows@[tl as int] > 0,
        tabs.rows@[t as int] > 0,
        tabs.rows@[tl as int] < NULL_ID,
        tabs.rows@[t as int] < NULL_ID,
        tabs.rows@[t as int] <= (usize::MAX - 1) / 2,
        wr == table_width(t as int),
        ls.inputs@ == seq![Input::<'a>::Base(tl)],
        ls.rs.ids@.len() == 1,
        ls.rs.n < NULL_ID,
        inputs_wf(db, ls.inputs@),
        posmap_ok(ls.posmap@, ls.inputs@),
        rowset_wf(db, ls.inputs@, &ls.rs),
        bag_ok(db, c, qleft(cv, tl as nat), src_rows(db, ls.inputs@, &ls.rs)),
        on_keys_ok(onp, ks@, c.len(), c.len() + table_width(tl as int), c.len() + table_width(tl as int) + table_width(t as int)),
        where_ok(and_conjs(pv), cv, c.len() + table_width(tl as int), ks@),
        kcols_ok(tabs, tl as int, t as int, c.len() as int, table_width(tl as int) as int, ks@, pk@, bk@),
        pkeys_wf(pk@, tabs.rows@[tl as int] as int),
        bkeys_wf(bk@, tabs.rows@[t as int] as int),
        keys_agree(pk@, bk@),
    ensures
        r matches Some(s) ==> {
            &&& inputs_wf(db, s.inputs@)
            &&& posmap_ok(s.posmap@, s.inputs@)
            &&& rowset_wf(db, s.inputs@, &s.rs)
            &&& bag_ok(db, c, Query::Filter { pred: pv, input: Box::new(Query::LeftJoin { left: Box::new(Query::Table(tl as nat)),
                    right: Box::new(Query::Table(t as nat)), on: onp }) }, src_rows(db, s.inputs@, &s.rs))
            &&& s.posmap@.len() == table_width(tl as int) + table_width(t as int)
        },
{
    let n0 = tabs.rows[tl];
    let nr = tabs.rows[t];
    let ghost lin = ls.inputs@;
    let ghost pks = pk@;
    let ghost bks = bk@;
    let ghost rcs = Seq::new(nr as nat, |j: int| bcode(bks, j));
    let ba = Arc::new(bk);
    let (parts, npart) = build_oset(&ba, nr, Ghost(pks), Ghost(n0 as int), workers, dispatch)?;
    let Src { inputs: linputs, posmap: lpm, rs: lrs } = ls;
    let ghost lrs0 = lrs;
    let RowSet { n: nl, ids: mut lids_v } = lrs;
    let lid = match lids_v.pop() { Some(v) => v, None => { return None; } };
    proof {
        assert(lid@ == lrs0.ids@[0]@);
        assert(table_ok(tabs, db, tl as int));
        assert(lin[0] == Input::<'a>::Base(tl));
        assert(input_len(db, &lin[0]) == n0);
        assert forall|i: int| 0 <= i < lid@.len() implies #[trigger] lid@[i] == NULL_ID || (lid@[i] as int) < n0 by {
            assert(lrs0.ids@[0]@.len() == lrs0.n);
            assert(tuple_ok(db, lin, src_tuple(&lrs0, i)));
            assert(src_tuple(&lrs0, i)[0] == lid@[i]);
        }
    }
    let ghost lids = lid@;
    let ka = Arc::new(pk);
    let la = Arc::new(lid);
    let pa = Arc::new(parts);
    let out0 = anti_probe_o(&ka, &la, &pa, npart, Ghost(rcs), Ghost(n0 as int), workers, dispatch)?;
    let m = out0.len();
    let out1: Vec<u32> = vec![NULL_ID; m];
    proof {
        assert(out1@ =~= Seq::new(m as nat, |r: int| NULL_ID));
    }
    let mut ids: Vec<Vec<u32>> = Vec::new();
    ids.push(out0);
    ids.push(out1);
    let out = RowSet { n: m, ids };
    let rpm = table_posmap(t, wr, Ghost(db));
    let ghost rin = seq![Input::<'a>::Base(t)];
    let pm = concat_posmap(&lpm, &rpm, 1, Ghost(lin), Ghost(rin));
    let mut inputs = linputs;
    inputs.push(Input::Base(t));
    proof {
        assert(inputs@ =~= lin + rin);
        lemma_out_ok(db, tabs, c, pv, onp, tl, t, ks@, cv, lin, &lrs0, lids, pks, bks, rcs, inputs@, &out);
        lemma_prefix_right(lin, rin, 1);
        assert(lin[0] == Input::<'a>::Base(tl));
        assert(rin[0] == Input::<'a>::Base(t));
        assert(prefix_width(lin, 0) == 0);
        assert(prefix_width(rin, 0) == 0);
        assert(input_width(&lin[0]) == table_width(tl as int));
        assert(input_width(&rin[0]) == table_width(t as int));
        assert(prefix_width(lin, 1) == table_width(tl as int));
        assert(prefix_width(rin, 1) == table_width(t as int));
    }
    Some(Src { inputs, posmap: pm, rs: out })
}

} // verus!
