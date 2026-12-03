//! TPC-H Q7 (volume shipping) over the flat storages: revenue between the nations `$1` and `$2` (either as the
//! supplier's or the customer's nation) per supplier nation, customer nation and ship year 1995/1996.
//!
//! Plan of a call (`query`):
//! 1. key -> tag maps (`keymap::TagMap`; tag 1 when a nation's name is `$1`, plus 2 when it is `$2`): the nations'
//!    (`tags::nation_tags`), then the suppliers' and the customers' from their nation keys (`tags::fk_tag_pass`,
//!    parallel). Positional keys (`key == key[0] + row`) use the row tags as the map; other keys get a built map
//!    (`keymap::tm_build`: direct-address over the key range when it is dense, hashed otherwise);
//! 2. the orders: when no nation is `$1` or none is `$2` nothing qualifies (`both_tags`). When the sampled order
//!    keys ascend (`oindex::oix_build`: every 4096th key, a slope per segment and a radix table over the samples), the
//!    scan searches each candidate's order key in its segment; when many candidates come in no order of their order
//!    keys (`plan::est_cands`), the orders' row tags (2 bits per order) are built first and replace the reads of the
//!    found order's customer key and tag. When the sampled keys do not ascend, or a search does not find its key
//!    (keys not sorted after all), the orders' map (order key -> customer tag) is built and the scan reads it;
//! 3. lineitem scan (`plan::scan_pass`, one task per core over interleaved blocks of rows, `scan`): per 64-row word
//!    a vectorized mask of the rows shipped in 1995-1996, then the supplier's tag on its set bits (on every row of
//!    words with many set bits); for the
//!    candidates, in small batches, the order's tag decides whether the row qualifies and its group, and four groups
//!    accumulate count, volume and absolute volume. When a map build falls short, the general serial scan
//!    (`plan::general_pass`, linear key searches) computes the same sums;
//! 4. an absolute volume beyond `i128::MAX` answers `Capacity` (`capacity`); otherwise the non-empty groups in
//!    ORDER BY order (`answer::out_grp`).
//! The proof: the statement's body is a GROUP BY over the projected product of six tables (`denotation`); the
//! primary keys collapse every group's sum over the product to a sum over lineitem rows (`groups`), the rows'
//! groups and tags (`lines`); `answer` and `capacity` state the fixed claim for each outcome.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::{QueryError, WorkerFailure};
use crate::gendb_entry::stores::{Stores, StoresView};
use crate::gendb_entry::{answer_meets, stores_ready, bound_db, outcome_ok, Answer};
use crate::gendb_params::Params;
use crate::query::{param_domain, query_spec_at};
use crate::exec::value::{EVal, view_row};
use crate::exec::text::lex_cmp_exec;
use crate::spec::text::lex_cmp;
use crate::link::query::view_rows;
use crate::link::expr::i128_max;
use crate::stores::flat_lineitem::interface as li;
use crate::stores::flat_orders::interface as oi;
use crate::stores::flat_customer::interface as ci;
use crate::stores::flat_supplier::interface as si;
use crate::stores::flat_nation::interface as ni;

pub mod common;
pub mod tables;
pub mod dates;
pub mod normal_form;
pub mod denotation;
pub mod lines;
pub mod groups;
pub mod scan;
pub mod tags;
pub mod keymap;
pub mod oindex;
pub mod plan;
pub mod answer;
pub mod capacity;

use tables::*;
use normal_form::*;
use lines::*;
use scan::*;
use tags::*;
use plan::*;
use keymap::*;
use oindex::*;
use answer::*;

verus! {

/// A copy of a byte slice.
fn copy_bytes(p: &[u8]) -> (v: Vec<u8>)
    ensures v@ == p@,
{
    let mut v: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < p.len()
        invariant i <= p@.len(), v@ == p@.subrange(0, i as int),
        decreases p@.len() - i,
    {
        v.push(p[i]);
        i = i + 1;
        proof { assert(v@ =~= p@.subrange(0, i as int)); }
    }
    proof { assert(v@ =~= p@); }
    v
}

/// The output row of group `g` with volume sum `s`: `supp_nation, cust_nation, l_year, revenue`.
fn group_row(p1: &[u8], p2: &[u8], g: usize, s: i128, Ghost(ps): Ghost<Seq<Literal>>) -> (row: Vec<EVal>)
    requires g < 4, p1@ == p1_of(ps), p2@ == p2_of(ps),
    ensures view_row(row@) == grp_row(ps, g as int, s as int),
{
    let (a, b) = if g < 2 { (p1, p2) } else { (p2, p1) };
    let mut row: Vec<EVal> = Vec::new();
    row.push(EVal::Text(copy_bytes(a)));
    row.push(EVal::Text(copy_bytes(b)));
    row.push(EVal::Num { coeff: if g % 2 == 0 { 1995 } else { 1996 }, scale: 0 });
    row.push(EVal::Num { coeff: s, scale: 4 });
    proof {
        assert(view_row(row@) =~= grp_row(ps, g as int, s as int));
    }
    row
}

/// The output rows: the non-empty groups in ORDER BY order (`answer::out_grp`).
fn output_rows(acc: &Acc, p1: &[u8], p2: &[u8], Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: (Vec<Vec<EVal>>, Ghost<Seq<int>>))
    requires acc_ok(*acc, sv, ps, 0, n_l(sv)), p1@ == p1_of(ps), p2@ == p2_of(ps),
    ensures sel_ok(sv, ps, r.1@), view_rows(r.0@) == answer_rows(sv, ps, r.1@),
{
    let first = lex_cmp_exec(&copy_bytes(p1), &copy_bytes(p2)) <= 0;
    let mut rows: Vec<Vec<EVal>> = Vec::new();
    let ghost mut sel: Seq<int> = Seq::empty();
    let mut q: usize = 0;
    while q < 4
        invariant
            acc_ok(*acc, sv, ps, 0, n_l(sv)), p1@ == p1_of(ps), p2@ == p2_of(ps),
            first == (lex_cmp(p1_of(ps), p2_of(ps)) <= 0), q <= 4,
            forall|i: int| 0 <= i < sel.len() ==> 0 <= #[trigger] sel[i] < q,
            forall|i: int, j: int| 0 <= i < j < sel.len() ==> #[trigger] sel[i] < #[trigger] sel[j],
            forall|i: int| 0 <= i < sel.len() ==> lsum(sv, ps, out_grp(ps, #[trigger] sel[i]), 0, 0, n_l(sv)) > 0,
            forall|x: int| 0 <= x < q && lsum(sv, ps, out_grp(ps, x), 0, 0, n_l(sv)) > 0 ==> #[trigger] sel.contains(x),
            view_rows(rows@) == answer_rows(sv, ps, sel),
        decreases 4 - q,
    {
        let g: usize = if first { q } else { if q < 2 { q + 2 } else { q - 2 } };
        assert(g as int == out_grp(ps, q as int));
        let n = acc.cnt[g];
        if n > 0 {
            let row = group_row(p1, p2, g, acc.sum[g], Ghost(ps));
            let ghost rows0 = rows@;
            let ghost sel0 = sel;
            rows.push(row);
            proof {
                sel = sel.push(q as int);
                assert(view_rows(rows@) =~= answer_rows(sv, ps, sel)) by {
                    assert(view_rows(rows@) =~= view_rows(rows0).push(view_row(rows@[rows@.len() - 1]@)));
                    assert(answer_rows(sv, ps, sel) =~= answer_rows(sv, ps, sel0).push(
                        grp_row(ps, g as int, lsum(sv, ps, g as int, 1, 0, n_l(sv)))));
                }
                assert forall|x: int| 0 <= x < q + 1 && lsum(sv, ps, out_grp(ps, x), 0, 0, n_l(sv)) > 0 implies #[trigger] sel.contains(x) by {
                    if x < q {
                        assert(sel0.contains(x));
                        let i = choose|i: int| 0 <= i < sel0.len() && sel0[i] == x;
                        assert(sel[i] == x);
                    } else {
                        assert(sel[sel.len() - 1] == x);
                    }
                }
            }
        } else {
            proof {
                assert forall|x: int| 0 <= x < q + 1 && lsum(sv, ps, out_grp(ps, x), 0, 0, n_l(sv)) > 0 implies #[trigger] sel.contains(x) by {
                    if x == q {
                        assert(lsum(sv, ps, out_grp(ps, x), 0, 0, n_l(sv)) == n as int);
                    }
                }
            }
        }
        q = q + 1;
    }
    proof {
        assert forall|g: int| 0 <= g < 4 implies #[trigger] lsum(sv, ps, g, 2, 0, n_l(sv)) <= i128_max() by {
            assert(acc.abs@[g] as int == lsum(sv, ps, g, 2, 0, n_l(sv)));
        }
    }
    (rows, Ghost(sel))
}

/// Whether some nation is `$1` (tag bit 1) and some nation is `$2` (tag bit 2); without both no row can qualify.
fn both_tags(ntag: &Vec<u8>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: bool)
    requires ntags_ok(ntag@, sv, ps),
    ensures !r ==> (forall|a: int| 0 <= a < n_n(sv) ==> name_tag(sv, ps, a) % 2 == 0)
        || (forall|a: int| 0 <= a < n_n(sv) ==> name_tag(sv, ps, a) < 2),
{
    let mut has1 = false;
    let mut has2 = false;
    let mut a: usize = 0;
    while a < ntag.len()
        invariant
            ntags_ok(ntag@, sv, ps), a <= ntag@.len(),
            !has1 ==> forall|b: int| 0 <= b < a ==> name_tag(sv, ps, b) % 2 == 0,
            !has2 ==> forall|b: int| 0 <= b < a ==> name_tag(sv, ps, b) < 2,
        decreases ntag@.len() - a,
    {
        let t = ntag[a];
        proof { assert(t as int == name_tag(sv, ps, a as int)); }
        if t % 2 == 1 { has1 = true; }
        if t >= 2 { has2 = true; }
        a = a + 1;
    }
    has1 && has2
}

/// No row qualifies when no nation is `$1` or no nation is `$2`.
proof fn lemma_no_match(sv: StoresView, ps: Seq<Literal>)
    requires
        (forall|a: int| 0 <= a < n_n(sv) ==> name_tag(sv, ps, a) % 2 == 0)
        || (forall|a: int| 0 <= a < n_n(sv) ==> name_tag(sv, ps, a) < 2),
    ensures forall|l: int| #[trigger] line_qual(sv, ps, l) == false,
{
    assert forall|k: i64| #[trigger] nat_tag(sv, ps, k) == 0 || (nat_tag(sv, ps, k) == name_tag(sv, ps, key_row(nk(sv), k))
        && 0 <= key_row(nk(sv), k) < n_n(sv)) by {
        if has_key(nk(sv), k) {
            lemma_key_row(nk(sv), k);
        }
    }
    assert forall|l: int| #[trigger] line_qual(sv, ps, l) == false by {
        let st = supp_tag(sv, ps, l_supp(sv, l));
        let ct = cust_tag(sv, ps, l_cust(sv, l));
        assert(st == nat_tag(sv, ps, sn(sv)[l_supp(sv, l)]));
        assert(ct == nat_tag(sv, ps, cn(sv)[l_cust(sv, l)]));
        assert(!tags_match(st, ct));
    }
}

/// The totals when no row qualifies: every group empty.
fn empty_totals(Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (t: Totals)
    requires forall|l: int| #[trigger] line_qual(sv, ps, l) == false,
    ensures totals_ok(t, sv, ps),
{
    let acc = acc_zero();
    proof {
        lemma_acc_empty(acc, sv, ps, 0);
        assert forall|g: int| 0 <= g < 4 implies {
            &&& #[trigger] acc.cnt@[g] as int == lsum(sv, ps, g, 0, 0, n_l(sv))
            &&& acc.sum@[g] as int == lsum(sv, ps, g, 1, 0, n_l(sv))
            &&& acc.abs@[g] as int == lsum(sv, ps, g, 2, 0, n_l(sv))
        } by {
            assert(acc.cnt@[g] as int == lsum(sv, ps, g, 0, 0, 0));
            lemma_no_qual(sv, ps, g, 0, 0, n_l(sv));
            lemma_no_qual(sv, ps, g, 1, 0, n_l(sv));
            lemma_no_qual(sv, ps, g, 2, 0, n_l(sv));
        }
    }
    Totals::Sums(acc)
}

/// The totals through the key -> tag maps and the parallel scan (`None` when a map build falls short).
fn fast_totals(c: &ScanCols, nation: &NationCols, ntag: &Vec<u8>, skey: &'static [i64], snat: &'static [i64],
    ckey: &'static [i64], cnat: &'static [i64], workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Option<Totals>, WorkerFailure>)
    requires
        line_cols_ok(*c, sv), nation_cols_ok(*nation, sv), ntags_ok(ntag@, sv, ps), 1 <= workers <= MAX_WORKERS,
        skey@ == sk(sv), snat@ == sn(sv), ckey@ == ck(sv), cnat@ == cn(sv), keys_unique(sk(sv)), keys_unique(ck(sv)),
    ensures r matches Ok(Some(t)) ==> totals_ok(t, sv, ps),
{
    let (nn, ns, nc, no) = (nation.nn, c.ns, c.nc, c.no);
    // no nation named `$1`, or none named `$2`: nothing qualifies, nothing to scan
    if !both_tags(ntag, Ghost(sv), Ghost(ps)) {
        proof { lemma_no_match(sv, ps); }
        return Ok(Some(empty_totals(Ghost(sv), Ghost(ps))));
    }
    if nn >= usize::MAX / 2 || ns >= usize::MAX / 2 || nc >= usize::MAX / 2 || no >= usize::MAX / 2 {
        return Ok(None);
    }
    // nations
    let nwords = nation_words(ntag, nn, Ghost(sv), Ghost(ps));
    let nbase: i64 = if nn > 0 { nation.nkey[0] } else { 0 };
    let (npos, nmin, nmax) = key_stats(nation.nkey, 0, nn, nbase);
    proof {
        assert forall|k: i64| #[trigger] ng(sv, ps)(k) == ktag(nk(sv), nwords@, k) by {
            lemma_key_row(nk(sv), k);
        }
        assert(keys_within(nk(sv), nmin, nmax));
    }
    let nmap = match table_map(nation.nkey, nwords, nn, npos, nbase, nmin, nmax, 1, dispatch, Ghost(ng(sv, ps))) {
        Ok(Some(m)) => Arc::new(m),
        Ok(None) => { return Ok(None); },
        Err(e) => { return Err(e); },
    };
    // suppliers and customers: their nations' tags
    let sbase: i64 = if ns > 0 { skey[0] } else { 0 };
    let scols = FkCols { keys: skey, fks: snat, n: ns, base: sbase };
    let (sw, spos, smin, smax, _scnt) = match fk_tag_pass(scols, nmap.clone(), workers, dispatch, Ghost(ng(sv, ps))) {
        Ok(x) => x,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|k: i64| #[trigger] sg(sv, ps)(k) == ktag(sk(sv), sw@, k) by {
            lemma_key_row(sk(sv), k);
        }
    }
    let smap = match table_map(skey, sw, ns, spos, sbase, smin, smax, workers, dispatch, Ghost(sg(sv, ps))) {
        Ok(Some(m)) => Arc::new(m),
        Ok(None) => { return Ok(None); },
        Err(e) => { return Err(e); },
    };
    let cbase: i64 = if nc > 0 { ckey[0] } else { 0 };
    let ccols = FkCols { keys: ckey, fks: cnat, n: nc, base: cbase };
    let (cw, cpos, cmin, cmax, _ccnt) = match fk_tag_pass(ccols, nmap.clone(), workers, dispatch, Ghost(ng(sv, ps))) {
        Ok(x) => x,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|k: i64| #[trigger] cg(sv, ps)(k) == ktag(ck(sv), cw@, k) by {
            lemma_key_row(ck(sv), k);
        }
    }
    let cmap = match table_map(ckey, cw, nc, cpos, cbase, cmin, cmax, workers, dispatch, Ghost(cg(sv, ps))) {
        Ok(Some(m)) => Arc::new(m),
        Ok(None) => { return Ok(None); },
        Err(e) => { return Err(e); },
    };
    // the scan: searching the order keys through their index when they ascend, else through the orders' map
    let oix = match oix_build(c.okey, no, workers, dispatch) {
        Ok(x) => Arc::new(x),
        Err(e) => { return Err(e); },
    };
    let obase: i64 = if no > 0 { c.okey[0] } else { 0 };
    let ocols = FkCols { keys: c.okey, fks: c.ocust, n: no, base: obase };
    if oix.ok {
        // many candidates whose orders come in no order: the orders' row tags (2 bits per order) replace the reads of
        // each found order's customer key and its customer's tag
        let (est, clustered) = est_cands(c, &*smap, Ghost(sv), Ghost(ps));
        let userow = !clustered && est >= no / 8;
        let mut orow: Vec<u64> = Vec::new();
        if userow {
            match fk_tag_pass(ocols, cmap.clone(), workers, dispatch, Ghost(cg(sv, ps))) {
                Ok(x) => { orow = x.0; },
                Err(e) => { return Err(e); },
            }
        }
        let none = Arc::new(tm_empty(Ghost(|k: i64| 0int)));
        proof {
            if userow {
                assert forall|j: int| 0 <= j < n_o(sv) implies #[trigger] rtag(orow@, j) == ctag_k(sv, ps, oc(sv)[j]) by {
                    assert(rtag(orow@, j) == cg(sv, ps)(ocols.fks@[j]));
                }
            }
        }
        match scan_pass(*c, smap.clone(), cmap.clone(), none, oix, Arc::new(orow), userow, true, workers, dispatch, Ghost(sv), Ghost(ps)) {
            Ok(Some(t)) => { return Ok(Some(t)); },
            Ok(None) => {},
            Err(e) => { return Err(e); },
        }
    }
    let (ow, opos, omin, omax, _ocnt) = match fk_tag_pass(ocols, cmap.clone(), workers, dispatch, Ghost(cg(sv, ps))) {
        Ok(x) => x,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|k: i64| #[trigger] og(sv, ps)(k) == ktag(ok(sv), ow@, k) by {
            lemma_key_row(ok(sv), k);
        }
    }
    let omap = match table_map(c.okey, ow, no, opos, obase, omin, omax, workers, dispatch, Ghost(og(sv, ps))) {
        Ok(Some(m)) => Arc::new(m),
        Ok(None) => { return Ok(None); },
        Err(e) => { return Err(e); },
    };
    scan_pass(*c, smap, cmap, omap, Arc::new(oix_none(no)), Arc::new(Vec::new()), false, false, workers, dispatch, Ghost(sv), Ghost(ps))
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
        lemma_parts_shape(sv, db0);
        lemma_keys_unique(sv, db0);
        assert forall|l: int| 0 <= l < n_l(sv) implies num15(#[trigger] lpr(sv)[l]) && num15(ldc(sv)[l]) by {
            lemma_lineitem_row(sv, db0, l);
        }
    }
    let p1: &'static [u8] = params.p0;
    let p2: &'static [u8] = params.p1;
    assert(p1@ == p1_of(ps) && p2@ == p2_of(ps));
    // the columns (whole parts; the scans touch only what they need)
    let nl = stores.flat_lineitem.part_len(li::L_ORDERKEY);
    let lokey = stores.flat_lineitem.extent_i64(li::L_ORDERKEY, 0, nl);
    let lsupp = stores.flat_lineitem.extent_i64(li::L_SUPPKEY, 0, nl);
    let lship = stores.flat_lineitem.extent_i32(li::L_SHIPDATE, 0, nl);
    let lprice = stores.flat_lineitem.extent_i128(li::L_EXTENDEDPRICE, 0, nl);
    let ldisc = stores.flat_lineitem.extent_i128(li::L_DISCOUNT, 0, nl);
    let no = stores.flat_orders.part_len(oi::O_ORDERKEY);
    let okey = stores.flat_orders.extent_i64(oi::O_ORDERKEY, 0, no);
    let ocust = stores.flat_orders.extent_i64(oi::O_CUSTKEY, 0, no);
    let nc = stores.flat_customer.part_len(ci::C_CUSTKEY);
    let ckey = stores.flat_customer.extent_i64(ci::C_CUSTKEY, 0, nc);
    let cnat = stores.flat_customer.extent_i64(ci::C_NATIONKEY, 0, nc);
    let ns = stores.flat_supplier.part_len(si::S_SUPPKEY);
    let skey = stores.flat_supplier.extent_i64(si::S_SUPPKEY, 0, ns);
    let snat = stores.flat_supplier.extent_i64(si::S_NATIONKEY, 0, ns);
    let nn = stores.flat_nation.part_len(ni::N_NATIONKEY);
    let nkey = stores.flat_nation.extent_i64(ni::N_NATIONKEY, 0, nn);
    let noffs_len = stores.flat_nation.part_len(ni::N_NAME_OFFSETS);
    let noffs = stores.flat_nation.extent_i64(ni::N_NAME_OFFSETS, 0, noffs_len);
    let nbytes_len = stores.flat_nation.part_len(ni::N_NAME_BYTES);
    let nbytes = stores.flat_nation.extent_u8(ni::N_NAME_BYTES, 0, nbytes_len);
    proof {
        assert(stores@ == sv);
        assert(lokey@ =~= lok(sv) && lsupp@ =~= lsk(sv) && lship@ =~= lsd(sv) && lprice@ =~= lpr(sv) && ldisc@ =~= ldc(sv));
        assert(okey@ =~= ok(sv) && ocust@ =~= oc(sv));
        assert(ckey@ =~= ck(sv) && cnat@ =~= cn(sv) && skey@ =~= sk(sv) && snat@ =~= sn(sv));
        assert(nkey@ =~= nk(sv) && noffs@ =~= nname_col(sv).offsets && nbytes@ =~= nname_col(sv).bytes);
    }
    // 1. the nations' map
    let nation = NationCols { nkey, offs: noffs, bytes: nbytes, nn };
    let ntag_v = nation_tags(&nation, p1, p2, Ghost(sv), Ghost(ps));
    let c = ScanCols { lship, lsupp, lokey, lprice, ldisc, okey, ocust, nl, no, ns, nc };
    assert(line_cols_ok(c, sv));
    let totals = match fast_totals(&c, &nation, &ntag_v, skey, snat, ckey, cnat, workers, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(Some(t)) => t,
        Ok(None) => {
            let gc = GenCols { cols: c, skey, snat, ckey, cnat };
            general_pass(&gc, &nation, &ntag_v, Ghost(sv), Ghost(ps))
        },
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    // 4. the answer
    match totals {
        Totals::Over(g) => {
            proof {
                assert forall|db: Database| #[trigger] bound_db(sv, db) implies outcome_ok(db, query_spec_at(ps), Ok::<Answer, QueryError>(Answer::Capacity)) by {
                    capacity::lemma_capacity(sv, db, ps, g as int);
                }
            }
            Ok(Answer::Capacity)
        },
        Totals::Sums(acc) => {
            let (rows, sel) = output_rows(&acc, p1, p2, Ghost(sv), Ghost(ps));
            proof {
                assert forall|db: Database| #[trigger] bound_db(sv, db) implies outcome_ok(db, query_spec_at(ps), Ok::<Answer, QueryError>(Answer::Rows(rows))) by {
                    lemma_answer(sv, db, ps, sel@);
                }
            }
            Ok(Answer::Rows(rows))
        },
    }
}

} // verus!
