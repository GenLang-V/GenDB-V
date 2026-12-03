//! The head path: the answer from the partsupp hits held in lanes (`pipeline::HitVecs`, one per scan range) without
//! merging them. The ORDER BY's first key is the supplier's account balance (descending), so the first 100 candidates
//! are among the candidates whose balance is at least a threshold `tau` whenever there are 100 of them:
//! 1. `tau` from a sample of the hits' balances (any value is correct);
//! 2. in parallel (`HeadTask`): the hits with balance at least `tau` (the head);
//! 3. in parallel (`MinTask`): for each part key of the head, the least supply cost among all hits with that key;
//! 4. the head's candidates (cost equal to that least cost), the first 100 of them in ORDER BY order (`top_k`), and
//!    their output rows.
//! When the head has fewer than 100 candidates (and `tau` excludes some hits) or is too large, the caller takes the
//! general path. Every candidate below `tau` follows every head candidate in the ORDER BY, so the first 100 head
//! candidates are an allowed `LIMIT 100` output of all candidates (`lemma_head_answer`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::order::*;
use crate::exec::value::*;
use crate::link::query::{view_rows, text_at};
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::bridge::order::{all_keys_ok, keys_ok as row_keys_ok};
use crate::agent::model::*;
use crate::agent::sem_ast::order_keys;
use crate::agent::sem_outer::*;
use crate::agent::sem_plan::*;
use crate::agent::columns::*;
use crate::agent::scan_part::text_row;
use crate::agent::pipeline::{HitVecs, hv_wf, hv_seqs, row_from, row_in, add_sat};
use crate::agent::scan_partsupp::HitSeqs;
use crate::agent::common::rounds::run_rounds;
use crate::agent::common::key_index::KeyIndex;
use crate::agent::answer::{answer_ok, cand_out, lemma_out_row, build_row};
use crate::agent::topk::*;
use crate::agent::head_tasks::*;
use crate::agent::common::key_index::KeyMap as KMap;
use crate::agent::common::find_rows::{find_rows, occurs, occurs_at};
use crate::stores::flat_supplier::interface as si;
use crate::stores::flat_nation::interface as ni;

verus! {

/// Hit row `c` with supplier row `b` and its values.
pub open spec fn entry_ok(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, c: usize, b: usize, pk: i64, cost: i128, acct: i128) -> bool {
    &&& c < ps_n(sv) && hit(sv, v, pat, rp, c as int)
    &&& b < supp_n(sv) && s_keys(sv)[b as int] == ps_skeys(sv)[c as int]
    &&& pk == ps_pkeys(sv)[c as int] && cost == ps_costs(sv)[c as int] && acct == s_accts(sv)[b as int]
}

/// Entry `i` of lane `l` is a hit with its values.
pub open spec fn lane_entry(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, l: HitVecs, i: int) -> bool {
    entry_ok(sv, v, pat, rp, l.c@[i], l.b@[i], l.pk@[i], l.cost@[i], l.acct@[i])
}

/// The lanes hold, in increasing row order within and across lanes, exactly the hits with their values.
pub open spec fn lanes_ok(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, ls: Seq<HitVecs>) -> bool {
    &&& forall|j: int| 0 <= j < ls.len() ==> hv_wf(#[trigger] ls[j]) && lane_inc(ls[j])
    &&& forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].c@.len() ==> #[trigger] lane_entry(sv, v, pat, rp, ls[j], i)
    &&& forall|j1: int, j2: int, i1: int, i2: int| 0 <= j1 < j2 < ls.len() && 0 <= i1 < ls[j1].c@.len() && 0 <= i2 < ls[j2].c@.len()
        ==> #[trigger] ls[j1].c@[i1] < #[trigger] ls[j2].c@[i2]
    &&& forall|c: int| 0 <= c < ps_n(sv) && #[trigger] hit(sv, v, pat, rp, c) ==> row_from(ls, ls.len() as int, c)
}

/// The account balance of candidate `c` (of its kept row's supplier).
pub open spec fn cacct(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, c: int) -> int {
    s_accts(sv)[cand_tuple(sv, v, pat, rp, c).1] as int
}

/// Candidate `x` of the lists: partsupp row `cs[x]` is a candidate, `bb[x]` its supplier row, `pk[x]` its part key
/// and `acct[x]` the supplier's balance.
pub open spec fn ent_ok(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, cs: Seq<int>, acct: Seq<i128>, pk: Seq<i64>, bb: Seq<usize>, x: int) -> bool {
    &&& 0 <= cs[x] < ps_n(sv) && cand(sv, v, pat, rp, cs[x])
    &&& bb[x] < supp_n(sv) && s_keys(sv)[bb[x] as int] == ps_skeys(sv)[cs[x]]
    &&& pk[x] == ps_pkeys(sv)[cs[x]] && acct[x] == s_accts(sv)[bb[x] as int]
}

pub open spec fn ents_ok(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, cs: Seq<int>, acct: Seq<i128>, pk: Seq<i64>, bb: Seq<usize>) -> bool {
    &&& acct.len() == cs.len() && pk.len() == cs.len() && bb.len() == cs.len()
    &&& forall|x: int| 0 <= x < cs.len() ==> #[trigger] ent_ok(sv, v, pat, rp, cs, acct, pk, bb, x)
}

/// The kept row of listed candidate `x`.
pub proof fn lemma_ent_tuple(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, cs: Seq<int>, acct: Seq<i128>, pk: Seq<i64>, bb: Seq<usize>, x: int)
    requires stores_wf(sv), keys_ok(sv), ents_ok(sv, v, pat, rp, cs, acct, pk, bb), 0 <= x < cs.len(),
    ensures ({
        let t = cand_tuple(sv, v, pat, rp, cs[x]);
        &&& in5(sv, t.0, bb[x] as int, cs[x], t.2, t.3)
        &&& t.1 == bb[x] as int
        &&& p_keys(sv)[t.0] == pk[x]
        &&& p_sizes(sv)[t.0] == v
        &&& n_keys(sv)[t.2] == s_nks(sv)[bb[x] as int]
        &&& cacct(sv, v, pat, rp, cs[x]) == acct[x] as int
        &&& cand_out(sv, v, pat, rp, cs)[x] == out_row(row5(sv, t.0, bb[x] as int, cs[x], t.2, t.3))
    }),
{
    assert(ent_ok(sv, v, pat, rp, cs, acct, pk, bb, x));
    let c = cs[x];
    lemma_cand_row(sv, v, pat, rp, c);
    let t = cand_tuple(sv, v, pat, rp, c);
    lemma_keep_row5(sv, v, pat, rp, t.0, t.1, c, t.2, t.3);
    assert(s_keys(sv)[t.1] == s_keys(sv)[bb[x] as int]);
    assert(t.1 == bb[x] as int);
}

/// The answer rows of the listed candidates `top` (indices into the lists).
pub fn emit_rows(c: &Cols, Ghost(sv): Ghost<StoresView>, acct: &Vec<i128>, pk: &Vec<i64>, bb: &Vec<usize>, Ghost(cs): Ghost<Seq<int>>,
    Ghost(v): Ghost<int>, vx: i64, Ghost(pat): Ghost<Seq<u8>>, Ghost(rp): Ghost<Seq<u8>>, top: &Vec<usize>, nmap: &KMap,
    workers: usize, dispatch: &mut Dispatch) -> (r: Result<Vec<Vec<EVal>>, WorkerFailure>)
    requires
        vx as int == v,
        cols_ok(*c, sv), stores_wf(sv), keys_ok(sv),
        ents_ok(sv, v, pat, rp, cs, acct@, pk@, bb@),
        nmap.wf(n_keys(sv)),
        forall|y: int| 0 <= y < top@.len() ==> (#[trigger] top@[y]) < cs.len(),
        1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(rows) ==> view_rows(rows@) == rows_of(cand_out(sv, v, pat, rp, cs), top@),
{
    let ghost rows_g = cand_out(sv, v, pat, rp, cs);
    let mut want: Vec<i64> = Vec::with_capacity(top.len());
    let mut y: usize = 0;
    while y < top.len()
        invariant
            cols_ok(*c, sv), stores_wf(sv), keys_ok(sv),
            ents_ok(sv, v, pat, rp, cs, acct@, pk@, bb@),
            forall|y: int| 0 <= y < top@.len() ==> (#[trigger] top@[y]) < cs.len(),
            y <= top@.len(), want@.len() == y,
            vx as int == v,
            forall|z: int| 0 <= z < y ==> #[trigger] want@[z] == pk@[top@[z] as int],
            forall|z: int| 0 <= z < y ==> occurs_at(c.p_keys@, c.p_sizes@, vx, #[trigger] want@[z]),
        decreases top@.len() - y,
    {
        let qq = top[y];
        proof {
            lemma_ent_tuple(sv, v, pat, rp, cs, acct@, pk@, bb@, qq as int);
            let t = cand_tuple(sv, v, pat, rp, cs[qq as int]);
            assert(c.p_keys@[t.0] == pk@[qq as int]);
            assert(c.p_sizes@[t.0] == vx);
        }
        want.push(pk[qq]);
        y = y + 1;
    }
    let prow = match find_rows(c.p_keys, c.p_sizes, vx, c.np, want, workers, dispatch) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    let mut out: Vec<Vec<EVal>> = Vec::new();
    let mut x: usize = 0;
    while x < top.len()
        invariant
            cols_ok(*c, sv), stores_wf(sv), keys_ok(sv),
            ents_ok(sv, v, pat, rp, cs, acct@, pk@, bb@),
            rows_g == cand_out(sv, v, pat, rp, cs),
            forall|y: int| 0 <= y < top@.len() ==> (#[trigger] top@[y]) < cs.len(),
            nmap.wf(n_keys(sv)),
            prow@.len() == top@.len(),
            forall|z: int| 0 <= z < top@.len() ==> #[trigger] prow@[z] < c.np && c.p_keys@[prow@[z] as int] == pk@[top@[z] as int],
            x <= top@.len(),
            view_rows(out@) == rows_of(rows_g, top@).subrange(0, x as int),
        decreases top@.len() - x,
    {
        let qq = top[x];
        let b = bb[qq];
        let k = pk[qq];
        let ghost cx = cs[qq as int];
        let ghost t = cand_tuple(sv, v, pat, rp, cx);
        proof {
            lemma_ent_tuple(sv, v, pat, rp, cs, acct@, pk@, bb@, qq as int);
            assert(ent_ok(sv, v, pat, rp, cs, acct@, pk@, bb@, qq as int));
        }
        let row = build_row(c, Ghost(sv), acct[qq], b, k, prow[x], nmap, Ghost(t.0), Ghost(cx), Ghost(t.2), Ghost(t.3));
        let ghost out0 = out@;
        out.push(row);
        proof {
            let rq = rows_g[qq as int];
            crate::link::outcome::lemma_view_rows_push(out0, row);
            assert(rows_of(rows_g, top@).subrange(0, x + 1) =~= rows_of(rows_g, top@).subrange(0, x as int).push(rq));
        }
        x = x + 1;
    }
    proof {
        let t = rows_of(rows_g, top@);
        assert(t.subrange(0, x as int) =~= t);
    }
    Ok(out)
}

/// The candidates below row `n` whose balance is below `tau`, in increasing order.
pub open spec fn low_cands(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, tau: int, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if cand(sv, v, pat, rp, n - 1) && cacct(sv, v, pat, rp, n - 1) < tau {
        low_cands(sv, v, pat, rp, tau, n - 1).push(n - 1)
    } else {
        low_cands(sv, v, pat, rp, tau, n - 1)
    }
}

proof fn lemma_low_cands(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, tau: int, n: int)
    requires n >= 0,
    ensures
        forall|i: int| 0 <= i < low_cands(sv, v, pat, rp, tau, n).len() ==> {
            let c = #[trigger] low_cands(sv, v, pat, rp, tau, n)[i];
            0 <= c < n && cand(sv, v, pat, rp, c) && cacct(sv, v, pat, rp, c) < tau
        },
        forall|i: int, j: int| 0 <= i < j < low_cands(sv, v, pat, rp, tau, n).len()
            ==> low_cands(sv, v, pat, rp, tau, n)[i] < low_cands(sv, v, pat, rp, tau, n)[j],
        forall|c: int| 0 <= c < n && cand(sv, v, pat, rp, c) && cacct(sv, v, pat, rp, c) < tau
            ==> #[trigger] low_cands(sv, v, pat, rp, tau, n).contains(c),
    decreases n,
{
    if n > 0 {
        lemma_low_cands(sv, v, pat, rp, tau, n - 1);
        let p = low_cands(sv, v, pat, rp, tau, n - 1);
        let s = low_cands(sv, v, pat, rp, tau, n);
        if cand(sv, v, pat, rp, n - 1) && cacct(sv, v, pat, rp, n - 1) < tau {
            assert(s == p.push(n - 1));
            assert forall|c: int| 0 <= c < n && cand(sv, v, pat, rp, c) && cacct(sv, v, pat, rp, c) < tau implies #[trigger] s.contains(c) by {
                if c < n - 1 {
                    assert(p.contains(c));
                    let i = choose|i: int| 0 <= i < p.len() && p[i] == c;
                    assert(s[i] == c);
                } else {
                    assert(s[p.len() as int] == c);
                }
            }
        } else {
            assert(s == p);
        }
    }
}

/// Every candidate's balance is at least `i128::MIN`.
proof fn lemma_low_none(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, n: int)
    requires n >= 0,
    ensures low_cands(sv, v, pat, rp, i128::MIN as int, n).len() == 0,
    decreases n,
{
    if n > 0 {
        lemma_low_none(sv, v, pat, rp, n - 1);
    }
}

/// The keys of the output row of candidate `c` in terms of its kept row (balance `cacct`).
proof fn lemma_cand_keys(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, c: int)
    requires stores_wf(sv), keys_ok(sv), 0 <= c < ps_n(sv), cand(sv, v, pat, rp, c),
    ensures exists|s: Seq<u8>, n: Seq<u8>, k: int| #[trigger] row_keys(out_row(cand_row(sv, v, pat, rp, c)), cacct(sv, v, pat, rp, c), s, n, k),
{
    lemma_cand_row(sv, v, pat, rp, c);
    let t = cand_tuple(sv, v, pat, rp, c);
    lemma_out_row(sv, t.0, t.1, c, t.2, t.3);
    let s = text_at(si::text_view(sv.flat_supplier, si::S_NAME_OFFSETS as int, si::S_NAME_BYTES as int), t.1);
    let n = text_at(ni::text_view(sv.flat_nation, ni::N_NAME_OFFSETS as int, ni::N_NAME_BYTES as int), t.2);
    assert(row_keys(out_row(cand_row(sv, v, pat, rp, c)), cacct(sv, v, pat, rp, c), s, n, p_keys(sv)[t.0] as int));
}

/// Row `r` has ORDER BY keys with a balance at least `tau`.
pub open spec fn hi_row(r: Row, tau: int) -> bool {
    exists|s: Seq<u8>, nn: Seq<u8>, k: int, a: int| a >= tau && #[trigger] row_keys(r, a, s, nn, k)
}

/// Row `r` has ORDER BY keys with a balance below `tau`.
pub open spec fn lo_row(r: Row, tau: int) -> bool {
    exists|s: Seq<u8>, nn: Seq<u8>, k: int, a: int| a < tau && #[trigger] row_keys(r, a, s, nn, k)
}

/// The first 100 of the head's candidates (balance at least `tau`) are an allowed output of all candidates when
/// the head has 100 candidates or `tau` excludes nothing.
pub proof fn lemma_head_answer(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, nc: NameCols, tau: i128,
    hcs: Seq<int>, acct: Seq<i128>, pk: Seq<i64>, bb: Seq<usize>, top: Seq<usize>, rest: Seq<Row>)
    requires
        stores_wf(sv), keys_ok(sv),
        ents_ok(sv, v, pat, rp, hcs, acct, pk, bb),
        forall|x: int, y: int| 0 <= x < y < hcs.len() ==> hcs[x] < hcs[y],
        forall|x: int| 0 <= x < hcs.len() ==> acct[x] >= tau,
        forall|c: int| 0 <= c < ps_n(sv) && cand(sv, v, pat, rp, c) && cacct(sv, v, pat, rp, c) >= tau ==> #[trigger] hcs.contains(c),
        cand_keys_ok(nc, acct, pk, bb, cand_out(sv, v, pat, rp, hcs)),
        topk_inv(cand_out(sv, v, pat, rp, hcs), top, rest, hcs.len() as int, 100),
        hcs.len() >= 100 || tau == i128::MIN,
    ensures answer_ok(sv, v, pat, rp, rows_of(cand_out(sv, v, pat, rp, hcs), top)),
{
    let rows_h = cand_out(sv, v, pat, rp, hcs);
    let n = ps_n(sv) as int;
    let ecs = low_cands(sv, v, pat, rp, tau as int, n);
    lemma_low_cands(sv, v, pat, rp, tau as int, n);
    if tau == i128::MIN { lemma_low_none(sv, v, pat, rp, n); }
    let cs = hcs + ecs;
    let e = cand_out(sv, v, pat, rp, ecs);
    let rows_all = cand_out(sv, v, pat, rp, cs);
    assert(rows_all =~= rows_h + e);
    // The candidates, each once.
    assert forall|x: int| 0 <= x < hcs.len() implies cacct(sv, v, pat, rp, #[trigger] hcs[x]) >= tau by {
        lemma_ent_tuple(sv, v, pat, rp, hcs, acct, pk, bb, x);
    }
    assert(lists_cands_any(sv, v, pat, rp, cs)) by {
        assert forall|i: int| 0 <= i < cs.len() implies 0 <= #[trigger] cs[i] < ps_n(sv) && cand(sv, v, pat, rp, cs[i]) by {
            if i < hcs.len() { assert(ent_ok(sv, v, pat, rp, hcs, acct, pk, bb, i)); } else { assert(cs[i] == ecs[i - hcs.len()]); }
        }
        assert forall|i: int, j: int| 0 <= i < cs.len() && 0 <= j < cs.len() && i != j implies cs[i] != cs[j] by {
            let m = hcs.len() as int;
            if i < m && j < m {
                if i < j { assert(hcs[i] < hcs[j]); } else { assert(hcs[j] < hcs[i]); }
            } else if i >= m && j >= m {
                if i < j { assert(ecs[i - m] < ecs[j - m]); } else { assert(ecs[j - m] < ecs[i - m]); }
            } else if i < m {
                assert(cacct(sv, v, pat, rp, hcs[i]) >= tau);
                assert(cacct(sv, v, pat, rp, ecs[j - m]) < tau);
            } else {
                assert(cacct(sv, v, pat, rp, hcs[j]) >= tau);
                assert(cacct(sv, v, pat, rp, ecs[i - m]) < tau);
            }
        }
        assert forall|c: int| 0 <= c < ps_n(sv) && #[trigger] cand(sv, v, pat, rp, c) implies exists|i: int| 0 <= i < cs.len() && cs[i] == c by {
            if cacct(sv, v, pat, rp, c) >= tau {
                assert(hcs.contains(c));
                let i = choose|i: int| 0 <= i < hcs.len() && hcs[i] == c;
                assert(cs[i] == c);
            } else {
                assert(ecs.contains(c));
                let i = choose|i: int| 0 <= i < ecs.len() && ecs[i] == c;
                assert(cs[hcs.len() + i] == c);
            }
        }
    }
    // The kept rows and their keys.
    let t = rows_of(rows_h, top);
    lemma_rows_keys_ok(nc, acct, pk, bb, rows_h);
    lemma_kept_keys_ok(rows_h, top, rows_h.len() as int);
    assert(rows_h.subrange(0, rows_h.len() as int) =~= rows_h);
    assert forall|x: int| 0 <= x < t.len() implies #[trigger] hi_row(t[x], tau as int) by {
        let q = top[x] as int;
        assert(t[x] == rows_h[q]);
        assert(nc.keys_of(rows_h[q], acct[q] as int, bb[q] as int, pk[q] as int));
        let d = choose|d: int| 0 <= d < nc.nn && #[trigger] nc.nat_keys@[d] == nc.supp_nk@[bb[q] as int]
            && row_keys(rows_h[q], acct[q] as int, text_row(nc.soff@, nc.sbytes@, bb[q] as int), text_row(nc.noff@, nc.nbytes@, d), pk[q] as int);
        assert(row_keys(t[x], acct[q] as int, text_row(nc.soff@, nc.sbytes@, bb[q] as int), text_row(nc.noff@, nc.nbytes@, d), pk[q] as int));
    }
    assert forall|y: int| 0 <= y < e.len() implies #[trigger] lo_row(e[y], tau as int) by {
        let c = ecs[y];
        lemma_cand_keys(sv, v, pat, rp, c);
        let (s, nn, k) = choose|s: Seq<u8>, nn: Seq<u8>, k: int| #[trigger] row_keys(out_row(cand_row(sv, v, pat, rp, c)), cacct(sv, v, pat, rp, c), s, nn, k);
        assert(e[y] == out_row(cand_row(sv, v, pat, rp, c)));
        assert(row_keys(e[y], cacct(sv, v, pat, rp, c), s, nn, k));
    }
    let rest2 = rest + e;
    assert forall|i: int| 0 <= i < rest2.len() implies row_keys_ok(order_keys(), order_fams(), #[trigger] rest2[i]) by {
        if i < rest.len() {
            assert(rest2[i] == rest[i]);
        } else {
            assert(rest2[i] == e[i - rest.len()]);
            assert(lo_row(e[i - rest.len()], tau as int));
            let (s, nn, k, a) = choose|s: Seq<u8>, nn: Seq<u8>, k: int, a: int| a < tau && #[trigger] row_keys(e[i - rest.len()], a, s, nn, k);
            lemma_keys_cmp_rows(rest2[i], rest2[i], a, s, nn, k, a, s, nn, k);
        }
    }
    assert forall|x: int, y: int| 0 <= x < t.len() && 0 <= y < rest2.len() implies keys_cmp(order_keys(), #[trigger] t[x], #[trigger] rest2[y]) <= 0 by {
        if y < rest.len() {
            assert(rest2[y] == rest[y]);
            assert(t[x] == rows_h[top[x] as int]);
        } else {
            assert(rest2[y] == e[y - rest.len()]);
            assert(hi_row(t[x], tau as int));
            assert(lo_row(e[y - rest.len()], tau as int));
            let (s1, n1, k1, a1) = choose|s: Seq<u8>, nn: Seq<u8>, k: int, a: int| a >= tau && #[trigger] row_keys(t[x], a, s, nn, k);
            let (s2, n2, k2, a2) = choose|s: Seq<u8>, nn: Seq<u8>, k: int, a: int| a < tau && #[trigger] row_keys(e[y - rest.len()], a, s, nn, k);
            lemma_keys_cmp_rows(t[x], rest2[y], a1, s1, n1, k1, a2, s2, n2, k2);
        }
    }
    // As bags: the kept rows and the remainder are all candidates' rows.
    vstd::seq_lib::lemma_multiset_commutative(t, rest2);
    vstd::seq_lib::lemma_multiset_commutative(t, rest);
    vstd::seq_lib::lemma_multiset_commutative(rest, e);
    vstd::seq_lib::lemma_multiset_commutative(rows_h, e);
    assert((t + rest2).to_multiset() == rows_all.to_multiset()) by {
        assert((t + rest).to_multiset() == rows_h.to_multiset());
        assert(t.to_multiset().add(rest.to_multiset().add(e.to_multiset())) =~= t.to_multiset().add(rest.to_multiset()).add(e.to_multiset()));
    }
    assert(t.len() == if rows_all.len() < 100 { rows_all.len() } else { 100 });
    lemma_topk_perm(rows_all, t, rest2, 100);
    let p = t + sort_rows(order_keys(), rest2);
    assert(lists_cands_any(sv, v, pat, rp, cs) && sorted_by(order_keys(), p));
}

/// The fields of `h` as sequences.
pub open spec fn hv_seqs_of(h: HitVecs) -> HitSeqs {
    HitSeqs { c: h.c@, b: h.b@, pk: h.pk@, cost: h.cost@, acct: h.acct@ }
}

/// Head entry `o` of `hs`: a hit with its values and a balance at least `tau`.
pub open spec fn head_entry(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, hs: HitSeqs, tau: i128, o: int) -> bool {
    entry_ok(sv, v, pat, rp, hs.c[o], hs.b[o], hs.pk[o], hs.cost[o], hs.acct[o]) && hs.acct[o] >= tau
}

/// `hs` lists, in increasing row order, exactly the entries of the first `j` lanes with balance at least `tau`.
pub open spec fn head_upto(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, ls: Seq<HitVecs>, hs: HitSeqs, tau: i128, j: int) -> bool {
    &&& hs.wf()
    &&& forall|o: int| 0 <= o < hs.c.len() ==> #[trigger] head_entry(sv, v, pat, rp, hs, tau, o)
    &&& forall|o1: int, o2: int| 0 <= o1 < o2 < hs.c.len() ==> hs.c[o1] < hs.c[o2]
    &&& forall|o: int| 0 <= o < hs.c.len() ==> #[trigger] row_from(ls, j, hs.c[o] as int)
    &&& forall|j1: int, i1: int| 0 <= j1 < j && 0 <= i1 < ls[j1].c@.len() && ls[j1].acct@[i1] >= tau
        ==> #[trigger] row_in(hs.c, ls[j1].c@[i1])
}

proof fn lemma_head_step(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, ls: Seq<HitVecs>, hs: HitSeqs, tau: i128, j: int, r: HitSeqs)
    requires
        lanes_ok(sv, v, pat, rp, ls),
        head_upto(sv, v, pat, rp, ls, hs, tau, j),
        0 <= j < ls.len(),
        sel_ok(ls[j], tau, r, ls[j].c@.len() as int),
    ensures head_upto(sv, v, pat, rp, ls, hs.concat(r), tau, j + 1),
{
    let l = ls[j];
    let h2 = hs.concat(r);
    let m = hs.c.len() as int;
    assert(hv_wf(l) && lane_inc(l));
    assert forall|o: int| 0 <= o < h2.c.len() implies #[trigger] head_entry(sv, v, pat, rp, h2, tau, o) by {
        if o < m {
            assert(head_entry(sv, v, pat, rp, hs, tau, o));
            assert(h2.c[o] == hs.c[o] && h2.b[o] == hs.b[o] && h2.pk[o] == hs.pk[o] && h2.cost[o] == hs.cost[o] && h2.acct[o] == hs.acct[o]);
        } else {
            assert(picks(l, tau, r, o - m, l.c@.len() as int));
            let i = choose|i: int| 0 <= i < l.c@.len() && #[trigger] l.c@[i] == r.c[o - m] && l.b@[i] == r.b[o - m] && l.pk@[i] == r.pk[o - m]
                && l.cost@[i] == r.cost[o - m] && l.acct@[i] == r.acct[o - m] && l.acct@[i] >= tau;
            assert(lane_entry(sv, v, pat, rp, ls[j], i));
            assert(h2.c[o] == r.c[o - m] && h2.b[o] == r.b[o - m] && h2.pk[o] == r.pk[o - m] && h2.cost[o] == r.cost[o - m] && h2.acct[o] == r.acct[o - m]);
        }
    }
    assert forall|o: int| 0 <= o < h2.c.len() implies #[trigger] row_from(ls, j + 1, h2.c[o] as int) by {
        if o < m {
            assert(row_from(ls, j, hs.c[o] as int));
            let (j1, i1) = choose|j1: int, i1: int| 0 <= j1 < j && 0 <= i1 < ls[j1].c@.len() && #[trigger] ls[j1].c@[i1] as int == hs.c[o] as int;
            assert(h2.c[o] == hs.c[o]);
        } else {
            assert(picks(l, tau, r, o - m, l.c@.len() as int));
            let i = choose|i: int| 0 <= i < l.c@.len() && #[trigger] l.c@[i] == r.c[o - m] && l.b@[i] == r.b[o - m] && l.pk@[i] == r.pk[o - m]
                && l.cost@[i] == r.cost[o - m] && l.acct@[i] == r.acct[o - m] && l.acct@[i] >= tau;
            assert(h2.c[o] == r.c[o - m]);
            assert(ls[j].c@[i] as int == h2.c[o] as int);
        }
    }
    assert forall|o1: int, o2: int| 0 <= o1 < o2 < h2.c.len() implies h2.c[o1] < h2.c[o2] by {
        if o2 < m {
            assert(h2.c[o1] == hs.c[o1] && h2.c[o2] == hs.c[o2]);
        } else if o1 >= m {
            assert(h2.c[o1] == r.c[o1 - m] && h2.c[o2] == r.c[o2 - m]);
        } else {
            assert(row_from(ls, j, hs.c[o1] as int));
            let (j1, i1) = choose|j1: int, i1: int| 0 <= j1 < j && 0 <= i1 < ls[j1].c@.len() && #[trigger] ls[j1].c@[i1] as int == hs.c[o1] as int;
            assert(picks(l, tau, r, o2 - m, l.c@.len() as int));
            let i = choose|i: int| 0 <= i < l.c@.len() && #[trigger] l.c@[i] == r.c[o2 - m] && l.b@[i] == r.b[o2 - m] && l.pk@[i] == r.pk[o2 - m]
                && l.cost@[i] == r.cost[o2 - m] && l.acct@[i] == r.acct[o2 - m] && l.acct@[i] >= tau;
            assert(ls[j1].c@[i1] < ls[j].c@[i]);
            assert(h2.c[o1] == hs.c[o1] && h2.c[o2] == r.c[o2 - m]);
        }
    }
    assert forall|j1: int, i1: int| 0 <= j1 < j + 1 && 0 <= i1 < ls[j1].c@.len() && ls[j1].acct@[i1] >= tau
        implies #[trigger] row_in(h2.c, ls[j1].c@[i1]) by {
        if j1 < j {
            assert(row_in(hs.c, ls[j1].c@[i1]));
            let o = choose|o: int| 0 <= o < hs.c.len() && #[trigger] hs.c[o] == ls[j1].c@[i1];
            assert(h2.c[o] == hs.c[o]);
        } else {
            assert(row_in(r.c, l.c@[i1]));
            let o = choose|o: int| 0 <= o < r.c.len() && #[trigger] r.c[o] == l.c@[i1];
            assert(h2.c[m + o] == r.c[o]);
        }
    }
}

/// Some hit has part key `k` and supply cost `w`.
pub open spec fn cost_src(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, k: i64, w: i128) -> bool {
    exists|c: int| 0 <= c < ps_n(sv) && #[trigger] hit(sv, v, pat, rp, c) && ps_pkeys(sv)[c] == k && ps_costs(sv)[c] == w
}

/// The merged least costs: `m[t]` (when `found[t]`) is a cost of a hit with key `keys[t]`, and at most the cost of
/// every entry of the first `j` lanes whose key is last at `t`.
pub open spec fn mins_upto(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, ls: Seq<HitVecs>, keys: Seq<i64>, m: Seq<i128>, found: Seq<bool>, j: int) -> bool {
    &&& m.len() == keys.len() && found.len() == keys.len()
    &&& forall|t: int| 0 <= t < keys.len() && #[trigger] found[t] ==> cost_src(sv, v, pat, rp, keys[t], m[t])
    &&& forall|j1: int, i1: int, t: int| #![trigger is_last(keys, t, ls[j1].pk@[i1])] 0 <= j1 < j && 0 <= i1 < ls[j1].c@.len() && is_last(keys, t, ls[j1].pk@[i1])
        ==> found[t] && m[t] <= ls[j1].cost@[i1]
}

/// The least costs over all hits.
pub open spec fn mins_all(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, keys: Seq<i64>, m: Seq<i128>, found: Seq<bool>) -> bool {
    &&& m.len() == keys.len() && found.len() == keys.len()
    &&& forall|t: int| 0 <= t < keys.len() && #[trigger] found[t] ==> cost_src(sv, v, pat, rp, keys[t], m[t])
    &&& forall|c: int, t: int| #![trigger is_last(keys, t, ps_pkeys(sv)[c])] 0 <= c < ps_n(sv) && hit(sv, v, pat, rp, c) && is_last(keys, t, ps_pkeys(sv)[c])
        ==> found[t] && m[t] <= ps_costs(sv)[c]
}

proof fn lemma_mins_all(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, ls: Seq<HitVecs>, keys: Seq<i64>, m: Seq<i128>, found: Seq<bool>)
    requires lanes_ok(sv, v, pat, rp, ls), mins_upto(sv, v, pat, rp, ls, keys, m, found, ls.len() as int),
    ensures mins_all(sv, v, pat, rp, keys, m, found),
{
    assert forall|c: int, t: int| #![trigger is_last(keys, t, ps_pkeys(sv)[c])] 0 <= c < ps_n(sv) && hit(sv, v, pat, rp, c) && is_last(keys, t, ps_pkeys(sv)[c])
        implies found[t] && m[t] <= ps_costs(sv)[c] by {
        assert(row_from(ls, ls.len() as int, c));
        let (j1, i1) = choose|j1: int, i1: int| 0 <= j1 < ls.len() && 0 <= i1 < ls[j1].c@.len() && #[trigger] ls[j1].c@[i1] as int == c;
        assert(lane_entry(sv, v, pat, rp, ls[j1], i1));
        assert(is_last(keys, t, ls[j1].pk@[i1]));
    }
}

/// Lane `j`'s pairs merged into the least costs.
fn merge_mins(m: &mut Vec<i128>, found: &mut Vec<bool>, ts: &Vec<usize>, ws: &Vec<i128>, n: usize,
    Ghost(sv): Ghost<StoresView>, Ghost(v): Ghost<int>, Ghost(pat): Ghost<Seq<u8>>, Ghost(rp): Ghost<Seq<u8>>,
    Ghost(ls): Ghost<Seq<HitVecs>>, Ghost(keys): Ghost<Seq<i64>>, Ghost(j): Ghost<int>)
    requires
        lanes_ok(sv, v, pat, rp, ls),
        0 <= j < ls.len(),
        mins_upto(sv, v, pat, rp, ls, keys, old(m)@, old(found)@, j),
        mins_ok(ls[j], keys, ts@, ws@, n as int),
    ensures mins_upto(sv, v, pat, rp, ls, keys, final(m)@, final(found)@, j + 1),
{
    let ghost l = ls[j];
    let mut q: usize = 0;
    while q < n
        invariant
            lanes_ok(sv, v, pat, rp, ls),
            0 <= j < ls.len(), l == ls[j],
            mins_upto(sv, v, pat, rp, ls, keys, m@, found@, j),
            mins_ok(l, keys, ts@, ws@, n as int),
            q <= n,
            forall|q2: int| #![trigger ts@[q2]] 0 <= q2 < q ==> ts@[q2] < keys.len() && found@[ts@[q2] as int] && m@[ts@[q2] as int] <= ws@[q2],
        decreases n - q,
    {
        let t = ts[q];
        let w = ws[q];
        proof {
            assert(ts@[q as int] < keys.len() && min_src(l, keys[t as int], w));
        }
        let ghost m0 = m@;
        let ghost f0 = found@;
        if !found[t] || w < m[t] {
            m.set(t, w);
            found.set(t, true);
            proof {
                let i = choose|i: int| 0 <= i < l.c@.len() && #[trigger] l.pk@[i] == keys[t as int] && l.cost@[i] == w;
                assert(hv_wf(l));
                assert(lane_entry(sv, v, pat, rp, ls[j], i));
                assert(cost_src(sv, v, pat, rp, keys[t as int], w));
                assert forall|t2: int| 0 <= t2 < keys.len() && #[trigger] found@[t2] implies cost_src(sv, v, pat, rp, keys[t2], m@[t2]) by {
                    if t2 != t { assert(f0[t2] && m@[t2] == m0[t2]); }
                }
                assert forall|j1: int, i1: int, t2: int| #![trigger is_last(keys, t2, ls[j1].pk@[i1])] 0 <= j1 < j && 0 <= i1 < ls[j1].c@.len() && is_last(keys, t2, ls[j1].pk@[i1])
                    implies found@[t2] && m@[t2] <= ls[j1].cost@[i1] by {
                    assert(f0[t2] && m0[t2] <= ls[j1].cost@[i1]);
                }
                assert forall|q2: int| 0 <= q2 < q + 1 implies #[trigger] ts@[q2] < keys.len() && found@[ts@[q2] as int] && m@[ts@[q2] as int] <= ws@[q2] by {
                    assert(ts@[q2] < keys.len());
                    if q2 < q {
                        assert(f0[ts@[q2] as int] && m0[ts@[q2] as int] <= ws@[q2]);
                    }
                }
            }
        } else {
            proof {
                assert(found@[t as int]);
                assert(m@[t as int] <= w);
                assert forall|q2: int| 0 <= q2 < q + 1 implies #[trigger] ts@[q2] < keys.len() && found@[ts@[q2] as int] && m@[ts@[q2] as int] <= ws@[q2] by {
                    assert(ts@[q2] < keys.len());
                    if q2 == q { assert(ts@[q2] == t && ws@[q2] == w); }
                }
            }
        }
        q = q + 1;
    }
    proof {
        assert forall|j1: int, i1: int, t: int| #![trigger is_last(keys, t, ls[j1].pk@[i1])] 0 <= j1 < j + 1 && 0 <= i1 < ls[j1].c@.len() && is_last(keys, t, ls[j1].pk@[i1])
            implies found@[t] && m@[t] <= ls[j1].cost@[i1] by {
            if j1 == j {
                assert(has_min(ts@, ws@, n as int, t, l.cost@[i1]));
                let q2 = choose|q2: int| 0 <= q2 < n && #[trigger] ts@[q2] == t && ws@[q2] <= l.cost@[i1];
                assert(found@[ts@[q2] as int] && m@[ts@[q2] as int] <= ws@[q2]);
            }
        }
    }
}

/// The name columns of the ORDER BY are those of the stored columns.
pub open spec fn names_of(nc: NameCols, c: Cols) -> bool {
    &&& nc.wf()
    &&& nc.soff == c.s_name.off && nc.sbytes == c.s_name.bytes && nc.noff == c.n_name.off && nc.nbytes == c.n_name.bytes
    &&& nc.supp_nk == c.s_nks && nc.nat_keys == c.n_keys && nc.ns == c.ns && nc.nn == c.nn
}

/// The listed candidates' key data agree with their output rows.
pub proof fn lemma_keys_of(c: Cols, sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, nc: NameCols, cs: Seq<int>, acct: Seq<i128>, pk: Seq<i64>, bb: Seq<usize>)
    requires cols_ok(c, sv), stores_wf(sv), keys_ok(sv), names_of(nc, c), ents_ok(sv, v, pat, rp, cs, acct, pk, bb),
    ensures cand_keys_ok(nc, acct, pk, bb, cand_out(sv, v, pat, rp, cs)),
{
    let rows = cand_out(sv, v, pat, rp, cs);
    assert forall|x: int| 0 <= x < rows.len() implies nc.keys_of(#[trigger] rows[x], acct[x] as int, bb[x] as int, pk[x] as int) by {
        lemma_ent_tuple(sv, v, pat, rp, cs, acct, pk, bb, x);
        let t = cand_tuple(sv, v, pat, rp, cs[x]);
        let b = bb[x] as int;
        lemma_out_row(sv, t.0, b, cs[x], t.2, t.3);
        assert(text_row(nc.soff@, nc.sbytes@, b) == text_at(si::text_view(sv.flat_supplier, si::S_NAME_OFFSETS as int, si::S_NAME_BYTES as int), b));
        assert(text_row(nc.noff@, nc.nbytes@, t.2) == text_at(ni::text_view(sv.flat_nation, ni::N_NAME_OFFSETS as int, ni::N_NAME_BYTES as int), t.2));
        assert(nc.nat_keys@[t.2] == nc.supp_nk@[b]);
    }
}


/// Head entry `o` (key last at `t`) is a candidate exactly when its cost is the least cost of its key.
proof fn lemma_keep_iff(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, hs: HitSeqs, tau: i128, kv: Seq<i64>, m: Seq<i128>, found: Seq<bool>, o: int, t: int)
    requires
        stores_wf(sv),
        hs.wf(), 0 <= o < hs.c.len(), kv == hs.pk,
        head_entry(sv, v, pat, rp, hs, tau, o),
        is_last(kv, t, hs.pk[o]),
        mins_all(sv, v, pat, rp, kv, m, found),
    ensures (found[t] && hs.cost[o] <= m[t]) == cand(sv, v, pat, rp, hs.c[o] as int),
{
    let cx = hs.c[o] as int;
    assert(is_last(kv, t, ps_pkeys(sv)[cx]));
    lemma_cand_iff(sv, v, pat, rp, cx);
    assert(found[t] && m[t] <= ps_costs(sv)[cx]);
    assert(cost_src(sv, v, pat, rp, kv[t], m[t]));
    let c2 = choose|c2: int| 0 <= c2 < ps_n(sv) && #[trigger] hit(sv, v, pat, rp, c2) && ps_pkeys(sv)[c2] == kv[t] && ps_costs(sv)[c2] == m[t];
    if cand(sv, v, pat, rp, cx) {
        assert(ps_costs(sv)[cx] <= ps_costs(sv)[c2]);
    }
    if hs.cost[o] <= m[t] {
        assert forall|c3: int| 0 <= c3 < ps_n(sv) && #[trigger] hit(sv, v, pat, rp, c3) && ps_pkeys(sv)[c3] == ps_pkeys(sv)[cx]
            implies ps_costs(sv)[cx] <= ps_costs(sv)[c3] by {
            assert(is_last(kv, t, ps_pkeys(sv)[c3]));
        }
    }
}

/// The head's candidates with their balances, part keys and supplier rows.
fn head_cands(hc: &Vec<usize>, hb: &Vec<usize>, hco: &Vec<i128>, hac: &Vec<i128>, keys: &Arc<Vec<i64>>, idx: &KeyIndex,
    m: &Vec<i128>, found: &Vec<bool>, Ghost(sv): Ghost<StoresView>, Ghost(v): Ghost<int>, Ghost(pat): Ghost<Seq<u8>>,
    Ghost(rp): Ghost<Seq<u8>>, Ghost(hs): Ghost<HitSeqs>, tau: i128)
    -> (r: (Vec<i128>, Vec<i64>, Vec<usize>, Ghost<Seq<int>>))
    requires
        stores_wf(sv), keys_ok(sv),
        hs.wf(), hs.pk == keys@, idx.wf(keys@),
        hc@ == hs.c, hb@ == hs.b, hco@ == hs.cost, hac@ == hs.acct,
        forall|q: int| 0 <= q < hs.c.len() ==> #[trigger] head_entry(sv, v, pat, rp, hs, tau, q),
        forall|q1: int, q2: int| 0 <= q1 < q2 < hs.c.len() ==> hs.c[q1] < hs.c[q2],
        mins_all(sv, v, pat, rp, keys@, m@, found@),
        m@.len() == keys@.len(), found@.len() == keys@.len(),
    ensures ({
        let (acct, pk, bb, hcs) = (r.0@, r.1@, r.2@, r.3@);
        &&& ents_ok(sv, v, pat, rp, hcs, acct, pk, bb)
        &&& forall|x: int| 0 <= x < hcs.len() ==> acct[x] >= tau
        &&& forall|x: int, y: int| 0 <= x < y < hcs.len() ==> hcs[x] < hcs[y]
        &&& forall|q: int| 0 <= q < hs.c.len() && cand(sv, v, pat, rp, hs.c[q] as int) ==> #[trigger] hcs.contains(hs.c[q] as int)
    }),
{
    hide(cand);
    hide(hit);
    hide(mins_all);
    let nk = hc.len();
    let ghost kv = keys@;
    let mut acct: Vec<i128> = Vec::new();
    let mut pk: Vec<i64> = Vec::new();
    let mut bb: Vec<usize> = Vec::new();
    let ghost mut hcs: Seq<int> = Seq::empty();
    let mut o: usize = 0;
    while o < nk
        invariant
            stores_wf(sv), keys_ok(sv),
            hs.wf(), hs.c.len() == nk, kv == hs.pk, kv == keys@, idx.wf(kv),
            hc@ == hs.c, hb@ == hs.b, hco@ == hs.cost, hac@ == hs.acct,
            forall|q: int| 0 <= q < nk ==> #[trigger] head_entry(sv, v, pat, rp, hs, tau, q),
            forall|q1: int, q2: int| 0 <= q1 < q2 < nk ==> hs.c[q1] < hs.c[q2],
            mins_all(sv, v, pat, rp, kv, m@, found@),
            m@.len() == nk, found@.len() == nk,
            o <= nk,
            ents_ok(sv, v, pat, rp, hcs, acct@, pk@, bb@),
            forall|x: int| 0 <= x < hcs.len() ==> acct@[x] >= tau,
            forall|x: int, q: int| 0 <= x < hcs.len() && o <= q < nk ==> #[trigger] hcs[x] < #[trigger] hs.c[q],
            forall|x: int, y: int| 0 <= x < y < hcs.len() ==> hcs[x] < hcs[y],
            forall|q: int| 0 <= q < o && cand(sv, v, pat, rp, hs.c[q] as int) ==> #[trigger] hcs.contains(hs.c[q] as int),
        decreases nk - o,
    {
        let k = keys[o];
        let t = match idx.find_vec(&*keys, k) {
            Some(t) => t,
            None => { proof { assert(kv[o as int] == k); } vstd::pervasive::unreached() },
        };
        let w = hco[o];
        let ghost cx = hs.c[o as int] as int;
        proof {
            assert(head_entry(sv, v, pat, rp, hs, tau, o as int));
            lemma_keep_iff(sv, v, pat, rp, hs, tau, kv, m@, found@, o as int, t as int);
        }
        let ghost h0 = hcs;
        if found[t] && w <= m[t] {
            let ghost a0 = acct@;
            let ghost p0 = pk@;
            let ghost b0 = bb@;
            acct.push(hac[o]);
            pk.push(k);
            bb.push(hb[o]);
            proof {
                hcs = hcs.push(cx);
                assert forall|x: int| 0 <= x < hcs.len() implies #[trigger] ent_ok(sv, v, pat, rp, hcs, acct@, pk@, bb@, x) by {
                    if x < h0.len() {
                        assert(ent_ok(sv, v, pat, rp, h0, a0, p0, b0, x));
                        assert(hcs[x] == h0[x] && acct@[x] == a0[x] && pk@[x] == p0[x] && bb@[x] == b0[x]);
                    }
                }
                assert forall|q: int| 0 <= q < o + 1 && cand(sv, v, pat, rp, hs.c[q] as int) implies #[trigger] hcs.contains(hs.c[q] as int) by {
                    if q < o {
                        assert(h0.contains(hs.c[q] as int));
                        let x = choose|x: int| 0 <= x < h0.len() && h0[x] == hs.c[q] as int;
                        assert(hcs[x] == h0[x]);
                    } else {
                        assert(hcs[h0.len() as int] == cx);
                    }
                }
                assert forall|x: int, q: int| 0 <= x < hcs.len() && o + 1 <= q < nk implies #[trigger] hcs[x] < #[trigger] hs.c[q] by {
                    if x < h0.len() { assert(h0[x] < hs.c[o as int]); }
                }
            }
        } else {
            proof {
                assert forall|q: int| 0 <= q < o + 1 && cand(sv, v, pat, rp, hs.c[q] as int) implies #[trigger] hcs.contains(hs.c[q] as int) by {
                    if q == o { assert(!cand(sv, v, pat, rp, cx)); }
                }
            }
        }
        o = o + 1;
    }
    (acct, pk, bb, Ghost(hcs))
}

/// The answer through a head of the hits with balance at least `tau` (`None`: the head is too large, or has fewer
/// than 100 candidates while `tau` excludes some hits).
pub fn try_head(c: &Cols, Ghost(sv): Ghost<StoresView>, lanes: &Arc<Vec<HitVecs>>, tau: i128, Ghost(v): Ghost<int>, vx: i64,
    Ghost(pat): Ghost<Seq<u8>>, Ghost(rp): Ghost<Seq<u8>>, nc: &NameCols, nmap: &KMap, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Option<Vec<Vec<EVal>>>, WorkerFailure>)
    requires
        vx as int == v,
        cols_ok(*c, sv), stores_wf(sv), keys_ok(sv),
        lanes_ok(sv, v, pat, rp, lanes@),
        names_of(*nc, *c),
        nmap.wf(n_keys(sv)),
        1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(rows)) ==> answer_ok(sv, v, pat, rp, view_rows(rows@)),
{
    let ghost ls = lanes@;
    let nl = lanes.len();
    // The head, lane by lane in parallel.
    let mut tasks: Vec<HeadTask> = Vec::new();
    let mut j: usize = 0;
    while j < nl
        invariant
            nl == ls.len(), ls == lanes@, j <= nl,
            lanes_ok(sv, v, pat, rp, ls),
            tasks@.len() == j,
            forall|q: int| 0 <= q < j ==> (#[trigger] tasks@[q]).pre() && tasks@[q].j == q && tasks@[q].lanes@ == ls && tasks@[q].tau == tau,
        decreases nl - j,
    {
        let t = HeadTask { lanes: lanes.clone(), j, tau };
        proof {
            assert(hv_wf(ls[j as int]) && lane_inc(ls[j as int]));
        }
        let ghost t0 = tasks@;
        tasks.push(t);
        proof {
            assert forall|q: int| 0 <= q < j + 1 implies (#[trigger] tasks@[q]).pre() && tasks@[q].j == q && tasks@[q].lanes@ == ls && tasks@[q].tau == tau by {
                if q < j { assert(tasks@[q] == t0[q]); }
            }
        }
        j = j + 1;
    }
    let ghost tg = tasks@;
    let outs = match run_rounds(tasks, workers, dispatch) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let mut nh: usize = 0;
    let mut j: usize = 0;
    while j < outs.len()
        decreases outs.len() - j,
    {
        nh = add_sat(nh, outs[j].c.len());
        j = j + 1;
    }
    if nh > HEAD_CAP {
        return Ok(None);
    }
    // The head in lane order.
    let mut hd = HitVecs { c: Vec::with_capacity(nh), b: Vec::with_capacity(nh), pk: Vec::with_capacity(nh),
        cost: Vec::with_capacity(nh), acct: Vec::with_capacity(nh) };
    let mut outs = outs;
    let ghost o0 = outs@;
    let mut j: usize = 0;
    proof {
        assert(head_upto(sv, v, pat, rp, ls, hv_seqs_of(hd), tau, 0));
    }
    while j < nl
        invariant
            nl == ls.len(), j <= nl,
            lanes_ok(sv, v, pat, rp, ls),
            o0.len() == nl, tg.len() == nl,
            forall|q: int| 0 <= q < nl ==> #[trigger] tg[q].post(o0[q]),
            forall|q: int| 0 <= q < nl ==> (#[trigger] tg[q]).j == q && tg[q].lanes@ == ls && tg[q].tau == tau,
            outs@.len() == nl - j,
            forall|q: int| 0 <= q < nl - j ==> #[trigger] outs@[q] == o0[q + j],
            head_upto(sv, v, pat, rp, ls, hv_seqs_of(hd), tau, j as int),
        decreases nl - j,
    {
        let ghost ob = outs@;
        let r = outs.remove(0);
        proof {
            assert(r == o0[j as int]);
            assert(tg[j as int].post(r));
            assert forall|q: int| 0 <= q < nl - (j + 1) implies #[trigger] outs@[q] == o0[q + j + 1] by {
                assert(outs@[q] == ob[q + 1]);
            }
        }
        let ghost h0 = hv_seqs_of(hd);
        let ghost rs = hv_seqs(r);
        let HitVecs { c: mut v1, b: mut v2, pk: mut v3, cost: mut v4, acct: mut v5 } = r;
        hd.c.append(&mut v1);
        hd.b.append(&mut v2);
        hd.pk.append(&mut v3);
        hd.cost.append(&mut v4);
        hd.acct.append(&mut v5);
        proof {
            assert(hv_seqs_of(hd) == h0.concat(rs));
            lemma_head_step(sv, v, pat, rp, ls, h0, tau, j as int, rs);
        }
        j = j + 1;
    }
    let ghost hs = hv_seqs_of(hd);
    let HitVecs { c: hc, b: hb, pk: hk, cost: hco, acct: hac } = hd;
    let nk = hk.len();
    let keys = Arc::new(hk);
    let idx = match KeyIndex::new(keys.as_slice(), nk) {
        Some(ix) => Arc::new(ix),
        None => return Ok(None),
    };
    let ghost kv = keys@;
    // The least cost of each head key, lane by lane in parallel.
    let mut tasks: Vec<MinTask> = Vec::new();
    let mut j: usize = 0;
    while j < nl
        invariant
            nl == ls.len(), ls == lanes@, j <= nl,
            lanes_ok(sv, v, pat, rp, ls),
            kv == keys@, nk == kv.len(), idx.wf(kv),
            tasks@.len() == j,
            forall|q: int| 0 <= q < j ==> (#[trigger] tasks@[q]).pre() && tasks@[q].j == q && tasks@[q].lanes@ == ls && tasks@[q].keys@ == kv,
        decreases nl - j,
    {
        proof {
            assert(hv_wf(ls[j as int]));
        }
        let t = MinTask { lanes: lanes.clone(), j, keys: keys.clone(), idx: idx.clone() };
        let ghost t0 = tasks@;
        tasks.push(t);
        proof {
            assert forall|q: int| 0 <= q < j + 1 implies (#[trigger] tasks@[q]).pre() && tasks@[q].j == q && tasks@[q].lanes@ == ls && tasks@[q].keys@ == kv by {
                if q < j { assert(tasks@[q] == t0[q]); }
            }
        }
        j = j + 1;
    }
    let ghost mg = tasks@;
    let mouts = match run_rounds(tasks, workers, dispatch) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let mut m: Vec<i128> = vec![0i128; nk];
    let mut found: Vec<bool> = vec![false; nk];
    proof {
        assert forall|t: int| 0 <= t < nk implies !(#[trigger] found@[t]) by {
            assert(cloned(false, found@[t]));
        }
    }
    let mut j: usize = 0;
    while j < nl
        invariant
            nl == ls.len(), j <= nl,
            lanes_ok(sv, v, pat, rp, ls),
            mouts@.len() == nl, mg.len() == nl,
            forall|q: int| 0 <= q < nl ==> #[trigger] mg[q].post(mouts@[q]),
            forall|q: int| 0 <= q < nl ==> (#[trigger] mg[q]).j == q && mg[q].lanes@ == ls && mg[q].keys@ == kv,
            mins_upto(sv, v, pat, rp, ls, kv, m@, found@, j as int),
        decreases nl - j,
    {
        let o = &mouts[j];
        proof { assert(mg[j as int].post(mouts@[j as int])); }
        merge_mins(&mut m, &mut found, &o.0, &o.1, o.2, Ghost(sv), Ghost(v), Ghost(pat), Ghost(rp), Ghost(ls), Ghost(kv), Ghost(j as int));
        j = j + 1;
    }
    proof { lemma_mins_all(sv, v, pat, rp, ls, kv, m@, found@); }
    // The head's candidates: cost equal to the least cost of their key.
    let (acct, pk, bb, Ghost(hcs)) = head_cands(&hc, &hb, &hco, &hac, &keys, &idx, &m, &found, Ghost(sv), Ghost(v), Ghost(pat), Ghost(rp), Ghost(hs), tau);
    if acct.len() < 100 && tau != i128::MIN {
        return Ok(None);
    }
    // Every candidate with balance at least `tau` is listed.
    proof {
        assert forall|cc: int| 0 <= cc < ps_n(sv) && cand(sv, v, pat, rp, cc) && cacct(sv, v, pat, rp, cc) >= tau implies #[trigger] hcs.contains(cc) by {
            lemma_cand_iff(sv, v, pat, rp, cc);
            assert(row_from(ls, ls.len() as int, cc));
            let (j1, i1) = choose|j1: int, i1: int| 0 <= j1 < ls.len() && 0 <= i1 < ls[j1].c@.len() && #[trigger] ls[j1].c@[i1] as int == cc;
            assert(lane_entry(sv, v, pat, rp, ls[j1], i1));
            lemma_cand_row(sv, v, pat, rp, cc);
            let tt = cand_tuple(sv, v, pat, rp, cc);
            lemma_keep_row5(sv, v, pat, rp, tt.0, tt.1, cc, tt.2, tt.3);
            assert(s_keys(sv)[tt.1] == s_keys(sv)[ls[j1].b@[i1] as int]);
            assert(tt.1 == ls[j1].b@[i1] as int);
            assert(row_in(hs.c, ls[j1].c@[i1]));
            let q = choose|q: int| 0 <= q < hs.c.len() && #[trigger] hs.c[q] == ls[j1].c@[i1];
            assert(hs.c[q] as int == cc);
        }
        assert(hcs.len() == acct@.len());
        lemma_keys_of(*c, sv, v, pat, rp, *nc, hcs, acct@, pk@, bb@);
    }
    let ghost rows_h = cand_out(sv, v, pat, rp, hcs);
    let (top, Ghost(rest)) = top_k(nc, &acct, &pk, &bb, Ghost(rows_h), 100);
    proof {
        reveal(topk_inv);
        assert(forall|y: int| 0 <= y < top@.len() ==> (#[trigger] top@[y]) < rows_h.len());
    }
    let rows = match emit_rows(c, Ghost(sv), &acct, &pk, &bb, Ghost(hcs), Ghost(v), vx, Ghost(pat), Ghost(rp), &top, nmap, workers, dispatch) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    proof {
        lemma_head_answer(sv, v, pat, rp, *nc, tau, hcs, acct@, pk@, bb@, top@, rest);
    }
    Ok(Some(rows))
}

// ------------------------------------------------------------------------------------------ the driver

/// Head sizes (hits) above which the general path is taken.
pub const HEAD_CAP: usize = 0x4_0000;

/// The number of sampled balances at least `x`.
fn count_at_least(smp: &Vec<i128>, x: i128) -> (r: usize) {
    let mut r: usize = 0;
    let mut i: usize = 0;
    while i < smp.len()
        invariant r <= i,
        decreases smp.len() - i,
    {
        if smp[i] >= x {
            r = r + 1;
        }
        i = i + 1;
    }
    r
}

/// A balance threshold with about `want` of the lanes' `total` hits at or above it, from a strided sample of
/// the balances (`i128::MIN` when `want` covers every hit). Any value is correct; the head path checks that the
/// head is large enough.
pub fn choose_tau(lanes: &Vec<HitVecs>, total: usize, want: usize) -> i128 {
    if want >= total {
        return i128::MIN;
    }
    let step = if total / 4096 == 0 { 1 } else { total / 4096 };
    let lim: i128 = 0x1_0000_0000_0000_0000_0000_0000;
    let mut smp: Vec<i128> = Vec::new();
    let mut skip: usize = 0;
    let mut j: usize = 0;
    while j < lanes.len()
        invariant
            step >= 1, lim == 0x1_0000_0000_0000_0000_0000_0000i128,
            forall|q: int| 0 <= q < smp@.len() ==> -lim <= #[trigger] smp@[q] <= lim,
        decreases lanes.len() - j,
    {
        let l = &lanes[j];
        let n = l.acct.len();
        if skip >= n {
            skip = skip - n;
        } else {
            let mut i = skip;
            while i < n
                invariant
                    i <= n, n == l.acct@.len(), step >= 1, lim == 0x1_0000_0000_0000_0000_0000_0000i128,
                    forall|q: int| 0 <= q < smp@.len() ==> -lim <= #[trigger] smp@[q] <= lim,
                decreases n - i,
            {
                let a = l.acct[i];
                smp.push(if a > lim { lim } else if a < -lim { -lim } else { a });
                if n - i > step {
                    i = i + step;
                } else {
                    skip = step - (n - i);
                    i = n;
                }
            }
        }
        j = j + 1;
    }
    let r0 = want / step;
    let r = if r0 == 0 { 1 } else { r0 };
    if smp.len() == 0 || r > smp.len() {
        return i128::MIN;
    }
    let mut lo: i128 = smp[0];
    let mut hi: i128 = smp[0];
    let mut i: usize = 1;
    while i < smp.len()
        invariant -lim <= lo <= hi <= lim, i <= smp@.len(), lim == 0x1_0000_0000_0000_0000_0000_0000i128,
            forall|q: int| 0 <= q < smp@.len() ==> -lim <= #[trigger] smp@[q] <= lim,
        decreases smp.len() - i,
    {
        if smp[i] < lo { lo = smp[i]; }
        if smp[i] > hi { hi = smp[i]; }
        i = i + 1;
    }
    // The largest `x` with at least `r` sampled balances at or above it.
    while lo < hi
        invariant -lim <= lo <= hi <= lim, lim == 0x1_0000_0000_0000_0000_0000_0000i128,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo + 1) / 2;
        if count_at_least(&smp, mid) >= r {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

/// Hit counts from which the head path is tried (below, merging every hit costs little).
pub const HEAD_MIN_HITS: usize = 0x2_0000;

/// The answer through the head path: a threshold for about 4096 hits, then for 32 times as many; `None` when
/// neither head has 100 candidates or the head would be too large (the caller takes the general path).
pub fn head_answer(c: &Cols, Ghost(sv): Ghost<StoresView>, lanes: &Arc<Vec<HitVecs>>, total: usize, Ghost(v): Ghost<int>, vx: i64,
    Ghost(pat): Ghost<Seq<u8>>, Ghost(rp): Ghost<Seq<u8>>, nc: &NameCols, nmap: &KMap, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Option<Vec<Vec<EVal>>>, WorkerFailure>)
    requires
        vx as int == v,
        cols_ok(*c, sv), stores_wf(sv), keys_ok(sv),
        lanes_ok(sv, v, pat, rp, lanes@),
        names_of(*nc, *c),
        nmap.wf(n_keys(sv)),
        1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(rows)) ==> answer_ok(sv, v, pat, rp, view_rows(rows@)),
{
    let mut want: usize = 4096;
    let mut round: usize = 0;
    while round < 2
        invariant
            cols_ok(*c, sv), stores_wf(sv), keys_ok(sv),
            lanes_ok(sv, v, pat, rp, lanes@),
            names_of(*nc, *c),
            nmap.wf(n_keys(sv)),
            1 <= workers <= MAX_WORKERS,
            vx as int == v,
        decreases 2 - round,
    {
        let tau = choose_tau(&*lanes, total, want);
        if tau == i128::MIN && total > HEAD_CAP {
            return Ok(None);
        }
        match try_head(c, Ghost(sv), lanes, tau, Ghost(v), vx, Ghost(pat), Ghost(rp), nc, nmap, workers, dispatch) {
            Ok(Some(rows)) => return Ok(Some(rows)),
            Ok(None) => {},
            Err(e) => return Err(e),
        }
        if tau == i128::MIN {
            return Ok(None);
        }
        want = if want > usize::MAX / 32 { usize::MAX } else { want * 32 };
        round = round + 1;
    }
    Ok(None)
}

} // verus!
