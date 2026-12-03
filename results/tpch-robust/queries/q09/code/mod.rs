//! TPC-H Q9 (product type profit measure) over the flat storages: per supplier nation and order year, the profit
//! `l_extendedprice * (1 - l_discount) - ps_supplycost * l_quantity` of the lineitems whose part's name matches `$1`.
//!
//! Plan of a call (`query`):
//! 1. read the columns (`columns`); an empty table makes FROM empty (no rows);
//! 2. the part bitmap (`partmatch`, `likepass`): for `'%<lit>%'` a parallel byte-substring scan of the names (ASCII
//!    names), otherwise the compiled pattern in parallel, otherwise the verified `LIKE` on every name in parallel,
//!    which also finds a name whose `LIKE` raises (the statement's error, `like_error`);
//! 3. the lookups, each chosen from the data of the call (no key layout or row order is assumed): the nation
//!    groups (`nations`, `psent`); part and supplier rows by subtraction when the keys are `first key + row`
//!    (checked on every row), else through a hash index; one record per partsupp row of a matching part, found
//!    through a hash index on `(ps_partkey, ps_suppkey)` (`psent`); the orders row of a key by a checked linear
//!    model when the order keys increase, by models over sorted runs with a hash index of the rest, else by a
//!    hash index of every order or a semi-join (`olook`, `semi`); the day-to-year table (`olook`); then the
//!    parallel lineitem scan into dense group-by-year tables (`scan2`), or, when the (group, year) slots exceed
//!    a dense table or would cap its tasks, into sparse tables of the slots that occur (`sparse`);
//! 4. the general path (`general`: serial, a linear search per key, so lineitem rows times table rows) when the
//!    lookups or the scan answer `None`: a table beyond a size limit (for example `2^28` nation rows, `2^40` orders
//!    or `2^48` group slots), a sum beyond `i128`, or scan checksums whose XOR is `scan2::ONE_ROW_TOUCH`;
//! 5. the groups sorted by nation name, then year descending (`entries`); `Capacity` when a group's absolute
//!    amount exceeds `i128::MAX` (`capacity`).
//! The proof: the statement's meaning is a GROUP BY over the projected six-table product (`denotation`), which the
//! primary keys collapse to sums over the lineitem rows (`groups`, `lines`); per nation group and year these are
//! `answer::tsum`, which the scans compute; `answer::lemma_answer` gives the fixed claim for the sorted groups.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::gendb_entry::{Answer, answer_meets, stores_ready, bound_db, outcome_ok};
use crate::gendb_entry::stores::Stores;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_params::Params;
use crate::query::{param_domain, query_spec_at};
use crate::link::query::view_rows;
use crate::agent::common::hindex::{KeySrc, HIndex, hidx_ok, ks_wf};

pub mod common;
pub mod tables;
pub mod normal_form;
pub mod denotation;
pub mod lines;
pub mod groups;
pub mod like_error;
pub mod answer;
pub mod capacity;
pub mod columns;
pub mod partmatch;
pub mod nations;
pub mod entries;
pub mod general;
pub mod olook;
pub mod psent;
pub mod scan2;
pub mod likepass;
pub mod semi;
pub mod itab;
pub mod sorting;
pub mod sparse;
pub mod emit;

use tables::*;
use normal_form::*;
use denotation::likes_ok;
use answer::*;
use columns::*;
use partmatch::*;
use nations::*;
use entries::*;
use general::*;
use olook::*;
use psent::*;
use scan2::*;
use likepass::*;
use semi::*;
use sparse::*;
use emit::*;
use crate::gendb_entry::results::ResultColumns;

verus! {

/// The fast path's groups: as entries, or (sparse tables) as the answer's columns already.
pub enum Fast {
    Es(Vec<Entry>),
    Cols(ResultColumns, Ghost<Seq<(int, int)>>),
}

/// The groups by the general lookups (`psent`, `olook`, `scan2`), when every structure could be built and the scan
/// placed every row (`Ok(None)` otherwise).
fn fast_groups2(c: &Cols, bits_a: Arc<Vec<u64>>, reps: &Vec<usize>, rord: &Vec<usize>, ppos: bool, pbase: i64, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<crate::gendb_entry::stores::StoresView>, Ghost(ps): Ghost<Seq<crate::spec::ast::Literal>>)
    -> (r: Result<Option<Fast>, crate::gendb_entry::runtime::WorkerFailure>)
    requires
        cols_ok(*c, sv), bits_ok(bits_a@, sv, ps), 1 <= workers <= MAX_WORKERS,
        reps@.len() == c.nn, forall|a: int| 0 <= a < c.nn ==> #[trigger] reps@[a] as int == nrep(sv, a),
        ppos ==> positional(pk(sv), pbase as int) && 0 <= pbase && pbase + c.np < i64::MAX,
        c.ns > 0, c.nn > 0, c.no > 0,
    ensures
        r matches Ok(Some(Fast::Es(es))) ==> elist_ok(es@, sv, ps, n_l(sv)),
        r matches Ok(Some(Fast::Cols(rc, ent))) ==> answer_ok(sv, ps, ent@, n_l(sv)) && crate::gendb_entry::results::columns_wf(rc)
            && crate::gendb_entry::results::columns_view(rc) == answer_rows(sv, ps, ent@),
{
    let ng = match nation_groups(c, reps, workers, dispatch, Ghost(sv)) { Ok(Some(g)) => g, Ok(None) => { return Ok(None); }, Err(e) => { return Err(e); } };
    let sl = match supplier_lookup(c, workers, dispatch, Ghost(sv)) { Ok(Some(x)) => x, Ok(None) => { return Ok(None); }, Err(e) => { return Err(e); } };
    let pm = match part_matching(c, bits_a.clone(), ppos, pbase, workers, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(Some(x)) => x, Ok(None) => { return Ok(None); }, Err(e) => { return Err(e); } };
    let greps = copy_usizes(&ng.greps);
    let ghost gr = ng.greps@;
    proof {
        assert forall|i: int, j: int| 0 <= i < gr.len() && 0 <= j < gr.len() && gr[i] == gr[j] implies i == j by {
            if i < j { assert(gr[i] < gr[j]); } else if j < i { assert(gr[j] < gr[i]); }
        }
    }
    let ng_a = Arc::new(ng);
    let (hps, recs, nch) = match ps_index(c, bits_a.clone(), Arc::new(pm), Arc::new(sl), ng_a, workers, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(Some(x)) => x, Ok(None) => { return Ok(None); }, Err(e) => { return Err(e); } };
    let (om, dmin, dmax, pinc) = match orders_pass(c, workers, dispatch, Ghost(sv)) {
        Ok(Some(x)) => x, Ok(None) => { return Ok(None); }, Err(e) => { return Err(e); } };
    // orders whose keys increase up to a row and not after it: the model over those rows, a hash index of the rest
    let osplit = match om {
        Some(_) => None,
        None => match orders_split(c, pinc, workers, dispatch, Ghost(sv)) {
            Ok(Some(x)) => Some(x),
            Ok(None) => match orders_runs(c, workers, dispatch, Ghost(sv)) { Ok(x) => x, Err(e) => { return Err(e); } },
            Err(e) => { return Err(e); },
        },
    };
    if dmin > dmax { return Ok(None); }
    let yt = match year_tab(dmin, dmax) { Some(y) => y, None => { return Ok(None); } };
    let ngc = greps.len();
    proof { assert((ngc as int) * (yt.w as int) <= 0x1000_0000 * 0x100_0000) by (nonlinear_arith) requires ngc <= 0x1000_0000, yt.w <= 0x100_0000, ngc >= 0, yt.w >= 0; }
    let nslots = (ngc as u64) * (yt.w as u64);
    // more (group, year) slots than a dense table holds, or so many that the dense tables (one per range task, merged
    // on the calling thread) would cap the range tasks below the workers' count: sparse tables of the slots that occur
    let capped = nslots <= MAX_SLOTS as u64 && task_count(c.nl, nslots as usize, workers) < task_count(c.nl, 0, workers);
    let sparse = nslots > MAX_SLOTS as u64 || capped;
    if nslots > 0x1_0000_0000_0000u64 {
        return Ok(None);
    }
    let ylo = yt.ylo;
    let w = yt.w;
    let ghost ks = KeySrc::Chunks { ch: recs, nch };
    let kf = if ppos { KFilter { on: false, bits: Vec::new() } } else { key_filter(&KeySrc::Chunks { ch: recs.clone(), nch }) };
    let kfa = Arc::new(kf);
    let hpsa = Arc::new(hps);
    let yta = Arc::new(yt);
    proof {
        assert(scan_ctx(*c, bits_a@, ppos, pbase, *kfa, *hpsa, ks, greps@, sv, ps));
    }
    if sparse {
        let ol = match om {
            Some(m) => OLook::Model(m),
            None => match osplit {
                Some(x) => x,
                None => {
                    match orders_hash(c, workers, dispatch, Ghost(sv)) { Ok(Some(x)) => x, Ok(None) => { return Ok(None); }, Err(e) => { return Err(e); } }
                },
            },
        };
        assert(ol_full(ol));
        let ts = match scan_sparse(c, bits_a, ppos, pbase, kfa, hpsa, recs, nch, Arc::new(ol), yta, ngc, &greps, workers, dispatch,
            Ghost(sv), Ghost(ps)) {
            Ok(Some(ts)) => ts,
            Ok(None) => { return Ok(None); },
            Err(e) => { return Err(e); },
        };
        // the answer in parallel chunks, else the entries serially
        let ts_a = Arc::new(ts);
        match emit_sparse(c, ts_a.clone(), workers, &greps, rord, ylo, w, workers, dispatch, Ghost(sv), Ghost(ps)) {
            Ok(Some((rc, ent))) => { return Ok(Some(Fast::Cols(rc, ent))); },
            Ok(None) => {},
            Err(e) => { return Err(e); },
        }
        return Ok(Some(Fast::Es(stab_entries(c, &*ts_a, workers, &greps, rord, ylo, w, Ghost(sv), Ghost(ps)))));
    }
    proof { assert(ngc * w <= MAX_SLOTS); }
    // orders whose keys do not increase, and lineitem rows of few of them: the semi-join
    let mut res: Option<(Vec<i128>, Vec<u64>, u128)> = None;
    let unsorted = match om { Some(_) => false, None => match osplit { Some(_) => false, None => true } };
    if unsorted && semi_pays(c, &*bits_a, ppos, pbase, &*kfa, &*hpsa, &KeySrc::Chunks { ch: recs.clone(), nch }) {
        match semi_scan(c, bits_a.clone(), ppos, pbase, kfa.clone(), hpsa.clone(), recs.clone(), nch, yta.clone(), ngc, &greps, workers,
            dispatch, Ghost(sv), Ghost(ps)) {
            Ok(x) => { res = x; },
            Err(e) => { return Err(e); },
        }
    }
    let (acc, cnt, mass) = match res {
        Some(x) => x,
        None => {
            // the orders: by the checked model when the keys increase, by the model over the sorted first rows and a
            // hash index of the rest, else by a hash index of every order
            let ol = match om {
                Some(m) => OLook::Model(m),
                None => match osplit {
                    Some(x) => x,
                    None => {
                        match orders_hash(c, workers, dispatch, Ghost(sv)) { Ok(Some(x)) => x, Ok(None) => { return Ok(None); }, Err(e) => { return Err(e); } }
                    },
                },
            };
            assert(ol_full(ol));
            match scan_all(c, bits_a, ppos, pbase, kfa, hpsa, recs, nch, Arc::new(ol), yta, ngc, &greps, workers, dispatch,
                Ghost(sv), Ghost(ps)) {
                Ok(Some(x)) => x,
                Ok(None) => { return Ok(None); },
                Err(e) => { return Err(e); },
            }
        },
    };
    Ok(Some(Fast::Es(gtable_entries(c, &acc, &cnt, mass, &greps, rord, ylo, w, Ghost(sv), Ghost(ps)))))
}

/// The semi-join pays when the lineitem rows that have a matching partsupp record are under half the orders: it then
/// indexes the orders of those rows (at most as many) instead of every order. Their count is estimated from a strided
/// sample of lineitem rows probed as the scan probes them (the part filter, then the record index), so a skew of the
/// lineitem rows over the parts moves the estimate with it.
fn semi_pays(c: &Cols, bits: &Vec<u64>, ppos: bool, pbase: i64, kf: &KFilter, hps: &HIndex, ks: &KeySrc) -> (r: bool)
    requires kf_ok(*kf, *ks), hidx_ok(*hps, *ks), ks_wf(*ks), c.lpart@.len() == c.nl, c.lsupp@.len() == c.nl,
{
    let nl = c.nl;
    let ns: usize = if nl < 4096 { nl } else { 4096 };
    if ns == 0 || c.no == 0 || nl as u64 >= 0x1_0000_0000_0000u64 {
        return false;
    }
    let mut hits: u64 = 0;
    let mut s: usize = 0;
    while s < ns
        invariant s <= ns, 1 <= ns <= nl, ns <= 4096, nl == c.nl, nl < 0x1_0000_0000_0000, hits <= s, c.lpart@.len() == nl, c.lsupp@.len() == nl,
            kf_ok(*kf, *ks), hidx_ok(*hps, *ks), ks_wf(*ks),
        decreases ns - s,
    {
        proof {
            assert((s as int) * (nl as int) < (ns as int) * (nl as int)) by (nonlinear_arith) requires s < ns, nl >= 1;
            assert((s as int) * (nl as int) / (ns as int) < nl as int) by (nonlinear_arith)
                requires (s as int) * (nl as int) < (ns as int) * (nl as int), ns >= 1, s >= 0, nl >= 1;
            assert((s as int) * (nl as int) >= 0) by (nonlinear_arith) requires s >= 0, nl >= 0;
            assert((s as int) * (nl as int) <= 0x1000 * 0x1_0000_0000_0000) by (nonlinear_arith)
                requires 0 <= s <= 0x1000, 0 <= nl <= 0x1_0000_0000_0000;
        }
        let l = ((s as u128 * nl as u128) / ns as u128) as usize;
        let pk = c.lpart[l];
        let pass = if ppos {
            if pk < pbase || (pk as i128) - (pbase as i128) >= c.np as i128 {
                false
            } else {
                let r = ((pk as i128) - (pbase as i128)) as usize;
                if r / 64 < bits.len() { (bits[r / 64] >> ((r % 64) as u64)) & 1 == 1 } else { true }
            }
        } else {
            kf_test(kf, ks, pk)
        };
        if pass {
            match crate::agent::common::hindex::find(hps, ks, pk, c.lsupp[l]) {
                Some(_) => { hits = hits + 1; },
                None => {},
            }
        }
        s = s + 1;
    }
    // hits * nl / ns < no / 2
    proof {
        assert((2 * hits as int) * (nl as int) <= 0x2000 * 0x1_0000_0000_0000) by (nonlinear_arith)
            requires 0 <= hits <= 0x1000, 0 <= nl <= 0x1_0000_0000_0000;
        assert((c.no as int) * (ns as int) <= 0x1_0000_0000_0000_0000 * 0x1000) by (nonlinear_arith)
            requires 0 <= c.no < 0x1_0000_0000_0000_0000, 0 <= ns <= 0x1000;
    }
    (2 * hits as u128) * (nl as u128) < (c.no as u128) * (ns as u128)
}

/// A copy of a vector of indices.
fn copy_usizes(v: &Vec<usize>) -> (r: Vec<usize>)
    ensures r@ == v@,
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        i = i + 1;
        proof { assert(r@ =~= v@.subrange(0, i as int)); }
    }
    proof { assert(r@ =~= v@); }
    r
}

/// The part bitmap (the `%<lit>%` substring scan for ASCII names, else the compiled pattern in parallel, else the
/// verified `LIKE` in parallel tasks, which also finds a name whose `LIKE` raises) and whether the part keys are
/// positional.
fn part_bits(c: &Cols, pat: &'static [u8], pbase: i64, pb_ok: bool, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<crate::gendb_entry::stores::StoresView>, Ghost(ps): Ghost<Seq<crate::spec::ast::Literal>>)
    -> (r: Result<Result<(Vec<u64>, bool), usize>, crate::gendb_entry::runtime::WorkerFailure>)
    requires
        cols_ok(*c, sv), pat@ == pat_of(ps), 1 <= workers <= MAX_WORKERS,
        pb_ok == (0 <= pbase && (pbase as i128) + (c.np as i128) < i64::MAX as i128 && c.np < 0x800_0000),
    ensures
        r matches Ok(Ok((bits, pos))) ==> bits_ok(bits@, sv, ps) && likes_all_ok(sv, ps)
            && (pos ==> pb_ok && positional(pk(sv), pbase as int)),
        r matches Ok(Err(p)) ==> p < n_p(sv) && !like_ok(pname(sv, p as int), pat_of(ps)),
{
    let np = c.np;
    if pb_ok {
        match contains_pattern_exec(pat) {
            Some(lit) => {
                // a name byte beyond ASCII in a sample: the substring pass would give up, the compiled pattern decides
                let asc0 = names_ascii_sample(c.pbytes);
                if asc0 {
                    match part_pass_fast(c, lit, pbase, workers, dispatch, Ghost(sv), Ghost(ps)) {
                        Ok((bits, asc, pos)) => {
                            if asc {
                                return Ok(Ok((bits, pos)));
                            }
                        },
                        Err(e) => { return Err(e); },
                    }
                }
            },
            None => {},
        }
    }
    // any other pattern or name bytes: the compiled pattern in parallel
    if (np as u64) < 0x1000_0000_0000u64 && np < usize::MAX - 128 {
        match part_pass_nfa(c, pat, workers, dispatch, Ghost(sv), Ghost(ps)) {
            Ok(Some(bits)) => {
                let pos = if pb_ok { positional_check(c.pkey, np, pbase) } else { false };
                return Ok(Ok((bits, pos)));
            },
            Ok(None) => {},
            Err(e) => { return Err(e); },
        }
    }
    if np < usize::MAX - 128 {
        return match part_pass_general_par(c, pat, workers, dispatch, Ghost(sv), Ghost(ps)) {
            Ok(Ok(bits)) => {
                let pos = if pb_ok { positional_check(c.pkey, np, pbase) } else { false };
                Ok(Ok((bits, pos)))
            },
            Ok(Err(p)) => Ok(Err(p)),
            Err(e) => Err(e),
        };
    }
    match part_pass_general(c, pat, Ghost(sv), Ghost(ps)) {
        Ok(bits) => {
            let pos = if pb_ok { positional_check(c.pkey, np, pbase) } else { false };
            Ok(Ok((bits, pos)))
        },
        Err(p) => Ok(Err(p)),
    }
}

/// Steps 3 and 4 of `query`: the groups (general lookups, else the serial general path) and the sorted rows.
fn groups_answer(c: &Cols, bits_a: Arc<Vec<u64>>, ppos: bool, pbase: i64, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<crate::gendb_entry::stores::StoresView>, Ghost(ps): Ghost<Seq<crate::spec::ast::Literal>>)
    -> (r: Result<Answer, QueryError>)
    requires
        cols_ok(*c, sv), bits_ok(bits_a@, sv, ps), likes_all_ok(sv, ps), 1 <= workers <= MAX_WORKERS, param_domain(ps),
        ppos ==> positional(pk(sv), pbase as int) && 0 <= pbase && pbase + c.np < i64::MAX,
        c.ns > 0, c.nn > 0, c.no > 0,
    ensures answer_meets(sv, ps, r),
{
    // 3. the groups: fast path, else the general path
    let (reps, rord) = nation_reps(c, workers, dispatch, Ghost(sv));
    let fast = match fast_groups2(c, bits_a.clone(), &reps, &rord, ppos, pbase, workers, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(x) => x,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    let es = match fast {
        Some(Fast::Es(es)) => es,
        Some(Fast::Cols(rc, ent)) => {
            proof {
                assert forall|db: Database| #[trigger] bound_db(sv, db) implies outcome_ok(db, query_spec_at(ps),
                    Ok::<Answer, QueryError>(Answer::Columns(rc))) by {
                    assert(likes_ok(sv, db, ps));
                    lemma_answer(sv, db, ps, ent@);
                }
            }
            return Ok(Answer::Columns(rc));
        },
        None => {
            match general_path(c, &*bits_a, &reps, Ghost(sv), Ghost(ps)) {
                GenOut::Entries(es) => es,
                GenOut::Over(a, y) => {
                    proof {
                        assert forall|db: Database| #[trigger] bound_db(sv, db) implies outcome_ok(db, query_spec_at(ps),
                            Ok::<Answer, QueryError>(Answer::Capacity)) by {
                            assert(likes_ok(sv, db, ps));
                            capacity::lemma_capacity(sv, db, ps, a as int, y as int);
                        }
                    }
                    return Ok(Answer::Capacity);
                },
            }
        },
    };
    // 4. the rows: as columns, else as rows
    match output_cols(c, &es, Ghost(sv), Ghost(ps)) {
        Some((rc, ent)) => {
            proof {
                assert forall|db: Database| #[trigger] bound_db(sv, db) implies outcome_ok(db, query_spec_at(ps),
                    Ok::<Answer, QueryError>(Answer::Columns(rc))) by {
                    assert(likes_ok(sv, db, ps));
                    lemma_answer(sv, db, ps, ent@);
                }
            }
            return Ok(Answer::Columns(rc));
        },
        None => {},
    }
    let (rows, ent) = output_rows(c, &es, Ghost(sv), Ghost(ps));
    proof {
        assert forall|db: Database| #[trigger] bound_db(sv, db) implies outcome_ok(db, query_spec_at(ps),
            Ok::<Answer, QueryError>(Answer::Rows(rows))) by {
            assert(likes_ok(sv, db, ps));
            lemma_answer(sv, db, ps, ent@);
        }
    }
    Ok(Answer::Rows(rows))
}

/// An empty table: no rows.
proof fn lemma_empty_answer(sv: crate::gendb_entry::stores::StoresView, ps: Seq<crate::spec::ast::Literal>, rows: Vec<Vec<crate::exec::value::EVal>>)
    requires
        rows@ == Seq::<Vec<crate::exec::value::EVal>>::empty(), param_domain(ps),
        n_p(sv) == 0 || n_s(sv) == 0 || n_l(sv) == 0 || n_ps(sv) == 0 || n_o(sv) == 0 || n_n(sv) == 0,
    ensures answer_meets(sv, ps, Ok::<Answer, QueryError>(Answer::Rows(rows))),
{
    assert(view_rows(rows@) =~= Seq::<Row>::empty());
    assert forall|db: Database| #[trigger] bound_db(sv, db) implies outcome_ok(db, query_spec_at(ps), Ok::<Answer, QueryError>(Answer::Rows(rows))) by {
        like_error::lemma_from_empty(sv, db);
        like_error::lemma_empty_outcome(sv, db, ps);
    }
}

/// A part name whose `LIKE` raises: the statement's error.
proof fn lemma_like_error_answer(sv: crate::gendb_entry::stores::StoresView, ps: Seq<crate::spec::ast::Literal>, p: int)
    requires 0 <= p < n_p(sv), !like_ok(pname(sv, p), pat_of(ps)), param_domain(ps),
        n_s(sv) > 0, n_l(sv) > 0, n_ps(sv) > 0, n_o(sv) > 0, n_n(sv) > 0,
    ensures answer_meets(sv, ps, Ok::<Answer, QueryError>(Answer::SqlError(SqlError::InvalidEscapeSequence))),
{
    assert forall|db: Database| #[trigger] bound_db(sv, db) implies outcome_ok(db, query_spec_at(ps),
        Ok::<Answer, QueryError>(Answer::SqlError(SqlError::InvalidEscapeSequence))) by {
        like_error::lemma_like_error_outcome(sv, db, ps, p);
    }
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
    let c = read_cols(stores, Ghost(sv));
    let pat: &'static [u8] = params.p0;
    assert(pat@ == pat_of(ps));
    query_cols(&c, pat, workers, dispatch, Ghost(sv), Ghost(ps))
}

/// `query` over the read columns.
fn query_cols(c: &Cols, pat: &'static [u8], workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<crate::gendb_entry::stores::StoresView>, Ghost(ps): Ghost<Seq<crate::spec::ast::Literal>>)
    -> (r: Result<Answer, QueryError>)
    requires cols_ok(*c, sv), pat@ == pat_of(ps), param_domain(ps), 1 <= workers <= MAX_WORKERS,
    ensures answer_meets(sv, ps, r),
{
    // 1. an empty table: FROM is empty, no rows
    if c.np == 0 || c.ns == 0 || c.nl == 0 || c.nps == 0 || c.no == 0 || c.nn == 0 {
        let rows: Vec<Vec<crate::exec::value::EVal>> = Vec::new();
        proof { lemma_empty_answer(sv, ps, rows); }
        return Ok(Answer::Rows(rows));
    }
    let np = c.np;
    let pbase = c.pkey[0];
    let pb_ok = 0 <= pbase && (pbase as i128) + (np as i128) < i64::MAX as i128 && np < 0x800_0000;
    // 2. the part bitmap
    let (bits, ppos) = match part_bits(c, pat, pbase, pb_ok, workers, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(Ok(x)) => x,
        Ok(Err(p)) => {
            proof { lemma_like_error_answer(sv, ps, p as int); }
            return Ok(Answer::SqlError(SqlError::InvalidEscapeSequence));
        },
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    assert(bits_ok(bits@, sv, ps) && likes_all_ok(sv, ps));
    let ghost bv = bits@;
    let bits_a = Arc::new(bits);
    assert(bits_a@ == bv);
    groups_answer(c, bits_a, ppos && pb_ok, pbase, workers, dispatch, Ghost(sv), Ghost(ps))
}

} // verus!
