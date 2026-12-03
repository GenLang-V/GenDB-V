//! TPC-H Q20 (potential part promotion) over the flat storages: the suppliers of nation `$3` that have, for some part
//! whose name matches `$1`, an availability above half of the quantity they shipped of it in the year from `$2`;
//! their names and addresses ordered by name.
//!
//! Plan of a call (`query`), every structure built inside the call:
//! 1. read the columns as whole stored parts (`cols`) and the stored-day window of `$2` (`params::date_window`);
//! 2. the part pass (`partpass`): the keys of the parts whose name matches `$1`, by parallel tasks: a byte test of
//!    the name for a `'lit%'` pattern (`common::like_prefix`), a substring search and a segment matcher for other
//!    patterns (`common::like_dp`), and no pass at all for a pattern of `%` only. Only a pattern with a dangling
//!    escape takes the serial verified `LIKE` on every name (which also finds a name whose `LIKE` raises: then the
//!    statement is the error 22025 when supplier, nation and partsupp are non-empty);
//! 3. the fast path (`fast`): a set of the part keys (`keys`: a bitmap when their span is small, else a hashed set)
//!    and a set of the keys of the suppliers of the nations named `$3`; parallel scan tasks (`scan`), each over a
//!    range of partsupp (its rows whose part matches) and a range of lineitem (per block of 64 rows, the rows in the
//!    date window whose part matches, recorded as part key, supplier key and quantity), both written into `nb` hashed
//!    part-key buckets (`bucket`, `common::buckets`: one bucket per worker, 64 in a serial call); then per bucket
//!    (`decide`) the bucket's partsupp rows of all tasks as local slots with a hash index over their key pairs, the
//!    bucket's records of all tasks summed into them and every row decided; the supplier keys of the qualifying rows
//!    (`supp`). Only when a size does not fit an index type (for example 2^28 keys in a hashed set, 2^30 slots in a
//!    bucket) the general path (`supp::supp_naive`) decides from the definitions, by a scan of lineitem per matching
//!    partsupp row;
//! 4. the output rows in the body's order (`out`): for each supplier with a nation row named `$3` holding its
//!    nation key (checked first) and a qualifying supplier key, its row; already in `ORDER BY s_name` order when the
//!    names do not decrease (checked), else sorted.
//!
//! Proof: the statement's meaning over every bound database is `normal::out_rows` (`den_body`, from the subqueries'
//! meanings `den_li`, `den_part`, `den_ps`) or the error 22025 (`den_body::lemma_body_err`); the phases compute
//! exactly its parts.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::order::*;
use crate::gendb_entry::{Answer, answer_meets, stores_ready, bound_db, outcome_ok};
use crate::gendb_entry::stores::Stores;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_entry::results::*;
use crate::gendb_params::Params;
use crate::query::{param_domain, query_spec_at, lemma_query_wf_at};
use crate::exec::value::EVal;
use crate::exec::ast::EOrderKey;
use crate::exec::relational::order::{sort_rows_exec, view_keys};
use crate::link::query::{view_rows, lemma_slice_all};
use crate::link::outcome::{lemma_outcome_sorted, lemma_outcome_err};

pub mod common;
pub mod tables;
pub mod ast;
pub mod params;
pub mod normal;
pub mod den_li;
pub mod den_part;
pub mod den_ps;
pub mod den_body;
pub mod cols;
pub mod partpass;
pub mod keys;
pub mod pspass;
pub mod slots;
pub mod linepass;
pub mod bucket;
pub mod scan;
pub mod agg;
pub mod decide;
pub mod supp;
pub mod out;
pub mod fast;
pub mod named;
pub mod psort;
pub mod nkey;
pub mod gather;
pub mod hpar;

use tables::*;
use params::*;
use normal::*;
use cols::*;
use partpass::*;
use keys::ints;
use pspass::keys_decide;
use supp::*;
use out::*;
use den_li::sizes_ok;
use common::like_prefix::{prefix_pattern, prefix_pattern_exec, prefix_lit};

verus! {

/// The statement's outcome over every bound database is the body's rows `out` (in the body's order, when the
/// names already ascend), or their sort.
proof fn lemma_rows_answer(sv: crate::gendb_entry::stores::StoresView, ps: Seq<Literal>, lo: int, hi: int, db: Database)
    requires
        bound_db(sv, db), model_ok(sv), sizes_ok(sv), param_domain(ps), win_ok(ps, lo, hi),
        likes_ok(sv, ps) || n_ps(sv) == 0 || n_s(sv) == 0 || n_n(sv) == 0,
    ensures
        crate::spec::order::denote_body(db, query_spec_at(ps)) == Ok::<Relation, SqlError>(out_rows(sv, ps, lo, hi)),
        sorted_by(ast::q_keys(), out_rows(sv, ps, lo, hi))
            ==> ordered_ok(db, query_spec_at(ps), Ok::<Relation, SqlError>(out_rows(sv, ps, lo, hi))),
        ordered_ok(db, query_spec_at(ps), Ok::<Relation, SqlError>(sort_rows(ast::q_keys(), out_rows(sv, ps, lo, hi)))),
{
    lemma_model(sv, db);
    ast::lemma_query_shape(ps);
    den_body::lemma_body_rows(db, sv, ps, lo, hi);
    let out = out_rows(sv, ps, lo, hi);
    let oq = query_spec_at(ps);
    if sorted_by(ast::q_keys(), out) {
        lemma_outcome_sorted(db, oq, out, out);
        lemma_slice_all(out);
    }
    lemma_query_wf_at(ps);
    crate::bridge::order::lemma_denote_top_ok(db, oq);
    lemma_slice_all(sort_rows(ast::q_keys(), out));
}

/// Any name-ordered permutation of the body's rows is an allowed outcome.
proof fn lemma_perm_answer(sv: crate::gendb_entry::stores::StoresView, ps: Seq<Literal>, lo: int, hi: int, db: Database, p: Seq<Row>)
    requires
        bound_db(sv, db), model_ok(sv), sizes_ok(sv), param_domain(ps), win_ok(ps, lo, hi),
        likes_ok(sv, ps) || n_ps(sv) == 0 || n_s(sv) == 0 || n_n(sv) == 0,
        p.to_multiset() == out_rows(sv, ps, lo, hi).to_multiset(), sorted_by(ast::q_keys(), p),
    ensures ordered_ok(db, query_spec_at(ps), Ok::<Relation, SqlError>(p)),
{
    lemma_rows_answer(sv, ps, lo, hi, db);
    ast::lemma_query_shape(ps);
    lemma_outcome_sorted(db, query_spec_at(ps), out_rows(sv, ps, lo, hi), p);
    lemma_slice_all(p);
}

/// A match-all pattern: the part keys are the matching keys, and (foreign keys) every part key of lineitem and
/// partsupp is one of them.
proof fn lemma_kall(sv: crate::gendb_entry::stores::StoresView, ps: Seq<Literal>, db: Database)
    requires bound_db(sv, db), likes_ok(sv, ps), forall|p: int| 0 <= p < n_p(sv) ==> #[trigger] pmatch(sv, ps, p),
    ensures keys_decide(ints(pk(sv)), sv, ps), pspass::kall_ok(ints(pk(sv)), sv),
{
    let ks = ints(pk(sv));
    lemma_fks(sv, db);
    assert forall|v: int| #[trigger] ks.contains(v) == in_part(sv, ps, v) by {
        if ks.contains(v) {
            let p = choose|p: int| 0 <= p < ks.len() && ks[p] == v;
            assert(pk(sv)[p] as int == v && pmatch(sv, ps, p));
        }
        if in_part(sv, ps, v) {
            let p = choose|p: int| 0 <= p < n_p(sv) && #[trigger] pk(sv)[p] as int == v && pmatch(sv, ps, p);
            assert(ks[p] == v);
        }
    }
    assert forall|q: int| 0 <= q < n_ps(sv) implies #[trigger] ks.contains(pspk(sv)[q] as int) by {
        assert(is_pk(sv, pspk(sv)[q]));
        let p = choose|p: int| 0 <= p < n_p(sv) && #[trigger] pk(sv)[p] == pspk(sv)[q];
        assert(ks[p] == pspk(sv)[q] as int);
    }
    assert forall|l: int| 0 <= l < n_l(sv) implies #[trigger] ks.contains(lpk(sv)[l] as int) by {
        assert(is_ps_pair(sv, lpk(sv)[l], lsk(sv)[l]));
        let q = choose|q: int| 0 <= q < n_ps(sv) && #[trigger] pspk(sv)[q] == lpk(sv)[l] && pssk(sv)[q] == lsk(sv)[l];
        assert(is_pk(sv, pspk(sv)[q]));
        let p = choose|p: int| 0 <= p < n_p(sv) && #[trigger] pk(sv)[p] == pspk(sv)[q];
        assert(ks[p] == lpk(sv)[l] as int);
    }
}

/// The total of the part pass's per-task key counts.
fn pkey_count(parts: &Vec<named::PassOut>, nt: usize) -> usize {
    let mut n: usize = 0;
    let mut j: usize = 0;
    while j < nt && j < parts.len()
        invariant j <= parts@.len(),
        decreases parts@.len() - j,
    {
        let k = (parts[j].0).1;
        n = if n > usize::MAX - k { usize::MAX } else { n + k };
        j = j + 1;
    }
    n
}


/// The answer's rows: the columns when the names ascend, else the columns in name order (or, when a size would
/// not fit, the sorted rows).
fn answer_of(rc: ResultColumns, workers: usize, dispatch: &mut Dispatch, Ghost(out): Ghost<Seq<Row>>) -> (r: Answer)
    requires out_ok(rc, out), 1 <= workers <= MAX_WORKERS,
    ensures
        r matches Answer::Columns(c) ==> columns_wf(c) && columns_view(c).to_multiset() == out.to_multiset()
            && sorted_by(ast::q_keys(), columns_view(c)),
        r matches Answer::Rows(rows) ==> view_rows(rows@) == sort_rows(ast::q_keys(), out),
        r is Columns || r is Rows,
{
    if names_sorted(&rc, Ghost(out)) {
        Answer::Columns(rc)
    } else if workers > 1 && rc.rows >= PAR_SORT_MIN {
        // the columns move into the parallel sort
        match sort_output_owned(rc, workers, dispatch, Ghost(out)) {
            Ok((rc2, _)) => Answer::Columns(rc2),
            Err(rc0) => rows_answer(&rc0, Ghost(out)),
        }
    } else {
        match sort_output(&rc, workers, dispatch, Ghost(out)) {
            Some((rc2, _)) => Answer::Columns(rc2),
            None => rows_answer(&rc, Ghost(out)),
        }
    }
}

/// The answer as sorted rows (when a size does not fit the column sort).
fn rows_answer(rc: &ResultColumns, Ghost(out): Ghost<Seq<Row>>) -> (r: Answer)
    requires out_ok(*rc, out),
    ensures r matches Answer::Rows(rows) && view_rows(rows@) == sort_rows(ast::q_keys(), out),
{
    let rows = rows_of(rc, Ghost(out));
    let mut keys: Vec<EOrderKey> = Vec::new();
    keys.push(EOrderKey { col: 0, desc: false, nulls_first: false });
    proof { assert(view_keys(keys@) =~= ast::q_keys()); }
    let sorted = sort_rows_exec(&keys, rows);
    Answer::Rows(sorted)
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
        lemma_model(sv, db0);
        lemma_param(ps);
    }
    let c = read_cols(stores, Ghost(sv));
    proof { assert(sizes_ok(sv)); }
    let (dlo, dhi) = date_window(params);
    let ghost (lo, hi) = (dlo as int, dhi as int);
    // 2. the nation rows named $3, and the source of their supplier rows (found by the part pass's tasks)
    let ma = nation_rows(&c, params.p2, Ghost(sv), Ghost(ps));
    let nix0 = nation_index(&c, &ma, false, Ghost(sv), Ghost(ps));
    let nsrc = named::named_src(&c, &ma, &nix0, Ghost(sv), Ghost(ps));
    let mut fro0: Option<named::Named> = None;
    // 3. the part keys (none for a match-all pattern: every part key is then a match)
    let pat = params.p0;
    let kall = match_all(pat, Ghost(sv), Ghost(ps));
    let pkx: PKeys = if kall {
        PKeys { keys: Vec::new(), kb: None, parts: std::sync::Arc::new(Vec::new()), nt: 0, np: 0, sample: Vec::new() }
    } else if prefix_pattern_exec(pat) {
        let lit = copy_bytes(pat, 0, pat.len() - 1);
        proof {
            assert(lit@ == prefix_lit(pat_of(ps)));
        }
        match part_keys_fast(&c, lit, &nsrc, workers, dispatch, Ghost(sv), Ghost(ps)) {
            Ok((k, f)) => {
                fro0 = f;
                proof {
                    assert forall|p: int| 0 <= p < n_p(sv) implies like_ok(#[trigger] pname(sv, p), pat_of(ps)) by {
                        lemma_pmatch_prefix(sv, ps, p);
                    }
                }
                k
            },
            Err(e) => { return Err(QueryError::WorkerFailed(e)); },
        }
    } else {
        let par = match part_keys_par(&c, pat, &nsrc, workers, dispatch, Ghost(sv), Ghost(ps)) {
            Ok(x) => x,
            Err(e) => { return Err(QueryError::WorkerFailed(e)); },
        };
        match par {
            Some((k, f)) => {
                fro0 = f;
                k
            },
            None => match part_keys_general(&c, pat, Ghost(sv), Ghost(ps)) {
            Ok(k) => PKeys { keys: k, kb: None, parts: std::sync::Arc::new(Vec::new()), nt: 0, np: 0, sample: Vec::new() },
            Err(()) => {
                if c.nps > 0 && c.ns > 0 && c.nn > 0 {
                    // a part name's LIKE raises: the statement is that error
                    proof {
                        assert forall|db: Database| #[trigger] bound_db(sv, db) implies outcome_ok(db, query_spec_at(ps),
                            Ok::<Answer, QueryError>(Answer::SqlError(SqlError::InvalidEscapeSequence))) by {
                            lemma_model(sv, db);
                            ast::lemma_query_shape(ps);
                            den_body::lemma_body_err(db, sv, ps);
                            lemma_outcome_err(db, query_spec_at(ps), SqlError::InvalidEscapeSequence);
                        }
                    }
                    return Ok(Answer::SqlError(SqlError::InvalidEscapeSequence));
                }
                // some of supplier, nation, partsupp is empty: no rows
                let rows: Vec<Vec<EVal>> = Vec::new();
                proof {
                    den_body::lemma_out_rows_empty(sv, ps, lo, hi);
                    assert(view_rows(rows@) =~= Seq::<Row>::empty());
                    assert forall|db: Database| #[trigger] bound_db(sv, db) implies outcome_ok(db, query_spec_at(ps),
                        Ok::<Answer, QueryError>(Answer::Rows(rows))) by {
                        lemma_rows_answer(sv, ps, lo, hi, db);
                        assert(sorted_by(ast::q_keys(), Seq::<Row>::empty()));
                    }
                }
                return Ok(Answer::Rows(rows));
            },
        }
        }
    };
    let ghost all = pkeys(sv, ps, 0, n_p(sv) as int);
    let ghost ks = if kall { ints(pk(sv)) } else { all };
    proof {
        if kall {
            lemma_kall(sv, ps, db0);
        } else {
            assert forall|v: int| #[trigger] all.contains(v) == in_part(sv, ps, v) by {
                lemma_pkeys_in_part(sv, ps, v);
            }
            if pkx.kb is None {
                assert(ints(pkx.keys@) =~= all);
            }
        }
        assert(keys_decide(ks, sv, ps));
    }
    // 4. the named supplier rows (on their own when the part pass did not find them), then the qualifying supplier
    // keys (decided for the suppliers of the nations named $3)
    let fro = match fro0 {
        Some(nm) => Some(nm),
        None => match &nsrc {
            Some(src) => match named::named_rows(src, workers, dispatch, Ghost(sv), Ghost(ps)) {
                Ok(nm) => Some(nm),
                Err(e) => { return Err(QueryError::WorkerFailed(e)); },
            },
            None => None,
        },
    };
    // the output probes each supplier's nation only when the named rows are not at hand
    let nix = if fro.is_none() { nation_index(&c, &ma, true, Ghost(sv), Ghost(ps)) } else { nix0 };
    let PKeys { keys, kb: kb0, parts, nt: pnt, np: pnp, sample: psample } = pkx;
    let listed = kb0.is_none();
    // the count of the matching part keys (a size for a heuristic of the scan)
    proof { lemma_fks(sv, db0); }
    let npk = if listed { keys.len() } else { pkey_count(&*parts, pnt) };
    let ss = match fast::fast_supp(&c, &keys, kb0, npk, &psample, kall, Ghost(ks), &ma, &fro, dlo, dhi, workers, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(Some(s)) => s,
        Ok(None) => {
            if kall {
                let allk = all_part_keys(&c, Ghost(sv));
                supp_naive(&c, &allk, dlo, dhi, Ghost(sv), Ghost(ps))
            } else if listed {
                supp_naive(&c, &keys, dlo, dhi, Ghost(sv), Ghost(ps))
            } else {
                // the bitmap came from the part pass's lists: join them now
                let jk = join_keys(&*parts, pnp, pnt, Ghost(sv), Ghost(ps));
                proof { assert(ints(jk@) =~= all); }
                supp_naive(&c, &jk, dlo, dhi, Ghost(sv), Ghost(ps))
            }
        },
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    // 5. the output rows
    let ss_a = std::sync::Arc::new(ss);
    let rc = build_output(&c, &ss_a, &ma, &nix, &fro, dispatch, Ghost(sv), Ghost(ps), Ghost(lo), Ghost(hi));
    let ghost out = out_rows(sv, ps, lo, hi);
    let answer = answer_of(rc, workers, dispatch, Ghost(out));
    proof {
        assert forall|db: Database| #[trigger] bound_db(sv, db) implies outcome_ok(db, query_spec_at(ps),
            Ok::<Answer, QueryError>(answer)) by {
            lemma_rows_answer(sv, ps, lo, hi, db);
            match answer {
                Answer::Columns(cc) => { lemma_perm_answer(sv, ps, lo, hi, db, columns_view(cc)); },
                _ => {},
            }
        }
    }
    Ok(answer)
}

} // verus!
