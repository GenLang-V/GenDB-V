//! Index join step for few probe tuples whose key is not a typed column (e.g. a column of a materialized derived
//! table) against a new base input whose key column has a key index: per listed tuple, its key value is read once
//! (an integer; NULL matches nothing; other kinds give up), the index bucket of that value lists exactly the rows of
//! the new input with that key, and only those rows (candidates of the new input) are tested by the residuals. This
//! replaces hashing every candidate row of the new input when the probe side has a handful of tuples (a block
//! joining a large table with a filtered derived table on the table's key).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{
    JKey, KCol, hash_conj, tpos_ok, kc_int, xcol_ok, step_ok, shaped, good, lemma_restrict_good, cand_ok, lemma_cand_lt,
    lemma_good_shaped, unit_set, lemma_tpos_val, kcol_at, lemma_key_cand, lemma_good_conj, xfacts, setup_ok, scratch_ok,
    pairs_sound, probe_post, ltup, fill_scratch, id_done, xrange, prefix_of, lemma_shaped_ok, all_true_at, keys_true,
    lemma_extend_good, lemma_push_sound, lemma_listed_ext, keys_conj, mview, pairs_exact, ixpos_ok, typed_pos,
    col_index, ix_cost, mean_bucket, hash_cost, build_weight, lemma_ix_col, lemma_cands_lt, cand_flags, resid_list,
    row_done, lemma_row_done_ext, lemma_step_complete, list_exact, cands_ok, pairs_list, keys_ok, build_keys,
    lemma_skeys, mask_for, skey_buckets, join_step
};
use crate::agent::storage_access::key_indexes::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use std::sync::Arc;
use crate::agent::filters::scan_kernels::null_ids;
use crate::agent::relations::tuple_lists::{input_len_exec, lemma_input_len_bound, single_tuple};
use crate::agent::planning::subquery_conjunct_plans::{Subs, subs_ok};

verus! {

/// The index state of the step: key `kq` whose build position reads the integer column `bc` of the new input,
/// indexed by `ix`; `flags` marks the candidates of the new input.
pub open spec fn ixj_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    cy: Seq<u32>, kq: JKey, bc: KCol, ix: KIx, flags: Seq<bool>) -> bool {
    &&& hash_conj(env, pv, ms, jset, y, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int)
    &&& tpos_ok(env, kq.bp as int, bc, false)
    &&& kc_int(bc)
    &&& xcol_ok(ix, bc, input_len(db, &env.inputs@[y]) as int)
    &&& flags.len() == input_len(db, &env.inputs@[y])
    &&& forall|a: int| 0 <= a < flags.len() && #[trigger] flags[a] ==> exists|i: int| 0 <= i < cy.len() && cy[i] as int == a
    &&& forall|i: int| 0 <= i < cy.len() ==> (cy[i] as int) < flags.len() && #[trigger] flags[cy[i] as int]
}

/// A row of the new input that extends listed tuple `t` to a good tuple has the key value of `t` (an integer `x`)
/// in the indexed column, so the index bucket of `x` lists it; and it is flagged.
proof fn lemma_good_in_bucket<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, kq: JKey, bc: KCol, ix: KIx,
    flags: Seq<bool>, t: Seq<u32>, x: i64, id: u32)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        ixj_ok(db, env, pv, ms, jset, y, cy, kq, bc, ix, flags),
        shaped(db, env.inputs@, jset, t),
        env_row(db, env, t)[kq.pp as int] == Val::Int(x as int),
        good(db, env, pv, ms, jset.update(y, true), t.update(y, id)),
    ensures
        exists|p: int| kbounds(ix, x as int).0 <= p < kbounds(ix, x as int).1 && #[trigger] kix_row(ix, p) == id as int,
        flags[id as int],
{
    let n = env.inputs@.len();
    let t2 = t.update(y, id);
    let len = input_len(db, &env.inputs@[y]) as int;
    lemma_restrict_good(db, env, pv, ms, jset, y, t2);
    assert(t2[y] == id);
    assert(cand_ok(db, env, pv, ms, y, id));
    lemma_cand_lt(db, env, pv, ms, y, id);
    let i0 = choose|i: int| 0 <= i < cy.len() && cy[i] == id;
    assert(flags[cy[i0] as int]);
    let st = single_tuple(n, y, id);
    lemma_good_shaped(db, env, pv, ms, unit_set(n, y), st);
    assert(st[y] == id);
    assert(env.posmap@[kq.bp - env.ctx@.len()].0 == y);
    lemma_tpos_val(db, env, st, kq.bp as int, bc, false);
    let w = kcol_at(bc, id as int);
    assert(env_row(db, env, st)[kq.bp as int] == Val::Int(w as int));
    lemma_key_cand(db, env, pv, ms, jset, y, kq, t, id);
    lemma_good_conj(db, env, pv, ms, jset.update(y, true), t2, kq.h as int);
    assert(w as int == x as int);
    assert(xfacts(ix, bc, len, x as int));
    assert(0 <= id < len && kcol_at(bc, id as int) as int == x as int);
}

/// The key conjunct of `kq` is `True` on listed tuple `t` (probe value the integer `x`) extended by a candidate `id`
/// of the bucket of `x` (its key column value is `x`): the step need not evaluate it.
proof fn lemma_key_in_bucket<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, cy: Seq<u32>, kq: JKey, bc: KCol, ix: KIx, flags: Seq<bool>, t: Seq<u32>, x: i64, id: u32)
    requires
        setup_ok(db, env, pv, ms),
        jset.len() == env.inputs@.len(),
        0 <= y < env.inputs@.len(),
        !jset[y],
        ixj_ok(db, env, pv, ms, jset, y, cy, kq, bc, ix, flags),
        shaped(db, env.inputs@, jset, t),
        env_row(db, env, t)[kq.pp as int] == Val::Int(x as int),
        cand_ok(db, env, pv, ms, y, id),
        kcol_at(bc, id as int) as int == x as int,
    ensures
        conj_true(db, env, t.update(y, id), pv[kq.h as int]),
{
    let n = env.inputs@.len();
    let st = single_tuple(n, y, id);
    lemma_good_shaped(db, env, pv, ms, unit_set(n, y), st);
    assert(st[y] == id);
    assert(env.posmap@[kq.bp - env.ctx@.len()].0 == y);
    lemma_tpos_val(db, env, st, kq.bp as int, bc, false);
    assert(env_row(db, env, st)[kq.bp as int] == Val::Int(x as int));
    lemma_key_cand(db, env, pv, ms, jset, y, kq, t, id);
}

/// The good extensions of listed tuple `r` (all rows of the bucket of its key value that are candidates and on
/// which the residuals are `True`); `false`: a residual could not be evaluated or the key value is not an integer
/// or NULL.
#[verifier::spinoff_prover]
fn ix_probe<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, r: usize, y: usize, Ghost(cy): Ghost<Seq<u32>>,
    resid: &Vec<usize>, Ghost(ks): Ghost<Seq<JKey>>, kq: JKey, Ghost(bc): Ghost<KCol>, ix: &KIx, flags: &Vec<bool>,
    scratch: &mut Vec<u32>, src: &mut Vec<usize>, nid: &mut Vec<u32>) -> (ok: bool)
    requires
        subs_ok(db, env, conjs@, subs),
        ks == seq![kq],
        step_ok(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, cy, ks, resid@),
        ixj_ok(db, env, conj_views(conjs@), ms, jset@, y as int, cy, kq, bc, *ix, flags@),
        r < cnt,
        scratch_ok(old(scratch)@, jset@),
        pairs_sound(db, env, conj_views(conjs@), ms, jset@, ids@, y as int, old(src)@, old(nid)@),
        forall|i: int| 0 <= i < old(src)@.len() ==> (#[trigger] old(src)@[i]) < r,
    ensures
        scratch_ok(final(scratch)@, jset@),
        ok ==> probe_post(db, env, conj_views(conjs@), ms, jset@, ids@, y as int, old(src)@, old(nid)@, final(src)@,
            final(nid)@, r as int),
{
    let ghost pv = conj_views(conjs@);
    let ghost t = ltup(ids@, jset@, r as int);
    let ghost len = input_len(db, &env.inputs@[y as int]) as int;
    fill_scratch(jset, ids, cnt, r, scratch);
    proof {
        assert(good(db, env, pv, ms, jset@, t));
        lemma_good_shaped(db, env, pv, ms, jset@, t);
    }
    let ghost s0 = src@;
    let ghost n0 = nid@;
    let v = match read_col(env, scratch, kq.pp, Ghost(db)) {
        Some(v) => v,
        None => { return false; },
    };
    let x: i64 = match v {
        SVal::Int(x) => x,
        SVal::Null => {
            // NULL equals nothing: no extension is good
            proof {
                assert forall|id: u32| #[trigger] id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, id) by {
                    let t2 = t.update(y as int, id);
                    if good(db, env, pv, ms, jset@.update(y as int, true), t2) {
                        lemma_restrict_good(db, env, pv, ms, jset@, y as int, t2);
                        assert(t2[y as int] == id);
                        lemma_cand_lt(db, env, pv, ms, y as int, id);
                        let n = env.inputs@.len();
                        let st = single_tuple(n, y as int, id);
                        lemma_good_shaped(db, env, pv, ms, unit_set(n, y as int), st);
                        assert(st[y as int] == id);
                        lemma_tpos_val(db, env, st, kq.bp as int, bc, false);
                        lemma_key_cand(db, env, pv, ms, jset@, y as int, kq, t, id);
                        lemma_good_conj(db, env, pv, ms, jset@.update(y as int, true), t2, kq.h as int);
                    }
                }
            }
            return true;
        },
        _ => { return false; },
    };
    proof {
        assert(xfacts(*ix, bc, len, x as int));
    }
    let (b, e) = xrange(ix, x);
    let mut p: usize = b;
    while p < e
        invariant
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            ks == seq![kq],
            step_ok(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy, ks, resid@),
            ixj_ok(db, env, pv, ms, jset@, y as int, cy, kq, bc, *ix, flags@),
            env_row(db, env, t)[kq.pp as int] == Val::Int(x as int),
            len == input_len(db, &env.inputs@[y as int]) as int,
            xfacts(*ix, bc, len, x as int),
            (b as int, e as int) == kbounds(*ix, x as int),
            b <= p <= e,
            r < cnt,
            t == ltup(ids@, jset@, r as int),
            shaped(db, env.inputs@, jset@, t),
            scratch@ == t,
            scratch_ok(scratch@, jset@),
            forall|p2: int| b <= p2 < p ==>
                id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, #[trigger] kix_row(*ix, p2) as u32),
            pairs_sound(db, env, pv, ms, jset@, ids@, y as int, src@, nid@),
            prefix_of(s0, src@),
            prefix_of(n0, nid@),
            forall|i: int| 0 <= i < s0.len() ==> (#[trigger] s0[i]) < r,
            forall|i2: int| s0.len() <= i2 < src@.len() ==> #[trigger] src@[i2] == r,
            src@.len() == nid@.len(),
            p < e ==> forall|i2: int| s0.len() <= i2 < nid@.len() ==> (#[trigger] nid@[i2] as int) < kix_row(*ix, p as int),
        decreases e - p,
    {
        let ghost s1 = src@;
        let ghost n1 = nid@;
        let row = kix_row_exec(ix, p);
        let id = row as u32;
        proof {
            assert(0 <= kix_row(*ix, p as int) < len);
            assert(len < NULL_ID) by { lemma_input_len_bound(db, env, y as int); }
            assert(id as int == kix_row(*ix, p as int));
        }
        let ghost t2 = t.update(y as int, id);
        if flags[row] {
            proof {
                let i0 = choose|i: int| 0 <= i < cy.len() && cy[i] as int == row as int;
                assert(cy[i0] == id);
                assert(cand_ok(db, env, pv, ms, y as int, id));
                lemma_cand_lt(db, env, pv, ms, y as int, id);
                assert(shaped(db, env.inputs@, jset@.update(y as int, true), t2));
                lemma_shaped_ok(db, env.inputs@, jset@.update(y as int, true), t2);
            }
            scratch.set(y, id);
            proof { assert(scratch@ =~= t2); }
            // the key conjunct holds on every flagged row of the bucket; only the other residuals are evaluated
            let res = if resid.len() == 0 { Some(true) } else { all_true_at(env, conjs, subs, resid, scratch, Ghost(db)) };
            scratch.set(y, NULL_ID);
            proof { assert(scratch@ =~= t); }
            match res {
                None => { return false; },
                Some(all) => {
                    if all {
                        proof {
                            assert(kcol_at(bc, id as int) as int == x as int);
                            lemma_key_in_bucket(db, env, pv, ms, jset@, y as int, cy, kq, bc, *ix, flags@, t, x, id);
                            assert(ks[0] == kq);
                            assert(keys_true(db, env, pv, ks, t.update(y as int, id)));
                            lemma_extend_good(db, env, pv, ms, jset@, y as int, t, id, ks, resid@);
                            assert forall|i2: int| 0 <= i2 < s1.len() implies s1[i2] != r || n1[i2] != id by {
                                if i2 >= s0.len() {
                                    assert(s1[i2] == r);
                                    assert((n1[i2] as int) < kix_row(*ix, p as int));
                                } else {
                                    assert(s1[i2] == s0[i2]);
                                }
                            }
                            lemma_push_sound(db, env, pv, ms, jset@, ids@, y as int, s1, n1, r, id);
                        }
                        src.push(r);
                        nid.push(id);
                    } else {
                        proof {
                            if good(db, env, pv, ms, jset@.update(y as int, true), t2) {
                                assert forall|q: int| 0 <= q < resid@.len() implies #[trigger] conj_true(db, env, t2, pv[resid@[q] as int]) by {
                                    lemma_good_conj(db, env, pv, ms, jset@.update(y as int, true), t2, resid@[q] as int);
                                }
                            }
                        }
                    }
                },
            }
        } else {
            proof {
                if good(db, env, pv, ms, jset@.update(y as int, true), t2) {
                    lemma_restrict_good(db, env, pv, ms, jset@, y as int, t2);
                    assert(t2[y as int] == id);
                    let i0 = choose|i: int| 0 <= i < cy.len() && cy[i] == id;
                    assert(flags@[cy[i0] as int]);
                }
            }
        }
        proof {
            assert(id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, id));
            assert(prefix_of(s1, src@) && prefix_of(n1, nid@));
            assert forall|p2: int| b <= p2 < p + 1 implies
                id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, #[trigger] kix_row(*ix, p2) as u32) by {
                if p2 < p {
                    assert(id_done(db, env, pv, ms, jset@, ids@, y as int, s1, n1, r as int, kix_row(*ix, p2) as u32));
                    let tt = ltup(ids@, jset@, r as int).update(y as int, kix_row(*ix, p2) as u32);
                    if good(db, env, pv, ms, jset@.update(y as int, true), tt) {
                        lemma_listed_ext(ids@, jset@, y as int, s1, n1, src@, nid@, tt);
                    }
                }
            }
            if p + 1 < e {
                assert(kix_row(*ix, p as int) < kix_row(*ix, p + 1));
            }
            assert forall|i2: int| s0.len() <= i2 < src@.len() implies #[trigger] src@[i2] == r by {
                if i2 < s1.len() {
                    assert(src@[i2] == s1[i2]);
                }
            }
            if p + 1 < e {
                assert forall|i2: int| s0.len() <= i2 < nid@.len() implies (#[trigger] nid@[i2] as int) < kix_row(*ix, p + 1) by {
                    if i2 < n1.len() {
                        assert(nid@[i2] == n1[i2]);
                    } else {
                        assert(nid@[i2] == id);
                    }
                }
            }
        }
        p = p + 1;
    }
    proof {
        assert forall|id: u32| #[trigger] id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, id) by {
            let t2 = t.update(y as int, id);
            if good(db, env, pv, ms, jset@.update(y as int, true), t2) {
                lemma_good_in_bucket(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy, ks, resid@, kq, bc, *ix, flags@, t, x, id);
                let p2 = choose|p2: int| b <= p2 < e && #[trigger] kix_row(*ix, p2) == id as int;
                assert(kix_row(*ix, p2) as u32 == id);
                assert(id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, kix_row(*ix, p2) as u32));
            }
        }
    }
    true
}

/// One join step adding input `y` through the key index of its key column (`None`: not applicable or a value that
/// cannot be handled here; the caller then uses the hash step).
pub fn ix_step<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>, jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize,
    cy: &Vec<u32>, resid: &Vec<usize>, cks: &Vec<JKey>, workers: usize) -> (res: Option<(Vec<usize>, Vec<u32>)>)
    requires
        subs_ok(db, env, conjs@, subs),
        step_ok(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, cy@, Seq::<JKey>::empty(), resid@),
        keys_conj(env, conj_views(conjs@), ms, jset@, y as int, cks@),
        ms == mview(masks@),
        forall|j: int| 0 <= j < masks@.len() ==> (#[trigger] masks@[j])@.len() == jset@.len(),
    ensures
        res matches Some(p) ==> pairs_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, p.0@, p.1@),
{
    let ghost pv = conj_views(conjs@);
    // a key whose build column is an indexed integer column of the new input
    let mut sel: Option<(JKey, KCol, KIx)> = None;
    let mut k: usize = 0;
    while k < cks.len()
        invariant
            env_ok(env, db),
            k <= cks@.len(),
            keys_conj(env, pv, ms, jset@, y as int, cks@),
            sel matches Some((kq, bc, ix)) ==> hash_conj(env, pv, ms, jset@, y as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int)
                && tpos_ok(env, kq.bp as int, bc, false) && kc_int(bc) && ixpos_ok(env, kq.bp as int, ix),
        decreases cks@.len() - k,
    {
        if sel.is_none() {
            let kq = cks[k];
            proof {
                assert(hash_conj(env, pv, ms, jset@, y as int, cks@[k as int].h as int, cks@[k as int].pp as int,
                    cks@[k as int].bp as int, cks@[k as int].x as int));
            }
            match typed_pos(env, kq.bp, Ghost(db)) {
                Some((bc, false)) => match col_index(env, kq.bp, Ghost(db)) {
                    Some(ix) => { sel = Some((kq, bc, ix)); },
                    None => {},
                },
                _ => {},
            }
        }
        k = k + 1;
    }
    let (kq, bc, ix) = match sel {
        Some(s) => s,
        None => { return None; },
    };
    let ylen = input_len_exec(env, y, Ghost(db));
    // the planner's choice between an index and a hash step (`step_est`)
    let m = cy.len() as u64;
    if ix_cost(cnt as u64, mean_bucket(&ix, ylen as u64), m, ylen as u64) >= hash_cost(cnt as u64, m, build_weight(workers)) {
        return None;
    }
    proof {
        lemma_ix_col(db, env, kq.bp as int, bc, ix);
        assert(env.posmap@[kq.bp - env.ctx@.len()].0 == y);
        lemma_cands_lt(db, env, pv, ms, y as int, cy@);
    }
    let flags = cand_flags(cy, ylen);
    proof {
        assert(ixj_ok(db, env, pv, ms, jset@, y as int, cy@, kq, bc, ix, flags@));
    }
    // the step's key is `kq` (true on every row its bucket lists); the residuals are the other conjuncts
    let mut kv: Vec<JKey> = Vec::new();
    kv.push(kq);
    let ghost ks = kv@;
    let resid = resid_list(masks, jset, y, &kv);
    proof {
        assert(ks =~= seq![kq]);
        assert(keys_conj(env, pv, ms, jset@, y as int, ks)) by {
            assert forall|k2: int| 0 <= k2 < ks.len() implies #[trigger] hash_conj(env, pv, ms, jset@, y as int,
                ks[k2].h as int, ks[k2].pp as int, ks[k2].bp as int, ks[k2].x as int) by {
                assert(ks[k2] == kq);
            }
        }
        assert(step_ok(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy@, ks, resid@));
    }
    let resid = &resid;
    let n = jset.len();
    let mut scratch = null_ids(n);
    let mut src: Vec<usize> = Vec::new();
    let mut nid: Vec<u32> = Vec::new();
    let mut r: usize = 0;
    while r < cnt
        invariant
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            ks == seq![kq],
            step_ok(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy@, ks, resid@),
            ixj_ok(db, env, pv, ms, jset@, y as int, cy@, kq, bc, ix, flags@),
            r <= cnt,
            scratch_ok(scratch@, jset@),
            pairs_sound(db, env, pv, ms, jset@, ids@, y as int, src@, nid@),
            forall|i: int| 0 <= i < src@.len() ==> (#[trigger] src@[i]) < r,
            forall|r0: int| 0 <= r0 < r ==> #[trigger] row_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r0),
        decreases cnt - r,
    {
        let ghost s0 = src@;
        let ghost n0 = nid@;
        let ok = ix_probe(env, conjs, subs, Ghost(db), Ghost(ms), jset, ids, cnt, r, y, Ghost(cy@), resid, Ghost(ks), kq, Ghost(bc), &ix,
            &flags, &mut scratch, &mut src, &mut nid);
        if !ok {
            return None;
        }
        proof {
            assert forall|r0: int| 0 <= r0 < r + 1 implies #[trigger] row_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r0) by {
                if r0 < r {
                    lemma_row_done_ext(db, env, pv, ms, jset@, ids@, y as int, s0, n0, src@, nid@, r0);
                }
            }
            assert forall|i: int| 0 <= i < src@.len() implies (#[trigger] src@[i]) < r + 1 by {
                if i < s0.len() {
                    assert(src@[i] == s0[i]);
                }
            }
        }
        r = r + 1;
    }
    proof {
        lemma_step_complete(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy@, ks, resid@, src@, nid@);
    }
    Some((src, nid))
}

/// `ix_step` with the residuals of the step (every conjunct it makes applicable, the keys included).
pub fn ix_pairs<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>, jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize,
    cy: &Vec<u32>, cks: &Vec<JKey>, workers: usize) -> (res: Option<(Vec<usize>, Vec<u32>)>)
    requires
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        jset@.len() == env.inputs@.len(),
        list_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat),
        y < env.inputs@.len(),
        !jset@[y as int],
        cands_ok(db, env, conj_views(conjs@), ms, y as int, cy@),
        keys_conj(env, conj_views(conjs@), ms, jset@, y as int, cks@),
    ensures
        res matches Some(p) ==> pairs_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, p.0@, p.1@),
{
    if cnt == 0 || cy.len() == 0 {
        return None;
    }
    let eks: Vec<JKey> = Vec::new();
    proof {
        assert forall|j: int| 0 <= j < masks@.len() implies (#[trigger] masks@[j])@.len() == jset@.len() by {
            assert(ms[j] == masks@[j]@);
        }
    }
    let resid0 = resid_list(masks, jset, y, &eks);
    proof {
        assert(eks@ =~= Seq::<JKey>::empty());
    }
    ix_step(env, conjs, subs, Ghost(db), Ghost(ms), masks, jset, ids, cnt, y, cy, &resid0, cks, workers)
}

/// A join step adding input `y` on keys that are not integer columns of base inputs on both sides (`cks`): index
/// lookups of the listed tuples' key values when the new input's key column is indexed and that is cheaper
/// (`ix_pairs`), else a hash join on the hashable key values of the candidates `sv` of `y`; then the new list.
pub fn other_step<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>, jset: &Vec<bool>, ida: Arc<Vec<Vec<u32>>>, cnt: usize, y: usize,
    sv: Vec<u32>, cks: &Vec<JKey>, workers: usize, dispatch: &mut Dispatch) -> (res: Option<(Vec<Vec<u32>>, usize)>)
    requires
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        jset@.len() == env.inputs@.len(),
        list_exact(db, env, conj_views(conjs@), ms, jset@, (*ida)@, cnt as nat),
        y < env.inputs@.len(),
        !jset@[y as int],
        cands_ok(db, env, conj_views(conjs@), ms, y as int, sv@),
        keys_conj(env, conj_views(conjs@), ms, jset@, y as int, cks@),
    ensures
        res matches Some(o) ==> list_exact(db, env, conj_views(conjs@), ms, jset@.update(y as int, true), o.0@, o.1 as nat),
{
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let idr: &Vec<Vec<u32>> = &*ida;
    proof {
        assert forall|j: int| 0 <= j < masks@.len() implies (#[trigger] masks@[j])@.len() == jset@.len() by {
            assert(ms[j] == masks@[j]@);
        }
    }
    let msv = sv.len();
    proof { assert(cands_ok(db, env, pv, ms, y as int, sv@)); }
    let cy = &sv;
    // Few listed tuples against many candidates of a base input whose key column is indexed: index
    // lookups of the listed tuples' key values instead of hashing every candidate (few_probe_index_join).
    let ixr = ix_pairs(env, conjs, subs, Ghost(db), Ghost(ms), masks, jset, idr, cnt, y, cy, cks,
        workers);
    match ixr {
    Some((src, nid)) => pairs_list(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, src, nid, workers, dispatch),
    None => {
    // Keys typed on one side: a typed integer hash join on translated key values (typed_key_join).
    match crate::agent::joins::typed_key_join::mx_step(env, conjs, subs, Ghost(db), Ghost(ms), masks, jset, ida.clone(), cnt, y, cy, cks,
        workers, dispatch) {
        Some(r) => { return r; },
        None => {},
    }
    let mut ks: Vec<JKey> = Vec::new();
    let mut keys: Vec<Vec<SVal<'a>>> = Vec::new();
    let mut k: usize = 0;
    while k < cks.len()
        invariant
            env_ok(env, db),
            n == env.inputs@.len(),
            y < n,
            cands_ok(db, env, pv, ms, y as int, cy@),
            k <= cks@.len(),
            keys_conj(env, pv, ms, jset@, y as int, cks@),
            keys@.len() == ks@.len(),
            keys_conj(env, pv, ms, jset@, y as int, ks@),
            forall|k2: int| 0 <= k2 < keys@.len() ==> #[trigger] keys_ok(db, env, y as int, cy@, keys@[k2]@, ks@[k2].bp as int),
        decreases cks@.len() - k,
    {
        let kq = cks[k];
        proof {
            assert(hash_conj(env, pv, ms, jset@, y as int, cks@[k as int].h as int, cks@[k as int].pp as int,
                cks@[k as int].bp as int, cks@[k as int].x as int));
        }
        match build_keys(env, cy, y, kq.bp, Ghost(db), Ghost(pv), Ghost(ms)) {
            Some(kv) => {
                let ghost ks0 = ks@;
                let ghost keys0 = keys@;
                ks.push(kq);
                keys.push(kv);
                proof {
                    assert forall|k2: int| 0 <= k2 < ks@.len() implies #[trigger] hash_conj(env, pv, ms, jset@, y as int,
                        ks@[k2].h as int, ks@[k2].pp as int, ks@[k2].bp as int, ks@[k2].x as int) by {
                        if k2 < ks0.len() { assert(ks@[k2] == ks0[k2]); }
                    }
                    assert forall|k2: int| 0 <= k2 < keys@.len() implies #[trigger] keys_ok(db, env, y as int, cy@, keys@[k2]@, ks@[k2].bp as int) by {
                        if k2 < keys0.len() {
                            assert(keys@[k2] == keys0[k2]);
                            assert(ks@[k2] == ks0[k2]);
                        }
                    }
                }
            },
            None => {},
        }
        k = k + 1;
    }
    let hashed = ks.len() > 0;
    proof {
        lemma_skeys(db, env, y as int, cy@, ks@, keys@);
    }
    let resid2 = resid_list(masks, jset, y, &ks);
    proof {
        assert(step_ok(db, env, pv, ms, jset@, idr@, cnt as nat, y as int, cy@, ks@, resid2@));
    }
    if !hashed && msv != 0 && cnt > 100_000_000 / msv {
        return None;
    }
    let bmask = mask_for(msv);
    let bk = if hashed { skey_buckets(&keys, msv, bmask) } else { Vec::new() };
    let bka: Arc<Vec<u32>> = Arc::new(bk);
    let (head, next) = if hashed { crate::agent::joins::parallel_hash_table::build_table_par(&bka, bmask, workers, dispatch) } else { (Vec::new(), Vec::new()) };
    let bkr: &Vec<u32> = &*bka;
    match join_step(env, conjs, subs, Ghost(db), Ghost(ms), jset, idr, cnt, y, cy, &resid2, &ks, &keys,
        bkr, bmask, &head, &next) {
        Some((src, nid)) => pairs_list(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, src, nid, workers, dispatch),
        None => None,
    }
    },
    }
}

} // verus!
