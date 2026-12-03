//! Subquery conjuncts of a one-input FROM block's filter checked in batch. In `from_block::filter_kern` the conjuncts
//! the scan kernels do not take are checked tuple by tuple on the kernel candidates (the scan phase). When the block
//! has one input, a candidate's single tuple is a full tuple, so its conjuncts planned as lazy EXISTS / NOT EXISTS
//! scans with a typed form (`subquery_conjunct_plans::SubEntry::IxSemi`, `batched_subquery_conjuncts::typed_job`) can be answered for every candidate at
//! once on worker tasks (`batched_join_residuals::run_multi`, one pass over the candidates). `batch_phase` moves those conjuncts
//! from the scan phase's list to the kernel list and keeps the candidates on which they are `True` (the kernel
//! phase's outcome, `from_block::phase_ok`, for the new split); the scan phase checks the rest.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{in_prefix, phase_ok, kern_cands};
use crate::agent::joins::from_block::split_ok;
use crate::agent::subqueries::batched::batched_subquery_conjuncts::{all_full, SemiJob, job_has, typed_job, job_answers};
use crate::agent::subqueries::batched::batched_join_residuals::{BATCH_MIN, jobs_wf, jobs_ok, job_ok, run_multi, has_typed_semi};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::filters::scan_kernels::incr;
use crate::agent::subqueries::batched::batched_scalar_comparisons::marked_true;
use crate::agent::relations::tuple_lists::single_tuple;
use crate::agent::planning::subquery_conjunct_plans::{SubEntry, Subs, subs_ok};

verus! {

pub open spec fn in_pick(l: Seq<usize>, pl: Seq<bool>, want: bool, n: int, v: usize) -> bool {
    exists|x: int| 0 <= x < n && x < l.len() && pl[x] == want && #[trigger] l[x] == v
}

fn pick_list(l: &Vec<usize>, pl: &Vec<bool>, want: bool) -> (r: Vec<usize>)
    requires pl@.len() == l@.len(),
    ensures
        forall|z: int| 0 <= z < r@.len() ==> in_pick(l@, pl@, want, l@.len() as int, #[trigger] r@[z]),
        forall|x: int| 0 <= x < l@.len() && pl@[x] == want ==> #[trigger] in_prefix(r@, r@.len() as int, l@[x]),
{
    let nl = l.len();
    let mut r: Vec<usize> = Vec::new();
    let mut x: usize = 0;
    while x < nl
        invariant
            nl == l@.len(),
            pl@.len() == nl,
            x <= nl,
            forall|z: int| 0 <= z < r@.len() ==> in_pick(l@, pl@, want, x as int, #[trigger] r@[z]),
            forall|x2: int| 0 <= x2 < x && pl@[x2] == want ==> #[trigger] in_prefix(r@, r@.len() as int, l@[x2]),
        decreases nl - x,
    {
        let ghost r0 = r@;
        if pl[x] == want {
            r.push(l[x]);
            proof {
                assert forall|z: int| 0 <= z < r@.len() implies in_pick(l@, pl@, want, x as int + 1, #[trigger] r@[z]) by {
                    if z < r0.len() {
                        assert(r@[z] == r0[z]);
                        assert(in_pick(l@, pl@, want, x as int, r0[z]));
                        let x2 = choose|x2: int| 0 <= x2 < x && x2 < l@.len() && pl@[x2] == want && #[trigger] l@[x2] == r0[z];
                        assert(l@[x2] == r@[z]);
                    } else {
                        assert(r@[z] == l@[x as int]);
                    }
                }
                assert forall|x2: int| 0 <= x2 < x + 1 && pl@[x2] == want implies #[trigger] in_prefix(r@, r@.len() as int, l@[x2]) by {
                    if x2 < x {
                        assert(in_prefix(r0, r0.len() as int, l@[x2]));
                        let z = choose|z: int| 0 <= z < r0.len() as int && z < r0.len() && r0[z] == l@[x2];
                        assert(r@[z] == l@[x2]);
                    } else {
                        assert(r@[r0.len() as int] == l@[x2]);
                    }
                }
            }
        } else {
            proof {
                assert forall|z: int| 0 <= z < r@.len() implies in_pick(l@, pl@, want, x as int + 1, #[trigger] r@[z]) by {
                    assert(in_pick(l@, pl@, want, x as int, r@[z]));
                    let x2 = choose|x2: int| 0 <= x2 < x && x2 < l@.len() && pl@[x2] == want && #[trigger] l@[x2] == r@[z];
                }
            }
        }
        x = x + 1;
    }
    r
}

/// The job answers of the conjuncts `rl[x]` marked in `pl` on the candidates (`m[i]`: every one is `True` on the
/// single tuple of `c[i]`); `None`: no conjunct answered, or a failed worker task. The candidates come back as the
/// third component.
fn batch_answers<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, k: usize, len: usize,
    rl: &Vec<usize>, c: Vec<u32>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: (Option<(Vec<bool>, Vec<bool>)>, Vec<u32>))
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        env.inputs@.len() == 1,
        k == 0,
        len == input_len(db, &env.inputs@[0]),
        forall|i: int| 0 <= i < c@.len() ==> (#[trigger] c@[i] as int) < len,
        forall|x: int| 0 <= x < rl@.len() ==> (#[trigger] rl@[x]) < conjs@.len(),
        1 <= workers <= MAX_WORKERS,
    ensures
        r.1@ == c@,
        r.0 matches Some((m, pl)) ==> {
            &&& m@.len() == c@.len()
            &&& pl@.len() == rl@.len()
            &&& forall|i: int| 0 <= i < c@.len() ==> #[trigger] m@[i]
                    == marked_true(db, env, conj_views(conjs@), rl@, pl@, single_tuple(1, 0, c@[i]))
        },
{
    let ghost pv = conj_views(conjs@);
    let ghost cv = c@;
    let n = c.len();
    let nr = rl.len();
    let mut ids: Vec<Vec<u32>> = Vec::new();
    ids.push(c);
    let rs = RowSet { n, ids };
    proof {
        assert(rs.ids@[0]@ == cv);
        assert forall|i: int| 0 <= i < n implies #[trigger] src_tuple(&rs, i) == single_tuple(1, 0, cv[i]) by {
            assert(src_tuple(&rs, i) =~= single_tuple(1, 0, cv[i]));
        }
        assert forall|i: int| 0 <= i < n implies #[trigger] full_tuple(db, env.inputs@, src_tuple(&rs, i)) by {
            assert(src_tuple(&rs, i) == single_tuple(1, 0, cv[i]));
            assert forall|k2: int| 0 <= k2 < env.inputs@.len() implies #[trigger] src_tuple(&rs, i)[k2] < input_len(db, &env.inputs@[k2]) by {
                assert(k2 == 0);
            }
        }
        assert forall|i: int| 0 <= i < n implies tuple_ok(db, env.inputs@, #[trigger] src_tuple(&rs, i)) by {
            assert(full_tuple(db, env.inputs@, src_tuple(&rs, i)));
        }
        assert(rowset_wf(db, env.inputs@, &rs));
        assert(all_full(db, env.inputs@, &rs));
    }
    let mut jobs: Vec<SemiJob> = Vec::new();
    let mut colss: Vec<Vec<Vec<u32>>> = Vec::new();
    let ghost mut ts: Seq<int> = Seq::empty();
    let ghost mut kcs: Seq<int> = Seq::empty();
    let mut xs: Vec<usize> = Vec::new();
    let mut pl: Vec<bool> = Vec::with_capacity(nr);
    let mut x: usize = 0;
    while x < nr
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            forall|x: int| 0 <= x < rl@.len() ==> (#[trigger] rl@[x]) < conjs@.len(),
            rowset_wf(db, env.inputs@, &rs),
            all_full(db, env.inputs@, &rs),
            rs.n == n,
            nr == rl@.len(),
            x <= nr,
            pl@.len() == x,
            jobs_wf(db, jobs@, colss@, ts, kcs, rs.n as nat),
            xs@.len() == jobs@.len(),
            forall|q: int| 0 <= q < jobs@.len() ==> (#[trigger] xs@[q]) < x && pl@[xs@[q] as int]
                && job_answers(db, env, &rs, jobs@[q], colss@[q]@, pv[rl@[xs@[q] as int] as int]),
            forall|x2: int| 0 <= x2 < x && #[trigger] pl@[x2] ==> exists|q: int| 0 <= q < xs@.len() && #[trigger] xs@[q] == x2,
        decreases nr - x,
    {
        let j = rl[x];
        let typed = match &subs.entries[j] {
            SubEntry::IxSemi { sc, .. } => sc.ty.is_some(),
            _ => false,
        };
        let tj = if typed { typed_job(env, conjs, subs, j, &rs, Ghost(db)) } else { None };
        let ghost pl0 = pl@;
        let ghost xs0 = xs@;
        let ghost j0 = jobs@;
        let ghost c0 = colss@;
        let ghost ts0 = ts;
        let ghost kcs0 = kcs;
        match tj {
            Some((job, cols, tg, kg)) => {
                proof {
                    assert(pv[j as int] == view_pred(*conjs@[j as int]));
                }
                jobs.push(job);
                colss.push(cols);
                xs.push(x);
                pl.push(true);
                proof {
                    ts = ts.push(tg@);
                    kcs = kcs.push(kg@);
                    assert forall|q: int| 0 <= q < jobs@.len() implies crate::agent::subqueries::batched::batched_subquery_conjuncts::job_wf(db, #[trigger] jobs@[q], ts[q], kcs[q], colss@[q]@, rs.n as nat) by {
                        if q < j0.len() {
                            assert(jobs@[q] == j0[q] && ts[q] == ts0[q] && kcs[q] == kcs0[q] && colss@[q] == c0[q]);
                        }
                    }
                    assert forall|q: int| 0 <= q < jobs@.len() implies (#[trigger] xs@[q]) < x + 1 && pl@[xs@[q] as int]
                        && job_answers(db, env, &rs, jobs@[q], colss@[q]@, pv[rl@[xs@[q] as int] as int]) by {
                        if q < j0.len() {
                            assert(xs@[q] == xs0[q] && jobs@[q] == j0[q] && colss@[q] == c0[q]);
                            assert(pl@[xs0[q] as int] == pl0[xs0[q] as int]);
                        }
                    }
                    assert forall|x2: int| 0 <= x2 < x + 1 && #[trigger] pl@[x2] implies exists|q: int| 0 <= q < xs@.len() && #[trigger] xs@[q] == x2 by {
                        if x2 < x {
                            assert(pl0[x2]);
                            let q = choose|q: int| 0 <= q < xs0.len() && #[trigger] xs0[q] == x2;
                            assert(xs@[q] == x2);
                        } else {
                            assert(xs@[xs0.len() as int] == x2);
                        }
                    }
                }
            },
            None => {
                pl.push(false);
                proof {
                    assert forall|q: int| 0 <= q < jobs@.len() implies (#[trigger] xs@[q]) < x + 1 && pl@[xs@[q] as int]
                        && job_answers(db, env, &rs, jobs@[q], colss@[q]@, pv[rl@[xs@[q] as int] as int]) by {
                        assert(pl@[xs@[q] as int] == pl0[xs@[q] as int]);
                    }
                    assert forall|x2: int| 0 <= x2 < x + 1 && #[trigger] pl@[x2] implies exists|q: int| 0 <= q < xs@.len() && #[trigger] xs@[q] == x2 by {
                        assert(x2 < x);
                        assert(pl0[x2]);
                    }
                }
            },
        }
        x = x + 1;
    }
    let ghost jg = jobs@;
    let ghost cg = colss@;
    let nsemi = jobs.len();
    let m0: Option<Vec<bool>> = if nsemi == 0 {
        Some(vec![true; n])
    } else {
        run_multi(jobs, colss, n, workers, dispatch, Ghost(db), Ghost(ts), Ghost(kcs))
    };
    proof {
        match &m0 {
            Some(mv) => {
                assert forall|i: int| 0 <= i < n implies #[trigger] mv@[i]
                    == marked_true(db, env, pv, rl@, pl@, single_tuple(1, 0, cv[i])) by {
                    let t = single_tuple(1, 0, cv[i]);
                    assert(src_tuple(&rs, i) == t);
                    if nsemi == 0 {
                        assert(mv@[i]);
                        assert forall|x2: int| 0 <= x2 < pl@.len() && #[trigger] pl@[x2] implies conj_true(db, env, t, pv[rl@[x2] as int]) by {
                            let q2 = choose|q2: int| 0 <= q2 < xs@.len() && #[trigger] xs@[q2] == x2;
                        }
                    } else if jobs_ok(jg, cg, i) {
                        assert forall|x2: int| 0 <= x2 < pl@.len() && #[trigger] pl@[x2] implies conj_true(db, env, t, pv[rl@[x2] as int]) by {
                            let q2 = choose|q2: int| 0 <= q2 < xs@.len() && #[trigger] xs@[q2] == x2;
                            assert(job_ok(jg[q2], cg[q2]@, i));
                            assert(job_answers(db, env, &rs, jg[q2], cg[q2]@, pv[rl@[xs@[q2] as int] as int]));
                            assert(job_has(jg[q2], cg[q2]@, i) != jg[q2].neg);
                        }
                    }
                    if marked_true(db, env, pv, rl@, pl@, t) {
                        assert forall|q2: int| 0 <= q2 < jg.len() implies #[trigger] job_ok(jg[q2], cg[q2]@, i) by {
                            assert(pl@[xs@[q2] as int]);
                            assert(conj_true(db, env, t, pv[rl@[xs@[q2] as int] as int]));
                            assert(job_answers(db, env, &rs, jg[q2], cg[q2]@, pv[rl@[xs@[q2] as int] as int]));
                            assert(job_has(jg[q2], cg[q2]@, i) != jg[q2].neg);
                        }
                    }
                }
            },
            None => {},
        }
    }
    // The comparisons with precomputed scalars, answered in batch too.
    let m: Option<(Vec<bool>, Vec<bool>)> = match m0 {
        Some(mv) => {
            proof {
                assert forall|i: int| 0 <= i < rs.n implies #[trigger] mv@[i]
                    == crate::agent::subqueries::batched::batched_scalar_comparisons::marked_true(db, env, pv, rl@, pl@, src_tuple(&rs, i)) by {
                    assert(src_tuple(&rs, i) == single_tuple(1, 0, cv[i]));
                }
            }
            let (m2, pl2) = crate::agent::subqueries::batched::batched_scalar_comparisons::agg_phase(env, conjs, subs, &rs, rl, mv, pl, workers, dispatch, Ghost(db));
            if crate::agent::subqueries::batched::batched_scalar_comparisons::any_true(&pl2) {
                proof {
                    assert forall|i: int| 0 <= i < n implies #[trigger] m2@[i]
                        == marked_true(db, env, pv, rl@, pl2@, single_tuple(1, 0, cv[i])) by {
                        assert(src_tuple(&rs, i) == single_tuple(1, 0, cv[i]));
                        assert(m2@[i] == crate::agent::subqueries::batched::batched_scalar_comparisons::marked_true(db, env, pv, rl@, pl2@, src_tuple(&rs, i)));
                    }
                }
                Some((m2, pl2))
            } else {
                None
            }
        },
        None => None,
    };
    let RowSet { n: _, ids: mut ids } = rs;
    proof { assert(ids@.len() == 1); }
    let c = ids.pop().unwrap();
    (m, c)
}

pub open spec fn in_marked(c: Seq<u32>, m: Seq<bool>, v: u32) -> bool {
    exists|i: int| 0 <= i < c.len() && m[i] && #[trigger] c[i] == v
}

fn keep_marked(c: &Vec<u32>, m: &Vec<bool>) -> (r: Vec<u32>)
    requires
        m@.len() == c@.len(),
        forall|i1: int, i2: int| 0 <= i1 < i2 < c@.len() ==> #[trigger] c@[i1] < #[trigger] c@[i2],
    ensures
        forall|z1: int, z2: int| 0 <= z1 < z2 < r@.len() ==> #[trigger] r@[z1] < #[trigger] r@[z2],
        forall|z: int| 0 <= z < r@.len() ==> #[trigger] in_marked(c@, m@, r@[z]),
        forall|i: int| 0 <= i < c@.len() && #[trigger] m@[i] ==> r@.contains(c@[i]),
{
    let n = c.len();
    let mut r: Vec<u32> = Vec::new();
    let ghost mut from: Seq<int> = Seq::empty();
    let mut i: usize = 0;
    while i < n
        invariant
            n == c@.len(),
            m@.len() == n,
            forall|i1: int, i2: int| 0 <= i1 < i2 < c@.len() ==> #[trigger] c@[i1] < #[trigger] c@[i2],
            i <= n,
            from.len() == r@.len(),
            forall|z: int| 0 <= z < from.len() ==> 0 <= #[trigger] from[z] < i && m@[from[z]] && r@[z] == c@[from[z]],
            forall|z1: int, z2: int| 0 <= z1 < z2 < from.len() ==> #[trigger] from[z1] < #[trigger] from[z2],
            forall|i2: int| 0 <= i2 < i && #[trigger] m@[i2] ==> r@.contains(c@[i2]),
        decreases n - i,
    {
        if m[i] {
            let ghost r0 = r@;
            let ghost f0 = from;
            r.push(c[i]);
            proof {
                from = from.push(i as int);
                assert forall|z: int| 0 <= z < from.len() implies 0 <= #[trigger] from[z] < i + 1 && m@[from[z]] && r@[z] == c@[from[z]] by {
                    if z < f0.len() { assert(from[z] == f0[z] && r@[z] == r0[z]); }
                }
                assert forall|z1: int, z2: int| 0 <= z1 < z2 < from.len() implies #[trigger] from[z1] < #[trigger] from[z2] by {
                    if z2 < f0.len() { assert(from[z1] == f0[z1] && from[z2] == f0[z2]); } else { assert(from[z1] == f0[z1]); }
                }
                assert forall|i2: int| 0 <= i2 < i + 1 && #[trigger] m@[i2] implies r@.contains(c@[i2]) by {
                    if i2 < i {
                        assert(r0.contains(c@[i2]));
                        let z = choose|z: int| 0 <= z < r0.len() && r0[z] == c@[i2];
                        assert(r@[z] == c@[i2]);
                    } else {
                        assert(r@[r0.len() as int] == c@[i2]);
                    }
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|z1: int, z2: int| 0 <= z1 < z2 < r@.len() implies #[trigger] r@[z1] < #[trigger] r@[z2] by {
            assert(from[z1] < from[z2]);
        }
        assert forall|z: int| 0 <= z < r@.len() implies #[trigger] in_marked(c@, m@, r@[z]) by {
            assert(c@[from[z]] == r@[z]);
        }
    }
    r
}

fn drop_conj(rl: &Vec<usize>, j: usize) -> (r: Vec<usize>)
    ensures
        forall|z: int| 0 <= z < r@.len() ==> #[trigger] in_prefix(rl@, rl@.len() as int, r@[z]) && r@[z] != j,
        forall|x: int| 0 <= x < rl@.len() && rl@[x] != j ==> #[trigger] in_prefix(r@, r@.len() as int, rl@[x]),
{
    let nl = rl.len();
    let mut r: Vec<usize> = Vec::new();
    let mut x: usize = 0;
    while x < nl
        invariant
            nl == rl@.len(),
            x <= nl,
            forall|z: int| 0 <= z < r@.len() ==> #[trigger] in_prefix(rl@, x as int, r@[z]) && r@[z] != j,
            forall|x2: int| 0 <= x2 < x && rl@[x2] != j ==> #[trigger] in_prefix(r@, r@.len() as int, rl@[x2]),
        decreases nl - x,
    {
        let ghost r0 = r@;
        if rl[x] != j {
            r.push(rl[x]);
            proof {
                assert forall|z: int| 0 <= z < r@.len() implies #[trigger] in_prefix(rl@, x + 1, r@[z]) && r@[z] != j by {
                    if z < r0.len() {
                        assert(r@[z] == r0[z]);
                        assert(in_prefix(rl@, x as int, r0[z]));
                        let y = choose|y: int| 0 <= y < x && y < rl@.len() && rl@[y] == r0[z];
                    } else {
                        assert(r@[z] == rl@[x as int]);
                    }
                }
                assert forall|x2: int| 0 <= x2 < x + 1 && rl@[x2] != j implies #[trigger] in_prefix(r@, r@.len() as int, rl@[x2]) by {
                    if x2 < x {
                        assert(in_prefix(r0, r0.len() as int, rl@[x2]));
                        let z = choose|z: int| 0 <= z < r0.len() as int && z < r0.len() && r0[z] == rl@[x2];
                        assert(r@[z] == rl@[x2]);
                    } else {
                        assert(r@[r0.len() as int] == rl@[x2]);
                    }
                }
            }
        } else {
            proof {
                assert forall|z: int| 0 <= z < r@.len() implies #[trigger] in_prefix(rl@, x + 1, r@[z]) && r@[z] != j by {
                    assert(in_prefix(rl@, x as int, r@[z]));
                    let y = choose|y: int| 0 <= y < x && y < rl@.len() && rl@[y] == r@[z];
                }
            }
        }
        x = x + 1;
    }
    proof {
        assert(x == nl);
        assert forall|z: int| 0 <= z < r@.len() implies #[trigger] in_prefix(rl@, rl@.len() as int, r@[z]) && r@[z] != j by {
            assert(in_prefix(rl@, x as int, r@[z]) && r@[z] != j);
            let y = choose|y: int| 0 <= y < x && y < rl@.len() && rl@[y] == r@[z];
            assert(0 <= y < rl@.len() as int && y < rl@.len() && rl@[y] == r@[z]);
        }
        assert forall|x2: int| 0 <= x2 < rl@.len() && rl@[x2] != j implies #[trigger] in_prefix(r@, r@.len() as int, rl@[x2]) by {
            assert(x2 < x);
        }
    }
    r
}

/// Conjunct `rl[x]` moved to the kernel list with the candidates `c2` on which it is also `True`.
#[verifier::spinoff_prover]
fn move_conj<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, Ghost(fl): Ghost<Seq<usize>>, k: usize, len: usize,
    kl: Vec<usize>, rl: &Vec<usize>, x: usize, cv: &Vec<u32>, c2: &Vec<u32>, Ghost(db): Ghost<Database>)
    -> (r: (Vec<usize>, Vec<usize>))
    requires
        env.inputs@.len() == 1,
        k == 0,
        x < rl@.len(),
        phase_ok(db, env, conj_views(conjs@), k as int, len as int, fl, kl@, rl@, Some(*cv), conjs@.len() as int),
        incr(c2@),
        forall|id: u32| #[trigger] c2@.contains(id) <==> (cv@.contains(id)
            && conj_true(db, env, single_tuple(1, 0, id), conj_views(conjs@)[rl@[x as int] as int])),
    ensures
        phase_ok(db, env, conj_views(conjs@), k as int, len as int, fl, r.0@, r.1@, Some(*c2), conjs@.len() as int),
{
    let ghost pv = conj_views(conjs@);
    let ghost c = cv@;
    let j = rl[x];
    let rl2 = drop_conj(rl, j);
    let mut kl2 = kl;
    let ghost kl0 = kl2@;
    kl2.push(j);
    proof {
        assert(kl2@ == kl0.push(j));
        let nc = conjs@.len() as int;
        assert(kern_cands(db, env, pv, k as int, len as int, kl0, c));
        assert forall|i: int| 0 <= i < c2@.len() implies (#[trigger] c2@[i] as int) < len by {
            assert(c2@.contains(c2@[i]));
            let w = choose|w: int| 0 <= w < c.len() && c[w] == c2@[i];
        }
        assert forall|id: u32| (id as int) < len implies (#[trigger] c2@.contains(id) <==>
            forall|y: int| 0 <= y < kl2@.len() ==> #[trigger] conj_true(db, env, single_tuple(1, k as int, id), pv[kl2@[y] as int])) by {
            let t = single_tuple(1, k as int, id);
            if c2@.contains(id) {
                assert forall|y: int| 0 <= y < kl2@.len() implies #[trigger] conj_true(db, env, t, pv[kl2@[y] as int]) by {
                    if y < kl0.len() { assert(kl2@[y] == kl0[y]); }
                }
            }
            if forall|y: int| 0 <= y < kl2@.len() ==> #[trigger] conj_true(db, env, t, pv[kl2@[y] as int]) {
                assert forall|y: int| 0 <= y < kl0.len() implies #[trigger] conj_true(db, env, t, pv[kl0[y] as int]) by {
                    assert(kl2@[y] == kl0[y]);
                }
                assert(conj_true(db, env, t, pv[kl2@[kl0.len() as int] as int]));
            }
        }
        assert(kern_cands(db, env, pv, k as int, len as int, kl2@, c2@));
        assert(in_prefix(fl, fl.len() as int, j));
        assert forall|y: int| 0 <= y < kl2@.len() implies #[trigger] in_prefix(fl, fl.len() as int, kl2@[y]) && kl2@[y] < nc by {
            if y < kl0.len() { assert(kl2@[y] == kl0[y]); }
        }
        assert forall|z: int| 0 <= z < rl2@.len() implies #[trigger] in_prefix(fl, fl.len() as int, rl2@[z]) && rl2@[z] < nc by {
            assert(in_prefix(rl@, rl@.len() as int, rl2@[z]));
            let y = choose|y: int| 0 <= y < rl@.len() as int && y < rl@.len() && rl@[y] == rl2@[z];
            assert(in_prefix(fl, fl.len() as int, rl@[y]));
        }
        assert forall|y: int| 0 <= y < fl.len() implies #[trigger] in_prefix(kl2@, kl2@.len() as int, fl[y]) || in_prefix(rl2@, rl2@.len() as int, fl[y]) by {
            if in_prefix(kl0, kl0.len() as int, fl[y]) {
                let w = choose|w: int| 0 <= w < kl0.len() as int && w < kl0.len() && kl0[w] == fl[y];
                assert(kl2@[w] == fl[y]);
            } else {
                assert(in_prefix(rl@, rl@.len() as int, fl[y]));
                let w = choose|w: int| 0 <= w < rl@.len() as int && w < rl@.len() && rl@[w] == fl[y];
                if rl@[w] == j {
                    assert(kl2@[kl0.len() as int] == fl[y]);
                } else {
                    assert(in_prefix(rl2@, rl2@.len() as int, rl@[w]));
                }
            }
        }
        assert forall|z: int| 0 <= z < kl2@.len() implies #[trigger] in_prefix(fl, fl.len() as int, kl2@[z]) by {
            assert(in_prefix(fl, fl.len() as int, kl2@[z]) && kl2@[z] < nc);
        }
        assert forall|z: int| 0 <= z < kl2@.len() implies (#[trigger] kl2@[z]) < nc by {
            assert(in_prefix(fl, fl.len() as int, kl2@[z]) && kl2@[z] < nc);
        }
        assert forall|z: int| 0 <= z < rl2@.len() implies #[trigger] in_prefix(fl, fl.len() as int, rl2@[z]) by {
            assert(in_prefix(fl, fl.len() as int, rl2@[z]) && rl2@[z] < nc);
        }
        assert forall|z: int| 0 <= z < rl2@.len() implies (#[trigger] rl2@[z]) < nc by {
            assert(in_prefix(fl, fl.len() as int, rl2@[z]) && rl2@[z] < nc);
        }
        assert(split_ok(fl, kl2@, rl2@, nc));
    }
    (kl2, rl2)
}

/// The kernel phase's outcome with the scan list's comparisons with precomputed constants (`SubEntry::CmpConst` on
/// a column of the one input) answered by kernel scans of the candidates on worker tasks (they move to the kernel
/// list). Otherwise the outcome unchanged.
fn cmpc_phase<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(fl): Ghost<Seq<usize>>, k: usize, len: usize,
    kl: Vec<usize>, rl: Vec<usize>, c: Vec<u32>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: (Vec<usize>, Vec<usize>, Vec<u32>))
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        env.inputs@.len() == 1,
        k == 0,
        len == input_len(db, &env.inputs@[0]),
        1 <= workers <= MAX_WORKERS,
        phase_ok(db, env, conj_views(conjs@), k as int, len as int, fl, kl@, rl@, Some(c), conjs@.len() as int),
    ensures
        phase_ok(db, env, conj_views(conjs@), k as int, len as int, fl, r.0@, r.1@, Some(r.2), conjs@.len() as int),
{
    let ghost pv = conj_views(conjs@);
    let mut kl = kl;
    let mut rl = rl;
    let mut c = c;
    let mut tries: usize = 0;
    let nt = rl.len();
    while tries < nt
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            env.inputs@.len() == 1,
            k == 0,
            len == input_len(db, &env.inputs@[0]),
            1 <= workers <= MAX_WORKERS,
            phase_ok(db, env, pv, k as int, len as int, fl, kl@, rl@, Some(c), conjs@.len() as int),
        decreases nt - tries,
    {
        tries = tries + 1;
        // the first comparison with a constant of the scan list that a kernel scan answers
        let nr = rl.len();
        let mut x: usize = 0;
        let mut found: Option<(usize, Vec<u32>)> = None;
        while x < nr && found.is_none()
            invariant
                env_ok(env, db),
                subs_ok(db, env, conjs@, subs),
                pv == conj_views(conjs@),
                env.inputs@.len() == 1,
                k == 0,
                len == input_len(db, &env.inputs@[0]),
                1 <= workers <= MAX_WORKERS,
                phase_ok(db, env, pv, k as int, len as int, fl, kl@, rl@, Some(c), conjs@.len() as int),
                nr == rl@.len(),
                x <= nr,
                found matches Some((x2, c2)) ==> x2 < nr && incr(c2@) && forall|id: u32| #[trigger] c2@.contains(id) <==> (c@.contains(id)
                    && conj_true(db, env, single_tuple(1, 0, id), pv[rl@[x2 as int] as int])),
            decreases nr - x,
        {
            let j = rl[x];
            let is_cmpc = match &subs.entries[j] {
                SubEntry::CmpConst { .. } => true,
                _ => false,
            };
            if is_cmpc {
                proof {
                    assert(kern_cands(db, env, pv, k as int, len as int, kl@, c@));
                    assert(in_prefix(fl, fl.len() as int, j));
                    assert(pv[j as int] == view_pred(*conjs@[j as int]));
                }
                match crate::agent::filters::scan_kernels::cmpc_filter(env, conjs, subs, j, k, len, &c, workers, dispatch, Ghost(db)) {
                    Some(c2) => {
                        found = Some((x, c2));
                    },
                    None => {},
                }
            }
            x = x + 1;
        }
        match found {
            Some((x2, c2)) => {
                let (kl2, rl2) = move_conj(env, conjs, Ghost(fl), k, len, kl, &rl, x2, &c, &c2, Ghost(db));
                kl = kl2;
                rl = rl2;
                c = c2;
            },
            None => {
                return (kl, rl, c);
            },
        }
    }
    (kl, rl, c)
}

/// The kernel phase's outcome with the typed lazy EXISTS conjuncts of the scan list answered in batch on the
/// candidates when the block has one input and there are several workers (they move to the kernel list; the
/// candidates are those on which they are `True`). Otherwise the outcome unchanged.
pub fn batch_phase<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(fl): Ghost<Seq<usize>>, k: usize, len: usize,
    kl: Vec<usize>, rl: Vec<usize>, cands: Option<Vec<u32>>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: (Vec<usize>, Vec<usize>, Option<Vec<u32>>))
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        k < env.inputs@.len(),
        len == input_len(db, &env.inputs@[k as int]),
        1 <= workers <= MAX_WORKERS,
        phase_ok(db, env, conj_views(conjs@), k as int, len as int, fl, kl@, rl@, cands, conjs@.len() as int),
    ensures
        phase_ok(db, env, conj_views(conjs@), k as int, len as int, fl, r.0@, r.1@, r.2, conjs@.len() as int),
{
    let ghost pv = conj_views(conjs@);
    // On one worker the scan phase's order (cheap conjuncts first, tuple by tuple) is as fast.
    if workers < 2 || env.inputs.len() != 1 || rl.len() == 0 {
        return (kl, rl, cands);
    }
    let c = match cands {
        Some(c) => c,
        None => { return (kl, rl, None); },
    };
    // Comparisons with precomputed constants first: cheap kernel scans that shrink the candidates.
    let (kl, rl, c) = if c.len() >= BATCH_MIN {
        proof { assert(k == 0); }
        cmpc_phase(env, conjs, subs, Ghost(fl), k, len, kl, rl, c, workers, dispatch, Ghost(db))
    } else {
        (kl, rl, c)
    };
    if rl.len() == 0 || !(has_typed_semi(subs, &rl) || crate::agent::subqueries::batched::batched_scalar_comparisons::has_pre_agg(subs, &rl)) {
        return (kl, rl, Some(c));
    }
    if c.len() < BATCH_MIN {
        return (kl, rl, Some(c));
    }
    let ghost cv = c@;
    proof {
        assert(k == 0);
        assert(kern_cands(db, env, pv, k as int, len as int, kl@, cv));
    }
    let (ans, c) = batch_answers(env, conjs, subs, k, len, &rl, c, workers, dispatch, Ghost(db));
    let (m, pl) = match ans {
        Some(a) => a,
        None => { return (kl, rl, Some(c)); },
    };
    let c2 = keep_marked(&c, &m);
    let moved = pick_list(&rl, &pl, true);
    let rl2 = pick_list(&rl, &pl, false);
    let mut kl2: Vec<usize> = Vec::new();
    kl2.extend_from_slice(kl.as_slice());
    kl2.extend_from_slice(moved.as_slice());
    proof {
        assert(kl2@ =~= kl@ + moved@) by {
            assert forall|x: int| 0 <= x < kl2@.len() implies kl2@[x] == (kl@ + moved@)[x] by {
                if x < kl@.len() {
                    assert(vstd::pervasive::cloned::<usize>(kl@[x], kl2@[x]));
                } else {
                    assert(vstd::pervasive::cloned::<usize>(moved@[x - kl@.len()], kl2@[x]));
                }
            }
        }
        let n = 1nat;
        // The moved conjuncts are `True` exactly where the picked ones are.
        assert forall|t: Seq<u32>| marked_true(db, env, pv, rl@, pl@, t) == (forall|w: int| 0 <= w < moved@.len() ==>
            #[trigger] conj_true(db, env, t, pv[moved@[w] as int])) by {
            if marked_true(db, env, pv, rl@, pl@, t) {
                assert forall|w: int| 0 <= w < moved@.len() implies #[trigger] conj_true(db, env, t, pv[moved@[w] as int]) by {
                    assert(in_pick(rl@, pl@, true, rl@.len() as int, moved@[w]));
                    let x = choose|x: int| 0 <= x < rl@.len() && x < rl@.len() && pl@[x] == true && #[trigger] rl@[x] == moved@[w];
                }
            }
            if forall|w: int| 0 <= w < moved@.len() ==> #[trigger] conj_true(db, env, t, pv[moved@[w] as int]) {
                assert forall|x: int| 0 <= x < pl@.len() && #[trigger] pl@[x] implies conj_true(db, env, t, pv[rl@[x] as int]) by {
                    assert(in_prefix(moved@, moved@.len() as int, rl@[x]));
                    let w = choose|w: int| 0 <= w < moved@.len() as int && w < moved@.len() && moved@[w] == rl@[x];
                    assert(conj_true(db, env, t, pv[moved@[w] as int]));
                }
            }
        }
        assert forall|i: int| 0 <= i < c2@.len() implies (#[trigger] c2@[i] as int) < len by {
            assert(in_marked(cv, m@, c2@[i]));
            let i2 = choose|i2: int| 0 <= i2 < cv.len() && m@[i2] && #[trigger] cv[i2] == c2@[i];
            assert(cv[i2] == c2@[i]);
        }
        assert forall|id: u32| (id as int) < len implies (#[trigger] c2@.contains(id) <==>
            forall|x: int| 0 <= x < kl2@.len() ==> #[trigger] conj_true(db, env, single_tuple(n, k as int, id), pv[kl2@[x] as int])) by {
            let t = single_tuple(n, k as int, id);
            if c2@.contains(id) {
                let z = choose|z: int| 0 <= z < c2@.len() && c2@[z] == id;
                assert(in_marked(cv, m@, c2@[z]));
                let i = choose|i: int| 0 <= i < cv.len() && m@[i] && #[trigger] cv[i] == c2@[z];
                assert(cv[i] == id);
                assert(cv.contains(id));
                assert(m@[i] == marked_true(db, env, pv, rl@, pl@, single_tuple(1, 0, cv[i])));
                assert forall|x: int| 0 <= x < kl2@.len() implies #[trigger] conj_true(db, env, t, pv[kl2@[x] as int]) by {
                    if x < kl@.len() {
                        assert(kl2@[x] == kl@[x]);
                    } else {
                        assert(kl2@[x] == moved@[x - kl@.len()]);
                        assert(conj_true(db, env, t, pv[moved@[x - kl@.len()] as int]));
                    }
                }
            }
            if forall|x: int| 0 <= x < kl2@.len() ==> #[trigger] conj_true(db, env, t, pv[kl2@[x] as int]) {
                assert forall|x: int| 0 <= x < kl@.len() implies #[trigger] conj_true(db, env, t, pv[kl@[x] as int]) by {
                    assert(kl2@[x] == kl@[x]);
                }
                assert(cv.contains(id));
                let i = choose|i: int| 0 <= i < cv.len() && cv[i] == id;
                assert forall|w: int| 0 <= w < moved@.len() implies #[trigger] conj_true(db, env, t, pv[moved@[w] as int]) by {
                    assert(kl2@[kl@.len() + w] == moved@[w]);
                    assert(conj_true(db, env, t, pv[kl2@[kl@.len() + w] as int]));
                }
                assert(marked_true(db, env, pv, rl@, pl@, t));
                assert(m@[i]);
                assert(c2@.contains(cv[i]));
            }
        }
        assert(kern_cands(db, env, pv, k as int, len as int, kl2@, c2@));
        let nc = conjs@.len() as int;
        assert forall|x: int| 0 <= x < kl2@.len() implies #[trigger] in_prefix(fl, fl.len() as int, kl2@[x]) && kl2@[x] < nc by {
            if x < kl@.len() {
                assert(kl2@[x] == kl@[x]);
            } else {
                let w = x - kl@.len();
                assert(kl2@[x] == moved@[w]);
                assert(in_pick(rl@, pl@, true, rl@.len() as int, moved@[w]));
                let x2 = choose|x2: int| 0 <= x2 < rl@.len() && x2 < rl@.len() && pl@[x2] == true && #[trigger] rl@[x2] == moved@[w];
                assert(in_prefix(fl, fl.len() as int, rl@[x2]));
            }
        }
        assert forall|z: int| 0 <= z < rl2@.len() implies #[trigger] in_prefix(fl, fl.len() as int, rl2@[z]) && rl2@[z] < nc by {
            assert(in_pick(rl@, pl@, false, rl@.len() as int, rl2@[z]));
            let x2 = choose|x2: int| 0 <= x2 < rl@.len() && x2 < rl@.len() && pl@[x2] == false && #[trigger] rl@[x2] == rl2@[z];
            assert(in_prefix(fl, fl.len() as int, rl@[x2]));
        }
        assert forall|y: int| 0 <= y < fl.len() implies #[trigger] in_prefix(kl2@, kl2@.len() as int, fl[y]) || in_prefix(rl2@, rl2@.len() as int, fl[y]) by {
            if in_prefix(kl@, kl@.len() as int, fl[y]) {
                let x = choose|x: int| 0 <= x < kl@.len() as int && x < kl@.len() && kl@[x] == fl[y];
                assert(kl2@[x] == fl[y]);
            } else {
                assert(in_prefix(rl@, rl@.len() as int, fl[y]));
                let x = choose|x: int| 0 <= x < rl@.len() as int && x < rl@.len() && rl@[x] == fl[y];
                if pl@[x] {
                    assert(in_prefix(moved@, moved@.len() as int, rl@[x]));
                    let w = choose|w: int| 0 <= w < moved@.len() as int && w < moved@.len() && moved@[w] == rl@[x];
                    assert(kl2@[kl@.len() + w] == fl[y]);
                } else {
                    assert(in_prefix(rl2@, rl2@.len() as int, rl@[x]));
                }
            }
        }
        assert(split_ok(fl, kl2@, rl2@, nc));
    }
    (kl2, rl2, Some(c2))
}

} // verus!
