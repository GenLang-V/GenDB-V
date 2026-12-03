//! The WHERE of a one-table FROM block compiled into kernels (`where_kernel`), and the proof that the rows a
//! kernel scan keeps are the rows SQLSpec's WHERE keeps (`lemma_filter_rows`, `lemma_input_ok`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::link::join::keep;
use crate::agent::relations::inputs_and_tuples::{
    Env, env_ok, Input, all_true, full_tuple, env_row, input_wf, NULL_ID, tuple_row_k, slot_row, input_len, conjs_total,
    and_conjs, where_pass, conj_true, bag_ok, conj_views
};
use crate::agent::filters::scan_kernels::{
    Kern, acc_true, lemma_rng_push, rng, kern_wf, has_like
};
use crate::agent::relations::tuple_lists::rt;
use crate::agent::values::sql_values::svals_view;
use crate::agent::filters::block_selection::{
    fsel_rows, lemma_fsel_empty, lemma_filter_push, fpass, lemma_filter_true, tpass, lemma_filter_ext
};

verus! {

/// Smallest number of rows per task.
pub const FCHUNK: usize = 0x1_0000;

pub open spec fn trows(db: Database, t: int, s: Seq<u32>) -> Seq<Row> {
    s.map_values(|x: u32| db.tables[t][x as int])
}

pub open spec fn one_env<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: usize) -> bool {
    &&& env_ok(env, db)
    &&& env.inputs@.len() == 1
    &&& env.inputs@[0] == Input::<'a>::Base(t)
}

/// The kernel's truth on a row is the truth of every conjunct on the row's tuple.
pub open spec fn sel_means<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<Pred>, kn: Option<Kern>, n: int) -> bool {
    forall|x: u32| (x as int) < n ==> #[trigger] acc_true(kn, x) == all_true(db, env, rt(x), conjs)
}

pub proof fn lemma_one_row<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: usize, x: u32)
    requires one_env(db, env, t), (x as int) < db.tables[t as int].len(),
    ensures
        full_tuple(db, env.inputs@, rt(x)),
        env_row(db, env, rt(x)) == svals_view(env.ctx@) + db.tables[t as int][x as int],
{
    let inputs = env.inputs@;
    assert(input_wf(db, &inputs[0]));
    assert(x != NULL_ID);
    assert(rt(x)[0] == x);
    assert(tuple_row_k(db, inputs, rt(x), 0) == Seq::<Val>::empty());
    assert(tuple_row_k(db, inputs, rt(x), 1) == tuple_row_k(db, inputs, rt(x), 0) + slot_row(db, &inputs[0], rt(x)[0]));
    assert(Seq::<Val>::empty() + db.tables[t as int][x as int] =~= db.tables[t as int][x as int]);
    assert forall|k: int| 0 <= k < inputs.len() implies #[trigger] rt(x)[k] < input_len(db, &inputs[k]) by {
        assert(k == 0);
    }
}

pub proof fn lemma_sel_row<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: usize, pred: Pred, kn: Option<Kern>, x: u32)
    requires
        one_env(db, env, t),
        (x as int) < db.tables[t as int].len(),
        conjs_total(db, env, and_conjs(pred)),
        sel_means(db, env, and_conjs(pred), kn, db.tables[t as int].len() as int),
    ensures
        eval_pred(db, svals_view(env.ctx@) + db.tables[t as int][x as int], pred) is Ok,
        acc_true(kn, x) == where_pass(db, svals_view(env.ctx@), pred)(db.tables[t as int][x as int]),
{
    let c = svals_view(env.ctx@);
    let row = db.tables[t as int][x as int];
    let conjs = and_conjs(pred);
    lemma_one_row(db, env, t, x);
    assert forall|j: int| 0 <= j < conjs.len() implies #[trigger] eval_pred(db, c + row, conjs[j]) is Ok by {
        assert(eval_pred(db, env_row(db, env, rt(x)), conjs[j]) is Ok);
    }
    crate::agent::relations::inputs_and_tuples::lemma_and_conjs(db, c + row, pred);
    assert(acc_true(kn, x) == all_true(db, env, rt(x), conjs));
    if all_true(db, env, rt(x), conjs) {
        assert forall|j: int| 0 <= j < conjs.len() implies
            #[trigger] eval_pred(db, c + row, conjs[j]) == Ok::<Truth, SqlError>(Truth::True) by {
            assert(conj_true(db, env, rt(x), conjs[j]));
        }
    }
    if eval_pred(db, c + row, pred) == Ok::<Truth, SqlError>(Truth::True) {
        assert forall|j: int| 0 <= j < conjs.len() implies #[trigger] conj_true(db, env, rt(x), conjs[j]) by {
            assert(eval_pred(db, c + row, conjs[j]) == Ok::<Truth, SqlError>(Truth::True));
        }
    }
}

pub proof fn lemma_keep_sel<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: usize, pred: Pred, kn: Option<Kern>, h: int)
    requires
        one_env(db, env, t),
        0 <= h <= db.tables[t as int].len(),
        conjs_total(db, env, and_conjs(pred)),
        sel_means(db, env, and_conjs(pred), kn, db.tables[t as int].len() as int),
    ensures
        keep(db.tables[t as int].take(h), where_pass(db, svals_view(env.ctx@), pred)) == trows(db, t as int, fsel_rows(kn, 0, h)),
    decreases h,
{
    let tt = db.tables[t as int];
    let f = where_pass(db, svals_view(env.ctx@), pred);
    assert(input_wf(db, &env.inputs@[0]));
    if h == 0 {
        lemma_fsel_empty(kn, 0);
        assert(tt.take(0) =~= Seq::<Row>::empty());
        assert(trows(db, t as int, Seq::<u32>::empty()) =~= Seq::<Row>::empty());
    } else {
        lemma_keep_sel(db, env, t, pred, kn, h - 1);
        let x = (h - 1) as u32;
        lemma_sel_row(db, env, t, pred, kn, x);
        let s = tt.take(h);
        assert(s.drop_last() =~= tt.take(h - 1));
        assert(s.last() == tt[h - 1]);
        assert(x as int == h - 1);
        lemma_rng_push(0, h - 1);
        lemma_filter_push(rng(0, h - 1), x, fpass(kn));
        let l0 = fsel_rows(kn, 0, h - 1);
        assert(trows(db, t as int, l0.push(x)) =~= trows(db, t as int, l0).push(tt[h - 1]));
    }
}

pub proof fn lemma_filter_rows<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: usize, pred: Pred, kn: Option<Kern>)
    requires
        one_env(db, env, t),
        conjs_total(db, env, and_conjs(pred)),
        sel_means(db, env, and_conjs(pred), kn, db.tables[t as int].len() as int),
    ensures
        eval_query(db, svals_view(env.ctx@), Query::Filter { pred, input: Box::new(Query::Table(t as nat)) })
            == Ok::<Relation, SqlError>(trows(db, t as int, fsel_rows(kn, 0, db.tables[t as int].len() as int))),
{
    let c = svals_view(env.ctx@);
    let tt = db.tables[t as int];
    let n = tt.len() as int;
    let f = where_pass(db, c, pred);
    assert(input_wf(db, &env.inputs@[0]));
    assert(crate::engine_link::ops::pred_keeps(db, c, tt, pred, f)) by {
        assert forall|i: int| 0 <= i < tt.len() implies {
            &&& #[trigger] eval_pred(db, c + tt[i], pred) is Ok
            &&& (eval_pred(db, c + tt[i], pred)->Ok_0 is True) == f(tt[i])
        } by {
            lemma_sel_row(db, env, t, pred, kn, i as u32);
            assert((i as u32) as int == i);
        }
    }
    crate::engine_link::ops::lemma_filter_keeps(db, c, tt, pred, f);
    crate::engine_link::ops::lemma_eval_op(db, c, Query::Filter { pred, input: Box::new(Query::Table(t as nat)) });
    crate::engine_link::ops::lemma_eval_op(db, c, Query::Table(t as nat));
    lemma_keep_sel(db, env, t, pred, kn, n);
    assert(tt.take(n) =~= tt);
}

pub proof fn lemma_table_rows<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: usize, kn: Option<Kern>)
    requires
        one_env(db, env, t),
        forall|x: u32| (x as int) < db.tables[t as int].len() ==> #[trigger] acc_true(kn, x),
    ensures
        eval_query(db, svals_view(env.ctx@), Query::Table(t as nat))
            == Ok::<Relation, SqlError>(trows(db, t as int, fsel_rows(kn, 0, db.tables[t as int].len() as int))),
{
    let tt = db.tables[t as int];
    let n = tt.len() as int;
    assert(input_wf(db, &env.inputs@[0]));
    crate::engine_link::ops::lemma_eval_op(db, svals_view(env.ctx@), Query::Table(t as nat));
    lemma_filter_true(rng(0, n));
    assert forall|i: int| 0 <= i < rng(0, n).len() implies tpass()(#[trigger] rng(0, n)[i]) == fpass(kn)(rng(0, n)[i]) by {
        assert(rng(0, n)[i] == i as u32);
        assert(acc_true(kn, i as u32));
    }
    lemma_filter_ext(rng(0, n), tpass(), fpass(kn));
    assert(trows(db, t as int, rng(0, n)) =~= tt) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] trows(db, t as int, rng(0, n))[i] == tt[i] by {
            assert(rng(0, n)[i] == i as u32);
            assert((i as u32) as int == i);
        }
    }
}

pub proof fn lemma_input_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: usize, q_in: Query, conjs: Seq<Pred>, kn: Option<Kern>)
    requires
        one_env(db, env, t),
        conjs_total(db, env, conjs),
        sel_means(db, env, conjs, kn, db.tables[t as int].len() as int),
        match q_in {
            Query::Filter { pred, input } => *input == Query::Table(t as nat) && conjs == and_conjs(pred),
            Query::Table(tt) => tt == t as nat && conjs.len() == 0,
            _ => false,
        },
    ensures
        bag_ok(db, svals_view(env.ctx@), q_in, trows(db, t as int, fsel_rows(kn, 0, db.tables[t as int].len() as int))),
{
    match q_in {
        Query::Filter { pred, input } => {
            lemma_filter_rows(db, env, t, pred, kn);
            assert(q_in == Query::Filter { pred, input: Box::new(Query::Table(t as nat)) });
        },
        Query::Table(tt) => {
            assert forall|x: u32| (x as int) < db.tables[t as int].len() implies #[trigger] acc_true(kn, x) by {
                assert(acc_true(kn, x) == all_true(db, env, rt(x), conjs));
            }
            lemma_table_rows(db, env, t, kn);
        },
        _ => {},
    }
}

/// The WHERE conjuncts as one kernel over the `n` rows of the one input (`Some(None)`: no conjunct; `None`: some
/// conjunct has no kernel, or the kernel has a LIKE / SUBSTRING leaf).
pub fn where_kernel<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, n: usize, Ghost(db): Ghost<Database>, Ghost(t): Ghost<usize>)
    -> (r: Option<Option<Kern>>)
    requires
        one_env(db, env, t),
        n == db.tables[t as int].len(),
    ensures
        r matches Some(kn) ==> sel_means(db, env, conj_views(conjs@), kn, n as int)
            && (kn matches Some(k) ==> kern_wf(k, n as nat) && !has_like(k)),
{
    let nc = conjs.len();
    if nc == 0 {
        proof {
            assert forall|id: u32| (id as int) < n implies #[trigger] acc_true(None, id) == all_true(db, env, rt(id), conj_views(conjs@)) by {}
        }
        return Some(None);
    }
    {
        let mut which: Vec<usize> = Vec::with_capacity(nc);
        let mut elig: Vec<bool> = Vec::with_capacity(nc);
        let mut pre: Vec<Option<Kern>> = Vec::with_capacity(nc);
        let mut x: usize = 0;
        while x < nc
            invariant
                nc == conjs@.len(),
                x <= nc,
                which@.len() == x,
                elig@.len() == x,
                pre@.len() == x,
                forall|y: int| 0 <= y < x ==> #[trigger] which@[y] == y,
                forall|y: int| 0 <= y < x ==> #[trigger] pre@[y] is None,
            decreases nc - x,
        {
            which.push(x);
            elig.push(true);
            pre.push(None);
            x = x + 1;
        }
        proof {
            assert(crate::agent::filters::scan_kernels::pre_ok(db, env, 0, conjs@, which@, elig@, pre@));
        }
        let (k, hm) = crate::agent::filters::scan_kernels::kernel_conj(env, 0, conjs, &which, &elig, pre, Ghost(db))?;
        let mut y: usize = 0;
        while y < nc
            invariant
                hm@.len() == nc,
                y <= nc,
                forall|z: int| 0 <= z < y ==> #[trigger] hm@[z],
            decreases nc - y,
        {
            if !hm[y] {
                return None;
            }
            y = y + 1;
        }
        if !crate::agent::filters::scan_kernels::kern_plain(&k) {
            return None;
        }
        proof {
            assert forall|id: u32| (id as int) < n implies #[trigger] acc_true(Some(k), id) == all_true(db, env, rt(id), conj_views(conjs@)) by {
                assert(crate::agent::filters::scan_kernels::acc_true(Some(k), id) == crate::agent::filters::scan_kernels::handled_true(db, env, 0, conjs@, which@, hm@, id));
                assert(crate::agent::relations::tuple_lists::single_tuple(1, 0, id) =~= rt(id));
                if acc_true(Some(k), id) {
                    assert forall|j: int| 0 <= j < conj_views(conjs@).len() implies #[trigger] conj_true(db, env, rt(id), conj_views(conjs@)[j]) by {
                        assert(hm@[j]);
                        assert(crate::agent::filters::scan_kernels::wconj_true(db, env, 0, conjs@, which@, j, id));
                    }
                }
                if all_true(db, env, rt(id), conj_views(conjs@)) {
                    assert forall|j: int| 0 <= j < which@.len() && hm@[j] implies
                        #[trigger] crate::agent::filters::scan_kernels::wconj_true(db, env, 0, conjs@, which@, j, id) by {
                        assert(which@[j] == j);
                        assert(conj_true(db, env, rt(id), conj_views(conjs@)[j]));
                    }
                }
            }
        }
        Some(Some(k))
    }
}

} // verus!
