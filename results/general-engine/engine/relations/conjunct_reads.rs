//! Which inputs a conjunct reads: the reads of an input mask, a conjunct local to a mask, and the environment
//! lemmas (a column read of a tuple is that column of its input's row; agreeing tuples read the same values).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::engine_link::locality::*;
use crate::agent::relations::inputs_and_tuples::{
    Env, tuple_ok, env_row, env_ok, slot_row, lemma_tuple_row_k, input_width, prefix_width, tuple_row_k, tuple_row
};
use crate::agent::values::sql_values::svals_view;

verus! {

pub open spec fn agree_on(t1: Seq<u32>, t2: Seq<u32>, s: Seq<bool>) -> bool {
    forall|k: int| 0 <= k < s.len() && #[trigger] s[k] ==> t1[k] == t2[k]
}

/// What a conjunct reading the inputs of `mask` (and the outer context) may read of a tuple's environment row.
pub open spec fn reads_of<'a, 'b>(env: &Env<'a, 'b>, mask: Seq<bool>) -> Reads {
    let c0 = env.ctx@.len();
    let pm = env.posmap@;
    Reads {
        n: c0 + pm.len(),
        ctx: |i: nat| i < c0 || (i < c0 + pm.len() && mask[pm[i - c0].0 as int]),
        tables: |t: nat| true,
    }
}

/// `p` has one outcome on all tuples agreeing on the inputs of `s`.
#[verifier::opaque]
pub open spec fn conj_local<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, s: Seq<bool>) -> bool {
    forall|t1: Seq<u32>, t2: Seq<u32>|
        #[trigger] agree_on(t1, t2, s) && tuple_ok(db, env.inputs@, t1) && tuple_ok(db, env.inputs@, t2) ==>
            eval_pred(db, env_row(db, env, t1), p) == eval_pred(db, env_row(db, env, t2), p)
}

pub proof fn lemma_env_col<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: Seq<u32>, i: int)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, t),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
    ensures
        env_row(db, env, t).len() == env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()].0 < env.inputs@.len(),
        env_row(db, env, t)[i] == slot_row(db, &env.inputs@[env.posmap@[i - env.ctx@.len()].0 as int],
            t[env.posmap@[i - env.ctx@.len()].0 as int])[env.posmap@[i - env.ctx@.len()].1 as int],
{
    let c0 = env.ctx@.len();
    let p = i - c0;
    let inputs = env.inputs@;
    lemma_tuple_row_k(db, inputs, t, inputs.len());
    let (k, c) = env.posmap@[p];
    assert(k < inputs.len() && c < input_width(&inputs[k as int]) && p == prefix_width(inputs, k as nat) + c);
    assert(tuple_row_k(db, inputs, t, inputs.len())[prefix_width(inputs, k as nat) + c as int]
        == slot_row(db, &inputs[k as int], t[k as int])[c as int]);
    let a = svals_view(env.ctx@);
    let b = tuple_row(db, inputs, t);
    assert(a.len() == c0);
    assert((a + b)[i] == b[p]);
}

pub proof fn lemma_env_same_col<'a, 'b>(db: Database, env: &Env<'a, 'b>, t1: Seq<u32>, t2: Seq<u32>, i: int)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, t1),
        tuple_ok(db, env.inputs@, t2),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        t1[env.posmap@[i - env.ctx@.len()].0 as int] == t2[env.posmap@[i - env.ctx@.len()].0 as int],
    ensures
        env_row(db, env, t1)[i] == env_row(db, env, t2)[i],
        env_row(db, env, t1).len() == env.ctx@.len() + env.posmap@.len(),
        env_row(db, env, t2).len() == env.ctx@.len() + env.posmap@.len(),
{
    lemma_env_col(db, env, t1, i);
    lemma_env_col(db, env, t2, i);
}

pub proof fn lemma_env_agree<'a, 'b>(db: Database, env: &Env<'a, 'b>, mask: Seq<bool>, t1: Seq<u32>, t2: Seq<u32>)
    requires
        env_ok(env, db),
        mask.len() == env.inputs@.len(),
        tuple_ok(db, env.inputs@, t1),
        tuple_ok(db, env.inputs@, t2),
        agree_on(t1, t2, mask),
    ensures
        env_agree(env_row(db, env, t1), env_row(db, env, t2), reads_of(env, mask)),
{
    let inputs = env.inputs@;
    let c0 = env.ctx@.len();
    lemma_tuple_row_k(db, inputs, t1, inputs.len());
    lemma_tuple_row_k(db, inputs, t2, inputs.len());
    let x = env_row(db, env, t1);
    let y = env_row(db, env, t2);
    let r = reads_of(env, mask);
    let a = svals_view(env.ctx@);
    assert(x.len() == y.len());
    assert forall|i: int| 0 <= i < x.len() && col_read_ok(i as nat, r) implies #[trigger] x[i] == y[i] by {
        if i < c0 {
            assert(x[i] == a[i]);
            assert(y[i] == a[i]);
        } else {
            lemma_env_col(db, env, t1, i);
            let k = env.posmap@[i - c0].0 as int;
            assert(mask[k]);
            assert(t1[k] == t2[k]);
            lemma_env_same_col(db, env, t1, t2, i);
        }
    }
}

pub proof fn lemma_reads_local<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, mask: Seq<bool>)
    requires
        env_ok(env, db),
        mask.len() == env.inputs@.len(),
        pred_reads(p, reads_of(env, mask)),
    ensures
        conj_local(db, env, p, mask),
{
    reveal(conj_local);
    let r = reads_of(env, mask);
    assert forall|t1: Seq<u32>, t2: Seq<u32>|
        #[trigger] agree_on(t1, t2, mask) && tuple_ok(db, env.inputs@, t1) && tuple_ok(db, env.inputs@, t2) implies
            eval_pred(db, env_row(db, env, t1), p) == eval_pred(db, env_row(db, env, t2), p) by {
        lemma_env_agree(db, env, mask, t1, t2);
        assert(db_agree(db, db, r));
        lemma_pred_local(db, db, env_row(db, env, t1), env_row(db, env, t2), p, r);
    }
}

} // verus!
