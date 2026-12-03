//! The input a planned subquery conjunct reads. `from_block::conj_mask` gives a conjunct with a subquery the set of every
//! input (unless it is an uncorrelated IN or comparison), so it is checked on joined tuples only. When every column
//! reference of the conjunct, at any depth (its subqueries included), is a context position or a column of one input
//! `k`, the conjunct is local to `{k}` (`conjunct_reads::lemma_reads_local`) and may filter `k` before the joins: its plan
//! (`subquery_conjunct_plans::SubEntry`) is then evaluated once per candidate row of `k` (`from_block::ev_single`, on a full tuple that
//! extends the row) instead of once per joined tuple. This is done when the plan answers a row cheaply (a constant,
//! a set probe, a comparison with a constant or a per-group scalar, a grouped lookup, answers precomputed for the
//! rows of `k`) or when `k` has few rows.
use vstd::prelude::*;
use crate::spec::ast::*;
use crate::spec::value::*;
use crate::exec::ast::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::planning::allowed_column_references::{allow_ok, pred_rd, col_pred};
use crate::agent::relations::tuple_lists::{bools, input_len_exec};
use crate::agent::relations::conjunct_reads::{reads_of, conj_local, lemma_reads_local};
use crate::agent::planning::subquery_conjunct_plans::SubEntry;

verus! {

/// Most rows of the input for a plan that is not cheap per row.
pub const SMALL_SUB: usize = 4096;

/// `{k}` when the planned conjunct `p` (plan `e`, current mask `m`: every input) reads only the context and input
/// `k`, and the plan suits a filter of `k`.
pub fn sub_mask<'a, 'b>(p: &EPred, env: &Env<'a, 'b>, e: &SubEntry<'a>, m: &Vec<bool>, Ghost(db): Ghost<Database>) -> (r: Option<Vec<bool>>)
    requires env_ok(env, db),
    ensures r matches Some(mk) ==> mk@.len() == env.inputs@.len() && conj_local(db, env, view_pred(*p), mk@),
{
    let n = env.inputs.len();
    if n < 2 || m.len() != n {
        return None;
    }
    match e {
        SubEntry::Plain => { return None; },
        _ => {},
    }
    // only conjuncts that read every input today
    let mut x: usize = 0;
    while x < n
        invariant n == m@.len(), x <= n,
        decreases n - x,
    {
        if !m[x] {
            return None;
        }
        x = x + 1;
    }
    let c0 = env.ctx.len();
    let w = env.posmap.len();
    proof { assert(posmap_ok(env.posmap@, env.inputs@)); }
    let mut pos = bools(w, false);
    col_pred(p, c0, &mut pos);
    let mut k: usize = n;
    let mut i: usize = 0;
    while i < w
        invariant
            w == env.posmap@.len(),
            n == env.inputs@.len(),
            posmap_ok(env.posmap@, env.inputs@),
            pos@.len() == w,
            i <= w,
            k <= n,
        decreases w - i,
    {
        if pos[i] {
            let ki = env.posmap[i].0;
            if k == n {
                k = ki;
            } else if k != ki {
                return None;
            }
        }
        i = i + 1;
    }
    if k >= n {
        return None;
    }
    let cheap = match e {
        SubEntry::Const(_) => true,
        SubEntry::InSet { .. } => true,
        SubEntry::CmpConst { .. } => true,
        SubEntry::Lookup { .. } => true,
        SubEntry::MemoCmp { .. } => true,
        SubEntry::IxSemi { pre, .. } => match pre { Some(pr) => pr.k == k, None => false },
        SubEntry::IxAgg { pre, .. } => match pre { Some(pr) => pr.k == k, None => false },
        _ => false,
    };
    if !cheap && input_len_exec(env, k, Ghost(db)) > SMALL_SUB {
        return None;
    }
    let mut mk = bools(n, false);
    mk.set(k, true);
    // the positions `reads_of(env, {k})` allows
    if c0 > usize::MAX - w {
        return None;
    }
    let hi = c0 + w;
    let mut allow: Vec<bool> = Vec::with_capacity(hi);
    let mut y: usize = 0;
    while y < hi
        invariant
            hi == c0 + w,
            c0 == env.ctx@.len(),
            w == env.posmap@.len(),
            n == env.inputs@.len(),
            posmap_ok(env.posmap@, env.inputs@),
            mk@.len() == n,
            y <= hi,
            allow@.len() == y,
            forall|j: int| 0 <= j < y ==> #[trigger] allow@[j] == (j < c0 || mk@[env.posmap@[j - c0].0 as int]),
        decreases hi - y,
    {
        let b = if y < c0 { true } else { mk[env.posmap[y - c0].0] };
        allow.push(b);
        y = y + 1;
    }
    let ghost rd = reads_of(env, mk@);
    proof {
        assert forall|j: int| 0 <= j < allow@.len() implies #[trigger] allow@[j] == (rd.ctx)(j as nat) by {}
        assert(allow_ok(allow@, rd));
    }
    if !pred_rd(p, &allow, Ghost(rd)) {
        return None;
    }
    proof { lemma_reads_local(db, env, view_pred(*p), mk@); }
    Some(mk)
}

} // verus!
