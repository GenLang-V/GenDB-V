//! TPC-H Q13 (customer distribution) over the flat `orders` and `customer` storages: per number of orders `c_count`
//! a customer has whose comment is `NOT LIKE $1`, the number of customers (`custdist`), by `custdist DESC,
//! c_count DESC`.
//!
//! Plan of a call (`query`):
//! 1. read `o_custkey`, `o_comment` and `c_custkey` as whole parts (`tables::read_cols`);
//! 2. the counting path (`count_hist`), for any pattern and any customer keys (no order, density or start of the
//!    keys is assumed):
//!    - phase 0 (`key_bounds`): the least and greatest customer key (`common::minmax`); a key range at most a small
//!      multiple of the row counts gives dense slots `key - base`, a wider one hashed slots (`keys`);
//!    - phase 1 (`scan`, over even orders ranges: one task with one worker, else up to 16 per worker, at most 512
//!      in all or 4 per worker if that is more, `scan_tasks`; the pool balances rows of uneven cost): the rows
//!      that pass `NOT LIKE` (a windowed byte scan for the
//!      pattern's segments or required literals, the lazy character matcher `common::like_text` for the rows it
//!      does not decide), then their slots appended to buckets of `SPAN` slots (exact rooms when even rooms
//!      overflow);
//!    - phase 2 (`count`, one task per bucket, or per part of a bucket holding more than its share of the rows):
//!      the number of counted orders of every slot;
//!    - phase 3 (`tally`, one task per customer range): each customer's count from its slot, tallied below
//!      `tally::HS`, larger counts listed;
//!    - the merge (`merge_hist`): the histogram of all counts, as long as the largest count needs;
//! 3. a row whose `LIKE` raises (with a customer) gives the statement's error at once (`like_error_answer`); the
//!    general path (`general`: serial, the verified `LIKE` on every orders row) runs when the counting path gives
//!    up: no customer, more than `2^32 - 1` orders or customers, `2^30` or more customers with hashed slots, a
//!    hash table that fails with three seeds, or a count of `2^32 - 1` or more;
//! 4. the answer rows from the histogram, merge-sorted (`answer::finish_rows`), or the statement's SQL error.
//!
//! Proof: the histogram is `hcount` of the normal form (`fast::lemma_tally_facts`), whose rows the statement's
//! meaning is (`denote`, `inner`, `answer`); the errors are `errors`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::exec::chars::*;
use crate::exec::fns::like::{ETok, view_toks, like_tokens_exec};
use crate::gendb_entry::{Answer, answer_meets, stores_ready};
use crate::gendb_entry::stores::{Stores, StoresView};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_params::Params;
use crate::query::param_domain;
use crate::agent::common::segments::*;
use crate::agent::common::text_rows::*;
use crate::agent::common::split::*;
use crate::agent::common::zeroed::*;
use crate::agent::common::minmax::*;
use crate::agent::common::tasks::run_all;
use crate::agent::common::like_text::toks_of;
use crate::agent::common::like_kmp::{Kmp, kmp_ok, kmp_new};
use crate::agent::common::runs::*;
use crate::agent::tables::*;
use crate::agent::normal::*;
use crate::agent::scan::*;
use crate::agent::count::*;
use crate::agent::tally::*;
use crate::agent::answer::*;
use crate::agent::fast::*;
use crate::agent::general::*;
use crate::agent::keys::*;

pub mod common;
pub mod tables;
pub mod normal;
pub mod denote;
pub mod inner;
pub mod answer;
pub mod errors;
pub mod fast;
pub mod scan;
pub mod count;
pub mod tally;
pub mod general;
pub mod keys;

verus! {

/// The range `split(n, k, t) .. split(n, k, t + 1)` holding `x < n`.
proof fn lemma_split_find(n: int, k: int, x: int) -> (t: int)
    requires n >= 0, k > 0, 0 <= x < n,
    ensures 0 <= t < k, split(n, k, t) <= x < split(n, k, t + 1),
{
    lemma_split(n, k, 0, k);
    lemma_split_find_from(n, k, x, 0)
}

/// `lemma_split_find`, searching from range `s` (`split(n, k, s) <= x`).
proof fn lemma_split_find_from(n: int, k: int, x: int, s: int) -> (t: int)
    requires n >= 0, k > 0, 0 <= x < n, 0 <= s < k, split(n, k, s) <= x,
    ensures 0 <= t < k, split(n, k, t) <= x < split(n, k, t + 1),
    decreases k - s,
{
    lemma_split(n, k, s, s + 1);
    lemma_split(n, k, s + 1, k);
    if x < split(n, k, s + 1) {
        s
    } else {
        lemma_split_find_from(n, k, x, s + 1)
    }
}

/// Phase 0: the least and greatest customer key.
fn key_bounds(c: &Cols, workers: usize, dispatch: &mut Dispatch) -> (r: (i64, i64))
    requires c.cck@.len() == c.nc, 1 <= workers <= MAX_WORKERS,
    ensures bounds_ok(c.cck@, 0, c.nc as int, r.0, r.1),
{
    let nc = c.nc;
    let nt = workers;
    let mut tasks: Vec<MinMaxTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, 1 <= nt <= MAX_WORKERS, nc == c.nc, c.cck@.len() == nc, tasks@.len() == t,
            forall|k: int| 0 <= k < t ==> (#[trigger] tasks@[k]).col@ == c.cck@ && tasks@[k].pre()
                && tasks@[k].lo == split(nc as int, nt as int, k) && tasks@[k].hi == split(nc as int, nt as int, k + 1),
        decreases nt - t,
    {
        proof { lemma_split(nc as int, nt as int, t as int, t + 1); lemma_split(nc as int, nt as int, t + 1, nt as int); }
        let lo = split_exec(nc, nt, t);
        let hi = split_exec(nc, nt, t + 1);
        tasks.push(MinMaxTask { col: c.cck, lo, hi });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = run_all(dispatch, tasks);
    let mut mn = i64::MAX;
    let mut mx = i64::MIN;
    proof { lemma_split(nc as int, nt as int, 0, nt as int); }
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, 1 <= nt, nc == c.nc, outs@.len() == nt, tv.len() == nt,
            forall|k: int| 0 <= k < nt ==> #[trigger] tv[k].post(outs@[k]) && tv[k].col@ == c.cck@
                && tv[k].lo == split(nc as int, nt as int, k) && tv[k].hi == split(nc as int, nt as int, k + 1),
            bounds_ok(c.cck@, 0, split(nc as int, nt as int, t as int), mn, mx),
        decreases nt - t,
    {
        let o = &outs[t];
        proof {
            assert(tv[t as int].post(outs@[t as int]));
            lemma_split(nc as int, nt as int, t as int, t + 1);
        }
        if o.mn < mn {
            mn = o.mn;
        }
        if o.mx > mx {
            mx = o.mx;
        }
        t = t + 1;
    }
    (mn, mx)
}

/// The tokens of the pattern `pat` as `LIKE` without ESCAPE reads it (escape backslash), prepared once per call.
fn pattern_tokens(pat: &[u8]) -> (toks: Vec<ETok>)
    ensures view_toks(toks@) == toks_of(pat@),
{
    let mut pv: Vec<u8> = Vec::with_capacity(pat.len());
    let mut k: usize = 0;
    while k < pat.len()
        invariant k <= pat@.len(), pv@ == pat@.subrange(0, k as int),
        decreases pat@.len() - k,
    {
        pv.push(pat[k]);
        k = k + 1;
        proof { assert(pv@ =~= pat@.subrange(0, k as int)); }
    }
    proof { assert(pv@ =~= pat@); }
    let pc = chars_exec(&pv);
    let mut ev: Vec<u8> = Vec::new();
    ev.push(0x5Cu8);
    proof { assert(ev@ =~= seq![0x5Cu8]); }
    let esc = Some(ev);
    like_tokens_exec(&pc, &esc)
}

/// A copy of the segment matcher (the segments are shared).
fn clone_m(m: &Option<SegM>) -> (r: Option<SegM>)
    ensures r == *m,
{
    match m {
        Some(sm) => Some(SegM { segs: sm.segs.clone(), gram: sm.gram, exact: sm.exact }),
        None => None,
    }
}

/// The facts the phase-1 tasks share, for task `k` of `nt`.
pub open spec fn scan_task_ok(task: ScanTask, c: Cols, pat: Seq<u8>, sm: Slots, nb: usize, nt: int, k: int) -> bool {
    &&& task.pre()
    &&& task.c == c && task.pat@ == pat && task.sm == sm && task.nb == nb
    &&& task.lo == split(c.no as int, nt, k) && task.hi == split(c.no as int, nt, k + 1)
}

/// The tasks of phase 1, which the pool hands to its workers as they come free, so that rows of uneven cost
/// balance: the costly rows (long or non-ASCII comments, rows that hold the pattern's literals) may lie together in
/// any part of the table, and nothing cheap tells where, so the rows are cut into many even ranges: up to 16 per
/// worker, a costly part of 1/16 of the rows still reaching every worker. Each task has fixed costs (its bucket
/// rooms, a key sample, its regions in phase 2): at most 512 tasks in all (but 4 per worker), each with at least
/// 1024 rows and 32 rows per bucket. One task for one worker.
fn scan_tasks(c: &Cols, nb: usize, workers: usize) -> (nt: usize)
    requires cols_wf(*c), 1 <= workers <= MAX_WORKERS, nb >= 1,
    ensures workers <= nt <= 16 * MAX_WORKERS,
{
    let no = c.no;
    if workers == 1 || no == 0 {
        return workers;
    }
    let most = if 16 * workers <= 512 { 16 * workers } else if 4 * workers >= 512 { 4 * workers } else { 512 };
    let by_rows = no / 1024;
    let by_buckets = no / nb / 32;
    let k = if by_rows < by_buckets { by_rows } else { by_buckets };
    if k <= workers { workers } else if k >= most { most } else { k }
}

/// Phase 1: the buckets of every orders row; `Err(x)` when a task stops: `x` a row whose `LIKE` raises, or
/// `usize::MAX`.
fn phase1(c: &Cols, m: &Option<SegM>, toks: &Arc<Vec<ETok>>, kp: &Arc<Kmp>, sm: &Slots, nb: usize, nt: usize, dispatch: &mut Dispatch,
    Ghost(pat): Ghost<Seq<u8>>, Ghost(ss): Ghost<Seq<Seq<u8>>>, Ghost(g): Ghost<Seq<u8>>) -> (r: Result<Vec<ScanOut>, usize>)
    requires
        cols_wf(*c), slots_ok(*c, *sm, nb), matcher_ok(*m, pat, ss, g), view_toks(toks@) == toks_of(pat), kmp_ok(view_toks(toks@), **kp), 1 <= nt,
        c.no <= u32::MAX, sm is Hash ==> hash_keys_ok(*sm, c.cck@) && c.nr <= c.nc,
    ensures
        r matches Ok(outs) ==> outs_ok(*c, pat, *sm, nb as int, outs@, nt as int)
            && forall|x: int| 0 <= x < c.no ==> #[trigger] like_ok_row(*c, pat, x),
        r matches Err(x) ==> (x < usize::MAX ==> x < c.no && !like_ok_row(*c, pat, x as int)),
{
    let no = c.no;
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, 1 <= nt, no == c.no, no <= u32::MAX,
            cols_wf(*c), slots_ok(*c, *sm, nb), matcher_ok(*m, pat, ss, g), view_toks(toks@) == toks_of(pat), kmp_ok(view_toks(toks@), **kp), tasks@.len() == t,
            sm is Hash ==> hash_keys_ok(*sm, c.cck@) && c.nr <= c.nc,
            forall|k: int| 0 <= k < t ==> #[trigger] scan_task_ok(tasks@[k], *c, pat, *sm, nb, nt as int, k),
        decreases nt - t,
    {
        proof { lemma_split(no as int, nt as int, t as int, t + 1); lemma_split(no as int, nt as int, t + 1, nt as int); }
        let lo = split_exec(no, nt, t);
        let hi = split_exec(no, nt, t + 1);
        let task = ScanTask { c: *c, m: clone_m(m), toks: toks.clone(), kp: kp.clone(), lo, hi, sm: clone_slots(sm), nb,
            pat: Ghost(pat), ss: Ghost(ss), g: Ghost(g) };
        tasks.push(task);
        t = t + 1;
    }
    let ghost tv = tasks@;
    proof {
        assert forall|k: int| 0 <= k < nt implies #[trigger] tasks@[k].pre() by {
            assert(scan_task_ok(tasks@[k], *c, pat, *sm, nb, nt as int, k));
        }
    }
    let outs = run_all(dispatch, tasks);
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, outs@.len() == nt, no == c.no,
            forall|k: int| 0 <= k < nt ==> #[trigger] tv[k].post(outs@[k]) && scan_task_ok(tv[k], *c, pat, *sm, nb, nt as int, k),
            forall|k: int| 0 <= k < t ==> (#[trigger] outs@[k]).ok,
        decreases nt - t,
    {
        if !outs[t].ok {
            proof {
                assert(tv[t as int].post(outs@[t as int]) && scan_task_ok(tv[t as int], *c, pat, *sm, nb, nt as int, t as int));
                lemma_split(no as int, nt as int, t as int, t + 1);
                lemma_split(no as int, nt as int, t + 1, nt as int);
            }
            return Err(outs[t].raised);
        }
        t = t + 1;
    }
    proof {
        lemma_split(no as int, nt as int, 0, nt as int);
        assert forall|x: int| 0 <= x < c.no implies #[trigger] like_ok_row(*c, pat, x) by {
            let k = lemma_split_find(no as int, nt as int, x);
            assert(tv[k].post(outs@[k]) && scan_task_ok(tv[k], *c, pat, *sm, nb, nt as int, k));
        }
        assert forall|k: int| 0 <= k < nt implies (#[trigger] outs@[k]).ok && bucket_ok(*c, pat, *sm, nb as int,
            outs@[k].buf@, outs@[k].st@, outs@[k].pos@, split(c.no as int, nt as int, k), split(c.no as int, nt as int, k + 1)) by {
            assert(tv[k].post(outs@[k]) && scan_task_ok(tv[k], *c, pat, *sm, nb, nt as int, k));
        }
    }
    Ok(outs)
}

/// The counted rows that phase 1 put in bucket `b` (saturating; it only sizes the parts of phase 2).
fn bucket_rows(outs: &Vec<ScanOut>, nt: usize, nb: usize, b: usize, Ghost(c): Ghost<Cols>, Ghost(pat): Ghost<Seq<u8>>,
    Ghost(sm): Ghost<Slots>) -> (r: usize)
    requires outs_ok(c, pat, sm, nb as int, outs@, nt as int), b < nb,
{
    let mut r: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant t <= nt, b < nb, outs_ok(c, pat, sm, nb as int, outs@, nt as int),
        decreases nt - t,
    {
        let o = &outs[t];
        proof { assert(o.ok && bucket_ok(c, pat, sm, nb as int, o.buf@, o.st@, o.pos@, split(c.no as int, nt as int, t as int), split(c.no as int, nt as int, t + 1))); }
        let d = o.pos[b] - o.st[b];
        r = if r <= usize::MAX - d { r + d } else { usize::MAX };
        t = t + 1;
    }
    r
}

/// A task of phase 2 shares the facts of the call.
pub open spec fn same_task(t: CountTask, c: Cols, pat: Seq<u8>, sm: Slots, ov: Seq<ScanOut>, nb: int, nt: int) -> bool {
    &&& t.c == c && t.pat@ == pat && t.sm == sm && t.outs@ == ov && t.nb == nb && t.nt == nt
    &&& t.b < nb && t.t0 <= t.t1 <= nt
}

/// Task `t` is part `k` of `g` of bucket `b`: the rows of the phase-1 tasks `split(nt, g, k) .. split(nt, g, k + 1)`.
pub open spec fn part_task(t: CountTask, b: int, g: int, k: int) -> bool {
    t.b == b && t.t0 == split(t.nt as int, g, k) && t.t1 == split(t.nt as int, g, k + 1)
}

/// The tasks of phase 2 from `base[b]` to `base[b + 1]` count bucket `b` in `base[b + 1] - base[b]` parts.
#[verifier::opaque]
pub open spec fn parts_ok(nt: int, tasks: Seq<CountTask>, base: Seq<usize>, upto: int) -> bool {
    &&& base.len() == upto + 1 && base[0] == 0 && base[upto] == tasks.len()
    &&& forall|b: int| 0 <= b <= upto ==> #[trigger] base[b] <= tasks.len()
    &&& forall|b: int| 0 <= b < upto ==> 1 <= base[b + 1] - #[trigger] base[b] <= nt
    &&& forall|b: int, k: int| #![trigger tasks[k], base[b]] 0 <= b < upto && base[b] <= k < base[b + 1] ==>
            part_task(tasks[k], b, base[b + 1] - base[b], k - base[b])
}

/// The parts of bucket `b`.
proof fn lemma_parts_at(nt: int, tasks: Seq<CountTask>, base: Seq<usize>, upto: int, b: int)
    requires parts_ok(nt, tasks, base, upto), 0 <= b < upto,
    ensures
        base.len() == upto + 1, base[upto] == tasks.len(), 1 <= base[b + 1] - base[b] <= nt, base[b + 1] <= tasks.len(),
        forall|k: int| base[b] <= k < base[b + 1] ==> #[trigger] part_task(tasks[k], b, base[b + 1] - base[b], k - base[b]),
{
    reveal(parts_ok);
    assert(base[b + 1] <= tasks.len());
    assert forall|k: int| base[b] <= k < base[b + 1] implies #[trigger] part_task(tasks[k], b, base[b + 1] - base[b], k - base[b]) by {
        assert(tasks[k] == tasks[k] && base[b] == base[b]);
    }
}

/// Append the `g` part tasks of bucket `b` (`parts_ok` up to `b + 1`).
fn add_parts(tasks: &mut Vec<CountTask>, base: &mut Vec<usize>, c: &Cols, outs: &Arc<Vec<ScanOut>>, nt: usize, nb: usize,
    b: usize, g: usize, sm: &Slots, Ghost(pat): Ghost<Seq<u8>>)
    requires
        b < nb, 1 <= g <= nt, parts_ok(nt as int, old(tasks)@, old(base)@, b as int),
        forall|q: int| 0 <= q < old(tasks)@.len() ==> #[trigger] same_task(old(tasks)@[q], *c, pat, *sm, outs@, nb as int, nt as int),
    ensures
        parts_ok(nt as int, final(tasks)@, final(base)@, b + 1),
        forall|q: int| 0 <= q < final(tasks)@.len() ==> #[trigger] same_task(final(tasks)@[q], *c, pat, *sm, outs@, nb as int, nt as int),
{
    let ghost tv0 = tasks@;
    let ghost bs0 = base@;
    proof { reveal(parts_ok); }
    let mut k: usize = 0;
    while k < g
        invariant
            k <= g, 1 <= g <= nt, b < nb, base@ == bs0, bs0.len() == b + 1, bs0[b as int] == tv0.len(),
            tasks@.len() == tv0.len() + k,
            forall|q: int| 0 <= q < tv0.len() ==> #[trigger] tasks@[q] == tv0[q],
            forall|q: int| 0 <= q < tv0.len() ==> #[trigger] same_task(tv0[q], *c, pat, *sm, outs@, nb as int, nt as int),
            forall|q: int| tv0.len() <= q < tasks@.len() ==> #[trigger] same_task(tasks@[q], *c, pat, *sm, outs@, nb as int, nt as int)
                && part_task(tasks@[q], b as int, g as int, q - tv0.len()),
        decreases g - k,
    {
        proof { lemma_split(nt as int, g as int, k as int, k + 1); lemma_split(nt as int, g as int, k + 1, g as int); }
        let t0 = split_exec(nt, g, k);
        let t1 = split_exec(nt, g, k + 1);
        tasks.push(CountTask { c: *c, outs: outs.clone(), nt, b, nb, t0, t1, sm: clone_slots(sm), pat: Ghost(pat) });
        k = k + 1;
    }
    base.push(tasks.len());
    proof {
        reveal(parts_ok);
        assert forall|b2: int, q: int| #![trigger tasks@[q], base@[b2]] 0 <= b2 < b + 1 && base@[b2] <= q < base@[b2 + 1] implies
            part_task(tasks@[q], b2, base@[b2 + 1] - base@[b2], q - base@[b2]) by {
            if b2 < b {
                assert(base@[b2] == bs0[b2] && base@[b2 + 1] == bs0[b2 + 1]);
                assert(bs0[b2 + 1] <= tv0.len());
                assert(tasks@[q] == tv0[q]);
                assert(part_task(tv0[q], b2, bs0[b2 + 1] - bs0[b2], q - bs0[b2]));
            } else {
                assert(base@[b2] == tv0.len() && base@[b2 + 1] - base@[b2] == g);
                assert(same_task(tasks@[q], *c, pat, *sm, outs@, nb as int, nt as int));
                assert(part_task(tasks@[q], b as int, g as int, q - tv0.len()));
            }
        }
        assert forall|b2: int| 0 <= b2 <= b + 1 implies #[trigger] base@[b2] <= tasks@.len() by {
            if b2 <= b { assert(base@[b2] == bs0[b2]); assert(bs0[b2] <= tv0.len()); }
        }
        assert forall|b2: int| 0 <= b2 < b + 1 implies 1 <= base@[b2 + 1] - #[trigger] base@[b2] <= nt by {
            if b2 < b { assert(base@[b2] == bs0[b2] && base@[b2 + 1] == bs0[b2 + 1]); }
        }
        assert forall|q: int| 0 <= q < tasks@.len() implies #[trigger] same_task(tasks@[q], *c, pat, *sm, outs@, nb as int, nt as int) by {
            if q < tv0.len() { assert(tasks@[q] == tv0[q]); }
        }
    }
}

/// Phase 2: the counts of every bucket. A bucket holding more than about `1 / nw` of the counted rows (`nw` the
/// workers) is counted in parts (groups of phase-1 outputs, one task each, at most `nw`), which are then added: one
/// hot bucket does not make phase 2 serial.
fn phase2(c: &Cols, outs: Vec<ScanOut>, nt: usize, nw: usize, nb: usize, sm: &Slots, dispatch: &mut Dispatch,
    Ghost(pat): Ghost<Seq<u8>>) -> (cnts: Vec<CountOut>)
    requires outs_ok(*c, pat, *sm, nb as int, outs@, nt as int), c.no <= u32::MAX, c.nr <= u32::MAX, 1 <= nw <= nt,
    ensures cnts_ok(*c, pat, *sm, nb as int, cnts@),
{
    // rows per bucket and in all
    let mut rows: Vec<usize> = Vec::new();
    let mut total: usize = 0;
    let mut b: usize = 0;
    while b < nb
        invariant b <= nb, rows@.len() == b, outs_ok(*c, pat, *sm, nb as int, outs@, nt as int),
        decreases nb - b,
    {
        let r = bucket_rows(&outs, nt, nb, b, Ghost(*c), Ghost(pat), Ghost(*sm));
        rows.push(r);
        total = if total <= usize::MAX - r { total + r } else { usize::MAX };
        b = b + 1;
    }
    let share = if total / nw == 0 { 1 } else { total / nw };
    let outs = Arc::new(outs);
    let mut tasks: Vec<CountTask> = Vec::new();
    let mut base: Vec<usize> = Vec::new();
    base.push(0);
    proof { reveal(parts_ok); }
    let mut b: usize = 0;
    while b < nb
        invariant
            b <= nb, rows@.len() == nb, 1 <= nw <= nt, parts_ok(nt as int, tasks@, base@, b as int), share >= 1,
            forall|q: int| 0 <= q < tasks@.len() ==> #[trigger] same_task(tasks@[q], *c, pat, *sm, outs@, nb as int, nt as int),
        decreases nb - b,
    {
        let g0 = rows[b] / share;
        let g = if g0 >= nw { nw } else if g0 == 0 { 1 } else { g0 };
        add_parts(&mut tasks, &mut base, c, &outs, nt, nb, b, g, sm, Ghost(pat));
        b = b + 1;
    }
    let ghost tv = tasks@;
    proof {
        assert forall|q: int| 0 <= q < tv.len() implies #[trigger] tv[q].pre() by {
            assert(same_task(tv[q], *c, pat, *sm, outs@, nb as int, nt as int));
        }
    }
    let mut parts = run_all(dispatch, tasks);
    // the buckets from the last: pop the parts (the last first) and add them
    let mut rev: Vec<CountOut> = Vec::new();
    let mut b: usize = nb;
    while b > 0
        invariant
            b <= nb, parts@.len() == base@[b as int], base@.len() == nb + 1, rev@.len() == nb - b, c.no <= u32::MAX, nt >= 1,
            parts_ok(nt as int, tv, base@, nb as int),
            forall|q: int| 0 <= q < tv.len() ==> #[trigger] same_task(tv[q], *c, pat, *sm, outs@, nb as int, nt as int),
            forall|q: int| 0 <= q < parts@.len() ==> #[trigger] tv[q].post(parts@[q]),
            forall|r: int| 0 <= r < rev@.len() ==> #[trigger] bucket_counts(*c, pat, *sm, nb - 1 - r, rev@[r].cnt@),
        decreases b,
    {
        let bb = b - 1;
        proof {
            lemma_parts_at(nt as int, tv, base@, nb as int, bb as int);
        }
        let g = base[b] - base[bb];
        proof {
            lemma_split(nt as int, g as int, g - 1, g as int);
            lemma_split(c.no as int, nt as int, split(nt as int, g as int, g - 1), nt as int);
        }
        let ghost q0 = parts@.len() - 1;
        let ghost p0 = parts@;
        proof {
            assert(base@[bb as int] <= q0 < base@[bb + 1]);
            assert(part_task(tv[q0], bb as int, g as int, q0 - base@[bb as int]));
            assert(same_task(tv[q0], *c, pat, *sm, outs@, nb as int, nt as int));
            assert(tv[q0].b == bb && tv[q0].t0 == split(nt as int, g as int, g - 1) && tv[q0].t1 == split(nt as int, g as int, g as int));
            assert(tv[q0].post(p0[q0]));
        }
        let mut acc = match parts.pop() { Some(o) => o.cnt, None => Vec::new() };
        proof { assert(acc@ == p0[q0].cnt@); }
        let mut k: usize = g - 1;
        while k > 0
            invariant
                k < g, 1 <= g <= nt, bb < nb, b == bb + 1, g == base@[b as int] - base@[bb as int], c.no <= u32::MAX,
                parts@.len() == base@[bb as int] + k, base@.len() == nb + 1,
                forall|q: int| base@[bb as int] <= q < base@[b as int] ==> #[trigger] part_task(tv[q], bb as int, g as int, q - base@[bb as int]),
                forall|q: int| 0 <= q < tv.len() ==> #[trigger] same_task(tv[q], *c, pat, *sm, outs@, nb as int, nt as int),
                base@[b as int] <= tv.len(),
                forall|q: int| 0 <= q < parts@.len() ==> #[trigger] tv[q].post(parts@[q]),
                part_counts(*c, pat, *sm, bb as int, acc@, split(c.no as int, nt as int, split(nt as int, g as int, k as int)), c.no as int),
            decreases k,
        {
            let ghost q = parts@.len() - 1;
            let ghost p1 = parts@;
            proof {
                assert(base@[bb as int] <= q < base@[bb + 1]);
                assert(part_task(tv[q], bb as int, g as int, q - base@[bb as int]));
                assert(same_task(tv[q], *c, pat, *sm, outs@, nb as int, nt as int));
                assert(tv[q].b == bb && tv[q].t0 == split(nt as int, g as int, k - 1) && tv[q].t1 == split(nt as int, g as int, k as int));
                lemma_split(nt as int, g as int, k - 1, k as int);
                lemma_split(nt as int, g as int, k as int, g as int);
                lemma_split(c.no as int, nt as int, split(nt as int, g as int, k - 1), split(nt as int, g as int, k as int));
                assert(tv[q].post(parts@[q]));
            }
            let x = match parts.pop() { Some(o) => o.cnt, None => Vec::new() };
            proof { assert(x@ == p1[q].cnt@); }
            add_counts(&mut acc, &x, Ghost(*c), Ghost(pat), Ghost(*sm), Ghost(bb as int),
                Ghost(split(c.no as int, nt as int, split(nt as int, g as int, k - 1))),
                Ghost(split(c.no as int, nt as int, split(nt as int, g as int, k as int))), Ghost(c.no as int));
            k = k - 1;
        }
        proof {
            lemma_split(nt as int, g as int, 0, g as int);
            lemma_split(c.no as int, nt as int, 0, nt as int);
            assert forall|e: int| 0 <= e < acc@.len() implies #[trigger] acc@[e] as int == tot(*c, pat, *sm, slot_lo(bb as int, c.nr as int) + e) by {}
        }
        rev.push(CountOut { cnt: acc });
        b = bb;
    }
    // the buckets in order
    let mut cnts: Vec<CountOut> = Vec::new();
    while rev.len() > 0
        invariant
            rev@.len() + cnts@.len() == nb,
            forall|r: int| 0 <= r < rev@.len() ==> #[trigger] bucket_counts(*c, pat, *sm, nb - 1 - r, rev@[r].cnt@),
            forall|r: int| 0 <= r < cnts@.len() ==> #[trigger] bucket_counts(*c, pat, *sm, r, cnts@[r].cnt@),
        decreases rev@.len(),
    {
        let ghost r = rev@.len() - 1;
        proof { assert(bucket_counts(*c, pat, *sm, nb - 1 - r, rev@[r].cnt@)); }
        match rev.pop() {
            Some(o) => { cnts.push(o); },
            None => {},
        }
    }
    cnts
}

/// Phase 3: the tallies of the customer ranges `split(nc, n3, t) .. split(nc, n3, t + 1)`.
fn phase3(c: &Cols, cnts: Vec<CountOut>, nb: usize, sm: &Slots, n3: usize, dispatch: &mut Dispatch,
    Ghost(pat): Ghost<Seq<u8>>) -> (touts: Vec<TallyOut>)
    requires
        keys_in(*c, *sm), cnts_ok(*c, pat, *sm, nb as int, cnts@), c.nr <= u32::MAX,
        forall|s: int| 0 <= s < c.nr ==> bucket(s) < nb, 1 <= n3,
    ensures
        touts@.len() == n3,
        forall|t: int| 0 <= t < n3 ==> #[trigger] tally_ok(*c, pat, *sm, touts@[t].hist@, touts@[t].big@,
            split(c.nc as int, n3 as int, t), split(c.nc as int, n3 as int, t + 1)),
{
    let nc = c.nc;
    let cnts = Arc::new(cnts);
    let mut tasks: Vec<TallyTask> = Vec::new();
    let mut t: usize = 0;
    while t < n3
        invariant
            t <= n3, 1 <= n3, nc == c.nc, tasks@.len() == t,
            keys_in(*c, *sm), cnts_ok(*c, pat, *sm, nb as int, cnts@), c.nr <= u32::MAX,
            forall|s: int| 0 <= s < c.nr ==> bucket(s) < nb,
            forall|k: int| 0 <= k < t ==> (#[trigger] tasks@[k]).pre() && tasks@[k].c == *c && tasks@[k].pat@ == pat
                && tasks@[k].sm == *sm && tasks@[k].lo == split(nc as int, n3 as int, k)
                && tasks@[k].hi == split(nc as int, n3 as int, k + 1),
        decreases n3 - t,
    {
        proof { lemma_split(nc as int, n3 as int, t as int, t + 1); lemma_split(nc as int, n3 as int, t + 1, n3 as int); }
        let lo = split_exec(nc, n3, t);
        let hi = split_exec(nc, n3, t + 1);
        tasks.push(TallyTask { c: *c, cnts: cnts.clone(), nb, lo, hi, sm: clone_slots(sm), pat: Ghost(pat) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let touts = run_all(dispatch, tasks);
    proof {
        assert forall|k: int| 0 <= k < n3 implies #[trigger] tally_ok(*c, pat, *sm, touts@[k].hist@, touts@[k].big@,
            split(c.nc as int, n3 as int, k), split(c.nc as int, n3 as int, k + 1)) by {
            assert(tv[k].post(touts@[k]));
        }
    }
    touts
}

/// The merged histogram: entry `v` is the number of customers with count `v`, and every count is below its length.
pub open spec fn merged_ok(c: Cols, pat: Seq<u8>, sm: Slots, hist: Seq<u64>) -> bool {
    &&& HS <= hist.len() <= u32::MAX as int + 1
    &&& forall|v: int| 0 <= v < hist.len() ==> #[trigger] hist[v] as int == hc(c, pat, sm, v, 0, c.nc as int)
    &&& forall|i: int| 0 <= i < c.nc ==> #[trigger] ctot(c, pat, sm, i) < hist.len()
}

/// The merge of the phase-3 tallies, `None` when a count reaches `u32::MAX` (impossible: below `no` orders).
fn merge_hist(c: &Cols, touts: &Vec<TallyOut>, n3: usize, Ghost(pat): Ghost<Seq<u8>>, Ghost(sm): Ghost<Slots>)
    -> (r: Option<Vec<u64>>)
    requires
        touts@.len() == n3, 1 <= n3, c.nc <= u32::MAX,
        forall|t: int| 0 <= t < n3 ==> #[trigger] tally_ok(*c, pat, sm, touts@[t].hist@, touts@[t].big@,
            split(c.nc as int, n3 as int, t), split(c.nc as int, n3 as int, t + 1)),
    ensures r matches Some(hist) ==> merged_ok(*c, pat, sm, hist@),
{
    let nc = c.nc;
    proof { lemma_split(nc as int, n3 as int, 0, n3 as int); }
    // the largest listed count
    let mut mx: u64 = 0;
    let mut t: usize = 0;
    while t < n3
        invariant
            t <= n3, touts@.len() == n3,
            forall|t2: int, q: int| 0 <= t2 < t && 0 <= q < touts@[t2].big@.len() ==> #[trigger] touts@[t2].big@[q] <= mx,
        decreases n3 - t,
    {
        let big = &touts[t].big;
        let mut q: usize = 0;
        while q < big.len()
            invariant
                t < n3, touts@.len() == n3, big == touts@[t as int].big, q <= big@.len(),
                forall|t2: int, q2: int| 0 <= t2 < t && 0 <= q2 < touts@[t2].big@.len() ==> #[trigger] touts@[t2].big@[q2] <= mx,
                forall|q2: int| 0 <= q2 < q ==> #[trigger] big@[q2] <= mx,
            decreases big@.len() - q,
        {
            if big[q] > mx {
                mx = big[q];
            }
            q = q + 1;
        }
        t = t + 1;
    }
    if mx >= u32::MAX as u64 {
        return None;
    }
    let len: usize = if (mx as usize) < HS { HS } else { mx as usize + 1 };
    let mut hist = zeros_u64(len);
    proof {
        assert forall|v: int| 0 <= v < len implies #[trigger] hist@[v] as int == hc(*c, pat, sm, v, 0, 0) by {}
    }
    let mut t: usize = 0;
    while t < n3
        invariant
            t <= n3, 1 <= n3, touts@.len() == n3, nc == c.nc, nc <= u32::MAX, hist@.len() == len, HS <= len,
            len <= u32::MAX as int + 1, (mx as int) < len,
            forall|t2: int| 0 <= t2 < n3 ==> #[trigger] tally_ok(*c, pat, sm, touts@[t2].hist@, touts@[t2].big@,
                split(nc as int, n3 as int, t2), split(nc as int, n3 as int, t2 + 1)),
            forall|t2: int, q: int| 0 <= t2 < n3 && 0 <= q < touts@[t2].big@.len() ==> #[trigger] touts@[t2].big@[q] <= mx,
            forall|v: int| 0 <= v < len ==> #[trigger] hist@[v] as int == hc(*c, pat, sm, v, 0, split(nc as int, n3 as int, t as int)),
        decreases n3 - t,
    {
        let o = &touts[t];
        let ghost lo_t = split(nc as int, n3 as int, t as int);
        let ghost hi_t = split(nc as int, n3 as int, t + 1);
        proof {
            lemma_split(nc as int, n3 as int, t as int, t + 1);
            lemma_split(nc as int, n3 as int, t + 1, n3 as int);
            assert(tally_ok(*c, pat, sm, o.hist@, o.big@, lo_t, hi_t));
        }
        let ghost h0 = hist@;
        // the counts below `HS`
        let mut v: usize = 0;
        while v < HS
            invariant
                v <= HS, HS <= len, hist@.len() == len, o.hist@.len() == HS, nc <= u32::MAX, 0 <= lo_t <= hi_t <= nc,
                forall|w: int| 0 <= w < len ==> #[trigger] h0[w] as int == hc(*c, pat, sm, w, 0, lo_t),
                forall|w: int| 0 <= w < HS ==> #[trigger] o.hist@[w] as int == hc(*c, pat, sm, w, lo_t, hi_t),
                forall|w: int| 0 <= w < v ==> #[trigger] hist@[w] as int == hc(*c, pat, sm, w, 0, hi_t),
                forall|w: int| v <= w < len ==> #[trigger] hist@[w] == h0[w],
            decreases HS - v,
        {
            proof {
                lemma_hc_add(*c, pat, sm, v as int, 0, lo_t, hi_t);
                lemma_hc_bound(*c, pat, sm, v as int, 0, hi_t);
            }
            hist[v] = hist[v] + o.hist[v];
            v = v + 1;
        }
        // the listed counts
        let big = &o.big;
        let ghost h1 = hist@;
        let mut q: usize = 0;
        while q < big.len()
            invariant
                q <= big@.len(), big == o.big, HS <= len, hist@.len() == len, nc <= u32::MAX, 0 <= lo_t <= hi_t <= nc,
                (mx as int) < len, forall|q2: int| 0 <= q2 < big@.len() ==> #[trigger] big@[q2] <= mx,
                forall|q2: int| 0 <= q2 < big@.len() ==> #[trigger] big@[q2] >= HS,
                forall|w: int| w >= HS ==> #[trigger] occ64(big@, w) == hc(*c, pat, sm, w, lo_t, hi_t),
                forall|w: int| 0 <= w < HS ==> #[trigger] hist@[w] as int == hc(*c, pat, sm, w, 0, hi_t),
                forall|w: int| HS <= w < len ==> #[trigger] hist@[w] as int
                    == hc(*c, pat, sm, w, 0, lo_t) + occ64(big@.subrange(0, q as int), w),
            decreases big@.len() - q,
        {
            let w = big[q] as usize;
            proof {
                assert(big@[q as int] <= mx);
                lemma_occ64_prefix(big@, q as int, w as int);
                lemma_occ64_prefix_le(big@, q + 1, w as int);
                lemma_hc_add(*c, pat, sm, w as int, 0, lo_t, hi_t);
                lemma_hc_bound(*c, pat, sm, w as int, 0, hi_t);
            }
            hist[w] = hist[w] + 1;
            proof {
                assert forall|w2: int| HS <= w2 < len implies #[trigger] hist@[w2] as int
                    == hc(*c, pat, sm, w2, 0, lo_t) + occ64(big@.subrange(0, q + 1), w2) by {
                    lemma_occ64_prefix(big@, q as int, w2);
                }
            }
            q = q + 1;
        }
        proof {
            assert(big@.subrange(0, big@.len() as int) =~= big@);
            assert forall|w: int| 0 <= w < len implies #[trigger] hist@[w] as int == hc(*c, pat, sm, w, 0, hi_t) by {
                if w >= HS {
                    lemma_hc_add(*c, pat, sm, w, 0, lo_t, hi_t);
                }
            }
        }
        t = t + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < c.nc implies #[trigger] ctot(*c, pat, sm, i) < len by {
            let v = ctot(*c, pat, sm, i) as int;
            if v >= HS {
                let t = lemma_split_find(nc as int, n3 as int, i);
                let lo_t = split(nc as int, n3 as int, t);
                let hi_t = split(nc as int, n3 as int, t + 1);
                assert(tally_ok(*c, pat, sm, touts@[t].hist@, touts@[t].big@, lo_t, hi_t));
                lemma_hc_pos(*c, pat, sm, i, lo_t, hi_t);
                assert(occ64(touts@[t].big@, v) >= 1);
                lemma_occ64_pos(touts@[t].big@, v);
                let q = choose|q: int| 0 <= q < touts@[t].big@.len() && touts@[t].big@[q] as int == v;
                assert(touts@[t].big@[q] <= mx);
            }
        }
    }
    Some(hist)
}

/// The counting path: the histogram of the counts; `Err(x)`: `x` an orders row whose `LIKE` raises (with a
/// customer), or `usize::MAX` when one of the path's run-time conditions fails.
#[verifier::rlimit(30)]
fn count_hist(c: &Cols, pat: &[u8], segm: Option<(Segs, Ghost<Seq<Seq<u8>>>)>, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>) -> (r: Result<Vec<u64>, usize>)
    requires
        cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS,
        segm matches Some((s, ss)) ==> segs_view_ok(&s, ss@) && seg_pattern(ss@) == pat@,
    ensures
        r matches Ok(hist) ==> likes_ok(sv, pat@) && hist_facts(sv, pat@, hist@),
        r matches Err(x) ==> (x < usize::MAX ==> x < n_o(sv) && n_c(sv) > 0 && like_j(sv, pat@, x as int) is Err),
{
    let no = c.no;
    let nc = c.nc;
    if nc == 0 || no > 0xffff_ffff || nc > 0xffff_ffff {
        return Err(usize::MAX);
    }
    proof { reveal(parts_shape); }
    let (mn, mx) = key_bounds(c, workers, dispatch);
    // dense slots `mn ..= mx` when the range is at most twice the rows plus a little (their counts are built and
    // read once), else hashed slots: customer row `i` is slot `i`
    let width = (mx as i128) - (mn as i128) + 1;
    let limit = 2 * ((no as i128) + (nc as i128)) + 16 * (SPAN as i128);
    let dense = 1 <= width && width <= 0xffff_ffff && width <= limit;
    if !dense && nc >= 0x4000_0000 {
        return Err(usize::MAX);
    }
    let nr: usize = if dense { width as usize } else { nc };
    let sm: Slots = if dense {
        Slots::Dense { base: mn }
    } else {
        // one worker reading at least as many orders as there are customers: small tables, looked up table by table
        match build_slots(c.cck, workers, workers == 1 && no >= nc, dispatch) {
            Some(h) => h,
            None => { return Err(usize::MAX); },
        }
    };
    let c2 = Cols { ock: c.ock, offs: c.offs, bytes: c.bytes, cck: c.cck, no, nc, nbytes: c.nbytes, nr };
    let nb = (nr - 1) / SPAN + 1;
    proof {
        assert(cols_ok(c2, sv));
        assert(cols_wf(c2));
        assert forall|i: int| 0 <= i < c2.nr implies bucket(i) < nb by {}
        if dense {
            assert forall|i: int| 0 <= i < c2.nc implies 0 <= #[trigger] slot_of(sm, c2.cck@[i]) < c2.nr by {
                assert(mn <= c.cck@[i] <= mx);
            }
        }
        assert(slots_ok(c2, sm, nb));
        assert(keys_in(c2, sm));
        assert(sm is Hash ==> hash_keys_ok(sm, c2.cck@) && c2.nr <= c2.nc);
        lemma_slots_inj(c2, sm);
    }
    // the segment matcher: the segments of a pattern `%s1%...%sk%`, else the required literals of a pattern that does
    // not start with a literal (one that does is decided at a row's first characters)
    let toks0 = pattern_tokens(pat);
    let anchored = toks0.len() > 0 && match &toks0[0] { ETok::Lit(_) => true, _ => false };
    let ghost mut ss: Seq<Seq<u8>> = Seq::empty();
    let ghost mut g: Seq<u8> = Seq::empty();
    let m: Option<SegM> = match segm {
        Some((s, ssg)) => {
            let (gram, gg) = choose_gram(c.bytes, c.nbytes, &s, ssg);
            proof { ss = ssg@; g = gg@; }
            Some(SegM { segs: Arc::new(s), gram, exact: true })
        },
        None => match if anchored { None } else { required_runs(&toks0) } {
            Some((s, ssg)) => {
                let (gram, gg) = choose_gram(c.bytes, c.nbytes, &s, ssg);
                proof {
                    ss = ssg@;
                    g = gg@;
                    assert(filter_ok(pat@, ss));
                }
                Some(SegM { segs: Arc::new(s), gram, exact: false })
            },
            None => None,
        },
    };
    let kp = Arc::new(kmp_new(&toks0));
    let toks = Arc::new(toks0);
    let nt = scan_tasks(&c2, nb, workers);
    let outs = match phase1(&c2, &m, &toks, &kp, &sm, nb, nt, dispatch, Ghost(pat@), Ghost(ss), Ghost(g)) {
        Ok(o) => o,
        Err(x) => {
            proof {
                if x < usize::MAX {
                    lemma_like_same(c2, sv, pat@, x as int);
                }
            }
            return Err(x);
        },
    };
    let cnts = phase2(&c2, outs, nt, workers, nb, &sm, dispatch, Ghost(pat@));
    let n3 = workers;
    let touts = phase3(&c2, cnts, nb, &sm, n3, dispatch, Ghost(pat@));
    let hist = match merge_hist(&c2, &touts, n3, Ghost(pat@), Ghost(sm)) {
        Some(h) => h,
        None => { return Err(usize::MAX); },
    };
    proof {
        lemma_tally_facts(c2, sv, pat@, sm);
        assert forall|v: int| 0 <= v < hist@.len() implies #[trigger] hist@[v] as int == hcount(sv, pat@, v, n_c(sv)) by {
            assert(hist@[v] as int == hc(c2, pat@, sm, v, 0, nc as int));
        }
        assert forall|i: int| 0 <= i < n_c(sv) implies #[trigger] ccnt(sv, pat@, i) < hist@.len() by {
            assert(ctot(c2, pat@, sm, i) < hist@.len());
        }
        assert forall|v: int| 0 <= v < hist@.len() implies #[trigger] hist@[v] <= i64::MAX by {
            lemma_hc_bound(c2, pat@, sm, v, 0, nc as int);
        }
    }
    Ok(hist)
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
    proof { assert(params.p0@ == pat_of(ps)); }
    let segm = parse_segments(params.p0);
    match count_hist(&c, params.p0, segm, workers, dispatch, Ghost(sv)) {
        Ok(hist) => {
            let rows = finish_rows(&hist, Ghost(sv), Ghost(ps));
            return Ok(Answer::Rows(rows));
        },
        Err(x) => {
            if x < usize::MAX {
                // a raising `LIKE` with a customer: the statement's error (no rerun of the rows)
                return Ok(like_error_answer(Ghost(sv), Ghost(ps), x));
            }
        },
    }
    let a = general(&c, params.p0, Ghost(sv), Ghost(ps));
    Ok(a)
}

} // verus!
