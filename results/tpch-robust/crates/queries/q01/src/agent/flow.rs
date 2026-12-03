//! Bounded scan tables and their runs.
//!
//! A scan task's table holds at most `cap` slots (`task::ScanTask`). When it is full, and at the end of the task's
//! range, `flush` splits it by key partition (`part::find_part`, `split_all`) into one run per partition,
//! appends each run to its partition's list and empties the table in place (`clear_index`), keeping its
//! allocations. `seg_ok` states the runs of one partition of one task: run `k` holds the groups of rows
//! `[bnd[k], bnd[k + 1])`, consecutive segments covering the task's range. `merge_runs` merges one partition's runs of
//! every task, in row order, into one table (`merge::merge_table`); `RunTask` does it in a `fork_join` task and
//! finishes the partition (`chunk::finish_part`).
//!
//! A row is scanned once; a group meets the cost of a slot once per segment it appears in, in cached tables.
use vstd::prelude::*;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::columns::*;
use crate::link::query::*;
use crate::agent::accum::*;
use crate::agent::scan::*;
use crate::agent::table::*;
use crate::agent::merge::*;
use crate::agent::part::*;
use crate::agent::task::*;
use crate::agent::chunk::*;

verus! {

/// The runs `gs` of partition `p` over the consecutive segments `bnd` covering rows `[lo, hi)`.
pub open spec fn seg_ok(pd: int, c: Cols, lo: int, hi: int, bnd: Seq<usize>, gs: Seq<Groups>, pf: Seq<usize>, p: u64, small: bool) -> bool {
    &&& bnd.len() == gs.len() + 1
    &&& bnd[0] == lo
    &&& bnd[gs.len() as int] == hi
    &&& forall|k: int| 0 <= k <= gs.len() ==> lo <= #[trigger] bnd[k] <= hi
    &&& forall|k: int| 0 <= k < gs.len() ==> #[trigger] run_at(pd, c, bnd, gs, k, pf, p, small)
}

/// Run `k` holds the groups of partition `p` over rows `[bnd[k], bnd[k + 1])`.
pub open spec fn run_at(pd: int, c: Cols, bnd: Seq<usize>, gs: Seq<Groups>, k: int, pf: Seq<usize>, p: u64, small: bool) -> bool {
    &&& bnd[k] <= bnd[k + 1]
    &&& part_ok(pd, c, bnd[k] as int, bnd[k + 1] as int, gs[k], pf, p, (p + 1) as u64, small)
}

/// A run of the segment after the last one extends the runs to the segment's end.
pub proof fn lemma_seg_push(pd: int, c: Cols, lo: int, mid: int, b: usize, bnd: Seq<usize>, gs: Seq<Groups>, g: Groups,
    pf: Seq<usize>, p: u64, small: bool)
    requires
        seg_ok(pd, c, lo, mid, bnd, gs, pf, p, small),
        mid <= b,
        part_ok(pd, c, mid, b as int, g, pf, p, (p + 1) as u64, small),
    ensures seg_ok(pd, c, lo, b as int, bnd.push(b), gs.push(g), pf, p, small),
{
    let b2 = bnd.push(b);
    let g2 = gs.push(g);
    assert(b2[0] == bnd[0]);
    assert(lo <= bnd[0] <= mid);
    assert(bnd[gs.len() as int] == mid);
    assert forall|k: int| 0 <= k <= g2.len() implies lo <= #[trigger] b2[k] <= b by {
        if k < bnd.len() {
            assert(b2[k] == bnd[k]);
        }
    }
    assert forall|k: int| 0 <= k < g2.len() implies #[trigger] run_at(pd, c, b2, g2, k, pf, p, small) by {
        assert(b2[k] == bnd[k]);
        if k < gs.len() {
            assert(run_at(pd, c, bnd, gs, k, pf, p, small));
            assert(b2[k + 1] == bnd[k + 1] && g2[k] == gs[k]);
        } else {
            assert(g2[k] == g);
            assert(b2[k + 1] == b);
        }
    }
}

/// An empty table with its indexes in order is the table of no rows.
pub proof fn lemma_empty_tab(pd: int, c: Cols, lo: int, t: Table, small: bool)
    requires t.g.slots@.len() == 0, index_ok(c, t),
    ensures tab_ok(pd, c, lo, lo, t, small),
{
}

/// Zeroes the indexes of a table (its one-byte key entries and its buckets), keeping their allocations.
pub fn clear_index(c: &Cols, t: &mut Table)
    requires cols_wf(*c), index_ok(*c, *old(t)),
    ensures
        final(t).g == old(t).g,
        final(t).mask == old(t).mask,
        final(t).mask <= MASK_MAX,
        final(t).idx@.len() == IDX_LEN,
        forall|code: int| 0 <= code < IDX_LEN ==> #[trigger] final(t).idx@[code] == 0,
        final(t).head@.len() == final(t).mask + 1,
        forall|b: int| 0 <= b < final(t).head@.len() ==> #[trigger] final(t).head@[b] == 0,
        final(t).next@.len() == 0,
{
    let ng = t.g.slots.len();
    let ghost slots0 = t.g.slots@;
    let ghost idx0 = t.idx@;
    let ghost g0 = t.g;
    let mut s: usize = 0;
    while s < ng
        invariant
            cols_wf(*c), ng == slots0.len(), s <= ng,
            t.g == g0, g0.slots@ == slots0, groups_ok(*c, g0),
            idx_ok(*c, slots0, ng as int, idx0),
            t.idx@.len() == IDX_LEN,
            forall|code: int| 0 <= code < IDX_LEN && #[trigger] t.idx@[code] != 0 ==> t.idx@[code] == idx0[code] && idx0[code] - 1 >= s,
            t.mask == old(t).mask, t.head == old(t).head, t.next == old(t).next,
        decreases ng - s,
    {
        proof {
            assert(group_at(*c, g0, s as int));
        }
        let ka = t.g.keys[s];
        let ghost r = slots0[s as int].rep as int;
        let ghost idx1 = t.idx@;
        if ka.m - ka.o == 1 && ka.e - ka.m == 1 {
            let code = (t.g.kb[ka.o] as usize) * 256 + (t.g.kb[ka.m] as usize);
            t.idx.set(code, 0);
            proof {
                assert(arena_rf(g0, s as int)[0] == g0.kb@[ka.o as int]);
                assert(arena_ls(g0, s as int)[0] == g0.kb@[ka.m as int]);
                assert forall|x: int| 0 <= x < IDX_LEN && #[trigger] t.idx@[x] != 0 implies t.idx@[x] == idx0[x] && idx0[x] - 1 >= s + 1 by {
                    assert(t.idx@[x] == idx1[x]);
                    if idx0[x] - 1 == s {
                        assert(short_key(*c, r) && row_code(*c, r) == x);
                    }
                }
            }
        } else {
            proof {
                assert forall|x: int| 0 <= x < IDX_LEN && #[trigger] t.idx@[x] != 0 implies t.idx@[x] == idx0[x] && idx0[x] - 1 >= s + 1 by {
                    if idx0[x] - 1 == s {
                        assert(short_key(*c, r));
                    }
                }
            }
        }
        s = s + 1;
    }
    proof {
        assert forall|code: int| 0 <= code < IDX_LEN implies #[trigger] t.idx@[code] == 0 by {
            if t.idx@[code] != 0 {
                assert(idx0[code] - 1 < ng);
            }
        }
    }
    let nb = t.head.len();
    let mut b: usize = 0;
    while b < nb
        invariant
            nb == t.head@.len(), b <= nb,
            forall|x: int| 0 <= x < b ==> #[trigger] t.head@[x] == 0,
            t.g == g0, t.mask == old(t).mask, t.next == old(t).next,
            t.idx@.len() == IDX_LEN,
            forall|code: int| 0 <= code < IDX_LEN ==> #[trigger] t.idx@[code] == 0,
        decreases nb - b,
    {
        t.head.set(b, 0);
        b = b + 1;
    }
    t.next.clear();
}

/// The slots `src` of `tv`, in order, are those of slots `[0, s)` in partition `p`, and `ov` holds them.
pub open spec fn pick_ok(c: Cols, tv: Seq<Acc>, ov: Seq<Acc>, src: Seq<int>, pf: Seq<usize>, p: u64, s: int) -> bool {
    &&& src.len() == ov.len()
    &&& forall|j: int| 0 <= j < src.len() ==> 0 <= #[trigger] src[j] < s && ov[j] == tv[src[j]]
            && key_part(c, tv[src[j]].rep as int, pf) == p
    &&& forall|j: int, k: int| 0 <= j < k < src.len() ==> #[trigger] src[j] < #[trigger] src[k]
    &&& forall|u: int| 0 <= u < s && key_part(c, (#[trigger] tv[u]).rep as int, pf) == p ==>
            exists|j: int| 0 <= j < src.len() && src[j] == u
}

/// Slot `s` of another partition keeps the picks.
pub proof fn lemma_pick_skip(c: Cols, tv: Seq<Acc>, ov: Seq<Acc>, src: Seq<int>, pf: Seq<usize>, p: u64, s: int)
    requires pick_ok(c, tv, ov, src, pf, p, s), 0 <= s < tv.len(), key_part(c, tv[s].rep as int, pf) != p,
    ensures pick_ok(c, tv, ov, src, pf, p, s + 1),
{
}

/// Slot `s` of partition `p` is picked next.
pub proof fn lemma_pick_push(c: Cols, tv: Seq<Acc>, ov: Seq<Acc>, src: Seq<int>, pf: Seq<usize>, p: u64, s: int)
    requires pick_ok(c, tv, ov, src, pf, p, s), 0 <= s < tv.len(), key_part(c, tv[s].rep as int, pf) == p,
    ensures pick_ok(c, tv, ov.push(tv[s]), src.push(s), pf, p, s + 1),
{
    let src2 = src.push(s);
    let ov2 = ov.push(tv[s]);
    assert forall|j: int| 0 <= j < src2.len() implies 0 <= #[trigger] src2[j] < s + 1 && ov2[j] == tv[src2[j]]
        && key_part(c, tv[src2[j]].rep as int, pf) == p by {
        if j < src.len() { assert(src2[j] == src[j] && ov2[j] == ov[j]); }
    }
    assert forall|j: int, k: int| 0 <= j < k < src2.len() implies #[trigger] src2[j] < #[trigger] src2[k] by {
        if k < src.len() { assert(src2[j] == src[j] && src2[k] == src[k]); } else { assert(src2[j] == src[j]); }
    }
    assert forall|u: int| 0 <= u < s + 1 && key_part(c, (#[trigger] tv[u]).rep as int, pf) == p implies
        exists|j: int| 0 <= j < src2.len() && src2[j] == u by {
        if u < s {
            let j = choose|j: int| 0 <= j < src.len() && src[j] == u;
            assert(src2[j] == u);
        } else {
            assert(src2[src.len() as int] == u);
        }
    }
}

/// The groups of every partition of a table over `[lo, hi)`, in one pass over its slots (`pids`: their partitions,
/// `cnt`: slots per partition, `avg`: key bytes per slot).
pub fn split_all(c: &Cols, lo: usize, hi: usize, Ghost(pd): Ghost<int>, Ghost(small): Ghost<bool>, Ghost(pf): Ghost<Seq<usize>>,
    np: u64, t: &Groups, pids: &Vec<u8>, cnt: &Vec<usize>, avg: usize) -> (outs: Vec<Groups>)
    requires
        cols_wf(*c),
        pf.len() < 64, np == pnum(pf),
        part_ok(pd, *c, lo as int, hi as int, *t, pf, 0, np, small),
        pids@.len() == t.slots@.len(),
        cnt@.len() == np,
        forall|s: int| 0 <= s < pids@.len() ==> #[trigger] pids@[s] as u64 == key_part(*c, t.slots@[s].rep as int, pf),
    ensures
        outs@.len() == np,
        forall|q: int| 0 <= q < np ==> part_ok(pd, *c, lo as int, hi as int, #[trigger] outs@[q], pf, q as u64, (q + 1) as u64, small),
{
    let ghost tv = t.slots@;
    let mut outs: Vec<Groups> = Vec::with_capacity(np as usize);
    let ghost mut srcs: Seq<Seq<int>> = Seq::empty();
    let mut p: u64 = 0;
    while p < np
        invariant
            p <= np, cnt@.len() == np,
            outs@.len() == p, srcs.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] outs@[q]).slots@.len() == 0 && groups_ok(*c, outs@[q]) && srcs[q].len() == 0,
        decreases np - p,
    {
        let ns = cnt[p as usize];
        let nb = match ns.checked_mul(avg) { Some(v) => v, None => 0 };
        outs.push(groups_with_capacity(ns, nb));
        proof {
            srcs = srcs.push(Seq::empty());
        }
        p = p + 1;
    }
    let kb = t.kb.as_slice();
    let n = t.slots.len();
    let mut s: usize = 0;
    while s < n
        invariant
            cols_wf(*c),
            pf.len() < 64, np == pnum(pf),
            part_ok(pd, *c, lo as int, hi as int, *t, pf, 0, np, small),
            tv == t.slots@, n == tv.len(), kb@ == t.kb@,
            pids@.len() == n,
            forall|s: int| 0 <= s < pids@.len() ==> #[trigger] pids@[s] as u64 == key_part(*c, t.slots@[s].rep as int, pf),
            s <= n,
            outs@.len() == np, srcs.len() == np,
            forall|q: int| 0 <= q < np ==> pick_ok(*c, tv, (#[trigger] outs@[q]).slots@, srcs[q], pf, q as u64, s as int)
                && groups_ok(*c, outs@[q]),
        decreases n - s,
    {
        proof {
            assert(group_at(*c, *t, s as int));
            assert(pids@[s as int] as u64 == key_part(*c, t.slots@[s as int].rep as int, pf));
            assert(arena_rf(*t, s as int) == text_at(rf_view(*c), tv[s as int].rep as int));
            assert(arena_ls(*t, s as int) == text_at(ls_view(*c), tv[s as int].rep as int));
            assert(tv[s as int].rep < c.n);
        }
        let q = pids[s] as usize;
        let ghost ov0 = outs@;
        proof {
            assert(q < np);
            assert(groups_ok(*c, outs@[q as int]));
        }
        push_group(c, &mut outs[q], t.slots[s], kb, t.keys[s].o, t.keys[s].m, kb, t.keys[s].m, t.keys[s].e, t.keys[s].h);
        proof {
            let srcs0 = srcs;
            srcs = srcs.update(q as int, srcs0[q as int].push(s as int));
            assert forall|x: int| 0 <= x < np implies pick_ok(*c, tv, (#[trigger] outs@[x]).slots@, srcs[x], pf, x as u64, s + 1)
                && groups_ok(*c, outs@[x]) by {
                assert(pick_ok(*c, tv, ov0[x].slots@, srcs0[x], pf, x as u64, s as int));
                if x == q {
                    lemma_pick_push(*c, tv, ov0[x].slots@, srcs0[x], pf, x as u64, s as int);
                } else {
                    assert(outs@[x] == ov0[x]);
                    lemma_pick_skip(*c, tv, ov0[x].slots@, srcs0[x], pf, x as u64, s as int);
                }
            }
        }
        s = s + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < np implies part_ok(pd, *c, lo as int, hi as int, #[trigger] outs@[q], pf, q as u64, (q + 1) as u64, small) by {
            assert(pick_ok(*c, tv, outs@[q].slots@, srcs[q], pf, q as u64, n as int));
            lemma_split_result(pd, *c, lo as int, hi as int, tv, outs@[q].slots@, srcs[q], pf, q as u64, small);
        }
    }
    outs
}

/// Splits the table of rows `[seg, at)` by partition, appends each partition's groups as a run after the
/// segments `bnd`, and empties the table.
pub fn flush(c: &Cols, lo: usize, seg: usize, at: usize, Ghost(pd): Ghost<int>, Ghost(small): Ghost<bool>, Ghost(pf): Ghost<Seq<usize>>,
    np: u64, spl: &Groups, t: &mut Table, bnd: &mut Vec<usize>, parts: &mut Vec<Vec<Groups>>)
    requires
        cols_wf(*c), spl_ok(*c, pf, *spl), np == pnum(pf),
        lo <= seg <= at <= c.n,
        tab_ok(pd, *c, seg as int, at as int, *old(t), small),
        old(parts)@.len() == np,
        forall|q: int| 0 <= q < np ==> seg_ok(pd, *c, lo as int, seg as int, old(bnd)@, (#[trigger] old(parts)@[q])@, pf, q as u64, small),
    ensures
        final(t).g.slots@.len() == 0, index_ok(*c, *final(t)),
        final(parts)@.len() == np,
        forall|q: int| 0 <= q < np ==> seg_ok(pd, *c, lo as int, at as int, final(bnd)@, (#[trigger] final(parts)@[q])@, pf, q as u64, small),
{
    let ghost parts0 = parts@;
    let ghost bnd0 = bnd@;
    proof {
        lemma_rtable_all(pd, *c, seg as int, at as int, t.g.slots@, pf);
        assert(part_ok(pd, *c, seg as int, at as int, t.g, pf, 0, np, small));
    }
    clear_index(c, t);
    let ghost g0 = t.g;
    // runs@[q]: the run appended to partition q.
    let ghost mut runs: Seq<Groups> = Seq::empty();
    if np == 1 {
        let mut g = new_groups();
        std::mem::swap(&mut g, &mut t.g);
        proof {
            runs = seq![g];
            assert(runs[0] == g0);
            assert(part_ok(pd, *c, seg as int, at as int, runs[0], pf, 0, 1, small));
        }
        let ghost pv = parts@;
        parts[0].push(g);
        proof {
            assert(parts@[0]@ == parts0[0]@.push(runs[0]));
            assert forall|q: int| 0 <= q < np implies (#[trigger] parts@[q])@ == parts0[q]@.push(runs[q])
                && part_ok(pd, *c, seg as int, at as int, runs[q], pf, q as u64, (q + 1) as u64, small) by {
                assert(q == 0);
            }
        }
    } else {
        let gs = &t.g;
        // The partition of every slot, and the slots per partition.
        let n = gs.slots.len();
        let mut pids: Vec<u8> = Vec::with_capacity(n);
        let mut cnt: Vec<usize> = vec![0usize; np as usize];
        let mut s: usize = 0;
        while s < n
            invariant
                cols_wf(*c), spl_ok(*c, pf, *spl), np == pnum(pf),
                part_ok(pd, *c, seg as int, at as int, *gs, pf, 0, np, small),
                n == gs.slots@.len(), s <= n,
                pids@.len() == s,
                cnt@.len() == np,
                forall|q: int| 0 <= q < np ==> #[trigger] cnt@[q] <= s,
                forall|u: int| 0 <= u < s ==> #[trigger] pids@[u] as u64 == key_part(*c, gs.slots@[u].rep as int, pf),
            decreases n - s,
        {
            let q = find_part(c, Ghost(pf), spl, gs, s);
            pids.push(q as u8);
            let k = cnt[q as usize];
            cnt.set(q as usize, k + 1);
            proof {
                assert forall|r: int| 0 <= r < np implies #[trigger] cnt@[r] <= s + 1 by {}
            }
            s = s + 1;
        }
        // Key bytes per slot on average: the arena room of a partition.
        let avg = if n == 0 { 0 } else { gs.kb.len() / n };
        let mut outs = split_all(c, seg, at, Ghost(pd), Ghost(small), Ghost(pf), np, gs, &pids, &cnt, avg);
        let ghost outs0 = outs@;
        let mut p: u64 = 0;
        while p < np
            invariant
                np == pnum(pf), p <= np, pf.len() < 64,
                outs0.len() == np,
                forall|q: int| 0 <= q < np ==> part_ok(pd, *c, seg as int, at as int, #[trigger] outs0[q], pf, q as u64, (q + 1) as u64, small),
                outs@ == outs0.subrange(p as int, np as int),
                parts@.len() == np,
                runs.len() == p,
                forall|q: int| 0 <= q < p ==> (#[trigger] parts@[q])@ == parts0[q]@.push(runs[q])
                    && part_ok(pd, *c, seg as int, at as int, runs[q], pf, q as u64, (q + 1) as u64, small),
                forall|q: int| p <= q < np ==> #[trigger] parts@[q] == parts0[q],
            decreases np - p,
        {
            proof {
                assert(outs@[0] == outs0[p as int]);
            }
            let g = outs.remove(0);
            proof {
                assert(outs@ =~= outs0.subrange(p + 1, np as int));
            }
            let ghost pv = parts@;
            parts[p as usize].push(g);
            proof {
                runs = runs.push(g);
                assert forall|q: int| 0 <= q < p + 1 implies (#[trigger] parts@[q])@ == parts0[q]@.push(runs[q])
                    && part_ok(pd, *c, seg as int, at as int, runs[q], pf, q as u64, (q + 1) as u64, small) by {
                    if q < p {
                        assert(parts@[q] == pv[q]);
                    }
                }
                assert forall|q: int| p + 1 <= q < np implies #[trigger] parts@[q] == parts0[q] by {
                    assert(parts@[q] == pv[q]);
                }
            }
            p = p + 1;
        }
        t.g.slots.clear();
        t.g.keys.clear();
        t.g.kb.clear();
    }
    proof {
        assert(runs.len() == np);
    }
    t.chains = Ghost(Seq::new((t.mask + 1) as nat, |b: int| Seq::<usize>::empty()));
    bnd.push(at);
    proof {
        assert(groups_ok(*c, t.g));
        assert forall|b: int| 0 <= b <= t.mask implies chain_enc(#[trigger] t.head@[b], t.next@, t.chains@[b], 0) by {
            assert(t.head@[b] == 0);
        }
        assert(chains_ok(*c, t.g.slots@, 0, t.head@, t.next@, t.mask, t.chains@));
        assert(index_ok(*c, *t));
        assert forall|q: int| 0 <= q < np implies seg_ok(pd, *c, lo as int, at as int, bnd@, (#[trigger] parts@[q])@, pf, q as u64, small) by {
            assert(seg_ok(pd, *c, lo as int, seg as int, bnd0, parts0[q]@, pf, q as u64, small));
            if np == 1 {
                assert(q == 0);
                assert(pnum(pf) == 1);
            }
            assert(parts@[q]@ == parts0[q]@.push(runs[q]));
            assert(part_ok(pd, *c, seg as int, at as int, runs[q], pf, q as u64, (q + 1) as u64, small));
            assert(((q as u64) + 1) as u64 == (q + 1) as u64);
            lemma_seg_push(pd, *c, lo as int, seg as int, at, bnd0, parts0[q]@, runs[q], pf, q as u64, small);
        }
    }
}

/// The runs of partition `p` of every task, by task range.
pub open spec fn runs_ok(pd: int, c: Cols, ntasks: int, bnds: Seq<Vec<usize>>, runs: Seq<Vec<Groups>>, pf: Seq<usize>, p: u64, small: bool) -> bool {
    &&& bnds.len() == ntasks
    &&& runs.len() == ntasks
    &&& forall|t: int| 0 <= t < ntasks ==> seg_ok(pd, c, task_lo(t, c.n as int / ntasks), task_hi(t, c.n as int / ntasks, ntasks, c.n as int),
            (#[trigger] bnds[t])@, runs[t]@, pf, p, small)
}

/// Partition `p`'s table over all rows, from its runs of every task merged in row order.
pub fn merge_runs(c: &Cols, ntasks: usize, Ghost(pd): Ghost<int>, Ghost(small): Ghost<bool>, Ghost(pf): Ghost<Seq<usize>>, p: u64,
    bnds: &Vec<Vec<usize>>, runs: &Vec<Vec<Groups>>) -> (g: Groups)
    requires
        cols_wf(*c), 1 <= ntasks <= 64, p < pnum(pf),
        runs_ok(pd, *c, ntasks as int, bnds@, runs@, pf, p, small),
    ensures
        part_ok(pd, *c, 0, c.n as int, g, pf, p, (p + 1) as u64, small),
{
    let n = c.n;
    let chunk = n / ntasks;
    let mut gt = new_table();
    let mut done: usize = 0;
    let mut t: usize = 0;
    while t < ntasks
        invariant
            cols_wf(*c), n == c.n, 1 <= ntasks <= 64, chunk == n / ntasks, p < pnum(pf),
            runs_ok(pd, *c, ntasks as int, bnds@, runs@, pf, p, small),
            t <= ntasks,
            t < ntasks ==> done as int == task_lo(t as int, chunk as int),
            t == ntasks ==> done == n,
            rtable_ok(pd, *c, 0, done as int, gt.g.slots@, pf, p, (p + 1) as u64),
            tmode(gt, small),
            index_ok(*c, gt),
        decreases ntasks - t,
    {
        proof {
            lemma_task_range(t as int, chunk as int, ntasks as int, n as int);
        }
        let bnd = &bnds[t];
        let rs = &runs[t];
        let ghost tlo = task_lo(t as int, chunk as int);
        let ghost thi = task_hi(t as int, chunk as int, ntasks as int, n as int);
        proof {
            assert(seg_ok(pd, *c, tlo, thi, bnds@[t as int]@, runs@[t as int]@, pf, p, small));
        }
        let nr = rs.len();
        let mut k: usize = 0;
        while k < nr
            invariant
                cols_wf(*c), n == c.n, p < pnum(pf),
                0 <= tlo <= thi <= n,
                seg_ok(pd, *c, tlo, thi, bnd@, rs@, pf, p, small),
                nr == rs@.len(), k <= nr,
                done == bnd@[k as int],
                rtable_ok(pd, *c, 0, done as int, gt.g.slots@, pf, p, (p + 1) as u64),
                tmode(gt, small),
                index_ok(*c, gt),
            decreases nr - k,
        {
            let a = bnd[k];
            let b = bnd[k + 1];
            proof {
                assert(run_at(pd, *c, bnd@, rs@, k as int, pf, p, small));
                assert(part_ok(pd, *c, a as int, b as int, rs@[k as int], pf, p, (p + 1) as u64, small));
                assert(tlo <= bnd@[k + 1] <= thi);
            }
            merge_table(c, a, b, Ghost(pd), Ghost(small), Ghost(pf), p, p + 1, &mut gt, &rs[k]);
            done = b;
            k = k + 1;
        }
        proof {
            if t + 1 < ntasks {
                assert(task_lo(t + 1, chunk as int) == (t + 1) * chunk);
            }
        }
        t = t + 1;
    }
    gt.g
}

/// Merges partition `p`'s runs of every task and finishes the partition into its sorted result rows.
pub struct RunTask {
    pub c: Cols,
    pub ntasks: usize,
    pub pd: Ghost<int>,
    pub small: Ghost<bool>,
    pub pf: Ghost<Seq<usize>>,
    pub p: u64,
    pub bnds: Vec<Vec<usize>>,
    pub runs: Vec<Vec<Groups>>,
}

impl WorkerTask for RunTask {
    type Output = Chunk;

    open spec fn pre(&self) -> bool {
        &&& cols_wf(self.c)
        &&& 1 <= self.ntasks <= 64
        &&& pf_ok(self.c, self.pf@)
        &&& self.p < pnum(self.pf@)
        &&& runs_ok(self.pd@, self.c, self.ntasks as int, self.bnds@, self.runs@, self.pf@, self.p, self.small@)
    }

    open spec fn post(&self, out: Chunk) -> bool {
        chunk_ok(self.pd@, self.c, self.pf@, self.p, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (out: Chunk) {
        let RunTask { c, ntasks, pd, small, pf, p, bnds, runs } = self;
        let g = merge_runs(&c, ntasks, pd, small, pf, p, &bnds, &runs);
        finish_part(&c, pd, pf, p, &g)
    }
}

} // verus!
