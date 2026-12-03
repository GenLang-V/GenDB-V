//! The distinct-count pass: one task per group bucket `b` (group ids `glo .. glo + ng`).
//!
//! 1. gather: the entries `gid << 32 | sid` of bucket `b` from every join task's list (`gathered`), into `ent`;
//! 2. group them by group id (`common::key_group`): segment `γ` of `sids` lists the supplier ids of group `glo + γ`;
//! 3. per group, each supplier id is counted once unless excluded (`fresh`): the bit set `bits` starts as the
//!    excluded ids (`ebits`), an id is counted when its bit was clear, and afterwards every touched word is copied
//!    back from `ebits`;
//! 4. the groups with a positive count, as `gid << 32 | count` in increasing group id order (`pres`); a count of
//!    `2^32 - 1` or more sets `big` instead.
use vstd::prelude::*;
use std::sync::Arc;
use vstd::set_lib::set_int_range;
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask};
use crate::agent::common::key_group::*;
use crate::agent::common::bitset::*;
use crate::agent::output::pres_part;
use crate::agent::common::int_map::*;
use crate::agent::common::sort_u64::{asc, sort_u64};

verus! {

/// The entries of bucket `b` of the first `w` join outputs, in order.
pub open spec fn gathered(ins: Seq<Vec<Vec<u64>>>, b: int, w: int) -> Seq<u64>
    decreases w,
{
    if w <= 0 { Seq::empty() } else { gathered(ins, b, w - 1) + ins[w - 1]@[b]@ }
}

/// Supplier ids as integers.
pub open spec fn as_ints(v: Seq<u32>) -> Seq<int> {
    v.map_values(|x: u32| x as int)
}

/// The distinct non-excluded ids of a sequence.
pub open spec fn fresh(vals: Seq<int>, eb: Seq<u64>) -> Set<int> {
    vals.to_set().filter(|d: int| !bit_at(eb, d))
}

/// The bits are the excluded ids plus `seen`.
pub open spec fn bits_seen(bits: Seq<u64>, eb: Seq<u64>, seen: Set<int>) -> bool {
    &&& bits.len() == eb.len()
    &&& forall|p: int| #[trigger] in_bits(eb, p) ==> bit_at(bits, p) == (bit_at(eb, p) || seen.contains(p))
}

/// One group bucket.
pub struct CntTask {
    pub b: usize,
    pub glo: u64,
    pub ng: usize,
    pub ins: Arc<Vec<Vec<Vec<u64>>>>,
    pub ebits: Arc<Vec<u64>>,
    /// The bucket is counted elsewhere (`count_split`): the task returns `big` at once.
    pub skip: bool,
}

/// What a task needs: every join output has bucket `b`, its entries have keys in `glo .. glo + ng` and values in
/// the bit set.
pub open spec fn cnt_pre(t: CntTask) -> bool {
    let g = gathered(t.ins@, t.b as int, t.ins@.len() as int);
    &&& t.glo + t.ng <= 0x8000_0000
    &&& forall|w: int| 0 <= w < t.ins@.len() ==> t.b < (#[trigger] t.ins@[w])@.len()
    &&& keys_in(g, t.glo as int, t.ng as int)
    &&& forall|i: int| 0 <= i < g.len() ==> #[trigger] in_bits(t.ebits@, evalue(g[i]) as int)
    &&& t.ebits@.len() < 0x100_0000_0000_0000
}

/// A task's result: its present groups (`pres`), unless a count is too large (`big`); the counts of all its groups
/// (`dense`, ghost).
pub struct CntOut {
    pub pres: Vec<u64>,
    pub big: bool,
    pub dense: Ghost<Seq<u64>>,
}

/// What a task guarantees: the count of every group of the bucket.
pub open spec fn cnt_post(t: CntTask, out: CntOut) -> bool {
    let g = gathered(t.ins@, t.b as int, t.ins@.len() as int);
    &&& out.dense@.len() == t.ng
    &&& forall|k: int| 0 <= k < t.ng ==> #[trigger] out.dense@[k] == fresh(as_ints(kvals(g, t.glo as int, k)), t.ebits@).len()
    &&& !out.big ==> pres_part(out.pres@, out.dense@, t.glo as int)
}

/// Every value of `kvals` is the value of some entry.
pub proof fn lemma_kvals_from(es: Seq<u64>, base: int, k: int, x: int)
    requires 0 <= x < kvals(es, base, k).len(),
    ensures exists|i: int| 0 <= i < es.len() && #[trigger] evalue(es[i]) == kvals(es, base, k)[x],
    decreases es.len(),
{
    let d = es.drop_last();
    lemma_kvals_len(d, base, k);
    if x < kvals(d, base, k).len() {
        lemma_kvals_from(d, base, k, x);
        let i = choose|i: int| 0 <= i < d.len() && #[trigger] evalue(d[i]) == kvals(d, base, k)[x];
        assert(es[i] == d[i]);
    } else {
        assert(evalue(es[es.len() - 1]) == kvals(es, base, k)[x]);
    }
}

/// The distinct non-excluded ids of in-range ids lie in `0 .. 64 * eb.len()`.
pub proof fn lemma_fresh_bound(vals: Seq<int>, eb: Seq<u64>)
    requires forall|x: int| 0 <= x < vals.len() ==> #[trigger] in_bits(eb, vals[x]),
    ensures fresh(vals, eb).len() <= 64 * eb.len(),
{
    let r = set_int_range(0, (64 * eb.len()) as int);
    vstd::set_lib::lemma_int_range(0, (64 * eb.len()) as int);
    assert(fresh(vals, eb).subset_of(r)) by {
        assert forall|d: int| fresh(vals, eb).contains(d) implies r.contains(d) by {
            let x = choose|x: int| 0 <= x < vals.len() && vals[x] == d;
            assert(in_bits(eb, vals[x]));
        }
    }
    vstd::set_lib::lemma_len_subset(fresh(vals, eb), r);
}

/// `fresh` of one more value.
proof fn lemma_fresh_push(vals: Seq<int>, d: int, eb: Seq<u64>)
    ensures fresh(vals.push(d), eb) == if bit_at(eb, d) { fresh(vals, eb) } else { fresh(vals, eb).insert(d) },
{
    assert forall|x: int| fresh(vals.push(d), eb).contains(x) <==>
        (if bit_at(eb, d) { fresh(vals, eb) } else { fresh(vals, eb).insert(d) }).contains(x) by {
        if vals.push(d).contains(x) {
            let j = choose|j: int| 0 <= j < vals.push(d).len() && vals.push(d)[j] == x;
            if j < vals.len() { assert(vals[j] == x); }
        }
        if vals.contains(x) {
            let j = choose|j: int| 0 <= j < vals.len() && vals[j] == x;
            assert(vals.push(d)[j] == x);
        }
        if x == d { assert(vals.push(d)[vals.len() as int] == x); }
    }
    assert(fresh(vals.push(d), eb) =~= if bit_at(eb, d) { fresh(vals, eb) } else { fresh(vals, eb).insert(d) });
}

/// Count one id `d`: when its bit is clear (not excluded, not seen), set it and count it.
fn count_one(bits: &mut Vec<u64>, d: u64, cnt: &mut u64, Ghost(eb): Ghost<Seq<u64>>, Ghost(vals): Ghost<Seq<int>>)
    requires
        in_bits(eb, d as int), bits_seen(old(bits)@, eb, fresh(vals, eb)), *old(cnt) == fresh(vals, eb).len(),
        fresh(vals, eb).len() < u64::MAX,
    ensures
        bits_seen(final(bits)@, eb, fresh(vals.push(d as int), eb)), *final(cnt) == fresh(vals.push(d as int), eb).len(),
    no_unwind
{
    let ghost bits0 = bits@;
    let ghost seen = fresh(vals, eb);
    proof { lemma_fresh_push(vals, d as int, eb); }
    let was_clear = test_set(bits, d);
    if was_clear {
        *cnt = *cnt + 1;
        proof {
            assert(!bit_at(eb, d as int) && !seen.contains(d as int));
            assert(seen.insert(d as int).len() == seen.len() + 1);
        }
    }
    proof {
        let seen2 = fresh(vals.push(d as int), eb);
        assert forall|p: int| #[trigger] in_bits(eb, p) implies bit_at(bits@, p) == (bit_at(eb, p) || seen2.contains(p)) by {
            if p != d as int {
                assert(bit_at(bits@, p) == bit_at(bits0, p));
            }
        }
    }
}

/// Copy back the words touched by the ids `sids[s..e]`, restoring the excluded bits there.
fn restore_ids(sids: &Vec<u32>, s: usize, e: usize, ebits: &Vec<u64>, bits: &mut Vec<u64>, Ghost(seen): Ghost<Set<int>>)
    requires
        s <= e <= sids@.len(),
        forall|i: int| s <= i < e ==> #[trigger] in_bits(ebits@, sids@[i] as int),
        bits_seen(old(bits)@, ebits@, seen),
        seen.subset_of(as_ints(sids@.subrange(s as int, e as int)).to_set()),
        ebits@.len() < 0x100_0000_0000_0000,
    ensures bits_seen(final(bits)@, ebits@, Set::<int>::empty()),
    no_unwind
{
    let ghost eb = ebits@;
    let ghost all = as_ints(sids@.subrange(s as int, e as int));
    let mut j = s;
    while j < e
        invariant
            s <= j <= e <= sids@.len(), eb == ebits@, eb.len() < 0x100_0000_0000_0000,
            forall|i: int| s <= i < e ==> #[trigger] in_bits(ebits@, sids@[i] as int),
            all == as_ints(sids@.subrange(s as int, e as int)),
            seen.subset_of(all.to_set()),
            bits@.len() == eb.len(),
            forall|p: int| #[trigger] in_bits(eb, p) ==> bit_at(bits@, p) == (bit_at(eb, p) || (seen.contains(p)
                && !as_ints(sids@.subrange(s as int, j as int)).to_set().contains(p)
                && forall|q: int| #[trigger] as_ints(sids@.subrange(s as int, j as int)).to_set().contains(q) ==> q / 64 != p / 64)),
        decreases e - j,
    {
        let d = sids[j] as u64;
        let ghost bits0 = bits@;
        let ghost pre = as_ints(sids@.subrange(s as int, j as int));
        let ghost post = as_ints(sids@.subrange(s as int, j + 1));
        proof {
            assert(post =~= pre.push(d as int));
            assert(in_bits(eb, d as int));
        }
        copy_word(bits, ebits, d);
        proof {
            assert forall|q: int| #[trigger] post.to_set().contains(q) <==> (pre.to_set().contains(q) || q == d as int) by {
                if post.to_set().contains(q) {
                    let x = choose|x: int| 0 <= x < post.len() && post[x] == q;
                    if x < pre.len() { assert(pre[x] == q); }
                }
                if pre.to_set().contains(q) {
                    let x = choose|x: int| 0 <= x < pre.len() && pre[x] == q;
                    assert(post[x] == q);
                }
                if q == d as int { assert(post[post.len() - 1] == q); }
            }
            assert forall|p: int| #[trigger] in_bits(eb, p) implies bit_at(bits@, p) == (bit_at(eb, p) || (seen.contains(p)
                && !post.to_set().contains(p) && forall|q: int| #[trigger] post.to_set().contains(q) ==> q / 64 != p / 64)) by {
                if p / 64 == d as int / 64 {
                    assert(post.to_set().contains(d as int));
                } else {
                    assert(bit_at(bits@, p) == bit_at(bits0, p));
                    assert(p != d as int);
                    if forall|q: int| #[trigger] post.to_set().contains(q) ==> q / 64 != p / 64 {
                        assert forall|q: int| #[trigger] pre.to_set().contains(q) implies q / 64 != p / 64 by {
                            assert(post.to_set().contains(q));
                        }
                    }
                    if forall|q: int| #[trigger] pre.to_set().contains(q) ==> q / 64 != p / 64 {
                        assert forall|q: int| #[trigger] post.to_set().contains(q) implies q / 64 != p / 64 by {
                            if q != d as int { assert(pre.to_set().contains(q)); }
                        }
                    }
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|p: int| #[trigger] in_bits(eb, p) implies bit_at(bits@, p) == (bit_at(eb, p) || Set::<int>::empty().contains(p)) by {
            if seen.contains(p) {
                assert(all.to_set().contains(p));
            }
        }
    }
}

/// Count the distinct non-excluded ids of `sids[s..e]` (`bits` holds exactly the excluded ids before and after).
fn count_ids(sids: &Vec<u32>, s: usize, e: usize, ebits: &Vec<u64>, bits: &mut Vec<u64>) -> (cnt: u64)
    requires
        s <= e <= sids@.len(),
        forall|i: int| s <= i < e ==> #[trigger] in_bits(ebits@, sids@[i] as int),
        bits_seen(old(bits)@, ebits@, Set::<int>::empty()),
        ebits@.len() < 0x100_0000_0000_0000,
    ensures
        bits_seen(final(bits)@, ebits@, Set::<int>::empty()),
        cnt == fresh(as_ints(sids@.subrange(s as int, e as int)), ebits@).len(),
    no_unwind
{
    let ghost eb = ebits@;
    let mut cnt: u64 = 0;
    let mut j = s;
    proof {
        assert(as_ints(sids@.subrange(s as int, s as int)) =~= Seq::<int>::empty());
        assert(fresh(Seq::<int>::empty(), eb) =~= Set::<int>::empty());
    }
    while j < e
        invariant
            s <= j <= e <= sids@.len(), eb == ebits@, eb.len() < 0x100_0000_0000_0000,
            forall|i: int| s <= i < e ==> #[trigger] in_bits(ebits@, sids@[i] as int),
            bits_seen(bits@, eb, fresh(as_ints(sids@.subrange(s as int, j as int)), eb)),
            cnt == fresh(as_ints(sids@.subrange(s as int, j as int)), eb).len(),
        decreases e - j,
    {
        let ghost cur = as_ints(sids@.subrange(s as int, j as int));
        proof {
            assert forall|x: int| 0 <= x < cur.len() implies #[trigger] in_bits(eb, cur[x]) by {
                assert(cur[x] == sids@[s + x] as int);
            }
            lemma_fresh_bound(cur, eb);
            assert(as_ints(sids@.subrange(s as int, j + 1)) =~= cur.push(sids@[j as int] as int));
        }
        count_one(bits, sids[j] as u64, &mut cnt, Ghost(eb), Ghost(cur));
        j = j + 1;
    }
    let ghost seen = fresh(as_ints(sids@.subrange(s as int, e as int)), eb);
    restore_ids(sids, s, e, ebits, bits, Ghost(seen));
    cnt
}

/// `gathered` of one more output.
proof fn lemma_gathered_step(ins: Seq<Vec<Vec<u64>>>, b: int, w: int)
    requires 0 <= w,
    ensures gathered(ins, b, w + 1) == gathered(ins, b, w) + ins[w]@[b]@,
{
}

impl WorkerTask for CntTask {
    type Output = CntOut;

    open spec fn pre(&self) -> bool {
        cnt_pre(*self)
    }

    open spec fn post(&self, out: CntOut) -> bool {
        cnt_post(*self, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.glo, self.glo)
    }

    fn run(self) -> (out: CntOut) {
        let ghost t0 = self;
        let CntTask { b, glo, ng, ins, ebits, skip } = self;
        let ghost g = gathered(ins@, b as int, ins@.len() as int);
        if skip {
            let ghost out = dense_of(g, glo as int, ng as int, ebits@);
            proof {
                assert forall|k: int| 0 <= k < ng implies #[trigger] out[k] == fresh(as_ints(kvals(g, glo as int, k)), ebits@).len() by {
                    lemma_fresh_bound_entries(g, glo as int, k, ebits@);
                }
            }
            return CntOut { pres: Vec::new(), big: true, dense: Ghost(out) };
        }
        let n = ins.len();
        // Gather.
        let mut ent: Vec<u64> = Vec::new();
        let mut w: usize = 0;
        while w < n
            invariant
                n == ins@.len(), w <= n, cnt_pre(t0), t0.ins == ins, t0.b == b,
                ent@ == gathered(ins@, b as int, w as int),
            decreases n - w,
        {
            proof { assert(b < ins@[w as int]@.len()); }
            let src = &ins[w][b];
            let mut i: usize = 0;
            while i < src.len()
                invariant
                    n == ins@.len(), w < n, i <= src@.len(), src@ == ins@[w as int]@[b as int]@,
                    ent@ == gathered(ins@, b as int, w as int) + src@.take(i as int),
                decreases src@.len() - i,
            {
                ent.push(src[i]);
                proof { assert(src@.take(i + 1) =~= src@.take(i as int).push(src@[i as int])); }
                i = i + 1;
            }
            proof {
                assert(src@.take(src@.len() as int) =~= src@);
                lemma_gathered_step(ins@, b as int, w as int);
            }
            w = w + 1;
        }
        let m = ent.len();
        proof { assert(ent@ =~= g); }
        let (pres, big) = count_bucket(&ent, glo, ng, &ebits);
        let ghost out = dense_of(g, glo as int, ng as int, ebits@);
        proof {
            assert forall|k: int| 0 <= k < ng implies #[trigger] out[k] == fresh(as_ints(kvals(g, glo as int, k)), ebits@).len() by {
                lemma_fresh_bound_entries(g, glo as int, k, ebits@);
            }
        }
        CntOut { pres, big, dense: Ghost(out) }
    }
}

/// The counts of the groups `glo .. glo + ng` (ghost).
pub open spec fn dense_of(es: Seq<u64>, glo: int, ng: int, eb: Seq<u64>) -> Seq<u64> {
    Seq::new(ng as nat, |k: int| fresh(as_ints(kvals(es, glo, k)), eb).len() as u64)
}

/// The counts fit in `u64`.
pub proof fn lemma_fresh_bound_entries(es: Seq<u64>, glo: int, k: int, eb: Seq<u64>)
    requires forall|i: int| 0 <= i < es.len() ==> #[trigger] in_bits(eb, evalue(es[i]) as int), eb.len() < 0x100_0000_0000_0000,
    ensures fresh(as_ints(kvals(es, glo, k)), eb).len() < 0x1_0000_0000_0000_0000,
{
    let v = as_ints(kvals(es, glo, k));
    assert forall|x: int| 0 <= x < v.len() implies #[trigger] in_bits(eb, v[x]) by {
        lemma_kvals_len(es, glo, k);
        lemma_kvals_from(es, glo, k, x);
    }
    lemma_fresh_bound(v, eb);
}

/// Re-keying entries by local ids `l` with `gl[l]` their group id keeps the values of each group.
proof fn lemma_kvals_relabel(es: Seq<u64>, es2: Seq<u64>, glo: int, gl: Seq<u64>, l0: int, k: int)
    requires
        es.len() == es2.len(), 0 <= l0 < gl.len(), gl[l0] as int == k + glo,
        forall|a: int, b: int| 0 <= a < b < gl.len() ==> gl[a] != gl[b],
        forall|i: int| 0 <= i < es.len() ==> 0 <= #[trigger] ekey(es2[i], 0) < gl.len()
            && gl[ekey(es2[i], 0)] as int == ekey(es[i], glo) + glo && evalue(es2[i]) == evalue(es[i]),
    ensures kvals(es2, 0, l0) == kvals(es, glo, k),
    decreases es.len(),
{
    if es.len() > 0 {
        let (d, d2) = (es.drop_last(), es2.drop_last());
        assert forall|i: int| 0 <= i < d.len() implies 0 <= #[trigger] ekey(d2[i], 0) < gl.len()
            && gl[ekey(d2[i], 0)] as int == ekey(d[i], glo) + glo && evalue(d2[i]) == evalue(d[i]) by {
            assert(d[i] == es[i] && d2[i] == es2[i]);
        }
        lemma_kvals_relabel(d, d2, glo, gl, l0, k);
        let n = es.len() - 1;
        assert(es2.last() == es2[n] && es.last() == es[n]);
        let l = ekey(es2[n], 0);
        if l == l0 {
            assert(ekey(es[n], glo) == k);
        } else {
            if ekey(es[n], glo) == k {
                if l < l0 { assert(gl[l] != gl[l0]); } else { assert(gl[l0] != gl[l]); }
            }
        }
    }
}

/// A group with no entry has no values.
proof fn lemma_kvals_none(es: Seq<u64>, glo: int, k: int)
    requires forall|i: int| 0 <= i < es.len() ==> ekey(es[i], glo) != k,
    ensures kvals(es, glo, k).len() == 0,
{
    lemma_kvals_len(es, glo, k);
    if kvals(es, glo, k).len() > 0 {
        lemma_kvals_from(es, glo, k, 0);
        let i = choose|i: int| 0 <= i < es.len() && #[trigger] evalue(es[i]) == kvals(es, glo, k)[0];
        lemma_kvals_iff(es, glo, k, kvals(es, glo, k)[0]);
        assert(kvals(es, glo, k).contains(kvals(es, glo, k)[0]));
    }
}

/// The values of key `k` are the values of the entries with key `k`.
pub proof fn lemma_kvals_iff(es: Seq<u64>, base: int, k: int, v: u32)
    ensures kvals(es, base, k).contains(v) <==> exists|i: int| 0 <= i < es.len() && ekey(es[i], base) == k && #[trigger] evalue(es[i]) == v,
    decreases es.len(),
{
    if es.len() > 0 {
        let d = es.drop_last();
        lemma_kvals_iff(d, base, k, v);
        let kv = kvals(d, base, k);
        if kvals(es, base, k).contains(v) {
            if ekey(es.last(), base) == k && evalue(es.last()) == v {
                assert(evalue(es[es.len() - 1]) == v);
            } else {
                if ekey(es.last(), base) == k {
                    let j = choose|j: int| 0 <= j < kv.push(evalue(es.last())).len() && kv.push(evalue(es.last()))[j] == v;
                    assert(j < kv.len());
                    assert(kv.contains(v));
                }
                assert(kv.contains(v));
                let i = choose|i: int| 0 <= i < d.len() && ekey(d[i], base) == k && #[trigger] evalue(d[i]) == v;
                assert(es[i] == d[i]);
            }
        }
        if exists|i: int| 0 <= i < es.len() && ekey(es[i], base) == k && #[trigger] evalue(es[i]) == v {
            let i = choose|i: int| 0 <= i < es.len() && ekey(es[i], base) == k && #[trigger] evalue(es[i]) == v;
            if i == es.len() - 1 {
                assert(kvals(es, base, k) == kv.push(v));
                assert(kv.push(v)[kv.len() as int] == v);
            } else {
                assert(d[i] == es[i]);
                assert(kv.contains(v));
                let j = choose|j: int| 0 <= j < kv.len() && kv[j] == v;
                if ekey(es.last(), base) == k {
                    assert(kv.push(evalue(es.last()))[j] == v);
                }
            }
        }
    }
}

/// The map from group ids to local ids `0..gl.len()`: exactly the ids of `gl`, each to its position.
pub open spec fn local_ok(map: IntMap, gl: Seq<u64>) -> bool {
    &&& map.wf() && !map.dense
    &&& forall|l: int| 0 <= l < gl.len() ==> #[trigger] map.has(gl[l] as i64, l as u32) && gl[l] < 0x8000_0000
    &&& forall|k: i64, v: u32| #[trigger] map.has(k, v) ==> v < gl.len() && gl[v as int] as i64 == k
    &&& forall|k: i64| #[trigger] map.has_key(k) ==> exists|v: u32| map.has(k, v)
    &&& forall|a: int, b: int| 0 <= a < b < gl.len() ==> gl[a] != gl[b]
}

/// Entries `es2` are the entries `es` with their group ids replaced by local ids `l` (`gl[l]` the group id).
pub open spec fn relabeled(es: Seq<u64>, es2: Seq<u64>, glo: int, gl: Seq<u64>) -> bool {
    &&& es2.len() == es.len()
    &&& forall|x: int| 0 <= x < es.len() ==> 0 <= #[trigger] ekey(es2[x], 0) < gl.len()
        && gl[ekey(es2[x], 0)] as int == ekey(es[x], glo) + glo && evalue(es2[x]) == evalue(es[x])
}

/// The local ids' group ids are distinct and lie in `glo .. glo + ng`.
pub open spec fn locals_ok(gl: Seq<u64>, glo: int, ng: int) -> bool {
    &&& forall|a: int, b: int| 0 <= a < b < gl.len() ==> gl[a] != gl[b]
    &&& forall|x: int| 0 <= x < gl.len() ==> glo <= #[trigger] gl[x] < glo + ng
}

/// One more group id gets the next local id.
proof fn lemma_local_new(m0: IntMap, map: IntMap, gl0: Seq<u64>, gl: Seq<u64>, gid: u64, nl: int)
    requires local_ok(m0, gl0), !m0.has_key(gid as i64), nl == gl0.len(), gl == gl0.push(gid), gid < 0x8000_0000, nl < 0xFFFF_FFF0,
        map.wf(), !map.dense, map.has_key(gid as i64),
        forall|k2: i64, v2: u32| #[trigger] map.has(k2, v2) <==> m0.has(k2, v2) || (k2 == gid as i64 && v2 == nl as u32),
        forall|k2: i64| #[trigger] map.has_key(k2) ==> m0.has_key(k2) || k2 == gid as i64,
    ensures local_ok(map, gl),
{
    assert forall|x: int| 0 <= x < gl.len() implies #[trigger] map.has(gl[x] as i64, x as u32) && gl[x] < 0x8000_0000 by {
        if x < gl0.len() { assert(m0.has(gl0[x] as i64, x as u32)); }
    }
    assert forall|k: i64, v: u32| #[trigger] map.has(k, v) implies v < gl.len() && gl[v as int] as i64 == k by {
        if m0.has(k, v) {} else { assert(k == gid as i64 && v == nl as u32); }
    }
    assert forall|k: i64| #[trigger] map.has_key(k) implies exists|v: u32| map.has(k, v) by {
        if k == gid as i64 { assert(map.has(k, nl as u32)); }
        else {
            assert(m0.has_key(k));
            let v = choose|v: u32| m0.has(k, v);
            assert(map.has(k, v));
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < gl.len() implies gl[a] != gl[b] by {
        if b == gl0.len() {
            assert(m0.has(gl0[a] as i64, a as u32));
            if gl0[a] == gid { assert(m0.has_key(gid as i64)); }
        }
    }
}

/// The entries with local ids instead of group ids, and the group id of every local id. `None` when the map is full.
fn relabel(es: &Vec<u64>, glo: u64, ng: usize) -> (r: Option<(Vec<u64>, Vec<u64>)>)
    requires glo + ng <= 0x8000_0000, keys_in(es@, glo as int, ng as int), es@.len() < 0xFFFF_FFF0,
    ensures r matches Some((es2, gl)) ==> relabeled(es@, es2@, glo as int, gl@) && locals_ok(gl@, glo as int, ng as int)
        && gl@.len() <= es@.len(),
{
    let ghost g = es@;
    let m = es.len();
    let lim: usize = if m < ng { m } else { ng };
    let mut sz: usize = 16;
    while sz / 2 < lim && sz < 0x400_0000
        invariant 16 <= sz <= 0x800_0000,
        decreases 0x800_0000 - sz,
    {
        sz = sz * 2;
    }
    let mut map = IntMap::new(sz - 1, false, 0, 0);
    let mut gl: Vec<u64> = Vec::new();
    let mut es2: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert forall|k: i64| #[trigger] map.has_key(k) implies exists|v: u32| map.has(k, v) by {}
    }
    while i < m
        invariant
            m == g.len(), es@ == g, i <= m, keys_in(g, glo as int, ng as int), glo + ng <= 0x8000_0000, m < 0xFFFF_FFF0,
            local_ok(map, gl@), gl@.len() <= i, locals_ok(gl@, glo as int, ng as int),
            relabeled(g.take(i as int), es2@, glo as int, gl@),
        decreases m - i,
    {
        let e = es[i];
        let gid = e >> 32u64;
        proof {
            assert(0 <= ekey(g[i as int], glo as int) < ng);
            assert(gid as int == ekey(g[i as int], glo as int) + glo);
        }
        let mut l = map.find(gid as i64);
        if l == NONE {
            let nl = gl.len();
            let ghost m0 = map;
            let ghost gl0 = gl@;
            if !map.insert(gid as i64, nl as u32) {
                return None;
            }
            gl.push(gid);
            l = nl as u32;
            proof { lemma_local_new(m0, map, gl0, gl@, gid, nl as int); }
        }
        proof {
            assert(map.has(gid as i64, l));
            assert(l < gl@.len() && gl@[l as int] as i64 == gid as i64);
        }
        let v = e & 0xFFFF_FFFFu64;
        let e2 = ((l as u64) << 32u64) | v;
        proof {
            assert(v < 0x1_0000_0000) by (bit_vector) requires v == e & 0xFFFF_FFFFu64;
            lemma_pack_pres(l as u64, v);
            assert(evalue(g[i as int]) == v as u32);
        }
        let ghost s0 = es2@;
        es2.push(e2);
        proof {
            assert forall|x: int| 0 <= x < i + 1 implies 0 <= #[trigger] ekey(es2@[x], 0) < gl@.len()
                && gl@[ekey(es2@[x], 0)] as int == ekey(g.take(i + 1)[x], glo as int) + glo && evalue(es2@[x]) == evalue(g.take(i + 1)[x]) by {
                if x < i {
                    assert(es2@[x] == s0[x] && g.take(i + 1)[x] == g.take(i as int)[x]);
                }
            }
        }
        i = i + 1;
    }
    proof { assert(g.take(m as int) =~= g); }
    Some((es2, gl))
}

/// The counts of the local ids: for each local id with a positive count, `gl[l] << 32 | count` (in local id order).
/// `None` when a count does not fit.
fn count_locals(es2: &Vec<u64>, gl: &Vec<u64>, ebits: &Vec<u64>, Ghost(g): Ghost<Seq<u64>>, Ghost(glo): Ghost<int>,
    Ghost(ng): Ghost<int>) -> (r: Option<Vec<u64>>)
    requires
        relabeled(g, es2@, glo, gl@), locals_ok(gl@, glo, ng), 0 <= glo, 0 <= ng, glo + ng <= 0x8000_0000,
        gl@.len() <= g.len(), g.len() < 0xFFFF_FFF0,
        forall|i: int| 0 <= i < g.len() ==> #[trigger] in_bits(ebits@, evalue(g[i]) as int),
        ebits@.len() < 0x100_0000_0000_0000,
    ensures r matches Some(tmp) ==> tmp@.len() <= gl@.len() && tmp_vals(tmp@, dense_of(g, glo, ng, ebits@), glo, ng)
        && tmp_all(tmp@, gl@, dense_of(g, glo, ng, ebits@), glo, gl@.len() as int) && tmp_distinct(tmp@),
{
    let m = es2.len();
    let u = gl.len();
    let ghost g2 = es2@;
    let mut ends: Vec<usize> = vec![0usize; u + 1];
    let mut sids: Vec<u32> = vec![0u32; m];
    proof {
        assert forall|k: int| 0 <= k <= u implies #[trigger] ends@[k] == 0 by {
            assert(vstd::pervasive::cloned(0usize, ends@[k]));
        }
        assert(es2@.take(m as int) =~= es2@);
        assert forall|x: int| 0 <= x < g2.len() implies 0 <= #[trigger] ekey(g2[x], 0) < u by {}
    }
    group_by_key(es2, m, 0, u, &mut ends, &mut sids);
    let mut bits: Vec<u64> = Vec::new();
    let mut j: usize = 0;
    while j < ebits.len()
        invariant j <= ebits@.len(), bits@ == ebits@.take(j as int),
        decreases ebits@.len() - j,
    {
        bits.push(ebits[j]);
        proof { assert(ebits@.take(j + 1) =~= ebits@.take(j as int).push(ebits@[j as int])); }
        j = j + 1;
    }
    proof { assert(bits@ =~= ebits@); }
    let ghost dn = dense_of(g, glo, ng, ebits@);
    let mut tmp: Vec<u64> = Vec::new();
    let mut start: usize = 0;
    let mut l: usize = 0;
    while l < u
        invariant
            u == gl@.len(), m == g.len(), g2 == es2@, l <= u, ebits@.len() < 0x100_0000_0000_0000,
            relabeled(g, g2, glo, gl@), locals_ok(gl@, glo, ng), 0 <= glo, 0 <= ng, glo + ng <= 0x8000_0000,
            forall|i: int| 0 <= i < g.len() ==> #[trigger] in_bits(ebits@, evalue(g[i]) as int),
            ends@.len() == u + 1, sids@.len() == m,
            kstart(g2, 0, u as int) == m,
            forall|x: int| 0 <= x < u ==> #[trigger] ends@[x] == kstart(g2, 0, x + 1),
            forall|x: int| 0 <= x < u ==> #[trigger] sids@.subrange(kstart(g2, 0, x) as int, kstart(g2, 0, x + 1) as int) == kvals(g2, 0, x),
            start == kstart(g2, 0, l as int), tmp@.len() <= l,
            bits_seen(bits@, ebits@, Set::<int>::empty()),
            dn == dense_of(g, glo, ng, ebits@), dn.len() == ng,
            tmp_vals(tmp@, dn, glo, ng), tmp_from(tmp@, gl@, l as int), tmp_all(tmp@, gl@, dn, glo, l as int), tmp_distinct(tmp@),
        decreases u - l,
    {
        let end = ends[l];
        proof {
            lemma_kstart_mono(g2, 0, l as int, l + 1, u as int);
            lemma_kstart_mono(g2, 0, l + 1, u as int, u as int);
            let seg = sids@.subrange(start as int, end as int);
            assert(seg == kvals(g2, 0, l as int));
            assert forall|x: int| start <= x < end implies #[trigger] in_bits(ebits@, sids@[x] as int) by {
                assert(sids@[x] == seg[x - start]);
                lemma_kvals_from(g2, 0, l as int, x - start);
                let i2 = choose|i2: int| 0 <= i2 < g2.len() && #[trigger] evalue(g2[i2]) == kvals(g2, 0, l as int)[x - start];
                assert(0 <= ekey(g2[i2], 0) < u);
                assert(evalue(g2[i2]) == evalue(g[i2]));
            }
        }
        let cnt = count_ids(&sids, start, end, ebits, &mut bits);
        let gid = gl[l];
        proof {
            let k = gid as int - glo;
            lemma_kvals_relabel(g, g2, glo, gl@, l as int, k);
            assert(cnt == dn[k]);
        }
        if cnt >= 0xFFFF_FFFF {
            return None;
        }
        let ghost t0 = tmp@;
        proof { assert(gid < glo + ng); lemma_pack_pres(gid, cnt); }
        if cnt > 0 {
            tmp.push((gid << 32u64) | cnt);
        }
        proof { lemma_tmp_step(t0, tmp@, gl@, dn, glo, ng, l as int, gid, cnt); }
        start = end;
        l = l + 1;
    }
    Some(tmp)
}

/// One more local id counted.
/// The facts about the list of local counts after local ids `0..l`.
pub open spec fn tmp_vals(t: Seq<u64>, dn: Seq<u64>, glo: int, ng: int) -> bool {
    forall|x: int| 0 <= x < t.len() ==> ({
        let gg = (#[trigger] t[x] >> 32u64) as int;
        &&& glo <= gg < glo + ng && 0 < dn[gg - glo] < 0xFFFF_FFFF && (t[x] & 0xFFFF_FFFFu64) == dn[gg - glo]
    })
}

pub open spec fn tmp_from(t: Seq<u64>, gl: Seq<u64>, l: int) -> bool {
    forall|x: int| 0 <= x < t.len() ==> exists|y: int| 0 <= y < l && (#[trigger] t[x] >> 32u64) == gl[y]
}

pub open spec fn tmp_all(t: Seq<u64>, gl: Seq<u64>, dn: Seq<u64>, glo: int, l: int) -> bool {
    forall|y: int| 0 <= y < l && #[trigger] dn[gl[y] - glo] > 0 ==> exists|x: int| 0 <= x < t.len() && (t[x] >> 32u64) == gl[y]
}

pub open spec fn tmp_distinct(t: Seq<u64>) -> bool {
    forall|x1: int, x2: int| 0 <= x1 < x2 < t.len() ==> (t[x1] >> 32u64) != (t[x2] >> 32u64)
}

/// One more local id counted.
proof fn lemma_tmp_step(t0: Seq<u64>, t1: Seq<u64>, gl: Seq<u64>, dn: Seq<u64>, glo: int, ng: int, l: int, gid: u64, cnt: u64)
    requires
        0 <= l < gl.len(), gl[l] == gid, locals_ok(gl, glo, ng), dn.len() == ng, cnt == dn[gid - glo], cnt < 0xFFFF_FFFF,
        cnt > 0 ==> t1 == t0.push((gid << 32u64) | cnt) && ((gid << 32u64) | cnt) >> 32u64 == gid
            && ((gid << 32u64) | cnt) & 0xFFFF_FFFFu64 == cnt,
        cnt == 0 ==> t1 == t0,
        tmp_vals(t0, dn, glo, ng), tmp_from(t0, gl, l), tmp_all(t0, gl, dn, glo, l), tmp_distinct(t0),
    ensures
        tmp_vals(t1, dn, glo, ng), tmp_from(t1, gl, l + 1), tmp_all(t1, gl, dn, glo, l + 1), tmp_distinct(t1),
        t1.len() <= t0.len() + 1,
{
    lemma_tmp_vals(t0, t1, gl, dn, glo, ng, l, gid, cnt);
    lemma_tmp_from(t0, t1, gl, l, gid, cnt);
    lemma_tmp_all(t0, t1, gl, dn, glo, l, gid, cnt);
    lemma_tmp_distinct(t0, t1, gl, glo, ng, l, gid, cnt);
}

proof fn lemma_tmp_vals(t0: Seq<u64>, t1: Seq<u64>, gl: Seq<u64>, dn: Seq<u64>, glo: int, ng: int, l: int, gid: u64, cnt: u64)
    requires
        0 <= l < gl.len(), gl[l] == gid, locals_ok(gl, glo, ng), dn.len() == ng, cnt == dn[gid - glo], cnt < 0xFFFF_FFFF,
        cnt > 0 ==> t1 == t0.push((gid << 32u64) | cnt) && ((gid << 32u64) | cnt) >> 32u64 == gid
            && ((gid << 32u64) | cnt) & 0xFFFF_FFFFu64 == cnt,
        cnt == 0 ==> t1 == t0, tmp_vals(t0, dn, glo, ng),
    ensures tmp_vals(t1, dn, glo, ng),
{
    assert forall|x: int| 0 <= x < t1.len() implies ({
        let gg = (#[trigger] t1[x] >> 32u64) as int;
        &&& glo <= gg < glo + ng && 0 < dn[gg - glo] < 0xFFFF_FFFF && (t1[x] & 0xFFFF_FFFFu64) == dn[gg - glo]
    }) by {
        if x < t0.len() { assert(t1[x] == t0[x]); } else { assert(glo <= gl[l] < glo + ng); }
    }
}

proof fn lemma_tmp_from(t0: Seq<u64>, t1: Seq<u64>, gl: Seq<u64>, l: int, gid: u64, cnt: u64)
    requires
        0 <= l < gl.len(), gl[l] == gid,
        cnt > 0 ==> t1 == t0.push((gid << 32u64) | cnt) && ((gid << 32u64) | cnt) >> 32u64 == gid,
        cnt == 0 ==> t1 == t0, tmp_from(t0, gl, l),
    ensures tmp_from(t1, gl, l + 1),
{
    assert forall|x: int| 0 <= x < t1.len() implies exists|y: int| 0 <= y < l + 1 && (#[trigger] t1[x] >> 32u64) == gl[y] by {
        if x < t0.len() {
            assert(t1[x] == t0[x]);
            let y = choose|y: int| 0 <= y < l && (t0[x] >> 32u64) == gl[y];
        } else {
            assert((t1[x] >> 32u64) == gl[l]);
        }
    }
}

proof fn lemma_tmp_all(t0: Seq<u64>, t1: Seq<u64>, gl: Seq<u64>, dn: Seq<u64>, glo: int, l: int, gid: u64, cnt: u64)
    requires
        0 <= l < gl.len(), gl[l] == gid, cnt == dn[gid - glo],
        cnt > 0 ==> t1 == t0.push((gid << 32u64) | cnt) && ((gid << 32u64) | cnt) >> 32u64 == gid,
        cnt == 0 ==> t1 == t0, tmp_all(t0, gl, dn, glo, l),
    ensures tmp_all(t1, gl, dn, glo, l + 1),
{
    assert forall|y: int| 0 <= y < l + 1 && #[trigger] dn[gl[y] - glo] > 0 implies exists|x: int| 0 <= x < t1.len() && (t1[x] >> 32u64) == gl[y] by {
        if y < l {
            let x = choose|x: int| 0 <= x < t0.len() && (t0[x] >> 32u64) == gl[y];
            assert(t1[x] == t0[x]);
        } else {
            assert(t1[t0.len() as int] >> 32u64 == gid);
        }
    }
}

proof fn lemma_tmp_distinct(t0: Seq<u64>, t1: Seq<u64>, gl: Seq<u64>, glo: int, ng: int, l: int, gid: u64, cnt: u64)
    requires
        0 <= l < gl.len(), gl[l] == gid, locals_ok(gl, glo, ng),
        cnt > 0 ==> t1 == t0.push((gid << 32u64) | cnt) && ((gid << 32u64) | cnt) >> 32u64 == gid,
        cnt == 0 ==> t1 == t0, tmp_from(t0, gl, l), tmp_distinct(t0),
    ensures tmp_distinct(t1), t1.len() <= t0.len() + 1,
{
    assert forall|x1: int, x2: int| 0 <= x1 < x2 < t1.len() implies (t1[x1] >> 32u64) != (t1[x2] >> 32u64) by {
        if x2 >= t0.len() {
            assert(t1[x1] == t0[x1]);
            let y = choose|y: int| 0 <= y < l && (t0[x1] >> 32u64) == gl[y];
            assert(gl[y] != gl[l]);
        } else {
            assert(t1[x1] == t0[x1] && t1[x2] == t0[x2]);
        }
    }
}

/// The sorted list of the present groups.
proof fn lemma_pres_final(g: Seq<u64>, g2: Seq<u64>, gl: Seq<u64>, t1: Seq<u64>, p: Seq<u64>, glo: int, ng: int, eb: Seq<u64>)
    requires
        relabeled(g, g2, glo, gl), locals_ok(gl, glo, ng),
        asc(p), p.to_multiset() == t1.to_multiset(),
        tmp_vals(t1, dense_of(g, glo, ng, eb), glo, ng), tmp_all(t1, gl, dense_of(g, glo, ng, eb), glo, gl.len() as int),
        tmp_distinct(t1),
    ensures pres_part(p, dense_of(g, glo, ng, eb), glo),
{
    let dn = dense_of(g, glo, ng, eb);
    t1.to_multiset_ensures();
    p.to_multiset_ensures();
    assert forall|i: int| 0 <= i < p.len() implies ({
        let gg = (#[trigger] p[i] >> 32u64) as int;
        &&& glo <= gg < glo + dn.len()
        &&& 0 < dn[gg - glo] < 0xFFFF_FFFF
        &&& (p[i] & 0xFFFF_FFFFu64) == dn[gg - glo]
    }) by {
        assert(p.contains(p[i]));
        assert(t1.to_multiset().count(p[i]) > 0);
        let x = choose|x: int| 0 <= x < t1.len() && t1[x] == p[i];
    }
    assert(t1.no_duplicates()) by {
        assert forall|x1: int, x2: int| 0 <= x1 < t1.len() && 0 <= x2 < t1.len() && x1 != x2 implies t1[x1] != t1[x2] by {
            if x1 < x2 { assert((t1[x1] >> 32u64) != (t1[x2] >> 32u64)); } else { assert((t1[x2] >> 32u64) != (t1[x1] >> 32u64)); }
        }
    }
    t1.lemma_multiset_has_no_duplicates();
    p.lemma_multiset_has_no_duplicates_conv();
    assert forall|i: int, j: int| 0 <= i < j < p.len() implies (p[i] >> 32u64) < (p[j] >> 32u64) by {
        let (a, b) = (p[i], p[j]);
        assert(a <= b);
        assert(a != b);
        assert(a <= b ==> (a >> 32u64) <= (b >> 32u64)) by (bit_vector);
        assert(p.contains(a) && p.contains(b));
        assert(t1.to_multiset().count(a) > 0 && t1.to_multiset().count(b) > 0);
        let xa = choose|x: int| 0 <= x < t1.len() && t1[x] == a;
        let xb = choose|x: int| 0 <= x < t1.len() && t1[x] == b;
        if (a >> 32u64) == (b >> 32u64) {
            if xa < xb { assert((t1[xa] >> 32u64) != (t1[xb] >> 32u64)); }
            else { assert((t1[xb] >> 32u64) != (t1[xa] >> 32u64)); }
        }
    }
    assert forall|k: int| 0 <= k < dn.len() && #[trigger] dn[k] > 0 implies exists|i: int| 0 <= i < p.len()
        && (p[i] >> 32u64) as int == glo + k by {
        if forall|x: int| 0 <= x < g.len() ==> ekey(g[x], glo) != k {
            lemma_kvals_none(g, glo, k);
            assert(as_ints(kvals(g, glo, k)) =~= Seq::<int>::empty());
            assert(fresh(Seq::<int>::empty(), eb) =~= Set::<int>::empty());
        }
        let x = choose|x: int| 0 <= x < g.len() && ekey(g[x], glo) == k;
        let y = ekey(g2[x], 0);
        assert(gl[y] as int == k + glo);
        assert(dn[gl[y] - glo] > 0);
        let xt = choose|xt: int| 0 <= xt < t1.len() && (t1[xt] >> 32u64) == gl[y];
        assert(t1.contains(t1[xt]));
        assert(p.to_multiset().count(t1[xt]) > 0);
        let i = choose|i: int| 0 <= i < p.len() && p[i] == t1[xt];
    }
}

/// Count the groups of the entries `es` (group ids `glo .. glo + ng`) directly by group id (tables of `ng + 1`
/// entries), listing the present groups in group id order.
fn count_dense(es: &Vec<u64>, glo: u64, ng: usize, ebits: &Vec<u64>) -> (r: (Vec<u64>, bool))
    requires
        glo + ng <= 0x8000_0000, keys_in(es@, glo as int, ng as int), es@.len() < 0xFFFF_FFF0,
        forall|i: int| 0 <= i < es@.len() ==> #[trigger] in_bits(ebits@, evalue(es@[i]) as int),
        ebits@.len() < 0x100_0000_0000_0000,
    ensures !r.1 ==> pres_part(r.0@, dense_of(es@, glo as int, ng as int, ebits@), glo as int),
{
    let ghost g = es@;
    let m = es.len();
    let mut ends: Vec<usize> = vec![0usize; ng + 1];
    let mut sids: Vec<u32> = vec![0u32; m];
    proof {
        assert forall|k: int| 0 <= k <= ng implies #[trigger] ends@[k] == 0 by {
            assert(vstd::pervasive::cloned(0usize, ends@[k]));
        }
        assert(es@.take(m as int) =~= g);
    }
    group_by_key(es, m, glo, ng, &mut ends, &mut sids);
    let mut bits: Vec<u64> = Vec::new();
    let mut j: usize = 0;
    while j < ebits.len()
        invariant j <= ebits@.len(), bits@ == ebits@.take(j as int),
        decreases ebits@.len() - j,
    {
        bits.push(ebits[j]);
        proof { assert(ebits@.take(j + 1) =~= ebits@.take(j as int).push(ebits@[j as int])); }
        j = j + 1;
    }
    proof { assert(bits@ =~= ebits@); }
    let ghost dn = dense_of(g, glo as int, ng as int, ebits@);
    let mut pres: Vec<u64> = Vec::new();
    let mut start: usize = 0;
    let mut k: usize = 0;
    proof { assert(dn.take(0) =~= Seq::<u64>::empty()); }
    while k < ng
        invariant
            m == g.len(), es@ == g, glo + ng <= 0x8000_0000, ebits@.len() < 0x100_0000_0000_0000,
            forall|i: int| 0 <= i < g.len() ==> #[trigger] in_bits(ebits@, evalue(g[i]) as int),
            ends@.len() == ng + 1, sids@.len() == m,
            kstart(g, glo as int, ng as int) == m,
            forall|x: int| 0 <= x < ng ==> #[trigger] ends@[x] == kstart(g, glo as int, x + 1),
            forall|x: int| 0 <= x < ng ==> #[trigger] sids@.subrange(kstart(g, glo as int, x) as int,
                kstart(g, glo as int, x + 1) as int) == kvals(g, glo as int, x),
            k <= ng, start == kstart(g, glo as int, k as int),
            bits_seen(bits@, ebits@, Set::<int>::empty()),
            dn == dense_of(g, glo as int, ng as int, ebits@),
            pres_part(pres@, dn.take(k as int), glo as int),
        decreases ng - k,
    {
        let end = ends[k];
        proof {
            lemma_kstart_mono(g, glo as int, k as int, k + 1, ng as int);
            lemma_kstart_mono(g, glo as int, k + 1, ng as int, ng as int);
            let seg = sids@.subrange(start as int, end as int);
            assert(seg == kvals(g, glo as int, k as int));
            assert forall|x: int| start <= x < end implies #[trigger] in_bits(ebits@, sids@[x] as int) by {
                assert(sids@[x] == seg[x - start]);
                lemma_kvals_from(g, glo as int, k as int, x - start);
            }
        }
        let cnt = count_ids(&sids, start, end, ebits, &mut bits);
        proof {
            lemma_fresh_bound_entries(g, glo as int, k as int, ebits@);
            assert(cnt == dn[k as int]);
            assert(dn.take(k + 1) =~= dn.take(k as int).push(cnt));
        }
        if cnt >= 0xFFFF_FFFF {
            return (Vec::new(), true);
        }
        let ghost p0 = pres@;
        if cnt > 0 {
            let e = (((glo + k as u64) as u64) << 32u64) | cnt;
            pres.push(e);
            proof { lemma_pres_push(p0, dn.take(k as int), glo as int, cnt, k as int); }
        } else {
            proof { lemma_pres_skip(p0, dn.take(k as int), glo as int, cnt, k as int); }
        }
        start = end;
        k = k + 1;
    }
    proof { assert(dn.take(ng as int) =~= dn); }
    (pres, false)
}

/// Count the groups of the entries `es` (group ids `glo .. glo + ng`) through local ids, and list the present
/// groups sorted by group id. `big` when a count does not fit or the map is full.
fn count_bucket(es: &Vec<u64>, glo: u64, ng: usize, ebits: &Vec<u64>) -> (r: (Vec<u64>, bool))
    requires
        glo + ng <= 0x8000_0000, keys_in(es@, glo as int, ng as int),
        forall|i: int| 0 <= i < es@.len() ==> #[trigger] in_bits(ebits@, evalue(es@[i]) as int),
        ebits@.len() < 0x100_0000_0000_0000,
    ensures !r.1 ==> pres_part(r.0@, dense_of(es@, glo as int, ng as int, ebits@), glo as int),
{
    if es.len() >= 0xFFFF_FFF0 {
        return (Vec::new(), true);
    }
    // A bucket whose id range is not wider than its entries: count by group id directly.
    if ng <= 1024 || ng - 1024 <= es.len() {
        return count_dense(es, glo, ng, ebits);
    }
    let (es2, gl) = match relabel(es, glo, ng) {
        Some(x) => x,
        None => { return (Vec::new(), true); },
    };
    let tmp = match count_locals(&es2, &gl, ebits, Ghost(es@), Ghost(glo as int), Ghost(ng as int)) {
        Some(t) => t,
        None => { return (Vec::new(), true); },
    };
    let ghost t1 = tmp@;
    let pres = sort_u64(tmp);
    proof { lemma_pres_final(es@, es2@, gl@, t1, pres@, glo as int, ng as int, ebits@); }
    (pres, false)
}

/// Packing a group id and a count.
pub proof fn lemma_pack_pres(g: u64, c: u64)
    requires g < 0x1_0000_0000, c < 0x1_0000_0000,
    ensures ((g << 32u64) | c) >> 32u64 == g, ((g << 32u64) | c) & 0xFFFF_FFFFu64 == c,
{
    assert(((g << 32u64) | c) >> 32u64 == g && ((g << 32u64) | c) & 0xFFFF_FFFFu64 == c) by (bit_vector)
        requires g < 0x1_0000_0000, c < 0x1_0000_0000;
}

/// One more group with a positive count.
proof fn lemma_pres_push(pres: Seq<u64>, d: Seq<u64>, glo: int, c: u64, k: int)
    requires pres_part(pres, d, glo), d.len() == k, 0 < c < 0xFFFF_FFFF, 0 <= glo, glo + k < 0x1_0000_0000,
    ensures pres_part(pres.push((((glo + k) as u64) << 32u64) | c), d.push(c), glo),
{
    let e = (((glo + k) as u64) << 32u64) | c;
    lemma_pack_pres((glo + k) as u64, c);
    let p2 = pres.push(e);
    let d2 = d.push(c);
    assert forall|i: int| 0 <= i < p2.len() implies ({
        let g = (#[trigger] p2[i] >> 32u64) as int;
        &&& glo <= g < glo + d2.len()
        &&& 0 < d2[g - glo] < 0xFFFF_FFFF
        &&& (p2[i] & 0xFFFF_FFFFu64) == d2[g - glo]
    }) by {
        if i < pres.len() { assert(p2[i] == pres[i]); }
    }
    assert forall|i: int, j: int| 0 <= i < j < p2.len() implies (p2[i] >> 32u64) < (p2[j] >> 32u64) by {
        if j < pres.len() { assert(p2[i] == pres[i] && p2[j] == pres[j]); } else { assert(p2[i] == pres[i]); }
    }
    assert forall|x: int| 0 <= x < d2.len() && #[trigger] d2[x] > 0 implies exists|i: int| 0 <= i < p2.len()
        && (p2[i] >> 32u64) as int == glo + x by {
        if x < k {
            assert(d2[x] == d[x]);
            let i = choose|i: int| 0 <= i < pres.len() && (pres[i] >> 32u64) as int == glo + x;
            assert(p2[i] == pres[i]);
        } else {
            assert(p2[pres.len() as int] == e);
        }
    }
}

/// One more group with count zero.
proof fn lemma_pres_skip(pres: Seq<u64>, d: Seq<u64>, glo: int, c: u64, k: int)
    requires pres_part(pres, d, glo), d.len() == k, c == 0,
    ensures pres_part(pres, d.push(c), glo),
{
    let d2 = d.push(c);
    assert forall|x: int| 0 <= x < d2.len() && #[trigger] d2[x] > 0 implies exists|i: int| 0 <= i < pres.len()
        && (pres[i] >> 32u64) as int == glo + x by {
        assert(d2[x] == d[x]);
    }
    assert forall|i: int| 0 <= i < pres.len() implies ({
        let g = (#[trigger] pres[i] >> 32u64) as int;
        &&& glo <= g < glo + d2.len()
        &&& 0 < d2[g - glo] < 0xFFFF_FFFF
        &&& (pres[i] & 0xFFFF_FFFFu64) == d2[g - glo]
    }) by {
        let g = (pres[i] >> 32u64) as int;
        assert(d2[g - glo] == d[g - glo]);
    }
}

/// `kstart` grows with the key.
pub proof fn lemma_kstart_mono(es: Seq<u64>, base: int, k1: int, k2: int, ng: int)
    requires 0 <= k1 <= k2,
    ensures kstart(es, base, k1) <= kstart(es, base, k2),
    decreases k2 - k1,
{
    if k1 < k2 {
        lemma_kstart_mono(es, base, k1, k2 - 1, ng);
    }
}

// ------------------------------------------------------------------------------------------------ large buckets

/// The piece of supplier id `d` among `np` pieces: the middle bits of a multiplicative hash of the id, so that the
/// suppliers of one group spread over the pieces whatever ids they have.
pub open spec fn piece_of(d: int, np: int) -> int {
    ((d * 2654435761) / 65536) % np
}

proof fn lemma_piece_range(d: int, np: int)
    requires np >= 1,
    ensures 0 <= piece_of(d, np) < np,
{
    vstd::arithmetic::div_mod::lemma_mod_bound((d * 2654435761) / 65536, np);
}

fn piece_exec(d: u32, np: usize) -> (r: usize)
    requires 1 <= np <= 4096,
    ensures r as int == piece_of(d as int, np as int), r < np,
{
    proof {
        assert((d as int) * 2654435761 < 0x1_0000_0000_0000_0000) by (nonlinear_arith) requires d < 0x1_0000_0000;
        lemma_piece_range(d as int, np as int);
    }
    let h = (d as u64) * 2654435761u64;
    ((h / 65536) % (np as u64)) as usize
}

/// `out` splits `src` into `np` pieces by `piece_of` of the supplier id.
pub open spec fn split_ok(src: Seq<u64>, out: Seq<Vec<u64>>, np: int) -> bool {
    &&& out.len() == np
    &&& forall|j: int, i: int| 0 <= j < np && 0 <= i < out[j]@.len() ==> src.contains(#[trigger] out[j]@[i])
        && piece_of(evalue(out[j]@[i]) as int, np) == j
    &&& forall|i: int| 0 <= i < src.len() ==> out[piece_of(evalue(src[i]) as int, np)]@.contains(#[trigger] src[i])
}

/// The list of bucket `b` of join output `w`, split into `np` pieces.
pub struct SplitTask {
    pub w: usize,
    pub b: usize,
    pub np: usize,
    pub ins: Arc<Vec<Vec<Vec<u64>>>>,
}

impl WorkerTask for SplitTask {
    type Output = Vec<Vec<u64>>;

    open spec fn pre(&self) -> bool {
        &&& self.w < self.ins@.len() && self.b < self.ins@[self.w as int]@.len()
        &&& 1 <= self.np <= 4096
    }

    open spec fn post(&self, out: Vec<Vec<u64>>) -> bool {
        split_ok(self.ins@[self.w as int]@[self.b as int]@, out@, self.np as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w as u64, self.w as u64)
    }

    fn run(self) -> (out: Vec<Vec<u64>>) {
        let np = self.np;
        let src = &self.ins[self.w][self.b];
        let mut out: Vec<Vec<u64>> = Vec::new();
        let mut j: usize = 0;
        while j < np
            invariant j <= np, out@.len() == j, forall|x: int| 0 <= x < j ==> (#[trigger] out@[x])@.len() == 0,
            decreases np - j,
        {
            out.push(Vec::new());
            j = j + 1;
        }
        let mut i: usize = 0;
        while i < src.len()
            invariant
                1 <= np <= 4096, i <= src@.len(), out@.len() == np,
                forall|j: int, x: int| 0 <= j < np && 0 <= x < out@[j]@.len() ==> src@.contains(#[trigger] out@[j]@[x])
                    && piece_of(evalue(out@[j]@[x]) as int, np as int) == j,
                forall|x: int| 0 <= x < i ==> out@[piece_of(evalue(src@[x]) as int, np as int)]@.contains(#[trigger] src@[x]),
            decreases src@.len() - i,
        {
            let e = src[i];
            let p = piece_exec((e & 0xFFFF_FFFFu64) as u32, np);
            let ghost o0 = out@;
            out[p].push(e);
            proof {
                assert(src@[i as int] == e);
                assert forall|j: int, x: int| 0 <= j < np && 0 <= x < out@[j]@.len() implies src@.contains(#[trigger] out@[j]@[x])
                    && piece_of(evalue(out@[j]@[x]) as int, np as int) == j by {
                    if j != p as int || x < o0[j]@.len() {
                        assert(out@[j]@[x] == o0[j]@[x]);
                    } else {
                        assert(out@[j]@[x] == e);
                    }
                }
                assert forall|x: int| 0 <= x < i + 1 implies out@[piece_of(evalue(src@[x]) as int, np as int)]@.contains(#[trigger] src@[x]) by {
                    let q = piece_of(evalue(src@[x]) as int, np as int);
                    lemma_piece_range(evalue(src@[x]) as int, np as int);
                    if x < i {
                        let y = choose|y: int| 0 <= y < o0[q]@.len() && o0[q]@[y] == src@[x];
                        assert(out@[q]@[y] == o0[q]@[y]);
                    } else {
                        assert(out@[q]@[o0[q]@.len() as int] == e);
                    }
                }
            }
            i = i + 1;
        }
        out
    }
}

/// Entry `(w, i)` of a gathered list comes from some list.
pub proof fn lemma_gathered_index(ins: Seq<Vec<Vec<u64>>>, b: int, w: int, i: int)
    requires 0 <= w <= ins.len(), 0 <= i < gathered(ins, b, w).len(),
    ensures exists|x: int, y: int| 0 <= x < w && 0 <= y < ins[x]@[b]@.len() && gathered(ins, b, w)[i] == #[trigger] ins[x]@[b]@[y],
    decreases w,
{
    let p = gathered(ins, b, w - 1);
    if i < p.len() {
        lemma_gathered_index(ins, b, w - 1, i);
        let (x, y) = choose|x: int, y: int| 0 <= x < w - 1 && 0 <= y < ins[x]@[b]@.len() && p[i] == #[trigger] ins[x]@[b]@[y];
        assert(gathered(ins, b, w)[i] == ins[x]@[b]@[y]);
    } else {
        let y = i - p.len();
        assert(gathered(ins, b, w)[i] == ins[w - 1]@[b]@[y]);
    }
}

/// Every list entry is among the gathered entries.
pub proof fn lemma_gathered_contains(ins: Seq<Vec<Vec<u64>>>, b: int, w: int, x: int, y: int)
    requires 0 <= x < w <= ins.len(), 0 <= y < ins[x]@[b]@.len(),
    ensures gathered(ins, b, w).contains(ins[x]@[b]@[y]),
    decreases w,
{
    let p = gathered(ins, b, w - 1);
    if x < w - 1 {
        lemma_gathered_contains(ins, b, w - 1, x, y);
        let i = choose|i: int| 0 <= i < p.len() && p[i] == ins[x]@[b]@[y];
        assert(gathered(ins, b, w)[i] == p[i]);
    } else {
        assert(gathered(ins, b, w)[p.len() + y] == ins[x]@[b]@[y]);
    }
}

/// The pieces of every list: piece `j` of the gathered pieces holds the gathered entries of piece `j`.
pub open spec fn pieces_ok(ins: Seq<Vec<Vec<u64>>>, so: Seq<Vec<Vec<u64>>>, b: int, np: int) -> bool {
    &&& so.len() == ins.len()
    &&& forall|w: int| 0 <= w < ins.len() ==> b < (#[trigger] ins[w])@.len() && split_ok(ins[w]@[b]@, so[w]@, np)
}

proof fn lemma_piece_mem(ins: Seq<Vec<Vec<u64>>>, so: Seq<Vec<Vec<u64>>>, b: int, np: int, j: int, e: u64)
    requires pieces_ok(ins, so, b, np), 0 <= j < np,
    ensures gathered(so, j, so.len() as int).contains(e)
        <==> gathered(ins, b, ins.len() as int).contains(e) && piece_of(evalue(e) as int, np) == j,
{
    let n = ins.len() as int;
    let (gj, g) = (gathered(so, j, n), gathered(ins, b, n));
    if gj.contains(e) {
        let i = choose|i: int| 0 <= i < gj.len() && gj[i] == e;
        lemma_gathered_index(so, j, n, i);
        let (x, y) = choose|x: int, y: int| 0 <= x < n && 0 <= y < so[x]@[j]@.len() && gj[i] == #[trigger] so[x]@[j]@[y];
        assert(split_ok(ins[x]@[b]@, so[x]@, np));
        assert(ins[x]@[b]@.contains(so[x]@[j]@[y]));
        let y2 = choose|y2: int| 0 <= y2 < ins[x]@[b]@.len() && ins[x]@[b]@[y2] == e;
        lemma_gathered_contains(ins, b, n, x, y2);
    }
    if g.contains(e) && piece_of(evalue(e) as int, np) == j {
        let i = choose|i: int| 0 <= i < g.len() && g[i] == e;
        lemma_gathered_index(ins, b, n, i);
        let (x, y) = choose|x: int, y: int| 0 <= x < n && 0 <= y < ins[x]@[b]@.len() && g[i] == #[trigger] ins[x]@[b]@[y];
        assert(split_ok(ins[x]@[b]@, so[x]@, np));
        assert(so[x]@[j]@.contains(ins[x]@[b]@[y]));
        let y2 = choose|y2: int| 0 <= y2 < so[x]@[j]@.len() && so[x]@[j]@[y2] == e;
        lemma_gathered_contains(so, j, n, x, y2);
    }
}

/// Membership in a fresh set: an id that is not excluded and is the value of an entry of the key.
proof fn lemma_fresh_mem(es: Seq<u64>, base: int, k: int, eb: Seq<u64>, d: int)
    ensures fresh(as_ints(kvals(es, base, k)), eb).contains(d) <==> !bit_at(eb, d)
        && exists|i: int| 0 <= i < es.len() && ekey(es[i], base) == k && #[trigger] evalue(es[i]) as int == d,
{
    let kv = kvals(es, base, k);
    let ai = as_ints(kv);
    if ai.contains(d) {
        let x = choose|x: int| 0 <= x < ai.len() && ai[x] == d;
        let v = kv[x];
        assert(kv.contains(v));
        lemma_kvals_iff(es, base, k, v);
        let i = choose|i: int| 0 <= i < es.len() && ekey(es[i], base) == k && #[trigger] evalue(es[i]) == v;
        assert(evalue(es[i]) as int == d);
    }
    if exists|i: int| 0 <= i < es.len() && ekey(es[i], base) == k && #[trigger] evalue(es[i]) as int == d {
        let i = choose|i: int| 0 <= i < es.len() && ekey(es[i], base) == k && #[trigger] evalue(es[i]) as int == d;
        let v = evalue(es[i]);
        lemma_kvals_iff(es, base, k, v);
        assert(kv.contains(v));
        let x = choose|x: int| 0 <= x < kv.len() && kv[x] == v;
        assert(ai[x] == d);
        assert(ai.contains(d));
    }
}

/// The fresh ids of a key in piece `j` are the fresh ids of the key in the bucket whose piece is `j`.
proof fn lemma_piece_set(ins: Seq<Vec<Vec<u64>>>, so: Seq<Vec<Vec<u64>>>, b: int, np: int, j: int, glo: int, k: int, eb: Seq<u64>)
    requires pieces_ok(ins, so, b, np), 0 <= j < np,
    ensures fresh(as_ints(kvals(gathered(so, j, so.len() as int), glo, k)), eb)
        == fresh(as_ints(kvals(gathered(ins, b, ins.len() as int), glo, k)), eb).filter(|d: int| piece_of(d, np) == j),
{
    let n = ins.len() as int;
    let (gj, g) = (gathered(so, j, n), gathered(ins, b, n));
    let lhs = fresh(as_ints(kvals(gj, glo, k)), eb);
    let all = fresh(as_ints(kvals(g, glo, k)), eb);
    assert forall|d: int| lhs.contains(d) <==> all.filter(|d: int| piece_of(d, np) == j).contains(d) by {
        lemma_fresh_mem(gj, glo, k, eb, d);
        lemma_fresh_mem(g, glo, k, eb, d);
        if lhs.contains(d) {
            let i = choose|i: int| 0 <= i < gj.len() && ekey(gj[i], glo) == k && #[trigger] evalue(gj[i]) as int == d;
            lemma_piece_mem(ins, so, b, np, j, gj[i]);
            assert(gj.contains(gj[i]));
            let i2 = choose|i2: int| 0 <= i2 < g.len() && g[i2] == gj[i];
            assert(evalue(g[i2]) as int == d);
        }
        if all.filter(|d: int| piece_of(d, np) == j).contains(d) {
            let i = choose|i: int| 0 <= i < g.len() && ekey(g[i], glo) == k && #[trigger] evalue(g[i]) as int == d;
            lemma_piece_mem(ins, so, b, np, j, g[i]);
            assert(g.contains(g[i]));
            let i2 = choose|i2: int| 0 <= i2 < gj.len() && gj[i2] == g[i];
            assert(evalue(gj[i2]) as int == d);
        }
    }
    assert(lhs =~= all.filter(|d: int| piece_of(d, np) == j));
}

/// The ids of the pieces below `j + 1` are those below `j` and those of piece `j`.
proof fn lemma_piece_step(s: Set<int>, np: int, j: int)
    ensures s.filter(|d: int| piece_of(d, np) < j + 1).len()
        == s.filter(|d: int| piece_of(d, np) < j).len() + s.filter(|d: int| piece_of(d, np) == j).len(),
{
    let a = s.filter(|d: int| piece_of(d, np) < j);
    let c = s.filter(|d: int| piece_of(d, np) == j);
    assert(a.disjoint(c));
    assert(s.filter(|d: int| piece_of(d, np) < j + 1) =~= a + c);
    vstd::set_lib::lemma_set_disjoint_lens(a, c);
}

/// No id is in a piece below 0, every id is in a piece below `np`.
proof fn lemma_piece_ends(s: Set<int>, np: int)
    requires np >= 1,
    ensures s.filter(|d: int| piece_of(d, np) < 0) == Set::<int>::empty(), s.filter(|d: int| piece_of(d, np) < np) == s,
{
    assert forall|d: int| 0 <= #[trigger] piece_of(d, np) < np by { lemma_piece_range(d, np); }
    assert(s.filter(|d: int| piece_of(d, np) < 0) =~= Set::<int>::empty());
    assert(s.filter(|d: int| piece_of(d, np) < np) =~= s);
}

/// Group id `gid` is listed among the first `i` entries of a present list.
pub open spec fn listed(p: Seq<u64>, i: int, gid: int) -> bool {
    exists|x: int| 0 <= x < i && (p[x] >> 32u64) as int == gid
}

/// The fresh ids of key `k` of the gathered bucket.
pub open spec fn vs_of(g: Seq<u64>, glo: int, k: int, eb: Seq<u64>) -> Set<int> {
    fresh(as_ints(kvals(g, glo, k)), eb)
}

/// Add the counts of a present list to `acc`.
fn add_counts(acc: &mut Vec<u64>, p: &Vec<u64>, glo: u64, Ghost(d): Ghost<Seq<u64>>, Ghost(top): Ghost<Seq<int>>)
    requires
        pres_part(p@, d, glo as int), d.len() == old(acc)@.len(), top.len() == d.len(),
        forall|k: int| 0 <= k < d.len() ==> old(acc)@[k] + d[k] <= #[trigger] top[k] < 0x1_0000_0000_0000_0000,
    ensures final(acc)@.len() == old(acc)@.len(), forall|k: int| 0 <= k < d.len() ==> #[trigger] final(acc)@[k] == old(acc)@[k] + d[k],
{
    let ghost a0 = acc@;
    let ng = acc.len();
    let mut i: usize = 0;
    while i < p.len()
        invariant
            pres_part(p@, d, glo as int), d.len() == a0.len(), ng == a0.len(), acc@.len() == ng, top.len() == d.len(), i <= p@.len(),
            forall|k: int| 0 <= k < d.len() ==> a0[k] + d[k] <= #[trigger] top[k] < 0x1_0000_0000_0000_0000,
            forall|k: int| 0 <= k < ng ==> #[trigger] acc@[k] == a0[k] + (if listed(p@, i as int, glo + k) { d[k] } else { 0 }),
        decreases p@.len() - i,
    {
        let e = p[i];
        let gid = e >> 32u64;
        proof {
            let g = (p@[i as int] >> 32u64) as int;
            assert(glo <= g < glo + d.len());
        }
        let k0 = (gid - glo) as usize;
        let c = e & 0xFFFF_FFFFu64;
        proof {
            assert(!listed(p@, i as int, glo + k0)) by {
                if listed(p@, i as int, glo + k0) {
                    let x = choose|x: int| 0 <= x < i && (p@[x] >> 32u64) as int == glo + k0;
                }
            }
            assert(acc@[k0 as int] == a0[k0 as int]);
            assert(c == d[k0 as int]);
            assert(a0[k0 as int] + d[k0 as int] <= top[k0 as int]);
        }
        acc.set(k0, acc[k0] + c);
        proof {
            assert forall|k: int| 0 <= k < ng implies #[trigger] acc@[k] == a0[k] + (if listed(p@, i + 1, glo + k) { d[k] } else { 0 }) by {
                if k == k0 {
                    assert((p@[i as int] >> 32u64) as int == glo + k);
                } else {
                    if listed(p@, i + 1, glo + k) {
                        let x = choose|x: int| 0 <= x < i + 1 && (p@[x] >> 32u64) as int == glo + k;
                        assert(x < i);
                    }
                    if listed(p@, i as int, glo + k) {
                        let x = choose|x: int| 0 <= x < i && (p@[x] >> 32u64) as int == glo + k;
                        assert(0 <= x < i + 1);
                    }
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|k: int| 0 <= k < d.len() implies #[trigger] acc@[k] == a0[k] + d[k] by {
            if d[k] > 0 {
                let x = choose|x: int| 0 <= x < p@.len() && (p@[x] >> 32u64) as int == glo + k;
            } else if listed(p@, p@.len() as int, glo + k) {
                let x = choose|x: int| 0 <= x < p@.len() && (p@[x] >> 32u64) as int == glo + k;
            }
        }
    }
}

/// The counts of bucket `b` (group ids `glo .. glo + ng`) for a large bucket: one task per join output splits its
/// list of the bucket into `np` pieces by `piece_of` of the supplier id, one task per piece counts it, and the
/// pieces' counts are summed per group (the pieces hold disjoint sets of supplier ids). `big` when a count does not
/// fit.
pub fn count_split(ins: &Arc<Vec<Vec<Vec<u64>>>>, b: usize, glo: u64, ng: usize, ebits: &Arc<Vec<u64>>, np: usize,
    dispatch: &mut Dispatch) -> (r: (Vec<u64>, bool))
    requires
        glo + ng <= 0x8000_0000, 1 <= np <= 4096,
        forall|w: int| 0 <= w < ins@.len() ==> b < (#[trigger] ins@[w])@.len(),
        keys_in(gathered(ins@, b as int, ins@.len() as int), glo as int, ng as int),
        forall|i: int| 0 <= i < gathered(ins@, b as int, ins@.len() as int).len()
            ==> #[trigger] in_bits(ebits@, evalue(gathered(ins@, b as int, ins@.len() as int)[i]) as int),
        ebits@.len() < 0x100_0000_0000_0000,
    ensures !r.1 ==> pres_part(r.0@, dense_of(gathered(ins@, b as int, ins@.len() as int), glo as int, ng as int, ebits@), glo as int),
{
    let ghost g = gathered(ins@, b as int, ins@.len() as int);
    let ghost eb = ebits@;
    let n = ins.len();
    // Split.
    let mut st: Vec<SplitTask> = Vec::new();
    let mut w: usize = 0;
    while w < n
        invariant
            n == ins@.len(), w <= n, st@.len() == w, 1 <= np <= 4096,
            forall|w: int| 0 <= w < ins@.len() ==> b < (#[trigger] ins@[w])@.len(),
            forall|x: int| 0 <= x < w ==> (#[trigger] st@[x]).w == x && st@[x].b == b && st@[x].np == np
                && st@[x].ins == *ins && st@[x].pre(),
        decreases n - w,
    {
        st.push(SplitTask { w, b, np, ins: ins.clone() });
        w = w + 1;
    }
    let ghost stv = st@;
    let souts = match fork_join(dispatch, st) {
        Ok(o) => o,
        Err(_) => { return (Vec::new(), true); },
    };
    let ghost so = souts@;
    proof {
        assert forall|w: int| 0 <= w < ins@.len() implies b < (#[trigger] ins@[w])@.len()
            && split_ok(ins@[w]@[b as int]@, so[w]@, np as int) by {
            assert(stv[w].post(so[w]));
        }
        assert(pieces_ok(ins@, so, b as int, np as int));
    }
    let souts = Arc::new(souts);
    // Count the pieces.
    let mut ct: Vec<CntTask> = Vec::new();
    let mut j: usize = 0;
    while j < np
        invariant
            j <= np, ct@.len() == j, 1 <= np <= 4096, glo + ng <= 0x8000_0000, souts@ == so, n == ins@.len(),
            pieces_ok(ins@, so, b as int, np as int), g == gathered(ins@, b as int, ins@.len() as int), eb == ebits@,
            keys_in(g, glo as int, ng as int), eb.len() < 0x100_0000_0000_0000,
            forall|i: int| 0 <= i < g.len() ==> #[trigger] in_bits(eb, evalue(g[i]) as int),
            forall|x: int| 0 <= x < j ==> (#[trigger] ct@[x]).b == x && ct@[x].glo == glo && ct@[x].ng == ng
                && ct@[x].ins == souts && ct@[x].ebits == *ebits && ct@[x].pre(),
        decreases np - j,
    {
        let task = CntTask { b: j, glo, ng, ins: souts.clone(), ebits: ebits.clone(), skip: false };
        proof {
            let gj = gathered(so, j as int, so.len() as int);
            assert forall|i: int| 0 <= i < gj.len() implies 0 <= #[trigger] ekey(gj[i], glo as int) < ng
                && in_bits(eb, evalue(gj[i]) as int) by {
                assert(gj.contains(gj[i]));
                lemma_piece_mem(ins@, so, b as int, np as int, j as int, gj[i]);
                let i2 = choose|i2: int| 0 <= i2 < g.len() && g[i2] == gj[i];
                assert(0 <= ekey(g[i2], glo as int) < ng);
                assert(in_bits(eb, evalue(g[i2]) as int));
            }
            assert(keys_in(gj, glo as int, ng as int));
            assert forall|i: int| 0 <= i < gj.len() implies #[trigger] in_bits(eb, evalue(gj[i]) as int) by {
                assert(0 <= ekey(gj[i], glo as int) < ng);
            }
            assert forall|w: int| 0 <= w < so.len() implies j < (#[trigger] so[w])@.len() by {
                assert(split_ok(ins@[w]@[b as int]@, so[w]@, np as int));
            }
            assert(task.ins@ == so);
            assert(task.ebits@ == eb);
            assert(task.glo + task.ng <= 0x8000_0000);
            assert(forall|w: int| 0 <= w < task.ins@.len() ==> task.b < (#[trigger] task.ins@[w])@.len());
            assert(keys_in(gathered(task.ins@, task.b as int, task.ins@.len() as int), task.glo as int, task.ng as int));
            assert(cnt_pre(task));
            assert(task.pre());
        }
        ct.push(task);
        j = j + 1;
    }
    let ghost ctv = ct@;
    let couts = match fork_join(dispatch, ct) {
        Ok(o) => o,
        Err(_) => { return (Vec::new(), true); },
    };
    // Sum the pieces' counts.
    let mut acc: Vec<u64> = vec![0u64; ng];
    proof {
        assert forall|k: int| 0 <= k < ng implies #[trigger] acc@[k] == 0 by {
            assert(vstd::pervasive::cloned(0u64, acc@[k]));
        }
        assert forall|k: int| 0 <= k < ng implies #[trigger] acc@[k] as int
            == vs_of(g, glo as int, k, eb).filter(|d: int| piece_of(d, np as int) < 0).len() by {
            lemma_piece_ends(vs_of(g, glo as int, k, eb), np as int);
        }
    }
    let mut j: usize = 0;
    while j < np
        invariant
            j <= np, 1 <= np <= 4096, couts@.len() == np, ctv.len() == np, acc@.len() == ng, souts@ == so, n == ins@.len(),
            pieces_ok(ins@, so, b as int, np as int), g == gathered(ins@, b as int, ins@.len() as int), eb == ebits@,
            eb.len() < 0x100_0000_0000_0000,
            forall|i: int| 0 <= i < g.len() ==> #[trigger] in_bits(eb, evalue(g[i]) as int),
            forall|x: int| 0 <= x < np ==> (#[trigger] ctv[x]).b == x && ctv[x].glo == glo && ctv[x].ng == ng
                && ctv[x].ins == souts && ctv[x].ebits == *ebits && ctv[x].post(couts@[x]),
            forall|k: int| 0 <= k < ng ==> #[trigger] acc@[k] as int
                == vs_of(g, glo as int, k, eb).filter(|d: int| piece_of(d, np as int) < j).len(),
        decreases np - j,
    {
        if couts[j].big {
            return (Vec::new(), true);
        }
        let ghost d = couts@[j as int].dense@;
        let ghost top = Seq::new(ng as nat, |k: int| vs_of(g, glo as int, k, eb).filter(|d: int| piece_of(d, np as int) < j + 1).len() as int);
        proof {
            assert(cnt_post(ctv[j as int], couts@[j as int]));
            assert forall|k: int| 0 <= k < d.len() implies acc@[k] + d[k] <= #[trigger] top[k] < 0x1_0000_0000_0000_0000 by {
                let s = vs_of(g, glo as int, k, eb);
                lemma_piece_set(ins@, so, b as int, np as int, j as int, glo as int, k, eb);
                lemma_piece_step(s, np as int, j as int);
                lemma_fresh_bound_entries(g, glo as int, k, eb);
                s.lemma_len_filter(|d: int| piece_of(d, np as int) < j + 1);
            }
        }
        let ghost a1 = acc@;
        add_counts(&mut acc, &couts[j].pres, glo, Ghost(d), Ghost(top));
        proof {
            assert forall|k: int| 0 <= k < ng implies #[trigger] acc@[k] as int
                == vs_of(g, glo as int, k, eb).filter(|d: int| piece_of(d, np as int) < j + 1).len() by {
                let s = vs_of(g, glo as int, k, eb);
                lemma_piece_set(ins@, so, b as int, np as int, j as int, glo as int, k, eb);
                lemma_piece_step(s, np as int, j as int);
                assert(acc@[k] == a1[k] + d[k]);
            }
        }
        j = j + 1;
    }
    // The present groups.
    let ghost dn = dense_of(g, glo as int, ng as int, eb);
    proof {
        assert forall|k: int| 0 <= k < ng implies #[trigger] acc@[k] == dn[k] by {
            lemma_piece_ends(vs_of(g, glo as int, k, eb), np as int);
        }
    }
    let mut pres: Vec<u64> = Vec::new();
    let mut k: usize = 0;
    proof { assert(dn.take(0) =~= Seq::<u64>::empty()); }
    while k < ng
        invariant
            k <= ng, acc@.len() == ng, dn.len() == ng, glo + ng <= 0x8000_0000,
            forall|x: int| 0 <= x < ng ==> #[trigger] acc@[x] == dn[x],
            pres_part(pres@, dn.take(k as int), glo as int),
        decreases ng - k,
    {
        let cnt = acc[k];
        proof { assert(dn.take(k + 1) =~= dn.take(k as int).push(cnt)); }
        if cnt >= 0xFFFF_FFFF {
            return (Vec::new(), true);
        }
        let ghost p0 = pres@;
        if cnt > 0 {
            let e = (((glo + k as u64) as u64) << 32u64) | cnt;
            pres.push(e);
            proof { lemma_pres_push(p0, dn.take(k as int), glo as int, cnt, k as int); }
        } else {
            proof { lemma_pres_skip(p0, dn.take(k as int), glo as int, cnt, k as int); }
        }
        k = k + 1;
    }
    proof { assert(dn.take(ng as int) =~= dn); }
    (pres, false)
}

} // verus!
