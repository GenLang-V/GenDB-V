//! A group index over `n` items (`Hidx`): every item `i` has a group `gs[i] < ng` (a hash of the item, computed by
//! the caller); the index lists the items of group `g` at `perm[start[g] .. fill[g]]`, ascending (`grp_ok`), and
//! every item is listed in its group (`in_grp`). A lookup hashes its key to a group and scans only that group's
//! items, so its cost is the group's size, whatever the keys' values or order.
//!
//! `build_hidx` is a counting sort: it counts the items of every group, lays the groups out by their counts, then
//! appends the items in ascending order to their groups. It fails only when a count would not fit (`u32`), which
//! the counts exclude.
use vstd::prelude::*;

verus! {

pub struct Hidx {
    pub perm: Vec<u32>,
    pub start: Vec<u32>,
    pub fill: Vec<u32>,
    pub ng: usize,
}

/// Group `g` lists, at `perm[start[g] .. fill[g]]`, items below `n` of group `g`, ascending.
pub open spec fn grp_ok(perm: Seq<u32>, start: Seq<u32>, fill: Seq<u32>, gs: Seq<u32>, n: int, g: int) -> bool {
    &&& start[g] <= fill[g] <= perm.len()
    &&& forall|j: int| start[g] <= j < fill[g] ==> (#[trigger] perm[j]) < n && gs[perm[j] as int] as int == g
    &&& forall|j: int, k: int| start[g] <= j < k < fill[g] ==> #[trigger] perm[j] < #[trigger] perm[k]
}

/// Item `i` is listed in group `g`.
pub open spec fn in_grp(perm: Seq<u32>, start: Seq<u32>, fill: Seq<u32>, i: int, g: int) -> bool {
    exists|j: int| start[g] <= j < fill[g] && #[trigger] perm[j] as int == i
}

/// The index of the `n` items with groups `gs`.
pub open spec fn hidx_ok(h: Hidx, gs: Seq<u32>, n: int) -> bool {
    &&& 1 <= h.ng && h.start@.len() > h.ng && h.fill@.len() >= h.ng && gs.len() >= n
    &&& forall|g: int| 0 <= g < h.ng ==> #[trigger] grp_ok(h.perm@, h.start@, h.fill@, gs, n, g)
    &&& forall|i: int| 0 <= i < n ==> (#[trigger] gs[i]) < h.ng && in_grp(h.perm@, h.start@, h.fill@, i, gs[i] as int)
}

/// The index of the items `0 .. n` with groups `g[0 .. n]`, each below `ng`.
pub fn build_hidx(g: &Vec<u32>, n: usize, ng: usize) -> (r: Option<Hidx>)
    requires
        g@.len() >= n, 1 <= ng < 0x8000_0000, n < 0x8000_0000,
        forall|i: int| 0 <= i < n ==> (#[trigger] g@[i]) < ng,
    ensures r matches Some(h) ==> hidx_ok(h, g@, n as int) && h.ng == ng,
{
    let ghost gs = g@;
    // the count of every group
    let mut count: Vec<u32> = vec![0u32; ng];
    let mut i: usize = 0;
    while i < n
        invariant
            g@ == gs, gs.len() >= n, n < 0x8000_0000, i <= n, count@.len() == ng,
            forall|x: int| 0 <= x < n ==> (#[trigger] gs[x]) < ng,
            forall|x: int| 0 <= x < ng ==> #[trigger] count@[x] <= i,
        decreases n - i,
    {
        let gi = g[i] as usize;
        count[gi] = count[gi] + 1;
        i = i + 1;
    }
    // the group starts
    let mut start: Vec<u32> = Vec::with_capacity(ng + 1);
    start.push(0);
    let mut acc: u32 = 0;
    let mut x: usize = 0;
    while x < ng
        invariant
            x <= ng, ng < 0x8000_0000, count@.len() == ng, start@.len() == x + 1, acc == start@[x as int], acc as int <= n, n < 0x8000_0000,
            forall|a: int, w: int| 0 <= a <= w <= x ==> #[trigger] start@[a] <= #[trigger] start@[w],
        decreases ng - x,
    {
        if count[x] > (n as u32) - acc {
            return None;
        }
        acc = acc + count[x];
        let ghost s0 = start@;
        start.push(acc);
        proof {
            assert forall|a: int, w: int| 0 <= a <= w <= x + 1 implies #[trigger] start@[a] <= #[trigger] start@[w] by {
                if w == x + 1 && a < w { assert(start@[a] == s0[a]); assert(s0[a] <= s0[x as int]); }
                if w <= x { assert(start@[a] == s0[a] && start@[w] == s0[w]); }
            }
        }
        x = x + 1;
    }
    let mut fill: Vec<u32> = Vec::with_capacity(ng);
    let mut x: usize = 0;
    while x < ng
        invariant x <= ng, start@.len() == ng + 1, fill@.len() == x, forall|a: int| 0 <= a < x ==> #[trigger] fill@[a] == start@[a],
        decreases ng - x,
    {
        fill.push(start[x]);
        x = x + 1;
    }
    // the items, ascending, into their groups
    let mut perm: Vec<u32> = vec![0u32; n];
    let mut i: usize = 0;
    proof {
        assert forall|q: int| 0 <= q < ng implies #[trigger] grp_ok(perm@, start@, fill@, gs, 0, q) by {
            assert(start@[q] <= start@[ng as int]);
        }
    }
    while i < n
        invariant
            g@ == gs, gs.len() >= n, n < 0x8000_0000, 1 <= ng < 0x8000_0000, i <= n, perm@.len() == n,
            forall|x: int| 0 <= x < n ==> (#[trigger] gs[x]) < ng,
            start@.len() == ng + 1, fill@.len() == ng, start@[ng as int] <= n,
            forall|a: int, w: int| 0 <= a <= w <= ng ==> #[trigger] start@[a] <= #[trigger] start@[w],
            forall|q: int| 0 <= q < ng ==> #[trigger] fill@[q] <= start@[q + 1],
            forall|q: int| 0 <= q < ng ==> #[trigger] grp_ok(perm@, start@, fill@, gs, i as int, q),
            forall|x: int| 0 <= x < i ==> in_grp(perm@, start@, fill@, x, #[trigger] gs[x] as int),
        decreases n - i,
    {
        let gi = g[i] as usize;
        let p = fill[gi];
        if p >= start[gi + 1] {
            return None;
        }
        let ghost (p0, f0) = (perm@, fill@);
        proof {
            assert(grp_ok(p0, start@, f0, gs, i as int, gi as int));
            assert(start@[gi as int + 1] <= start@[ng as int]);
        }
        perm[p as usize] = i as u32;
        fill[gi] = p + 1;
        proof {
            assert forall|q: int| 0 <= q < ng implies #[trigger] grp_ok(perm@, start@, fill@, gs, i as int + 1, q) by {
                assert(grp_ok(p0, start@, f0, gs, i as int, q));
                if q != gi as int {
                    if q < gi as int {
                        assert(start@[q + 1] <= start@[gi as int]);
                    } else {
                        assert(start@[gi as int + 1] <= start@[q]);
                    }
                    assert forall|j: int| start@[q] <= j < fill@[q] implies (#[trigger] perm@[j]) < i + 1
                        && gs[perm@[j] as int] as int == q by {
                        assert(perm@[j] == p0[j]);
                    }
                    assert forall|j: int, k: int| start@[q] <= j < k < fill@[q] implies #[trigger] perm@[j] < #[trigger] perm@[k] by {
                        assert(perm@[j] == p0[j] && perm@[k] == p0[k]);
                    }
                } else {
                    assert forall|j: int| start@[q] <= j < fill@[q] implies (#[trigger] perm@[j]) < i + 1
                        && gs[perm@[j] as int] as int == q by {
                        if j < p { assert(perm@[j] == p0[j]); }
                    }
                    assert forall|j: int, k: int| start@[q] <= j < k < fill@[q] implies #[trigger] perm@[j] < #[trigger] perm@[k] by {
                        assert(perm@[j] == p0[j]);
                        if k < p { assert(perm@[k] == p0[k]); }
                    }
                }
            }
            assert forall|x: int| 0 <= x < i + 1 implies in_grp(perm@, start@, fill@, x, #[trigger] gs[x] as int) by {
                if x < i {
                    let q = gs[x] as int;
                    assert(in_grp(p0, start@, f0, x, q));
                    let j = choose|j: int| start@[q] <= j < f0[q] && #[trigger] p0[j] as int == x;
                    assert(grp_ok(p0, start@, f0, gs, i as int, q));
                    if q != gi as int {
                        if q < gi as int { assert(start@[q + 1] <= start@[gi as int]); } else { assert(start@[gi as int + 1] <= start@[q]); }
                    }
                    assert(perm@[j] == p0[j]);
                } else {
                    assert(perm@[p as int] as int == x);
                }
            }
        }
        i = i + 1;
    }
    let h = Hidx { perm, start, fill, ng };
    proof {
        assert forall|q: int| 0 <= q < h.ng implies #[trigger] grp_ok(h.perm@, h.start@, h.fill@, gs, n as int, q) by {
            assert(grp_ok(perm@, start@, fill@, gs, n as int, q));
        }
        assert forall|x: int| 0 <= x < n implies (#[trigger] gs[x]) < h.ng && in_grp(h.perm@, h.start@, h.fill@, x, gs[x] as int) by {
            assert(in_grp(perm@, start@, fill@, x, gs[x] as int));
        }
    }
    Some(h)
}

/// Whether some group lists more than `lim` items (a hash that spread the items badly).
pub fn hidx_long(h: &Hidx, lim: u32) -> (r: bool)
    requires h.start@.len() > h.ng, h.fill@.len() >= h.ng,
{
    let mut g: usize = 0;
    while g < h.ng
        invariant g <= h.ng, h.start@.len() > h.ng, h.fill@.len() >= h.ng,
        decreases h.ng - g,
    {
        let (a, b) = (h.start[g], h.fill[g]);
        if b > a && b - a > lim {
            return true;
        }
        g = g + 1;
    }
    false
}

} // verus!
