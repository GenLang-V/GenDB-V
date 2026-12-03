//! Locality of join steps on one worker: before a step whose probe keys are read from a big base input whose ids
//! are spread over its rows (sampled neighbours far apart), the joined tuples are sorted by that input's ids, so that
//! the step's key reads and every later read of that input's columns (later steps, grouping) walk its rows in
//! increasing order instead of jumping at random. The joined id columns are copied one after the other into one
//! buffer (`to_strided`), then stable LSD radix passes over the ids (above their low `LOWB` bits) move every column
//! at once (`spass`): a pass writes each tuple to the end of its digit's segment, the segments' starts coming from
//! the digit counts (checked to tile the output), so it is a rearrangement of the tuples (`cols_rearr`: output
//! position `y` holds input position `so[y]`, `so` injective). The sorted buffer is one block (`chunked_tuple_lists::Blk::S`)
//! holding the same tuples (`engine_link::bag::lemma_perm_bag`). Correctness never depends on the order reached.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{JKey, BIG_ROWS, list_exact, ltup, good};
use crate::agent::joins::chunked_tuple_lists::{
    Blk, blk_wf, blk_cnt, bcnt, blk_get, bat, lemma_slot_lt, lemma_slot_inj, chunks_exact, bsv, btup, bval, bpos
};
use crate::agent::support::radix_digits::{RADIX, dig, dig_exec, rearr, inseg, lemma_mono, lemma_find_seg_rec, lemma_seg_disj, st_get};

verus! {

/// Low id bits the sort ignores (rows that close share cache lines of a column).
pub const LOWB: u32 = 4;

/// Fewest tuples worth sorting.
pub const SORT_MIN: usize = 0x1_0000;

/// Neighbouring ids further apart than this are a far jump.
pub const FAR_IDS: u32 = 256;

// ------------------------------------------------------------------------------------------- when to sort

/// The joined input read by the probe keys with the most rows above `BIG_ROWS` (`n`: none).
pub fn probe_input(tks: &Vec<JKey>, lens: &Vec<u64>, n: usize) -> (x: usize)
    ensures x == n || (x < n && x < lens@.len() && exists|k: int| 0 <= k < tks@.len() && #[trigger] tks@[k].x == x),
{
    let mut best: usize = n;
    let mut bl: u64 = BIG_ROWS;
    let mut k: usize = 0;
    while k < tks.len()
        invariant
            k <= tks@.len(),
            best == n || (best < n && best < lens@.len() && exists|k2: int| 0 <= k2 < tks@.len() && #[trigger] tks@[k2].x == best),
        decreases tks@.len() - k,
    {
        let x = tks[k].x;
        if x < n && x < lens.len() && lens[x] > bl {
            best = x;
            bl = lens[x];
            proof { assert(tks@[k as int].x == best); }
        }
        k = k + 1;
    }
    best
}

/// Sampled spread of the first `cnt` ids of `c`: at least a quarter of about 2048 sampled neighbour pairs decrease
/// or jump over more than `FAR_IDS` ids.
pub fn col_spread(c: &Vec<u32>, cnt: usize) -> (r: bool)
    requires cnt <= c@.len(),
{
    if cnt < 2 {
        return false;
    }
    let step: usize = if (cnt - 1) / 2048 == 0 { 1 } else { (cnt - 1) / 2048 };
    let mut i: usize = 0;
    let mut far: usize = 0;
    let mut tot: usize = 0;
    while i < cnt - 1
        invariant cnt <= c@.len(), cnt >= 2, step >= 1, far <= tot, tot <= i,
        decreases cnt - i,
    {
        let a = c[i];
        let b = c[i + 1];
        if b < a || b - a > FAR_IDS {
            far = far + 1;
        }
        tot = tot + 1;
        i = if step <= cnt - i { i + step } else { cnt };
    }
    far >= tot / 4 && tot > 0
}

/// Sampled spread of slot `slot` over the blocks (about 256 neighbour pairs per block).
pub fn blocks_spread(bs: &Vec<Arc<Blk>>, slot: usize, Ghost(ns): Ghost<int>) -> (r: bool)
    requires
        slot < ns,
        forall|b: int| 0 <= b < bs@.len() ==> #[trigger] blk_wf(*bs@[b], ns),
{
    let mut far: usize = 0;
    let mut tot: usize = 0;
    let mut b: usize = 0;
    while b < bs.len()
        invariant
            slot < ns,
            forall|b2: int| 0 <= b2 < bs@.len() ==> #[trigger] blk_wf(*bs@[b2], ns),
            b <= bs@.len(),
            far <= tot,
        decreases bs@.len() - b,
    {
        let blk: &Blk = &*bs[b];
        proof { assert(blk_wf(*bs@[b as int], ns)); }
        let cnt = blk_cnt(blk);
        if cnt >= 2 {
            let step: usize = if (cnt - 1) / 256 == 0 { 1 } else { (cnt - 1) / 256 };
            let mut i: usize = 0;
            while i < cnt - 1
                invariant
                    cnt >= 2,
                    slot < ns,
                    blk_wf(*blk, ns),
                    cnt == bcnt(*blk),
                    step >= 1,
                    far <= tot,
                decreases cnt - i,
            {
                let x = blk_get(blk, slot, i, Ghost(ns));
                let y = blk_get(blk, slot, i + 1, Ghost(ns));
                if tot < usize::MAX {
                    if y < x || y - x > FAR_IDS {
                        far = far + 1;
                    }
                    tot = tot + 1;
                }
                i = if step <= cnt - i { i + step } else { cnt };
            }
        }
        b = b + 1;
    }
    far >= tot / 4 && tot > 0
}

// ------------------------------------------------------------------------------------------- radix passes

/// Every column of the strided buffer `b` (`nc` columns of `len` entries) is that column of `a` rearranged by `so`.
pub open spec fn cols_rearr(a: Seq<u32>, b: Seq<u32>, len: int, nc: int, so: Seq<int>) -> bool {
    &&& rearr(so, len)
    &&& forall|c: int, y: int| 0 <= c < nc && 0 <= y < len ==> #[trigger] bat(b, len, c, y) == bat(a, len, c, so[y])
}

proof fn lemma_col_end(c: int, nc: int, len: int)
    requires 0 <= c < nc, 0 <= len,
    ensures 0 <= c * len, c * len + len <= nc * len,
{
    assert(c * len + len == (c + 1) * len) by (nonlinear_arith);
    assert((c + 1) * len <= nc * len) by (nonlinear_arith) requires c + 1 <= nc, len >= 0;
    assert(0 <= c * len) by (nonlinear_arith) requires c >= 0, len >= 0;
}

/// The position state of a pass after `x` input tuples: segment `q` of the output is filled from `st[q]` to `cur[q]`
/// by input positions of digit `q` (`so`, output to input), and input `x2 < x` goes to the filled position
/// `dst[x2]`, the two maps inverse to each other.
#[verifier::opaque]
pub open spec fn pstate(a: Seq<u32>, len: int, kc: int, st: Seq<usize>, cur: Seq<usize>, so: Seq<int>, dst: Seq<u32>, x: int,
    shift: u32) -> bool {
    &&& forall|q: int| 0 <= q < RADIX ==> st[q] <= #[trigger] cur[q] <= st[q + 1]
    &&& forall|q: int, y: int| #[trigger] inseg(st, cur, q, y) ==>
            0 <= so[y] < x && dig(bat(a, len, kc, so[y]), shift) == q && dst[so[y]] as int == y
    &&& forall|x2: int| 0 <= x2 < x ==> inseg(st, cur, dig(bat(a, len, kc, x2), shift), #[trigger] dst[x2] as int)
            && so[dst[x2] as int] == x2
}

proof fn lemma_pstep(a: Seq<u32>, len: int, kc: int, st: Seq<usize>, cu0: Seq<usize>, cur: Seq<usize>, so0: Seq<int>,
    so: Seq<int>, d0: Seq<u32>, dst: Seq<u32>, x: int, shift: u32, q: int, y: int)
    requires
        st.len() == RADIX + 1,
        forall|r: int| 0 <= r < RADIX ==> #[trigger] st[r] <= st[r + 1],
        cu0.len() == RADIX,
        pstate(a, len, kc, st, cu0, so0, d0, x, shift),
        d0.len() == x,
        0 <= x,
        0 <= q < RADIX,
        dig(bat(a, len, kc, x), shift) == q,
        y == cu0[q],
        y < st[q + 1],
        cur == cu0.update(q, (y + 1) as usize),
        so == so0.update(y, x),
        0 <= y < so0.len(),
        dst == d0.push(y as u32),
        y <= u32::MAX,
    ensures
        pstate(a, len, kc, st, cur, so, dst, x + 1, shift),
{
    reveal(pstate);
    assert forall|q2: int| 0 <= q2 < RADIX implies st[q2] <= #[trigger] cur[q2] <= st[q2 + 1] by {
        if q2 != q {
            assert(cur[q2] == cu0[q2]);
        }
    }
    assert forall|q2: int, y2: int| #[trigger] inseg(st, cur, q2, y2) implies
        0 <= so[y2] < x + 1 && dig(bat(a, len, kc, so[y2]), shift) == q2 && dst[so[y2]] as int == y2 by {
        if y2 == y {
            if q2 != q {
                assert(st[q] <= cu0[q]);
                assert(cur[q2] == cu0[q2]);
                lemma_seg_disj(st, RADIX as int, q2, q, y2);
            }
            assert(so[y2] == x);
        } else {
            assert(so[y2] == so0[y2]);
            if q2 != q {
                assert(cur[q2] == cu0[q2]);
            }
            assert(inseg(st, cu0, q2, y2));
            assert(dst[so0[y2]] == d0[so0[y2]]);
        }
    }
    assert forall|x2: int| 0 <= x2 < x + 1 implies inseg(st, cur, dig(bat(a, len, kc, x2), shift), #[trigger] dst[x2] as int)
        && so[dst[x2] as int] == x2 by {
        if x2 == x {
            assert(dst[x2] as int == y);
            assert(st[q] <= cu0[q]);
        } else {
            let q2 = dig(bat(a, len, kc, x2), shift);
            assert(dst[x2] == d0[x2]);
            assert(inseg(st, cu0, q2, d0[x2] as int));
            if q2 != q {
                assert(cur[q2] == cu0[q2]);
                assert(st[q] <= cu0[q]);
                if d0[x2] as int == y {
                    lemma_seg_disj(st, RADIX as int, q2, q, y);
                }
            }
            assert(d0[x2] as int != y);
            assert(so[d0[x2] as int] == so0[d0[x2] as int]);
        }
    }
}

proof fn lemma_pdone(a: Seq<u32>, len: int, kc: int, st: Seq<usize>, cur: Seq<usize>, so: Seq<int>, dst: Seq<u32>, shift: u32)
    requires
        st.len() == RADIX + 1,
        cur.len() == RADIX,
        st[0] == 0,
        st[RADIX as int] == len,
        forall|q: int| 0 <= q < RADIX ==> #[trigger] st[q] <= st[q + 1],
        forall|q: int| 0 <= q < RADIX ==> #[trigger] cur[q] == st[q + 1],
        so.len() == len,
        dst.len() == len,
        pstate(a, len, kc, st, cur, so, dst, len, shift),
    ensures
        rearr(so, len),
        forall|y: int| 0 <= y < len ==> #[trigger] dst[so[y]] as int == y,
        forall|x: int| 0 <= x < len ==> (#[trigger] dst[x] as int) < len && so[dst[x] as int] == x,
{
    reveal(pstate);
    assert forall|y: int| 0 <= y < len implies 0 <= #[trigger] so[y] < len && dst[so[y]] as int == y by {
        let q = lemma_find_seg_rec(st, RADIX as int, y, RADIX as int);
        assert(inseg(st, cur, q, y));
    }
    assert forall|x: int| 0 <= x < len implies (#[trigger] dst[x] as int) < len && so[dst[x] as int] == x by {
        let q = dig(bat(a, len, kc, x), shift);
        assert(inseg(st, cur, q, dst[x] as int));
        lemma_mono(st, RADIX as int, q + 1, RADIX as int);
    }
    assert forall|y1: int, y2: int| 0 <= y1 < len && 0 <= y2 < len && y1 != y2 implies #[trigger] so[y1] != #[trigger] so[y2] by {
        assert(dst[so[y1]] as int == y1);
        assert(dst[so[y2]] as int == y2);
    }
}

/// The segment starts of a pass over key column `kc`: `cnt[d]` the number of tuples of digits below `d` (`false`:
/// they do not reach `len`).
fn spass_starts(a: &Vec<u32>, base: usize, len: usize, shift: u32, cnt: &mut Vec<usize>) -> (ok: bool)
    requires
        shift < 32,
        base + len <= a@.len(),
        old(cnt)@.len() == RADIX + 1,
    ensures
        final(cnt)@.len() == RADIX + 1,
        ok ==> final(cnt)@[0] == 0 && final(cnt)@[RADIX as int] == len
            && forall|q: int| 0 <= q < RADIX ==> #[trigger] final(cnt)@[q] <= final(cnt)@[q + 1],
{
    let _al = a.len();
    let mut b: usize = 0;
    while b <= RADIX
        invariant b <= RADIX + 1, cnt@.len() == RADIX + 1, b > 0 ==> cnt@[0] == 0,
        decreases RADIX + 1 - b,
    {
        cnt[b] = 0;
        b = b + 1;
    }
    let mut x: usize = 0;
    while x < len
        invariant
            x <= len,
            base + len <= a@.len(),
            _al == a@.len(),
            cnt@.len() == RADIX + 1,
            shift < 32,
            cnt@[0] == 0,
        decreases len - x,
    {
        let d = dig_exec(a[base + x], shift);
        let c = cnt[d + 1];
        if c < usize::MAX {
            cnt[d + 1] = c + 1;
        }
        x = x + 1;
    }
    let mut acc: usize = 0;
    let mut d: usize = 0;
    while d < RADIX
        invariant
            d <= RADIX,
            cnt@.len() == RADIX + 1,
            cnt@[0] == 0,
            acc <= len,
            cnt@[d as int] == acc,
            forall|q: int| 0 <= q < d ==> #[trigger] cnt@[q] <= cnt@[q + 1],
        decreases RADIX - d,
    {
        let k = cnt[d + 1];
        let a2 = if k <= len - acc { acc + k } else { len };
        let ghost c0 = cnt@;
        cnt[d + 1] = a2;
        proof {
            assert forall|q: int| 0 <= q < d + 1 implies #[trigger] cnt@[q] <= cnt@[q + 1] by {
                if q < d {
                    assert(cnt@[q] == c0[q] && cnt@[q + 1] == c0[q + 1]);
                }
            }
        }
        acc = a2;
        d = d + 1;
    }
    cnt[RADIX] == len
}

/// The output positions of one counting pass by the digit of the ids in column `kc` at `shift`: input `x` goes to
/// `dst[x]` (`so` the inverse; `false`: the counts do not tile the output, which cannot happen).
#[verifier::spinoff_prover]
fn spos(a: &Vec<u32>, base: usize, len: usize, kc: usize, shift: u32, cnt: &mut Vec<usize>, cur: &mut Vec<usize>, dst: &mut Vec<u32>)
    -> (r: (bool, Ghost<Seq<int>>))
    requires
        shift < 32,
        base == kc * len,
        base + len <= a@.len(),
        len <= u32::MAX,
        old(cnt)@.len() == RADIX + 1,
        old(cur)@.len() == RADIX,
        old(dst)@.len() == 0,
    ensures
        final(cnt)@.len() == RADIX + 1,
        final(cur)@.len() == RADIX,
        r.0 ==> final(dst)@.len() == len && rearr(r.1@, len as int)
            && (forall|y: int| 0 <= y < len ==> #[trigger] final(dst)@[r.1@[y]] as int == y)
            && (forall|x: int| 0 <= x < len ==> (#[trigger] final(dst)@[x] as int) < len && r.1@[final(dst)@[x] as int] == x),
{
    let ghost mut so: Seq<int> = Seq::new(len as nat, |y: int| 0int);
    let _al = a.len();
    if !spass_starts(a, base, len, shift, cnt) {
        return (false, Ghost(so));
    }
    let ghost st = cnt@;
    let mut d: usize = 0;
    while d < RADIX
        invariant
            d <= RADIX,
            cur@.len() == RADIX,
            cnt@ == st,
            st.len() == RADIX + 1,
            forall|q: int| 0 <= q < d ==> #[trigger] cur@[q] == st[q],
        decreases RADIX - d,
    {
        cur[d] = cnt[d];
        d = d + 1;
    }
    proof {
        reveal(pstate);
        assert(pstate(a@, len as int, kc as int, st, cur@, so, dst@, 0, shift));
    }
    let mut x: usize = 0;
    while x < len
        invariant
            x <= len,
            len <= u32::MAX,
            base == kc * len,
            base + len <= a@.len(),
            _al == a@.len(),
            cur@.len() == RADIX,
            cnt@ == st,
            shift < 32,
            st.len() == RADIX + 1,
            st[0] == 0,
            st[RADIX as int] == len,
            forall|q: int| 0 <= q < RADIX ==> #[trigger] st[q] <= st[q + 1],
            so.len() == len,
            dst@.len() == x,
            pstate(a@, len as int, kc as int, st, cur@, so, dst@, x as int, shift),
        decreases len - x,
    {
        let k = a[base + x];
        proof { assert(k == bat(a@, len as int, kc as int, x as int)); }
        let q = dig_exec(k, shift);
        let y = cur[q];
        if y >= st_get(cnt, q + 1, Ghost(st)) {
            return (false, Ghost(so));
        }
        proof {
            lemma_mono(st, RADIX as int, q + 1, RADIX as int);
        }
        let ghost so0 = so;
        let ghost d0 = dst@;
        let ghost cu0 = cur@;
        dst.push(y as u32);
        cur.set(q, y + 1);
        proof {
            so = so.update(y as int, x as int);
            assert(cur@ == cu0.update(q as int, (y + 1) as usize));
            lemma_pstep(a@, len as int, kc as int, st, cu0, cur@, so0, so, d0, dst@, x as int, shift, q as int, y as int);
        }
        x = x + 1;
    }
    let mut d: usize = 0;
    while d < RADIX
        invariant
            d <= RADIX,
            cur@.len() == RADIX,
            cnt@ == st,
            st.len() == RADIX + 1,
            st[0] == 0,
            st[RADIX as int] == len,
            forall|q: int| 0 <= q < RADIX ==> #[trigger] st[q] <= st[q + 1],
            so.len() == len,
            dst@.len() == len,
            pstate(a@, len as int, kc as int, st, cur@, so, dst@, len as int, shift),
            forall|q: int| 0 <= q < d ==> #[trigger] cur@[q] == st[q + 1],
        decreases RADIX - d,
    {
        if cur[d] != st_get(cnt, d + 1, Ghost(st)) {
            return (false, Ghost(so));
        }
        d = d + 1;
    }
    proof {
        lemma_pdone(a@, len as int, kc as int, st, cur@, so, dst@, shift);
    }
    (true, Ghost(so))
}

/// Column `c` (starting at `o`) of `a` scattered to `b`: input `x` to output position `dst[x]`; the other columns
/// of `b` unchanged.
fn scatter_col(a: &Vec<u32>, b: &mut Vec<u32>, o: usize, len: usize, nc: usize, dst: &Vec<u32>, Ghost(c): Ghost<int>,
    Ghost(so): Ghost<Seq<int>>)
    requires
        0 <= c < nc,
        o == c * len,
        a@.len() == nc * len,
        old(b)@.len() == nc * len,
        dst@.len() == len,
        so.len() == len,
        forall|x: int| 0 <= x < len ==> (#[trigger] dst@[x] as int) < len && so[dst@[x] as int] == x,
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|x: int| 0 <= x < len ==> #[trigger] bat(final(b)@, len as int, c, dst@[x] as int) == bat(a@, len as int, c, x),
        forall|c2: int, z: int| 0 <= c2 < nc && c2 != c && 0 <= z < len ==>
            #[trigger] bat(final(b)@, len as int, c2, z) == bat(old(b)@, len as int, c2, z),
{
    let ghost b0 = b@;
    let _al = a.len();
    let _bl = b.len();
    proof { lemma_col_end(c, nc as int, len as int); }
    let mut x: usize = 0;
    while x < len
        invariant
            0 <= c < nc,
            o == c * len,
            o + len <= a@.len(),
            a@.len() == nc * len,
            b@.len() == nc * len,
            _al == a@.len(),
            _bl == b@.len(),
            b0.len() == nc * len,
            dst@.len() == len,
            so.len() == len,
            forall|x2: int| 0 <= x2 < len ==> (#[trigger] dst@[x2] as int) < len && so[dst@[x2] as int] == x2,
            x <= len,
            forall|x2: int| 0 <= x2 < x ==> #[trigger] bat(b@, len as int, c, dst@[x2] as int) == bat(a@, len as int, c, x2),
            forall|c2: int, z: int| 0 <= c2 < nc && c2 != c && 0 <= z < len ==>
                #[trigger] bat(b@, len as int, c2, z) == bat(b0, len as int, c2, z),
        decreases len - x,
    {
        let y = dst[x] as usize;
        let v = a[o + x];
        let ghost bp = b@;
        b.set(o + y, v);
        proof {
            assert forall|x2: int| 0 <= x2 < x + 1 implies #[trigger] bat(b@, len as int, c, dst@[x2] as int) == bat(a@, len as int, c, x2) by {
                if x2 < x {
                    assert(dst@[x2] != dst@[x as int]) by {
                        assert(so[dst@[x2] as int] == x2);
                        assert(so[dst@[x as int] as int] == x as int);
                    }
                    assert(bat(b@, len as int, c, dst@[x2] as int) == bat(bp, len as int, c, dst@[x2] as int));
                }
            }
            assert forall|c2: int, z: int| 0 <= c2 < nc && c2 != c && 0 <= z < len implies
                #[trigger] bat(b@, len as int, c2, z) == bat(b0, len as int, c2, z) by {
                lemma_slot_lt(c2, nc as int, len as int, z, b@.len() as int);
                if c2 * len + z == o + y { lemma_slot_inj(c2, z, c, y as int, len as int); }
                assert(bat(b@, len as int, c2, z) == bat(bp, len as int, c2, z));
            }
        }
        x = x + 1;
    }
}

/// One counting pass: the tuples of the strided buffer `a` written to `b` stably by the digit of their id in column
/// `kc` at `shift` (`false`: the counts do not tile the output, which cannot happen).
fn spass(a: &Vec<u32>, b: &mut Vec<u32>, offs: &Vec<usize>, len: usize, nc: usize, kc: usize, shift: u32, cnt: &mut Vec<usize>,
    cur: &mut Vec<usize>) -> (r: (bool, Ghost<Seq<int>>))
    requires
        shift < 32,
        kc < nc,
        len <= u32::MAX,
        a@.len() == nc * len,
        old(b)@.len() == nc * len,
        offs@.len() == nc,
        forall|c: int| 0 <= c < nc ==> #[trigger] offs@[c] as int == c * len,
        old(cnt)@.len() == RADIX + 1,
        old(cur)@.len() == RADIX,
    ensures
        final(b)@.len() == old(b)@.len(),
        final(cnt)@.len() == RADIX + 1,
        final(cur)@.len() == RADIX,
        r.0 ==> cols_rearr(a@, final(b)@, len as int, nc as int, r.1@),
{
    proof { lemma_col_end(kc as int, nc as int, len as int); }
    let base = offs[kc];
    let mut dst: Vec<u32> = Vec::with_capacity(len);
    let (ok, so) = spos(a, base, len, kc, shift, cnt, cur, &mut dst);
    if !ok {
        return (false, so);
    }
    let ghost sov = so@;
    let mut c: usize = 0;
    while c < nc
        invariant
            c <= nc,
            a@.len() == nc * len,
            b@.len() == nc * len,
            offs@.len() == nc,
            forall|c2: int| 0 <= c2 < nc ==> #[trigger] offs@[c2] as int == c2 * len,
            dst@.len() == len,
            rearr(sov, len as int),
            forall|y: int| 0 <= y < len ==> #[trigger] dst@[sov[y]] as int == y,
            forall|x: int| 0 <= x < len ==> (#[trigger] dst@[x] as int) < len && sov[dst@[x] as int] == x,
            forall|c2: int, x: int| 0 <= c2 < c && 0 <= x < len ==> #[trigger] bat(b@, len as int, c2, dst@[x] as int) == bat(a@, len as int, c2, x),
        decreases nc - c,
    {
        let ghost bp = b@;
        scatter_col(a, b, offs[c], len, nc, &dst, Ghost(c as int), Ghost(sov));
        proof {
            assert forall|c2: int, x: int| 0 <= c2 < c + 1 && 0 <= x < len implies #[trigger] bat(b@, len as int, c2, dst@[x] as int) == bat(a@, len as int, c2, x) by {
                if c2 < c {
                    assert(bat(b@, len as int, c2, dst@[x] as int) == bat(bp, len as int, c2, dst@[x] as int));
                }
            }
        }
        c = c + 1;
    }
    proof {
        assert forall|c2: int, y: int| 0 <= c2 < nc && 0 <= y < len implies #[trigger] bat(b@, len as int, c2, y) == bat(a@, len as int, c2, sov[y]) by {
            assert(0 <= sov[y] < len);
            assert(dst@[sov[y]] as int == y);
            assert(bat(b@, len as int, c2, dst@[sov[y]] as int) == bat(a@, len as int, c2, sov[y]));
        }
    }
    (true, Ghost(sov))
}

proof fn lemma_compose(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, len: int, nc: int, p: Seq<int>, so: Seq<int>)
    requires
        cols_rearr(a, b, len, nc, p),
        cols_rearr(b, c, len, nc, so),
    ensures
        cols_rearr(a, c, len, nc, Seq::new(len as nat, |y: int| p[so[y]])),
{
    let pq = Seq::new(len as nat, |y: int| p[so[y]]);
    assert forall|y: int| 0 <= y < len implies 0 <= #[trigger] pq[y] < len by {
        assert(0 <= so[y] < len);
    }
    assert forall|y1: int, y2: int| 0 <= y1 < len && 0 <= y2 < len && y1 != y2 implies #[trigger] pq[y1] != #[trigger] pq[y2] by {
        assert(so[y1] != so[y2]);
        assert(0 <= so[y1] < len && 0 <= so[y2] < len);
    }
    assert forall|c2: int, y: int| 0 <= c2 < nc && 0 <= y < len implies #[trigger] bat(c, len, c2, y) == bat(a, len, c2, pq[y]) by {
        assert(bat(c, len, c2, y) == bat(b, len, c2, so[y]));
        assert(0 <= so[y] < len);
        assert(bat(b, len, c2, so[y]) == bat(a, len, c2, p[so[y]]));
    }
}

/// The tuples of the strided buffer `a` (`nc` columns of `len` ids) sorted by their ids in column `kc` above the low
/// `LOWB` bits, as far as the passes get: a rearrangement of the tuples.
pub fn sort_cols(a: Vec<u32>, len: usize, nc: usize, kc: usize, lowb: u32) -> (r: (Vec<u32>, Ghost<Seq<int>>))
    requires
        lowb <= 16,
        kc < nc,
        len <= u32::MAX,
        a@.len() == nc * len,
    ensures
        r.0@.len() == nc * len,
        cols_rearr(a@, r.0@, len as int, nc as int, r.1@),
{
    let ghost a0 = a@;
    let total = a.len();
    let mut offs: Vec<usize> = Vec::with_capacity(nc);
    let mut c: usize = 0;
    while c < nc
        invariant
            c <= nc,
            total == nc * len,
            offs@.len() == c,
            forall|c2: int| 0 <= c2 < c ==> #[trigger] offs@[c2] as int == c2 * len,
        decreases nc - c,
    {
        proof { lemma_col_end(c as int, nc as int, len as int); }
        offs.push(c * len);
        c = c + 1;
    }
    proof { lemma_col_end(kc as int, nc as int, len as int); }
    let base = offs[kc];
    let mut mx: u32 = 0;
    let mut i: usize = 0;
    while i < len
        invariant i <= len, base == kc * len, base + len <= a@.len(), total == a@.len(),
        decreases len - i,
    {
        let v = a[base + i];
        if v > mx {
            mx = v;
        }
        i = i + 1;
    }
    let mut cur = a;
    let mut nxt: Vec<u32> = vec![0u32; total];
    let mut cnt: Vec<usize> = vec![0usize; RADIX + 1];
    let mut cu: Vec<usize> = vec![0usize; RADIX];
    let ghost mut pi: Seq<int> = Seq::new(len as nat, |y: int| y);
    proof {
        assert forall|c2: int, y: int| 0 <= c2 < nc && 0 <= y < len implies #[trigger] bat(cur@, len as int, c2, y) == bat(a0, len as int, c2, pi[y]) by {}
    }
    let mut shift: u32 = lowb;
    while shift < 32 && (mx >> shift) > 0
        invariant
            shift < 43,
            kc < nc,
            len <= u32::MAX,
            total == nc * len,
            cur@.len() == total,
            nxt@.len() == total,
            cnt@.len() == RADIX + 1,
            cu@.len() == RADIX,
            offs@.len() == nc,
            forall|c2: int| 0 <= c2 < nc ==> #[trigger] offs@[c2] as int == c2 * len,
            cols_rearr(a0, cur@, len as int, nc as int, pi),
        decreases 43 - shift,
    {
        let (ok, so) = spass(&cur, &mut nxt, &offs, len, nc, kc, shift, &mut cnt, &mut cu);
        if !ok {
            break;
        }
        proof {
            lemma_compose(a0, cur@, nxt@, len as int, nc as int, pi, so@);
            pi = Seq::new(len as nat, |y: int| pi[so@[y]]);
        }
        core::mem::swap(&mut cur, &mut nxt);
        shift = shift + 11;
    }
    (cur, Ghost(pi))
}

// ------------------------------------------------------------------------------------------- lists

/// The id columns of the joined inputs of a flat list one after the other: column `c` is input `ks[c]`, input `k` of
/// `jset` is column `sl[k]`.
fn to_strided(ids: &Vec<Vec<u32>>, cnt: usize, jset: &Vec<bool>) -> (r: (Vec<u32>, Vec<usize>, Vec<usize>))
    requires
        ids@.len() == jset@.len(),
        forall|k: int| 0 <= k < jset@.len() && jset@[k] ==> (#[trigger] ids@[k])@.len() == cnt,
        (jset@.len() as int) * (cnt as int) <= usize::MAX,
    ensures
        r.0@.len() == r.1@.len() * cnt,
        r.1@.len() <= jset@.len(),
        r.2@.len() == jset@.len(),
        forall|k: int| 0 <= k < jset@.len() && jset@[k] ==> (#[trigger] r.2@[k] as int) < r.1@.len() && r.1@[r.2@[k] as int] == k,
        forall|c: int| 0 <= c < r.1@.len() ==> 0 <= #[trigger] r.1@[c] < jset@.len(),
        forall|c: int, i: int| 0 <= c < r.1@.len() && 0 <= i < cnt ==>
            #[trigger] bat(r.0@, cnt as int, c, i) == ids@[r.1@[c] as int]@[i],
{
    let n = jset.len();
    let mut nj: usize = 0;
    let mut k: usize = 0;
    while k < n
        invariant n == jset@.len(), k <= n, nj <= k,
        decreases n - k,
    {
        if jset[k] {
            nj = nj + 1;
        }
        k = k + 1;
    }
    proof {
        assert((nj as int) * (cnt as int) <= (n as int) * (cnt as int)) by (nonlinear_arith) requires nj <= n, cnt >= 0;
    }
    let mut a: Vec<u32> = Vec::with_capacity(nj * cnt);
    let mut ks: Vec<usize> = Vec::new();
    let mut sl: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            n == jset@.len(),
            ids@.len() == n,
            forall|k2: int| 0 <= k2 < n && jset@[k2] ==> (#[trigger] ids@[k2])@.len() == cnt,
            (n as int) * (cnt as int) <= usize::MAX,
            k <= n,
            ks@.len() <= k,
            a@.len() == ks@.len() * cnt,
            sl@.len() == k,
            forall|k2: int| 0 <= k2 < k && jset@[k2] ==> (#[trigger] sl@[k2] as int) < ks@.len() && ks@[sl@[k2] as int] == k2,
            forall|c: int| 0 <= c < ks@.len() ==> 0 <= #[trigger] ks@[c] < k,
            forall|c: int, i: int| 0 <= c < ks@.len() && 0 <= i < cnt ==>
                #[trigger] bat(a@, cnt as int, c, i) == ids@[ks@[c] as int]@[i],
        decreases n - k,
    {
        if jset[k] {
            let c = ks.len();
            let col = &ids[k];
            let ghost a0 = a@;
            let ghost ks0 = ks@;
            proof {
                assert((c as int) * (cnt as int) + (cnt as int) <= (n as int) * (cnt as int)) by (nonlinear_arith)
                    requires c + 1 <= n, cnt >= 0;
                assert(col@.len() == cnt);
            }
            let mut i: usize = 0;
            while i < cnt
                invariant
                    col@.len() == cnt,
                    i <= cnt,
                    a0.len() == c * cnt,
                    (c as int) * (cnt as int) + (cnt as int) <= usize::MAX,
                    a@.len() == c * cnt + i,
                    forall|i2: int| 0 <= i2 < c * cnt ==> #[trigger] a@[i2] == a0[i2],
                    forall|i2: int| 0 <= i2 < i ==> #[trigger] a@[c * cnt + i2] == col@[i2],
                decreases cnt - i,
            {
                let ghost ap = a@;
                a.push(col[i]);
                proof {
                    assert forall|i2: int| 0 <= i2 < c * cnt implies #[trigger] a@[i2] == a0[i2] by {
                        assert(a@[i2] == ap[i2]);
                    }
                    assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] a@[c * cnt + i2] == col@[i2] by {
                        if i2 < i { assert(a@[c * cnt + i2] == ap[c * cnt + i2]); }
                    }
                }
                i = i + 1;
            }
            proof {
                assert(a@.len() == (c + 1) * cnt) by (nonlinear_arith) requires a@.len() == c * cnt + cnt;
            }
            sl.push(c);
            ks.push(k);
            proof {
                assert forall|c2: int, i2: int| 0 <= c2 < ks@.len() && 0 <= i2 < cnt implies
                    #[trigger] bat(a@, cnt as int, c2, i2) == ids@[ks@[c2] as int]@[i2] by {
                    if c2 < c {
                        lemma_slot_lt(c2, c as int, cnt as int, i2, (c * cnt) as int);
                        assert(a@[c2 * cnt + i2] == a0[c2 * cnt + i2]);
                        assert(ks@[c2] == ks0[c2]);
                        assert(bat(a0, cnt as int, c2, i2) == ids@[ks0[c2] as int]@[i2]);
                    } else {
                        assert(c2 == c);
                        assert(a@[c * cnt + i2] == col@[i2]);
                        assert(ks@[c2] == k);
                    }
                }
                assert forall|k2: int| 0 <= k2 < k + 1 && jset@[k2] implies (#[trigger] sl@[k2] as int) < ks@.len() && ks@[sl@[k2] as int] == k2 by {
                    if k2 < k {
                        assert(ks@[sl@[k2] as int] == ks0[sl@[k2] as int]);
                    }
                }
                assert forall|c2: int| 0 <= c2 < ks@.len() implies 0 <= #[trigger] ks@[c2] < k + 1 by {
                    if c2 < c { assert(ks@[c2] == ks0[c2]); }
                }
            }
        } else {
            sl.push(0);
        }
        k = k + 1;
    }
    (a, ks, sl)
}

/// The exact list `ids` over `jset` (at most 63 inputs) sorted by the ids of joined input `col`, as one block of
/// exactly the same tuples.
pub fn sort_list<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: Vec<Vec<u32>>, cnt: usize, col: usize, lowb: u32) -> (res: (Vec<Arc<Blk>>, Vec<usize>, usize))
    requires
        lowb <= 16,
        list_exact(db, env, pv, ms, jset@, ids@, cnt as nat),
        col < jset@.len(),
        jset@[col as int],
        cnt <= u32::MAX,
        (jset@.len() as int) * (cnt as int) <= usize::MAX,
    ensures
        chunks_exact(db, env, pv, ms, jset@, bsv(res.0@), res.1@, res.2 as int),
        res.2 <= jset@.len(),
{
    let ghost ig = ids@;
    let (a, ks, sl) = to_strided(&ids, cnt, jset);
    let nc = ks.len();
    let kc = sl[col];
    let ghost av = a@;
    let ghost ksv = ks@;
    let (b, pi) = sort_cols(a, cnt, nc, kc, lowb);
    let ghost p = pi@;
    let ghost bv0 = b@;
    let blk = Blk::S { data: b, stride: cnt, cnt };
    let mut bs: Vec<Arc<Blk>> = Vec::new();
    bs.push(Arc::new(blk));
    proof {
        let bv = bsv(bs@);
        assert(bv.len() == 1 && bv[0] == blk);
        assert(blk_wf(blk, nc as int));
        // tuple r of the block is listed tuple p[r]
        assert forall|r: int| 0 <= r < cnt implies #[trigger] btup(blk, sl@, jset@, r) == ltup(ig, jset@, p[r]) by {
            assert forall|k: int| 0 <= k < jset@.len() implies btup(blk, sl@, jset@, r)[k] == ltup(ig, jset@, p[r])[k] by {
                if jset@[k] {
                    let c = sl@[k] as int;
                    assert(bval(blk, c, r) == bat(bv0, cnt as int, c, r));
                    assert(bat(bv0, cnt as int, c, r) == bat(av, cnt as int, c, p[r]));
                    assert(0 <= p[r] < cnt);
                    assert(ksv[c] == k);
                    assert(bat(av, cnt as int, c, p[r]) == ig[k]@[p[r]]);
                }
            }
            assert(btup(blk, sl@, jset@, r) =~= ltup(ig, jset@, p[r]));
        }
        assert forall|b2: int| 0 <= b2 < bv.len() implies #[trigger] blk_wf(bv[b2], nc as int) by {}
        assert forall|b2: int, r: int| bpos(bv, b2, r) implies good(db, env, pv, ms, jset@, #[trigger] btup(bv[b2], sl@, jset@, r)) by {
            assert(btup(blk, sl@, jset@, r) == ltup(ig, jset@, p[r]));
        }
        assert forall|b1: int, r1: int, b2: int, r2: int| bpos(bv, b1, r1) && bpos(bv, b2, r2) && (b1 != b2 || r1 != r2) implies
            #[trigger] btup(bv[b1], sl@, jset@, r1) != #[trigger] btup(bv[b2], sl@, jset@, r2) by {
            assert(btup(blk, sl@, jset@, r1) == ltup(ig, jset@, p[r1]));
            assert(btup(blk, sl@, jset@, r2) == ltup(ig, jset@, p[r2]));
            assert(p[r1] != p[r2]);
        }
        // the block holds every listed tuple: the same multiset of tuples
        let sa = Seq::new(cnt as nat, |q: int| ltup(ig, jset@, q));
        let sb = Seq::new(cnt as nat, |r: int| btup(blk, sl@, jset@, r));
        assert(crate::engine_link::bag::perm_of(p, sa, sb)) by {
            assert forall|r: int| 0 <= r < sb.len() implies 0 <= #[trigger] p[r] < sa.len() && sb[r] == sa[p[r]] by {
                assert(btup(blk, sl@, jset@, r) == ltup(ig, jset@, p[r]));
            }
        }
        crate::engine_link::bag::lemma_perm_bag(p, sa, sb);
        assert forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, jset@, t) implies
            exists|b2: int, r: int| bpos(bv, b2, r) && btup(bv[b2], sl@, jset@, r) == t by {
            let q = choose|q: int| 0 <= q < cnt && ltup(ig, jset@, q) == t;
            assert(sa[q] == t);
            let j = crate::engine_link::bag::lemma_bag_contains(sb, sa, q);
            assert(sb[j] == t);
            assert(bpos(bv, 0, j));
        }
    }
    (bs, sl, nc)
}

} // verus!
