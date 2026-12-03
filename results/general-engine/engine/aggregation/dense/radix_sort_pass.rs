//! Sorting helpers of `range_partitioning` (no allocation, usable on worker tasks): the dense group index of one row of the
//! shared id lists (`row_gidx`), and one stable counting pass of an LSD radix sort of `(key, value)` pairs by an
//! 11-bit digit of the key (`radix_pass`). A pass writes each input pair to the end of its digit's segment; the
//! segments' starts come from the digit counts (checked to tile the output), so the output is a rearrangement of the
//! input: output position `y` holds input position `so[y]`, `so` injective (`rearr`). Correctness never depends on
//! the order reached, only on the rearrangement.
use vstd::prelude::*;
use crate::agent::aggregation::dense::dense_group_by::{
    Shape, shape_wf, ids_ok, idv, gidx, rtup, lemma_gpre0, gpre, kc_input, key_dig_id, rads, lemma_gstep, lemma_gfin
};
use crate::agent::support::radix_digits::{RADIX, dig, dig_exec, rearr, inseg, lemma_mono, lemma_find_seg_rec, lemma_seg_disj, st_get};

verus! {

/// The dense group index of row `r` of the id lists (`None`: the row has none).
pub fn row_gidx(sh: &Shape, ids: &Vec<Vec<u32>>, r: usize, Ghost(n): Ghost<int>) -> (g: Option<usize>)
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), n),
        r < n,
    ensures
        g matches Some(x) ==> gidx(*sh, rtup(idv(ids@), r as int)) == Some(x as int) && x < sh.ng,
    no_unwind
{
    let ghost iv = idv(ids@);
    let ghost s = *sh;
    let ghost tup = rtup(iv, r as int);
    let nk = sh.keys.len();
    let nin = ids.len();
    let mut g: usize = 0;
    proof {
        lemma_gpre0(s, tup);
    }
    let mut p: usize = 0;
    while p < nk
        invariant
            s == *sh,
            shape_wf(s),
            iv == idv(ids@),
            ids_ok(iv, n),
            r < n,
            tup == rtup(iv, r as int),
            nk == s.keys@.len(),
            nin == ids@.len(),
            p <= nk,
            gpre(s, tup, p as int, g as int),
        decreases nk - p,
    {
        let k = kc_input(&sh.keys[p]);
        if k >= nin {
            return None;
        }
        let l = &ids[k];
        proof {
            assert(iv[k as int] == l@);
            assert(l@.len() == n);
        }
        let id = l[r];
        proof {
            assert(tup[k as int] == id);
        }
        let d = match key_dig_id(sh, p, id, Ghost(tup)) {
            Some(d) => d,
            None => {
                return None;
            },
        };
        let rr = sh.radix[p];
        proof {
            assert(rads(s)[p as int] == rr as int);
            lemma_gstep(s, tup, p as int, g as int, d as int);
            assert(g * rr + d < s.ng);
        }
        g = g * rr + d;
        p = p + 1;
    }
    proof {
        lemma_gfin(s, tup, g as int);
    }
    Some(g)
}

pub proof fn lemma_mono_pub(st: Seq<usize>, nb: int, a: int, b: int)
    requires
        st.len() == nb + 1,
        forall|q: int| 0 <= q < nb ==> #[trigger] st[q] <= st[q + 1],
        0 <= a <= b <= nb,
    ensures st[a] <= st[b],
{
    lemma_mono(st, nb, a, b);
}

proof fn lemma_find_seg(st: Seq<usize>, nb: int, y: int) -> (b: int)
    requires
        nb >= 1,
        st.len() == nb + 1,
        forall|q: int| 0 <= q < nb ==> #[trigger] st[q] <= st[q + 1],
        st[0] <= y < st[nb],
    ensures 0 <= b < nb, st[b] <= y < st[b + 1],
{
    lemma_find_seg_rec(st, nb, y, nb)
}

/// The scatter state of a pass after `x` input pairs: segment `q` of the output holds, from `st[q]` to `cur[q]`,
/// increasing input positions of digit `q` (`so`), with their values.
#[verifier::opaque]
pub open spec fn pstate(ka: Seq<u32>, va: Seq<u32>, vb: Seq<u32>, st: Seq<usize>, cur: Seq<usize>, so: Seq<int>, x: int,
    shift: u32) -> bool {
    &&& forall|q: int| 0 <= q < RADIX ==> st[q] <= #[trigger] cur[q] <= st[q + 1]
    &&& forall|q: int, y: int| #[trigger] inseg(st, cur, q, y) ==>
            0 <= so[y] < x && dig(ka[so[y]], shift) == q && vb[y] == va[so[y]]
    &&& forall|q: int, y: int, z: int| #[trigger] inseg(st, cur, q, y) && #[trigger] inseg(st, cur, q, z) && y < z ==> so[y] < so[z]
}

proof fn lemma_pstep(ka: Seq<u32>, va: Seq<u32>, vb0: Seq<u32>, vb: Seq<u32>, st: Seq<usize>, cu0: Seq<usize>, cur: Seq<usize>,
    so0: Seq<int>, so: Seq<int>, x: int, shift: u32, q: int, y: int)
    requires
        st[RADIX as int] <= so.len(),
        st[RADIX as int] <= vb.len(),
        st.len() == RADIX + 1,
        forall|r: int| 0 <= r < RADIX ==> #[trigger] st[r] <= st[r + 1],
        pstate(ka, va, vb0, st, cu0, so0, x, shift),
        cu0.len() == RADIX,
        0 <= q < RADIX,
        0 <= x,
        dig(ka[x], shift) == q,
        y == cu0[q],
        y < st[q + 1],
        cur == cu0.update(q, (y + 1) as usize),
        so == so0.update(y, x),
        vb.len() == vb0.len(),
        y < vb.len(),
        vb[y] == va[x],
        forall|z: int| 0 <= z < vb.len() && z != y ==> #[trigger] vb[z] == vb0[z],
        so0.len() == so.len(),
        y < so.len(),
    ensures
        pstate(ka, va, vb, st, cur, so, x + 1, shift),
{
    reveal(pstate);
    lemma_pstep_a(st, cu0, cur, q, y);
    lemma_pstep_b(ka, va, vb0, vb, st, cu0, cur, so0, so, x, shift, q, y);
    lemma_pstep_c(st, cu0, cur, so0, so, x, q, y);
}

proof fn lemma_pstep_a(st: Seq<usize>, cu0: Seq<usize>, cur: Seq<usize>, q: int, y: int)
    requires
        st.len() == RADIX + 1,
        cu0.len() == RADIX,
        forall|r: int| 0 <= r < RADIX ==> st[r] <= #[trigger] cu0[r] <= st[r + 1],
        0 <= q < RADIX,
        y == cu0[q],
        y < st[q + 1],
        cur == cu0.update(q, (y + 1) as usize),
    ensures
        forall|r: int| 0 <= r < RADIX ==> st[r] <= #[trigger] cur[r] <= st[r + 1],
{
    assert forall|q2: int| 0 <= q2 < RADIX implies st[q2] <= #[trigger] cur[q2] <= st[q2 + 1] by {
        if q2 != q {
            assert(cur[q2] == cu0[q2]);
        } else {
            assert(st[q] <= cu0[q]);
        }
    }
}

proof fn lemma_pstep_b(ka: Seq<u32>, va: Seq<u32>, vb0: Seq<u32>, vb: Seq<u32>, st: Seq<usize>, cu0: Seq<usize>, cur: Seq<usize>,
    so0: Seq<int>, so: Seq<int>, x: int, shift: u32, q: int, y: int)
    requires
        st[RADIX as int] <= so.len(),
        st[RADIX as int] <= vb.len(),
        st.len() == RADIX + 1,
        forall|r: int| 0 <= r < RADIX ==> #[trigger] st[r] <= st[r + 1],
        cu0.len() == RADIX,
        forall|r: int| 0 <= r < RADIX ==> st[r] <= #[trigger] cu0[r] <= st[r + 1],
        forall|r: int, y2: int| #[trigger] inseg(st, cu0, r, y2) ==>
            0 <= so0[y2] < x && dig(ka[so0[y2]], shift) == r && vb0[y2] == va[so0[y2]],
        0 <= q < RADIX,
        0 <= x,
        dig(ka[x], shift) == q,
        y == cu0[q],
        y < st[q + 1],
        cur == cu0.update(q, (y + 1) as usize),
        so == so0.update(y, x),
        vb.len() == vb0.len(),
        y < vb.len(),
        vb[y] == va[x],
        forall|z: int| 0 <= z < vb.len() && z != y ==> #[trigger] vb[z] == vb0[z],
        so0.len() == so.len(),
        y < so.len(),
    ensures
        forall|r: int, y2: int| #[trigger] inseg(st, cur, r, y2) ==>
            0 <= so[y2] < x + 1 && dig(ka[so[y2]], shift) == r && vb[y2] == va[so[y2]],
{
    assert forall|q2: int, y2: int| #[trigger] inseg(st, cur, q2, y2) implies
        0 <= so[y2] < x + 1 && dig(ka[so[y2]], shift) == q2 && vb[y2] == va[so[y2]] by {
        if y2 == y {
            if q2 != q {
                assert(st[q] <= y < st[q + 1]);
                assert(cur[q2] == cu0[q2]);
                lemma_seg_disj(st, RADIX as int, q2, q, y2);
            }
        } else {
            lemma_mono(st, RADIX as int, q2 + 1, RADIX as int);
            assert(so[y2] == so0[y2] && vb[y2] == vb0[y2]);
            if q2 == q {
                assert(y2 < cu0[q]);
            } else {
                assert(cur[q2] == cu0[q2]);
            }
            assert(inseg(st, cu0, q2, y2));
        }
    }
}

proof fn lemma_pstep_c(st: Seq<usize>, cu0: Seq<usize>, cur: Seq<usize>, so0: Seq<int>, so: Seq<int>, x: int, q: int, y: int)
    requires
        st[RADIX as int] <= so.len(),
        st.len() == RADIX + 1,
        forall|r: int| 0 <= r < RADIX ==> #[trigger] st[r] <= st[r + 1],
        cu0.len() == RADIX,
        forall|r: int| 0 <= r < RADIX ==> st[r] <= #[trigger] cu0[r] <= st[r + 1],
        forall|r: int, y2: int| #[trigger] inseg(st, cu0, r, y2) ==> 0 <= so0[y2] < x,
        forall|r: int, y2: int, z2: int| #[trigger] inseg(st, cu0, r, y2) && #[trigger] inseg(st, cu0, r, z2) && y2 < z2 ==> so0[y2] < so0[z2],
        0 <= q < RADIX,
        y == cu0[q],
        y < st[q + 1],
        cur == cu0.update(q, (y + 1) as usize),
        so == so0.update(y, x),
        so0.len() == so.len(),
        y < so.len(),
    ensures
        forall|r: int, y2: int, z2: int| #[trigger] inseg(st, cur, r, y2) && #[trigger] inseg(st, cur, r, z2) && y2 < z2 ==> so[y2] < so[z2],
{
    assert forall|q2: int, y2: int, z2: int| #[trigger] inseg(st, cur, q2, y2) && #[trigger] inseg(st, cur, q2, z2) && y2 < z2 implies
        so[y2] < so[z2] by {
        lemma_mono(st, RADIX as int, q2 + 1, RADIX as int);
        if q2 == q {
            if z2 == y {
                assert(so[y2] == so0[y2]);
                assert(inseg(st, cu0, q2, y2));
                assert(0 <= so0[y2] < x);
            } else {
                assert(so[y2] == so0[y2] && so[z2] == so0[z2]);
                assert(inseg(st, cu0, q2, y2) && inseg(st, cu0, q2, z2));
            }
        } else {
            assert(cur[q2] == cu0[q2]);
            lemma_mono(st, RADIX as int, q2 + 1, RADIX as int);
            if y2 == y {
                lemma_seg_disj(st, RADIX as int, q2, q, y2);
            } else if z2 == y {
                lemma_seg_disj(st, RADIX as int, q2, q, z2);
            }
            assert(so[y2] == so0[y2] && so[z2] == so0[z2]);
            assert(inseg(st, cu0, q2, y2) && inseg(st, cu0, q2, z2));
        }
    }
}

/// The segment starts of a pass: `cnt[d]` the number of pairs of digits below `d` (`false`: they do not reach
/// `len`).
fn pass_starts(ka: &Vec<u32>, len: usize, shift: u32, cnt: &mut Vec<usize>) -> (ok: bool)
    requires
        shift < 32,
        len <= ka@.len(),
        old(cnt)@.len() == RADIX + 1,
    ensures
        final(cnt)@.len() == RADIX + 1,
        ok ==> final(cnt)@[0] == 0 && final(cnt)@[RADIX as int] == len
            && forall|q: int| 0 <= q < RADIX ==> #[trigger] final(cnt)@[q] <= final(cnt)@[q + 1],
    no_unwind
{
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
        invariant x <= len, len <= ka@.len(), cnt@.len() == RADIX + 1, shift < 32, cnt@[0] == 0,
        decreases len - x,
    {
        let d = dig_exec(ka[x], shift);
        let c = cnt[d + 1];
        if c < usize::MAX {
            cnt[d + 1] = c + 1;
        }
        x = x + 1;
    }
    // segment starts: st[d] = cnt[d] after the prefix sums (cnt[0] = 0)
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
            forall|q: int| 0 <= q <= d ==> #[trigger] cnt@[q] <= len,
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
            assert forall|q: int| 0 <= q <= d + 1 implies #[trigger] cnt@[q] <= len by {
                if q <= d {
                    assert(cnt@[q] == c0[q]);
                }
            }
        }
        acc = a2;
        d = d + 1;
    }
    cnt[RADIX] == len
}

proof fn lemma_pass_done(ka: Seq<u32>, va: Seq<u32>, vb: Seq<u32>, st: Seq<usize>, cur: Seq<usize>, so: Seq<int>, len: int, shift: u32)
    requires
        st.len() == RADIX + 1,
        cur.len() == RADIX,
        st[0] == 0,
        st[RADIX as int] == len,
        forall|q: int| 0 <= q < RADIX ==> #[trigger] st[q] <= st[q + 1],
        forall|q: int| 0 <= q < RADIX ==> #[trigger] cur[q] == st[q + 1],
        so.len() == len,
        pstate(ka, va, vb, st, cur, so, len, shift),
    ensures
        rearr(so, len),
        forall|y: int| 0 <= y < len ==> #[trigger] vb[y] == va[so[y]],
{
    reveal(pstate);
    assert forall|y: int| 0 <= y < len implies 0 <= #[trigger] so[y] < len && vb[y] == va[so[y]] by {
        let q = lemma_find_seg(st, RADIX as int, y);
        assert(inseg(st, cur, q, y));
    }
    assert forall|y1: int, y2: int| 0 <= y1 < len && 0 <= y2 < len && y1 != y2 implies #[trigger] so[y1] != #[trigger] so[y2] by {
        let q1 = lemma_find_seg(st, RADIX as int, y1);
        let q2 = lemma_find_seg(st, RADIX as int, y2);
        assert(inseg(st, cur, q1, y1));
        assert(inseg(st, cur, q2, y2));
        if q1 == q2 {
            if y1 < y2 {
                assert(so[y1] < so[y2]);
            } else {
                assert(so[y2] < so[y1]);
            }
        }
    }
}

/// One counting pass: pairs `(ka[x], va[x])`, `x < len`, written to `(kb, vb)` stably by the digit of the key at
/// `shift` (`false`: the counts do not tile the output, which cannot happen).
#[verifier::spinoff_prover]
pub fn radix_pass(ka: &Vec<u32>, va: &Vec<u32>, kb: &mut Vec<u32>, vb: &mut Vec<u32>, cnt: &mut Vec<usize>, cur: &mut Vec<usize>,
    len: usize, shift: u32) -> (r: (bool, Ghost<Seq<int>>))
    requires
        shift < 32,
        len <= ka@.len(),
        len <= va@.len(),
        len <= old(kb)@.len(),
        len <= old(vb)@.len(),
        old(cnt)@.len() == RADIX + 1,
        old(cur)@.len() == RADIX,
    ensures
        final(cur)@.len() == RADIX,
        final(kb)@.len() == old(kb)@.len(),
        final(vb)@.len() == old(vb)@.len(),
        final(cnt)@.len() == RADIX + 1,
        r.0 ==> rearr(r.1@, len as int) && forall|y: int| 0 <= y < len ==> #[trigger] final(vb)@[y] == va@[r.1@[y]],
    no_unwind
{
    let ghost mut so: Seq<int> = Seq::new(len as nat, |y: int| 0int);
    if !pass_starts(ka, len, shift, cnt) {
        return (false, Ghost(so));
    }
    let ghost st = cnt@;
    // the write position of every digit, from its segment's start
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
        assert(pstate(ka@, va@, vb@, st, cur@, so, 0, shift));
    }
    let mut x: usize = 0;
    while x < len
        invariant
            x <= len,
            len <= ka@.len(),
            len <= va@.len(),
            cur@.len() == RADIX,
            cnt@ == st,
            kb@.len() >= len,
            vb@.len() >= len,
            kb@.len() == old(kb)@.len(),
            vb@.len() == old(vb)@.len(),
            shift < 32,
            st.len() == RADIX + 1,
            st[0] == 0,
            st[RADIX as int] == len,
            forall|q: int| 0 <= q < RADIX ==> #[trigger] st[q] <= st[q + 1],
            so.len() == len,
            pstate(ka@, va@, vb@, st, cur@, so, x as int, shift),
        decreases len - x,
    {
        let k = ka[x];
        let q = dig_exec(k, shift);
        let y = cur[q];
        if y >= st_get(&cnt, q + 1, Ghost(st)) {
            return (false, Ghost(so));
        }
        proof {
            lemma_mono(st, RADIX as int, q + 1, RADIX as int);
        }
        let ghost so0 = so;
        let ghost vb0 = vb@;
        let ghost cu0 = cur@;
        kb[y] = k;
        vb[y] = va[x];
        cur[q] = y + 1;
        proof {
            so = so.update(y as int, x as int);
            assert(cur@ == cu0.update(q as int, (y + 1) as usize));
            lemma_pstep(ka@, va@, vb0, vb@, st, cu0, cur@, so0, so, x as int, shift, q as int, y as int);
        }
        x = x + 1;
    }
    // every segment filled
    let mut d: usize = 0;
    while d < RADIX
        invariant
            d <= RADIX,
            cur@.len() == RADIX,
            cnt@ == st,
            kb@.len() == old(kb)@.len(),
            vb@.len() == old(vb)@.len(),
            st.len() == RADIX + 1,
            st[0] == 0,
            st[RADIX as int] == len,
            forall|q: int| 0 <= q < RADIX ==> #[trigger] st[q] <= st[q + 1],
            so.len() == len,
            pstate(ka@, va@, vb@, st, cur@, so, len as int, shift),
            forall|q: int| 0 <= q < d ==> #[trigger] cur@[q] == st[q + 1],
        decreases RADIX - d,
    {
        if cur[d] != st_get(&cnt, d + 1, Ghost(st)) {
            return (false, Ghost(so));
        }
        d = d + 1;
    }
    proof {
        lemma_pass_done(ka@, va@, vb@, st, cur@, so, len as int, shift);
    }
    (true, Ghost(so))
}

pub open spec fn inj_below(v: Seq<u32>, len: int) -> bool {
    &&& 0 <= len <= v.len()
    &&& forall|i: int| 0 <= i < len ==> (#[trigger] v[i] as int) < len
    &&& forall|i: int, j: int| 0 <= i < len && 0 <= j < len && i != j ==> #[trigger] v[i] != #[trigger] v[j]
}

pub proof fn lemma_rearr_inj(va: Seq<u32>, vb: Seq<u32>, so: Seq<int>, len: int)
    requires
        inj_below(va, len),
        rearr(so, len),
        len <= vb.len(),
        forall|y: int| 0 <= y < len ==> #[trigger] vb[y] == va[so[y]],
    ensures
        inj_below(vb, len),
{
    assert forall|i: int| 0 <= i < len implies (#[trigger] vb[i] as int) < len by {
        assert(vb[i] == va[so[i]]);
    }
    assert forall|i: int, j: int| 0 <= i < len && 0 <= j < len && i != j implies #[trigger] vb[i] != #[trigger] vb[j] by {
        assert(vb[i] == va[so[i]] && vb[j] == va[so[j]]);
        assert(so[i] != so[j]);
    }
}

/// The values `va[0 .. len]` ordered by their keys `ka`, LSD radix passes over the low `nbits` bits of the keys
/// (`false`: a pass that failed, which cannot happen). The values stay distinct and below `len`.
pub fn order_by_key(ka: &mut Vec<u32>, va: &mut Vec<u32>, kb: &mut Vec<u32>, vb: &mut Vec<u32>, cnt: &mut Vec<usize>,
    cur: &mut Vec<usize>, len: usize, nbits: u32) -> (ok: bool)
    requires
        len <= old(ka)@.len(),
        len <= old(kb)@.len(),
        len <= old(vb)@.len(),
        inj_below(old(va)@, len as int),
        old(cnt)@.len() == RADIX + 1,
        old(cur)@.len() == RADIX,
        nbits <= 32,
    ensures
        ok ==> inj_below(final(va)@, len as int),
        old(ka)@.len() == old(kb)@.len() && old(va)@.len() == old(vb)@.len() ==> final(ka)@.len() == old(ka)@.len()
            && final(kb)@.len() == old(ka)@.len() && final(va)@.len() == old(va)@.len() && final(vb)@.len() == old(va)@.len(),
        final(cnt)@.len() == RADIX + 1,
        final(cur)@.len() == RADIX,
    no_unwind
{
    let ghost (kl, vl, eq) = (ka@.len(), va@.len(), ka@.len() == kb@.len() && va@.len() == vb@.len());
    let mut shift: u32 = 0;
    while shift < nbits
        invariant
            eq ==> ka@.len() == kl && kb@.len() == kl && va@.len() == vl && vb@.len() == vl,
            kl == old(ka)@.len(),
            vl == old(va)@.len(),
            eq == (old(ka)@.len() == old(kb)@.len() && old(va)@.len() == old(vb)@.len()),
            len <= ka@.len(),
            len <= kb@.len(),
            len <= va@.len(),
            len <= vb@.len(),
            inj_below(va@, len as int),
            cnt@.len() == RADIX + 1,
            cur@.len() == RADIX,
            nbits <= 32,
            shift <= nbits + 11,
        decreases nbits + 11 - shift,
    {
        let (ok, so) = radix_pass(ka, va, kb, vb, cnt, cur, len, shift);
        if !ok {
            return false;
        }
        proof {
            lemma_rearr_inj(va@, vb@, so@, len as int);
        }
        core::mem::swap(ka, kb);
        core::mem::swap(va, vb);
        shift = shift + 11;
    }
    true
}

} // verus!
