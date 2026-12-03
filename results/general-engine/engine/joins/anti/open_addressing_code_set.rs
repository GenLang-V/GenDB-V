//! An open-addressing partitioned hash set of the build side's exact codes, built in parallel, and the anti probe
//! over it. Phase 1: worker tasks over contiguous chunks of the build rows count their codes per partition (low
//! bits of `hmix`), then write them into one buffer of their own, grouped by partition (section `p` of chunk `q` is
//! `filt(chunk q, p)`). Phase 2: one task per partition inserts the sections of its partition, from every chunk, into
//! a zeroed slot array by linear probing from the code's local bucket (higher hash bits); a slot holds `code + 1`
//! (0: empty), each code once. A lookup reads slots from the local bucket until the code or an empty slot: one cache
//! line for most codes. Buffers of large tasks are fresh mappings (no calling-thread memset). The anti probe emits,
//! in left order, the left ids of the probing rows whose code no build row has (`unmatched_rows::anti_idx`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use crate::agent::relations::inputs_and_tuples::NULL_ID;
use crate::agent::joins::left::left_join::{NO_CODE, extend_prefix, lemma_put_prefix, PROBE_MIN_ROWS};
use crate::agent::joins::left::partitioned_code_set::{MAX_PARTS, flat, hmix, hmix_exec, pin, filt, lbk, lemma_filt_has,
    lemma_filt_push, lemma_flat_take, rc_chunk, lemma_flat_chunks};
use crate::agent::joins::anti::unmatched_rows::{unm, anti_idx, emit_ids, lcs, lemma_anti_range, lemma_anti_split, lemma_emit_ids_add};
use crate::agent::joins::left::dictionary_join_keys::*;
use crate::agent::joins::from_block::lemma_and_le;
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_cbnd};
use crate::agent::support::zeroed_buffers::{FRESH_BYTES, FRESH_MIN_ENTRIES, zv_u32};

verus! {

/// Slots past the last local bucket (a probe run never wraps around).
pub const OPAD: usize = 0x1000;

/// A zeroed buffer of `len` words, freshly mapped when large (its pages fault in on the worker that writes them).
pub fn oz_u64(len: usize) -> (v: Vec<u64>)
    ensures
        v@.len() == len,
        forall|i: int| 0 <= i < len ==> #[trigger] v@[i] == 0u64,
{
    let full = if len >= FRESH_MIN_ENTRIES && len < FRESH_BYTES / 8 { FRESH_BYTES / 8 } else { len };
    let mut v: Vec<u64> = vec![0u64; full];
    proof {
        assert forall|i: int| 0 <= i < full implies v@[i] == 0u64 by {
            assert(vstd::pervasive::cloned::<u64>(0u64, v@[i]));
        }
    }
    let ghost v0 = v@;
    v.truncate(len);
    proof {
        assert forall|i: int| 0 <= i < len implies #[trigger] v@[i] == 0u64 by {
            assert(v@[i] == v0[i]);
        }
    }
    v
}

// ------------------------------------------------------------------------------------------- the table

pub open spec fn has_in(g: Seq<u64>, x: u64) -> bool {
    exists|i: int| 0 <= i < g.len() && g[i] == x
}

pub open spec fn slot_in(sl: Seq<u64>, g: Seq<u64>, k: int) -> bool {
    sl[k] != 0 ==> has_in(g, (sl[k] - 1) as u64)
}

pub open spec fn placed(sl: Seq<u64>, x: u64, h: int) -> bool {
    exists|pos: int| h <= pos < sl.len() && #[trigger] sl[pos] == x + 1 && forall|k: int| h <= k < pos ==> #[trigger] sl[k] != 0
}

/// The slots hold exactly the elements of `g`, each reachable from its local bucket.
pub open spec fn otab_ok(sl: Seq<u64>, g: Seq<u64>, np: u64, span: u64) -> bool {
    &&& forall|k: int| 0 <= k < sl.len() ==> #[trigger] slot_in(sl, g, k)
    &&& forall|x: u64| #[trigger] has_in(g, x) ==> placed(sl, x, lbk(x, np, span) as int)
}

/// One partition: its slots and local bucket count (`span - 1` a mask).
pub struct OPart {
    pub slots: Vec<u64>,
    pub span: u64,
}

pub open spec fn opart_ok(ps: OPart, all: Seq<u64>, np: u64, p: u64) -> bool {
    &&& 0 < ps.span
    &&& ps.span <= ps.slots@.len()
    &&& otab_ok(ps.slots@, filt(all, np, p), np, ps.span)
}

pub open spec fn oset_ok(parts: Seq<OPart>, all: Seq<u64>, np: u64) -> bool {
    &&& np < MAX_PARTS
    &&& parts.len() == np + 1
    &&& forall|p: int| 0 <= p <= np ==> opart_ok(#[trigger] parts[p], all, np, p as u64)
}

pub proof fn lemma_has_push(g: Seq<u64>, x: u64, y: u64)
    ensures has_in(g.push(x), y) == (has_in(g, y) || y == x),
{
    let h = g.push(x);
    if has_in(g, y) {
        let i = choose|i: int| 0 <= i < g.len() && g[i] == y;
        assert(h[i] == y);
    }
    if y == x {
        assert(h[g.len() as int] == y);
    }
    if has_in(h, y) {
        let i = choose|i: int| 0 <= i < h.len() && h[i] == y;
        if i < g.len() {
            assert(g[i] == y);
        }
    }
}

pub proof fn lemma_filt_add(a: Seq<u64>, b: Seq<u64>, np: u64, p: u64)
    ensures filt(a + b, np, p) == filt(a, np, p) + filt(b, np, p),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(filt(a, np, p) + filt(b, np, p) =~= filt(a, np, p));
    } else {
        let d = b.drop_last();
        lemma_filt_add(a, d, np, p);
        assert((a + b).drop_last() =~= a + d);
        assert((a + b).last() == b.last());
        let t = if pin(b.last(), np, p) { seq![b.last()] } else { Seq::<u64>::empty() };
        assert(filt(a + b, np, p) == filt(a + d, np, p) + t);
        assert(filt(b, np, p) == filt(d, np, p) + t);
        assert((filt(a, np, p) + filt(d, np, p)) + t =~= filt(a, np, p) + (filt(d, np, p) + t));
    }
}

pub proof fn lemma_filt_pin(s: Seq<u64>, np: u64, p: u64, x: u64)
    requires has_in(filt(s, np, p), x),
    ensures pin(x, np, p),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        let fd = filt(d, np, p);
        let fs = filt(s, np, p);
        let i = choose|i: int| 0 <= i < fs.len() && fs[i] == x;
        if i < fd.len() {
            assert(fs[i] == fd[i]);
            assert(has_in(fd, x));
            lemma_filt_pin(d, np, p, x);
        } else {
            assert(pin(s.last(), np, p));
        }
    }
}

pub proof fn lemma_ins_found(s0: Seq<u64>, g: Seq<u64>, x: u64, np: u64, span: u64, i: int)
    requires
        otab_ok(s0, g, np, span),
        0 <= i < s0.len(),
        s0[i] == x + 1,
    ensures
        otab_ok(s0, g.push(x), np, span),
{
    assert(slot_in(s0, g, i));
    assert((s0[i] - 1) as u64 == x);
    assert(has_in(g, x));
    assert forall|k: int| 0 <= k < s0.len() implies #[trigger] slot_in(s0, g.push(x), k) by {
        assert(slot_in(s0, g, k));
        if s0[k] != 0 {
            lemma_has_push(g, x, (s0[k] - 1) as u64);
        }
    }
    assert forall|y: u64| #[trigger] has_in(g.push(x), y) implies placed(s0, y, lbk(y, np, span) as int) by {
        lemma_has_push(g, x, y);
    }
}

pub proof fn lemma_ins_put(s0: Seq<u64>, g: Seq<u64>, x: u64, np: u64, span: u64, i: int)
    requires
        otab_ok(s0, g, np, span),
        x != NO_CODE,
        lbk(x, np, span) <= i < s0.len(),
        s0[i] == 0,
        forall|k: int| lbk(x, np, span) <= k < i ==> #[trigger] s0[k] != 0,
    ensures
        otab_ok(s0.update(i, (x + 1) as u64), g.push(x), np, span),
{
    let s1 = s0.update(i, (x + 1) as u64);
    assert forall|k: int| 0 <= k < s1.len() implies #[trigger] slot_in(s1, g.push(x), k) by {
        if k == i {
            lemma_has_push(g, x, x);
            assert((s1[k] - 1) as u64 == x);
        } else {
            assert(s1[k] == s0[k]);
            assert(slot_in(s0, g, k));
            if s0[k] != 0 {
                lemma_has_push(g, x, (s0[k] - 1) as u64);
            }
        }
    }
    assert forall|y: u64| #[trigger] has_in(g.push(x), y) implies placed(s1, y, lbk(y, np, span) as int) by {
        lemma_has_push(g, x, y);
        if y == x {
            assert(s1[i] == x + 1);
            assert forall|k: int| lbk(y, np, span) <= k < i implies #[trigger] s1[k] != 0 by {
                assert(s1[k] == s0[k]);
            }
        } else {
            assert(has_in(g, y));
            assert(placed(s0, y, lbk(y, np, span) as int));
            let pos = choose|pos: int| lbk(y, np, span) <= pos < s0.len() && #[trigger] s0[pos] == y + 1
                && forall|k: int| lbk(y, np, span) <= k < pos ==> #[trigger] s0[k] != 0;
            assert(pos != i);
            assert(s1[pos] == y + 1);
            assert forall|k: int| lbk(y, np, span) <= k < pos implies #[trigger] s1[k] != 0 by {
                assert(s0[k] != 0);
                if k != i {
                    assert(s1[k] == s0[k]);
                }
            }
        }
    }
}

/// Inserts `x` into the slots (`false`: the probe run reached the end).
pub fn oins(sl: &mut Vec<u64>, x: u64, np: u64, span: u64, Ghost(g): Ghost<Seq<u64>>) -> (ok: bool)
    requires
        otab_ok(old(sl)@, g, np, span),
        x != NO_CODE,
        0 < span <= old(sl)@.len(),
    ensures
        final(sl)@.len() == old(sl)@.len(),
        ok ==> otab_ok(final(sl)@, g.push(x), np, span),
    no_unwind
{
    let n = sl.len();
    let h = hmix_exec(x);
    let i0 = (h >> 8u64) & (span - 1);
    proof {
        lemma_and_le(h >> 8u64, (span - 1) as u64);
        assert(i0 == lbk(x, np, span));
    }
    let ghost s0 = sl@;
    let x1 = x + 1;
    let mut i = i0 as usize;
    while i < n
        invariant
            sl@ == s0,
            s0 == old(sl)@,
            n == s0.len(),
            otab_ok(s0, g, np, span),
            x != NO_CODE,
            x1 == x + 1,
            i0 == lbk(x, np, span),
            i0 <= i,
            forall|k: int| i0 <= k < i ==> #[trigger] s0[k] != 0 && s0[k] != x1,
        decreases n - i,
    {
        let v = sl[i];
        if v == x1 {
            proof {
                lemma_ins_found(s0, g, x, np, span, i as int);
            }
            return true;
        }
        if v == 0 {
            proof {
                lemma_ins_put(s0, g, x, np, span, i as int);
            }
            put(sl, i, x1);
            return true;
        }
        i = i + 1;
    }
    false
}

pub fn ofind(sl: &Vec<u64>, x: u64, np: u64, span: u64, Ghost(g): Ghost<Seq<u64>>) -> (r: bool)
    requires
        otab_ok(sl@, g, np, span),
        x != NO_CODE,
        0 < span <= sl@.len(),
    ensures
        r == has_in(g, x),
    no_unwind
{
    let n = sl.len();
    let h = hmix_exec(x);
    let i0 = (h >> 8u64) & (span - 1);
    proof {
        lemma_and_le(h >> 8u64, (span - 1) as u64);
        assert(i0 == lbk(x, np, span));
    }
    let x1 = x + 1;
    let mut i = i0 as usize;
    while i < n
        invariant
            n == sl@.len(),
            otab_ok(sl@, g, np, span),
            x != NO_CODE,
            x1 == x + 1,
            i0 == lbk(x, np, span),
            i0 <= i,
            forall|k: int| i0 <= k < i ==> #[trigger] sl@[k] != 0 && sl@[k] != x1,
        decreases n - i,
    {
        let v = sl[i];
        if v == x1 {
            proof {
                assert(slot_in(sl@, g, i as int));
            }
            return true;
        }
        if v == 0 {
            proof {
                if has_in(g, x) {
                    assert(placed(sl@, x, i0 as int));
                    let pos = choose|pos: int| i0 <= pos < sl@.len() && #[trigger] sl@[pos] == x + 1
                        && forall|k: int| i0 <= k < pos ==> #[trigger] sl@[k] != 0;
                    if pos < i {
                        assert(sl@[pos] != x1);
                    } else if pos > i {
                        assert(sl@[i as int] != 0);
                    }
                }
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        if has_in(g, x) {
            assert(placed(sl@, x, i0 as int));
            let pos = choose|pos: int| i0 <= pos < sl@.len() && #[trigger] sl@[pos] == x + 1
                && forall|k: int| i0 <= k < pos ==> #[trigger] sl@[k] != 0;
            assert(sl@[pos] != x1);
        }
    }
    false
}

pub fn has_code_o(b: u64, parts: &Vec<OPart>, np: u64, Ghost(all): Ghost<Seq<u64>>) -> (r: bool)
    requires
        b != NO_CODE,
        oset_ok(parts@, all, np),
    ensures
        r == exists|j: int| 0 <= j < all.len() && #[trigger] all[j] == b,
    no_unwind
{
    let h = hmix_exec(b);
    let p = h & np;
    proof {
        lemma_and_le(h, np);
    }
    let ps = &parts[p as usize];
    proof {
        assert(opart_ok(parts@[p as int], all, np, p));
        assert(pin(b, np, p));
        lemma_filt_has(all, np, p, b);
    }
    ofind(&ps.slots, b, np, ps.span, Ghost(filt(all, np, p)))
}

// ------------------------------------------------------------------------------------------- build, phase 1: sections

/// The sections of a chunk's buffer: section `p` (`off[p] .. cur[p]`) is partition `p`'s codes of the chunk `c`.
pub open spec fn secs_ok(out: Seq<u64>, off: Seq<usize>, cur: Seq<usize>, c: Seq<u64>, np: u64) -> bool {
    &&& off.len() == np + 2
    &&& cur.len() == np + 1
    &&& forall|p: int| 0 <= p <= np ==> off[p] <= #[trigger] cur[p] <= off[p + 1] <= out.len()
    &&& forall|p: int| 0 <= p <= np ==> out.subrange(off[p] as int, #[trigger] cur[p] as int) == filt(c, np, p as u64)
}

/// One section task: the codes of build rows `lo .. hi` grouped by partition into `out`.
pub struct ScTask {
    pub bk: Arc<Vec<BKey>>,
    pub pk: Ghost<Seq<PKey>>,
    pub npk: Ghost<int>,
    pub nr: usize,
    pub np: u64,
    pub lo: usize,
    pub hi: usize,
    pub out: Vec<u64>,
    pub off: Vec<usize>,
    pub cur: Vec<usize>,
}

impl WorkerTask for ScTask {
    type Output = (Vec<u64>, Vec<usize>, Vec<usize>, bool);

    open spec fn pre(&self) -> bool {
        &&& pkeys_wf(self.pk@, self.npk@)
        &&& bkeys_wf((*self.bk)@, self.nr as int)
        &&& keys_agree(self.pk@, (*self.bk)@)
        &&& self.lo <= self.hi <= self.nr
        &&& self.out@.len() == self.hi - self.lo
        &&& self.np < MAX_PARTS
        &&& self.off@.len() == self.np + 2
        &&& self.cur@.len() == self.np + 1
    }

    open spec fn post(&self, out: (Vec<u64>, Vec<usize>, Vec<usize>, bool)) -> bool {
        out.3 ==> secs_ok(out.0@, out.1@, out.2@, rc_chunk((*self.bk)@, self.lo as int, self.hi as int), self.np)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<u64>, Vec<usize>, Vec<usize>, bool)) {
        let ScTask { bk, pk, npk, nr, np, lo, hi, out, off, cur } = self;
        let mut o = out;
        let mut of = off;
        let mut cu = cur;
        let ks: &Vec<BKey> = &*bk;
        let m = hi - lo;
        let npc = (np + 1) as usize;
        let ghost ch = rc_chunk(ks@, lo as int, hi as int);
        // pass 1: the code count per partition
        let mut p: usize = 0;
        while p < npc
            invariant
                npc == np + 1,
                cu@.len() == npc,
                p <= npc,
            decreases npc - p,
        {
            put(&mut cu, p, 0);
            p = p + 1;
        }
        let mut k: usize = 0;
        while k < m
            invariant
                pkeys_wf(pk@, npk@),
                bkeys_wf(ks@, nr as int),
                keys_agree(pk@, ks@),
                lo <= hi <= nr,
                m == hi - lo,
                np < MAX_PARTS,
                npc == np + 1,
                k <= m,
                cu@.len() == npc,
            decreases m - k,
        {
            let c = bcode_exec(ks, lo + k, pk, npk, Ghost(nr as int));
            if c != NO_CODE {
                let q = hmix_exec(c) & np;
                proof {
                    lemma_and_le(hmix(c), np);
                }
                let v = cu[q as usize];
                if v < m {
                    put(&mut cu, q as usize, v + 1);
                }
            }
            k = k + 1;
        }
        // the section offsets; the cursors start at them
        put(&mut of, 0, 0);
        p = 0;
        while p < npc
            invariant
                npc == np + 1,
                of@.len() == npc + 1,
                cu@.len() == npc,
                p <= npc,
                of@[0] == 0,
                forall|a: int, b: int| 0 <= a <= b <= p ==> #[trigger] of@[a] <= #[trigger] of@[b],
                of@[p as int] <= m,
                forall|a: int| 0 <= a < p ==> #[trigger] cu@[a] == of@[a],
            decreases npc - p,
        {
            let v = of[p];
            let c = cu[p];
            if c > m - v {
                return (o, of, cu, false);
            }
            let ghost of0 = of@;
            put(&mut of, p + 1, v + c);
            put(&mut cu, p, v);
            proof {
                assert forall|a: int, b: int| 0 <= a <= b <= p + 1 implies #[trigger] of@[a] <= #[trigger] of@[b] by {
                    if b <= p {
                        assert(of@[a] == of0[a] && of@[b] == of0[b]);
                    } else if a <= p {
                        assert(of@[a] == of0[a]);
                        assert(of0[a] <= of0[p as int]);
                    }
                }
            }
            p = p + 1;
        }
        proof {
            assert forall|q: int| 0 <= q <= np implies o@.subrange(of@[q] as int, #[trigger] cu@[q] as int)
                == filt(ch.take(0), np, q as u64) by {
                assert(ch.take(0) =~= Seq::<u64>::empty());
                assert(o@.subrange(of@[q] as int, cu@[q] as int) =~= Seq::<u64>::empty());
            }
            assert forall|q: int| 0 <= q <= np implies of@[q] <= #[trigger] cu@[q] <= of@[q + 1] <= o@.len() by {
                assert(of@[q] <= of@[q + 1]);
                assert(of@[q + 1] <= of@[npc as int]);
            }
        }
        // pass 2: the codes into their sections
        k = 0;
        while k < m
            invariant
                pkeys_wf(pk@, npk@),
                bkeys_wf(ks@, nr as int),
                keys_agree(pk@, ks@),
                ks@ == (*bk)@,
                ch == rc_chunk(ks@, lo as int, hi as int),
                lo <= hi <= nr,
                m == hi - lo,
                np < MAX_PARTS,
                npc == np + 1,
                k <= m,
                o@.len() == m,
                of@.len() == npc + 1,
                cu@.len() == npc,
                forall|a: int, b: int| 0 <= a <= b <= npc ==> #[trigger] of@[a] <= #[trigger] of@[b],
                of@[npc as int] <= m,
                forall|q: int| 0 <= q <= np ==> of@[q] <= #[trigger] cu@[q] <= of@[q + 1] <= o@.len(),
                forall|q: int| 0 <= q <= np ==> o@.subrange(of@[q] as int, #[trigger] cu@[q] as int) == filt(ch.take(k as int), np, q as u64),
            decreases m - k,
        {
            let c = bcode_exec(ks, lo + k, pk, npk, Ghost(nr as int));
            proof {
                assert(ch[k as int] == c);
                assert(ch.take(k + 1) =~= ch.take(k as int).push(c));
            }
            if c != NO_CODE {
                let q = hmix_exec(c) & np;
                proof {
                    lemma_and_le(hmix(c), np);
                }
                let at = cu[q as usize];
                let e = of[q as usize + 1];
                if at >= e {
                    return (o, of, cu, false);
                }
                let ghost o0 = o@;
                let ghost c0 = cu@;
                put(&mut o, at, c);
                put(&mut cu, q as usize, at + 1);
                proof {
                    assert forall|r: int| 0 <= r <= np implies of@[r] <= #[trigger] cu@[r] <= of@[r + 1] <= o@.len() by {
                        if r != q as int {
                            assert(cu@[r] == c0[r]);
                        }
                    }
                    assert forall|r: int| 0 <= r <= np implies o@.subrange(of@[r] as int, #[trigger] cu@[r] as int)
                        == filt(ch.take(k + 1), np, r as u64) by {
                        lemma_filt_push(ch.take(k as int), c, np, r as u64);
                        assert(c0[r] == cu@[r] || r == q as int);
                        if r == q as int {
                            assert(pin(c, np, r as u64));
                            assert(o@.subrange(of@[r] as int, cu@[r] as int) =~= o0.subrange(of@[r] as int, c0[r] as int).push(c));
                        } else {
                            assert(!pin(c, np, r as u64));
                            assert(cu@[r] == c0[r]);
                            if r < q as int {
                                assert(c0[r] <= of@[r + 1]);
                                assert(of@[r + 1] <= of@[q as int]);
                            } else {
                                assert(of@[q as int + 1] <= of@[r]);
                            }
                            assert(o@.subrange(of@[r] as int, cu@[r] as int) =~= o0.subrange(of@[r] as int, c0[r] as int));
                            assert(filt(ch.take(k + 1), np, r as u64) =~= filt(ch.take(k as int), np, r as u64));
                        }
                    }
                }
            } else {
                proof {
                    assert forall|r: int| 0 <= r <= np implies o@.subrange(of@[r] as int, #[trigger] cu@[r] as int)
                        == filt(ch.take(k + 1), np, r as u64) by {
                        lemma_filt_push(ch.take(k as int), c, np, r as u64);
                        assert(filt(ch.take(k + 1), np, r as u64) =~= filt(ch.take(k as int), np, r as u64));
                    }
                }
            }
            k = k + 1;
        }
        proof {
            assert(ch.take(m as int) =~= ch);
        }
        (o, of, cu, true)
    }
}

// ------------------------------------------------------------------------------------------- build, phase 2: tables

pub open spec fn sec_q(outs: Seq<Vec<u64>>, offs: Seq<Vec<usize>>, curs: Seq<Vec<usize>>, cvs: Seq<Seq<u64>>, np: u64, q: int) -> bool {
    secs_ok(outs[q]@, offs[q]@, curs[q]@, cvs[q], np)
}

pub open spec fn allsecs_ok(outs: Seq<Vec<u64>>, offs: Seq<Vec<usize>>, curs: Seq<Vec<usize>>, cvs: Seq<Seq<u64>>, np: u64) -> bool {
    &&& outs.len() == cvs.len()
    &&& offs.len() == cvs.len()
    &&& curs.len() == cvs.len()
    &&& forall|q: int| 0 <= q < cvs.len() ==> #[trigger] sec_q(outs, offs, curs, cvs, np, q)
}

/// The local-bucket slots of codes `s .. e` read (folded into the result: the loads are issued together).
pub fn touch_ins(sl: &Vec<u64>, o: &Vec<u64>, s: usize, e: usize, span: u64) -> (acc: u64)
    requires
        s <= e <= o@.len(),
        0 < span <= sl@.len(),
    no_unwind
{
    let mut acc: u64 = 0;
    let mut t: usize = s;
    while t < e
        invariant
            s <= t <= e,
            e <= o@.len(),
            0 < span <= sl@.len(),
        decreases e - t,
    {
        let h = hmix_exec(o[t]);
        let j = (h >> 8u64) & (span - 1);
        proof {
            lemma_and_le(h >> 8u64, (span - 1) as u64);
        }
        acc = acc ^ sl[j as usize];
        t = t + 1;
    }
    acc
}

/// One table task: inserts partition `p`'s sections of every chunk into its zeroed slots.
pub struct OTask {
    pub outs: Arc<Vec<Vec<u64>>>,
    pub offs: Arc<Vec<Vec<usize>>>,
    pub curs: Arc<Vec<Vec<usize>>>,
    pub cvs: Ghost<Seq<Seq<u64>>>,
    pub np: u64,
    pub p: u64,
    pub slots: Vec<u64>,
    pub span: u64,
}

impl WorkerTask for OTask {
    type Output = (OPart, bool, u64);

    open spec fn pre(&self) -> bool {
        &&& allsecs_ok((*self.outs)@, (*self.offs)@, (*self.curs)@, self.cvs@, self.np)
        &&& self.np < MAX_PARTS
        &&& self.p <= self.np
        &&& 0 < self.span <= self.slots@.len()
        &&& forall|i: int| 0 <= i < self.slots@.len() ==> #[trigger] self.slots@[i] == 0
    }

    open spec fn post(&self, out: (OPart, bool, u64)) -> bool {
        out.1 ==> opart_ok(out.0, flat(self.cvs@), self.np, self.p)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p, if self.p < u64::MAX { self.p + 1 } else { self.p })
    }

    #[verifier::spinoff_prover]
    fn run(self) -> (out: (OPart, bool, u64)) {
        let OTask { outs, offs, curs, cvs, np, p, slots, span } = self;
        let mut sl = slots;
        let mut acc: u64 = 0;
        // write the zeroed slots once in order: each fresh page faults in once, written
        let nsl = sl.len();
        let mut z: usize = 0;
        while z < nsl
            invariant
                nsl == sl@.len(),
                z <= nsl,
                forall|i: int| 0 <= i < nsl ==> #[trigger] sl@[i] == 0,
            decreases nsl - z,
        {
            put(&mut sl, z, 0);
            z = z + 1;
        }
        let os: &Vec<Vec<u64>> = &*outs;
        let fs: &Vec<Vec<usize>> = &*offs;
        let cs: &Vec<Vec<usize>> = &*curs;
        let ghost cv = cvs@;
        let nq = os.len();
        let pu = p as usize;
        let ghost mut got: Seq<u64> = Seq::empty();
        proof {
            assert(cv.take(0) =~= Seq::<Seq<u64>>::empty());
            assert(flat(cv.take(0)) =~= Seq::<u64>::empty());
            assert(filt(Seq::<u64>::empty(), np, p) =~= Seq::<u64>::empty());
            assert forall|k: int| 0 <= k < sl@.len() implies #[trigger] slot_in(sl@, got, k) by {
                assert(sl@[k] == 0);
            }
            assert forall|x: u64| #[trigger] has_in(got, x) implies placed(sl@, x, lbk(x, np, span) as int) by {}
        }
        let mut q: usize = 0;
        while q < nq
            invariant
                allsecs_ok(os@, fs@, cs@, cv, np),
                np < MAX_PARTS,
                p <= np,
                pu == p,
                nq == cv.len(),
                q <= nq,
                0 < span <= sl@.len(),
                got == filt(flat(cv.take(q as int)), np, p),
                otab_ok(sl@, got, np, span),
            decreases nq - q,
        {
            proof {
                assert(sec_q(os@, fs@, cs@, cv, np, q as int));
            }
            let o = &os[q];
            let a = fs[q][pu];
            let e = cs[q][pu];
            proof {
                assert(o@ == os@[q as int]@);
                assert(a <= e <= o@.len());
                assert(o@.subrange(a as int, e as int) == filt(cv[q as int], np, p));
                assert(o@.subrange(a as int, a as int) =~= Seq::<u64>::empty());
                assert(got + Seq::<u64>::empty() =~= got);
            }
            let ghost base = got;
            let mut k: usize = a;
            let mut nxt: usize = a;
            while k < e
                invariant
                    a <= k <= e,
                    e <= o@.len(),
                    0 < span <= sl@.len(),
                    np < MAX_PARTS,
                    p <= np,
                    o@.subrange(a as int, e as int) == filt(cv[q as int], np, p),
                    got == base + o@.subrange(a as int, k as int),
                    otab_ok(sl@, got, np, span),
                decreases e - k,
            {
                if k == nxt {
                    let e2 = if e - k > PB { k + PB } else { e };
                    acc = acc ^ touch_ins(&sl, o, k, e2, span);
                    nxt = e2;
                }
                let x = o[k];
                proof {
                    assert(o@.subrange(a as int, e as int)[k - a] == x);
                    assert(has_in(filt(cv[q as int], np, p), x));
                    lemma_filt_pin(cv[q as int], np, p, x);
                }
                let ok = oins(&mut sl, x, np, span, Ghost(got));
                if !ok {
                    return (OPart { slots: sl, span }, false, acc);
                }
                proof {
                    assert(o@.subrange(a as int, k + 1) =~= o@.subrange(a as int, k as int).push(x));
                    assert(base + o@.subrange(a as int, k + 1) =~= (base + o@.subrange(a as int, k as int)).push(x));
                    got = got.push(x);
                }
                k = k + 1;
            }
            proof {
                lemma_flat_take(cv, q as int);
                lemma_filt_add(flat(cv.take(q as int)), cv[q as int], np, p);
            }
            q = q + 1;
        }
        proof {
            assert(cv.take(nq as int) =~= cv);
        }
        (OPart { slots: sl, span }, true, acc)
    }
}

/// The open-addressing partitioned set of the codes of every build row, built on up to `workers` tasks per phase
/// (`None`: a worker failed or a probe run reached the end of its slots). Returns the partitions and the mask.
pub fn build_oset(bk: &Arc<Vec<BKey>>, nr: usize, Ghost(pk): Ghost<Seq<PKey>>, Ghost(npk): Ghost<int>, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<(Vec<OPart>, u64)>)
    requires
        pkeys_wf(pk, npk),
        bkeys_wf((**bk)@, nr as int),
        keys_agree(pk, (**bk)@),
        nr < NULL_ID,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(pr) ==> oset_ok(pr.0@, Seq::new(nr as nat, |j: int| bcode((**bk)@, j)), pr.1),
{
    let ghost bks = (**bk)@;
    let ghost all = Seq::new(nr as nat, |j: int| bcode(bks, j));
    let mut nt: usize = 1;
    if workers > 1 && nr >= 2 * PROBE_MIN_ROWS {
        nt = nr / PROBE_MIN_ROWS;
        if nt > workers {
            nt = workers;
        }
    }
    // partitions: the largest power of two up to the task count
    let mut npc: usize = 1;
    while npc * 2 <= nt
        invariant 1 <= npc <= nt, nt <= MAX_WORKERS,
        decreases nt - npc,
    {
        npc = npc * 2;
    }
    let np = (npc - 1) as u64;
    let size = nr / nt;
    proof {
        assert(size * nt <= nr) by (nonlinear_arith) requires size == nr / nt, nt >= 1;
    }
    let ghost cvs = Seq::new(nt as nat, |q: int| rc_chunk(bks, chunk_lo(q, size as int, nt as int, nr as int),
        chunk_lo(q + 1, size as int, nt as int, nr as int)));
    proof {
        assert forall|x: int| 0 <= x < nt implies #[trigger] cvs[x] == rc_chunk(bks, chunk_lo(x, size as int, nt as int, nr as int),
            chunk_lo(x + 1, size as int, nt as int, nr as int)) by {}
    }
    // phase 1: sections per chunk
    let mut tasks: Vec<ScTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            1 <= npc <= nt,
            np == (npc - 1) as u64,
            size * nt <= nr,
            pkeys_wf(pk, npk),
            bkeys_wf(bks, nr as int),
            keys_agree(pk, bks),
            bks == (**bk)@,
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& (*tasks@[q].bk)@ == bks
                &&& tasks@[q].np == np
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, nr as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, nr as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, nr as int);
            assert(i * size <= nr) by (nonlinear_arith) requires i < nt, size * nt <= nr, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= nr) by (nonlinear_arith) requires i + 1 < nt, size * nt <= nr, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { nr } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, nr as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, nr as int));
        }
        let task = ScTask {
            bk: bk.clone(),
            pk: Ghost(pk),
            npk: Ghost(npk),
            nr,
            np,
            lo,
            hi,
            out: oz_u64(hi - lo),
            off: vec![0usize; npc + 1],
            cur: vec![0usize; npc],
        };
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs: Vec<(Vec<u64>, Vec<usize>, Vec<usize>, bool)> = if nt == 1 {
        let mut tk = tasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<(Vec<u64>, Vec<usize>, Vec<usize>, bool)> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let mut cbuf: Vec<Vec<u64>> = Vec::new();
    let mut coff: Vec<Vec<usize>> = Vec::new();
    let mut ccur: Vec<Vec<usize>> = Vec::new();
    let mut cnt: Vec<u64> = vec![0u64; npc];
    let mut outs = outs;
    let ghost os = outs@;
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            np == (npc - 1) as u64,
            1 <= npc <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= nr,
            nr < NULL_ID,
            os.len() == nt,
            outs@.len() == nt - q,
            ts.len() == nt,
            cvs.len() == nt,
            forall|x: int| 0 <= x < nt ==> #[trigger] cvs[x] == rc_chunk(bks, chunk_lo(x, size as int, nt as int, nr as int),
                chunk_lo(x + 1, size as int, nt as int, nr as int)),
            forall|x: int| 0 <= x < nt - q ==> #[trigger] outs@[x] == os[q + x],
            forall|j: int| 0 <= j < nt ==> {
                &&& (#[trigger] ts[j]).post(os[j])
                &&& (*ts[j].bk)@ == bks
                &&& ts[j].np == np
                &&& ts[j].lo == chunk_lo(j, size as int, nt as int, nr as int)
                &&& ts[j].hi == chunk_lo(j + 1, size as int, nt as int, nr as int)
            },
            cbuf@.len() == q,
            coff@.len() == q,
            ccur@.len() == q,
            forall|x: int| 0 <= x < q ==> #[trigger] sec_q(cbuf@, coff@, ccur@, cvs, np, x),
            cnt@.len() == npc,
            forall|x: int| 0 <= x < npc ==> #[trigger] cnt@[x] <= nr,
        decreases nt - q,
    {
        let o = outs.remove(0);
        proof {
            assert(o == os[q as int]);
            assert(ts[q as int].post(os[q as int]));
        }
        let (b, f, c, ok) = o;
        if !ok {
            return None;
        }
        proof {
            assert(cvs[q as int] == rc_chunk(bks, chunk_lo(q as int, size as int, nt as int, nr as int),
                chunk_lo(q + 1, size as int, nt as int, nr as int)));
            assert(secs_ok(b@, f@, c@, cvs[q as int], np));
        }
        let mut p: usize = 0;
        while p < npc
            invariant
                p <= npc,
                np == (npc - 1) as u64,
                cnt@.len() == npc,
                secs_ok(b@, f@, c@, cvs[q as int], np),
                nr < NULL_ID,
                forall|x: int| 0 <= x < npc ==> #[trigger] cnt@[x] <= nr,
            decreases npc - p,
        {
            proof {
                assert(f@[p as int] <= c@[p as int]);
            }
            let d = (c[p] - f[p]) as u64;
            let v = cnt[p] + if d <= nr as u64 { d } else { nr as u64 };
            put(&mut cnt, p, if v <= nr as u64 { v } else { nr as u64 });
            p = p + 1;
        }
        let ghost b0 = cbuf@;
        let ghost f0 = coff@;
        let ghost c0 = ccur@;
        cbuf.push(b);
        coff.push(f);
        ccur.push(c);
        proof {
            assert forall|x: int| 0 <= x < q + 1 implies #[trigger] sec_q(cbuf@, coff@, ccur@, cvs, np, x) by {
                if x < q {
                    assert(sec_q(b0, f0, c0, cvs, np, x));
                    assert(cbuf@[x] == b0[x] && coff@[x] == f0[x] && ccur@[x] == c0[x]);
                }
            }
        }
        q = q + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < nt implies #[trigger] cvs[x] == rc_chunk(bks, chunk_lo(x, size as int, nt as int, nr as int),
            chunk_lo(x + 1, size as int, nt as int, nr as int)) by {}
        lemma_flat_chunks(bks, cvs, size as int, nt as int, nr as int, nt as int);
        assert(cvs.take(nt as int) =~= cvs);
        assert(chunk_lo(nt as int, size as int, nt as int, nr as int) == nr);
        assert(flat(cvs) =~= all);
    }
    // phase 2: one task per partition
    let oa = Arc::new(cbuf);
    let fa = Arc::new(coff);
    let ca = Arc::new(ccur);
    let mut ptasks: Vec<OTask> = Vec::new();
    let mut p: usize = 0;
    while p < npc
        invariant
            p <= npc,
            np == (npc - 1) as u64,
            1 <= npc <= nt,
            1 <= nt <= MAX_WORKERS,
            nr < NULL_ID,
            cnt@.len() == npc,
            forall|x: int| 0 <= x < npc ==> #[trigger] cnt@[x] <= nr,
            allsecs_ok((*oa)@, (*fa)@, (*ca)@, cvs, np),
            flat(cvs) == all,
            ptasks@.len() == p,
            forall|x: int| 0 <= x < p ==> {
                &&& (#[trigger] ptasks@[x]).pre()
                &&& ptasks@[x].cvs@ == cvs
                &&& ptasks@[x].np == np
                &&& ptasks@[x].p == x as u64
            },
        decreases npc - p,
    {
        let c = cnt[p];
        // local buckets: a power of two at least 1.5 times the partition's code count
        let want: u64 = c + c / 2;
        let mut span: usize = 1;
        while (span as u64) <= want && span < 0x4000_0000
            invariant 1 <= span <= 0x8000_0000,
            decreases 0x8000_0000 - span,
        {
            span = span * 2;
        }
        let slots = oz_u64(span + OPAD);
        let task = OTask {
            outs: oa.clone(),
            offs: fa.clone(),
            curs: ca.clone(),
            cvs: Ghost(cvs),
            np,
            p: p as u64,
            slots,
            span: span as u64,
        };
        proof {
            assert(task.pre());
        }
        ptasks.push(task);
        p = p + 1;
    }
    let ghost pts = ptasks@;
    let pouts: Vec<(OPart, bool, u64)> = if npc == 1 {
        let mut tk = ptasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<(OPart, bool, u64)> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, ptasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let mut parts: Vec<OPart> = Vec::new();
    let mut pouts = pouts;
    let ghost pos_ = pouts@;
    let mut x: usize = 0;
    while x < npc
        invariant
            x <= npc,
            np == (npc - 1) as u64,
            1 <= npc <= MAX_WORKERS,
            pos_.len() == npc,
            pouts@.len() == npc - x,
            pts.len() == npc,
            forall|y: int| 0 <= y < npc - x ==> #[trigger] pouts@[y] == pos_[x + y],
            forall|y: int| 0 <= y < npc ==> {
                &&& (#[trigger] pts[y]).post(pos_[y])
                &&& pts[y].cvs@ == cvs
                &&& pts[y].np == np
                &&& pts[y].p == y as u64
            },
            flat(cvs) == all,
            parts@.len() == x,
            forall|y: int| 0 <= y < x ==> opart_ok(#[trigger] parts@[y], all, np, y as u64),
        decreases npc - x,
    {
        let o = pouts.remove(0);
        proof {
            assert(o == pos_[x as int]);
            assert(pts[x as int].post(pos_[x as int]));
        }
        let (ps, ok, _acc) = o;
        if !ok {
            return None;
        }
        let ghost p0 = parts@;
        parts.push(ps);
        proof {
            assert forall|y: int| 0 <= y < x + 1 implies opart_ok(#[trigger] parts@[y], all, np, y as u64) by {
                if y < x { assert(parts@[y] == p0[y]); }
            }
        }
        x = x + 1;
    }
    Some((parts, np))
}

// ------------------------------------------------------------------------------------------- probe

/// What the anti probe reads: probing keys over `np` rows, left ids of those rows (or `NULL_ID`), the partitioned
/// set of the build codes `rc`.
pub open spec fn aprobe_o(ks: Seq<PKey>, np: int, lids: Seq<u32>, parts: Seq<OPart>, npart: u64, rc: Seq<u64>) -> bool {
    &&& pkeys_wf(ks, np)
    &&& np < NULL_ID
    &&& forall|i: int| 0 <= i < lids.len() ==> #[trigger] lids[i] == NULL_ID || (lids[i] as int) < np
    &&& oset_ok(parts, rc, npart)
}

/// Rows per probe block: their codes first, then their first slots read together, then the lookups.
pub const PB: usize = 16;

/// The codes of left rows `s .. e` into `sc`, then their first slots read (folded into the result, so the loads
/// are issued together and the lookups after them hit the cache).
pub fn stage_codes(ks: &Vec<PKey>, lids: &Vec<u32>, parts: &Vec<OPart>, npart: u64, Ghost(rc): Ghost<Seq<u64>>,
    Ghost(np): Ghost<int>, s: usize, e: usize, sc: &mut Vec<u64>) -> (acc: u64)
    requires
        aprobe_o(ks@, np, lids@, parts@, npart, rc),
        s <= e <= lids@.len(),
        e - s <= old(sc)@.len(),
    ensures
        final(sc)@.len() == old(sc)@.len(),
        forall|t: int| 0 <= t < e - s ==> #[trigger] final(sc)@[t] == pcode(ks@, lids@[s + t]),
    no_unwind
{
    let m = e - s;
    let mut t: usize = 0;
    while t < m
        invariant
            aprobe_o(ks@, np, lids@, parts@, npart, rc),
            s <= e <= lids@.len(),
            m == e - s,
            m <= sc@.len(),
            sc@.len() == old(sc)@.len(),
            t <= m,
            forall|x: int| 0 <= x < t ==> #[trigger] sc@[x] == pcode(ks@, lids@[s + x]),
        decreases m - t,
    {
        let id = lids[s + t];
        let b = pcode_exec(ks, id, Ghost(np));
        put(sc, t, b);
        t = t + 1;
    }
    let mut acc: u64 = 0;
    t = 0;
    while t < m
        invariant
            aprobe_o(ks@, np, lids@, parts@, npart, rc),
            m <= sc@.len(),
            t <= m,
        decreases m - t,
    {
        let b = sc[t];
        if b != NO_CODE {
            let h = hmix_exec(b);
            let p = h & npart;
            proof {
                lemma_and_le(h, npart);
            }
            let ps = &parts[p as usize];
            proof {
                assert(opart_ok(parts@[p as int], rc, npart, p));
            }
            let j = (h >> 8u64) & (ps.span - 1);
            proof {
                lemma_and_le(h >> 8u64, (ps.span - 1) as u64);
            }
            acc = acc ^ ps.slots[j as usize];
        }
        t = t + 1;
    }
    acc
}

/// The left ids of the unmatched probing rows of `lo .. hi` into `buf` (its first `r.0` slots), in blocks of `PB`
/// rows (`sc`: the block's codes).
pub fn anti_range_o(ks: &Vec<PKey>, lids: &Vec<u32>, parts: &Vec<OPart>, npart: u64, Ghost(rc): Ghost<Seq<u64>>,
    Ghost(np): Ghost<int>, lo: usize, hi: usize, buf: &mut Vec<u32>, sc: &mut Vec<u64>) -> (r: (usize, u64))
    requires
        aprobe_o(ks@, np, lids@, parts@, npart, rc),
        lo <= hi <= lids@.len(),
        hi - lo <= old(buf)@.len(),
        old(sc)@.len() == PB,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        r.0 <= final(buf)@.len(),
        final(buf)@.subrange(0, r.0 as int) == emit_ids(lids@, anti_idx(lcs(ks@, lids@), rc, lo as int, hi as int)),
    no_unwind
{
    let ghost lc = lcs(ks@, lids@);
    let ghost blen = buf@.len();
    let mut acc: u64 = 0;
    let mut k: usize = 0;
    let mut i: usize = lo;
    proof {
        assert(buf@.subrange(0, 0) =~= emit_ids(lids@, anti_idx(lc, rc, lo as int, lo as int)));
    }
    while i < hi
        invariant
            aprobe_o(ks@, np, lids@, parts@, npart, rc),
            lc == lcs(ks@, lids@),
            lo <= i <= hi,
            hi <= lids@.len(),
            hi - lo <= blen,
            buf@.len() == blen,
            sc@.len() == PB,
            k <= i - lo,
            buf@.subrange(0, k as int) == emit_ids(lids@, anti_idx(lc, rc, lo as int, i as int)),
        decreases hi - i,
    {
        let bs = i;
        let e = if hi - i > PB { i + PB } else { hi };
        let a = stage_codes(ks, lids, parts, npart, Ghost(rc), Ghost(np), bs, e, sc);
        acc = acc ^ a;
        while i < e
            invariant
                aprobe_o(ks@, np, lids@, parts@, npart, rc),
                lc == lcs(ks@, lids@),
                lo <= bs <= i <= e,
                e <= hi,
                e - bs <= PB,
                hi <= lids@.len(),
                hi - lo <= blen,
                buf@.len() == blen,
                sc@.len() == PB,
                forall|t: int| 0 <= t < e - bs ==> #[trigger] sc@[t] == pcode(ks@, lids@[bs + t]),
                k <= i - lo,
                buf@.subrange(0, k as int) == emit_ids(lids@, anti_idx(lc, rc, lo as int, i as int)),
            decreases e - i,
        {
            let id = lids[i];
            let b = sc[i - bs];
            proof {
                assert(sc@[i - bs] == pcode(ks@, lids@[bs + (i - bs)]));
                assert(lc[i as int] == b);
            }
            let miss = if b == NO_CODE { true } else { !has_code_o(b, parts, npart, Ghost(rc)) };
            proof {
                if b != NO_CODE && !miss {
                    let j = choose|j: int| 0 <= j < rc.len() && #[trigger] rc[j] == b;
                    assert(rc[j] == lc[i as int]);
                }
                assert(miss == unm(lc, rc, i as int));
            }
            if miss {
                let ghost a0 = anti_idx(lc, rc, lo as int, i as int);
                proof {
                    lemma_put_prefix(buf@, k as int, id);
                    assert(anti_idx(lc, rc, lo as int, i + 1) == a0 + seq![i as int]);
                    assert(emit_ids(lids@, a0 + seq![i as int]) =~= emit_ids(lids@, a0).push(id));
                }
                put(buf, k, id);
                k = k + 1;
            } else {
                proof {
                    assert(anti_idx(lc, rc, lo as int, i + 1) =~= anti_idx(lc, rc, lo as int, i as int));
                }
            }
            i = i + 1;
        }
    }
    (k, acc)
}

/// One anti probe task: the unmatched rows of `lo .. hi` into its buffer (output `(buf, k)`: the first `k` slots).
pub struct AntiOTask {
    pub ks: Arc<Vec<PKey>>,
    pub lids: Arc<Vec<u32>>,
    pub parts: Arc<Vec<OPart>>,
    pub npart: u64,
    pub rc: Ghost<Seq<u64>>,
    pub np: Ghost<int>,
    pub lo: usize,
    pub hi: usize,
    pub buf: Vec<u32>,
    pub sc: Vec<u64>,
}

impl WorkerTask for AntiOTask {
    type Output = (Vec<u32>, usize, u64);

    open spec fn pre(&self) -> bool {
        &&& aprobe_o((*self.ks)@, self.np@, (*self.lids)@, (*self.parts)@, self.npart, self.rc@)
        &&& self.lo <= self.hi <= (*self.lids)@.len()
        &&& self.hi - self.lo <= self.buf@.len()
        &&& self.sc@.len() == PB
    }

    open spec fn post(&self, out: (Vec<u32>, usize, u64)) -> bool {
        &&& out.1 <= out.0@.len()
        &&& out.0@.subrange(0, out.1 as int) == emit_ids((*self.lids)@,
                anti_idx(lcs((*self.ks)@, (*self.lids)@), self.rc@, self.lo as int, self.hi as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<u32>, usize, u64)) {
        let AntiOTask { ks, lids, parts, npart, rc, np, lo, hi, buf, sc } = self;
        let mut b = buf;
        let mut c = sc;
        let (k, acc) = anti_range_o(&*ks, &*lids, &*parts, npart, rc, np, lo, hi, &mut b, &mut c);
        (b, k, acc)
    }
}

/// The left ids of every unmatched probing row, in left order, probed in contiguous chunks on up to `workers` tasks
/// (`None`: a worker failed).
pub fn anti_probe_o(ks: &Arc<Vec<PKey>>, lids: &Arc<Vec<u32>>, parts: &Arc<Vec<OPart>>, npart: u64, Ghost(rc): Ghost<Seq<u64>>,
    Ghost(np): Ghost<int>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<u32>>)
    requires
        aprobe_o((**ks)@, np, (**lids)@, (**parts)@, npart, rc),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(v) ==> v@ == emit_ids((**lids)@, anti_idx(lcs((**ks)@, (**lids)@), rc, 0, (**lids)@.len() as int)),
{
    let ghost lc = lcs((**ks)@, (**lids)@);
    let ghost rcs = rc;
    let ghost li = (**lids)@;
    let nl = (**lids).len();
    let mut nt: usize = 1;
    if workers > 1 && nl >= 2 * PROBE_MIN_ROWS {
        nt = nl / PROBE_MIN_ROWS;
        if nt > workers {
            nt = workers;
        }
    }
    let size = nl / nt;
    proof {
        assert(size * nt <= nl) by (nonlinear_arith) requires size == nl / nt, nt >= 1;
    }
    let mut tasks: Vec<AntiOTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= nl,
            nl == li.len(),
            li == (**lids)@,
            lc == lcs((**ks)@, li),
            rcs == rc,
            aprobe_o((**ks)@, np, li, (**parts)@, npart, rcs),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& (*tasks@[q].ks)@ == (**ks)@
                &&& (*tasks@[q].lids)@ == li
                &&& tasks@[q].rc@ == rcs
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, nl as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, nl as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, nl as int);
            assert(i * size <= nl) by (nonlinear_arith) requires i < nt, size * nt <= nl, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= nl) by (nonlinear_arith) requires i + 1 < nt, size * nt <= nl, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { nl } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, nl as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, nl as int));
        }
        let task = AntiOTask {
            ks: ks.clone(),
            lids: lids.clone(),
            parts: parts.clone(),
            npart,
            rc: Ghost(rc),
            np: Ghost(np),
            lo,
            hi,
            buf: zv_u32(hi - lo),
            sc: vec![0u64; PB],
        };
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs: Vec<(Vec<u32>, usize, u64)> = if nt == 1 {
        let mut tk = tasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<(Vec<u32>, usize, u64)> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let mut total: usize = 0;
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            outs@.len() == nt,
            total <= nl,
            ts.len() == nt,
            size * nt <= nl,
            nl == li.len(),
            forall|j: int| 0 <= j < nt ==> {
                &&& (#[trigger] ts[j]).post(outs@[j])
                &&& (*ts[j].lids)@ == li
                &&& ts[j].lo == chunk_lo(j, size as int, nt as int, nl as int)
                &&& ts[j].hi == chunk_lo(j + 1, size as int, nt as int, nl as int)
                &&& ts[j].pre()
            },
        decreases nt - q,
    {
        proof {
            lemma_cbnd(q as int, size as int, nt as int, nl as int);
            let a = chunk_lo(q as int, size as int, nt as int, nl as int);
            let b = chunk_lo(q + 1, size as int, nt as int, nl as int);
            lemma_anti_range(lc, rcs, a, b);
            assert(ts[q as int].post(outs@[q as int]));
        }
        let k = outs[q].1;
        if k > nl - total {
            return None;
        }
        total = total + k;
        q = q + 1;
    }
    let mut res: Vec<u32> = Vec::with_capacity(total);
    proof {
        assert(0 * size == 0) by (nonlinear_arith);
        assert(chunk_lo(0, size as int, nt as int, nl as int) == 0);
        assert(res@ =~= emit_ids(li, anti_idx(lc, rcs, 0, 0)));
    }
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            size * nt <= nl,
            nl == li.len(),
            outs@.len() == nt,
            ts.len() == nt,
            lc == lcs((**ks)@, li),
            rcs == rc,
            forall|j: int| 0 <= j < nt ==> {
                &&& (#[trigger] ts[j]).post(outs@[j])
                &&& (*ts[j].ks)@ == (**ks)@
                &&& (*ts[j].lids)@ == li
                &&& ts[j].rc@ == rcs
                &&& ts[j].lo == chunk_lo(j, size as int, nt as int, nl as int)
                &&& ts[j].hi == chunk_lo(j + 1, size as int, nt as int, nl as int)
            },
            0 <= chunk_lo(q as int, size as int, nt as int, nl as int) <= nl,
            res@ == emit_ids(li, anti_idx(lc, rcs, 0, chunk_lo(q as int, size as int, nt as int, nl as int))),
        decreases nt - q,
    {
        let o = &outs[q];
        proof {
            assert(ts[q as int].post(outs@[q as int]));
            lemma_cbnd(q as int, size as int, nt as int, nl as int);
            let a = chunk_lo(q as int, size as int, nt as int, nl as int);
            let b = chunk_lo(q + 1, size as int, nt as int, nl as int);
            lemma_anti_split(lc, rcs, 0, a, b);
            lemma_emit_ids_add(li, anti_idx(lc, rcs, 0, a), anti_idx(lc, rcs, a, b));
        }
        extend_prefix(&mut res, &o.0, o.1);
        q = q + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, nl as int) == nl);
    }
    Some(res)
}

} // verus!
