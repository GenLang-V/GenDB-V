//! Worker task of the general `LIKE` path: the part rows of one range with `p_size = target` whose type matches
//! the pattern's token codes over character ids (`like_chars`): their keys, in a buffer with one slot per row of
//! the range (allocated by the task, so the output never overflows). An ASCII type is matched on its bytes (its
//! own ids); any other type is first translated into the ids of its characters in a scratch buffer of the task.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::chars::{chars, is_cont, lemma_chars_nonempty};
use crate::spec::fns::like::like_std;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::scan_part::{text_row, text_col_wf};
use crate::agent::common::slot_buffer::SlotBuffer;
use crate::agent::common::like_suffix::ascii;
use crate::agent::common::like_dp::{dp_match, toks_of, achars, CODE_ANY, BitPat};
use crate::agent::common::like_greedy::{greedy_match, lemma_seg, lemma_tail, acc_at};
use crate::agent::common::swar::{ascii8, ascii32};
use crate::agent::common::like_chars::{ids_of, cid, translate, lemma_ids_ascii, lemma_cid_inj, MAX_ALPHA};
use crate::exec::chars::view_chars;
use crate::agent::scan_general::{nlit, lemma_std_len, lemma_chars_len};
use crate::agent::topk::text_slice;
use crate::agent::pipeline::bytes_eq;

verus! {

/// The inputs of one task.
pub struct LikeScan {
    pub sizes: &'static [i64],
    pub keys: &'static [i64],
    pub toff: &'static [i64],
    pub tbytes: &'static [u8],
    pub tlen: usize,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub target: i64,
    pub codes: Arc<Vec<u16>>,
    pub m: usize,
    /// The tokens that take a character (all but `%`).
    pub nl: usize,
    pub bp: Arc<BitPat>,
    pub use_bp: bool,
    pub alpha: Arc<Vec<Vec<u8>>>,
}

/// The step budget of the greedy matcher on a text of `n` bytes: with the linear bit-parallel matcher as the
/// fallback, a few steps per byte (a text that makes the segment searches slower goes to the fallback); without it,
/// no bound (the DP fallback is slower than any greedy search).
fn greedy_budget(n: usize, use_bp: bool) -> usize {
    if !use_bp || n >= 0x1000_0000 { usize::MAX } else { 4 * n + 64 }
}

impl LikeScan {
    pub open spec fn wf(&self) -> bool {
        &&& self.sizes@.len() == self.n
        &&& self.keys@.len() == self.n
        &&& text_col_wf(self.toff@, self.tbytes@, self.n as int)
        &&& self.tlen == self.tbytes@.len()
        &&& self.lo <= self.hi <= self.n
        &&& self.codes@.len() == self.m
        &&& forall|j: int| 0 <= j < self.m ==> #[trigger] self.codes@[j] <= CODE_ANY
        &&& self.use_bp ==> self.bp.wf(self.codes@)
        &&& self.alpha@.len() <= MAX_ALPHA
        &&& self.nl as int == nlit(toks_of(self.codes@), 0)
    }

    /// Row `a` has the requested size and the ids of its type's characters match the tokens.
    pub open spec fn hit(&self, a: int) -> bool {
        self.sizes@[a] == self.target && self.tmatch(a)
    }

    /// The ids of row `a`'s type characters match the tokens (a function of the type's bytes).
    pub open spec fn tmatch(&self, a: int) -> bool {
        like_std(achars(ids_of(view_chars(self.alpha@), chars(text_row(self.toff@, self.tbytes@, a)))), toks_of(self.codes@), 0, 0)
    }

    /// `k` is the key of a hit row of `[lo, end)`.
    pub open spec fn src(&self, k: i64, end: int) -> bool {
        exists|y: int| self.lo <= y < end && #[trigger] self.hit(y) && self.keys@[y] == k
    }

    /// `ks` holds keys of hit rows of `[lo, end)` only, and the key of each such row.
    pub open spec fn lists(&self, ks: Seq<i64>, end: int) -> bool {
        &&& forall|j: int| 0 <= j < ks.len() ==> #[trigger] self.src(ks[j], end)
        &&& forall|y: int| self.lo <= y < end && #[trigger] self.hit(y) ==> exists|j: int| 0 <= j < ks.len() && ks[j] == self.keys@[y]
    }

}

/// Entries of a task's cache of match results by type text.
pub const TCACHE: usize = 4096;

/// A hash of a text's length and five of its bytes, below `TCACHE` (any value is correct: it only picks the cache
/// entry, whose text is compared in full). The loads are independent: no chain. A text of up to 64 bytes gives its
/// first, last two, quarter and middle bytes; a longer one bytes of its first 64 and its last byte, so that a long
/// text costs no cache misses beyond its first and last lines.
pub fn text_key(t: &[u8]) -> (r: usize)
    ensures r < TCACHE,
{
    let n = t.len();
    if n == 0 {
        return 0;
    }
    let len = if n > 0xFFFF { 0xFFFF } else { n };
    let h = if n <= 64 {
        len * 7 + (t[0] as usize) * 131 + (t[n - 1] as usize) * 31 + (t[n - 1 - (n - 1) / 2] as usize) * 17
            + (t[(n - 1) / 4] as usize) * 257 + (t[n - 1 - (n - 1) / 8] as usize) * 1031
    } else {
        len * 7 + (t[0] as usize) * 131 + (t[n - 1] as usize) * 31 + (t[15] as usize) * 17
            + (t[31] as usize) * 257 + (t[63] as usize) * 1031
    };
    h % TCACHE
}

/// One task: a range. It allocates its key buffer (one slot per row of the range) and the matcher's scratch rows.
pub struct LikeTask {
    pub scan: LikeScan,
}

impl WorkerTask for LikeTask {
    type Output = (SlotBuffer<i64>, bool);

    open spec fn pre(&self) -> bool {
        &&& self.scan.wf()
        &&& self.scan.m <= 0xFFFF
    }

    open spec fn post(&self, r: (SlotBuffer<i64>, bool)) -> bool {
        &&& r.0.wf()
        &&& r.1 ==> self.scan.lists(r.0.view(), self.scan.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.scan.lo as u64, self.scan.hi as u64)
    }

    fn run(self) -> (r: (SlotBuffer<i64>, bool)) {
        let LikeTask { scan } = self;
        let out = SlotBuffer::new(scan.hi - scan.lo, 0i64);
        let d = vec![false; scan.m + 1];
        let w = vec![false; scan.m + 1];
        scan.collect_rows(out, d, w)
    }
}

/// A row that is not a hit keeps the list.
proof fn lemma_lists_skip(s: LikeScan, ks: Seq<i64>, a: int)
    requires s.lists(ks, a), s.lo <= a, !s.hit(a),
    ensures s.lists(ks, a + 1),
{
    assert forall|j: int| 0 <= j < ks.len() implies #[trigger] s.src(ks[j], a + 1) by {
        assert(s.src(ks[j], a));
        let y = choose|y: int| s.lo <= y < a && #[trigger] s.hit(y) && s.keys@[y] == ks[j];
    }
}

/// A hit row's key extends the list.
proof fn lemma_lists_push(s: LikeScan, ks: Seq<i64>, a: int)
    requires s.lists(ks, a), s.lo <= a, s.hit(a), 0 <= a < s.keys@.len(),
    ensures s.lists(ks.push(s.keys@[a]), a + 1),
{
    let k2 = ks.push(s.keys@[a]);
    assert forall|j: int| 0 <= j < k2.len() implies #[trigger] s.src(k2[j], a + 1) by {
        if j < ks.len() {
            assert(k2[j] == ks[j]);
            assert(s.src(ks[j], a));
            let y = choose|y: int| s.lo <= y < a && #[trigger] s.hit(y) && s.keys@[y] == ks[j];
        } else {
            assert(s.hit(a) && s.keys@[a] == k2[j]);
        }
    }
    assert forall|y: int| s.lo <= y < a + 1 && #[trigger] s.hit(y) implies exists|j: int| 0 <= j < k2.len() && k2[j] == s.keys@[y] by {
        if y < a {
            let j = choose|j: int| 0 <= j < ks.len() && ks[j] == s.keys@[y];
            assert(k2[j] == ks[j]);
        } else {
            assert(k2[ks.len() as int] == s.keys@[y]);
        }
    }
}

/// The first character of a nonempty text starts with its first byte.
proof fn lemma_chars_first(b: Seq<u8>)
    requires b.len() > 0,
    ensures chars(b).len() > 0, chars(b)[0].len() > 0, chars(b)[0][0] == b[0],
    decreases b.len(),
{
    reveal_with_fuel(chars, 2);
    let d = b.drop_last();
    let cs = chars(d);
    if b.len() > 1 {
        lemma_chars_first(d);
        assert(d[0] == b[0]);
        if is_cont(b.last()) && cs.len() > 0 {
            let r = cs.drop_last().push(cs.last().push(b.last()));
            assert(chars(b) == r);
            if cs.len() == 1 {
                assert(r[0] == cs[0].push(b.last()));
                assert(r[0][0] == cs[0][0]);
            } else {
                assert(r[0] == cs[0]);
            }
        } else {
            assert(chars(b) == cs.push(seq![b.last()]));
            assert(chars(b)[0] == cs[0]);
        }
    } else {
        assert(d.len() == 0);
        assert(cs.len() == 0);
        assert(chars(b) == cs.push(seq![b.last()]));
        assert(chars(b)[0] == seq![b.last()]);
    }
}

/// The last character of a nonempty text is the one-byte character `c` (ASCII) only when the last byte is `c`.
proof fn lemma_chars_last(b: Seq<u8>, c: u8)
    requires b.len() > 0,
    ensures chars(b).len() > 0, c < 0x80u8 && chars(b).last() == seq![c] ==> b.last() == c,
{
    let d = b.drop_last();
    let cs = chars(d);
    lemma_chars_nonempty(d);
    if is_cont(b.last()) && cs.len() > 0 {
        let r = cs.drop_last().push(cs.last().push(b.last()));
        assert(chars(b) == r);
        assert(r.last() == cs.last().push(b.last()));
        assert(cs[cs.len() - 1].len() > 0);
        assert(r.last().len() >= 2);
        assert(seq![c].len() == 1);
    } else {
        assert(chars(b) == cs.push(seq![b.last()]));
        assert(chars(b).last() == seq![b.last()]);
        if chars(b).last() == seq![c] {
            assert(seq![b.last()][0] == b.last());
            assert(seq![c][0] == c);
        }
    }
}

impl LikeScan {
    /// A first (last) token that is an ASCII literal other than the text's first (last) byte: no match.
    proof fn lemma_end_reject(&self, a: int, first: bool)
        requires
            self.wf(), 0 <= a < self.n, self.m > 0,
            text_row(self.toff@, self.tbytes@, a).len() > 0,
            first ==> self.codes@[0] < 128 && text_row(self.toff@, self.tbytes@, a)[0] as u16 != self.codes@[0],
            !first ==> self.codes@[self.m - 1] < 128
                && text_row(self.toff@, self.tbytes@, a).last() as u16 != self.codes@[self.m - 1],
        ensures !self.tmatch(a),
    {
        let txt = text_row(self.toff@, self.tbytes@, a);
        let av = view_chars(self.alpha@);
        let cs = chars(txt);
        let ids = ids_of(av, cs);
        let codes = self.codes@;
        let m = self.m as int;
        assert(av.len() == self.alpha@.len());
        lemma_chars_first(txt);
        lemma_chars_last(txt, 0u8);
        assert(ids.len() == cs.len());
        if self.tmatch(a) {
            if first {
                let c = codes[0] as u8;
                lemma_seg(ids, codes, 0, 0, 1);
                assert(acc_at(ids, codes, 0, 0, 0));
                assert(ids[0] == cid(av, cs[0]));
                assert(cid(av, seq![c]) == c);
                lemma_cid_inj(av, cs[0], seq![c]);
                assert(cs[0][0] == c);
            } else {
                let c = codes[m - 1] as u8;
                lemma_tail(ids, codes, 0, 0, m - 1);
                assert(acc_at(ids, codes, ids.len() - 1, m - 1, 0));
                assert(ids[ids.len() - 1] == cid(av, cs[cs.len() - 1]));
                assert(cid(av, seq![c]) == c);
                lemma_cid_inj(av, cs[cs.len() - 1], seq![c]);
                lemma_chars_last(txt, c);
            }
        }
    }

    /// Whether row `a` (with the requested size) is a hit: its type's ids matched by greedy segment search, or,
    /// when that search exceeds its budget, by the bit-parallel matcher (at most 62 tokens) or the DP matcher. `ids` is the task's scratch buffer for the ids of a non-ASCII type.
    #[inline(never)]
    fn row_matches(&self, a: usize, ids: &mut Vec<u8>, d: &mut Vec<bool>, w: &mut Vec<bool>) -> (r: bool)
        requires
            self.wf(), a < self.n, self.sizes@[a as int] == self.target,
            old(d)@.len() == self.m + 1,
            old(w)@.len() == self.m + 1,
        ensures
            final(d)@.len() == self.m + 1,
            final(w)@.len() == self.m + 1,
            r == self.hit(a as int),
    {
        let codes: &Vec<u16> = &*self.codes;
        let base = self.toff[0];
        let from = (self.toff[a] - base) as usize;
        let to = (self.toff[a + 1] - base) as usize;
        proof {
            assert(self.toff@[0] <= self.toff@[a as int] <= self.toff@[a + 1] <= self.toff@[self.n as int]);
        }
        let ghost txt = text_row(self.toff@, self.tbytes@, a as int);
        let ghost av = view_chars(self.alpha@);
        assert(txt == self.tbytes@.subrange(from as int, to as int));
        // A type of fewer bytes than the pattern's character-taking tokens has fewer characters: no match.
        if to - from < self.nl {
            proof {
                lemma_chars_len(txt);
                let tt = achars(ids_of(av, chars(txt)));
                assert(tt.len() == chars(txt).len());
                if like_std(tt, toks_of(self.codes@), 0, 0) {
                    lemma_std_len(tt, toks_of(self.codes@), 0, 0);
                }
            }
            return false;
        }
        // A first or last token that is an ASCII literal decides from one byte (the first character of a text
        // starts with its first byte, the last one ends with its last byte): anchored patterns reject most rows
        // without reading the whole type.
        if to > from && self.m > 0 {
            let c0 = codes[0];
            let cl = codes[self.m - 1];
            if c0 < 128 && self.tbytes[from] as u16 != c0 {
                proof {
                    assert(txt[0] == self.tbytes@[from as int]);
                    self.lemma_end_reject(a as int, true);
                }
                return false;
            }
            if cl < 128 && self.tbytes[to - 1] as u16 != cl {
                proof {
                    assert(txt.last() == self.tbytes@[to - 1]);
                    self.lemma_end_reject(a as int, false);
                }
                return false;
            }
        }
        // An ASCII type is its own ids.
        let mut q = from;
        while to - q >= 32 && ascii32(self.tbytes, q)
            invariant
                from <= q <= to <= self.tbytes@.len(),
                forall|y: int| from <= y < q ==> #[trigger] self.tbytes@[y] < 0x80u8,
            decreases to - q,
        {
            q = q + 32;
        }
        while to - q >= 8 && ascii8(self.tbytes, q)
            invariant
                from <= q <= to <= self.tbytes@.len(),
                forall|y: int| from <= y < q ==> #[trigger] self.tbytes@[y] < 0x80u8,
            decreases to - q,
        {
            q = q + 8;
        }
        while q < to
            invariant
                from <= q <= to <= self.tbytes@.len(),
                forall|y: int| from <= y < q ==> #[trigger] self.tbytes@[y] < 0x80u8,
            decreases to - q,
        {
            if self.tbytes[q] >= 0x80u8 {
                break;
            }
            q = q + 1;
        }
        if q == to {
            proof {
                assert forall|y: int| 0 <= y < txt.len() implies #[trigger] txt[y] < 0x80u8 by {
                    assert(txt[y] == self.tbytes@[from + y]);
                }
                lemma_ids_ascii(av, txt);
            }
            match greedy_match(self.tbytes, from, to, codes, greedy_budget(to - from, self.use_bp)) {
                Some(x) => x,
                None => if self.use_bp {
                    self.bp.bp_match(self.tbytes, from, to, Ghost(self.codes@))
                } else {
                    dp_match(self.tbytes, from, to, codes, self.m, d, w)
                },
            }
        } else {
            ids.clear();
            translate(&*self.alpha, self.tbytes, from, to, ids);
            let n = ids.len();
            proof { assert(ids@.subrange(0, n as int) =~= ids@); }
            match greedy_match(ids.as_slice(), 0, n, codes, greedy_budget(n, self.use_bp)) {
                Some(x) => x,
                None => if self.use_bp {
                    self.bp.bp_match(ids.as_slice(), 0, n, Ghost(self.codes@))
                } else {
                    dp_match(ids.as_slice(), 0, n, codes, self.m, d, w)
                },
            }
        }
    }

    /// Collect the keys of the hit rows of `[lo, hi)` into the empty buffer `out` (one slot per row).
    pub fn collect_rows(&self, out: SlotBuffer<i64>, d: Vec<bool>, w: Vec<bool>) -> (r: (SlotBuffer<i64>, bool))
        requires
            self.wf(),
            out.wf(), out.view().len() == 0, out.capacity() >= self.hi - self.lo,
            d@.len() == self.m + 1,
            w@.len() == self.m + 1,
        ensures
            r.0.wf(),
            r.1 ==> self.lists(r.0.view(), self.hi as int),
    {
        let mut out = out;
        let mut d = d;
        let mut w = w;
        let mut ids: Vec<u8> = Vec::new();
        // The match result of the last row seen per cache entry (`n`: none): a type text seen before is not matched
        // again (types repeat in most data; when they do not, a row costs one hash and one compare more).
        let mut crow: Vec<usize> = vec![self.n; TCACHE];
        let mut cres: Vec<bool> = vec![false; TCACHE];
        proof {
            assert forall|i: int| 0 <= i < TCACHE implies #[trigger] crow@[i] == self.n by {
                assert(cloned(self.n, crow@[i]));
            }
        }
        let mut a = self.lo;
        while a < self.hi
            invariant
                self.wf(),
                self.lo <= a <= self.hi,
                out.wf(), out.capacity() >= self.hi - self.lo, out.view().len() <= a - self.lo,
                d@.len() == self.m + 1, w@.len() == self.m + 1,
                self.lists(out.view(), a as int),
                crow@.len() == TCACHE, cres@.len() == TCACHE,
                forall|i: int| 0 <= i < TCACHE && #[trigger] crow@[i] < self.n ==> cres@[i] == self.tmatch(crow@[i] as int),
            decreases self.hi - a,
        {
            let mut m = false;
            if self.sizes[a] == self.target {
                let t = text_slice(self.toff, self.tbytes, self.n, self.tlen, a);
                let key = text_key(t);
                let cr = crow[key];
                let mut same = false;
                if cr < self.n {
                    let tc = text_slice(self.toff, self.tbytes, self.n, self.tlen, cr);
                    same = bytes_eq(t, tc);
                }
                if same {
                    m = cres[key];
                    proof {
                        assert(text_row(self.toff@, self.tbytes@, a as int) == text_row(self.toff@, self.tbytes@, cr as int));
                        assert(m == self.tmatch(a as int));
                    }
                } else {
                    m = self.row_matches(a, &mut ids, &mut d, &mut w);
                    let ghost c0 = crow@;
                    let ghost r0 = cres@;
                    crow.set(key, a);
                    cres.set(key, m);
                    proof {
                        assert forall|i: int| 0 <= i < TCACHE && #[trigger] crow@[i] < self.n implies cres@[i] == self.tmatch(crow@[i] as int) by {
                            if i != key as int {
                                assert(crow@[i] == c0[i] && cres@[i] == r0[i]);
                            }
                        }
                    }
                }
            }
            if m {
                let ghost k0 = out.view();
                out.push(self.keys[a]);
                proof { lemma_lists_push(*self, k0, a as int); }
            } else {
                proof { lemma_lists_skip(*self, out.view(), a as int); }
            }
            a = a + 1;
        }
        (out, true)
    }
}

} // verus!
