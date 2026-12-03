//! Merge sort of the positions of distinct texts `keys[i] = bytes[off[i] .. off[i + 1]]` into strictly increasing
//! text order (`sorted_ord`, `perm_of`): `sort_ord` sorts a range of positions recursively; `par_sort_ord` sorts
//! ranges in parallel tasks and merges adjacent runs pairwise in rounds of tasks. `O(n log n)` comparisons and moves.
use vstd::prelude::*;
use crate::spec::text::lex_cmp;
use crate::bridge::order::{lemma_lex_cmp_antisym, lemma_lex_cmp_trans};
use crate::bridge::equality::lemma_lex_cmp_zero;
use crate::agent::common::ranks::{text_lt, distinct_texts, sorted_ord, in_ord, lex_cmp_exec};
use crate::agent::common::split::{covers, split_ranges, lemma_in_bounds};
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask};
use std::sync::Arc;
use vstd::set_lib::set_int_range;

verus! {

/// Texts from which `text_ranks` sorts in parallel tasks.
pub const PAR_SORT_MIN: usize = 4096;

/// Text order is irreflexive and asymmetric.
proof fn lemma_lt_asym(a: Seq<u8>, b: Seq<u8>)
    ensures !(text_lt(a, b) && text_lt(b, a)), !text_lt(a, a),
{
    lemma_lex_cmp_antisym(a, b);
    lemma_lex_cmp_zero(a, a);
}

/// `ord` lists exactly the positions `a..b`, each once.
pub open spec fn perm_of(ord: Seq<usize>, a: int, b: int) -> bool {
    &&& ord.len() == b - a
    &&& forall|p: int| 0 <= p < ord.len() ==> a <= #[trigger] ord[p] < b
    &&& forall|x: int| a <= x < b ==> #[trigger] in_ord(ord, x)
}

/// Key `i` is `bytes[off[i] .. off[i + 1]]`.
pub open spec fn offs_ok(bytes: Seq<u8>, off: Seq<usize>, keys: Seq<Seq<u8>>) -> bool {
    &&& off.len() == keys.len() + 1
    &&& forall|i: int| 0 <= i < keys.len() ==> off[i] <= #[trigger] off[i + 1] <= bytes.len()
        && bytes.subrange(off[i] as int, off[i + 1] as int) == keys[i]
}

/// Appending a text above the last one keeps the order.
proof fn lemma_push_sorted(keys: Seq<Seq<u8>>, ord: Seq<usize>, v: usize)
    requires
        sorted_ord(keys, ord), 0 <= v < keys.len(), forall|p: int| 0 <= p < ord.len() ==> (#[trigger] ord[p]) < keys.len(),
        ord.len() > 0 ==> text_lt(keys[ord[ord.len() - 1] as int], keys[v as int]),
    ensures sorted_ord(keys, ord.push(v)),
{
    let o2 = ord.push(v);
    assert forall|p: int, q: int| 0 <= p < q < o2.len() implies text_lt(keys[o2[p] as int], keys[o2[q] as int]) by {
        if q == ord.len() {
            assert(o2[q] == v);
            if p < ord.len() - 1 {
                let l = ord[ord.len() - 1] as int;
                assert(text_lt(keys[ord[p] as int], keys[l]));
                lemma_lex_cmp_trans(keys[ord[p] as int], keys[l], keys[v as int]);
                lemma_lex_cmp_zero(keys[ord[p] as int], keys[v as int]);
                if keys[ord[p] as int] == keys[v as int] {
                    lemma_lt_asym(keys[l], keys[v as int]);
                }
            }
        } else {
            assert(o2[p] == ord[p] && o2[q] == ord[q]);
        }
    }
}

/// Merge of two sorted lists of the positions `a..m` and `m..b`.
fn merge_ord(bytes: &Vec<u8>, off: &Vec<usize>, x: Vec<usize>, y: Vec<usize>, Ghost(keys): Ghost<Seq<Seq<u8>>>,
    Ghost(a): Ghost<int>, Ghost(m): Ghost<int>, Ghost(b): Ghost<int>) -> (r: Vec<usize>)
    requires
        offs_ok(bytes@, off@, keys), distinct_texts(keys), 0 <= a <= m <= b <= keys.len(),
        sorted_ord(keys, x@), sorted_ord(keys, y@), perm_of(x@, a, m), perm_of(y@, m, b),
    ensures sorted_ord(keys, r@), perm_of(r@, a, b),
{
    let nx = x.len();
    let ny = y.len();
    let nk = off.len();
    proof { assert(nx + ny == b - a); }
    let mut r: Vec<usize> = Vec::with_capacity(nx + ny);
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < nx || j < ny
        invariant
            offs_ok(bytes@, off@, keys), distinct_texts(keys), 0 <= a <= m <= b <= keys.len(),
            sorted_ord(keys, x@), sorted_ord(keys, y@), perm_of(x@, a, m), perm_of(y@, m, b),
            nx == x@.len(), ny == y@.len(), i <= nx, j <= ny, r@.len() == i + j, nk == off@.len(),
            sorted_ord(keys, r@),
            forall|p: int| 0 <= p < r@.len() ==> a <= #[trigger] r@[p] < b,
            forall|p: int| 0 <= p < i ==> in_ord(r@, #[trigger] x@[p] as int),
            forall|p: int| 0 <= p < j ==> in_ord(r@, #[trigger] y@[p] as int),
            r@.len() > 0 && i < nx ==> text_lt(keys[r@[r@.len() - 1] as int], keys[x@[i as int] as int]),
            r@.len() > 0 && j < ny ==> text_lt(keys[r@[r@.len() - 1] as int], keys[y@[j as int] as int]),
        decreases nx + ny - i - j,
    {
        let take_x = if i < nx && j < ny {
            let xi = x[i];
            let yj = y[j];
            proof {
                assert(a <= x@[i as int] < m && m <= y@[j as int] < b);
                assert(off@[xi as int] <= off@[xi + 1] <= bytes@.len());
                assert(off@[yj as int] <= off@[yj + 1] <= bytes@.len());
            }
            lex_cmp_exec(bytes, off[xi], off[xi + 1], bytes, off[yj], off[yj + 1]) < 0
        } else {
            i < nx
        };
        let ghost r0 = r@;
        if take_x {
            let v = x[i];
            proof {
                assert(a <= v < m);
                assert forall|p: int| 0 <= p < r0.len() implies (#[trigger] r0[p]) < keys.len() by {}
                lemma_push_sorted(keys, r0, v);
            }
            r.push(v);
            proof {
                assert(r@[r0.len() as int] == v);
                assert(in_ord(r@, v as int));
                assert forall|p: int| 0 <= p < i + 1 implies in_ord(r@, #[trigger] x@[p] as int) by {
                    if p < i {
                        assert(in_ord(r0, x@[p] as int));
                        let q = choose|q: int| 0 <= q < r0.len() && #[trigger] r0[q] == x@[p] as int;
                        assert(r@[q] == r0[q]);
                    }
                }
                assert forall|p: int| 0 <= p < j implies in_ord(r@, #[trigger] y@[p] as int) by {
                    assert(in_ord(r0, y@[p] as int));
                    let q = choose|q: int| 0 <= q < r0.len() && #[trigger] r0[q] == y@[p] as int;
                    assert(r@[q] == r0[q]);
                }
                if i + 1 < nx { assert(text_lt(keys[x@[i as int] as int], keys[x@[i + 1] as int])); }
            }
            i = i + 1;
        } else {
            let v = y[j];
            proof {
                assert(m <= v < b);
                if i < nx {
                    let u = x@[i as int] as int;
                    assert(a <= u < m);
                    assert(keys[u] != keys[v as int]);
                    lemma_lex_cmp_zero(keys[u], keys[v as int]);
                    lemma_lex_cmp_antisym(keys[u], keys[v as int]);
                    assert(text_lt(keys[v as int], keys[u]));
                }
                assert forall|p: int| 0 <= p < r0.len() implies (#[trigger] r0[p]) < keys.len() by {}
                lemma_push_sorted(keys, r0, v);
            }
            r.push(v);
            proof {
                assert(r@[r0.len() as int] == v);
                assert(in_ord(r@, v as int));
                assert forall|p: int| 0 <= p < i implies in_ord(r@, #[trigger] x@[p] as int) by {
                    assert(in_ord(r0, x@[p] as int));
                    let q = choose|q: int| 0 <= q < r0.len() && #[trigger] r0[q] == x@[p] as int;
                    assert(r@[q] == r0[q]);
                }
                assert forall|p: int| 0 <= p < j + 1 implies in_ord(r@, #[trigger] y@[p] as int) by {
                    if p < j {
                        assert(in_ord(r0, y@[p] as int));
                        let q = choose|q: int| 0 <= q < r0.len() && #[trigger] r0[q] == y@[p] as int;
                        assert(r@[q] == r0[q]);
                    }
                }
                if j + 1 < ny { assert(text_lt(keys[y@[j as int] as int], keys[y@[j + 1] as int])); }
            }
            j = j + 1;
        }
    }
    proof {
        assert forall|z: int| a <= z < b implies #[trigger] in_ord(r@, z) by {
            if z < m {
                assert(in_ord(x@, z));
                let p = choose|p: int| 0 <= p < x@.len() && #[trigger] x@[p] == z;
                assert(in_ord(r@, x@[p] as int));
            } else {
                assert(in_ord(y@, z));
                let p = choose|p: int| 0 <= p < y@.len() && #[trigger] y@[p] == z;
                assert(in_ord(r@, y@[p] as int));
            }
        }
    }
    r
}

/// The positions `a..b` in text order: merge sort.
pub fn sort_ord(bytes: &Vec<u8>, off: &Vec<usize>, a: usize, b: usize, Ghost(keys): Ghost<Seq<Seq<u8>>>) -> (r: Vec<usize>)
    requires offs_ok(bytes@, off@, keys), distinct_texts(keys), a <= b <= keys.len(),
    ensures sorted_ord(keys, r@), perm_of(r@, a as int, b as int),
    decreases b - a,
{
    if b - a <= 1 {
        let mut r: Vec<usize> = Vec::new();
        if b > a {
            r.push(a);
            proof { assert(r@[0] == a); assert(in_ord(r@, a as int)); }
        }
        r
    } else {
        let m = a + (b - a) / 2;
        let x = sort_ord(bytes, off, a, m, Ghost(keys));
        let y = sort_ord(bytes, off, m, b, Ghost(keys));
        merge_ord(bytes, off, x, y, Ghost(keys), Ghost(a as int), Ghost(m as int), Ghost(b as int))
    }
}

/// Sorts the positions of one range.
pub struct SortTask {
    pub lo: usize,
    pub hi: usize,
    pub bytes: Arc<Vec<u8>>,
    pub off: Arc<Vec<usize>>,
    pub keys: Ghost<Seq<Seq<u8>>>,
}

impl WorkerTask for SortTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        offs_ok(self.bytes@, self.off@, self.keys@) && distinct_texts(self.keys@) && self.lo <= self.hi <= self.keys@.len()
    }

    open spec fn post(&self, out: Vec<usize>) -> bool {
        sorted_ord(self.keys@, out@) && perm_of(out@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<usize>) {
        let SortTask { lo, hi, bytes, off, keys } = self;
        sort_ord(&bytes, &off, lo, hi, keys)
    }
}

/// Merges the sorted positions of two adjacent ranges.
pub struct MergeTask {
    pub lo: usize,
    pub mid: usize,
    pub hi: usize,
    pub x: Vec<usize>,
    pub y: Vec<usize>,
    pub bytes: Arc<Vec<u8>>,
    pub off: Arc<Vec<usize>>,
    pub keys: Ghost<Seq<Seq<u8>>>,
}

impl WorkerTask for MergeTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        &&& offs_ok(self.bytes@, self.off@, self.keys@) && distinct_texts(self.keys@)
        &&& self.lo <= self.mid <= self.hi <= self.keys@.len()
        &&& sorted_ord(self.keys@, self.x@) && perm_of(self.x@, self.lo as int, self.mid as int)
        &&& sorted_ord(self.keys@, self.y@) && perm_of(self.y@, self.mid as int, self.hi as int)
    }

    open spec fn post(&self, out: Vec<usize>) -> bool {
        sorted_ord(self.keys@, out@) && perm_of(out@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<usize>) {
        let MergeTask { lo, mid, hi, x, y, bytes, off, keys } = self;
        merge_ord(&bytes, &off, x, y, keys, Ghost(lo as int), Ghost(mid as int), Ghost(hi as int))
    }
}

// ------------------------------------------------------------------------------------------------ merge by splitters

/// `ord` lists exactly the positions `z` of `a..b` with `f(z)`.
pub open spec fn perm_in(ord: Seq<usize>, a: int, b: int, f: spec_fn(int) -> bool) -> bool {
    &&& forall|p: int| 0 <= p < ord.len() ==> a <= #[trigger] ord[p] < b && f(ord[p] as int)
    &&& forall|x: int| a <= x < b && f(x) ==> #[trigger] in_ord(ord, x)
}

/// Text order: `a < b <= c` gives `a < c`.
proof fn lemma_lt_le(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires text_lt(a, b), !text_lt(c, b),
    ensures text_lt(a, c),
{
    lemma_lex_cmp_antisym(c, b);
    lemma_lex_cmp_antisym(a, b);
    lemma_lex_cmp_trans(a, b, c);
    lemma_lex_cmp_zero(a, c);
}

/// Text order: `a < b < c` gives `a < c`.
proof fn lemma_lt_lt(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires text_lt(a, b), text_lt(b, c),
    ensures text_lt(a, c),
{
    lemma_lt_asym(b, c);
    lemma_lt_le(a, b, c);
}

/// Merge of two sorted lists of the positions of `a..m` and of `m..b` with `f`.
fn merge_in(bytes: &Vec<u8>, off: &Vec<usize>, x: Vec<usize>, y: Vec<usize>, Ghost(keys): Ghost<Seq<Seq<u8>>>,
    Ghost(a): Ghost<int>, Ghost(m): Ghost<int>, Ghost(b): Ghost<int>, Ghost(f): Ghost<spec_fn(int) -> bool>) -> (r: Vec<usize>)
    requires
        offs_ok(bytes@, off@, keys), distinct_texts(keys), 0 <= a <= m <= b <= keys.len(),
        sorted_ord(keys, x@), sorted_ord(keys, y@), perm_in(x@, a, m, f), perm_in(y@, m, b, f),
    ensures sorted_ord(keys, r@), perm_in(r@, a, b, f),
{
    let nx = x.len();
    let ny = y.len();
    let nk = off.len();
    let cap = if nx <= usize::MAX - ny { nx + ny } else { 0 };
    let mut r: Vec<usize> = Vec::with_capacity(cap);
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < nx || j < ny
        invariant
            offs_ok(bytes@, off@, keys), distinct_texts(keys), 0 <= a <= m <= b <= keys.len(),
            sorted_ord(keys, x@), sorted_ord(keys, y@), perm_in(x@, a, m, f), perm_in(y@, m, b, f),
            nx == x@.len(), ny == y@.len(), i <= nx, j <= ny, nk == off@.len(),
            sorted_ord(keys, r@),
            forall|p: int| 0 <= p < r@.len() ==> a <= #[trigger] r@[p] < b && f(r@[p] as int),
            forall|p: int| 0 <= p < i ==> in_ord(r@, #[trigger] x@[p] as int),
            forall|p: int| 0 <= p < j ==> in_ord(r@, #[trigger] y@[p] as int),
            r@.len() > 0 && i < nx ==> text_lt(keys[r@[r@.len() - 1] as int], keys[x@[i as int] as int]),
            r@.len() > 0 && j < ny ==> text_lt(keys[r@[r@.len() - 1] as int], keys[y@[j as int] as int]),
        decreases nx + ny - i - j,
    {
        let take_x = if i < nx && j < ny {
            let xi = x[i];
            let yj = y[j];
            proof {
                assert(a <= x@[i as int] < m && m <= y@[j as int] < b);
                assert(off@[xi as int] <= off@[xi + 1] <= bytes@.len());
                assert(off@[yj as int] <= off@[yj + 1] <= bytes@.len());
            }
            lex_cmp_exec(bytes, off[xi], off[xi + 1], bytes, off[yj], off[yj + 1]) < 0
        } else {
            i < nx
        };
        let ghost r0 = r@;
        if take_x {
            let v = x[i];
            proof {
                assert(a <= v < m);
                assert forall|p: int| 0 <= p < r0.len() implies (#[trigger] r0[p]) < keys.len() by {}
                lemma_push_sorted(keys, r0, v);
            }
            r.push(v);
            proof {
                assert(r@[r0.len() as int] == v);
                assert(in_ord(r@, v as int));
                assert forall|p: int| 0 <= p < i + 1 implies in_ord(r@, #[trigger] x@[p] as int) by {
                    if p < i {
                        assert(in_ord(r0, x@[p] as int));
                        let q = choose|q: int| 0 <= q < r0.len() && #[trigger] r0[q] == x@[p] as int;
                        assert(r@[q] == r0[q]);
                    }
                }
                assert forall|p: int| 0 <= p < j implies in_ord(r@, #[trigger] y@[p] as int) by {
                    assert(in_ord(r0, y@[p] as int));
                    let q = choose|q: int| 0 <= q < r0.len() && #[trigger] r0[q] == y@[p] as int;
                    assert(r@[q] == r0[q]);
                }
                assert forall|p: int| 0 <= p < r@.len() implies a <= #[trigger] r@[p] < b && f(r@[p] as int) by {
                    if p < r0.len() { assert(r@[p] == r0[p]); }
                }
                if i + 1 < nx { assert(text_lt(keys[x@[i as int] as int], keys[x@[i + 1] as int])); }
            }
            i = i + 1;
        } else {
            let v = y[j];
            proof {
                assert(m <= v < b);
                if i < nx {
                    let u = x@[i as int] as int;
                    assert(a <= u < m);
                    assert(keys[u] != keys[v as int]);
                    lemma_lex_cmp_zero(keys[u], keys[v as int]);
                    lemma_lex_cmp_antisym(keys[u], keys[v as int]);
                    assert(text_lt(keys[v as int], keys[u]));
                }
                assert forall|p: int| 0 <= p < r0.len() implies (#[trigger] r0[p]) < keys.len() by {}
                lemma_push_sorted(keys, r0, v);
            }
            r.push(v);
            proof {
                assert(r@[r0.len() as int] == v);
                assert(in_ord(r@, v as int));
                assert forall|p: int| 0 <= p < i implies in_ord(r@, #[trigger] x@[p] as int) by {
                    assert(in_ord(r0, x@[p] as int));
                    let q = choose|q: int| 0 <= q < r0.len() && #[trigger] r0[q] == x@[p] as int;
                    assert(r@[q] == r0[q]);
                }
                assert forall|p: int| 0 <= p < j + 1 implies in_ord(r@, #[trigger] y@[p] as int) by {
                    if p < j {
                        assert(in_ord(r0, y@[p] as int));
                        let q = choose|q: int| 0 <= q < r0.len() && #[trigger] r0[q] == y@[p] as int;
                        assert(r@[q] == r0[q]);
                    }
                }
                assert forall|p: int| 0 <= p < r@.len() implies a <= #[trigger] r@[p] < b && f(r@[p] as int) by {
                    if p < r0.len() { assert(r@[p] == r0[p]); }
                }
                if j + 1 < ny { assert(text_lt(keys[y@[j as int] as int], keys[y@[j + 1] as int])); }
            }
            j = j + 1;
        }
    }
    proof {
        assert forall|z: int| a <= z < b && f(z) implies #[trigger] in_ord(r@, z) by {
            if z < m {
                assert(in_ord(x@, z));
                let p = choose|p: int| 0 <= p < x@.len() && #[trigger] x@[p] == z;
                assert(in_ord(r@, x@[p] as int));
            } else {
                assert(in_ord(y@, z));
                let p = choose|p: int| 0 <= p < y@.len() && #[trigger] y@[p] == z;
                assert(in_ord(r@, y@[p] as int));
            }
        }
    }
    r
}

/// The number of entries of the sorted list `run` whose text is below that of position `s` (binary search).
fn cut(bytes: &Vec<u8>, off: &Vec<usize>, run: &Vec<usize>, s: usize, Ghost(keys): Ghost<Seq<Seq<u8>>>) -> (c: usize)
    requires
        offs_ok(bytes@, off@, keys), sorted_ord(keys, run@), s < keys.len(),
        forall|p: int| 0 <= p < run@.len() ==> (#[trigger] run@[p]) < keys.len(),
    ensures
        c <= run@.len(),
        forall|p: int| 0 <= p < c ==> text_lt(keys[#[trigger] run@[p] as int], keys[s as int]),
        forall|p: int| c <= p < run@.len() ==> !text_lt(keys[#[trigger] run@[p] as int], keys[s as int]),
{
    let mut lo: usize = 0;
    let mut hi: usize = run.len();
    let nk = off.len();
    proof { assert(off@[s as int] <= off@[s + 1] <= bytes@.len()); }
    while lo < hi
        invariant
            offs_ok(bytes@, off@, keys), sorted_ord(keys, run@), s < keys.len(), lo <= hi <= run@.len(), nk == off@.len(),
            forall|p: int| 0 <= p < run@.len() ==> (#[trigger] run@[p]) < keys.len(),
            off@[s as int] <= off@[s + 1] <= bytes@.len(),
            forall|p: int| 0 <= p < lo ==> text_lt(keys[#[trigger] run@[p] as int], keys[s as int]),
            forall|p: int| hi <= p < run@.len() ==> !text_lt(keys[#[trigger] run@[p] as int], keys[s as int]),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let v = run[mid];
        proof { assert(v < keys.len()); assert(off@[v as int] <= off@[v + 1] <= bytes@.len()); }
        let lt = lex_cmp_exec(bytes, off[v], off[v + 1], bytes, off[s], off[s + 1]) < 0;
        if lt {
            proof {
                assert(text_lt(keys[v as int], keys[s as int]));
                assert forall|p: int| 0 <= p < mid + 1 implies text_lt(keys[#[trigger] run@[p] as int], keys[s as int]) by {
                    if p < mid {
                        assert(text_lt(keys[run@[p] as int], keys[run@[mid as int] as int]));
                        lemma_lt_lt(keys[run@[p] as int], keys[v as int], keys[s as int]);
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                assert(!text_lt(keys[v as int], keys[s as int]));
                assert forall|p: int| mid <= p < run@.len() implies !text_lt(keys[#[trigger] run@[p] as int], keys[s as int]) by {
                    if mid < p < hi {
                        assert(text_lt(keys[run@[mid as int] as int], keys[run@[p] as int]));
                        if text_lt(keys[run@[p] as int], keys[s as int]) {
                            lemma_lt_lt(keys[v as int], keys[run@[p] as int], keys[s as int]);
                        }
                    }
                }
            }
            hi = mid;
        }
    }
    lo
}

/// Position `z` falls in piece `j` of the splitters `sp`: its text is at least that of `sp[j - 1]` (from piece 1 on)
/// and below that of `sp[j]` (up to the last piece).
pub open spec fn in_piece(keys: Seq<Seq<u8>>, sp: Seq<usize>, j: int, z: int) -> bool {
    &&& (j == 0 || !text_lt(keys[z], keys[sp[j - 1] as int]))
    &&& (j == sp.len() || text_lt(keys[z], keys[sp[j] as int]))
}

pub open spec fn piece_f(keys: Seq<Seq<u8>>, sp: Seq<usize>, j: int) -> spec_fn(int) -> bool {
    |z: int| in_piece(keys, sp, j, z)
}

/// The piece of position `z`, searched from `i` on.
proof fn lemma_piece_of(keys: Seq<Seq<u8>>, sp: Seq<usize>, z: int, i: int) -> (j: int)
    requires 0 <= i <= sp.len(), i == 0 || !text_lt(keys[z], keys[sp[i - 1] as int]),
    ensures 0 <= j <= sp.len(), in_piece(keys, sp, j, z),
    decreases sp.len() - i,
{
    if i == sp.len() || text_lt(keys[z], keys[sp[i] as int]) {
        i
    } else {
        lemma_piece_of(keys, sp, z, i + 1)
    }
}

/// A copy of `v[lo..hi]`.
fn copy_part(v: &Vec<usize>, lo: usize, hi: usize) -> (r: Vec<usize>)
    requires lo <= hi <= v@.len(),
    ensures r@ == v@.subrange(lo as int, hi as int),
{
    let (_, t) = v.as_slice().split_at(lo);
    let (s, _) = t.split_at(hi - lo);
    let mut r: Vec<usize> = Vec::new();
    r.extend_from_slice(s);
    proof {
        assert forall|p: int| 0 <= p < r@.len() implies #[trigger] r@[p] == v@.subrange(lo as int, hi as int)[p] by {
            assert(vstd::pervasive::cloned(s@[p], r@[p]));
            assert(s@[p] == t@[p] && t@[p] == v@[lo + p]);
        }
        assert(r@ =~= v@.subrange(lo as int, hi as int));
    }
    r
}

/// Lists of the positions of ranges `rg[k]` with `f`, sorted.
pub open spec fn lists_in(keys: Seq<Seq<u8>>, lists: Seq<Vec<usize>>, rg: Seq<(usize, usize)>, n: int, f: spec_fn(int) -> bool) -> bool {
    &&& covers(rg, n) && lists.len() == rg.len()
    &&& forall|k: int| 0 <= k < lists.len() ==> sorted_ord(keys, (#[trigger] lists[k])@) && perm_in(lists[k]@, rg[k].0 as int, rg[k].1 as int, f)
}

/// One round: adjacent lists merged pairwise (an odd last list kept).
fn merge_round(bytes: &Vec<u8>, off: &Vec<usize>, runs: Vec<Vec<usize>>, rg: &Vec<(usize, usize)>, Ghost(keys): Ghost<Seq<Seq<u8>>>,
    Ghost(n): Ghost<int>, Ghost(f): Ghost<spec_fn(int) -> bool>) -> (r: (Vec<Vec<usize>>, Vec<(usize, usize)>))
    requires offs_ok(bytes@, off@, keys), distinct_texts(keys), n == keys.len(), lists_in(keys, runs@, rg@, n, f), runs@.len() > 1,
    ensures lists_in(keys, r.0@, r.1@, n, f), r.0@.len() < runs@.len(),
{
    let nr = runs.len();
    let ghost rv = runs@;
    let ghost gv = rg@;
    let mut runs = runs;
    let mut outs: Vec<Vec<usize>> = Vec::new();
    let mut nrg: Vec<(usize, usize)> = Vec::new();
    let mut u: usize = 0;
    while runs.len() >= 2
        invariant
            lists_in(keys, rv, gv, n, f), offs_ok(bytes@, off@, keys), distinct_texts(keys), n == keys.len(),
            nr == rv.len(), 2 * u <= nr, runs@ == rv.skip(2 * u as int), outs@.len() == u, nrg@.len() == u, rg@ == gv,
            forall|q: int| 0 <= q < u ==> sorted_ord(keys, (#[trigger] outs@[q])@)
                && perm_in(outs@[q]@, nrg@[q].0 as int, nrg@[q].1 as int, f),
            forall|q: int| 0 <= q < u ==> (#[trigger] nrg@[q]).0 == gv[2 * q].0 && nrg@[q].1 == gv[2 * q + 1].1,
        decreases runs@.len(),
    {
        let ghost r0 = runs@;
        proof {
            assert(r0[0] == rv[2 * u as int] && r0[1] == rv[2 * u + 1]);
            lemma_in_bounds(gv, n, 2 * u as int);
            lemma_in_bounds(gv, n, 2 * u + 1);
            assert(gv[2 * u as int].1 == gv[2 * u + 1].0);
        }
        let x = runs.remove(0);
        let y = runs.remove(0);
        proof { assert(runs@ =~= rv.skip(2 * u + 2)); }
        let lo = rg[2 * u].0;
        let mid = rg[2 * u].1;
        let hi = rg[2 * u + 1].1;
        let z = merge_in(bytes, off, x, y, Ghost(keys), Ghost(lo as int), Ghost(mid as int), Ghost(hi as int), Ghost(f));
        outs.push(z);
        nrg.push((lo, hi));
        u = u + 1;
    }
    if runs.len() == 1 {
        proof { assert(2 * u + 1 == nr); assert(runs@[0] == rv[nr - 1]); }
        let last = runs.remove(0);
        outs.push(last);
        nrg.push(rg[nr - 1]);
    }
    proof {
        assert(nr == 2 * u || nr == 2 * u + 1);
        assert forall|q: int| 0 <= q < nrg@.len() - 1 implies (#[trigger] nrg@[q]).1 == nrg@[q + 1].0 by {
            assert(gv[2 * q + 1].1 == gv[2 * q + 2].0);
        }
        assert forall|q: int| 0 <= q < nrg@.len() implies (#[trigger] nrg@[q]).0 < nrg@[q].1 by {
            if q < u {
                lemma_in_bounds(gv, n, 2 * q);
                lemma_in_bounds(gv, n, 2 * q + 1);
                assert(gv[2 * q].1 == gv[2 * q + 1].0);
            } else {
                lemma_in_bounds(gv, n, nr - 1);
            }
        }
        assert(covers(nrg@, n));
    }
    (outs, nrg)
}

/// One sorted list of the positions of `0..n` with `f`: adjacent lists merged pairwise in rounds.
fn merge_lists(bytes: &Vec<u8>, off: &Vec<usize>, lists: Vec<Vec<usize>>, rg: Vec<(usize, usize)>, Ghost(keys): Ghost<Seq<Seq<u8>>>,
    Ghost(n): Ghost<int>, Ghost(f): Ghost<spec_fn(int) -> bool>) -> (r: Vec<usize>)
    requires offs_ok(bytes@, off@, keys), distinct_texts(keys), n == keys.len(), lists_in(keys, lists@, rg@, n, f),
    ensures sorted_ord(keys, r@), perm_in(r@, 0, n, f),
{
    let mut runs = lists;
    let mut rg = rg;
    while runs.len() > 1
        invariant lists_in(keys, runs@, rg@, n, f), offs_ok(bytes@, off@, keys), distinct_texts(keys), n == keys.len(),
        decreases runs@.len(),
    {
        let (a, b) = merge_round(bytes, off, runs, &rg, Ghost(keys), Ghost(n), Ghost(f));
        runs = a;
        rg = b;
    }
    proof {
        assert(runs@.len() == 1);
        assert(rg@[0].0 == 0 && rg@[0].1 == n);
    }
    runs.remove(0)
}

/// Merges the slices of every run that fall in piece `j` of the splitters `sp`.
pub struct PieceTask {
    pub j: usize,
    pub runs: Arc<Vec<Vec<usize>>>,
    pub rg: Arc<Vec<(usize, usize)>>,
    pub sp: Arc<Vec<usize>>,
    pub bytes: Arc<Vec<u8>>,
    pub off: Arc<Vec<usize>>,
    pub keys: Ghost<Seq<Seq<u8>>>,
}

impl WorkerTask for PieceTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        &&& offs_ok(self.bytes@, self.off@, self.keys@) && distinct_texts(self.keys@)
        &&& runs_ok(self.keys@, self.runs@, self.rg@, self.keys@.len() as int)
        &&& self.j <= self.sp@.len() && forall|i: int| 0 <= i < self.sp@.len() ==> (#[trigger] self.sp@[i]) < self.keys@.len()
    }

    open spec fn post(&self, out: Vec<usize>) -> bool {
        sorted_ord(self.keys@, out@) && perm_in(out@, 0, self.keys@.len() as int, piece_f(self.keys@, self.sp@, self.j as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 1)
    }

    fn run(self) -> (out: Vec<usize>) {
        let PieceTask { j, runs, rg, sp, bytes, off, keys } = self;
        let ghost keys = keys@;
        let ghost n = keys.len() as int;
        let ghost f = piece_f(keys, sp@, j as int);
        let nr = runs.len();
        let mut lists: Vec<Vec<usize>> = Vec::new();
        let mut r: usize = 0;
        while r < nr
            invariant
                offs_ok(bytes@, off@, keys), distinct_texts(keys), runs_ok(keys, runs@, rg@, n), n == keys.len(),
                nr == runs@.len(), r <= nr, lists@.len() == r, j <= sp@.len(), f == piece_f(keys, sp@, j as int),
                forall|i: int| 0 <= i < sp@.len() ==> (#[trigger] sp@[i]) < keys.len(),
                forall|k: int| 0 <= k < r ==> sorted_ord(keys, (#[trigger] lists@[k])@)
                    && perm_in(lists@[k]@, rg@[k].0 as int, rg@[k].1 as int, f),
            decreases nr - r,
        {
            let run: &Vec<usize> = &runs[r];
            let len = run.len();
            proof {
                lemma_in_bounds(rg@, n, r as int);
                assert(sorted_ord(keys, run@) && perm_of(run@, rg@[r as int].0 as int, rg@[r as int].1 as int));
                assert forall|p: int| 0 <= p < run@.len() implies (#[trigger] run@[p]) < keys.len() by {}
            }
            let lo = if j == 0 { 0 } else { cut(&bytes, &off, run, sp[j - 1], Ghost(keys)) };
            let hi0 = if j == sp.len() { len } else { cut(&bytes, &off, run, sp[j], Ghost(keys)) };
            let hi = if hi0 < lo { lo } else { hi0 };
            let sl = copy_part(run, lo, hi);
            proof {
                let (a, b) = (rg@[r as int].0 as int, rg@[r as int].1 as int);
                assert forall|p: int, q: int| 0 <= p < q < sl@.len() implies text_lt(keys[sl@[p] as int], keys[sl@[q] as int]) by {
                    assert(sl@[p] == run@[lo + p] && sl@[q] == run@[lo + q]);
                }
                assert forall|p: int| 0 <= p < sl@.len() implies a <= #[trigger] sl@[p] < b && f(sl@[p] as int) by {
                    let x = lo + p;
                    assert(sl@[p] == run@[x]);
                    assert(lo <= x < hi0);
                }
                assert forall|z: int| a <= z < b && f(z) implies #[trigger] in_ord(sl@, z) by {
                    assert(in_ord(run@, z));
                    let p = choose|p: int| 0 <= p < run@.len() && #[trigger] run@[p] == z;
                    if j > 0 && p < lo {
                        assert(text_lt(keys[run@[p] as int], keys[sp@[j - 1] as int]));
                    }
                    if j < sp@.len() && p >= hi0 {
                        assert(!text_lt(keys[run@[p] as int], keys[sp@[j as int] as int]));
                    }
                    assert(lo <= p < hi);
                    assert(sl@[p - lo] == z);
                }
            }
            lists.push(sl);
            r = r + 1;
        }
        let rgv = copy_ranges(&rg);
        proof {
            assert(lists_in(keys, lists@, rgv@, n, f));
        }
        merge_lists(&bytes, &off, lists, rgv, Ghost(keys), Ghost(n), Ghost(f))
    }
}

/// A copy of a list of ranges.
fn copy_ranges(v: &Vec<(usize, usize)>) -> (r: Vec<(usize, usize)>)
    ensures r@ == v@,
{
    let mut r: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        proof { assert(r@ =~= v@.subrange(0, i + 1)); }
        i = i + 1;
    }
    proof { assert(r@ =~= v@); }
    r
}

/// Merge of two lists of positions by text (no claim on the order: the splitters are checked when chosen).
fn merge_plain(bytes: &Vec<u8>, off: &Vec<usize>, x: &Vec<usize>, y: &Vec<usize>, Ghost(keys): Ghost<Seq<Seq<u8>>>) -> (r: Vec<usize>)
    requires
        offs_ok(bytes@, off@, keys),
        forall|p: int| 0 <= p < x@.len() ==> (#[trigger] x@[p]) < keys.len(),
        forall|p: int| 0 <= p < y@.len() ==> (#[trigger] y@[p]) < keys.len(),
    ensures forall|p: int| 0 <= p < r@.len() ==> (#[trigger] r@[p]) < keys.len(),
{
    let nx = x.len();
    let ny = y.len();
    let nk = off.len();
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < nx || j < ny
        invariant
            offs_ok(bytes@, off@, keys), nx == x@.len(), ny == y@.len(), i <= nx, j <= ny, nk == off@.len(),
            forall|p: int| 0 <= p < x@.len() ==> (#[trigger] x@[p]) < keys.len(),
            forall|p: int| 0 <= p < y@.len() ==> (#[trigger] y@[p]) < keys.len(),
            forall|p: int| 0 <= p < r@.len() ==> (#[trigger] r@[p]) < keys.len(),
        decreases nx + ny - i - j,
    {
        let take_x = if i < nx && j < ny {
            let xi = x[i];
            let yj = y[j];
            proof {
                assert(xi < keys.len() && yj < keys.len());
                assert(off@[xi as int] <= off@[xi + 1] <= bytes@.len());
                assert(off@[yj as int] <= off@[yj + 1] <= bytes@.len());
            }
            lex_cmp_exec(bytes, off[xi], off[xi + 1], bytes, off[yj], off[yj + 1]) < 0
        } else {
            i < nx
        };
        let ghost r0 = r@;
        if take_x {
            r.push(x[i]);
            i = i + 1;
        } else {
            r.push(y[j]);
            j = j + 1;
        }
        proof {
            assert forall|p: int| 0 <= p < r@.len() implies (#[trigger] r@[p]) < keys.len() by {
                if p < r0.len() { assert(r@[p] == r0[p]); }
            }
        }
    }
    r
}

/// Splitters for `np` pieces, in strictly increasing text order: samples of every run, merged, then every
/// `k`-th sample that is above the previous splitter.
fn splitters(bytes: &Vec<u8>, off: &Vec<usize>, runs: &Vec<Vec<usize>>, k: usize, np: usize, Ghost(keys): Ghost<Seq<Seq<u8>>>)
    -> (sp: Vec<usize>)
    requires
        offs_ok(bytes@, off@, keys), k >= 1,
        forall|r: int, p: int| 0 <= r < runs@.len() && 0 <= p < runs@[r]@.len() ==> (#[trigger] runs@[r]@[p]) < keys.len(),
    ensures
        sorted_ord(keys, sp@), forall|i: int| 0 <= i < sp@.len() ==> (#[trigger] sp@[i]) < keys.len(), sp@.len() < np || np < 2,
{
    // Samples: `k` evenly spaced entries of every run.
    let nr = runs.len();
    let mut lists: Vec<Vec<usize>> = Vec::new();
    let mut r: usize = 0;
    while r < nr
        invariant
            nr == runs@.len(), r <= nr, k >= 1,
            forall|r2: int, p: int| 0 <= r2 < runs@.len() && 0 <= p < runs@[r2]@.len() ==> (#[trigger] runs@[r2]@[p]) < keys.len(),
            forall|q: int, p: int| 0 <= q < lists@.len() && 0 <= p < lists@[q]@.len() ==> (#[trigger] lists@[q]@[p]) < keys.len(),
        decreases nr - r,
    {
        let run = &runs[r];
        let len = run.len();
        let mut s: Vec<usize> = Vec::new();
        let step = if len / k >= 1 { len / k } else { 1 };
        let mut p: usize = step / 2;
        while p < len
            invariant
                r < nr, nr == runs@.len(), len == run@.len(), step >= 1, run == runs@[r as int],
                forall|x: int| 0 <= x < run@.len() ==> (#[trigger] run@[x]) < keys.len(),
                forall|x: int| 0 <= x < s@.len() ==> (#[trigger] s@[x]) < keys.len(),
            decreases len - p,
        {
            proof { assert(run@[p as int] < keys.len()); }
            s.push(run[p]);
            p = if step <= len - p { p + step } else { len };
        }
        let ghost l0 = lists@;
        lists.push(s);
        proof {
            assert forall|q: int, x: int| 0 <= q < lists@.len() && 0 <= x < lists@[q]@.len() implies (#[trigger] lists@[q]@[x]) < keys.len() by {
                if q < l0.len() { assert(lists@[q] == l0[q]); }
            }
        }
        r = r + 1;
    }
    // Merged pairwise.
    while lists.len() > 1
        invariant
            offs_ok(bytes@, off@, keys),
            forall|q: int, p: int| 0 <= q < lists@.len() && 0 <= p < lists@[q]@.len() ==> (#[trigger] lists@[q]@[p]) < keys.len(),
        decreases lists@.len(),
    {
        let ghost lv = lists@;
        let mut outs: Vec<Vec<usize>> = Vec::new();
        while lists.len() >= 2
            invariant
                offs_ok(bytes@, off@, keys), lists@.len() <= lv.len(), lv.len() >= 2,
                outs@.len() + (lists@.len() + 1) / 2 <= (lv.len() + 1) / 2,
                forall|q: int, p: int| 0 <= q < lists@.len() && 0 <= p < lists@[q]@.len() ==> (#[trigger] lists@[q]@[p]) < keys.len(),
                forall|q: int, p: int| 0 <= q < outs@.len() && 0 <= p < outs@[q]@.len() ==> (#[trigger] outs@[q]@[p]) < keys.len(),
            decreases lists@.len(),
        {
            let ghost l0 = lists@;
            let x = lists.remove(0);
            let y = lists.remove(0);
            proof {
                assert(x == l0[0] && y == l0[1]);
                assert forall|q: int, p: int| 0 <= q < lists@.len() && 0 <= p < lists@[q]@.len() implies (#[trigger] lists@[q]@[p]) < keys.len() by {
                    assert(lists@[q] == l0[q + 2]);
                }
                assert forall|p: int| 0 <= p < x@.len() implies (#[trigger] x@[p]) < keys.len() by { assert(l0[0]@[p] < keys.len()); }
                assert forall|p: int| 0 <= p < y@.len() implies (#[trigger] y@[p]) < keys.len() by { assert(l0[1]@[p] < keys.len()); }
            }
            let z = merge_plain(bytes, off, &x, &y, Ghost(keys));
            let ghost o0 = outs@;
            outs.push(z);
            proof {
                assert forall|q: int, p: int| 0 <= q < outs@.len() && 0 <= p < outs@[q]@.len() implies (#[trigger] outs@[q]@[p]) < keys.len() by {
                    if q < o0.len() { assert(outs@[q] == o0[q]); }
                }
            }
        }
        if lists.len() == 1 {
            let ghost l0 = lists@;
            let last = lists.remove(0);
            let ghost o0 = outs@;
            outs.push(last);
            proof {
                assert forall|q: int, p: int| 0 <= q < outs@.len() && 0 <= p < outs@[q]@.len() implies (#[trigger] outs@[q]@[p]) < keys.len() by {
                    if q < o0.len() { assert(outs@[q] == o0[q]); } else { assert(outs@[q] == l0[0]); }
                }
            }
        }
        lists = outs;
    }
    let mut sp: Vec<usize> = Vec::new();
    if lists.len() == 0 || np < 2 {
        return sp;
    }
    let all = lists.remove(0);
    let na = all.len();
    let nk = off.len();
    let gap = if na / np >= 1 { na / np } else { 1 };
    let mut p: usize = gap;
    let mut c: usize = 1;
    proof {
        assert forall|x: int| 0 <= x < all@.len() implies (#[trigger] all@[x]) < keys.len() by {}
    }
    while p < na && c < np
        invariant
            offs_ok(bytes@, off@, keys), na == all@.len(), gap >= 1, nk == off@.len(),
            forall|x: int| 0 <= x < all@.len() ==> (#[trigger] all@[x]) < keys.len(),
            sorted_ord(keys, sp@), forall|i: int| 0 <= i < sp@.len() ==> (#[trigger] sp@[i]) < keys.len(),
            1 <= c, sp@.len() < c, c <= np,
        decreases na - p,
    {
        let v = all[p];
        proof { assert(v < keys.len()); assert(off@[v as int] <= off@[v + 1] <= bytes@.len()); }
        let above = if sp.len() == 0 {
            true
        } else {
            let w = sp[sp.len() - 1];
            proof { assert(w < keys.len()); assert(off@[w as int] <= off@[w + 1] <= bytes@.len()); }
            lex_cmp_exec(bytes, off[w], off[w + 1], bytes, off[v], off[v + 1]) < 0
        };
        if above {
            let ghost s0 = sp@;
            proof { lemma_push_sorted(keys, s0, v); }
            sp.push(v);
            proof {
                assert forall|i: int| 0 <= i < sp@.len() implies (#[trigger] sp@[i]) < keys.len() by {
                    if i < s0.len() { assert(sp@[i] == s0[i]); }
                }
            }
        }
        c = c + 1;
        p = if gap <= na - p { p + gap } else { na };
    }
    sp
}

/// A list without repeated positions, of the positions `0..n` exactly, has length `n`.
proof fn lemma_len_listed(keys: Seq<Seq<u8>>, ord: Seq<usize>, n: int)
    requires
        sorted_ord(keys, ord), 0 <= n,
        forall|p: int| 0 <= p < ord.len() ==> 0 <= #[trigger] ord[p] < n,
        forall|z: int| 0 <= z < n ==> #[trigger] in_ord(ord, z),
    ensures ord.len() == n,
{
    let s = ord.map_values(|v: usize| v as int);
    assert forall|p: int, q: int| 0 <= p < s.len() && 0 <= q < s.len() && p != q implies s[p] != s[q] by {
        if p < q {
            assert(text_lt(keys[ord[p] as int], keys[ord[q] as int]));
            if ord[p] == ord[q] { lemma_lt_asym(keys[ord[p] as int], keys[ord[p] as int]); }
        } else {
            assert(text_lt(keys[ord[q] as int], keys[ord[p] as int]));
            if ord[p] == ord[q] { lemma_lt_asym(keys[ord[p] as int], keys[ord[p] as int]); }
        }
    }
    assert(s.no_duplicates());
    s.unique_seq_to_set();
    assert forall|z: int| #[trigger] s.to_set().contains(z) == set_int_range(0, n).contains(z) by {
        vstd::set_lib::lemma_int_range(0, n);
        if 0 <= z < n {
            assert(in_ord(ord, z));
            let p = choose|p: int| 0 <= p < ord.len() && #[trigger] ord[p] == z;
            assert(s[p] == z);
            assert(s.contains(z));
        }
        if s.contains(z) {
            let p = choose|p: int| 0 <= p < s.len() && s[p] == z;
            assert(s[p] == ord[p] as int);
        }
    }
    assert(s.to_set() =~= set_int_range(0, n));
    vstd::set_lib::lemma_int_range(0, n);
}

/// The pieces, one after the other: all positions in text order.
fn concat_pieces(pieces: Vec<Vec<usize>>, Ghost(keys): Ghost<Seq<Seq<u8>>>, Ghost(sp): Ghost<Seq<usize>>) -> (r: Vec<usize>)
    requires
        sorted_ord(keys, sp), forall|i: int| 0 <= i < sp.len() ==> (#[trigger] sp[i]) < keys.len(),
        pieces@.len() == sp.len() + 1,
        forall|j: int| 0 <= j < pieces@.len() ==> sorted_ord(keys, (#[trigger] pieces@[j])@)
            && perm_in(pieces@[j]@, 0, keys.len() as int, piece_f(keys, sp, j)),
    ensures sorted_ord(keys, r@), perm_of(r@, 0, keys.len() as int),
{
    let ghost n = keys.len() as int;
    let ghost pv = pieces@;
    let np = pieces.len();
    let mut pieces = pieces;
    let mut r: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < np
        invariant
            np == pv.len(), np == sp.len() + 1, j <= np, pieces@ == pv.skip(j as int), n == keys.len(),
            sorted_ord(keys, sp), forall|i: int| 0 <= i < sp.len() ==> (#[trigger] sp[i]) < keys.len(),
            forall|x: int| 0 <= x < pv.len() ==> sorted_ord(keys, (#[trigger] pv[x])@)
                && perm_in(pv[x]@, 0, n, piece_f(keys, sp, x)),
            sorted_ord(keys, r@), j == 0 ==> r@.len() == 0,
            forall|p: int| 0 <= p < r@.len() ==> 0 <= #[trigger] r@[p] < n,
            j > 0 && j < np ==> forall|p: int| 0 <= p < r@.len() ==> text_lt(keys[#[trigger] r@[p] as int], keys[sp[j - 1] as int]),
            forall|x: int, z: int| 0 <= x < j && 0 <= z < n && #[trigger] in_piece(keys, sp, x, z) ==> in_ord(r@, z),
        decreases np - j,
    {
        let mut pc = pieces.remove(0);
        let ghost r0 = r@;
        let ghost c = pc@;
        proof {
            assert(pc == pv[j as int]);
            assert(pv.skip(j as int).remove(0) =~= pv.skip(j + 1));
            assert(perm_in(c, 0, n, piece_f(keys, sp, j as int)));
        }
        r.append(&mut pc);
        proof {
            assert(r@ == r0 + c);
            assert forall|p: int, q: int| 0 <= p < q < r@.len() implies text_lt(keys[r@[p] as int], keys[r@[q] as int]) by {
                if q < r0.len() {
                    assert(r@[p] == r0[p] && r@[q] == r0[q]);
                } else if p >= r0.len() {
                    assert(r@[p] == c[p - r0.len()] && r@[q] == c[q - r0.len()]);
                } else {
                    assert(r@[p] == r0[p] && r@[q] == c[q - r0.len()]);
                    let w = c[q - r0.len()] as int;
                    assert(piece_f(keys, sp, j as int)(w));
                    assert(in_piece(keys, sp, j as int, w));
                    assert(j > 0);
                    lemma_lt_le(keys[r0[p] as int], keys[sp[j - 1] as int], keys[w]);
                }
            }
            assert forall|p: int| 0 <= p < r@.len() implies 0 <= #[trigger] r@[p] < n by {
                if p < r0.len() { assert(r@[p] == r0[p]); } else { assert(r@[p] == c[p - r0.len()]); }
            }
            if j + 1 < np {
                assert forall|p: int| 0 <= p < r@.len() implies text_lt(keys[#[trigger] r@[p] as int], keys[sp[j as int] as int]) by {
                    if p < r0.len() {
                        assert(r@[p] == r0[p]);
                        if j > 0 {
                            assert(text_lt(keys[sp[j - 1] as int], keys[sp[j as int] as int]));
                            lemma_lt_lt(keys[r0[p] as int], keys[sp[j - 1] as int], keys[sp[j as int] as int]);
                        }
                    } else {
                        let w = c[p - r0.len()] as int;
                        assert(r@[p] == w);
                        assert(piece_f(keys, sp, j as int)(w));
                        assert(in_piece(keys, sp, j as int, w));
                    }
                }
            }
            assert forall|x: int, z: int| 0 <= x < j + 1 && 0 <= z < n && #[trigger] in_piece(keys, sp, x, z) implies in_ord(r@, z) by {
                if x < j {
                    assert(in_ord(r0, z));
                    let p = choose|p: int| 0 <= p < r0.len() && #[trigger] r0[p] == z;
                    assert(r@[p] == r0[p]);
                } else {
                    assert(piece_f(keys, sp, j as int)(z));
                    assert(in_ord(c, z));
                    let p = choose|p: int| 0 <= p < c.len() && #[trigger] c[p] == z;
                    assert(r@[r0.len() + p] == c[p]);
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|z: int| 0 <= z < n implies #[trigger] in_ord(r@, z) by {
            let x = lemma_piece_of(keys, sp, z, 0);
            assert(in_piece(keys, sp, x, z));
        }
        lemma_len_listed(keys, r@, n);
    }
    r
}

/// The runs are sorted lists of the positions of their ranges.
pub open spec fn runs_ok(keys: Seq<Seq<u8>>, runs: Seq<Vec<usize>>, rg: Seq<(usize, usize)>, n: int) -> bool {
    &&& covers(rg, n) && runs.len() == rg.len()
    &&& forall|k: int| 0 <= k < runs.len() ==> sorted_ord(keys, (#[trigger] runs[k])@) && perm_of(runs[k]@, rg[k].0 as int, rg[k].1 as int)
}

/// All positions in text order: tasks sort ranges, then rounds of tasks merge adjacent runs pairwise.
pub fn par_sort_ord(bytes: &Arc<Vec<u8>>, off: &Arc<Vec<usize>>, Ghost(keys): Ghost<Seq<Seq<u8>>>, workers: usize, dispatch: &mut Dispatch)
    -> (r: Vec<usize>)
    requires offs_ok(bytes@, off@, keys), distinct_texts(keys), keys.len() >= 1, 1 <= workers,
    ensures sorted_ord(keys, r@), perm_of(r@, 0, keys.len() as int),
{
    let n = off.len() - 1;
    let bytes = bytes.clone();
    let off = off.clone();
    let rg = split_ranges(n, workers);
    let mut tasks: Vec<SortTask> = Vec::new();
    let mut t: usize = 0;
    while t < rg.len()
        invariant
            covers(rg@, n as int), n == keys.len(), t <= rg@.len(), tasks@.len() == t,
            offs_ok(bytes@, off@, keys), distinct_texts(keys),
            forall|x: int| 0 <= x < t ==> (#[trigger] tasks@[x]).lo == rg@[x].0 && tasks@[x].hi == rg@[x].1 && tasks@[x].pre()
                && tasks@[x].keys@ == keys,
        decreases rg@.len() - t,
    {
        proof { lemma_in_bounds(rg@, n as int, t as int); }
        tasks.push(SortTask { lo: rg[t].0, hi: rg[t].1, bytes: bytes.clone(), off: off.clone(), keys: Ghost(keys) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let mut runs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return sort_ord(&bytes, &off, 0, n, Ghost(keys)); },
    };
    let mut rg = rg;
    proof {
        assert forall|k: int| 0 <= k < runs@.len() implies sorted_ord(keys, (#[trigger] runs@[k])@)
            && perm_of(runs@[k]@, rg@[k].0 as int, rg@[k].1 as int) by {
            assert(tv[k].post(runs@[k]));
        }
    }
    if runs.len() == 1 {
        proof {
            assert(rg@[0].0 == 0 && rg@[0].1 == n);
        }
        return runs.remove(0);
    }
    // Splitters from samples of the runs, then one task per piece merges the slices of every run in it.
    proof {
        assert forall|r: int, p: int| 0 <= r < runs@.len() && 0 <= p < runs@[r]@.len() implies (#[trigger] runs@[r]@[p]) < keys.len() by {
            lemma_in_bounds(rg@, n as int, r);
        }
    }
    // About four pieces per run, so that unequal pieces still spread over the workers.
    let np = if runs.len() <= usize::MAX / 4 { 4 * runs.len() } else { runs.len() };
    let sp = splitters(&bytes, &off, &runs, 64, np, Ghost(keys));
    let ghost spv = sp@;
    proof { assert(sp@.len() < np); }
    let runs = Arc::new(runs);
    let rga = Arc::new(rg);
    let sp = Arc::new(sp);
    let mut pt: Vec<PieceTask> = Vec::new();
    let mut j: usize = 0;
    while j <= sp.len()
        invariant
            j <= sp@.len() + 1, pt@.len() == j, spv == sp@, offs_ok(bytes@, off@, keys), distinct_texts(keys), sp@.len() < np,
            runs_ok(keys, runs@, rga@, n as int), n == keys.len(), forall|i: int| 0 <= i < sp@.len() ==> (#[trigger] sp@[i]) < keys.len(),
            forall|x: int| 0 <= x < j ==> (#[trigger] pt@[x]).pre() && pt@[x].j == x && pt@[x].sp@ == spv && pt@[x].keys@ == keys,
        decreases sp@.len() + 1 - j,
    {
        pt.push(PieceTask { j, runs: runs.clone(), rg: rga.clone(), sp: sp.clone(), bytes: bytes.clone(), off: off.clone(),
            keys: Ghost(keys) });
        j = j + 1;
    }
    let ghost tv = pt@;
    let pieces = match fork_join(dispatch, pt) {
        Ok(o) => o,
        Err(_) => { return sort_ord(&bytes, &off, 0, n, Ghost(keys)); },
    };
    proof {
        assert forall|x: int| 0 <= x < pieces@.len() implies sorted_ord(keys, (#[trigger] pieces@[x])@)
            && perm_in(pieces@[x]@, 0, keys.len() as int, piece_f(keys, spv, x)) by {
            assert(tv[x].post(pieces@[x]));
        }
    }
    concat_pieces(pieces, Ghost(keys), Ghost(spv))
}

} // verus!
