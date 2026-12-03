//! Pass flags of a base table's rows for the index LEFT JOIN (`index_left_join`): one bit per row, in segments of `SEG`
//! rows (row `r` is bit `r % 64` of word `(r % SEG) / 64` of segment `r / SEG`), built on worker tasks in rounds of
//! at most `workers` segments. Two sources: the increasing row ids a kernel filter returned, and right-only LIKE
//! conjuncts `[NOT] (#i LIKE pattern ESCAPE escape)` where `#i` is a text column of the table and the pattern and
//! escape are literals or context values. A LIKE conjunct is matched here with `literal_like_matcher` (one ASCII test of the
//! bytes of a segment's rows, then the matcher per row; a row outside the tested range is matched with its own
//! ASCII test) and ANDed into the flags so far, so rows already failing are not matched.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::scalar::*;
use crate::spec::fns::like::like_value;
use crate::exec::ast::*;
use crate::flat_tables::TABLE_COUNT;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use std::sync::Arc;
use crate::agent::values::sql_values::*;
use crate::agent::expressions::text::like_and_substring::{LikePattern, like_pattern_wf, like_truth, like_compile, is_ascii};
use crate::agent::storage_access::base_tables::*;
use crate::agent::filters::scan_kernels::{TxtCol, txt_wf, txt_row, txt_bytes, text_row, tslice_wf, txt_bytes_exec, txt_col};
use crate::agent::expressions::row_evaluation::ev_lit;
use crate::agent::expressions::text::literal_like_matcher::{
    like_ascii_pre, ascii_fast, PrePat, pre_ok, pre_compile, hint_run, hint_ok, lemma_hint_false, find_plain, bytes_at
};
use crate::agent::expressions::compiled_expressions::lemma_like_eval_row;
use crate::agent::expressions::text::literal_like_matcher::like_range;
use crate::agent::support::bit_words::{mbit, lemma_mbit_or, lemma_mbit_zero};

verus! {

// ------------------------------------------------------------------------------------------- bits

/// Rows per segment (a power of two: divisions compile to shifts).
pub const SEG: usize = 0x10_0000;

pub open spec fn nwords(len: int) -> int {
    (len + 63) / 64
}

pub open spec fn flag_of(flags: Seq<Vec<u64>>, r: int) -> bool {
    mbit(flags[r / (SEG as int)]@[(r % (SEG as int)) / 64], r % 64)
}

pub open spec fn flag_in(flags: Seq<Vec<u64>>, r: int) -> bool {
    &&& r / (SEG as int) < flags.len()
    &&& (r % (SEG as int)) / 64 < flags[r / (SEG as int)]@.len()
}

/// The flags of rows `0 .. ps.len()` are `ps` (`has`), or every row passes.
pub open spec fn flags_ok(has: bool, flags: Seq<Vec<u64>>, ps: Seq<bool>) -> bool {
    if has {
        &&& forall|r: int| #![trigger ps[r]] 0 <= r < ps.len() ==> (ps[r] == flag_of(flags, r))
        &&& forall|r: int| #![trigger flag_in(flags, r)] 0 <= r < ps.len() ==> flag_in(flags, r)
    } else {
        forall|r: int| 0 <= r < ps.len() ==> #[trigger] ps[r]
    }
}

pub fn flag_at(has: bool, flags: &Vec<Vec<u64>>, Ghost(ps): Ghost<Seq<bool>>, r: usize) -> (b: bool)
    requires
        flags_ok(has, flags@, ps),
        r < ps.len(),
    ensures
        b == ps[r as int],
    no_unwind
{
    if has {
        proof {
            assert(ps[r as int] == flag_of(flags@, r as int));
            assert(flag_in(flags@, r as int));
        }
        let w = flags[r / SEG][(r % SEG) / 64];
        (w >> ((r % 64) as u64)) & 1u64 == 1u64
    } else {
        proof {
            assert(ps[r as int]);
        }
        true
    }
}

proof fn lemma_seg_pos(g: int, o: int)
    requires
        0 <= g,
        0 <= o < SEG,
    ensures
        (g * SEG + o) / (SEG as int) == g,
        (g * SEG + o) % (SEG as int) == o,
        (g * SEG + o) % 64 == o % 64,
{
    assert((g * SEG + o) / (SEG as int) == g) by (nonlinear_arith) requires 0 <= g, 0 <= o < SEG;
    assert((g * SEG + o) % (SEG as int) == o) by (nonlinear_arith) requires 0 <= g, 0 <= o < SEG;
    assert((g * SEG + o) % 64 == o % 64) by (nonlinear_arith) requires 0 <= g, 0 <= o < SEG;
}

pub open spec fn seg_holds(f: Seq<u64>, want: Seq<bool>, base: int, len: int) -> bool {
    &&& f.len() == nwords(len)
    &&& forall|o: int| 0 <= o < len ==> #[trigger] mbit(f[o / 64], o % 64) == want[base + o]
}

pub open spec fn seg_len(g: int, n: int) -> int {
    if n - g * SEG >= SEG { SEG as int } else { n - g * SEG }
}

proof fn lemma_seg_one(flags: Seq<Vec<u64>>, want: Seq<bool>, n: int, r: int)
    requires
        0 <= r < n,
        want.len() == n,
        n <= flags.len() * SEG,
        forall|g: int| 0 <= g < flags.len() ==> #[trigger] seg_holds(flags[g]@, want, g * SEG, seg_len(g, n)),
    ensures
        r / (SEG as int) < flags.len(),
        (r % (SEG as int)) / 64 < flags[r / (SEG as int)]@.len(),
        want[r] == flag_of(flags, r),
{
    let g = r / (SEG as int);
    let o = r % (SEG as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(r, SEG as int);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(r, SEG as int);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(r, SEG as int);
    assert(r == g * SEG + o);
    assert(g < flags.len()) by (nonlinear_arith)
        requires r == g * SEG + o, 0 <= o, r < n, n <= flags.len() * SEG, 0 <= g;
    assert(seg_holds(flags[g]@, want, g * SEG, seg_len(g, n)));
    assert(o < seg_len(g, n));
    assert(mbit(flags[g]@[o / 64], o % 64) == want[g * SEG + o]);
    assert(o / 64 < nwords(seg_len(g, n)));
    lemma_seg_pos(g, o);
}

proof fn lemma_segs_flags(flags: Seq<Vec<u64>>, want: Seq<bool>, n: int)
    requires
        0 <= n,
        want.len() == n,
        n <= flags.len() * SEG,
        forall|g: int| 0 <= g < flags.len() ==> #[trigger] seg_holds(flags[g]@, want, g * SEG, seg_len(g, n)),
    ensures
        flags_ok(true, flags, want),
{
    assert forall|r: int| #![trigger want[r]] 0 <= r < want.len() implies (want[r] == flag_of(flags, r)) by {
        lemma_seg_one(flags, want, n, r);
    }
    assert forall|r: int| #![trigger flag_in(flags, r)] 0 <= r < want.len() implies flag_in(flags, r) by {
        lemma_seg_one(flags, want, n, r);
    }
}

proof fn lemma_nseg(n: int)
    requires 0 < n,
    ensures
        n <= ((n - 1) / (SEG as int) + 1) * SEG,
        ((n - 1) / (SEG as int)) * SEG < n,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n - 1, SEG as int);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(n - 1, SEG as int);
    assert(n <= ((n - 1) / (SEG as int) + 1) * SEG) by (nonlinear_arith)
        requires n - 1 == ((n - 1) / (SEG as int)) * SEG + (n - 1) % (SEG as int), (n - 1) % (SEG as int) < SEG;
}

// ------------------------------------------------------------------------------------------- flags from row ids

/// One flag task from ids: the bits of rows `base .. base + len` from the ids at positions `ia .. ib`.
pub struct IdsFlagTask {
    pub ids: Arc<Vec<u32>>,
    pub ia: usize,
    pub ib: usize,
    pub base: usize,
    pub len: usize,
    pub f: Vec<u64>,
}

impl WorkerTask for IdsFlagTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& self.ia <= self.ib <= (*self.ids)@.len()
        &&& self.base + self.len < 0x1_0000_0000
        &&& self.len <= SEG
        &&& self.f@.len() == nwords(self.len as int)
        &&& forall|w: int| 0 <= w < self.f@.len() ==> #[trigger] self.f@[w] == 0u64
        &&& forall|k: int| self.ia <= k < self.ib ==> self.base <= #[trigger] (*self.ids)@[k] < self.base + self.len
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        &&& out@.len() == nwords(self.len as int)
        &&& forall|o: int| 0 <= o < self.len ==> #[trigger] mbit(out@[o / 64], o % 64)
            == (*self.ids)@.subrange(self.ia as int, self.ib as int).contains((self.base + o) as u32)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.base as u64, (self.base as u64).wrapping_add(self.len as u64))
    }

    fn run(self) -> (out: Vec<u64>) {
        let IdsFlagTask { ids, ia, ib, base, len, f } = self;
        let idr: &Vec<u32> = &*ids;
        let ghost s = idr@;
        let mut f = f;
        proof {
            assert forall|o: int| 0 <= o < len implies #[trigger] mbit(f@[o / 64], o % 64)
                == s.subrange(ia as int, ia as int).contains((base + o) as u32) by {
                lemma_mbit_zero((o % 64) as u64);
                assert(f@[o / 64] == 0u64);
            }
        }
        let mut k: usize = ia;
        while k < ib
            invariant
                s == idr@,
                ia <= k <= ib,
                ib <= s.len(),
                base + len < 0x1_0000_0000,
                f@.len() == nwords(len as int),
                forall|x: int| ia <= x < ib ==> base <= #[trigger] s[x] < base + len,
                forall|o: int| 0 <= o < len ==> #[trigger] mbit(f@[o / 64], o % 64)
                    == s.subrange(ia as int, k as int).contains((base + o) as u32),
            decreases ib - k,
        {
            let id = idr[k];
            let o = id as usize - base;
            let w = o / 64;
            let b = o % 64;
            let x = f[w];
            let ghost f0 = f@;
            put(&mut f, w, x | (1u64 << (b as u64)));
            proof {
                let a = s.subrange(ia as int, k as int);
                let a1 = s.subrange(ia as int, k + 1);
                assert(a1 =~= a.push(id));
                assert forall|y: int| 0 <= y < len implies #[trigger] mbit(f@[y / 64], y % 64) == a1.contains((base + y) as u32) by {
                    let u = (base + y) as u32;
                    assert(u as int == base + y);
                    if y / 64 == w as int {
                        lemma_mbit_or(x, b as u64, (y % 64) as u64);
                        assert((y % 64 == b as int) == (y == o as int));
                    } else {
                        assert(f@[y / 64] == f0[y / 64]);
                        assert(y != o as int);
                    }
                    if a1.contains(u) {
                        let v = choose|v: int| 0 <= v < a1.len() && #[trigger] a1[v] == u;
                        if v < a.len() {
                            assert(a[v] == u);
                        }
                    }
                    if a.contains(u) {
                        let v = choose|v: int| 0 <= v < a.len() && #[trigger] a[v] == u;
                        assert(a1[v] == u);
                    }
                    if y == o as int {
                        assert(a1[a.len() as int] == id);
                    }
                }
            }
            k = k + 1;
        }
        f
    }
}

/// The first position of the strictly increasing `ids` whose id is at least `v` (`ids.len()` when none).
fn lower_bound(ids: &Vec<u32>, v: usize) -> (r: usize)
    requires
        forall|i: int, j: int| 0 <= i < j < ids@.len() ==> ids@[i] < ids@[j],
    ensures
        r <= ids@.len(),
        forall|i: int| 0 <= i < r ==> (#[trigger] ids@[i] as int) < v,
        forall|i: int| r <= i < ids@.len() ==> (#[trigger] ids@[i] as int) >= v,
{
    let mut lo: usize = 0;
    let mut hi: usize = ids.len();
    while lo < hi
        invariant
            lo <= hi <= ids@.len(),
            forall|i: int, j: int| 0 <= i < j < ids@.len() ==> ids@[i] < ids@[j],
            forall|i: int| 0 <= i < lo ==> (#[trigger] ids@[i] as int) < v,
            forall|i: int| hi <= i < ids@.len() ==> (#[trigger] ids@[i] as int) >= v,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if (ids[mid] as usize) < v {
            proof {
                assert forall|i: int| 0 <= i < mid + 1 implies (#[trigger] ids@[i] as int) < v by {
                    if i < mid {
                        assert(ids@[i] < ids@[mid as int]);
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                assert forall|i: int| mid <= i < ids@.len() implies (#[trigger] ids@[i] as int) >= v by {
                    if i > mid {
                        assert(ids@[mid as int] < ids@[i]);
                    }
                }
            }
            hi = mid;
        }
    }
    lo
}

fn zero_words(n: usize) -> (v: Vec<u64>)
    ensures v@.len() == n, forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == 0u64,
{
    let v: Vec<u64> = vec![0u64; n];
    proof {
        assert forall|i: int| 0 <= i < n implies #[trigger] v@[i] == 0u64 by {
            assert(vstd::pervasive::cloned::<u64>(0u64, v@[i]));
        }
    }
    v
}

/// The flags of rows `0 .. n` from the strictly increasing ids of the passing rows, built on up to `workers` tasks
/// per round (`None`: a worker failed).
pub fn flags_from_ids(ids: Vec<u32>, n: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<Vec<u64>>>)
    requires
        forall|i: int, j: int| 0 <= i < j < ids@.len() ==> ids@[i] < ids@[j],
        forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < n,
        0 < n < 0xffff_0000,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(flags) ==> flags_ok(true, flags@, Seq::new(n as nat, |j: int| ids@.contains(j as u32))),
{
    let ghost s = ids@;
    let ghost want = Seq::new(n as nat, |j: int| s.contains(j as u32));
    let nseg = (n - 1) / SEG + 1;
    proof {
        lemma_nseg(n as int);
    }
    let ia = Arc::new(ids);
    let mut flags: Vec<Vec<u64>> = Vec::new();
    let mut q: usize = 0;
    while q < nseg
        invariant
            nseg == (n - 1) / (SEG as int) + 1,
            n <= nseg * SEG,
            q <= nseg,
            s == (*ia)@,
            0 < n < 0xffff_0000,
            1 <= workers <= MAX_WORKERS,
            want == Seq::new(n as nat, |j: int| s.contains(j as u32)),
            forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j],
            forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i] as int) < n,
            flags@.len() == q,
            forall|g: int| 0 <= g < q ==> #[trigger] seg_holds(flags@[g]@, want, g * SEG, seg_len(g, n as int)),
        decreases nseg - q,
    {
        let mut round = nseg - q;
        if round > workers {
            round = workers;
        }
        let mut tasks: Vec<IdsFlagTask> = Vec::new();
        let mut g: usize = 0;
        while g < round
            invariant
                nseg == (n - 1) / (SEG as int) + 1,
                q + round <= nseg,
                round <= workers,
                g <= round,
                s == (*ia)@,
                0 < n < 0xffff_0000,
                forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j],
                forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i] as int) < n,
                tasks@.len() == g,
                forall|x: int| 0 <= x < g ==> {
                    &&& (#[trigger] tasks@[x]).pre()
                    &&& (*tasks@[x].ids)@ == s
                    &&& tasks@[x].base == (q + x) * SEG
                    &&& tasks@[x].len == seg_len(q + x, n as int)
                    &&& forall|i: int| 0 <= i < tasks@[x].ia ==> (#[trigger] s[i] as int) < tasks@[x].base
                    &&& forall|i: int| tasks@[x].ib <= i < s.len() ==> (#[trigger] s[i] as int) >= tasks@[x].base + tasks@[x].len
                },
            decreases round - g,
        {
            let seg = q + g;
            proof {
                assert(seg <= (n - 1) / (SEG as int));
                assert(seg * SEG <= ((n - 1) / (SEG as int)) * SEG) by (nonlinear_arith) requires seg <= (n - 1) / (SEG as int);
                lemma_nseg(n as int);
            }
            let base = seg * SEG;
            let len = if n - base >= SEG { SEG } else { n - base };
            let a = lower_bound(&*ia, base);
            let b = lower_bound(&*ia, base + len);
            proof {
                if a > b {
                    assert(s[b as int] as int >= base + len);
                    assert((s[b as int] as int) < base);
                }
                assert forall|k: int| a <= k < b implies base <= #[trigger] s[k] < base + len by {}
            }
            let task = IdsFlagTask { ids: ia.clone(), ia: a, ib: b, base, len, f: zero_words((len + 63) / 64) };
            proof {
                assert(task.pre());
            }
            tasks.push(task);
            g = g + 1;
        }
        let ghost ts = tasks@;
        let outs: Vec<Vec<u64>> = if round == 1 {
            let mut tk = tasks;
            let t0 = tk.remove(0);
            let o = t0.run();
            let mut v: Vec<Vec<u64>> = Vec::new();
            v.push(o);
            v
        } else {
            match fork_join(dispatch, tasks) {
                Ok(o) => o,
                Err(_) => { return None; },
            }
        };
        let mut outs = outs;
        let mut g: usize = 0;
        let ghost f0 = flags@;
        let ghost o0 = outs@;
        while g < round
            invariant
                g <= round,
                outs@.len() == round - g,
                forall|x: int| 0 <= x < round - g ==> #[trigger] outs@[x] == o0[x + g],
                o0.len() == round,
                ts.len() == round,
                forall|x: int| 0 <= x < round ==> (#[trigger] ts[x]).post(o0[x]),
                flags@.len() == q + g,
                forall|x: int| 0 <= x < q ==> #[trigger] flags@[x] == f0[x],
                forall|x: int| 0 <= x < g ==> #[trigger] flags@[q + x] == o0[x],
            decreases round - g,
        {
            let o = outs.remove(0);
            proof {
                assert(o == o0[g as int]);
            }
            flags.push(o);
            g = g + 1;
        }
        proof {
            assert forall|gg: int| 0 <= gg < q + round implies #[trigger] seg_holds(flags@[gg]@, want, gg * SEG, seg_len(gg, n as int)) by {
                if gg >= q {
                    let x = gg - q;
                    assert(flags@[q + x] == o0[x]);
                    assert(ts[x].post(o0[x]));
                    let t = ts[x];
                    assert(t.base == gg * SEG);
                    let sub = s.subrange(t.ia as int, t.ib as int);
                    assert forall|o: int| 0 <= o < seg_len(gg, n as int) implies #[trigger] mbit(o0[x]@[o / 64], o % 64)
                        == want[gg * SEG + o] by {
                        let u = (gg * SEG + o) as u32;
                        assert(mbit(o0[x]@[o / 64], o % 64) == sub.contains((t.base + o) as u32));
                        if s.contains(u) {
                            let w = choose|w: int| 0 <= w < s.len() && #[trigger] s[w] == u;
                            assert(t.ia <= w < t.ib);
                            assert(sub[w - t.ia] == u);
                        }
                        if sub.contains(u) {
                            let w = choose|w: int| 0 <= w < sub.len() && #[trigger] sub[w] == u;
                            assert(s[w + t.ia] == u);
                        }
                    }
                } else {
                    assert(flags@[gg] == f0[gg]);
                }
            }
        }
        q = q + round;
    }
    proof {
        lemma_segs_flags(flags@, want, n as int);
    }
    Some(flags)
}

// ------------------------------------------------------------------------------------------- LIKE conjuncts

/// A right-only LIKE conjunct: the text column `txt` of the table (one row per table row), the checked pattern, and
/// `neg` for `NOT LIKE`.
pub struct LikeConj {
    pub txt: TxtCol,
    pub lp: LikePattern,
    pub neg: bool,
}

pub open spec fn like_pass(txt: TxtCol, lp: LikePattern, neg: bool, j: int) -> bool {
    like_truth(lp, txt_row(txt, j)) != neg
}

fn row_bounds(o: &'static [i64], b: &'static [u8], j: usize, Ghost(n): Ghost<nat>) -> (r: (usize, usize))
    requires tslice_wf(o, b, n), j < n,
    ensures
        r.0 <= r.1 <= b@.len(),
        text_row(o, b, j as int) == b@.subrange(r.0 as int, r.1 as int),
    no_unwind
{
    proof {
        assert(0 <= o@[0]);
        assert(o@[0] <= o@[j as int]);
        assert(o@[j as int] <= o@[j + 1]);
        assert(o@[j + 1] <= o@[o@.len() - 1]);
    }
    let base = o[0];
    let lo = (o[j] - base) as usize;
    let hi = (o[j + 1] - base) as usize;
    (lo, hi)
}

fn txt_bounds(t: &TxtCol, j: usize, Ghost(n): Ghost<nat>) -> (r: (usize, usize))
    requires txt_wf(*t, n), j < n,
    ensures
        r.0 <= r.1 <= txt_bytes(*t).len(),
        txt_row(*t, j as int) == txt_bytes(*t).subrange(r.0 as int, r.1 as int),
    no_unwind
{
    match t {
        TxtCol::Rel64(o, b) => row_bounds(o, b, j, Ghost(n)),
        TxtCol::Abs32(o, b) => {
            proof {
                assert(o@[j as int] <= o@[j + 1]);
                assert(o@[j + 1] <= b@.len());
            }
            (o[j] as usize, o[j + 1] as usize)
        },
        TxtCol::Abs64(o, b) => {
            proof {
                assert(0 <= o@[j as int] <= o@[j + 1] <= b@.len());
            }
            (o[j] as usize, o[j + 1] as usize)
        },
    }
}

proof fn lemma_ascii_sub(s: Seq<u8>, a: int, z: int, lo: int, hi: int)
    requires
        0 <= a <= lo <= hi <= z <= s.len(),
        is_ascii(s.subrange(a, z)),
    ensures
        is_ascii(s.subrange(lo, hi)),
{
    assert forall|i: int| 0 <= i < hi - lo implies #[trigger] s.subrange(lo, hi)[i] < 0x80u8 by {
        assert(s.subrange(lo, hi)[i] == s.subrange(a, z)[lo - a + i]);
    }
}

/// One LIKE flag task: the bits of rows `base .. base + len` (one segment): the prior flag of the row AND the LIKE
/// conjunct (output `(words, ok)`; `ok == false`: a row outside the ASCII fast path).
pub struct LikeFlagTask {
    pub txt: TxtCol,
    pub n: usize,
    pub lp: Arc<LikePattern>,
    pub pp: Arc<PrePat>,
    pub neg: bool,
    pub has: bool,
    pub prior: Arc<Vec<Vec<u64>>>,
    pub ps: Ghost<Seq<bool>>,
    pub base: usize,
    pub len: usize,
    pub f: Vec<u64>,
    /// The pattern run searched across the segment's bytes (`hint_run`): `scan`, its start `hq`, its length `hm`.
    pub scan: bool,
    pub hq: usize,
    pub hm: usize,
}

impl WorkerTask for LikeFlagTask {
    type Output = (Vec<u64>, bool);

    open spec fn pre(&self) -> bool {
        &&& txt_wf(self.txt, self.n as nat)
        &&& like_pattern_wf(*self.lp)
        &&& pre_ok(*self.pp, (*self.lp).pat@, (*self.lp).esc)
        &&& flags_ok(self.has, (*self.prior)@, self.ps@)
        &&& self.ps@.len() == self.n
        &&& 0 < self.len <= SEG
        &&& self.base + self.len <= self.n
        &&& self.f@.len() == nwords(self.len as int)
        &&& self.scan ==> hint_ok(*self.pp, (*self.lp).pat@, (*self.lp).esc, self.hq as int, self.hm as int)
    }

    open spec fn post(&self, out: (Vec<u64>, bool)) -> bool {
        out.1 ==> {
            &&& out.0@.len() == nwords(self.len as int)
            &&& forall|o: int| 0 <= o < self.len ==> #[trigger] mbit(out.0@[o / 64], o % 64)
                == (self.ps@[self.base + o] && like_pass(self.txt, *self.lp, self.neg, self.base + o))
        }
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.base as u64, (self.base as u64).wrapping_add(self.len as u64))
    }

    fn run(self) -> (out: (Vec<u64>, bool)) {
        let LikeFlagTask { txt, n, lp, pp, neg, has, prior, ps, base, len, f, scan, hq, hm } = self;
        let ghost psg = ps@;
        let mut f = f;
        let bytes = txt_bytes_exec(&txt);
        let pr: &Vec<Vec<u64>> = &*prior;
        let pat: &LikePattern = &*lp;
        let pre: &PrePat = &*pp;
        // One ASCII test of the bytes from the segment's first row to its last.
        let (a, _a1) = txt_bounds(&txt, base, Ghost(n as nat));
        let (_z0, z) = txt_bounds(&txt, base + len - 1, Ghost(n as nat));
        let seg_ascii = a <= z && ascii_fast(bytes, a, z);
        // The segment-wide search of the run `p[hq .. hq + hm]`: `nx` is its leftmost occurrence at or after
        // `from` (`z`: none); a row before that occurrence's end does not hold the run (the matcher's hint).
        let scan = scan && seg_ascii;
        let (w0, w1) = if scan {
            proof {
                assert(hq <= pre.ends@[hq as int] <= pat.pat@.len());
            }
            (pre.b0[hq], pre.b1[hq])
        } else {
            (0u64, 0u64)
        };
        let mut searched = false;
        let mut from: usize = a;
        let mut nx: usize = z;
        let nw = (len + 63) / 64;
        let mut w: usize = 0;
        while w < nw
            invariant
                txt_wf(txt, n as nat),
                like_pattern_wf(*pat),
                pre_ok(*pre, pat.pat@, pat.esc),
                *pat == *lp,
                pr@ == (*prior)@,
                flags_ok(has, pr@, psg),
                psg.len() == n,
                0 < len,
                base + len <= n,
                bytes@ == txt_bytes(txt),
                seg_ascii ==> a <= z <= bytes@.len() && is_ascii(bytes@.subrange(a as int, z as int)),
                scan ==> seg_ascii && hint_ok(*pre, pat.pat@, pat.esc, hq as int, hm as int) && hq + hm <= pat.pat@.len()
                    && forall|j: int| 0 <= j < hm ==> crate::agent::expressions::text::literal_like_matcher::maybe_in(w0, w1, #[trigger] pat.pat@[hq + j]),
                searched ==> scan && from <= nx <= z && (nx < z ==> nx + hm <= z)
                    && forall|x: int| from <= x < nx && x + hm <= z ==> !#[trigger] bytes_at(bytes@, x, pat.pat@, hq as int, hm as int),
                nw == nwords(len as int),
                f@.len() == nw,
                w <= nw,
                forall|o: int| 0 <= o < len && o / 64 < w ==> #[trigger] mbit(f@[o / 64], o % 64)
                    == (psg[base + o] && like_pass(txt, *pat, neg, base + o)),
            decreases nw - w,
        {
            let lo_o = w * 64;
            let hi_o = if len - lo_o < 64 { len } else { lo_o + 64 };
            let mut bits: u64 = 0;
            let mut o = lo_o;
            proof {
                assert forall|y: int| lo_o <= y < lo_o + 64 implies !#[trigger] mbit(bits, y - lo_o) by {
                    lemma_mbit_zero((y - lo_o) as u64);
                }
            }
            while o < hi_o
                invariant
                    txt_wf(txt, n as nat),
                    like_pattern_wf(*pat),
                    pre_ok(*pre, pat.pat@, pat.esc),
                        flags_ok(has, pr@, psg),
                    psg.len() == n,
                    base + len <= n,
                    bytes@ == txt_bytes(txt),
                    seg_ascii ==> a <= z <= bytes@.len() && is_ascii(bytes@.subrange(a as int, z as int)),
                    scan ==> seg_ascii && hint_ok(*pre, pat.pat@, pat.esc, hq as int, hm as int) && hq + hm <= pat.pat@.len()
                        && forall|j: int| 0 <= j < hm ==> crate::agent::expressions::text::literal_like_matcher::maybe_in(w0, w1, #[trigger] pat.pat@[hq + j]),
                    searched ==> scan && from <= nx <= z && (nx < z ==> nx + hm <= z)
                        && forall|x: int| from <= x < nx && x + hm <= z ==> !#[trigger] bytes_at(bytes@, x, pat.pat@, hq as int, hm as int),
                    lo_o == w * 64,
                    lo_o < hi_o <= len,
                    hi_o <= lo_o + 64,
                    lo_o <= o <= hi_o,
                    forall|y: int| lo_o <= y < o ==> #[trigger] mbit(bits, y - lo_o)
                        == (psg[base + y] && like_pass(txt, *pat, neg, base + y)),
                    forall|y: int| o <= y < lo_o + 64 ==> !#[trigger] mbit(bits, y - lo_o),
                decreases hi_o - o,
            {
                let r = base + o;
                let pass = flag_at(has, pr, Ghost(psg), r);
                let mut hit = false;
                if pass {
                    let (lo, hi) = txt_bounds(&txt, r, Ghost(n as nat));
                    let m = if seg_ascii && a <= lo && hi <= z {
                        proof {
                            lemma_ascii_sub(bytes@, a as int, z as int, lo as int, hi as int);
                        }
                        if scan {
                            if !searched || from > lo || nx < lo {
                                // A new search from this row's start on.
                                nx = match find_plain(bytes, a, z - a, &pat.pat, hq, hm, lo - a, z, w0, w1) {
                                    Some(k) => a + k,
                                    None => z,
                                };
                                from = lo;
                                searched = true;
                                proof {
                                    assert forall|x: int| from <= x < nx && x + hm <= z implies
                                        !#[trigger] bytes_at(bytes@, x, pat.pat@, hq as int, hm as int) by {
                                        assert(bytes_at(bytes@, a + (x - a), pat.pat@, hq as int, hm as int)
                                            == bytes_at(bytes@, x, pat.pat@, hq as int, hm as int));
                                    }
                                }
                            }
                            let hint = hi - lo < hm || nx > hi - hm;
                            if hint {
                                // The row does not hold the run: no match.
                                proof {
                                    let x = bytes@.subrange(lo as int, hi as int);
                                    assert forall|k: int| 0 <= k && k + hm <= x.len() implies
                                        !#[trigger] bytes_at(x, k, pat.pat@, hq as int, hm as int) by {
                                        assert(lo + k < nx);
                                        assert(!bytes_at(bytes@, lo + k, pat.pat@, hq as int, hm as int));
                                        if bytes_at(x, k, pat.pat@, hq as int, hm as int) {
                                            assert forall|j: int| 0 <= j < hm implies
                                                #[trigger] bytes@[lo + k + j] == pat.pat@[hq + j] by {
                                                assert(x[k + j] == bytes@[lo + k + j]);
                                            }
                                        }
                                    }
                                    lemma_hint_false(*pat, *pre, hq as int, hm as int, x);
                                }
                                Some(false)
                            } else {
                                like_ascii_pre(pat, pre, bytes, lo, hi, false, 0, 0)
                            }
                        } else {
                            like_ascii_pre(pat, pre, bytes, lo, hi, false, 0, 0)
                        }
                    } else {
                        like_range(pat, bytes, lo, hi)
                    };
                    match m {
                        Some(x) => {
                            hit = x != neg;
                        },
                        None => {
                            return (f, false);
                        },
                    }
                }
                proof {
                    assert(hit == (psg[base + o] && like_pass(txt, *pat, neg, base + o)));
                }
                let ghost b0 = bits;
                if hit {
                    bits = bits | (1u64 << ((o - lo_o) as u64));
                }
                proof {
                    assert forall|y: int| lo_o <= y < o + 1 implies #[trigger] mbit(bits, y - lo_o)
                        == (psg[base + y] && like_pass(txt, *pat, neg, base + y)) by {
                        if hit {
                            lemma_mbit_or(b0, (o - lo_o) as u64, (y - lo_o) as u64);
                        }
                    }
                    assert forall|y: int| o + 1 <= y < lo_o + 64 implies !#[trigger] mbit(bits, y - lo_o) by {
                        if hit {
                            lemma_mbit_or(b0, (o - lo_o) as u64, (y - lo_o) as u64);
                        }
                        assert(!mbit(b0, y - lo_o));
                    }
                }
                o = o + 1;
            }
            let ghost f0 = f@;
            put(&mut f, w, bits);
            proof {
                assert forall|y: int| 0 <= y < len && y / 64 < w + 1 implies #[trigger] mbit(f@[y / 64], y % 64)
                    == (psg[base + y] && like_pass(txt, *pat, neg, base + y)) by {
                    if y / 64 == w as int {
                        assert(lo_o <= y < lo_o + 64);
                        assert(y % 64 == y - lo_o);
                        assert(y < hi_o);
                    } else {
                        assert(f@[y / 64] == f0[y / 64]);
                    }
                }
            }
            w = w + 1;
        }
        proof {
            assert forall|o: int| 0 <= o < len implies #[trigger] mbit(f@[o / 64], o % 64)
                == (psg[base + o] && like_pass(txt, *pat, neg, base + o)) by {
                assert(o / 64 < nw);
            }
        }
        (f, true)
    }
}

fn txt_copy(t: &TxtCol) -> (r: TxtCol)
    ensures r == *t,
{
    match t {
        TxtCol::Rel64(o, b) => TxtCol::Rel64(*o, *b),
        TxtCol::Abs32(o, b) => TxtCol::Abs32(*o, *b),
        TxtCol::Abs64(o, b) => TxtCol::Abs64(*o, *b),
    }
}

/// The flags of rows `0 .. n`: the prior flags AND a LIKE conjunct, one task per segment in rounds of at most
/// `workers` (`None`: a row outside the ASCII fast path, or a worker failed).
pub fn like_flags(l: LikeConj, n: usize, has: bool, prior: Vec<Vec<u64>>, Ghost(ps): Ghost<Seq<bool>>, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<Vec<Vec<u64>>>)
    requires
        txt_wf(l.txt, n as nat),
        like_pattern_wf(l.lp),
        flags_ok(has, prior@, ps),
        ps.len() == n,
        0 < n < 0xffff_0000,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(flags) ==> flags_ok(true, flags@, Seq::new(n as nat, |j: int| ps[j] && like_pass(l.txt, l.lp, l.neg, j))),
{
    let ghost want = Seq::new(n as nat, |j: int| ps[j] && like_pass(l.txt, l.lp, l.neg, j));
    let nseg = (n - 1) / SEG + 1;
    proof {
        lemma_nseg(n as int);
    }
    let pa = Arc::new(prior);
    let ghost lg = l;
    let LikeConj { txt: ltxt, lp: llp, neg: lneg } = l;
    let pre = pre_compile(&llp.pat, llp.esc);
    let (scan, hq, hm) = hint_run(&pre, Ghost(llp.pat@), Ghost(llp.esc));
    let ppa = Arc::new(pre);
    let lpa = Arc::new(llp);
    let mut flags: Vec<Vec<u64>> = Vec::new();
    let mut q: usize = 0;
    while q < nseg
        invariant
            nseg == (n - 1) / (SEG as int) + 1,
            n <= nseg * SEG,
            q <= nseg,
            0 < n < 0xffff_0000,
            1 <= workers <= MAX_WORKERS,
            ltxt == lg.txt,
            lneg == lg.neg,
            txt_wf(lg.txt, n as nat),
            like_pattern_wf(*lpa),
            *lpa == lg.lp,
            pre_ok(*ppa, (*lpa).pat@, (*lpa).esc),
            scan ==> hint_ok(*ppa, (*lpa).pat@, (*lpa).esc, hq as int, hm as int),
            flags_ok(has, (*pa)@, ps),
            ps.len() == n,
            want == Seq::new(n as nat, |j: int| ps[j] && like_pass(lg.txt, lg.lp, lg.neg, j)),
            flags@.len() == q,
            forall|g: int| 0 <= g < q ==> #[trigger] seg_holds(flags@[g]@, want, g * SEG, seg_len(g, n as int)),
        decreases nseg - q,
    {
        let mut round = nseg - q;
        if round > workers {
            round = workers;
        }
        let mut tasks: Vec<LikeFlagTask> = Vec::new();
        let mut g: usize = 0;
        while g < round
            invariant
                nseg == (n - 1) / (SEG as int) + 1,
                q + round <= nseg,
                round <= workers,
                g <= round,
                0 < n < 0xffff_0000,
                ltxt == lg.txt,
                lneg == lg.neg,
                txt_wf(lg.txt, n as nat),
                like_pattern_wf(*lpa),
                *lpa == lg.lp,
                pre_ok(*ppa, (*lpa).pat@, (*lpa).esc),
                scan ==> hint_ok(*ppa, (*lpa).pat@, (*lpa).esc, hq as int, hm as int),
                    flags_ok(has, (*pa)@, ps),
                ps.len() == n,
                tasks@.len() == g,
                forall|x: int| 0 <= x < g ==> {
                    &&& (#[trigger] tasks@[x]).pre()
                    &&& tasks@[x].txt == lg.txt
                    &&& *tasks@[x].lp == lg.lp
                    &&& tasks@[x].neg == lg.neg
                    &&& tasks@[x].ps@ == ps
                    &&& tasks@[x].base == (q + x) * SEG
                    &&& tasks@[x].len == seg_len(q + x, n as int)
                },
            decreases round - g,
        {
            let seg = q + g;
            proof {
                assert(seg <= (n - 1) / (SEG as int));
                assert(seg * SEG <= ((n - 1) / (SEG as int)) * SEG) by (nonlinear_arith) requires seg <= (n - 1) / (SEG as int);
                lemma_nseg(n as int);
            }
            let base = seg * SEG;
            let len = if n - base >= SEG { SEG } else { n - base };
            let task = LikeFlagTask {
                txt: txt_copy(&ltxt),
                n,
                lp: lpa.clone(),
                pp: ppa.clone(),
                neg: lneg,
                has,
                prior: pa.clone(),
                ps: Ghost(ps),
                base,
                len,
                f: zero_words((len + 63) / 64),
                scan,
                hq,
                hm,
            };
            proof {
                assert(0 < len <= SEG);
                assert(base + len <= n);
                assert(task.f@.len() == nwords(len as int));
                assert(task.txt == lg.txt);
                assert(task.pre());
            }
            tasks.push(task);
            g = g + 1;
        }
        let nt = tasks.len();
        let ghost ts = tasks@;
        let outs: Vec<(Vec<u64>, bool)> = if nt == 1 {
            let mut tk = tasks;
            let t0 = tk.remove(0);
            let o = t0.run();
            let mut v: Vec<(Vec<u64>, bool)> = Vec::new();
            v.push(o);
            v
        } else {
            match fork_join(dispatch, tasks) {
                Ok(o) => o,
                Err(_) => { return None; },
            }
        };
        let mut outs = outs;
        let mut g: usize = 0;
        let ghost f0 = flags@;
        let ghost o0 = outs@;
        while g < nt
            invariant
                g <= nt,
                outs@.len() == nt - g,
                forall|x: int| 0 <= x < nt - g ==> #[trigger] outs@[x] == o0[x + g],
                o0.len() == nt,
                ts.len() == nt,
                forall|x: int| 0 <= x < nt ==> (#[trigger] ts[x]).post(o0[x]),
                flags@.len() == q + g,
                forall|x: int| 0 <= x < q ==> #[trigger] flags@[x] == f0[x],
                forall|x: int| #![trigger o0[x]] 0 <= x < g ==> flags@[q + x] == o0[x].0,
                forall|x: int| #![trigger o0[x]] 0 <= x < g ==> o0[x].1,
            decreases nt - g,
        {
            let ghost fl0 = flags@;
            let (o, ok) = outs.remove(0);
            proof {
                assert((o, ok) == o0[g as int]);
            }
            if !ok {
                return None;
            }
            flags.push(o);
            proof {
                assert forall|x: int| #![trigger o0[x]] 0 <= x < g + 1 implies flags@[q + x] == o0[x].0 by {
                    if x < g {
                        assert(flags@[q + x] == fl0[q + x]);
                    }
                }
                assert forall|x: int| 0 <= x < q implies #[trigger] flags@[x] == f0[x] by {
                    assert(flags@[x] == fl0[x]);
                }
            }
            g = g + 1;
        }
        proof {
            assert forall|gg: int| 0 <= gg < q + nt implies #[trigger] seg_holds(flags@[gg]@, want, gg * SEG, seg_len(gg, n as int)) by {
                if gg >= q {
                    let x = gg - q;
                    assert(flags@[q + x] == o0[x].0);
                    assert(o0[x].1);
                    assert(ts[x].post(o0[x]));
                } else {
                    assert(flags@[gg] == f0[gg]);
                }
            }
        }
        q = q + nt;
    }
    proof {
        lemma_segs_flags(flags@, want, n as int);
    }
    Some(flags)
}

// ------------------------------------------------------------------------------------------- recognizing a conjunct

#[verifier::spinoff_prover]
proof fn lemma_like_row(db: Database, row: Row, q: Pred, neg: bool, args: Seq<EExpr>, i: int, x: Seq<u8>, pv: Val, ev: Val,
    lp: LikePattern)
    requires
        args.len() == 3,
        view_expr(args[0]) == Expr::Col(i as nat),
        0 <= i < row.len(),
        row[i] == Val::Text(x),
        eval_expr(db, row, view_expr(args[1])) == Ok::<Val, SqlError>(pv),
        eval_expr(db, row, view_expr(args[2])) == Ok::<Val, SqlError>(ev),
        like_value(Val::Text(x), pv, ev) == Ok::<Val, SqlError>(Val::Bool(like_truth(lp, x))),
        q == if neg { Pred::Not(Box::new(Pred::OfBool(Expr::Call { f: ScalarFn::Like, args: view_exprs(args) }))) }
            else { Pred::OfBool(Expr::Call { f: ScalarFn::Like, args: view_exprs(args) }) },
    ensures
        (eval_pred(db, row, q) == Ok::<Truth, SqlError>(Truth::True)) == (like_truth(lp, x) != neg),
{
    assert(eval_expr(db, row, view_expr(args[0])) == Ok::<Val, SqlError>(Val::Text(x)));
    lemma_like_eval_row(db, row, args, Val::Text(x), pv, ev);
    let inner = Pred::OfBool(Expr::Call { f: ScalarFn::Like, args: view_exprs(args) });
    assert(eval_pred(db, row, inner) == Ok::<Truth, SqlError>(truth_of(like_truth(lp, x))));
    if neg {
        assert(eval_pred(db, row, q) == Ok::<Truth, SqlError>(truth_not(truth_of(like_truth(lp, x)))));
    }
}

/// A value read only from the context: a literal, or a context position (`None`: another expression).
fn ctx_const<'a>(ctx: &Vec<SVal<'a>>, e: &'a EExpr, Ghost(db): Ghost<Database>) -> (r: Option<SVal<'a>>)
    requires svals_ok(ctx@),
    ensures
        r matches Some(v) ==> forall|lrow: Row, rrow: Row|
            #[trigger] eval_expr(db, svals_view(ctx@) + lrow + rrow, view_expr(*e)) == Ok::<Val, SqlError>(v@),
{
    match e {
        EExpr::Lit(l) => ev_lit(l),
        EExpr::Col(i) => {
            if *i >= ctx.len() {
                return None;
            }
            let v = ctx[*i];
            proof {
                assert forall|lrow: Row, rrow: Row| #[trigger] eval_expr(db, svals_view(ctx@) + lrow + rrow, view_expr(*e))
                    == Ok::<Val, SqlError>(v@) by {
                    let row = svals_view(ctx@) + lrow + rrow;
                    assert(row[*i as int] == svals_view(ctx@)[*i as int]);
                }
            }
            Some(v)
        },
        _ => None,
    }
}

/// A right-only LIKE conjunct `[NOT] OfBool(LIKE(#i, pattern, escape))`: `#i` is position `nctx + wl + c` of the
/// environment row `ctx ++ lrow ++ row of table t` (column `c` of the table, a flat text column), the pattern and
/// escape are context constants with text values (`None`: another shape).
#[verifier::spinoff_prover]
pub fn like_conj<'a>(ctx: &Vec<SVal<'a>>, tabs: &Tables, p: &'a EPred, wl: usize, t: usize, Ghost(db): Ghost<Database>)
    -> (r: Option<LikeConj>)
    requires
        tables_ok(tabs, db),
        svals_ok(ctx@),
        t < TABLE_COUNT,
        0 < db.tables[t as int].len(),
    ensures
        r matches Some(l) ==> {
            &&& txt_wf(l.txt, db.tables[t as int].len())
            &&& like_pattern_wf(l.lp)
            &&& forall|j: int, lrow: Row| 0 <= j < db.tables[t as int].len() && lrow.len() == wl ==>
                (#[trigger] eval_pred(db, svals_view(ctx@) + lrow + db.tables[t as int][j], view_pred(*p))
                    == Ok::<Truth, SqlError>(Truth::True)) == like_pass(l.txt, l.lp, l.neg, j)
        },
{
    let neg = match p {
        EPred::Not(_) => true,
        _ => false,
    };
    let inner: &'a EPred = match p {
        EPred::Not(b) => b,
        _ => p,
    };
    let e: &'a EExpr = match inner {
        EPred::OfBool(e) => e,
        _ => {
            return None;
        },
    };
    let args: &'a Vec<EExpr> = match e {
        EExpr::Call { f, args } => {
            match f {
                ScalarFn::Like => {},
                _ => {
                    return None;
                },
            }
            args
        },
        _ => {
            return None;
        },
    };
    if args.len() != 3 {
        return None;
    }
    let i = match &args[0] {
        EExpr::Col(i) => *i,
        _ => {
            return None;
        },
    };
    let nctx = ctx.len();
    proof {
        assert(table_ok(tabs, db, t as int));
    }
    let wr = tabs.ncols[t];
    if i < nctx || i - nctx < wl || i - nctx - wl >= wr {
        return None;
    }
    let c = i - nctx - wl;
    let pv = ctx_const(ctx, &args[1], Ghost(db))?;
    let ev = ctx_const(ctx, &args[2], Ghost(db))?;
    let pb = match pv {
        SVal::Text(b) => b,
        _ => {
            return None;
        },
    };
    let eb = match ev {
        SVal::Text(b) => b,
        _ => {
            return None;
        },
    };
    let lp = like_compile(pb, eb)?;
    let n = tabs.rows[t];
    proof {
        assert(tcol_wf(tabs.cols@[t as int][c as int], n as int));
    }
    let txt = txt_col(&tabs.cols[t][c], Ghost(n as nat))?;
    proof {
        let cv = svals_view(ctx@);
        let callv = Expr::Call { f: ScalarFn::Like, args: view_exprs(args@) };
        assert(view_expr(*e) == callv);
        assert(view_pred(*inner) == Pred::OfBool(callv));
        let qv = if neg { Pred::Not(Box::new(Pred::OfBool(callv))) } else { Pred::OfBool(callv) };
        assert(view_pred(*p) == qv);
        assert(view_expr(args@[0]) == Expr::Col(i as nat));
        assert forall|j: int, lrow: Row| 0 <= j < db.tables[t as int].len() && lrow.len() == wl implies
            (#[trigger] eval_pred(db, cv + lrow + db.tables[t as int][j], view_pred(*p))
                == Ok::<Truth, SqlError>(Truth::True)) == like_pass(txt, lp, neg, j) by {
            let rrow = db.tables[t as int][j];
            let row = cv + lrow + rrow;
            lemma_table_row(db, t as int, j);
            assert(rrow[c as int] == tcol_value(tabs.cols@[t as int][c as int], j));
            let x = txt_row(txt, j);
            assert(row[i as int] == rrow[c as int]);
            assert(eval_expr(db, row, view_expr(args@[1])) == Ok::<Val, SqlError>(pv@));
            assert(eval_expr(db, row, view_expr(args@[2])) == Ok::<Val, SqlError>(ev@));
            lemma_like_row(db, row, qv, neg, args@, i as int, x, pv@, ev@, lp);
        }
    }
    Some(LikeConj { txt, lp, neg })
}

} // verus!
