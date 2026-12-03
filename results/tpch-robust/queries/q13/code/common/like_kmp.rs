//! Literal runs of a `LIKE` pattern for the character-level matcher (`common::like_text`): per pattern token, the
//! run of literal characters that starts there, its KMP shift table over characters and, when every character is
//! one byte, its bytes. With them the scan after a `%` compares each text character a bounded number of times, also
//! on periodic text (long runs of one character) and long literals.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::fns::like::*;
use crate::exec::fns::like::{ETok, view_toks, view_tok};
use crate::agent::common::like_shift::{Shift, shift_ok, shift_new};

verus! {

// ------------------------------------------------------------------------------------------------ literal runs

/// The `r` tokens from `j` are literals.
pub open spec fn lit_run(pv: Seq<LikeTok>, j: int, r: int) -> bool {
    &&& 0 <= j && 0 <= r && j + r <= pv.len()
    &&& forall|m: int| j <= m < j + r ==> #[trigger] pv[m] is Lit
}

/// The characters of the literal run of `r` tokens at `j`.
pub open spec fn run_view(pv: Seq<LikeTok>, j: int, r: int) -> Seq<Seq<u8>> {
    Seq::new(r as nat, |m: int| pv[j + m]->Lit_0)
}

/// Characters `k .. k + h` of the text are the run's first `h` characters.
pub open spec fn run_at(tv: Seq<Seq<u8>>, rv: Seq<Seq<u8>>, k: int, h: int) -> bool {
    forall|m: int| 0 <= m < h ==> tv[k + m] == #[trigger] rv[m]
}

/// After `h` matched characters, a shift by `s` keeps them consistent: `rv[s .. h] == rv[0 .. h - s]`.
pub open spec fn cfits(rv: Seq<Seq<u8>>, h: int, s: int) -> bool {
    forall|i: int| 0 <= i < h - s ==> #[trigger] rv[s + i] == rv[i]
}

/// The shift table of the run `rv` for its first `sh.len()` matched lengths (at most `|rv|`, the whole run
/// included): `sh[h]` (`h >= 1`) is the least shift that fits `h` matched characters (KMP).
pub open spec fn cshifts_ok(rv: Seq<Seq<u8>>, sh: Seq<usize>) -> bool {
    &&& sh.len() <= rv.len() + 1
    &&& forall|h: int| #![trigger sh[h]] 1 <= h < sh.len() ==> {
        &&& 1 <= sh[h] <= h
        &&& cfits(rv, h, sh[h] as int)
        &&& forall|t: int| 1 <= t < sh[h] ==> !#[trigger] cfits(rv, h, t)
    }
}

/// Per pattern token `j`: the length of a literal run at `j`, its shift table (complete: `runs[j] + 1` entries, or
/// shorter when it was not built) and, when every character of the run is one byte, those bytes (else fewer).
pub struct Kmp {
    pub runs: Vec<usize>,
    pub shs: Vec<Vec<usize>>,
    pub rbs: Vec<Vec<u8>>,
    /// The segment matcher (`like_shift`) for a pattern with `_` after a `%`.
    pub sa: Option<Shift>,
}

/// The run of `r` characters at `j` is the bytes `rb`, one per character.
pub open spec fn run_bytes_ok(pv: Seq<LikeTok>, j: int, r: int, rb: Seq<u8>) -> bool {
    rb.len() == r ==> forall|m: int| 0 <= m < r ==> #[trigger] run_view(pv, j, r)[m] == seq![rb[m]]
}

pub open spec fn kmp_ok(pv: Seq<LikeTok>, kp: Kmp) -> bool {
    &&& kp.runs@.len() == pv.len() && kp.shs@.len() == pv.len() && kp.rbs@.len() == pv.len()
    &&& kp.sa matches Some(sh) ==> shift_ok(pv, sh)
    &&& forall|j: int| #![trigger kp.runs@[j]] 0 <= j < pv.len() ==> {
        &&& lit_run(pv, j, kp.runs@[j] as int)
        &&& cshifts_ok(run_view(pv, j, kp.runs@[j] as int), kp.shs@[j]@)
        &&& run_bytes_ok(pv, j, kp.runs@[j] as int, kp.rbs@[j]@)
    }
}

/// The bytes of the run of `r` literal tokens at `j` when each is one byte, else fewer.
fn run_bytes(p: &Vec<ETok>, j: usize, r: usize) -> (rb: Vec<u8>)
    requires lit_run(view_toks(p@), j as int, r as int),
    ensures run_bytes_ok(view_toks(p@), j as int, r as int, rb@),
{
    let ghost pv = view_toks(p@);
    let ghost rv = run_view(pv, j as int, r as int);
    assert(pv.len() == p@.len());
    let pn = p.len();
    let mut rb: Vec<u8> = Vec::new();
    let mut m: usize = 0;
    while m < r
        invariant
            m <= r, pn == p@.len(), rb@.len() == m, lit_run(pv, j as int, r as int), pv == view_toks(p@), pv.len() == p@.len(),
            rv == run_view(pv, j as int, r as int),
            forall|m2: int| 0 <= m2 < m ==> #[trigger] rv[m2] == seq![rb@[m2]],
        decreases r - m,
    {
        assert(pv[j + m] == view_tok(p@[j + m]));
        assert(pv[j + m] is Lit);
        let one = match &p[j + m] {
            ETok::Lit(c) => {
                if c.len() == 1 {
                    let ghost rb0 = rb@;
                    rb.push(c[0]);
                    proof {
                        assert(rv[m as int] == c@);
                        assert(c@ =~= seq![c@[0]]);
                        assert forall|m2: int| 0 <= m2 < m + 1 implies #[trigger] rv[m2] == seq![rb@[m2]] by {
                            if m2 < m { assert(rb@[m2] == rb0[m2]); }
                        }
                    }
                    true
                } else {
                    false
                }
            },
            _ => false,
        };
        if !one {
            return rb;
        }
        m = m + 1;
    }
    rb
}

/// The run matches at `k`: the match from `k` is the match after it.
pub proof fn lemma_run_rest(tv: Seq<Seq<u8>>, pv: Seq<LikeTok>, k: int, j: int, r: int)
    requires lit_run(pv, j, r), 0 <= k, k + r <= tv.len(), run_at(tv, run_view(pv, j, r), k, r),
    ensures like_mt(tv, pv, k, j) == like_mt(tv, pv, k + r, j + r),
    decreases r,
{
    if r > 0 {
        let rv = run_view(pv, j, r);
        assert(pv[j] is Lit);
        assert(tv[k + 0] == rv[0]);
        assert(tv[k] == pv[j]->Lit_0);
        let rv2 = run_view(pv, j + 1, r - 1);
        assert forall|m: int| 0 <= m < r - 1 implies tv[k + 1 + m] == #[trigger] rv2[m] by {
            assert(tv[k + (m + 1)] == rv[m + 1]);
        }
        assert forall|m: int| j + 1 <= m < j + 1 + (r - 1) implies #[trigger] pv[m] is Lit by {}
        lemma_run_rest(tv, pv, k + 1, j + 1, r - 1);
    }
}

/// Character `k + i` differs from the run's character `i`: no match at `k`.
pub proof fn lemma_run_miss(tv: Seq<Seq<u8>>, pv: Seq<LikeTok>, k: int, j: int, r: int, i: int)
    requires lit_run(pv, j, r), 0 <= i < r, 0 <= k, k + i < tv.len(), tv[k + i] != run_view(pv, j, r)[i],
    ensures like_mt(tv, pv, k, j) == Ok::<LikeRes, SqlError>(LikeRes::NoMatch),
    decreases i,
{
    assert(pv[j] is Lit);
    if tv[k] == pv[j]->Lit_0 {
        assert(i > 0);
        assert(run_view(pv, j + 1, r - 1)[i - 1] == run_view(pv, j, r)[i]);
        assert forall|m: int| j + 1 <= m < j + 1 + (r - 1) implies #[trigger] pv[m] is Lit by {}
        lemma_run_miss(tv, pv, k + 1, j + 1, r - 1, i - 1);
    }
}

/// The text ends after `h < r` characters of the run at `k`: `Abort`.
pub proof fn lemma_run_short(tv: Seq<Seq<u8>>, pv: Seq<LikeTok>, k: int, j: int, r: int, h: int)
    requires lit_run(pv, j, r), 0 <= h < r, 0 <= k, k + h == tv.len(), run_at(tv, run_view(pv, j, r), k, h),
    ensures like_mt(tv, pv, k, j) == Ok::<LikeRes, SqlError>(LikeRes::Abort),
{
    let rv = run_view(pv, j, r);
    let rh = run_view(pv, j, h);
    assert forall|m: int| 0 <= m < h implies tv[k + m] == #[trigger] rh[m] by {
        assert(tv[k + m] == rv[m]);
    }
    assert forall|m: int| j <= m < j + h implies #[trigger] pv[m] is Lit by {}
    lemma_run_rest(tv, pv, k, j, h);
    assert(pv[j + h] is Lit);
}

/// Every position in `[k, k2)` gives `NoMatch`: the scan from `k` is the scan from `k2`.
pub proof fn lemma_scan_skip(tv: Seq<Seq<u8>>, pv: Seq<LikeTok>, k: int, k2: int, j: int)
    requires
        0 <= k <= k2 <= tv.len(),
        forall|x: int| k <= x < k2 ==> #[trigger] like_mt(tv, pv, x, j) == Ok::<LikeRes, SqlError>(LikeRes::NoMatch),
    ensures like_scan(tv, pv, k, j) == like_scan(tv, pv, k2, j),
    decreases k2 - k,
{
    if k < k2 {
        assert(like_mt(tv, pv, k, j) == Ok::<LikeRes, SqlError>(LikeRes::NoMatch));
        lemma_scan_skip(tv, pv, k + 1, k2, j);
    }
}

/// After `h` matched characters at `k`, the least fitting shift `s`: no match starts in `[k + 1, k + s)`, and the
/// text from `k + s` holds the run's first `h - s` characters.
pub proof fn lemma_kmp_shift(tv: Seq<Seq<u8>>, pv: Seq<LikeTok>, k: int, j: int, r: int, h: int, s: int)
    requires
        lit_run(pv, j, r), 1 <= s <= h <= r, 0 <= k, k + h <= tv.len(), run_at(tv, run_view(pv, j, r), k, h),
        cfits(run_view(pv, j, r), h, s), forall|t: int| 1 <= t < s ==> !#[trigger] cfits(run_view(pv, j, r), h, t),
    ensures
        forall|x: int| k + 1 <= x < k + s ==> #[trigger] like_mt(tv, pv, x, j) == Ok::<LikeRes, SqlError>(LikeRes::NoMatch),
        run_at(tv, run_view(pv, j, r), k + s, h - s),
{
    let rv = run_view(pv, j, r);
    assert forall|x: int| k + 1 <= x < k + s implies #[trigger] like_mt(tv, pv, x, j) == Ok::<LikeRes, SqlError>(LikeRes::NoMatch) by {
        let d = x - k;
        assert(!cfits(rv, h, d));
        let i = choose|i: int| 0 <= i < h - d && !(#[trigger] rv[d + i] == rv[i]);
        assert(tv[k + (d + i)] == rv[d + i]);
        assert(k + (d + i) == x + i);
        lemma_run_miss(tv, pv, x, j, r, i);
    }
    assert forall|m: int| 0 <= m < h - s implies tv[k + s + m] == #[trigger] rv[m] by {
        assert(tv[k + (s + m)] == rv[s + m]);
        assert(rv[s + m] == rv[m]);
    }
}

proof fn lemma_cfits_down(rv: Seq<Seq<u8>>, h: int, s: int)
    requires cfits(rv, h, s),
    ensures cfits(rv, h - 1, s),
{
    assert forall|i: int| 0 <= i < h - 1 - s implies #[trigger] rv[s + i] == rv[i] by {
        assert(rv[s + i] == rv[i]);
    }
}

proof fn lemma_cfits_up(rv: Seq<Seq<u8>>, h: int, s: int)
    requires cfits(rv, h - 1, s), 1 <= s < h <= rv.len(), rv[h - 1] == rv[h - 1 - s],
    ensures cfits(rv, h, s),
{
    assert forall|i: int| 0 <= i < h - s implies #[trigger] rv[s + i] == rv[i] by {
        if i < h - 1 - s {
            assert(rv[s + i] == rv[i]);
        }
    }
}

/// Whether two byte vectors are equal.
fn vec_eq(c: &Vec<u8>, d: &Vec<u8>) -> (r: bool)
    ensures r == (c@ == d@),
{
    if c.len() != d.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < c.len()
        invariant c@.len() == d@.len(), i <= c@.len(), forall|i2: int| 0 <= i2 < i ==> c@[i2] == d@[i2],
        decreases c@.len() - i,
    {
        if c[i] != d[i] {
            return false;
        }
        i = i + 1;
    }
    proof { assert(c@ =~= d@); }
    true
}

/// Whether the literal tokens `x` and `y` are the same character.
fn tok_eq(p: &Vec<ETok>, x: usize, y: usize) -> (r: bool)
    requires x < p@.len(), y < p@.len(), view_toks(p@)[x as int] is Lit, view_toks(p@)[y as int] is Lit,
    ensures r == (view_toks(p@)[x as int]->Lit_0 == view_toks(p@)[y as int]->Lit_0),
{
    assert(view_toks(p@)[x as int] == view_tok(p@[x as int]));
    assert(view_toks(p@)[y as int] == view_tok(p@[y as int]));
    match (&p[x], &p[y]) {
        (ETok::Lit(c), ETok::Lit(d)) => vec_eq(c, d),
        _ => false,
    }
}

/// Whether the shift `s` fits `h` matched characters of the run at `j`, and the comparisons done.
fn cfits_at(p: &Vec<ETok>, j: usize, r: usize, h: usize, s: usize) -> (res: (bool, usize))
    requires lit_run(view_toks(p@), j as int, r as int), 1 <= s <= h <= r,
    ensures res.0 == cfits(run_view(view_toks(p@), j as int, r as int), h as int, s as int), res.1 <= h,
{
    let ghost rv = run_view(view_toks(p@), j as int, r as int);
    assert(view_toks(p@).len() == p@.len());
    let pn = p.len();
    let mut i: usize = 0;
    while i < h - s
        invariant
            lit_run(view_toks(p@), j as int, r as int), 1 <= s <= h <= r, i <= h - s, rv == run_view(view_toks(p@), j as int, r as int),
            view_toks(p@).len() == p@.len(), pn == p@.len(),
            forall|i2: int| 0 <= i2 < i ==> #[trigger] rv[s + i2] == rv[i2],
        decreases h - s - i,
    {
        assert(view_toks(p@)[j + s + i] is Lit);
        assert(view_toks(p@)[j + i] is Lit);
        if !tok_eq(p, j + s + i, j + i) {
            proof {
                assert(rv[s + i] == view_toks(p@)[j + (s + i)]->Lit_0);
                assert(!(rv[s + i] == rv[i as int]));
            }
            return (false, i + 1);
        }
        i = i + 1;
    }
    (true, i)
}

/// The shift table of the run of `r` literal tokens at `j`, for as many matched lengths as about `budget`
/// comparisons allow (complete, `r + 1` entries, when they do), and the comparisons done. Entry 0 is unused.
fn cshifts_of(p: &Vec<ETok>, j: usize, r: usize, budget: usize) -> (res: (Vec<usize>, usize))
    requires lit_run(view_toks(p@), j as int, r as int), 1 <= r < usize::MAX,
    ensures cshifts_ok(run_view(view_toks(p@), j as int, r as int), res.0@),
{
    let ghost rv = run_view(view_toks(p@), j as int, r as int);
    assert(view_toks(p@).len() == p@.len());
    let pn = p.len();
    let mut sh: Vec<usize> = Vec::new();
    sh.push(1);
    let mut s: usize = 1;
    let mut h: usize = 1;
    let mut work: usize = 0;
    // `s` is the least shift that fits `h - 1` matched characters
    while h <= r && work < budget
        invariant
            1 <= h <= r + 1, 1 <= r < usize::MAX, sh@.len() == h, view_toks(p@).len() == p@.len(), pn == p@.len(), rv == run_view(view_toks(p@), j as int, r as int), rv.len() == r,
            lit_run(view_toks(p@), j as int, r as int), cshifts_ok(rv, sh@), 1 <= s <= h,
            cfits(rv, h - 1, s as int),
            forall|t: int| 1 <= t < s ==> !#[trigger] cfits(rv, h - 1, t),
        decreases r + 1 - h,
    {
        let ghost s0 = s as int;
        proof {
            assert forall|t: int| 1 <= t < s0 implies !#[trigger] cfits(rv, h as int, t) by {
                if cfits(rv, h as int, t) { lemma_cfits_down(rv, h as int, t); }
            }
        }
        let differ = if s < h {
            assert(view_toks(p@)[j + h - 1] is Lit);
            assert(view_toks(p@)[j + h - 1 - s] is Lit);
            proof {
                assert(rv[h - 1] == view_toks(p@)[j + (h - 1)]->Lit_0);
                assert(rv[h - 1 - s] == view_toks(p@)[j + (h - 1 - s)]->Lit_0);
            }
            !tok_eq(p, j + h - 1, j + h - 1 - s)
        } else {
            false
        };
        if differ {
            proof {
                let i = h - 1 - s;
                assert(!(rv[s + i] == rv[i]));
            }
            s = s + 1;
            loop
                invariant
                    1 <= s0 < s <= h <= r, r < usize::MAX, view_toks(p@).len() == p@.len(), pn == p@.len(), rv == run_view(view_toks(p@), j as int, r as int), rv.len() == r,
                    lit_run(view_toks(p@), j as int, r as int),
                    forall|t: int| 1 <= t < s ==> !#[trigger] cfits(rv, h as int, t),
                ensures
                    1 <= s <= h, cfits(rv, h as int, s as int),
                    forall|t: int| 1 <= t < s ==> !#[trigger] cfits(rv, h as int, t),
                decreases h - s,
            {
                if s == h {
                    proof {
                        assert forall|i: int| 0 <= i < h - s implies #[trigger] rv[s + i] == rv[i] by {}
                    }
                    break;
                }
                let (ok, w) = cfits_at(p, j, r, h, s);
                work = if w > usize::MAX - work { usize::MAX } else { work + w };
                if ok {
                    break;
                }
                s = s + 1;
            }
        } else {
            proof {
                if s < h {
                    lemma_cfits_up(rv, h as int, s as int);
                } else {
                    assert forall|i: int| 0 <= i < h - s implies #[trigger] rv[s + i] == rv[i] by {}
                }
            }
        }
        assert(cfits(rv, h as int, s as int));
        let ghost sh0 = sh@;
        sh.push(s);
        proof {
            assert forall|h2: int| #![trigger sh@[h2]] 1 <= h2 < sh@.len() implies {
                &&& 1 <= sh@[h2] <= h2
                &&& cfits(rv, h2, sh@[h2] as int)
                &&& forall|t: int| 1 <= t < sh@[h2] ==> !#[trigger] cfits(rv, h2, t)
            } by {
                if h2 < h { assert(sh@[h2] == sh0[h2]); }
            }
        }
        h = h + 1;
    }
    (sh, work)
}

/// Comparisons allowed for the shift tables of one pattern (beyond it, tables stay incomplete and unused).
pub const CSHIFT_WORK: usize = 1 << 24;

/// The literal runs of the pattern tokens `p` and the shift tables of the runs of at least two characters that a
/// scan can start (after a `%` or `_`).
pub fn kmp_new(p: &Vec<ETok>) -> (kp: Kmp)
    ensures kmp_ok(view_toks(p@), kp),
{
    let ghost pv = view_toks(p@);
    let n = p.len();
    let mut runs: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n == p@.len(), runs@.len() == i, forall|x: int| 0 <= x < i ==> runs@[x] == 0,
        decreases n - i,
    {
        runs.push(0);
        i = i + 1;
    }
    // from the end: a literal extends the run after it
    let mut i: usize = n;
    while i > 0
        invariant
            i <= n, n == p@.len(), pv == view_toks(p@), runs@.len() == n,
            forall|x: int| #![trigger runs@[x]] i <= x < n ==> lit_run(pv, x, runs@[x] as int),
            forall|x: int| #![trigger runs@[x]] 0 <= x < i ==> runs@[x] == 0,
        decreases i,
    {
        i = i - 1;
        assert(pv[i as int] == view_tok(p@[i as int]));
        let is_lit = match &p[i] { ETok::Lit(_) => true, _ => false };
        let v = if is_lit {
            if i + 1 < n { 1 + runs[i + 1] } else { 1 }
        } else {
            0
        };
        proof {
            if is_lit && i + 1 < n {
                assert(lit_run(pv, i + 1, runs@[i + 1] as int));
                assert forall|m: int| i <= m < i + v implies #[trigger] pv[m] is Lit by {
                    if m > i { assert(i + 1 <= m < i + 1 + runs@[i + 1]); }
                }
            }
        }
        runs[i] = v;
        proof {
            assert(lit_run(pv, i as int, runs@[i as int] as int));
        }
    }
    let mut shs: Vec<Vec<usize>> = Vec::new();
    let mut rbs: Vec<Vec<u8>> = Vec::new();
    let mut left: usize = CSHIFT_WORK;
    let mut j: usize = 0;
    while j < n
        invariant
            j <= n, n == p@.len(), pv == view_toks(p@), runs@.len() == n, shs@.len() == j, rbs@.len() == j,
            forall|x: int| #![trigger rbs@[x]] 0 <= x < j ==> run_bytes_ok(pv, x, runs@[x] as int, rbs@[x]@),
            forall|x: int| #![trigger runs@[x]] 0 <= x < n ==> lit_run(pv, x, runs@[x] as int),
            forall|x: int| #![trigger shs@[x]] 0 <= x < j ==> cshifts_ok(run_view(pv, x, runs@[x] as int), shs@[x]@),
        decreases n - j,
    {
        assert(lit_run(pv, j as int, runs@[j as int] as int));
        let starts = j == 0 || match &p[j - 1] { ETok::Lit(_) => false, _ => true };
        let sh = if starts && runs[j] >= 2 && runs[j] < usize::MAX && left > 0 {
            let (sh, w) = cshifts_of(p, j, runs[j], left);
            left = if w >= left { 0 } else { left - w };
            sh
        } else {
            Vec::new()
        };
        let rb = if starts && runs[j] >= 2 { run_bytes(p, j, runs[j]) } else { Vec::new() };
        let ghost r0 = rbs@;
        rbs.push(rb);
        proof {
            assert forall|x: int| #![trigger rbs@[x]] 0 <= x < j + 1 implies run_bytes_ok(pv, x, runs@[x] as int, rbs@[x]@) by {
                if x < j { assert(rbs@[x] == r0[x]); }
            }
        }
        let ghost s0 = shs@;
        shs.push(sh);
        proof {
            assert forall|x: int| #![trigger shs@[x]] 0 <= x < j + 1 implies cshifts_ok(run_view(pv, x, runs@[x] as int), shs@[x]@) by {
                if x < j { assert(shs@[x] == s0[x]); }
            }
        }
        j = j + 1;
    }
    let sa = shift_new(p);
    let kp = Kmp { runs, shs, rbs, sa };
    proof {
        assert forall|x: int| #![trigger kp.runs@[x]] 0 <= x < pv.len() implies {
            &&& lit_run(pv, x, kp.runs@[x] as int)
            &&& cshifts_ok(run_view(pv, x, kp.runs@[x] as int), kp.shs@[x]@)
            &&& run_bytes_ok(pv, x, kp.runs@[x] as int, kp.rbs@[x]@)
        } by {
            assert(lit_run(pv, x, runs@[x] as int));
            assert(shs@[x] == kp.shs@[x]);
            assert(rbs@[x] == kp.rbs@[x]);
            assert(run_bytes_ok(pv, x, runs@[x] as int, rbs@[x]@));
        }
    }
    kp
}

} // verus!
