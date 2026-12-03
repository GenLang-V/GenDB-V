//! The general `LIKE` path, in parallel, for the patterns that the character-id matchers do not take (a dangling
//! escape, more than `MAX_ALPHA` distinct non-ASCII literal characters, more than 0xFFFF tokens): the verified
//! `LIKE` per row, in tasks over row ranges.
//! - Without a dangling escape `LIKE` never fails (`lemma_gen`), so a task tests a row only when it has the requested
//!   size and its type has at least `nl` bytes, `nl` the pattern's tokens other than `%` (each takes one character,
//!   of at least one byte): the cost is one size test per row, and the `LIKE` only for rows that can match.
//! - With a dangling escape the value may be the first row's `LIKE` error: every row is tested in row order, each
//!   task stops at its first error, and the merge takes the first task (in row order) that stopped.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::exec::value::*;
use crate::exec::chars::chars_exec;
use crate::exec::fns::like::{ETok, like_tokens_exec, like_value_exec, view_toks, view_tok};
use crate::bridge::fns::like::{no_dangling, lemma_like_mt_std};
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::model::*;
use crate::agent::sem_ast::backslash;
use crate::agent::sem_outer::{like_res, part_ok, lemma_like_res};
use crate::agent::sem_plan::qual_key;
use crate::agent::columns::*;
use crate::agent::scan_part::{text_row, text_col_wf};
use crate::agent::topk::text_slice;
use crate::agent::pipeline::{to_vec, qkeys_ok, like_ok_all, in_keys};
use crate::agent::common::like_suffix::backslash_char;
use crate::agent::common::rounds::run_rounds;
use crate::agent::scan_like::{text_key, TCACHE};
use crate::agent::pipeline::bytes_eq;

verus! {

/// The tokens of `p` from `j` on that take a character (all but `%`).
pub open spec fn nlit(p: Seq<LikeTok>, j: int) -> int
    decreases p.len() - j,
{
    if j < 0 || j >= p.len() { 0 } else { (if p[j] is Any { 0int } else { 1int }) + nlit(p, j + 1) }
}

/// The tokens of `pat` (escape backslash).
pub open spec fn gen_toks(pat: Seq<u8>) -> Seq<LikeTok> {
    like_tokens(chars(pat), Some(backslash_char()), 0)
}

/// `pat` has no dangling escape and `nl` tokens that take a character.
pub open spec fn gen_ok(pat: Seq<u8>, nl: int) -> bool {
    no_dangling(gen_toks(pat)) && nlit(gen_toks(pat), 0) == nl
}

/// A text matching `p[j..]` from `i` has at least `nlit(p, j)` characters from `i`.
pub proof fn lemma_std_len(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int)
    requires like_std(t, p, i, j), 0 <= j,
    ensures t.len() - i >= nlit(p, j),
    decreases (t.len() - i) + (p.len() - j),
{
    if j < p.len() {
        match p[j] {
            LikeTok::Any => {
                if like_std(t, p, i, j + 1) {
                    lemma_std_len(t, p, i, j + 1);
                } else {
                    lemma_std_len(t, p, i + 1, j);
                }
            },
            LikeTok::Dangling => {},
            _ => { lemma_std_len(t, p, i + 1, j + 1); },
        }
    }
}

/// A text has at most as many characters as bytes.
pub proof fn lemma_chars_len(b: Seq<u8>)
    ensures chars(b).len() <= b.len(),
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_chars_len(b.drop_last());
    }
}

/// Without a dangling escape `LIKE` never fails, and a text of fewer than `nl` bytes does not match.
pub proof fn lemma_gen(s: Seq<u8>, pat: Seq<u8>, nl: int)
    requires gen_ok(pat, nl),
    ensures
        like_res(s, pat) is Ok,
        s.len() < nl ==> like_res(s, pat) == Ok::<Val, SqlError>(Val::Bool(false)),
{
    lemma_like_res(s, pat);
    assert(backslash() =~= backslash_char());
    let p = gen_toks(pat);
    lemma_like_mt_std(chars(s), p);
    if s.len() < nl {
        lemma_chars_len(s);
        if like_std(chars(s), p, 0, 0) {
            lemma_std_len(chars(s), p, 0, 0);
        }
    }
}

/// `Some(nl)` with `gen_ok(pat, nl)`, or `None` when the pattern has a dangling escape.
pub fn gen_info(pat: &[u8]) -> (r: Option<usize>)
    ensures r matches Some(nl) ==> gen_ok(pat@, nl as int),
{
    let pv = to_vec(pat);
    let pc = chars_exec(&pv);
    let mut ev: Vec<u8> = Vec::new();
    ev.push(92u8);
    assert(ev@ =~= backslash_char());
    let esc: Option<Vec<u8>> = Some(ev);
    let toks = like_tokens_exec(&pc, &esc);
    let ghost p = gen_toks(pat@);
    assert(view_toks(toks@) == p);
    assert(p.len() == toks@.len());
    let mut cnt: usize = 0;
    let mut j: usize = toks.len();
    while j > 0
        invariant
            view_toks(toks@) == p, p.len() == toks@.len(),
            j <= toks@.len(),
            cnt == nlit(p, j as int),
            cnt <= toks@.len() - j,
            forall|k: int| j <= k < p.len() ==> !(#[trigger] p[k] is Dangling),
        decreases j,
    {
        j = j - 1;
        assert(p[j as int] == view_tok(toks@[j as int]));
        match &toks[j] {
            ETok::Dangling => { return None; },
            ETok::Any => {},
            _ => { cnt = cnt + 1; },
        }
    }
    Some(cnt)
}

/// The inputs of one task: part rows `[lo, hi)`.
pub struct GenScan {
    pub sizes: &'static [i64],
    pub keys: &'static [i64],
    pub toff: &'static [i64],
    pub tbytes: &'static [u8],
    pub tlen: usize,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub target: i64,
    pub pat: &'static [u8],
    /// Test every row in order (the pattern may raise); otherwise `gen_ok(pat, nl)`.
    pub every: bool,
    pub nl: usize,
}

impl GenScan {
    pub open spec fn wf(&self) -> bool {
        &&& self.sizes@.len() == self.n
        &&& self.keys@.len() == self.n
        &&& text_col_wf(self.toff@, self.tbytes@, self.n as int)
        &&& self.tlen == self.tbytes@.len()
        &&& self.lo <= self.hi <= self.n
        &&& !self.every ==> gen_ok(self.pat@, self.nl as int)
    }

    pub open spec fn hit(&self, a: int) -> bool {
        self.sizes@[a] == self.target
            && like_res(text_row(self.toff@, self.tbytes@, a), self.pat@) == Ok::<Val, SqlError>(Val::Bool(true))
    }

    /// No row of `[lo, end)` raises.
    pub open spec fn ok_upto(&self, end: int) -> bool {
        forall|a: int| self.lo <= a < end ==> #[trigger] like_res(text_row(self.toff@, self.tbytes@, a), self.pat@) is Ok
    }

    pub open spec fn src(&self, k: i64, end: int) -> bool {
        exists|y: int| self.lo <= y < end && #[trigger] self.hit(y) && self.keys@[y] == k
    }

    /// `ks` holds keys of hit rows of `[lo, end)` only, and the key of each such row.
    pub open spec fn lists(&self, ks: Seq<i64>, end: int) -> bool {
        &&& forall|j: int| 0 <= j < ks.len() ==> #[trigger] self.src(ks[j], end)
        &&& forall|y: int| self.lo <= y < end && #[trigger] self.hit(y) ==> exists|j: int| 0 <= j < ks.len() && ks[j] == self.keys@[y]
    }
}

impl GenScan {
    /// The task's result: the keys of every hit row and no row raises, or the first row that raises.
    #[verifier::opaque]
    pub open spec fn done(&self, r: (Vec<i64>, Option<(usize, SqlError)>)) -> bool {
        match r.1 {
            None => self.lists(r.0@, self.hi as int) && self.ok_upto(self.hi as int),
            Some((a0, e)) => self.lo <= a0 < self.hi && self.ok_upto(a0 as int)
                && like_res(text_row(self.toff@, self.tbytes@, a0 as int), self.pat@) == Err::<Val, SqlError>(e),
        }
    }
}

proof fn lemma_gen_skip(s: GenScan, ks: Seq<i64>, a: int)
    requires s.lists(ks, a), s.lo <= a, !s.hit(a),
    ensures s.lists(ks, a + 1),
{
    assert forall|j: int| 0 <= j < ks.len() implies #[trigger] s.src(ks[j], a + 1) by {
        assert(s.src(ks[j], a));
        let y = choose|y: int| s.lo <= y < a && #[trigger] s.hit(y) && s.keys@[y] == ks[j];
    }
}

proof fn lemma_gen_push(s: GenScan, ks: Seq<i64>, a: int)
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

pub struct GenTask {
    pub scan: GenScan,
}

impl WorkerTask for GenTask {
    /// The keys of the hit rows, and the first row that raises (then the keys are partial).
    type Output = (Vec<i64>, Option<(usize, SqlError)>);

    open spec fn pre(&self) -> bool {
        self.scan.wf()
    }

    open spec fn post(&self, r: (Vec<i64>, Option<(usize, SqlError)>)) -> bool {
        self.scan.done(r)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.scan.lo as u64, self.scan.hi as u64)
    }

    fn run(self) -> (r: (Vec<i64>, Option<(usize, SqlError)>)) {
        self.scan.collect()
    }
}

impl GenScan {
    /// Test the rows of `[lo, hi)` in order (see the module comment).
    pub fn collect(&self) -> (r: (Vec<i64>, Option<(usize, SqlError)>))
        requires self.wf(),
        ensures self.done(r),
    {
        let pv = EVal::Text(to_vec(self.pat));
        let mut esc: Vec<u8> = Vec::new();
        esc.push(92u8);
        assert(esc@ =~= backslash());
        let ev = EVal::Text(esc);
        let mut ks: Vec<i64> = Vec::new();
        // The `LIKE` value of the last row seen per cache entry (`n`: none): a type text seen before is not
        // evaluated again (`scan_like::text_key`).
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
                pv@ == Val::Text(self.pat@),
                ev@ == Val::Text(backslash()),
                self.lists(ks@, a as int),
                self.ok_upto(a as int),
                crow@.len() == TCACHE, cres@.len() == TCACHE,
                forall|i: int| 0 <= i < TCACHE && #[trigger] crow@[i] < self.n
                    ==> like_res(text_row(self.toff@, self.tbytes@, crow@[i] as int), self.pat@) == Ok::<Val, SqlError>(Val::Bool(cres@[i])),
            decreases self.hi - a,
        {
            // Both tests without a branch between them: when the pattern is longer than the types, the one branch
            // below is almost never taken.
            let s0 = self.toff[a];
            let e0 = self.toff[a + 1];
            proof {
                assert(self.toff@[0] <= self.toff@[a as int] <= self.toff@[a + 1] <= self.toff@[self.n as int]);
                assert(text_row(self.toff@, self.tbytes@, a as int).len() == e0 - s0);
            }
            let long = (e0 - s0) as usize >= self.nl;
            let size_ok = self.sizes[a] == self.target;
            if !self.every && !(size_ok && long) {
                proof {
                    lemma_gen(text_row(self.toff@, self.tbytes@, a as int), self.pat@, self.nl as int);
                    lemma_gen_skip(*self, ks@, a as int);
                }
            } else {
                let t = text_slice(self.toff, self.tbytes, self.n, self.tlen, a);
                let key = text_key(t);
                let cr = crow[key];
                let mut same = false;
                if cr < self.n {
                    let tc = text_slice(self.toff, self.tbytes, self.n, self.tlen, cr);
                    same = bytes_eq(t, tc);
                }
                if same {
                    let h = cres[key];
                    proof {
                        assert(text_row(self.toff@, self.tbytes@, a as int) == text_row(self.toff@, self.tbytes@, cr as int));
                    }
                    if h && self.sizes[a] == self.target {
                        let ghost k0 = ks@;
                        ks.push(self.keys[a]);
                        proof { lemma_gen_push(*self, k0, a as int); }
                    } else {
                        proof { lemma_gen_skip(*self, ks@, a as int); }
                    }
                } else {
                    let tv = EVal::Text(to_vec(t));
                    let lr = like_value_exec(&tv, &pv, &ev);
                    proof {
                        lemma_like_res(t@, self.pat@);
                        assert(tv@ == Val::Text(t@));
                        assert(view_result(lr) == like_res(t@, self.pat@));
                        assert(t@ == text_row(self.toff@, self.tbytes@, a as int));
                    }
                    match lr {
                        Err(e) => {
                            proof {
                                assert(self.lo <= a < self.hi);
                                assert(self.ok_upto(a as int));
                                assert(like_res(text_row(self.toff@, self.tbytes@, a as int), self.pat@) == Err::<Val, SqlError>(e));
                            }
                            proof { reveal(GenScan::done); }
                            return (ks, Some((a, e)));
                        },
                        Ok(val) => {
                            let h = match val { EVal::Bool(bv) => bv, _ => false };
                            proof { assert(like_res(t@, self.pat@) == Ok::<Val, SqlError>(Val::Bool(h))); }
                            let ghost c0 = crow@;
                            let ghost r0 = cres@;
                            crow.set(key, a);
                            cres.set(key, h);
                            proof {
                                assert forall|i: int| 0 <= i < TCACHE && #[trigger] crow@[i] < self.n implies
                                    like_res(text_row(self.toff@, self.tbytes@, crow@[i] as int), self.pat@) == Ok::<Val, SqlError>(Val::Bool(cres@[i])) by {
                                    if i != key as int {
                                        assert(crow@[i] == c0[i] && cres@[i] == r0[i]);
                                    }
                                }
                            }
                            if h && self.sizes[a] == self.target {
                                let ghost k0 = ks@;
                                ks.push(self.keys[a]);
                                proof { lemma_gen_push(*self, k0, a as int); }
                            } else {
                                proof { lemma_gen_skip(*self, ks@, a as int); }
                            }
                        },
                    }
                }
            }
            a = a + 1;
        }
        proof { reveal(GenScan::done); }
        (ks, None)
    }
}

/// The general scan over rows `[lo, hi)`.
pub open spec fn gen_scan_of(c: Cols, v: i64, pat: &'static [u8], every: bool, nl: usize, lo: usize, hi: usize) -> GenScan {
    GenScan { sizes: c.p_sizes, keys: c.p_keys, toff: c.p_type.off, tbytes: c.p_type.bytes, tlen: c.p_type.blen, n: c.np,
        lo, hi, target: v, pat, every, nl }
}

/// `k` is the key of a hit row of `g` below `end`.
pub open spec fn gen_sourced(g: GenScan, k: i64, end: int) -> bool {
    exists|y: int| 0 <= y < end && #[trigger] g.hit(y) && g.keys@[y] == k
}

/// The merged keys list exactly the hit rows below `end`, and no row below `end` raises.
pub open spec fn merged(g: GenScan, ks: Seq<i64>, end: int) -> bool {
    &&& forall|j: int| 0 <= j < ks.len() ==> gen_sourced(g, #[trigger] ks[j], end)
    &&& forall|y: int| 0 <= y < end && #[trigger] g.hit(y) ==> in_keys(ks, g.keys@[y])
    &&& forall|y: int| 0 <= y < end ==> #[trigger] like_res(text_row(g.toff@, g.tbytes@, y), g.pat@) is Ok
}

/// A task that found no error extends the merged keys to its end.
/// A task that found no error lists its hits and no row of its range raises.
proof fn lemma_done_none(s: GenScan, got: Vec<i64>)
    requires s.done((got, None::<(usize, SqlError)>)),
    ensures s.lists(got@, s.hi as int), s.ok_upto(s.hi as int),
{
    reveal(GenScan::done);
}

proof fn lemma_merge(g: GenScan, s: GenScan, k0: Seq<i64>, gv: Seq<i64>)
    requires
        merged(g, k0, s.lo as int),
        s == (GenScan { lo: s.lo, hi: s.hi, ..g }),
        s.lo <= s.hi,
        s.lists(gv, s.hi as int), s.ok_upto(s.hi as int),
    ensures merged(g, k0 + gv, s.hi as int),
{
    let ks = k0 + gv;
    let start = s.lo as int;
    assert forall|y: int| #[trigger] s.hit(y) == g.hit(y) by {}
    assert forall|j: int| 0 <= j < ks.len() implies gen_sourced(g, #[trigger] ks[j], s.hi as int) by {
        if j < k0.len() {
            assert(ks[j] == k0[j]);
            assert(gen_sourced(g, k0[j], start));
            let y = choose|y: int| 0 <= y < start && #[trigger] g.hit(y) && g.keys@[y] == k0[j];
        } else {
            assert(ks[j] == gv[j - k0.len()]);
            assert(s.src(gv[j - k0.len()], s.hi as int));
            let y = choose|y: int| s.lo <= y < s.hi && #[trigger] s.hit(y) && s.keys@[y] == gv[j - k0.len()];
            assert(g.hit(y));
        }
    }
    assert forall|y: int| 0 <= y < s.hi && #[trigger] g.hit(y) implies in_keys(ks, g.keys@[y]) by {
        if y < start {
            assert(in_keys(k0, g.keys@[y]));
            let j = choose|j: int| 0 <= j < k0.len() && k0[j] == g.keys@[y];
            assert(ks[j] == k0[j]);
        } else {
            assert(s.hit(y));
            let j = choose|j: int| 0 <= j < gv.len() && gv[j] == s.keys@[y];
            assert(ks[k0.len() + j] == gv[j]);
        }
    }
    assert forall|y: int| 0 <= y < s.hi implies #[trigger] like_res(text_row(g.toff@, g.tbytes@, y), g.pat@) is Ok by {
        if y >= start {
            assert(like_res(text_row(s.toff@, s.tbytes@, y), s.pat@) is Ok);
        }
    }
}

/// A task that stopped at an error: no row before it raises.
proof fn lemma_merge_err(g: GenScan, s: GenScan, k0: Seq<i64>, got: Vec<i64>, a0: usize, e: SqlError)
    requires
        merged(g, k0, s.lo as int),
        s == (GenScan { lo: s.lo, hi: s.hi, ..g }),
        s.hi <= g.n,
        s.done((got, Some((a0, e)))),
    ensures
        a0 < g.n,
        like_res(text_row(g.toff@, g.tbytes@, a0 as int), g.pat@) == Err::<Val, SqlError>(e),
        forall|y: int| 0 <= y < a0 ==> #[trigger] like_res(text_row(g.toff@, g.tbytes@, y), g.pat@) is Ok,
{
    reveal(GenScan::done);
    assert forall|y: int| 0 <= y < a0 implies #[trigger] like_res(text_row(g.toff@, g.tbytes@, y), g.pat@) is Ok by {
        if y >= s.lo {
            assert(s.ok_upto(a0 as int));
            assert(like_res(text_row(s.toff@, s.tbytes@, y), s.pat@) is Ok);
        }
    }
}

/// The keys of the parts with `p_size = v AND p_type LIKE pat` for any pattern, or the first part row whose `LIKE`
/// raises; in parallel (four tasks per worker).
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub fn gen_part_keys(c: &Cols, Ghost(sv): Ghost<StoresView>, v: i64, pat: &'static [u8], workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Result<Vec<i64>, (usize, SqlError)>, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(Ok(ks)) ==> like_ok_all(sv, pat@) && qkeys_ok(sv, v as int, pat@, ks@),
        r matches Ok(Err((a0, e))) ==> a0 < part_n(sv) && like_res(p_type(sv, a0 as int), pat@) == Err::<Val, SqlError>(e)
            && forall|a: int| 0 <= a < a0 ==> #[trigger] like_res(p_type(sv, a), pat@) is Ok,
{
    let info = gen_info(pat);
    let every = info.is_none();
    let nl: usize = match info { Some(x) => x, None => 0 };
    let ghost g = gen_scan_of(*c, v, pat, every, nl, 0, c.np);
    let nt = if workers == 1 { 1 } else { workers * 4 };
    let chunk = if c.np / nt == 0 { 1 } else { c.np / nt };
    let mut tasks: Vec<GenTask> = Vec::new();
    let mut rg: Vec<(usize, usize)> = Vec::new();
    let mut lo: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv),
            !every ==> gen_ok(pat@, nl as int),
            1 <= nt <= 4 * MAX_WORKERS,
            t <= nt, lo <= c.np,
            tasks@.len() == t, rg@.len() == t,
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre()
                && tasks@[i].scan == gen_scan_of(*c, v, pat, every, nl, rg@[i].0, rg@[i].1),
            forall|i: int| 0 < i < t ==> (#[trigger] rg@[i]).0 == rg@[i - 1].1,
            forall|i: int| 0 <= i < t ==> (#[trigger] rg@[i]).0 <= rg@[i].1 <= c.np,
            t > 0 ==> rg@[0].0 == 0 && rg@[t - 1].1 == lo,
            t == 0 ==> lo == 0,
            t == nt ==> lo == c.np,
        decreases nt - t,
    {
        let hi = if t + 1 == nt { c.np } else if c.np - lo > chunk { lo + chunk } else { c.np };
        let scan = GenScan { sizes: c.p_sizes, keys: c.p_keys, toff: c.p_type.off, tbytes: c.p_type.bytes, tlen: c.p_type.blen,
            n: c.np, lo, hi, target: v, pat, every, nl };
        let ghost t0 = tasks@;
        let ghost r0 = rg@;
        tasks.push(GenTask { scan });
        rg.push((lo, hi));
        proof {
            assert forall|i: int| 0 <= i < t + 1 implies (#[trigger] tasks@[i]).pre()
                && tasks@[i].scan == gen_scan_of(*c, v, pat, every, nl, rg@[i].0, rg@[i].1) by {
                if i < t { assert(tasks@[i] == t0[i]); assert(rg@[i] == r0[i]); }
            }
            assert forall|i: int| 0 < i < t + 1 implies (#[trigger] rg@[i]).0 == rg@[i - 1].1 by {
                if i < t { assert(rg@[i] == r0[i]); assert(rg@[i - 1] == r0[i - 1]); }
            }
            assert forall|i: int| 0 <= i < t + 1 implies (#[trigger] rg@[i]).0 <= rg@[i].1 <= c.np by {
                if i < t { assert(rg@[i] == r0[i]); }
            }
        }
        lo = hi;
        t = t + 1;
    }
    let ghost tg = tasks@;
    let outs = match run_rounds(tasks, workers, dispatch) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    // Merge in row order; the first task that stopped at an error decides.
    let mut ks: Vec<i64> = Vec::new();
    let mut outs = outs;
    let ghost outs0 = outs@;
    let mut i: usize = 0;
    while i < nt
        invariant
            cols_ok(*c, sv),
            g == gen_scan_of(*c, v, pat, every, nl, 0, c.np),
            1 <= nt, i <= nt,
            outs0.len() == nt, tg.len() == nt, rg@.len() == nt,
            outs@.len() == nt - i,
            forall|q: int| 0 <= q < nt - i ==> #[trigger] outs@[q] == outs0[q + i],
            forall|q: int| 0 <= q < nt ==> #[trigger] tg[q].post(outs0[q]),
            forall|q: int| 0 <= q < nt ==> (#[trigger] tg[q]).scan == gen_scan_of(*c, v, pat, every, nl, rg@[q].0, rg@[q].1),
            forall|q: int| 0 < q < nt ==> (#[trigger] rg@[q]).0 == rg@[q - 1].1,
            rg@[0].0 == 0 && rg@[nt - 1].1 == c.np,
            forall|q: int| 0 <= q < nt ==> (#[trigger] rg@[q]).0 <= rg@[q].1 <= c.np,
            merged(g, ks@, if i == 0 { 0 } else { rg@[i - 1].1 as int }),
        decreases nt - i,
    {
        let ghost s = tg[i as int].scan;
        proof {
            assert(outs@[0] == outs0[i as int]);
            assert(tg[i as int].post(outs0[i as int]));
            if i > 0 { assert(rg@[i as int].0 == rg@[i - 1].1); }
        }
        let ghost ob = outs@;
        let (got, err) = outs.remove(0);
        proof {
            assert((got, err) == outs0[i as int]);
            assert(s.done((got, err)));
            assert forall|q: int| 0 <= q < nt - (i + 1) implies #[trigger] outs@[q] == outs0[q + i + 1] by {
                assert(outs@[q] == ob[q + 1]);
            }
        }
        match err {
            Some((a0, e)) => {
                proof {
                    lemma_merge_err(g, s, ks@, got, a0, e);
                    assert(text_row(c.p_type.off@, c.p_type.bytes@, a0 as int) == p_type(sv, a0 as int));
                    assert forall|a: int| 0 <= a < a0 implies #[trigger] like_res(p_type(sv, a), pat@) is Ok by {
                        assert(text_row(c.p_type.off@, c.p_type.bytes@, a) == p_type(sv, a));
                        assert(like_res(text_row(g.toff@, g.tbytes@, a), g.pat@) is Ok);
                    }
                }
                return Ok(Err((a0, e)));
            },
            None => {
                proof { lemma_done_none(s, got); }
            },
        }
        let ghost k0 = ks@;
        let ghost gv = got@;
        let mut got = got;
        ks.append(&mut got);
        proof {
            assert(ks@ == k0 + gv);
            lemma_merge(g, s, k0, gv);
        }
        i = i + 1;
    }
    proof {
        assert(merged(g, ks@, c.np as int));
        assert forall|a: int| 0 <= a < part_n(sv) implies #[trigger] like_res(p_type(sv, a), pat@) is Ok by {
            assert(text_row(c.p_type.off@, c.p_type.bytes@, a) == p_type(sv, a));
            assert(like_res(text_row(g.toff@, g.tbytes@, a), g.pat@) is Ok);
        }
        assert forall|y: int| 0 <= y < c.np implies #[trigger] g.hit(y) == part_ok(sv, v as int, pat@, y) by {
            assert(text_row(c.p_type.off@, c.p_type.bytes@, y) == p_type(sv, y));
        }
        assert forall|k: i64| (exists|j: int| 0 <= j < ks@.len() && #[trigger] ks@[j] == k) <==> qual_key(sv, v as int, pat@, k as int) by {
            if exists|j: int| 0 <= j < ks@.len() && #[trigger] ks@[j] == k {
                let j = choose|j: int| 0 <= j < ks@.len() && #[trigger] ks@[j] == k;
                assert(gen_sourced(g, ks@[j], c.np as int));
                let y = choose|y: int| 0 <= y < c.np && #[trigger] g.hit(y) && g.keys@[y] == ks@[j];
                assert(part_ok(sv, v as int, pat@, y));
                assert(p_keys(sv)[y] == k);
            }
            if qual_key(sv, v as int, pat@, k as int) {
                let y = choose|y: int| 0 <= y < part_n(sv) && #[trigger] p_keys(sv)[y] == k as int && part_ok(sv, v as int, pat@, y);
                assert(g.hit(y));
                assert(in_keys(ks@, c.p_keys@[y]));
                let j = choose|j: int| 0 <= j < ks@.len() && ks@[j] == c.p_keys@[y];
            }
        }
    }
    Ok(Ok(ks))
}

} // verus!
