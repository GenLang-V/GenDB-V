//! Helpers for the nation groups and the years: the group of every nation row (`nation_reps`: the first row with
//! its name, `answer::nrep`, by a merge sort of the rows by name, in parallel tasks from `2^14` rows on with two
//! or more workers; a pairwise scan, quadratic in the nation rows, only if the sorted order fails its check) and
//! the year of a stored day (`day_year_exec`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::datetime::civil_from_date;
use crate::spec::fns::extract::extract_field;
use crate::spec::ast::ScalarFn;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::source_check::date32_val;
use crate::exec::datetime::{civil_from_date_exec, day_bound};
use crate::link::query::{text_wf, text_at};
use crate::agent::tables::*;
use crate::agent::normal_form::*;
use crate::agent::lines::*;
use crate::agent::answer::*;
use crate::agent::columns::*;
use crate::agent::partmatch::positional;
use crate::agent::sorting::*;
use crate::agent::common::zeroed::zeros_usize;
use crate::agent::common::hindex::run_tasks;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, MAX_WORKERS};
use std::sync::Arc;
use crate::spec::text::lex_cmp;
use crate::bridge::order::{lemma_lex_cmp_antisym, lemma_lex_cmp_trans};
use crate::bridge::equality::lemma_lex_cmp_zero;

verus! {

/// The byte range of nation row `a`'s name.
pub fn nation_name(c: &Cols, a: usize, Ghost(sv): Ghost<StoresView>) -> (se: (usize, usize))
    requires cols_ok(*c, sv), a < c.nn,
    ensures se.0 <= se.1 <= c.nbytes@.len(), c.nbytes@.subrange(se.0 as int, se.1 as int) == nname(sv, a as int),
{
    let s = c.noffs[a];
    let e = c.noffs[a + 1];
    assert(0 <= s <= e <= c.nbytes@.len());
    (s as usize, e as usize)
}

/// Whether two byte ranges hold the same bytes.
pub fn bytes_eq(b: &[u8], s1: usize, e1: usize, s2: usize, e2: usize) -> (r: bool)
    requires s1 <= e1 <= b@.len(), s2 <= e2 <= b@.len(),
    ensures r == (b@.subrange(s1 as int, e1 as int) == b@.subrange(s2 as int, e2 as int)),
{
    if e1 - s1 != e2 - s2 {
        proof {
            assert(b@.subrange(s1 as int, e1 as int).len() != b@.subrange(s2 as int, e2 as int).len());
        }
        return false;
    }
    let n = e1 - s1;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == e1 - s1, n == e2 - s2, e1 <= b@.len(), e2 <= b@.len(),
            forall|j: int| 0 <= j < i ==> b@[s1 + j] == #[trigger] b@[s2 + j],
        decreases n - i,
    {
        if b[s1 + i] != b[s2 + i] {
            proof {
                assert(b@.subrange(s1 as int, e1 as int)[i as int] != b@.subrange(s2 as int, e2 as int)[i as int]);
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        assert(b@.subrange(s1 as int, e1 as int) =~= b@.subrange(s2 as int, e2 as int)) by {
            assert forall|j: int| 0 <= j < n implies b@.subrange(s1 as int, e1 as int)[j] == b@.subrange(s2 as int, e2 as int)[j] by {
                assert(b@[s1 + j] == b@[s2 + j]);
            }
        }
    }
    true
}

/// The first nation row with the name of row `a` (whose name is the bytes `sa..ea`).
fn first_same(c: &Cols, a: usize, sa: usize, ea: usize, Ghost(sv): Ghost<StoresView>) -> (r: usize)
    requires cols_ok(*c, sv), a < c.nn, sa <= ea <= c.nbytes@.len(), c.nbytes@.subrange(sa as int, ea as int) == nname(sv, a as int),
    ensures r as int == nrep(sv, a as int),
{
    let mut b: usize = 0;
    while b < a
        invariant
            b <= a, a < c.nn, cols_ok(*c, sv),
            sa <= ea <= c.nbytes@.len(), c.nbytes@.subrange(sa as int, ea as int) == nname(sv, a as int),
            rep_from(sv, a as int, b as int) == nrep(sv, a as int),
        decreases a - b,
    {
        let (sb, eb) = nation_name(c, b, Ghost(sv));
        if bytes_eq(c.nbytes, sb, eb, sa, ea) {
            return b;
        }
        b = b + 1;
    }
    a
}

/// Row `a` comes before row `b` in the order of (name, row).
pub open spec fn nrow_lt(sv: StoresView, a: int, b: int) -> bool {
    lex_cmp(nname(sv, a), nname(sv, b)) < 0 || (nname(sv, a) == nname(sv, b) && a < b)
}

proof fn lemma_nrow_lt_trans(sv: StoresView, a: int, b: int, c: int)
    requires nrow_lt(sv, a, b), nrow_lt(sv, b, c),
    ensures nrow_lt(sv, a, c),
{
    let (na, nb, nc) = (nname(sv, a), nname(sv, b), nname(sv, c));
    lemma_lex_cmp_zero(na, nb);
    lemma_lex_cmp_zero(nb, nc);
    lemma_lex_cmp_zero(na, nc);
    lemma_lex_cmp_antisym(na, nc);
    lemma_lex_cmp_antisym(na, nb);
    lemma_lex_cmp_antisym(nb, nc);
    if lex_cmp(na, nb) < 0 && lex_cmp(nb, nc) < 0 {
        lemma_lex_cmp_trans(na, nb, nc);
    }
}

/// Rows in (name, row) order at adjacent positions are in that order at any two positions.
proof fn lemma_nrow_chain(sv: StoresView, ord: Seq<usize>, p: int, q: int)
    requires
        0 <= p < q < ord.len(),
        forall|i: int| 0 < i < ord.len() ==> nrow_lt(sv, #[trigger] ord[i - 1] as int, ord[i] as int),
    ensures nrow_lt(sv, ord[p] as int, ord[q] as int),
    decreases q - p,
{
    assert(nrow_lt(sv, ord[q - 1] as int, ord[q] as int));
    if q - 1 > p {
        lemma_nrow_chain(sv, ord, p, q - 1);
        lemma_nrow_lt_trans(sv, ord[p] as int, ord[q - 1] as int, ord[q] as int);
    }
}

/// The first row of a run of equal names in (name, row) order is the first row with its name.
proof fn lemma_run_start(sv: StoresView, ord: Seq<usize>, n: int, i: int)
    requires
        perm_of(ord, n), 0 <= i < n,
        forall|x: int| 0 < x < n ==> nrow_lt(sv, #[trigger] ord[x - 1] as int, ord[x] as int),
        i > 0 ==> nname(sv, ord[i - 1] as int) != nname(sv, ord[i] as int),
    ensures nrep(sv, ord[i] as int) == ord[i] as int,
{
    let v = ord[i] as int;
    lemma_nrep(sv, v);
    let q = nrep(sv, v);
    if q < v {
        assert(holds(ord, n, q));
        let j = choose|j: int| 0 <= j < n && #[trigger] ord[j] == q;
        if j < i {
            let (nq, np, nv) = (nname(sv, q), nname(sv, ord[i - 1] as int), nname(sv, v));
            if j < i - 1 { lemma_nrow_chain(sv, ord, j, i - 1); }
            assert(nrow_lt(sv, ord[i - 1] as int, v));
            lemma_lex_cmp_zero(nq, np);
            lemma_lex_cmp_zero(np, nv);
            lemma_lex_cmp_antisym(np, nv);
            assert(nq == nv);
            assert(lex_cmp(nq, np) <= 0);
            assert(lex_cmp(np, nv) <= 0);
            assert(np == nv);
        } else {
            assert(j != i);
            lemma_nrow_chain(sv, ord, i, j);
            lemma_lex_cmp_zero(nname(sv, v), nname(sv, q));
        }
    }
}

/// The group of every nation row (the first row with its name): the rows merge-sorted by (name, row), the order
/// checked, then each run of equal names named by its first row. `O(n log n)` name comparisons. Also the rows in
/// that order (empty when the order did not check out), which orders the groups by name (`scan2::group_order`).
pub fn nation_reps(c: &Cols, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>) -> (r: (Vec<usize>, Vec<usize>))
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, c.nn > 0,
    ensures r.0@.len() == c.nn, forall|a: int| 0 <= a < c.nn ==> #[trigger] r.0@[a] as int == nrep(sv, a),
{
    let nn = c.nn;
    let ka = Arc::new(name_keys(c.noffs, c.nbytes, nn));
    // many rows: sorted in parallel by name ranges; the serial sort when that order fails its check (never)
    let mut ord = if workers > 1 && nn >= 0x4000 { name_sort_par(ka.clone(), nn, workers, dispatch) } else { Vec::new() };
    if !is_perm(&ord, nn) {
        let k = ByNameRowSub { k: ka.clone(), rows: ident_rows(nn) };
        let o2 = msort(&k, nn);
        ord = map_rows(&o2, &k.rows);
    }
    if !is_perm(&ord, nn) {
        return (nation_reps_scan(c, Ghost(sv)), Vec::new());
    }
    // adjacent rows in (name, row) order; eqp[i]: rows ord[i - 1] and ord[i] have the same name
    let mut eqp: Vec<bool> = Vec::with_capacity(nn);
    eqp.push(false);
    let mut i: usize = 1;
    while i < nn
        invariant
            1 <= i <= nn, nn == c.nn, cols_ok(*c, sv), perm_of(ord@, nn as int), eqp@.len() == i,
            forall|x: int| 0 < x < i && x < nn ==> nrow_lt(sv, #[trigger] ord@[x - 1] as int, ord@[x] as int),
            forall|x: int| 0 < x < i && x < nn ==> #[trigger] eqp@[x] == (nname(sv, ord@[x - 1] as int) == nname(sv, ord@[x] as int)),
        decreases nn - i,
    {
        let (a, b) = (ord[i - 1], ord[i]);
        let (sa, ea) = nation_name(c, a, Ghost(sv));
        let (sb, eb) = nation_name(c, b, Ghost(sv));
        let cmp = lex_cmp_range(c.nbytes, sa, ea, sb, eb);
        proof { lemma_lex_cmp_zero(nname(sv, a as int), nname(sv, b as int)); }
        if !(cmp < 0 || (cmp == 0 && a < b)) {
            return (nation_reps_scan(c, Ghost(sv)), Vec::new());
        }
        eqp.push(cmp == 0);
        i = i + 1;
    }
    // runs of equal names
    let mut reps: Vec<usize> = zeros_usize(nn);
    let mut r: usize = 0;
    let mut i: usize = 0;
    while i < nn
        invariant
            i <= nn, nn == c.nn, cols_ok(*c, sv), perm_of(ord@, nn as int), reps@.len() == nn,
            forall|x: int| 0 < x < nn ==> nrow_lt(sv, #[trigger] ord@[x - 1] as int, ord@[x] as int),
            forall|j: int| 0 <= j < i ==> #[trigger] reps@[ord@[j] as int] as int == nrep(sv, ord@[j] as int),
            i > 0 ==> r as int == nrep(sv, ord@[i - 1] as int),
            eqp@.len() == nn,
            forall|x: int| 0 < x < nn ==> #[trigger] eqp@[x] == (nname(sv, ord@[x - 1] as int) == nname(sv, ord@[x] as int)),
        decreases nn - i,
    {
        let v = ord[i];
        let same = i > 0 && eqp[i];
        proof {
            if i > 0 { assert(eqp@[i as int] == (nname(sv, ord@[i - 1] as int) == nname(sv, ord@[i as int] as int))); }
        }
        if same {
            proof { lemma_nrep_eq(sv, ord@[i - 1] as int, v as int); }
        } else {
            proof { lemma_run_start(sv, ord@, nn as int, i as int); }
            r = v;
        }
        let ghost reps0 = reps@;
        reps.set(v, r);
        proof {
            assert forall|j: int| 0 <= j < i + 1 implies #[trigger] reps@[ord@[j] as int] as int == nrep(sv, ord@[j] as int) by {
                if j < i { assert(ord@[j] != ord@[i as int]); assert(reps@[ord@[j] as int] == reps0[ord@[j] as int]); }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|a: int| 0 <= a < nn implies #[trigger] reps@[a] as int == nrep(sv, a) by {
            assert(holds(ord@, nn as int, a));
            let j = choose|j: int| 0 <= j < nn && #[trigger] ord@[j] == a;
            assert(reps@[ord@[j] as int] as int == nrep(sv, ord@[j] as int));
        }
    }
    (reps, ord)
}

/// The rows `0..n`.
fn ident_rows(n: usize) -> (r: Vec<usize>)
    ensures r@.len() == n,
{
    let mut r: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, r@.len() == i,
        decreases n - i,
    {
        r.push(i);
        i = i + 1;
    }
    r
}

/// `rows[o[x]]` for each position `x` (0 for an index out of range).
fn map_rows(o: &Vec<usize>, rows: &Vec<usize>) -> (r: Vec<usize>)
    ensures r@.len() == o@.len(),
{
    let m = o.len();
    let mut r: Vec<usize> = Vec::with_capacity(m);
    let mut x: usize = 0;
    while x < m
        invariant x <= m, m == o@.len(), r@.len() == x,
        decreases m - x,
    {
        let j = o[x];
        r.push(if j < rows.len() { rows[j] } else { 0 });
        x = x + 1;
    }
    r
}

/// Rows `lo..hi` sorted by (name, row).
pub struct NSortTask {
    pub k: Arc<NameKeys>,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for NSortTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool { true }

    open spec fn post(&self, out: Vec<usize>) -> bool { true }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<usize>) {
        let mut rows: Vec<usize> = Vec::new();
        let mut r: usize = self.lo;
        while r < self.hi
            decreases self.hi - r,
        {
            rows.push(r);
            r = r + 1;
        }
        let m = rows.len();
        let s = ByNameRowSub { k: self.k.clone(), rows };
        let o = msort(&s, m);
        map_rows(&o, &s.rows)
    }
}

/// Two lists of rows, each sorted by (name, row), merged.
pub struct NMergeTask {
    pub k: Arc<NameKeys>,
    pub a: Vec<usize>,
    pub b: Vec<usize>,
}

impl WorkerTask for NMergeTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool { true }

    open spec fn post(&self, out: Vec<usize>) -> bool { true }

    fn declared_rows(&self) -> (u64, u64) {
        (self.a.len() as u64, self.b.len() as u64)
    }

    fn run(self) -> (out: Vec<usize>) {
        let k: &NameKeys = &*self.k;
        let (a, b) = (&self.a, &self.b);
        let (na, nb) = (a.len(), b.len());
        let mut out: Vec<usize> = Vec::with_capacity(if na <= usize::MAX - nb { na + nb } else { 0 });
        let mut i: usize = 0;
        let mut j: usize = 0;
        while i < na || j < nb
            invariant na == a@.len(), nb == b@.len(), i <= na, j <= nb,
            decreases (na - i) + (nb - j),
        {
            let take_a = if i < na && j < nb {
                let c = name_cmp(k, a[i], b[j]);
                c < 0 || (c == 0 && a[i] < b[j])
            } else {
                i < na
            };
            if take_a && i < na {
                out.push(a[i]);
                i = i + 1;
            } else if j < nb {
                out.push(b[j]);
                j = j + 1;
            } else {
                i = i + 1;
            }
        }
        out
    }
}

/// The rows `0..nn` sorted by (name, row) in parallel: equal row ranges sorted by one task each, then merged in pairs,
/// one round of tasks per halving (the caller checks the result).
fn name_sort_par(ka: Arc<NameKeys>, nn: usize, workers: usize, dispatch: &mut Dispatch) -> (ord: Vec<usize>)
    requires 1 <= workers <= MAX_WORKERS,
{
    let t = workers;
    let mut tasks: Vec<NSortTask> = Vec::new();
    let mut q: usize = 0;
    while q < t
        invariant t <= MAX_WORKERS, q <= t, t == workers, forall|i: int| 0 <= i < tasks@.len() ==> (#[trigger] tasks@[i]).pre(),
        decreases t - q,
    {
        let nu = nn as u64;
        let qu = q as u64;
        let (lo, hi) = if nu < 0x1_0000_0000_0000 {
            proof {
                assert(nu * (qu + 1) <= 0x1_0000_0000_0000 * 64) by (nonlinear_arith) requires nu < 0x1_0000_0000_0000, qu + 1 <= 64;
                assert(nu * qu <= nu * (qu + 1)) by (nonlinear_arith) requires nu >= 0, qu >= 0;
            }
            ((nu * qu / (t as u64)) as usize, (nu * (qu + 1) / (t as u64)) as usize)
        } else {
            (0, 0)
        };
        tasks.push(NSortTask { k: ka.clone(), lo, hi });
        q = q + 1;
    }
    let mut runs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(_) => { return Vec::new(); } };
    while runs.len() > 1
        invariant 1 <= workers <= MAX_WORKERS,
        decreases runs.len(),
    {
        let nr = runs.len();
        let mut mt: Vec<NMergeTask> = Vec::new();
        let mut carry: Vec<Vec<usize>> = Vec::new();
        let mut rest = runs;
        while rest.len() > 0
            invariant forall|i: int| 0 <= i < mt@.len() ==> (#[trigger] mt@[i]).pre(), 2 * mt@.len() + carry@.len() + rest@.len() == nr,
                carry@.len() <= 1, carry@.len() == 1 ==> rest@.len() == 0,
            decreases rest.len(),
        {
            let a = rest.remove(0);
            if rest.len() > 0 {
                let b = rest.remove(0);
                mt.push(NMergeTask { k: ka.clone(), a, b });
            } else {
                carry.push(a);
            }
        }
        let nmt = mt.len();
        proof { assert(nmt >= 1 && nmt + carry@.len() < nr); }
        let mut merged = match run_tasks(mt, workers, dispatch) { Ok(o) => o, Err(_) => { return Vec::new(); } };
        merged.append(&mut carry);
        runs = merged;
    }
    if runs.len() == 1 { runs.remove(0) } else { Vec::new() }
}

/// The group of every nation row by comparing each name with every earlier one (quadratic; used only when the
/// sorted order fails its check, which a correct sort never does).
fn nation_reps_scan(c: &Cols, Ghost(sv): Ghost<StoresView>) -> (reps: Vec<usize>)
    requires cols_ok(*c, sv),
    ensures reps@.len() == c.nn, forall|a: int| 0 <= a < c.nn ==> #[trigger] reps@[a] as int == nrep(sv, a),
{
    let nn = c.nn;
    let mut reps: Vec<usize> = Vec::new();
    let mut a: usize = 0;
    while a < nn
        invariant
            a <= nn, nn == c.nn, cols_ok(*c, sv), reps@.len() == a,
            forall|x: int| 0 <= x < a ==> #[trigger] reps@[x] as int == nrep(sv, x),
        decreases nn - a,
    {
        let (sa, ea) = nation_name(c, a, Ghost(sv));
        let rep = first_same(c, a, sa, ea, Ghost(sv));
        reps.push(rep);
        a = a + 1;
    }
    reps
}

/// `EXTRACT(YEAR ..)` of stored day `x` (days since 1970-01-01).
pub fn day_year_exec(x: i32) -> (y: i64)
    ensures y as int == day_year(x),
{
    proof { assert(day_bound() == 0x1_0000_0000); }
    let (cy, _, _) = civil_from_date_exec(x as i64 - 10957);
    proof {
        assert(date32_val(x) == Val::Date(x as int - 10957));
        assert(civil_from_date(x as int - 10957).0 == cy as int);
    }
    if cy > 0 { cy } else { cy - 1 }
}

} // verus!
