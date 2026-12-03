//! The supplier rows of the nations named `$3` with their supplier keys: each task of a split of the supplier
//! table tests its rows' nation keys against the set of the nation keys named `$3` (`named_range`, from a `NamedSrc`)
//! and returns the passing rows and keys in row order; joined in task order they are every such row, ascending
//! (`join_named`, `named_ok`). The part pass's tasks do this for their share of the suppliers in the same dispatch
//! (`partpass`); `named_rows` is the pass on its own (match-all pattern, general path). The keys are `fsup`
//! (`lemma_named_keys`), and the output visits only these rows, with their keys at hand.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::normal::*;
use crate::agent::cols::*;
use crate::agent::keys::*;
use crate::agent::common::bitset::{wbit, wbit_set, lemma_word_pos};
use crate::agent::common::hidx::Hidx;
use crate::agent::out::{NatIdx, natidx_ok, nations_ok, frows_ok, snat, lemma_natidx_keys};
use crate::agent::common::split::*;
use crate::agent::common::append::{append_i64, append_usize};

verus! {

/// The supplier rows of the nations named `$3` (ascending) and their supplier keys, joined in one list.
pub struct NamedList {
    pub rows: Vec<usize>,
    pub keys: Vec<i64>,
}

/// The supplier rows of the nations named `$3` as the tasks found them, not joined: piece `j` (`outs[j].1`) lists
/// the named rows of split `j` of `nt` of the supplier table, ascending, with their keys.
pub struct Named {
    pub outs: Arc<Vec<PassOut>>,
    pub nt: usize,
    pub ns: usize,
}

/// `fr` lists, ascending, exactly the supplier rows of `[lo, hi)` whose nation is named `$3`; `fk[i]` is the
/// supplier key of row `fr[i]`.
pub open spec fn srows_ok(fr: Seq<usize>, fk: Seq<i64>, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> bool {
    &&& fk.len() == fr.len()
    &&& forall|i: int| 0 <= i < fr.len() ==> lo <= #[trigger] fr[i] < hi && snat(sv, ps, fr[i] as int) && fk[i] == sk(sv)[fr[i] as int]
    &&& forall|i: int, j: int| 0 <= i < j < fr.len() ==> #[trigger] fr[i] < #[trigger] fr[j]
    &&& forall|r: int| lo <= r < hi && #[trigger] snat(sv, ps, r) ==> exists|i: int| 0 <= i < fr.len() && fr[i] == r
}

/// All supplier rows of the nations named `$3`, in one list.
pub open spec fn nlist_ok(nm: NamedList, sv: StoresView, ps: Seq<Literal>) -> bool {
    srows_ok(nm.rows@, nm.keys@, sv, ps, 0, n_s(sv) as int)
}

/// The pieces of the tasks' splits.
pub open spec fn pieces_ok(outs: Seq<PassOut>, nt: int, ns: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& outs.len() == nt && nt >= 1 && ns == n_s(sv)
    &&& forall|j: int| 0 <= j < nt ==> srows_ok(#[trigger] outs[j].1.0@, outs[j].1.1@, sv, ps, split(ns, nt, j), split(ns, nt, j + 1))
}

/// All supplier rows of the nations named `$3`, in the tasks' pieces.
pub open spec fn named_ok(nm: Named, sv: StoresView, ps: Seq<Literal>) -> bool {
    pieces_ok((*nm.outs)@, nm.nt as int, nm.ns as int, sv, ps)
}

/// The rows of `nlist_ok` are `frows_ok`.
pub proof fn lemma_named_rows(nm: NamedList, sv: StoresView, ps: Seq<Literal>)
    requires nlist_ok(nm, sv, ps),
    ensures frows_ok(nm.rows@, sv, ps),
{
    let fr = nm.rows@;
    assert forall|i: int| 0 <= i < fr.len() implies (#[trigger] fr[i]) < n_s(sv) && snat(sv, ps, fr[i] as int) by {}
    assert forall|r: int| 0 <= r < n_s(sv) && #[trigger] snat(sv, ps, r) implies exists|i: int| 0 <= i < fr.len() && fr[i] == r by {}
}

/// The keys of `nlist_ok` are exactly `fsup`.
pub proof fn lemma_named_keys(nm: NamedList, sv: StoresView, ps: Seq<Literal>)
    requires nlist_ok(nm, sv, ps),
    ensures fkeys_decide(ints(nm.keys@), sv, ps),
{
    let (fr, fk) = (nm.rows@, nm.keys@);
    assert forall|v: int| #[trigger] ints(fk).contains(v) == fsup(sv, ps, v) by {
        if ints(fk).contains(v) {
            let j = choose|j: int| 0 <= j < ints(fk).len() && ints(fk)[j] == v;
            let r = fr[j] as int;
            assert(0 <= r < n_s(sv) && snat(sv, ps, r) && sk(sv)[r] as int == v);
        }
        if fsup(sv, ps, v) {
            let r = choose|r: int| 0 <= r < n_s(sv) && #[trigger] sk(sv)[r] as int == v && nat_key(sv, ps, snk(sv)[r] as int);
            assert(snat(sv, ps, r));
            let j = choose|j: int| 0 <= j < fr.len() && fr[j] == r;
            assert(ints(fk)[j] == v);
        }
    }
}

/// The output of a task that also finds named supplier rows: the part keys of its part rows (`keys`, count) and the
/// named supplier rows of its supplier rows with their keys.
pub type PassOut = ((Vec<i64>, usize), (Vec<usize>, Vec<i64>));

/// What a task needs to find the named supplier rows of a range.
pub struct NamedSrc {
    pub skeys: &'static [i64],
    pub snks: &'static [i64],
    pub ns: usize,
    pub nkb: Arc<KeyBits>,
    pub ks: Ghost<Seq<int>>,
}

/// `src` holds the supplier columns and the set of the nation keys named `$3`.
pub open spec fn nsrc_ok(src: NamedSrc, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& src.skeys@ == sk(sv) && src.snks@ == snk(sv) && src.ns as int == n_s(sv)
    &&& src.skeys@.len() == n_s(sv) && src.snks@.len() == n_s(sv)
    &&& kb_ok(*src.nkb, src.ks@)
    &&& forall|k: int| #[trigger] src.ks@.contains(k) == nat_key(sv, ps, k)
}

/// The source of the named rows (`None` only when the key set of the nations could not be built).
pub fn named_src(c: &Cols, ma: &Vec<usize>, nix: &NatIdx, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Option<NamedSrc>)
    requires cols_ok(*c, sv), nations_ok(ma@, sv, ps), natidx_ok(*nix, ma@, sv),
    ensures r matches Some(src) ==> nsrc_ok(src, sv, ps),
{
    let ghost ks = ints(nix.keys@);
    let nn = c.nn as u64;
    let dlim: u64 = if nn <= 0x0100_0000_0000 { 64 * nn + 0x1_0000 } else { 0x1_0000_0000 };
    let nkb = match build_keybits(&nix.keys, dlim) { Some(k) => k, None => { return None; } };
    proof {
        assert forall|k: int| #[trigger] ks.contains(k) == nat_key(sv, ps, k) by {
            lemma_natidx_keys(*nix, ma@, sv, ps, k);
        }
    }
    Some(NamedSrc { skeys: c.skey, snks: c.snk, ns: c.ns, nkb: Arc::new(nkb), ks: Ghost(ks) })
}

/// A second handle on the same source.
pub fn nsrc_share(src: &NamedSrc) -> (r: NamedSrc)
    ensures r.skeys@ == src.skeys@ && r.snks@ == src.snks@ && r.ns == src.ns && *r.nkb == *src.nkb && r.ks@ == src.ks@,
{
    NamedSrc { skeys: src.skeys, snks: src.snks, ns: src.ns, nkb: src.nkb.clone(), ks: Ghost(src.ks@) }
}

/// The named supplier rows of `[lo, hi)` with their keys.
pub fn named_range(src: &NamedSrc, lo: usize, hi: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: (Vec<usize>, Vec<i64>))
    requires nsrc_ok(*src, sv, ps), lo <= hi <= src.ns,
    ensures srows_ok(r.0@, r.1@, sv, ps, lo as int, hi as int),
{
    let kb: &KeyBits = &*src.nkb;
    let ghost ks = src.ks@;
    let skeys = src.skeys;
    let snks = src.snks;
    let mut fr: Vec<usize> = Vec::new();
    let mut fk: Vec<i64> = Vec::new();
    let mut r = lo;
    while r < hi
        invariant
            skeys@ == sk(sv), snks@ == snk(sv), src.ns as int == n_s(sv), skeys@.len() == n_s(sv), snks@.len() == n_s(sv),
            kb_ok(*kb, ks), forall|k: int| #[trigger] ks.contains(k) == nat_key(sv, ps, k),
            lo <= r <= hi <= src.ns,
            srows_ok(fr@, fk@, sv, ps, lo as int, r as int),
        decreases hi - r,
    {
        let hit = kb_has(kb, snks[r], Ghost(ks));
        let ghost (f0, k0) = (fr@, fk@);
        proof { assert(hit == snat(sv, ps, r as int)); }
        if hit {
            fr.push(r);
            fk.push(skeys[r]);
            proof {
                assert forall|q: int| lo <= q < r + 1 && #[trigger] snat(sv, ps, q) implies exists|i: int| 0 <= i < fr@.len() && fr@[i] == q by {
                    if q < r {
                        let i = choose|i: int| 0 <= i < f0.len() && f0[i] == q;
                        assert(fr@[i] == q);
                    } else {
                        assert(fr@[f0.len() as int] == q);
                    }
                }
                assert forall|i: int, j: int| 0 <= i < j < fr@.len() implies #[trigger] fr@[i] < #[trigger] fr@[j] by {
                    if j < f0.len() { assert(fr@[i] == f0[i] && fr@[j] == f0[j]); } else { assert(fr@[i] == f0[i]); }
                }
                assert forall|i: int| 0 <= i < fr@.len() implies lo <= #[trigger] fr@[i] < r + 1 && snat(sv, ps, fr@[i] as int)
                    && fk@[i] == sk(sv)[fr@[i] as int] by {
                    if i < f0.len() { assert(fr@[i] == f0[i] && fk@[i] == k0[i]); }
                }
            }
        } else {
            proof {
                assert forall|q: int| lo <= q < r + 1 && #[trigger] snat(sv, ps, q) implies exists|i: int| 0 <= i < fr@.len() && fr@[i] == q by {
                    if q == r as int { assert(!snat(sv, ps, q)); }
                }
            }
        }
        r = r + 1;
    }
    (fr, fk)
}

/// One task: the named supplier rows of `[lo, hi)` (no part keys).
pub struct NamedTask {
    pub src: NamedSrc,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for NamedTask {
    type Output = PassOut;

    open spec fn pre(&self) -> bool {
        nsrc_ok(self.src, self.sv@, self.ps@) && self.lo <= self.hi <= self.src.ns
    }

    open spec fn post(&self, out: PassOut) -> bool {
        srows_ok(out.1.0@, out.1.1@, self.sv@, self.ps@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: PassOut) {
        let NamedTask { src, lo, hi, sv, ps } = self;
        let nr = named_range(&src, lo, hi, sv, ps);
        ((Vec::new(), 0), nr)
    }
}

/// The task outputs joined in task order: every named supplier row with its key.
pub fn join_named(outs: &Vec<PassOut>, ns: usize, nt: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (nm: NamedList)
    requires
        outs@.len() == nt, nt >= 1, ns as int == n_s(sv),
        forall|j: int| 0 <= j < nt ==> srows_ok(#[trigger] outs@[j].1.0@, outs@[j].1.1@, sv, ps,
            split(ns as int, nt as int, j), split(ns as int, nt as int, j + 1)),
    ensures nlist_ok(nm, sv, ps),
{
    // the exact total, so each list is allocated once
    let mut tot: usize = 0;
    let mut i: usize = 0;
    while i < nt
        invariant outs@.len() == nt, i <= nt, tot <= ns,
        decreases nt - i,
    {
        let k = outs[i].1.0.len();
        tot = if k <= ns - tot { tot + k } else { ns };
        i = i + 1;
    }
    let mut rows: Vec<usize> = Vec::with_capacity(tot);
    let mut keys: Vec<i64> = Vec::with_capacity(tot);
    let mut t: usize = 0;
    proof { lemma_split(ns as int, nt as int, 0, 0); }
    while t < nt
        invariant
            outs@.len() == nt, t <= nt, nt >= 1, ns as int == n_s(sv),
            forall|j: int| 0 <= j < nt ==> srows_ok(#[trigger] outs@[j].1.0@, outs@[j].1.1@, sv, ps,
                split(ns as int, nt as int, j), split(ns as int, nt as int, j + 1)),
            srows_ok(rows@, keys@, sv, ps, 0, split(ns as int, nt as int, t as int)),
        decreases nt - t,
    {
        let ghost lo = split(ns as int, nt as int, t as int);
        let ghost hi = split(ns as int, nt as int, t as int + 1);
        proof {
            lemma_split(ns as int, nt as int, 0, t as int);
            lemma_split(ns as int, nt as int, t as int, t as int + 1);
            assert(srows_ok(outs@[t as int].1.0@, outs@[t as int].1.1@, sv, ps, lo, hi));
        }
        let fr = &outs[t].1.0;
        let fk = &outs[t].1.1;
        let n = fr.len();
        let ghost (r0, k0) = (rows@, keys@);
        append_usize(&mut rows, fr.as_slice());
        append_i64(&mut keys, fk.as_slice());
        proof {
            assert(rows@ =~= r0 + fr@);
            assert(keys@ =~= k0 + fk@);
            let b = r0.len() as int;
            assert forall|i: int| 0 <= i < rows@.len() implies 0 <= #[trigger] rows@[i] < hi && snat(sv, ps, rows@[i] as int)
                && keys@[i] == sk(sv)[rows@[i] as int] by {
                if i < b { assert(rows@[i] == r0[i] && keys@[i] == k0[i]); } else { assert(rows@[i] == fr@[i - b] && keys@[i] == fk@[i - b]); }
            }
            assert forall|i: int, j: int| 0 <= i < j < rows@.len() implies #[trigger] rows@[i] < #[trigger] rows@[j] by {
                if j < b {
                    assert(rows@[i] == r0[i] && rows@[j] == r0[j]);
                } else if i < b {
                    assert(rows@[i] == r0[i] && rows@[j] == fr@[j - b]);
                } else {
                    assert(rows@[i] == fr@[i - b] && rows@[j] == fr@[j - b]);
                }
            }
            assert forall|q: int| 0 <= q < hi && #[trigger] snat(sv, ps, q) implies exists|i: int| 0 <= i < rows@.len() && rows@[i] == q by {
                if q < lo {
                    let i = choose|i: int| 0 <= i < r0.len() && r0[i] == q;
                    assert(rows@[i] == q);
                } else {
                    let i = choose|i: int| 0 <= i < fr@.len() && fr@[i] == q;
                    assert(rows@[b + i] == q);
                }
            }
        }
        t = t + 1;
    }
    proof { lemma_split(ns as int, nt as int, nt as int, nt as int); }
    NamedList { rows, keys }
}

/// The named supplier rows by `workers` parallel tasks, on their own.
pub fn named_rows(src: &NamedSrc, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Named, WorkerFailure>)
    requires nsrc_ok(*src, sv, ps), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(nm) ==> named_ok(nm, sv, ps),
{
    let ns = src.ns;
    let nt = workers;
    let mut tasks: Vec<NamedTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            nsrc_ok(*src, sv, ps), ns == src.ns, 1 <= nt <= MAX_WORKERS, t <= nt, tasks@.len() == t,
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre()
                && tasks@[i].lo as int == split(ns as int, nt as int, i) && tasks@[i].hi as int == split(ns as int, nt as int, i + 1)
                && tasks@[i].sv@ == sv && tasks@[i].ps@ == ps,
        decreases nt - t,
    {
        let lo = split_exec(ns, nt, t);
        let hi = split_exec(ns, nt, t + 1);
        proof { lemma_split(ns as int, nt as int, t as int, t as int + 1); }
        let task = NamedTask { src: nsrc_share(src), lo, hi, sv: Ghost(sv), ps: Ghost(ps) };
        tasks.push(task);
        t = t + 1;
    }
    let ghost tasks_v = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|j: int| 0 <= j < nt implies srows_ok(#[trigger] outs@[j].1.0@, outs@[j].1.1@, sv, ps,
            split(ns as int, nt as int, j), split(ns as int, nt as int, j + 1)) by {
            assert(tasks_v[j].post(outs@[j]));
        }
    }
    Ok(Named { outs: Arc::new(outs), nt, ns })
}

/// The pieces joined in one list.
pub fn named_list(nm: &Named, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: NamedList)
    requires named_ok(*nm, sv, ps),
    ensures nlist_ok(r, sv, ps),
{
    join_named(&*nm.outs, nm.ns, nm.nt, Ghost(sv), Ghost(ps))
}

/// The keys of the pieces `0..t`, in order.
pub open spec fn nkeys_upto(outs: Seq<PassOut>, t: int) -> Seq<i64>
    decreases t,
{
    if t <= 0 { Seq::<i64>::empty() } else { nkeys_upto(outs, t - 1) + outs[t - 1].1.1@ }
}

/// The keys of all pieces.
pub open spec fn nkeys(nm: Named) -> Seq<i64> { nkeys_upto((*nm.outs)@, nm.nt as int) }

/// The keys of the pieces `0..t` lead those of `0..u`, and piece `t`'s keys follow them.
pub proof fn lemma_nkeys_prefix(outs: Seq<PassOut>, t: int, u: int)
    requires 0 <= t < u <= outs.len(),
    ensures
        nkeys_upto(outs, t).len() + outs[t].1.1@.len() <= nkeys_upto(outs, u).len(),
        forall|i: int| 0 <= i < outs[t].1.1@.len() ==> #[trigger] outs[t].1.1@[i] == nkeys_upto(outs, u)[nkeys_upto(outs, t).len() + i],
    decreases u - t,
{
    if u == t + 1 {
        assert forall|i: int| 0 <= i < outs[t].1.1@.len() implies #[trigger] outs[t].1.1@[i] == nkeys_upto(outs, u)[nkeys_upto(outs, t).len() + i] by {
            assert(nkeys_upto(outs, u) == nkeys_upto(outs, t) + outs[t].1.1@);
        }
    } else {
        lemma_nkeys_prefix(outs, t, u - 1);
        assert(nkeys_upto(outs, u) == nkeys_upto(outs, u - 1) + outs[u - 1].1.1@);
        assert forall|i: int| 0 <= i < outs[t].1.1@.len() implies #[trigger] outs[t].1.1@[i] == nkeys_upto(outs, u)[nkeys_upto(outs, t).len() + i] by {
            assert(nkeys_upto(outs, u)[nkeys_upto(outs, t).len() + i] == nkeys_upto(outs, u - 1)[nkeys_upto(outs, t).len() + i]);
        }
    }
}

/// A key of the pieces `0..t` is a key of one of them.
proof fn lemma_nkeys_has(outs: Seq<PassOut>, t: int, v: int)
    requires 0 <= t <= outs.len(),
    ensures ints(nkeys_upto(outs, t)).contains(v)
        == exists|j: int, i: int| 0 <= j < t && 0 <= i < outs[j].1.1@.len() && #[trigger] outs[j].1.1@[i] as int == v,
    decreases t,
{
    if t > 0 {
        lemma_nkeys_has(outs, t - 1, v);
        let a = nkeys_upto(outs, t - 1);
        let b = outs[t - 1].1.1@;
        assert(nkeys_upto(outs, t) == a + b);
        if ints(a + b).contains(v) {
            let x = choose|x: int| 0 <= x < (a + b).len() && ints(a + b)[x] == v;
            if x < a.len() {
                assert(ints(a)[x] == v);
            } else {
                assert(b[x - a.len()] as int == v);
            }
        }
        if exists|j: int, i: int| 0 <= j < t && 0 <= i < outs[j].1.1@.len() && #[trigger] outs[j].1.1@[i] as int == v {
            let (j, i) = choose|j: int, i: int| 0 <= j < t && 0 <= i < outs[j].1.1@.len() && #[trigger] outs[j].1.1@[i] as int == v;
            if j < t - 1 {
                let x = choose|x: int| 0 <= x < ints(a).len() && ints(a)[x] == v;
                assert(ints(a + b)[x] == v);
            } else {
                assert(ints(a + b)[a.len() + i] == v);
            }
        }
    } else {
        assert(ints(nkeys_upto(outs, t)) =~= Seq::<int>::empty());
    }
}

/// Row `r` lies in one split.
pub proof fn lemma_split_find(n: int, k: int, r: int, j: int) -> (t: int)
    requires n >= 0, k > 0, 0 <= j < k, split(n, k, j) <= r < n,
    ensures j <= t < k, split(n, k, t) <= r < split(n, k, t + 1),
    decreases k - j,
{
    lemma_split(n, k, j, j + 1);
    lemma_split(n, k, j + 1, k);
    if r < split(n, k, j + 1) { j } else { lemma_split_find(n, k, r, j + 1) }
}

/// The keys of the pieces are exactly `fsup`.
pub proof fn lemma_nkeys_fsup(nm: Named, sv: StoresView, ps: Seq<Literal>)
    requires named_ok(nm, sv, ps),
    ensures fkeys_decide(ints(nkeys(nm)), sv, ps),
{
    let outs = (*nm.outs)@;
    let nt = nm.nt as int;
    let ns = nm.ns as int;
    assert forall|v: int| #[trigger] ints(nkeys(nm)).contains(v) == fsup(sv, ps, v) by {
        lemma_nkeys_has(outs, nt, v);
        if ints(nkeys(nm)).contains(v) {
            let (j, i) = choose|j: int, i: int| 0 <= j < nt && 0 <= i < outs[j].1.1@.len() && #[trigger] outs[j].1.1@[i] as int == v;
            assert(srows_ok(outs[j].1.0@, outs[j].1.1@, sv, ps, split(ns, nt, j), split(ns, nt, j + 1)));
            let r = outs[j].1.0@[i] as int;
            lemma_split(ns, nt, j, j + 1);
            lemma_split(ns, nt, j + 1, nt);
            assert(0 <= r < n_s(sv) && snat(sv, ps, r) && sk(sv)[r] as int == v);
        }
        if fsup(sv, ps, v) {
            let r = choose|r: int| 0 <= r < n_s(sv) && #[trigger] sk(sv)[r] as int == v && nat_key(sv, ps, snk(sv)[r] as int);
            lemma_split(ns, nt, 0, 0);
            let j = lemma_split_find(ns, nt, r, 0);
            assert(srows_ok(outs[j].1.0@, outs[j].1.1@, sv, ps, split(ns, nt, j), split(ns, nt, j + 1)));
            assert(snat(sv, ps, r));
            let i = choose|i: int| 0 <= i < outs[j].1.0@.len() && outs[j].1.0@[i] == r;
            assert(outs[j].1.1@[i] as int == v);
        }
    }
}

/// The count of the named rows.
pub fn named_count(nm: &Named) -> (n: usize)
{
    let outs: &Vec<PassOut> = &*nm.outs;
    let mut n: usize = 0;
    let mut t: usize = 0;
    while t < outs.len()
        invariant t <= outs@.len(),
        decreases outs@.len() - t,
    {
        let k = outs[t].1.0.len();
        n = if k <= usize::MAX - n { n + k } else { usize::MAX };
        t = t + 1;
    }
    n
}

/// The bitmap of the named supplier keys straight from the pieces, as `keys::build_dense` builds it from one list:
/// when their span `[kmin, kmax]` needs at most `dlim` bits (and fits 2^32 bits); `None` otherwise and when there is
/// no named row (the caller then joins the pieces). No piece is copied: the cost is two passes over the keys.
pub fn dense_named(nm: &Named, dlim: u64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Option<KeyBits>)
    requires named_ok(*nm, sv, ps),
    ensures r matches Some(kb) ==> kb_ok(kb, ints(nkeys(*nm))) && kb.dense,
{
    let outs: &Vec<PassOut> = &*nm.outs;
    let nt = nm.nt;
    let ghost all = ints(nkeys(*nm));
    let ghost os = outs@;
    // the least and greatest key
    let mut any = false;
    let mut kmin: i64 = 0;
    let mut kmax: i64 = 0;
    let ghost mut x: int = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            named_ok(*nm, sv, ps), outs@ == os, os == (*nm.outs)@, nt == nm.nt, all == ints(nkeys_upto(os, nt as int)), t <= nt,
            x == nkeys_upto(os, t as int).len(), x <= all.len(), kmin <= kmax,
            any ==> forall|y: int| 0 <= y < x ==> kmin as int <= #[trigger] all[y] <= kmax as int,
            !any ==> x == 0,
        decreases nt - t,
    {
        proof { lemma_nkeys_prefix(os, t as int, nt as int); }
        let out = &outs[t].1.1;
        let n = out.len();
        let ghost x0 = x;
        let mut i: usize = 0;
        while i < n
            invariant
                named_ok(*nm, sv, ps), outs@ == os, nt == nm.nt, all == ints(nkeys_upto(os, nt as int)), t < nt,
                out@ == os[t as int].1.1@, n == out@.len(), i <= n, kmin <= kmax,
                0 <= x0, x0 == nkeys_upto(os, t as int).len(), x0 + n <= all.len(), x == x0 + i,
                forall|d: int| 0 <= d < n ==> #[trigger] out@[d] as int == all[x0 + d],
                any ==> forall|y: int| 0 <= y < x ==> kmin as int <= #[trigger] all[y] <= kmax as int,
                !any ==> x == 0,
            decreases n - i,
        {
            let v = out[i];
            proof { assert(v as int == all[x0 + i]); }
            if !any {
                kmin = v;
                kmax = v;
                any = true;
            } else {
                if v < kmin { kmin = v; }
                if v > kmax { kmax = v; }
            }
            proof { x = x + 1; }
            i = i + 1;
        }
        proof { assert(nkeys_upto(os, t as int + 1) == nkeys_upto(os, t as int) + os[t as int].1.1@); }
        t = t + 1;
    }
    proof { assert(x == all.len()); }
    if !any {
        return None;
    }
    let span_i: i128 = (kmax as i128) - (kmin as i128) + 1;
    if !(span_i <= dlim as i128 && span_i <= 0xFFFF_FF00) {
        return None;
    }
    let d = (kmax as i128 - kmin as i128) as u64;
    let nw = (d / 64 + 1) as usize;
    let mut cs: u64 = 0;
    while cs < 40 && (d >> cs) >= 0x40_0000
        invariant cs <= 40,
        decreases 40 - cs,
    {
        cs = cs + 1;
    }
    let dc = d >> cs;
    proof { assert(dc <= d) by (bit_vector) requires dc == d >> cs; }
    let ncw = (dc / 64 + 1) as usize;
    let mut bits = zero_words(nw);
    let mut coarse = zero_words(if cs == 0 { 0 } else { ncw });
    let ghost base = kmin as int;
    proof { x = 0; }
    let mut t: usize = 0;
    while t < nt
        invariant
            named_ok(*nm, sv, ps), outs@ == os, os == (*nm.outs)@, nt == nm.nt, all == ints(nkeys_upto(os, nt as int)), t <= nt,
            x == nkeys_upto(os, t as int).len(), x <= all.len(),
            kmin <= kmax, d as int == kmax - kmin, nw == d / 64 + 1, cs <= 40, ncw as int == (d >> cs) / 64 + 1,
            d <= 0xFFFF_FF00, base == kmin as int,
            forall|y: int| 0 <= y < all.len() ==> kmin as int <= #[trigger] all[y] <= kmax as int,
            bits@.len() == nw, cs > 0 ==> coarse@.len() == ncw,
            forall|w: int| #[trigger] wbit(bits@, w) == all.subrange(0, x).contains(w + base),
            cs > 0 ==> forall|w: int| #[trigger] wbit(bits@, w) ==> wbit(coarse@, ((w as u64) >> cs) as int),
        decreases nt - t,
    {
        proof { lemma_nkeys_prefix(os, t as int, nt as int); }
        let out = &outs[t].1.1;
        let n = out.len();
        let ghost x0 = x;
        let mut i: usize = 0;
        while i < n
            invariant
                named_ok(*nm, sv, ps), outs@ == os, nt == nm.nt, all == ints(nkeys_upto(os, nt as int)), t < nt,
                out@ == os[t as int].1.1@, n == out@.len(), i <= n,
                0 <= x0, x0 == nkeys_upto(os, t as int).len(), x0 + n <= all.len(), x == x0 + i,
                forall|e: int| 0 <= e < n ==> #[trigger] out@[e] as int == all[x0 + e],
                kmin <= kmax, d as int == kmax - kmin, nw == d / 64 + 1, cs <= 40, ncw as int == (d >> cs) / 64 + 1,
                d <= 0xFFFF_FF00, base == kmin as int,
                forall|y: int| 0 <= y < all.len() ==> kmin as int <= #[trigger] all[y] <= kmax as int,
                bits@.len() == nw, cs > 0 ==> coarse@.len() == ncw,
                forall|w: int| #[trigger] wbit(bits@, w) == all.subrange(0, x).contains(w + base),
                cs > 0 ==> forall|w: int| #[trigger] wbit(bits@, w) ==> wbit(coarse@, ((w as u64) >> cs) as int),
            decreases n - i,
        {
            let v = out[i];
            proof { assert(v as int == all[x0 + i]); assert(kmin as int <= all[x0 + i] <= kmax as int); }
            let u = key_off(v, kmin);
            proof {
                assert(0 <= v - kmin <= d);
                lemma_word_pos(u);
            }
            let ghost before = bits@;
            let ghost cbefore = coarse@;
            wbit_set(&mut bits, u);
            let c = u >> cs;
            proof {
                assert(u <= d);
                assert(c <= (d >> cs)) by (bit_vector) requires c == u >> cs, u <= d;
                assert((c as int) / 64 < ncw);
            }
            if cs > 0 {
                wbit_set(&mut coarse, c);
            }
            proof {
                assert(all[x] == v as int);
                assert forall|w: int| #[trigger] wbit(bits@, w) == all.subrange(0, x + 1).contains(w + base) by {
                    lemma_contains_push(all, x, w + base);
                }
                if cs > 0 {
                    assert forall|w: int| #[trigger] wbit(bits@, w) implies wbit(coarse@, ((w as u64) >> cs) as int) by {
                        if w != u as int {
                            assert(wbit(before, w));
                            assert(wbit(cbefore, ((w as u64) >> cs) as int));
                        }
                    }
                }
                x = x + 1;
            }
            i = i + 1;
        }
        proof { assert(nkeys_upto(os, t as int + 1) == nkeys_upto(os, t as int) + os[t as int].1.1@); }
        t = t + 1;
    }
    proof {
        assert(x == all.len());
        assert(all.subrange(0, x) =~= all);
    }
    if cs == 0 {
        coarse = bits.clone();
        proof {
            assert(coarse@ == bits@);
            assert(d >> 0u64 == d) by (bit_vector);
            assert forall|w: int| #[trigger] wbit(bits@, w) implies wbit(coarse@, ((w as u64) >> cs) as int) by {
                let wu = w as u64;
                assert(wu >> 0u64 == wu) by (bit_vector);
                assert(0 <= w && w / 64 < nw);
                assert((w as u64) as int == w);
            }
        }
    }
    let span = (nw as u64) * 64;
    let kb = KeyBits {
        dense: true, base: kmin, span, cs, bits, nw, coarse, ncw, cmask: 0,
        hkeys: Vec::new(), hg: Vec::new(), hx: Hidx { perm: Vec::new(), start: Vec::new(), fill: Vec::new(), ng: 0 }, gmask: 0,
        sorted: false, ord: Vec::new(), cmul: MIX_C, gmul: MIX_G,
    };
    proof {
        assert forall|v: int| #[trigger] all.contains(v) == (in_span(kb, v) && wbit(kb.bits@, v - kb.base as int)) by {
            if all.contains(v) {
                let y = choose|y: int| 0 <= y < all.len() && all[y] == v;
                assert(kmin as int <= all[y] <= kmax as int);
            }
            assert(wbit(bits@, v - base) == all.contains(v - base + base));
        }
        assert forall|v: int| #[trigger] all.contains(v) implies coarse_hit(kb, v) by {
            assert(wbit(bits@, v - base));
        }
    }
    Some(kb)
}

} // verus!
