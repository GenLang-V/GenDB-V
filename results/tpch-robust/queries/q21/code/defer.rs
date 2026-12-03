//! The deferred candidates of the run scan (`scan::Pend`, when the orders rows are not in key order): whether an `F`
//! order has each deferred key, by one pass over orders, and what the candidates add to the counts.
//!
//! The deferred keys are spread over a power of two of partitions (`hashed::part`); per partition a key set and its
//! filter (`hashed::BuildTask`); per orders range the `F` orders whose key passes its partition's filter
//! (`hashed::OrdTask`); per partition a flag per slot (`FlagTask`, `flags_ok`: an `F` order has the slot's key); then
//! per deferred candidate its flag (`resolve`; a key in no set by a scan of all orders rows, `hashed::order_f_slow`:
//! a set leaves a key out only if the sort of `keymap::sorted_map` misplaces it, and that sort's order is not proved).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::stores::StoresView;
use crate::agent::cols::*;
use crate::agent::nf::*;
use crate::agent::scan::*;
use crate::agent::hashed::*;
use crate::agent::common::keymap::*;

verus! {

/// Per slot of partition `p`'s key set whose key belongs to `p`: whether a done `F` orders row has the slot's key.
pub open spec fn flags_ok(sv: StoresView, km: KeyMap, pm: u64, p: int, fl: Seq<bool>, dor: spec_fn(int) -> bool) -> bool {
    &&& fl.len() == km.nslots
    &&& forall|s: int| 0 <= s < km.nslots && occ(km, s) && part_of(pm, km.keys@[s]) == p
            ==> #[trigger] fl[s] == fdone(sv, dor, km.keys@[s] as i64)
}

/// One more done `F` orders row `r`: its key's slot (if any) is flagged.
proof fn lemma_flag_step(sv: StoresView, km: KeyMap, pm: u64, p: int, fl: Seq<bool>, fl2: Seq<bool>, hit: Option<int>, r: int,
    d1: spec_fn(int) -> bool, d2: spec_fn(int) -> bool)
    requires
        km_ok(km), flags_ok(sv, km, pm, p, fl, d1), 0 <= r < n_o(sv), fstat(sv, r),
        forall|j: int| #[trigger] d2(j) == (d1(j) || j == r),
        hit matches Some(s) ==> 0 <= s < km.nslots && occ(km, s) && km.keys@[s] == ok(sv)[r] as u64 && fl2 == fl.update(s, true),
        hit is None ==> !km_has(km, ok(sv)[r] as u64) && fl2 == fl,
    ensures flags_ok(sv, km, pm, p, fl2, d2),
{
    assert forall|s: int| 0 <= s < km.nslots && occ(km, s) && part_of(pm, km.keys@[s]) == p
        implies #[trigger] fl2[s] == fdone(sv, d2, km.keys@[s] as i64) by {
        assert(fl[s] == fdone(sv, d1, km.keys@[s] as i64));
        let kk = km.keys@[s] as i64;
        lemma_key_back(km.keys@[s], ok(sv)[r]);
        lemma_fdone_step(sv, d1, d2, kk, r);
        match hit {
            Some(h) => {
                if s != h && ok(sv)[r] == kk {
                    lemma_km_unique(km, s, h);
                }
            },
            None => {
                if ok(sv)[r] == kk { assert(km_has(km, ok(sv)[r] as u64)); }
            },
        }
    }
}

/// The orders entries of one range `[b, b2)` all flagged: the done orders rows become every row before `b2`.
proof fn lemma_flag_next(sv: StoresView, km: KeyMap, pm: u64, p: int, fl: Seq<bool>, b: int, b2: int, es: Seq<i64>, rs: Seq<int>)
    requires
        km_ok(km), b <= b2, flags_ok(sv, km, pm, p, fl, done_upto(b, rs, rs.len() as int)),
        ords_ok(sv, km, pm, p, b, b2, es, rs),
    ensures flags_ok(sv, km, pm, p, fl, done_upto(b2, Seq::<int>::empty(), 0)),
{
    let d1 = done_upto(b, rs, rs.len() as int);
    let d2 = done_upto(b2, Seq::<int>::empty(), 0);
    assert forall|s: int| 0 <= s < km.nslots && occ(km, s) && part_of(pm, km.keys@[s]) == p
        implies #[trigger] fl[s] == fdone(sv, d2, km.keys@[s] as i64) by {
        assert(fl[s] == fdone(sv, d1, km.keys@[s] as i64));
        let kk = km.keys@[s] as i64;
        assert forall|o: int| 0 <= o < n_o(sv) && ok(sv)[o] == kk && fstat(sv, o) implies d1(o) == d2(o) by {
            lemma_key_back(km.keys@[s], ok(sv)[o]);
            if d1(o) && o >= b {
                let x = choose|x: int| 0 <= x < rs.len() && rs[x] == o;
                assert(b <= rs[x] < b2);
            }
            if d2(o) && o >= b {
                assert(km_has(km, ok(sv)[o] as u64));
                let x = choose|x: int| 0 <= x < rs.len() && #[trigger] rs[x] == o;
            }
        }
        lemma_fdone_ext_f(sv, d1, d2, kk);
    }
}

/// The flags of partition `p` from the `F` orders entries of every orders range.
pub struct FlagTask {
    pub maps: Arc<Vec<PMap>>,
    pub ords: Arc<Vec<OrdOut>>,
    pub ob: Arc<Vec<usize>>,
    pub p: usize,
    pub pm: u64,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for FlagTask {
    type Output = Vec<bool>;

    open spec fn pre(&self) -> bool {
        let sv = self.sv@;
        &&& sv_facts(sv)
        &&& maps_ok(self.maps@, self.pm)
        &&& self.p <= self.pm
        &&& bnd_ok(self.ob@, self.ords@.len() as int, n_o(sv))
        &&& forall|t: int| 0 <= t < self.ords@.len() ==>
                ord_out_ok(sv, self.maps@, self.pm, self.ob@[t] as int, self.ob@[t + 1] as int, #[trigger] self.ords@[t])
    }

    open spec fn post(&self, out: Vec<bool>) -> bool {
        flags_ok(self.sv@, self.maps@[self.p as int].km, self.pm, self.p as int, out@, all_rows())
    }

    fn declared_rows(&self) -> (u64, u64) { (self.p as u64, (self.p as u64).wrapping_add(1)) }

    fn run(self) -> (out: Vec<bool>) {
        let FlagTask { maps, ords, ob, p, pm, sv } = self;
        let ghost sv = sv@;
        let ms: &Vec<PMap> = &*maps;
        proof { assert(pmap_ok(ms@[p as int])); }
        let km: &KeyMap = &ms[p].km;
        proof { lemma_km_sizes(*km); }
        let n = km.nslots;
        let mut fl: Vec<bool> = vec![false; n];
        proof {
            let d = done_upto(0, Seq::<int>::empty(), 0);
            assert forall|s: int| 0 <= s < km.nslots && occ(*km, s) && part_of(pm, km.keys@[s]) == p as int
                implies #[trigger] fl@[s] == fdone(sv, d, km.keys@[s] as i64) by {
                assert(vstd::pervasive::cloned(false, fl@[s]));
                if fdone(sv, d, km.keys@[s] as i64) {
                    let o = choose|o: int| 0 <= o < n_o(sv) && d(o) && #[trigger] ok(sv)[o] == km.keys@[s] as i64 && fstat(sv, o);
                    assert(!d(o));
                }
            }
        }
        let os: &Vec<OrdOut> = &*ords;
        let obv: &Vec<usize> = &*ob;
        let no = os.len();
        let mut t: usize = 0;
        while t < no
            invariant
                sv_facts(sv), maps_ok(ms@, pm), p <= pm, *km == ms@[p as int].km, km_ok(*km), no == os@.len(),
                bnd_ok(obv@, no as int, n_o(sv)),
                forall|u: int| 0 <= u < no ==> ord_out_ok(sv, ms@, pm, obv@[u] as int, obv@[u + 1] as int, #[trigger] os@[u]),
                t <= no,
                flags_ok(sv, *km, pm, p as int, fl@, done_upto(obv@[t as int] as int, Seq::<int>::empty(), 0)),
            decreases no - t,
        {
            proof { assert(ord_out_ok(sv, ms@, pm, obv@[t as int] as int, obv@[t + 1] as int, os@[t as int])); }
            let v: &Vec<i64> = &os[t].es[p];
            let ghost rs: Seq<int> = os@[t as int].rs@[p as int];
            let ghost b = obv@[t as int] as int;
            proof {
                assert(ords_ok(sv, *km, pm, p as int, b, obv@[t + 1] as int, v@, rs));
                assert(done_upto(b, Seq::<int>::empty(), 0) =~= done_upto(b, rs, 0));
            }
            let mut e: usize = 0;
            while e < v.len()
                invariant
                    sv_facts(sv), km_ok(*km), p <= pm, pm < 0x10000, 0 <= b, obv@[t + 1] <= n_o(sv),
                    ords_ok(sv, *km, pm, p as int, b, obv@[t + 1] as int, v@, rs),
                    e <= v@.len(),
                    flags_ok(sv, *km, pm, p as int, fl@, done_upto(b, rs, e as int)),
                decreases v@.len() - e,
            {
                let ghost fl0 = fl@;
                let ghost r = rs[e as int];
                let hit = find(km, v[e] as u64);
                match hit {
                    Some(s) => {
                        fl.set(s, true);
                    },
                    None => {},
                }
                proof {
                    let d1 = done_upto(b, rs, e as int);
                    let d2 = done_upto(b, rs, e + 1);
                    assert forall|j: int| #[trigger] d2(j) == (d1(j) || j == r) by {
                        if d2(j) && !(j < b) && j != r {
                            let y = choose|y: int| 0 <= y < e + 1 && rs[y] == j;
                            assert(y < e);
                        }
                    }
                    let gh: Option<int> = match hit { Some(s) => Some(s as int), None => None };
                    lemma_flag_step(sv, *km, pm, p as int, fl0, fl@, gh, r, d1, d2);
                }
                e = e + 1;
            }
            proof {
                lemma_flag_next(sv, *km, pm, p as int, fl@, b, obv@[t + 1] as int, v@, rs);
            }
            t = t + 1;
        }
        proof {
            let d = done_upto(n_o(sv), Seq::<int>::empty(), 0);
            assert forall|s: int| 0 <= s < km.nslots && occ(*km, s) && part_of(pm, km.keys@[s]) == p as int
                implies #[trigger] fl@[s] == fdone(sv, all_rows(), km.keys@[s] as i64) by {
                assert(fl@[s] == fdone(sv, d, km.keys@[s] as i64));
                lemma_fdone_ext(sv, d, all_rows(), km.keys@[s] as i64);
            }
        }
        fl
    }
}

/// The flags of the deferred keys: per partition (`pm + 1` of them) a key set, and per slot whether an `F`
/// order has its key.
pub struct Flags {
    pub maps: Arc<Vec<PMap>>,
    pub fls: Vec<Vec<bool>>,
    pub pm: u64,
}

pub open spec fn flags_all(sv: StoresView, f: Flags) -> bool {
    &&& maps_ok(f.maps@, f.pm)
    &&& f.fls@.len() == f.pm + 1
    &&& forall|p: int| 0 <= p <= f.pm ==> flags_ok(sv, f.maps@[p].km, f.pm, p, (#[trigger] f.fls@[p])@, all_rows())
}

/// The flags of every key of the deferred candidates of the scan outputs `outs` (one pass over orders, `workers` tasks).
pub fn order_flags(c: &Cols, outs: &Vec<ScanOut>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Flags, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(f) ==> flags_all(sv, f),
{
    // partitions: a power of two, at least the worker count and one per 2^16 deferred keys
    let mut total: usize = 0;
    let mut t: usize = 0;
    while t < outs.len()
        invariant t <= outs@.len(), total <= 0x1000_0000,
        decreases outs@.len() - t,
    {
        let n = outs[t].pd.len();
        total = if n < 0x1000_0000 - total { total + n } else { 0x1000_0000 };
        t = t + 1;
    }
    let want: usize = total >> 16;
    let mut np: usize = 1;
    while (np < workers || np < want) && np <= 512
        invariant 1 <= np <= 1024, workers <= MAX_WORKERS,
        decreases 1024 - np,
    {
        np = np * 2;
    }
    let pm: u64 = (np - 1) as u64;
    // the keys per partition, as one candidate output for the key set builder
    let mut keys: Vec<Vec<u64>> = Vec::new();
    let mut q: usize = 0;
    while q < np
        invariant q <= np, keys@.len() == q,
        decreases np - q,
    {
        keys.push(Vec::new());
        q = q + 1;
    }
    let mut t: usize = 0;
    while t < outs.len()
        invariant t <= outs@.len(), keys@.len() == np, np == pm + 1, pm < 0x10000,
        decreases outs@.len() - t,
    {
        let v: &Vec<Pend> = &outs[t].pd;
        let mut e: usize = 0;
        while e < v.len()
            invariant e <= v@.len(), keys@.len() == np, np == pm + 1, pm < 0x10000,
            decreases v@.len() - e,
        {
            let k = v[e].key as u64;
            let q = part(pm, k);
            keys[q].push(k);
            e = e + 1;
        }
        t = t + 1;
    }
    let mut cv: Vec<CandOut> = Vec::new();
    cv.push(CandOut { keys, rows: Vec::new(), cis: Vec::new(), lms: Vec::new() });
    let carc = Arc::new(cv);
    let mut bt: Vec<BuildTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, np == pm + 1, pm < 0x10000, carc@.len() == 1, carc@[0].keys@.len() == np,
            bt@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] bt@[q]).pre() && bt@[q].p == q && bt@[q].pm == pm,
        decreases np - p,
    {
        bt.push(BuildTask { cands: carc.clone(), p, pm });
        p = p + 1;
    }
    let ghost btv = bt@;
    let maps = match fork_join(dispatch, bt) { Ok(v) => v, Err(e) => return Err(e) };
    proof {
        assert forall|q: int| 0 <= q <= pm implies pmap_ok(#[trigger] maps@[q]) by {
            assert(btv[q].post(maps@[q]));
        }
        assert(maps_ok(maps@, pm));
    }
    let ghost mv = maps@;
    let marcs = Arc::new(maps);
    // the `F` orders whose key passes its partition's filter
    let nt: usize = if c.no < 65536 { 1 } else { workers };
    let ob = split(c.no, nt);
    let mut ot: Vec<OrdTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), t <= nt, nt <= 64, maps_ok(mv, pm), marcs@ == mv, bnd_ok(ob@, nt as int, c.no as int),
            ot@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] ot@[u]).pre() && ot@[u].maps@ == mv && ot@[u].lo == ob@[u]
                && ot@[u].hi == ob@[u + 1] && ot@[u].pm == pm && ot@[u].sv@ == sv,
        decreases nt - t,
    {
        proof { assert(ob@[t as int] <= ob@[t + 1]); }
        ot.push(OrdTask { c: *c, maps: marcs.clone(), lo: ob[t], hi: ob[t + 1], pm, sv: Ghost(sv) });
        t = t + 1;
    }
    let ghost otv = ot@;
    let ords = match fork_join(dispatch, ot) { Ok(v) => v, Err(e) => return Err(e) };
    proof {
        assert forall|u: int| 0 <= u < nt implies ord_out_ok(sv, mv, pm, ob@[u] as int, ob@[u + 1] as int, #[trigger] ords@[u]) by {
            assert(otv[u].post(ords@[u]));
        }
    }
    let ghost ov = ords@;
    let oarc = Arc::new(ords);
    let obarc = Arc::new(ob);
    // the flags per partition
    let mut ft: Vec<FlagTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            cols_ok(*c, sv), p <= np, np == pm + 1, maps_ok(mv, pm), marcs@ == mv, oarc@ == ov, ov.len() == nt,
            bnd_ok(obarc@, nt as int, c.no as int),
            forall|u: int| 0 <= u < nt ==> ord_out_ok(sv, mv, pm, obarc@[u] as int, obarc@[u + 1] as int, #[trigger] ov[u]),
            ft@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] ft@[q]).pre() && ft@[q].maps@ == mv && ft@[q].p == q && ft@[q].pm == pm
                && ft@[q].sv@ == sv,
        decreases np - p,
    {
        ft.push(FlagTask { maps: marcs.clone(), ords: oarc.clone(), ob: obarc.clone(), p, pm, sv: Ghost(sv) });
        p = p + 1;
    }
    let ghost ftv = ft@;
    let fls = match fork_join(dispatch, ft) { Ok(v) => v, Err(e) => return Err(e) };
    proof {
        assert forall|q: int| 0 <= q <= pm implies flags_ok(sv, mv[q].km, pm, q, (#[trigger] fls@[q])@, all_rows()) by {
            assert(ftv[q].post(fls@[q]));
        }
    }
    Ok(Flags { maps: marcs, fls, pm })
}

/// The counts `cnt` (of at least `nsel` compact indices) plus what the deferred candidates `pd` add, by their keys'
/// flags, in place; `None` only when a count would overflow.
pub fn resolve(c: &Cols, f: &Flags, cnt: Vec<u64>, pd: &Vec<Pend>, nsel: usize, Ghost(sv): Ghost<StoresView>)
    -> (r: Option<Vec<u64>>)
    requires cols_ok(*c, sv), flags_all(sv, *f), cnt@.len() >= nsel,
    ensures
        r matches Some(v) ==> v@.len() >= nsel
            && forall|ci: int| 0 <= ci < nsel ==> #[trigger] v@[ci] as int == cnt@[ci] as int + psum(sv, pd@, ci),
{
    let ghost c0 = cnt@;
    let mut v = cnt;
    proof {
        assert forall|d: int| 0 <= d < nsel implies #[trigger] v@[d] as int == c0[d] as int + psum(sv, pd@.take(0), d) by {
            assert(pd@.take(0).len() == 0);
        }
    }
    let pm = f.pm;
    let mut i: usize = 0;
    while i < pd.len()
        invariant
            cols_ok(*c, sv), flags_all(sv, *f), pm == f.pm, i <= pd@.len(), v@.len() == c0.len(), nsel <= c0.len(),
            forall|d: int| 0 <= d < nsel ==> #[trigger] v@[d] as int == c0[d] as int + psum(sv, pd@.take(i as int), d),
        decreases pd@.len() - i,
    {
        let e = pd[i];
        let k = e.key as u64;
        let q = part(pm, k);
        proof { assert(pmap_ok(f.maps@[q as int])); }
        let fl = match find(&f.maps[q].km, k) {
            Some(s) => {
                proof {
                    let km = f.maps@[q as int].km;
                    assert(flags_ok(sv, km, pm, q as int, f.fls@[q as int]@, all_rows()));
                    lemma_km_sizes(km);
                    lemma_key_back(km.keys@[s as int], e.key);
                    assert(f.fls@[q as int]@[s as int] == fdone(sv, all_rows(), km.keys@[s as int] as i64));
                }
                f.fls[q][s]
            },
            None => order_f_slow(c, e.key, Ghost(sv)),
        };
        proof { lemma_ofs_fdone(sv, e.key); }
        let ghost v0 = v@;
        if fl && e.ci < nsel {
            let x = v[e.ci];
            if x > u64::MAX - e.n {
                return None;
            }
            v.set(e.ci, x + e.n);
        }
        proof {
            assert forall|d: int| 0 <= d < nsel implies #[trigger] v@[d] as int == c0[d] as int + psum(sv, pd@.take(i + 1), d) by {
                lemma_psum_take(sv, pd@, i as int, d);
                assert(pd@[i as int] == e);
                if d == e.ci as int && fl {
                    assert(pterm(sv, e, d) == e.n as int * 1);
                } else if d == e.ci as int {
                    assert(pterm(sv, e, d) == e.n as int * 0);
                } else {
                    assert(v@[d] == v0[d]);
                }
            }
        }
        i = i + 1;
    }
    proof { assert(pd@.take(pd@.len() as int) =~= pd@); }
    Some(v)
}


/// `resolve` in a task: the counts and the deferred candidates of one scan range.
pub struct ResolveTask {
    pub c: Cols,
    pub f: Arc<Flags>,
    pub cnt: Vec<u64>,
    pub pd: Vec<Pend>,
    pub nsel: usize,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for ResolveTask {
    type Output = Option<Vec<u64>>;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& flags_all(self.sv@, *self.f)
        &&& self.cnt@.len() >= self.nsel
    }

    open spec fn post(&self, out: Option<Vec<u64>>) -> bool {
        out matches Some(v) ==> v@.len() >= self.nsel
            && forall|ci: int| 0 <= ci < self.nsel ==> #[trigger] v@[ci] as int == self.cnt@[ci] as int + psum(self.sv@, self.pd@, ci)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.pd.len() as u64)
    }

    fn run(self) -> (out: Option<Vec<u64>>) {
        let ResolveTask { c, f, cnt, pd, nsel, sv } = self;
        resolve(&c, &*f, cnt, &pd, nsel, sv)
    }
}
} // verus!
