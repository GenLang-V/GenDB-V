//! The general path's nation, customer and supplier maps (`common::codemap`): nation key -> slot of the nations in
//! the region (`nfun`), then, from producer tasks over equal ranges of customer and supplier rows, customer key ->
//! slot (`cfun`) and supplier key -> slot (`sfun`) of the customers and suppliers whose nation lies in the region.
//! No key layout or row order is assumed.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work::put;
use crate::agent::model::*;
use crate::agent::contrib::*;
use crate::agent::cols::*;
use crate::agent::rows::*;
use crate::agent::codes::{part_lo, part_hi, lemma_part, pcover, lemma_pcover};
use crate::agent::common::codemap::*;
use crate::agent::common::codemap_build::*;
use crate::agent::common::zeroed::*;

verus! {

/// Largest code of the maps (slots lie below `NONE - 1`).
pub const CMAX: u32 = 254;

/// The slots of in-region nations lie below `CMAX`.
pub open spec fn slots_small(slots: Seq<u8>) -> bool {
    forall|e: int| 0 <= e < slots.len() && #[trigger] slots[e] != NONE ==> (slots[e] as u32) < CMAX
}

/// Every map code `wide(slot)` of a listed key is at most `CMAX`.
proof fn lemma_nfun_small(sv: StoresView, slots: Seq<u8>, k: i64)
    requires slots_small(slots), slots.len() == nn(sv), listed(nfun(sv, slots), k), stores_wf(sv), keys_ok(sv),
    ensures nfun(sv, slots)(k) <= CMAX, exists|e: int| 0 <= e < nn(sv) && #[trigger] n_nk(sv)[e] == k && slots[e] != NONE,
{
    assert(nfun(sv, slots)(k) == wide(nslot(sv, slots, k)));
    if !(exists|e: int| 0 <= e < nn(sv) && #[trigger] n_nk(sv)[e] == k) {
        assert(nslot(sv, slots, k) == NONE);
    }
    let e = choose|e: int| 0 <= e < nn(sv) && #[trigger] n_nk(sv)[e] == k;
    lemma_nslot_of(sv, Seq::empty(), slots, e);
    assert(nslot(sv, slots, k) == slots[e]);
    assert(slots[e] != NONE);
}

/// The nation map: the key of every nation in the region -> its slot (built by the calling thread).
pub fn nation_map(c: &Cols, slots: &Vec<u8>, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Option<CodeMap>, WorkerFailure>)
    requires cols_ok(*c, sv), keys_ok(sv), stores_wf(sv), slots@.len() == nn(sv), slots_small(slots@),
    ensures r matches Ok(Some(m)) ==> map_means(m, nfun(sv, slots@)),
{
    let ghost f = nfun(sv, slots@);
    let nnr = c.nn;
    let mut keys: Vec<i64> = vec![0i64; nnr];
    let mut codes: Vec<u32> = vec![0u32; nnr];
    let mut n: usize = 0;
    let mut kmin: i64 = i64::MAX;
    let mut kmax: i64 = i64::MIN;
    let ghost mut src: Seq<int> = Seq::empty();
    let mut e: usize = 0;
    while e < nnr
        invariant
            cols_ok(*c, sv), keys_ok(sv), stores_wf(sv), nnr == c.nn, slots@.len() == nnr, slots_small(slots@),
            e <= nnr, n <= e, keys@.len() == nnr, codes@.len() == nnr, src.len() == n,
            forall|i: int| 0 <= i < n ==> 0 <= #[trigger] src[i] < e && keys@[i] == n_nk(sv)[src[i]]
                && slots@[src[i]] != NONE && codes@[i] == slots@[src[i]] as u32 && kmin <= keys@[i] <= kmax,
            forall|e2: int| 0 <= e2 < e && #[trigger] slots@[e2] != NONE ==> exists|i: int| 0 <= i < n && src[i] == e2,
            forall|i: int| 0 <= i < n ==> kmin <= #[trigger] keys@[i] <= kmax,
        decreases nnr - e,
    {
        if slots[e] != NONE {
            let k = c.nkeys[e];
            put(&mut keys, n, k);
            put(&mut codes, n, slots[e] as u32);
            if k < kmin { kmin = k; }
            if k > kmax { kmax = k; }
            proof {
                let ghost src0 = src;
                src = src.push(e as int);
                assert forall|i: int| 0 <= i < n ==> #[trigger] src[i] == src0[i] by {}
                assert forall|e2: int| 0 <= e2 < e + 1 && #[trigger] slots@[e2] != NONE implies exists|i: int| 0 <= i < n + 1 && src[i] == e2 by {
                    if e2 == e { assert(src[n as int] == e2); } else {
                        let i = choose|i: int| 0 <= i < n && src0[i] == e2;
                        assert(src[i] == e2);
                    }
                }
            }
            n = n + 1;
        }
        e = e + 1;
    }
    let mut lists: Vec<PairList> = Vec::new();
    lists.push(PairList { keys, codes, n, kmin, kmax });
    proof {
        let ls = lists@;
        assert(list_wf(ls[0]));
        assert forall|t: int, i: int| 0 <= t < ls.len() && 0 <= i < ls[t].n implies
            listed(f, #[trigger] ls[t].keys@[i]) && f(ls[t].keys@[i]) == ls[t].codes@[i] by {
            lemma_nslot_of(sv, Seq::empty(), slots@, src[i]);
        }
        assert forall|k: i64| #[trigger] listed(f, k) implies f(k) <= CMAX
            && exists|t: int, i: int| 0 <= t < ls.len() && 0 <= i < ls[t].n && #[trigger] ls[t].keys@[i] == k by {
            lemma_nfun_small(sv, slots@, k);
            let e2 = choose|e2: int| 0 <= e2 < nn(sv) && #[trigger] n_nk(sv)[e2] == k && slots@[e2] != NONE;
            let i = choose|i: int| 0 <= i < n && src[i] == e2;
            assert(ls[0].keys@[i] == k);
        }
    }
    build_map(&Arc::new(lists), nnr, 1, CMAX, Ghost(f), dispatch)
}

/// One range of customers and one range of suppliers; the task allocates each pair list with one slot per row of its
/// range.
pub struct GCodeTask {
    pub c: Cols,
    pub nmap: Arc<CodeMap>,
    pub slots: Ghost<Seq<u8>>,
    pub clo: usize,
    pub chi: usize,
    pub slo: usize,
    pub shi: usize,
    pub sv: Ghost<StoresView>,
}

pub struct GCodeOut {
    pub cust: PairList,
    pub supp: PairList,
}

/// The pairs `l` of rows `[lo, hi)` of a table with keys `keys` and nation keys `nks`: every pair is a row's key
/// with that row's nation code, and every row whose nation code is not `ABSENT` is listed.
/// Pair `i` of `l` is the key of a row of `[lo, hi)` with that row's nation code.
pub open spec fn pair_src(l: PairList, keys: Seq<i64>, nks: Seq<i64>, lo: int, hi: int, nf: spec_fn(i64) -> u32, i: int) -> bool {
    exists|r: int| lo <= r < hi && #[trigger] keys[r] == l.keys@[i] && l.codes@[i] == nf(nks[r]) && nf(nks[r]) != ABSENT
}

pub open spec fn range_ok(l: PairList, keys: Seq<i64>, nks: Seq<i64>, lo: int, hi: int, nf: spec_fn(i64) -> u32) -> bool {
    &&& list_wf(l)
    &&& forall|i: int| 0 <= i < l.n ==> #[trigger] pair_src(l, keys, nks, lo, hi, nf, i)
    &&& forall|r: int| lo <= r < hi && nf(#[trigger] nks[r]) != ABSENT ==> exists|i: int| 0 <= i < l.n && l.keys@[i] == keys[r]
}

/// The pairs (key, nation code) of the rows `[lo, hi)` of a table with keys `keys` and nation keys `nks` whose
/// nation code is not `ABSENT`.
fn range_pairs(nmap: &CodeMap, keys: &'static [i64], nks: &'static [i64], lo: usize, hi: usize, out_keys: Vec<i64>,
    out_codes: Vec<u32>, Ghost(nf): Ghost<spec_fn(i64) -> u32>) -> (r: PairList)
    requires map_means(*nmap, nf), lo <= hi <= keys@.len(), hi <= nks@.len(), out_keys@.len() >= hi - lo,
        out_codes@.len() >= hi - lo,
    ensures range_ok(r, keys@, nks@, lo as int, hi as int, nf),
    no_unwind
{
    let mut out_keys = out_keys;
    let mut out_codes = out_codes;
    let mut n: usize = 0;
    let mut kmin: i64 = i64::MAX;
    let mut kmax: i64 = i64::MIN;
    let shape = nmap.shape;
    let groups = &nmap.groups;
    let ghost mut src: Seq<int> = Seq::empty();
    let mut i = lo;
    while i < hi
        invariant
            map_means(*nmap, nf), shape == nmap.shape, *groups == nmap.groups,
            lo <= i <= hi <= keys@.len(), hi <= nks@.len(), out_keys@.len() >= hi - lo, out_codes@.len() >= hi - lo,
            n <= i - lo, src.len() == n,
            forall|p: int| 0 <= p < n ==> lo <= #[trigger] src[p] < i && out_keys@[p] == keys@[src[p]]
                && out_codes@[p] == nf(nks@[src[p]]) && nf(nks@[src[p]]) != ABSENT && kmin <= out_keys@[p] <= kmax,
            forall|r: int| lo <= r < i && nf(#[trigger] nks@[r]) != ABSENT ==> exists|p: int| 0 <= p < n && src[p] == r,
            forall|p: int| 0 <= p < n ==> kmin <= #[trigger] out_keys@[p] <= kmax,
        decreases hi - i,
    {
        let code = map_get(&shape, groups, nks[i], Ghost(*nmap), Ghost(nf));
        if code != ABSENT {
            let k = keys[i];
            put(&mut out_keys, n, k);
            put(&mut out_codes, n, code);
            if k < kmin { kmin = k; }
            if k > kmax { kmax = k; }
            proof {
                let ghost src0 = src;
                src = src.push(i as int);
                assert forall|p: int| 0 <= p < n ==> #[trigger] src[p] == src0[p] by {}
                assert forall|r: int| lo <= r < i + 1 && nf(#[trigger] nks@[r]) != ABSENT implies exists|p: int| 0 <= p < n + 1 && src[p] == r by {
                    if r == i { assert(src[n as int] == r); } else {
                        let p = choose|p: int| 0 <= p < n && src0[p] == r;
                        assert(src[p] == r);
                    }
                }
            }
            n = n + 1;
        }
        i = i + 1;
    }
    let r = PairList { keys: out_keys, codes: out_codes, n, kmin, kmax };
    proof {
        assert(list_wf(r));
        assert forall|p: int| 0 <= p < r.n implies #[trigger] pair_src(r, keys@, nks@, lo as int, hi as int, nf, p) by {
            assert(keys@[src[p]] == r.keys@[p]);
        }
        assert forall|rr: int| lo <= rr < hi && nf(#[trigger] nks@[rr]) != ABSENT implies exists|p: int| 0 <= p < r.n && r.keys@[p] == keys@[rr] by {
            let p = choose|p: int| 0 <= p < n && src[p] == rr;
            assert(out_keys@[p] == keys@[src[p]]);
            assert(r.keys@[p] == keys@[rr]);
        }
    }
    r
}

impl WorkerTask for GCodeTask {
    type Output = GCodeOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& map_means(*self.nmap, nfun(self.sv@, self.slots@))
        &&& self.clo <= self.chi <= self.c.nc
        &&& self.slo <= self.shi <= self.c.ns
    }

    open spec fn post(&self, out: GCodeOut) -> bool {
        &&& range_ok(out.cust, c_ck(self.sv@), c_nk(self.sv@), self.clo as int, self.chi as int, nfun(self.sv@, self.slots@))
        &&& range_ok(out.supp, s_sk(self.sv@), s_nk(self.sv@), self.slo as int, self.shi as int, nfun(self.sv@, self.slots@))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.clo as u64, self.chi as u64)
    }

    fn run(self) -> (out: GCodeOut) {
        let GCodeTask { c, nmap, slots, clo, chi, slo, shi, sv } = self;
        let nm: &CodeMap = &*nmap;
        let ghost nf = nfun(sv@, slots@);
        let cust = range_pairs(nm, c.ckeys, c.cnk, clo, chi, zeroed_i64(chi - clo), zeroed_u32(chi - clo), Ghost(nf));
        let supp = range_pairs(nm, c.skeys, c.snk, slo, shi, zeroed_i64(shi - slo), zeroed_u32(shi - slo), Ghost(nf));
        GCodeOut { cust, supp }
    }
}

/// A key's map code is its row's nation code (`cfun`): keys are unique.
proof fn lemma_cust_row(sv: StoresView, slots: Seq<u8>, r: int)
    requires keys_ok(sv), 0 <= r < nc(sv),
    ensures cfun(sv, slots)(c_ck(sv)[r]) == nfun(sv, slots)(c_nk(sv)[r]),
{
    let r2 = choose|r2: int| 0 <= r2 < nc(sv) && #[trigger] c_ck(sv)[r2] == c_ck(sv)[r];
    assert(r2 == r);
}

proof fn lemma_supp_row(sv: StoresView, slots: Seq<u8>, r: int)
    requires keys_ok(sv), 0 <= r < ns(sv),
    ensures sfun(sv, slots)(s_sk(sv)[r]) == nfun(sv, slots)(s_nk(sv)[r]),
{
    let r2 = choose|r2: int| 0 <= r2 < ns(sv) && #[trigger] s_sk(sv)[r2] == s_sk(sv)[r];
    assert(r2 == r);
}

/// The lists of the tasks, over a partition of the rows of a table, list every key with code `kf(k) != ABSENT`.
proof fn lemma_lists_ok(ls: Seq<PairList>, keys: Seq<i64>, nks: Seq<i64>, n: int, nt: int, ch: int, nf: spec_fn(i64) -> u32,
    kf: spec_fn(i64) -> u32, sv: StoresView, slots: Seq<u8>)
    requires
        ls.len() == nt, 1 <= nt, 0 <= ch, nt * ch <= n, keys.len() == n, nks.len() == n,
        forall|t: int| 0 <= t < nt ==> range_ok(#[trigger] ls[t], keys, nks, part_lo(t, ch), part_hi(t, n, nt, ch), nf),
        forall|r: int| 0 <= r < n ==> kf(#[trigger] keys[r]) == nf(nks[r]),
        forall|k: i64| #[trigger] listed(kf, k) ==> kf(k) <= CMAX && exists|r: int| 0 <= r < n && #[trigger] keys[r] == k,
    ensures lists_ok(ls, kf, CMAX),
{
    assert forall|t: int, i: int| 0 <= t < ls.len() && 0 <= i < ls[t].n implies
        listed(kf, #[trigger] ls[t].keys@[i]) && kf(ls[t].keys@[i]) == ls[t].codes@[i] by {
        assert(range_ok(ls[t], keys, nks, part_lo(t, ch), part_hi(t, n, nt, ch), nf));
        lemma_part(t, n, nt, ch);
        assert(pair_src(ls[t], keys, nks, part_lo(t, ch), part_hi(t, n, nt, ch), nf, i));
        let r = choose|r: int| part_lo(t, ch) <= r < part_hi(t, n, nt, ch) && #[trigger] keys[r] == ls[t].keys@[i]
            && ls[t].codes@[i] == nf(nks[r]) && nf(nks[r]) != ABSENT;
    }
    assert forall|k: i64| #[trigger] listed(kf, k) implies kf(k) <= CMAX
        && exists|t: int, i: int| 0 <= t < ls.len() && 0 <= i < ls[t].n && #[trigger] ls[t].keys@[i] == k by {
        let r = choose|r: int| 0 <= r < n && #[trigger] keys[r] == k;
        // The part holding row `r`.
        let t = if ch == 0 { nt - 1 } else if r / ch < nt { r / ch } else { nt - 1 };
        assert(part_lo(t, ch) <= r < part_hi(t, n, nt, ch)) by {
            lemma_part(t, n, nt, ch);
            if ch > 0 {
                assert(r / ch * ch <= r) by (nonlinear_arith) requires ch > 0, r >= 0;
                assert(r < (r / ch + 1) * ch) by (nonlinear_arith) requires ch > 0, r >= 0;
                if r / ch >= nt {
                    assert(t * ch <= r) by (nonlinear_arith) requires t == nt - 1, r / ch >= nt, ch > 0, r >= 0;
                }
            }
        }
        assert(range_ok(ls[t], keys, nks, part_lo(t, ch), part_hi(t, n, nt, ch), nf));
        let i = choose|i: int| 0 <= i < ls[t].n && ls[t].keys@[i] == keys[r];
    }
    assert forall|t: int| 0 <= t < ls.len() implies list_wf(#[trigger] ls[t]) by {
        assert(range_ok(ls[t], keys, nks, part_lo(t, ch), part_hi(t, n, nt, ch), nf));
    }
}

/// The customer and supplier maps, with `nt` producer tasks and up to `nt` build tasks each.
pub fn cust_supp_maps(c: &Cols, nmap: CodeMap, nt: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(slots): Ghost<Seq<u8>>) -> (r: Result<Option<(CodeMap, CodeMap)>, WorkerFailure>)
    requires cols_ok(*c, sv), keys_ok(sv), stores_wf(sv), 1 <= nt <= MAX_WORKERS, map_means(nmap, nfun(sv, slots)),
        slots.len() == nn(sv), slots_small(slots),
    ensures r matches Ok(Some((cm, sm))) ==> map_means(cm, cfun(sv, slots)) && map_means(sm, sfun(sv, slots)),
{
    let ncu = c.nc;
    let nsu = c.ns;
    let cch = ncu / nt;
    let sch = nsu / nt;
    proof {
        assert(nt * cch <= ncu) by (nonlinear_arith) requires cch == ncu / nt, nt >= 1;
        assert(nt * sch <= nsu) by (nonlinear_arith) requires sch == nsu / nt, nt >= 1;
    }
    let nm = Arc::new(nmap);
    let mut tasks: Vec<GCodeTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), 1 <= nt <= MAX_WORKERS, t <= nt, ncu == c.nc, nsu == c.ns, nt * cch <= ncu, nt * sch <= nsu,
            map_means(*nm, nfun(sv, slots)), tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].sv@ == sv && tasks@[u].slots@ == slots
                && tasks@[u].clo == part_lo(u, cch as int) && tasks@[u].chi == part_hi(u, ncu as int, nt as int, cch as int)
                && tasks@[u].slo == part_lo(u, sch as int) && tasks@[u].shi == part_hi(u, nsu as int, nt as int, sch as int),
        decreases nt - t,
    {
        proof {
            lemma_part(t as int, ncu as int, nt as int, cch as int);
            lemma_part(t as int, nsu as int, nt as int, sch as int);
        }
        let clo = t * cch;
        let chi = if t + 1 == nt { ncu } else { (t + 1) * cch };
        let slo = t * sch;
        let shi = if t + 1 == nt { nsu } else { (t + 1) * sch };
        tasks.push(GCodeTask { c: copy_cols(c), nmap: nm.clone(), slots: Ghost(slots), clo, chi, slo, shi, sv: Ghost(sv) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let ghost ov = outs@;
    let mut clists: Vec<PairList> = Vec::new();
    let mut slists: Vec<PairList> = Vec::new();
    let mut outs = outs;
    let mut u: usize = 0;
    while u < nt
        invariant
            u <= nt, ov.len() == nt, tv.len() == nt, outs@ == ov.subrange(u as int, nt as int),
            clists@.len() == u, slists@.len() == u,
            forall|w: int| 0 <= w < u ==> #[trigger] clists@[w] == ov[w].cust,
            forall|w: int| 0 <= w < u ==> #[trigger] slists@[w] == ov[w].supp,
        decreases nt - u,
    {
        let o = outs.remove(0);
        proof {
            assert(o == ov[u as int]);
            assert(outs@ =~= ov.subrange(u as int + 1, nt as int));
        }
        let GCodeOut { cust, supp } = o;
        clists.push(cust);
        slists.push(supp);
        u = u + 1;
    }
    proof {
        let nf = nfun(sv, slots);
        assert forall|w: int| 0 <= w < nt implies range_ok(#[trigger] clists@[w], c_ck(sv), c_nk(sv), part_lo(w, cch as int),
            part_hi(w, ncu as int, nt as int, cch as int), nf) by {
            assert(tv[w].post(ov[w]));
        }
        assert forall|w: int| 0 <= w < nt implies range_ok(#[trigger] slists@[w], s_sk(sv), s_nk(sv), part_lo(w, sch as int),
            part_hi(w, nsu as int, nt as int, sch as int), nf) by {
            assert(tv[w].post(ov[w]));
            assert(tv[w].slo == part_lo(w, sch as int) && tv[w].shi == part_hi(w, nsu as int, nt as int, sch as int));
            assert(slists@[w] == ov[w].supp);
        }
        assert forall|r: int| 0 <= r < nc(sv) implies cfun(sv, slots)(#[trigger] c_ck(sv)[r]) == nf(c_nk(sv)[r]) by {
            lemma_cust_row(sv, slots, r);
        }
        assert forall|r: int| 0 <= r < ns(sv) implies sfun(sv, slots)(#[trigger] s_sk(sv)[r]) == nf(s_nk(sv)[r]) by {
            lemma_supp_row(sv, slots, r);
        }
        assert forall|k: i64| #[trigger] listed(cfun(sv, slots), k) implies cfun(sv, slots)(k) <= CMAX
            && exists|r: int| 0 <= r < nc(sv) && #[trigger] c_ck(sv)[r] == k by {
            let r = choose|r: int| 0 <= r < nc(sv) && #[trigger] c_ck(sv)[r] == k;
            lemma_cust_row(sv, slots, r);
            lemma_nfun_small(sv, slots, c_nk(sv)[r]);
        }
        assert forall|k: i64| #[trigger] listed(sfun(sv, slots), k) implies sfun(sv, slots)(k) <= CMAX
            && exists|r: int| 0 <= r < ns(sv) && #[trigger] s_sk(sv)[r] == k by {
            let r = choose|r: int| 0 <= r < ns(sv) && #[trigger] s_sk(sv)[r] == k;
            lemma_supp_row(sv, slots, r);
            lemma_nfun_small(sv, slots, s_nk(sv)[r]);
        }
        lemma_lists_ok(clists@, c_ck(sv), c_nk(sv), ncu as int, nt as int, cch as int, nf, cfun(sv, slots), sv, slots);
        lemma_lists_ok(slists@, s_sk(sv), s_nk(sv), nsu as int, nt as int, sch as int, nf, sfun(sv, slots), sv, slots);
    }
    let cmap = match build_map(&Arc::new(clists), ncu, nt, CMAX, Ghost(cfun(sv, slots)), dispatch) {
        Ok(Some(m)) => m,
        Ok(None) => return Ok(None),
        Err(e) => return Err(e),
    };
    let smap = match build_map(&Arc::new(slists), nsu, nt, CMAX, Ghost(sfun(sv, slots)), dispatch) {
        Ok(Some(m)) => m,
        Ok(None) => return Ok(None),
        Err(e) => return Err(e),
    };
    Ok(Some((cmap, smap)))
}

} // verus!
