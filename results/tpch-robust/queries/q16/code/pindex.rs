//! The index builds: one task per partition `q` builds the `IntMap` of `q` from region `q` of every producer
//! (`Regions`): for the part index the value of an entry is the group id of its code
//! (`(bid * nt + tid) * ns + j`, `gid_of_code`), for the supplier index the code itself (a supplier row).
//! Producers of supplier entries: `SuppKeyTask`, one per range of supplier rows.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::parts::{Regions, new_regions, regions_wf, region_has};
use crate::agent::common::int_map::*;
use crate::agent::common::key_index::*;

verus! {

/// The group id of a code, for `nt` types and `ns` sizes.
pub open spec fn gid_of_code(code: u64, nt: int, ns: int) -> int {
    ((code >> 32u64) as int * nt + ((code & 0xFFFF_FFFFu64) >> 3u64) as int) * ns + (code & 7u64) as int
}

/// The value of an entry's code: its group id (`gids`) or the code itself.
pub open spec fn entry_val(gids: bool, nt: int, ns: int, code: u64) -> int {
    if gids { gid_of_code(code, nt, ns) } else { code as int }
}

/// Entry `(w, i)` comes before position `(w0, i0)` of the build of region `q`.
pub open spec fn before(srcs: Seq<Regions>, q: int, w: int, i: int, w0: int, i0: int) -> bool {
    &&& 0 <= w < srcs.len() && 0 <= i < srcs[w].keys@[q]@.len()
    &&& (w < w0 || (w == w0 && i < i0))
}

/// The inputs of a build: every producer's regions are well formed, the entries of region `q` belong to partition
/// `q`, and their values fit below `NONE`.
pub open spec fn build_pre(srcs: Seq<Regions>, q: int, plan: Plan, gids: bool, nt: int, ns: int) -> bool {
    &&& plan_wf(plan) && 0 <= q < plan.count
    &&& gids ==> nt >= 0 && ns >= 1
    &&& forall|w: int| 0 <= w < srcs.len() ==> regions_wf(#[trigger] srcs[w], plan.count as int)
    &&& forall|w: int, i: int| 0 <= w < srcs.len() && 0 <= i < srcs[w].keys@[q]@.len()
        ==> plan_part(plan, #[trigger] srcs[w].keys@[q]@[i]) == q
            && 0 <= entry_val(gids, nt, ns, srcs[w].codes@[q]@[i]) < NONE
}

/// A complete build: the map holds exactly the keys of region `q`, each with the value of one of its entries.
pub open spec fn build_post(srcs: Seq<Regions>, q: int, plan: Plan, gids: bool, nt: int, ns: int, m: IntMap) -> bool {
    &&& m.wf() && m.dense == plan.dense
    &&& forall|k: i64, v: u32| #[trigger] m.has(k, v) ==> exists|w: int, i: int| 0 <= w < srcs.len()
        && 0 <= i < srcs[w].keys@[q]@.len() && #[trigger] srcs[w].keys@[q]@[i] == k
        && v as int == entry_val(gids, nt, ns, srcs[w].codes@[q]@[i])
    &&& forall|w: int, i: int| 0 <= w < srcs.len() && 0 <= i < srcs[w].keys@[q]@.len()
        ==> m.has_key(#[trigger] srcs[w].keys@[q]@[i])
    &&& forall|k: i64| #[trigger] m.has_key(k) ==> plan_part(plan, k) == q
}

/// The map holds exactly the keys of the entries before `(w, i)`, each with the value of one of its entries.
pub open spec fn built(s: Seq<Regions>, qi: int, w: int, i: int, gids: bool, nti: int, nsi: int, map: IntMap) -> bool {
    &&& forall|k: i64, v: u32| #[trigger] map.has(k, v) ==> exists|w2: int, i2: int| before(s, qi, w2, i2, w, i)
        && #[trigger] s[w2].keys@[qi]@[i2] == k && v as int == entry_val(gids, nti, nsi, s[w2].codes@[qi]@[i2])
    &&& forall|w2: int, i2: int| before(s, qi, w2, i2, w, i) ==> map.has_key(#[trigger] s[w2].keys@[qi]@[i2])
    &&& forall|k: i64| #[trigger] map.has_key(k) ==> exists|w2: int, i2: int| before(s, qi, w2, i2, w, i)
        && #[trigger] s[w2].keys@[qi]@[i2] == k
}

/// One more entry `(w, i)` inserted.
proof fn lemma_build_step(s: Seq<Regions>, qi: int, w: int, i: int, gids: bool, nti: int, nsi: int, m0: IntMap, map: IntMap,
    k: i64, v: u32)
    requires
        0 <= w < s.len(), 0 <= i < s[w].keys@[qi]@.len(), s[w].keys@[qi]@[i] == k,
        v as int == entry_val(gids, nti, nsi, s[w].codes@[qi]@[i]),
        built(s, qi, w, i, gids, nti, nsi, m0), m0.wf(), map.wf(),
        map.has_key(k),
        forall|k2: i64, v2: u32| #[trigger] map.has(k2, v2) <==> m0.has(k2, v2) || (k2 == k && v2 == v && !m0.has_key(k)),
        forall|k2: i64| #[trigger] map.has_key(k2) ==> m0.has_key(k2) || k2 == k,
    ensures built(s, qi, w, i + 1, gids, nti, nsi, map),
{
    assert forall|k2: i64, v2: u32| #[trigger] map.has(k2, v2) implies exists|w2: int, i2: int|
        before(s, qi, w2, i2, w, i + 1) && #[trigger] s[w2].keys@[qi]@[i2] == k2
        && v2 as int == entry_val(gids, nti, nsi, s[w2].codes@[qi]@[i2]) by {
        if m0.has(k2, v2) {
            let (w2, i2) = choose|w2: int, i2: int| before(s, qi, w2, i2, w, i)
                && #[trigger] s[w2].keys@[qi]@[i2] == k2 && v2 as int == entry_val(gids, nti, nsi, s[w2].codes@[qi]@[i2]);
            assert(before(s, qi, w2, i2, w, i + 1));
        } else {
            assert(before(s, qi, w, i, w, i + 1));
        }
    }
    assert forall|w2: int, i2: int| before(s, qi, w2, i2, w, i + 1) implies map.has_key(#[trigger] s[w2].keys@[qi]@[i2]) by {
        if before(s, qi, w2, i2, w, i) {
            let k2 = s[w2].keys@[qi]@[i2];
            assert(m0.has_key(k2));
            let v2 = m0.lemma_has_value(k2);
            assert(map.has(k2, v2));
        }
    }
    assert forall|k2: i64| #[trigger] map.has_key(k2) implies exists|w2: int, i2: int|
        before(s, qi, w2, i2, w, i + 1) && #[trigger] s[w2].keys@[qi]@[i2] == k2 by {
        if m0.has_key(k2) {
            let (w2, i2) = choose|w2: int, i2: int| before(s, qi, w2, i2, w, i) && #[trigger] s[w2].keys@[qi]@[i2] == k2;
            assert(before(s, qi, w2, i2, w, i + 1));
        } else {
            assert(before(s, qi, w, i, w, i + 1));
        }
    }
}

/// One partition's build.
pub struct BuildTask {
    pub q: usize,
    pub srcs: Arc<Vec<Regions>>,
    pub plan: Plan,
    pub gids: bool,
    pub nt: u64,
    pub ns: u64,
}

/// A build's result: the map, and whether every entry went in.
pub struct BuildOut {
    pub map: IntMap,
    pub ok: bool,
}

/// The value of a code (`entry_val`).
fn value_of(gids: bool, nt: u64, ns: u64, code: u64) -> (v: u64)
    requires 0 <= entry_val(gids, nt as int, ns as int, code) < NONE, gids ==> ns >= 1,
    ensures v as int == entry_val(gids, nt as int, ns as int, code),
{
    if gids {
        let b = code >> 32u64;
        let t = (code & 0xFFFF_FFFFu64) >> 3u64;
        let j = code & 7u64;
        proof {
            let tot = (b * nt + t) * ns + j;
            assert(0 <= b * nt) by (nonlinear_arith) requires 0 <= b, 0 <= nt;
            assert(b * nt + t <= (b * nt + t) * ns) by (nonlinear_arith) requires 0 <= b * nt + t, ns >= 1;
            assert(0 <= (b * nt + t) * ns) by (nonlinear_arith) requires 0 <= b * nt + t, ns >= 1;
            assert(tot < NONE);
        }
        (b * nt + t) * ns + j
    } else {
        code
    }
}

impl WorkerTask for BuildTask {
    type Output = BuildOut;

    open spec fn pre(&self) -> bool {
        build_pre(self.srcs@, self.q as int, self.plan, self.gids, self.nt as int, self.ns as int)
    }

    open spec fn post(&self, out: BuildOut) -> bool {
        &&& out.map.wf() && out.map.dense == self.plan.dense
        &&& out.ok ==> build_post(self.srcs@, self.q as int, self.plan, self.gids, self.nt as int, self.ns as int, out.map)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.q as u64, self.q as u64)
    }

    fn run(self) -> (out: BuildOut) {
        let BuildTask { q, srcs, plan, gids, nt, ns } = self;
        let ghost s = srcs@;
        let ghost (qi, nti, nsi) = (q as int, nt as int, ns as int);
        let n = srcs.len();
        let mut m: usize = 0;
        let mut w: usize = 0;
        while w < n
            invariant n == s.len(), w <= n, build_pre(s, qi, plan, gids, nti, nsi), s == srcs@, q == qi,
            decreases n - w,
        {
            proof { assert(regions_wf(s[w as int], plan.count as int)); }
            let l = srcs[w].keys[q].len();
            m = if m <= usize::MAX - l { m + l } else { usize::MAX };
            w = w + 1;
        }
        let mask = map_mask(&plan, m);
        // A dense map holds the run of partition `q`, from `base + q * 2^shift`.
        let mut lo: i64 = 0;
        if plan.dense {
            let sh = plan.shift;
            let w = 1u64 << sh;
            assert(w <= 0x800_0000u64) by (bit_vector) requires sh < 28, w == 1u64 << sh;
            let qq = q as u64;
            if qq > 0xFFFF_FFFFu64 {
                return BuildOut { map: IntMap::new(0, plan.dense, 0, plan.seed), ok: false };
            }
            assert(qq * w <= 0xFFFF_FFFFu64 * 0x800_0000u64) by (nonlinear_arith) requires qq <= 0xFFFF_FFFFu64, w <= 0x800_0000u64;
            let start = plan.base as i128 + (qq * w) as i128;
            if start + mask as i128 > i64::MAX as i128 {
                return BuildOut { map: IntMap::new(0, plan.dense, 0, plan.seed), ok: false };
            }
            lo = start as i64;
        }
        let mut map = IntMap::new(mask, plan.dense, lo, plan.seed);
        let mut failed = false;
        let mut w: usize = 0;
        while w < n && !failed
            invariant
                n == s.len(), w <= n, build_pre(s, qi, plan, gids, nti, nsi), s == srcs@, q == qi, nt == nti, ns == nsi,
                map.wf(), map.dense == plan.dense,
                !failed ==> built(s, qi, w as int, 0, gids, nti, nsi, map),
            decreases n - w,
        {
            proof { assert(regions_wf(s[w as int], plan.count as int)); }
            let keys = &srcs[w].keys[q];
            let codes = &srcs[w].codes[q];
            let len = keys.len();
            let mut i: usize = 0;
            while i < len && !failed
                invariant
                    n == s.len(), w < n, i <= len, len == s[w as int].keys@[qi]@.len(), len == s[w as int].codes@[qi]@.len(),
                    keys@ == s[w as int].keys@[qi]@, codes@ == s[w as int].codes@[qi]@,
                    build_pre(s, qi, plan, gids, nti, nsi), nt == nti, ns == nsi,
                    map.wf(), map.dense == plan.dense,
                    !failed ==> built(s, qi, w as int, i as int, gids, nti, nsi, map),
                    failed ==> i >= 1,
                decreases len - i,
            {
                let code = codes[i];
                let k = keys[i];
                proof { assert(0 <= entry_val(gids, nti, nsi, s[w as int].codes@[qi]@[i as int]) < NONE); }
                let v = value_of(gids, nt, ns, code);
                let ghost m0 = map;
                if !map.insert(k, v as u32) {
                    failed = true;
                } else {
                    proof { lemma_build_step(s, qi, w as int, i as int, gids, nti, nsi, m0, map, k, v as u32); }
                }
                i = i + 1;
            }
            proof {
                if !failed {
                    assert forall|w2: int, i2: int| before(s, qi, w2, i2, w as int, len as int) <==> before(s, qi, w2, i2, w + 1, 0) by {}
                    assert(built(s, qi, w + 1, 0, gids, nti, nsi, map));
                }
            }
            w = w + 1;
        }
        if failed {
            return BuildOut { map, ok: false };
        }
        proof {
            assert(built(s, qi, n as int, 0, gids, nti, nsi, map));
            assert forall|k: i64| #[trigger] map.has_key(k) implies plan_part(plan, k) == qi by {
                let (w2, i2) = choose|w2: int, i2: int| before(s, qi, w2, i2, n as int, 0) && #[trigger] s[w2].keys@[qi]@[i2] == k;
            }
            assert forall|w2: int, i2: int| 0 <= w2 < s.len() && 0 <= i2 < s[w2].keys@[qi]@.len()
                implies map.has_key(#[trigger] s[w2].keys@[qi]@[i2]) by {
                assert(before(s, qi, w2, i2, n as int, 0));
            }
        }
        BuildOut { map, ok: true }
    }
}

/// The supplier entries of rows `lo..hi`: the key of row `b` with code `b`, in the region of its partition.
pub open spec fn supp_regions_ok(reg: Regions, keys: Seq<i64>, lo: int, hi: int, plan: Plan) -> bool {
    &&& regions_wf(reg, plan.count as int)
    &&& forall|q: int, i: int| 0 <= q < plan.count && 0 <= i < reg.keys@[q]@.len() ==> plan_part(plan, #[trigger] reg.keys@[q]@[i]) == q
        && lo <= reg.codes@[q]@[i] < hi && keys[reg.codes@[q]@[i] as int] == reg.keys@[q]@[i]
    &&& forall|b: int| lo <= b < hi ==> #[trigger] region_has(reg, plan_part(plan, keys[b]), keys[b], b as u64)
}

/// One range of supplier rows: their keys and rows in the regions of the keys' partitions.
pub struct SuppKeyTask {
    pub lo: usize,
    pub hi: usize,
    pub keys: &'static [i64],
    pub plan: Plan,
}

impl WorkerTask for SuppKeyTask {
    type Output = Regions;

    open spec fn pre(&self) -> bool {
        &&& plan_wf(self.plan) && self.lo <= self.hi <= self.keys@.len()
        &&& forall|b: int| 0 <= b < self.keys@.len() ==> 0 <= #[trigger] plan_part(self.plan, self.keys@[b])
    }

    open spec fn post(&self, out: Regions) -> bool {
        supp_regions_ok(out, self.keys@, self.lo as int, self.hi as int, self.plan)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Regions) {
        let SuppKeyTask { lo, hi, keys, plan } = self;
        let mut reg = new_regions(plan.count);
        let mut b = lo;
        while b < hi
            invariant
                plan_wf(plan), lo <= b <= hi, hi <= keys@.len(),
                forall|x: int| 0 <= x < keys@.len() ==> 0 <= #[trigger] plan_part(plan, keys@[x]),
                supp_regions_ok(reg, keys@, lo as int, b as int, plan),
            decreases hi - b,
        {
            let k = keys[b];
            let q = plan_part_exec(&plan, k);
            proof { assert(0 <= plan_part(plan, keys@[b as int])); }
            let ghost r0 = reg;
            reg.keys[q].push(k);
            reg.codes[q].push(b as u64);
            proof {
                assert forall|x: int| 0 <= x < plan.count && x != q implies reg.keys@[x] == r0.keys@[x] && reg.codes@[x] == r0.codes@[x] by {}
                assert(reg.keys@[q as int]@ == r0.keys@[q as int]@.push(k));
                assert(reg.codes@[q as int]@ == r0.codes@[q as int]@.push(b as u64));
                assert forall|x: int, i: int| 0 <= x < plan.count && 0 <= i < reg.keys@[x]@.len() implies
                    plan_part(plan, #[trigger] reg.keys@[x]@[i]) == x && lo <= reg.codes@[x]@[i] < b + 1
                    && keys@[reg.codes@[x]@[i] as int] == reg.keys@[x]@[i] by {
                    if !(x == q as int && i == r0.keys@[x]@.len()) {
                        assert(reg.keys@[x]@[i] == r0.keys@[x]@[i] && reg.codes@[x]@[i] == r0.codes@[x]@[i]);
                    }
                }
                assert forall|y: int| lo <= y < b + 1 implies #[trigger] region_has(reg, plan_part(plan, keys@[y]), keys@[y], y as u64) by {
                    if y == b as int {
                        let i = r0.keys@[q as int]@.len() as int;
                        assert(reg.keys@[q as int]@[i] == k && reg.codes@[q as int]@[i] == b as u64);
                    } else {
                        let x = plan_part(plan, keys@[y]);
                        assert(region_has(r0, x, keys@[y], y as u64));
                        assert(0 <= x < plan.count);
                        let i = choose|i: int| 0 <= i < r0.keys@[x]@.len() && #[trigger] r0.keys@[x]@[i] == keys@[y] && r0.codes@[x]@[i] == y as u64;
                        assert(reg.keys@[x]@[i] == keys@[y] && reg.codes@[x]@[i] == y as u64);
                    }
                }
            }
            b = b + 1;
        }
        reg
    }
}

} // verus!
