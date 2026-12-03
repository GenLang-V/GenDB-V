//! A `$2` that ends in a dangling escape makes `LIKE` fail on the texts whose match reaches the escape and never
//! match the others. The statement then fails with the error of the first part row whose type fails; when none
//! fails, the type condition holds on every row and the general path answers. This module finds that first row by
//! parallel tasks over row ranges: each task tests a type once (a small task-local dictionary of the types that
//! passed) and stops at its first failing row.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::chars::chars;
use crate::spec::fns::like::*;
use crate::exec::chars::chars_exec;
use crate::exec::fns::like::*;
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask, MAX_WORKERS};
use crate::agent::cols::*;
use crate::agent::sem_ast::backslash;
use crate::agent::sem_sub::like_res;
use crate::agent::supp::copy_bytes;
use crate::agent::common::like_two::{lemma_escape_backslash, backslash_char};
use crate::agent::common::text_dict::*;
use crate::agent::dicts::dict_id;
use crate::agent::common::split::*;

verus! {

/// The tokens of `pat` (backslash escape).
pub open spec fn toks_of(pat: Seq<u8>) -> Seq<LikeTok> {
    like_tokens(chars(pat), Some(backslash_char()), 0)
}

/// `LIKE pat` of one text through its tokens.
fn like_one(b: &[u8], x: usize, y: usize, toks: &Vec<ETok>, Ghost(pat): Ghost<Seq<u8>>) -> (r: Result<LikeRes, SqlError>)
    requires x <= y <= b@.len(), view_toks(toks@) == toks_of(pat),
    ensures
        r is Ok <==> like_res(b@.subrange(x as int, y as int), pat) is Ok,
        r matches Err(e) ==> like_res(b@.subrange(x as int, y as int), pat) == Err::<Val, SqlError>(e),
{
    let v = copy_bytes(b, x, y);
    let tc = chars_exec(&v);
    let r = like_mt_exec(&tc, toks, 0, 0);
    proof {
        lemma_escape_backslash();
        assert(backslash() =~= seq![92u8]);
        let key = b@.subrange(x as int, y as int);
        assert(v@ == key);
        assert(like_res(key, pat) == like_value(Val::Text(key), Val::Text(pat), Val::Text(backslash())));
    }
    r
}

/// Every type of rows `lo..hi` passes (`None`), or row `a` is the first that fails, with error `e`.
#[verifier::opaque]
pub open spec fn range_ok(ptype: TextCol, pat: Seq<u8>, lo: int, hi: int, out: Option<(usize, SqlError)>) -> bool {
    match out {
        None => forall|x: int| lo <= x < hi ==> #[trigger] like_res(tval(ptype, x), pat) is Ok,
        Some((a, e)) => lo <= a < hi && like_res(tval(ptype, a as int), pat) == Err::<Val, SqlError>(e)
            && forall|x: int| lo <= x < a ==> #[trigger] like_res(tval(ptype, x), pat) is Ok,
    }
}

/// The rows `lo..hi` of a type column.
pub struct TypeErrTask {
    pub lo: usize,
    pub hi: usize,
    pub ptype: TextCol,
    pub n: Ghost<int>,
    pub toks: Arc<Vec<ETok>>,
    pub pat: Ghost<Seq<u8>>,
}

impl WorkerTask for TypeErrTask {
    /// The first row of the range whose `LIKE` fails, and its error.
    type Output = Option<(usize, SqlError)>;

    open spec fn pre(&self) -> bool {
        &&& tcol_wf(self.ptype, self.n@) && self.lo < self.hi <= self.n@
        &&& view_toks(self.toks@) == toks_of(self.pat@)
    }

    open spec fn post(&self, out: Option<(usize, SqlError)>) -> bool {
        range_ok(self.ptype, self.pat@, self.lo as int, self.hi as int, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Option<(usize, SqlError)>) {
        let lo = self.lo;
        let hi = self.hi;
        let ptype = self.ptype;
        let toks = &self.toks;
        let ghost pv = self.pat@;
        let ghost nn = self.n@;
        // Types that passed (the dictionary grows, so a lookup stays short however many there are).
        let mut d = TextDict::new(2047);
        let mut a = lo;
        while a < hi
            invariant
                lo <= a <= hi, hi <= nn, tcol_wf(ptype, nn), view_toks(toks@) == toks_of(pv), d.wf(),
                lo == self.lo, hi == self.hi, ptype == self.ptype, pv == self.pat@,
                forall|i: int| 0 <= i < d.n() ==> #[trigger] like_res(d.key(i), pv) is Ok,
                forall|x: int| lo <= x < a ==> #[trigger] like_res(tval(ptype, x), pv) is Ok,
            decreases hi - a,
        {
            let (x, y) = trange(&ptype, a, Ghost(nn));
            let f = d.find(ptype.bytes, x, y);
            if f == ABSENT {
                let ghost s = ptype.bytes@.subrange(x as int, y as int);
                match like_one(ptype.bytes, x, y, &*toks, Ghost(pv)) {
                    Ok(_) => {
                        let ghost old_keys = d.keys();
                        proof {
                            assert forall|i: int| 0 <= i < old_keys.len() implies #[trigger] like_res(old_keys[i], pv) is Ok by {
                                assert(old_keys[i] == d.key(i));
                            }
                        }
                        let _ = dict_id(&mut d, ptype.bytes, x, y);
                        proof {
                            assert(d.keys() == old_keys || d.keys() == old_keys.push(s));
                            assert forall|i: int| 0 <= i < d.n() implies #[trigger] like_res(d.key(i), pv) is Ok by {
                                assert(d.keys()[i] == d.key(i));
                                if d.keys() == old_keys {
                                    assert(like_res(old_keys[i], pv) is Ok);
                                } else if i < old_keys.len() {
                                    assert(old_keys.push(s)[i] == old_keys[i]);
                                    assert(like_res(old_keys[i], pv) is Ok);
                                } else {
                                    assert(old_keys.push(s)[i] == s);
                                }
                            }
                        }
                    },
                    Err(e) => {
                        proof {
                            assert(s == tval(ptype, a as int));
                            assert(like_res(tval(ptype, a as int), pv) == Err::<Val, SqlError>(e));
                            reveal(range_ok);
                            assert(range_ok(ptype, pv, lo as int, hi as int, Some((a, e))));
                        }
                        return Some((a, e));
                    },
                }
            } else {
                proof { assert(d.key(f as int) == tval(ptype, a as int)); }
            }
            a = a + 1;
        }
        proof { reveal(range_ok); }
        None
    }
}

/// The first part row whose type fails `LIKE p1`, and its error; `None` when every type passes.
pub fn first_type_err(ptype: TextCol, Ghost(n): Ghost<int>, p1: &[u8], workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<(usize, SqlError)>)
    requires tcol_wf(ptype, n), n >= 1, 1 <= workers <= MAX_WORKERS,
    ensures
        r is None ==> forall|x: int| 0 <= x < n ==> #[trigger] like_res(tval(ptype, x), p1@) is Ok,
        r matches Some((a, e)) ==> a < n && like_res(tval(ptype, a as int), p1@) == Err::<Val, SqlError>(e)
            && forall|x: int| 0 <= x < a ==> #[trigger] like_res(tval(ptype, x), p1@) is Ok,
{
    let pv = copy_bytes(p1, 0, p1.len());
    let pc = chars_exec(&pv);
    let esc: Option<Vec<u8>> = Some(vec![92u8]);
    let toks = like_tokens_exec(&pc, &esc);
    proof {
        lemma_escape_backslash();
        assert(p1@.subrange(0, p1@.len() as int) =~= p1@);
        assert(esc->Some_0@ =~= backslash_char());
        assert(view_toks(toks@) == toks_of(p1@));
    }
    let toks = Arc::new(toks);
    let nr = ptype.off.len() - 1;
    let rs = split_ranges(nr, 4 * workers);
    let mut tasks: Vec<TypeErrTask> = Vec::new();
    let mut t: usize = 0;
    while t < rs.len()
        invariant
            covers(rs@, n), nr == n, tcol_wf(ptype, n), view_toks(toks@) == toks_of(p1@), t <= rs@.len(), tasks@.len() == t,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).lo == rs@[j].0 && tasks@[j].hi == rs@[j].1
                && tasks@[j].ptype == ptype && tasks@[j].n@ == n && tasks@[j].pat@ == p1@ && tasks@[j].pre(),
        decreases rs@.len() - t,
    {
        proof { lemma_in_bounds(rs@, n, t as int); }
        tasks.push(TypeErrTask { lo: rs[t].0, hi: rs[t].1, ptype, n: Ghost(n), toks: toks.clone(), pat: Ghost(p1@) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    proof {
        assert forall|j: int| 0 <= j < outs@.len() implies
            #[trigger] range_ok(ptype, p1@, rs@[j].0 as int, rs@[j].1 as int, outs@[j]) by {
            assert(tv[j].post(outs@[j]));
        }
    }
    first_of(&outs, Ghost(rs@), Ghost(ptype), Ghost(p1@), Ghost(n))
}

/// The first failing row over the task outputs in range order.
fn first_of(outs: &Vec<Option<(usize, SqlError)>>, Ghost(rs): Ghost<Seq<(usize, usize)>>, Ghost(ptype): Ghost<TextCol>,
    Ghost(pat): Ghost<Seq<u8>>, Ghost(n): Ghost<int>) -> (r: Option<(usize, SqlError)>)
    requires
        covers(rs, n), outs@.len() == rs.len(),
        forall|j: int| 0 <= j < outs@.len() ==> #[trigger] range_ok(ptype, pat, rs[j].0 as int, rs[j].1 as int, outs@[j]),
    ensures
        r is None ==> forall|x: int| 0 <= x < n ==> #[trigger] like_res(tval(ptype, x), pat) is Ok,
        r matches Some((a, e)) ==> a < n && like_res(tval(ptype, a as int), pat) == Err::<Val, SqlError>(e)
            && forall|x: int| 0 <= x < a ==> #[trigger] like_res(tval(ptype, x), pat) is Ok,
{
    let k = outs.len();
    let mut t: usize = 0;
    let ghost mut done: int = 0;
    while t < k
        invariant
            covers(rs, n), k == outs@.len(), outs@.len() == rs.len(), t <= k,
            forall|j: int| 0 <= j < outs@.len() ==> #[trigger] range_ok(ptype, pat, rs[j].0 as int, rs[j].1 as int, outs@[j]),
            t < k ==> done == rs[t as int].0,
            t == k ==> done == n,
            forall|x: int| 0 <= x < done ==> #[trigger] like_res(tval(ptype, x), pat) is Ok,
        decreases k - t,
    {
        let o = outs[t];
        proof {
            assert(range_ok(ptype, pat, rs[t as int].0 as int, rs[t as int].1 as int, o));
            assert(rs[t as int].0 < rs[t as int].1);
            reveal(range_ok);
            if t + 1 < k { assert(rs[t as int].1 == rs[t + 1].0); } else { assert(rs[t as int].1 == n); }
        }
        match o {
            Some((a, e)) => {
                proof { lemma_in_bounds(rs, n, t as int); }
                return Some((a, e));
            },
            None => {},
        }
        proof {
            done = rs[t as int].1 as int;
        }
        t = t + 1;
    }
    None
}

} // verus!
