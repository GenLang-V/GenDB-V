//! Relations of the engine: materialized relations (`MRel`, columns of borrowed values), the inputs of a FROM block
//! (a base table or a materialized relation), tuples of row ids over the inputs (one id per input, `NULL_ID` for a
//! NULL-padded LEFT JOIN side) with the row they stand for, and the evaluation environment (outer context, inputs,
//! column positions) that expressions read through `read_col`.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::spec::relation::null_row;
use crate::spec::typing::db_wf;
use crate::schema::schema_spec;
use crate::flat_tables::TABLE_COUNT;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;

verus! {

/// The id standing for a NULL-padded row (LEFT JOIN without a match).
pub const NULL_ID: u32 = 0xffff_ffff;

/// A materialized relation: `width` columns of `len` values each.
pub struct MRel<'a> {
    pub width: usize,
    pub len: usize,
    pub cols: Vec<Vec<SVal<'a>>>,
}

pub open spec fn mrel_wf<'a>(m: &MRel<'a>) -> bool {
    &&& m.cols@.len() == m.width
    &&& m.len < NULL_ID
    &&& forall|c: int| 0 <= c < m.width ==> (#[trigger] m.cols@[c])@.len() == m.len
    &&& forall|c: int, i: int| 0 <= c < m.width && 0 <= i < m.len ==> sval_ok(#[trigger] m.cols@[c]@[i])
}

pub open spec fn mrel_row<'a>(m: &MRel<'a>, i: int) -> Row {
    Seq::new(m.width as nat, |c: int| m.cols@[c]@[i]@)
}

pub open spec fn mrel_rows<'a>(m: &MRel<'a>) -> Seq<Row> {
    Seq::new(m.len as nat, |i: int| mrel_row(m, i))
}

/// One input of a FROM block.
pub enum Input<'a> {
    /// Base table `t` (rows in canonical order).
    Base(usize),
    /// A materialized relation (a derived table or subquery result).
    Mat(MRel<'a>),
}

pub open spec fn input_len<'a>(db: Database, inp: &Input<'a>) -> nat {
    match inp {
        Input::Base(t) => db.tables[*t as int].len(),
        Input::Mat(m) => m.len as nat,
    }
}

pub open spec fn input_width<'a>(inp: &Input<'a>) -> nat {
    match inp {
        Input::Base(t) => table_width(*t as int),
        Input::Mat(m) => m.width as nat,
    }
}

pub open spec fn input_rows<'a>(db: Database, inp: &Input<'a>) -> Seq<Row> {
    match inp {
        Input::Base(t) => db.tables[*t as int],
        Input::Mat(m) => mrel_rows(m),
    }
}

pub open spec fn input_wf<'a>(db: Database, inp: &Input<'a>) -> bool {
    match inp {
        Input::Base(t) => *t < TABLE_COUNT && db.tables[*t as int].len() < NULL_ID,
        Input::Mat(m) => mrel_wf(m),
    }
}

pub open spec fn slot_row<'a>(db: Database, inp: &Input<'a>, id: u32) -> Row {
    if id == NULL_ID { null_row(input_width(inp)) } else { input_rows(db, inp)[id as int] }
}

pub open spec fn prefix_width<'a>(inputs: Seq<Input<'a>>, k: nat) -> nat
    decreases k,
{
    if k == 0 { 0 } else { prefix_width(inputs, (k - 1) as nat) + input_width(&inputs[k - 1]) }
}

pub open spec fn tuple_row_k<'a>(db: Database, inputs: Seq<Input<'a>>, tup: Seq<u32>, k: nat) -> Row
    decreases k,
{
    if k == 0 { Seq::empty() } else { tuple_row_k(db, inputs, tup, (k - 1) as nat) + slot_row(db, &inputs[k - 1], tup[k - 1]) }
}

pub open spec fn tuple_row<'a>(db: Database, inputs: Seq<Input<'a>>, tup: Seq<u32>) -> Row {
    tuple_row_k(db, inputs, tup, inputs.len())
}

/// Every input is well formed and the inputs are not too many for ids.
pub open spec fn inputs_wf<'a>(db: Database, inputs: Seq<Input<'a>>) -> bool {
    forall|k: int| 0 <= k < inputs.len() ==> input_wf(db, #[trigger] &inputs[k])
}

pub open spec fn tuple_ok<'a>(db: Database, inputs: Seq<Input<'a>>, tup: Seq<u32>) -> bool {
    &&& tup.len() == inputs.len()
    &&& forall|k: int| 0 <= k < inputs.len() ==> (#[trigger] tup[k] == NULL_ID || tup[k] < input_len(db, &inputs[k]))
}

/// `posmap[p] == (k, c)`: position `p` of a tuple's row is column `c` of input `k`.
pub open spec fn posmap_ok<'a>(posmap: Seq<(usize, usize)>, inputs: Seq<Input<'a>>) -> bool {
    &&& posmap.len() == prefix_width(inputs, inputs.len())
    &&& forall|p: int| 0 <= p < posmap.len() ==> {
        let (k, c) = #[trigger] posmap[p];
        &&& k < inputs.len()
        &&& c < input_width(&inputs[k as int])
        &&& p == prefix_width(inputs, k as nat) + c
    }
}

/// The environment of a FROM block's evaluation: the outer context, the base tables, the inputs and the column map.
pub struct Env<'a, 'b> {
    pub ctx: &'b Vec<SVal<'a>>,
    pub tabs: &'b Tables,
    pub inputs: &'b Vec<Input<'a>>,
    pub posmap: &'b Vec<(usize, usize)>,
}

pub open spec fn env_ok<'a, 'b>(env: &Env<'a, 'b>, db: Database) -> bool {
    &&& tables_ok(env.tabs, db)
    &&& inputs_wf(db, env.inputs@)
    &&& posmap_ok(env.posmap@, env.inputs@)
    &&& svals_ok(env.ctx@)
}

pub open spec fn env_row<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>) -> Row {
    svals_view(env.ctx@) + tuple_row(db, env.inputs@, tup)
}

pub proof fn lemma_slot_row_len<'a>(db: Database, inp: &Input<'a>, id: u32)
    requires
        db.schema == schema_spec(),
        db_wf(db),
        db.tables.len() == TABLE_COUNT,
        input_wf(db, inp),
        id == NULL_ID || id < input_len(db, inp),
    ensures
        slot_row(db, inp, id).len() == input_width(inp),
{
    if id != NULL_ID {
        match inp {
            Input::Base(t) => {
                lemma_table_row(db, *t as int, id as int);
            },
            Input::Mat(m) => {},
        }
    }
}

pub proof fn lemma_tuple_row_k<'a>(db: Database, inputs: Seq<Input<'a>>, tup: Seq<u32>, k: nat)
    requires
        db.schema == schema_spec(),
        db_wf(db),
        db.tables.len() == TABLE_COUNT,
        inputs_wf(db, inputs),
        tuple_ok(db, inputs, tup),
        k <= inputs.len(),
    ensures
        tuple_row_k(db, inputs, tup, k).len() == prefix_width(inputs, k),
        forall|j: nat, c: int| j < k && 0 <= c < input_width(&inputs[j as int]) ==>
            #[trigger] tuple_row_k(db, inputs, tup, k)[prefix_width(inputs, j) + c] == slot_row(db, &inputs[j as int], tup[j as int])[c],
    decreases k,
{
    if k > 0 {
        let k1 = (k - 1) as nat;
        lemma_tuple_row_k(db, inputs, tup, k1);
        assert(input_wf(db, &inputs[k1 as int]));
        lemma_slot_row_len(db, &inputs[k1 as int], tup[k1 as int]);
        let a = tuple_row_k(db, inputs, tup, k1);
        let b = slot_row(db, &inputs[k1 as int], tup[k1 as int]);
        assert forall|j: nat, c: int| j < k && 0 <= c < input_width(&inputs[j as int]) implies
            #[trigger] tuple_row_k(db, inputs, tup, k)[prefix_width(inputs, j) + c] == slot_row(db, &inputs[j as int], tup[j as int])[c] by {
            if j < k1 {
                lemma_prefix_width_mono(inputs, (j + 1) as nat, k1);
                assert(prefix_width(inputs, (j + 1) as nat) == prefix_width(inputs, j) + input_width(&inputs[j as int]));
                assert((a + b)[prefix_width(inputs, j) + c] == a[prefix_width(inputs, j) + c]);
            } else {
                assert(j == k1);
                assert((a + b)[prefix_width(inputs, j) + c] == b[c]);
            }
        }
    }
}

pub proof fn lemma_prefix_width_mono<'a>(inputs: Seq<Input<'a>>, j: nat, k: nat)
    requires j <= k,
    ensures prefix_width(inputs, j) <= prefix_width(inputs, k),
    decreases k,
{
    if j < k {
        lemma_prefix_width_mono(inputs, j, (k - 1) as nat);
    }
}

pub fn read_col<'a, 'b>(env: &Env<'a, 'b>, tup: &Vec<u32>, i: usize, Ghost(db): Ghost<Database>) -> (r: Option<SVal<'a>>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
    ensures
        match r {
            Some(v) => i < env_row(db, env, tup@).len() && v@ == env_row(db, env, tup@)[i as int] && sval_ok(v),
            None => i >= env_row(db, env, tup@).len(),
        },
{
    let ghost row = tuple_row(db, env.inputs@, tup@);
    proof {
        lemma_tuple_row_k(db, env.inputs@, tup@, env.inputs@.len());
    }
    let n = env.ctx.len();
    if i < n {
        let v = env.ctx[i];
        proof {
            assert(svals_view(env.ctx@)[i as int] == v@);
            assert(env_row(db, env, tup@)[i as int] == svals_view(env.ctx@)[i as int]);
        }
        return Some(v);
    }
    let p = i - n;
    if p >= env.posmap.len() {
        return None;
    }
    let (k, c) = env.posmap[p];
    proof {
        assert(env.posmap@[p as int] == (k, c));
        assert(k < env.inputs@.len() && c < input_width(&env.inputs@[k as int]));
        assert(p == prefix_width(env.inputs@, k as nat) + c);
        assert(env_row(db, env, tup@)[i as int] == row[p as int]);
        assert(tuple_row_k(db, env.inputs@, tup@, env.inputs@.len())[prefix_width(env.inputs@, k as nat) + (c as int)]
            == slot_row(db, &env.inputs@[k as int], tup@[k as int])[c as int]);
        assert(row[p as int] == slot_row(db, &env.inputs@[k as int], tup@[k as int])[c as int]);
        assert(input_wf(db, &env.inputs@[k as int]));
    }
    let id = tup[k];
    if id == NULL_ID {
        proof {
            assert(slot_row(db, &env.inputs@[k as int], id) == null_row(input_width(&env.inputs@[k as int])));
        }
        return Some(SVal::Null);
    }
    match &env.inputs[k] {
        Input::Base(t) => {
            let v = cell(env.tabs, *t, c, id as usize, Ghost(db));
            Some(v)
        },
        Input::Mat(m) => {
            let v = m.cols[c][id as usize];
            proof {
                assert(mrel_rows(m)[id as int] == mrel_row(m, id as int));
            }
            Some(v)
        },
    }
}

// ------------------------------------------------------------------------------------------- tuple lists

/// A list of `n` tuples over the inputs of a block, column-major: `ids[k][r]` is the id of input `k` in tuple `r`.
pub struct RowSet {
    pub n: usize,
    pub ids: Vec<Vec<u32>>,
}

pub open spec fn src_tuple(rs: &RowSet, r: int) -> Seq<u32> {
    Seq::new(rs.ids@.len(), |k: int| rs.ids@[k]@[r])
}

pub open spec fn rowset_wf<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet) -> bool {
    &&& rs.ids@.len() == inputs.len()
    &&& forall|k: int| 0 <= k < inputs.len() ==> (#[trigger] rs.ids@[k])@.len() == rs.n
    &&& forall|r: int| 0 <= r < rs.n ==> tuple_ok(db, inputs, #[trigger] src_tuple(rs, r))
}

pub open spec fn src_rows<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet) -> Seq<Row> {
    Seq::new(rs.n as nat, |r: int| tuple_row(db, inputs, src_tuple(rs, r)))
}

/// A tuple with a row of every input (no NULL padding): a row of the inputs' product.
pub open spec fn full_tuple<'a>(db: Database, inputs: Seq<Input<'a>>, tup: Seq<u32>) -> bool {
    &&& tup.len() == inputs.len()
    &&& forall|k: int| 0 <= k < inputs.len() ==> #[trigger] tup[k] < input_len(db, &inputs[k])
}

// ------------------------------------------------------------------------------------------- outcomes

pub open spec fn bag_ok(db: Database, ctx: Row, q: Query, rows: Seq<Row>) -> bool {
    &&& eval_query(db, ctx, q) is Ok
    &&& eval_query(db, ctx, q)->Ok_0.to_multiset() == rows.to_multiset()
}

// ------------------------------------------------------------------------------------------- FROM blocks

pub open spec fn conj_true<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, p: Pred) -> bool {
    eval_pred(db, env_row(db, env, tup), p) == Ok::<Truth, SqlError>(Truth::True)
}

pub open spec fn conjs_total<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<Pred>) -> bool {
    forall|j: int, tup: Seq<u32>| 0 <= j < conjs.len() && full_tuple(db, env.inputs@, tup) ==>
        #[trigger] eval_pred(db, env_row(db, env, tup), conjs[j]) is Ok
}

pub open spec fn all_true<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, conjs: Seq<Pred>) -> bool {
    forall|j: int| 0 <= j < conjs.len() ==> #[trigger] conj_true(db, env, tup, conjs[j])
}

/// The tuple list holds exactly the full tuples on which every conjunct is `True`, each once.
pub open spec fn block_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<Pred>, rs: &RowSet) -> bool {
    &&& forall|r: int| 0 <= r < rs.n ==> full_tuple(db, env.inputs@, #[trigger] src_tuple(rs, r))
    &&& forall|r: int| 0 <= r < rs.n ==> all_true(db, env, #[trigger] src_tuple(rs, r), conjs)
    &&& forall|r1: int, r2: int| 0 <= r1 < rs.n && 0 <= r2 < rs.n && r1 != r2 ==>
            #[trigger] src_tuple(rs, r1) != #[trigger] src_tuple(rs, r2)
    &&& forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] all_true(db, env, tup, conjs) ==>
            exists|r: int| 0 <= r < rs.n && #[trigger] src_tuple(rs, r) == tup
}

pub open spec fn conj_views<'a>(cs: Seq<&'a EPred>) -> Seq<Pred> {
    cs.map_values(|p: &'a EPred| view_pred(*p))
}

pub open spec fn prod_leaves(q: Query) -> Seq<Query>
    decreases q,
{
    match q {
        Query::Product { left, right } => prod_leaves(*left) + prod_leaves(*right),
        _ => seq![q],
    }
}

pub open spec fn and_conjs(p: Pred) -> Seq<Pred>
    decreases p,
{
    match p {
        Pred::And(a, b) => and_conjs(*a) + and_conjs(*b),
        _ => seq![p],
    }
}

pub open spec fn leaf_ok<'a>(db: Database, ctx: Row, leaf: Query, inp: &Input<'a>) -> bool {
    match inp {
        Input::Base(t) => leaf == Query::Table(*t as nat),
        Input::Mat(m) => bag_ok(db, ctx, leaf, mrel_rows(m)),
    }
}

/// `q` is a FROM block over `inputs` with conjuncts `conjs`: a product tree of the inputs' leaves, under one
/// optional WHERE (`Filter`) whose condition flattens to `conjs` (no WHERE: no conjunct).
pub open spec fn block_query_ok<'a>(db: Database, ctx: Row, q: Query, inputs: Seq<Input<'a>>, conjs: Seq<Pred>) -> bool {
    let tree = match q { Query::Filter { pred, input } => *input, _ => q };
    &&& match q { Query::Filter { pred, input } => conjs == and_conjs(pred), _ => conjs.len() == 0 }
    &&& prod_leaves(tree).len() == inputs.len()
    &&& forall|k: int| 0 <= k < inputs.len() ==> leaf_ok(db, ctx, #[trigger] prod_leaves(tree)[k], &inputs[k])
}

pub open spec fn where_pass(db: Database, c: Row, p: Pred) -> spec_fn(Row) -> bool {
    |x: Row| eval_pred(db, c + x, p) == Ok::<Truth, SqlError>(Truth::True)
}

pub proof fn lemma_conjs_atoms(p: Pred)
    ensures forall|k: int| 0 <= k < and_conjs(p).len() ==> !(#[trigger] and_conjs(p)[k] is And),
    decreases p,
{
    match p {
        Pred::And(a, b) => {
            lemma_conjs_atoms(*a);
            lemma_conjs_atoms(*b);
            let (ca, cb) = (and_conjs(*a), and_conjs(*b));
            assert forall|k: int| 0 <= k < and_conjs(p).len() implies !(#[trigger] and_conjs(p)[k] is And) by {
                if k < ca.len() {
                    assert(and_conjs(p)[k] == ca[k]);
                } else {
                    assert(and_conjs(p)[k] == cb[k - ca.len()]);
                }
            }
        },
        _ => {},
    }
}

pub proof fn lemma_and_conjs(db: Database, e: Row, p: Pred)
    requires forall|c: int| 0 <= c < and_conjs(p).len() ==> #[trigger] eval_pred(db, e, and_conjs(p)[c]) is Ok,
    ensures
        eval_pred(db, e, p) is Ok,
        (eval_pred(db, e, p) == Ok::<Truth, SqlError>(Truth::True)) == (forall|c: int| 0 <= c < and_conjs(p).len()
            ==> #[trigger] eval_pred(db, e, and_conjs(p)[c]) == Ok::<Truth, SqlError>(Truth::True)),
    decreases p,
{
    match p {
        Pred::And(a, b) => {
            let ca = and_conjs(*a);
            let cb = and_conjs(*b);
            assert(and_conjs(p) == ca + cb);
            assert forall|c: int| 0 <= c < ca.len() implies #[trigger] eval_pred(db, e, ca[c]) is Ok by {
                assert(and_conjs(p)[c] == ca[c]);
            }
            assert forall|c: int| 0 <= c < cb.len() implies #[trigger] eval_pred(db, e, cb[c]) is Ok by {
                assert(and_conjs(p)[ca.len() + c] == cb[c]);
            }
            lemma_and_conjs(db, e, *a);
            lemma_and_conjs(db, e, *b);
            let all = forall|c: int| 0 <= c < and_conjs(p).len()
                ==> #[trigger] eval_pred(db, e, and_conjs(p)[c]) == Ok::<Truth, SqlError>(Truth::True);
            if all {
                assert forall|c: int| 0 <= c < ca.len() implies #[trigger] eval_pred(db, e, ca[c]) == Ok::<Truth, SqlError>(Truth::True) by {
                    assert(and_conjs(p)[c] == ca[c]);
                }
                assert forall|c: int| 0 <= c < cb.len() implies #[trigger] eval_pred(db, e, cb[c]) == Ok::<Truth, SqlError>(Truth::True) by {
                    assert(and_conjs(p)[ca.len() + c] == cb[c]);
                }
            }
            if eval_pred(db, e, p) == Ok::<Truth, SqlError>(Truth::True) {
                assert forall|c: int| 0 <= c < and_conjs(p).len()
                    implies #[trigger] eval_pred(db, e, and_conjs(p)[c]) == Ok::<Truth, SqlError>(Truth::True) by {
                    if c < ca.len() {
                        assert(and_conjs(p)[c] == ca[c]);
                    } else {
                        assert(and_conjs(p)[c] == cb[c - ca.len()]);
                    }
                }
            }
        },
        _ => {
            assert(and_conjs(p) == seq![p]);
            assert(and_conjs(p)[0] == p);
        },
    }
}

} // verus!
