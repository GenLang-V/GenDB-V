//! The shape of a FROM block: the leaves of its product tree and its WHERE conjuncts, the column positions of its
//! inputs, the arity of its leaves, and the statement a FROM block stands for (`block_spec`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::relations::inputs_and_tuples::{
    prod_leaves, conj_views, and_conjs, Input, inputs_wf, posmap_ok, prefix_width, input_width, input_wf
};
use crate::agent::storage_access::base_tables::{Tables, tables_ok, table_ok};

verus! {

pub open spec fn qviews<'a>(s: Seq<&'a EQuery>) -> Seq<Query> {
    s.map_values(|q: &'a EQuery| view_query(*q))
}

pub fn collect_leaves<'a>(q: &'a EQuery, out: &mut Vec<&'a EQuery>)
    ensures qviews(final(out)@) == qviews(old(out)@) + prod_leaves(view_query(*q)),
    decreases q,
{
    match q {
        EQuery::Product { left, right } => {
            let ghost o0 = qviews(out@);
            collect_leaves(left, out);
            collect_leaves(right, out);
            proof {
                assert(prod_leaves(view_query(*q)) == prod_leaves(view_query(**left)) + prod_leaves(view_query(**right)));
                assert(o0 + prod_leaves(view_query(**left)) + prod_leaves(view_query(**right))
                    =~= o0 + (prod_leaves(view_query(**left)) + prod_leaves(view_query(**right))));
            }
        },
        _ => {
            let ghost o0 = out@;
            out.push(q);
            proof {
                assert(prod_leaves(view_query(*q)) == seq![view_query(*q)]);
                assert(qviews(out@) =~= qviews(o0) + seq![view_query(*q)]);
            }
        },
    }
}

pub fn collect_conjs<'a>(p: &'a EPred, out: &mut Vec<&'a EPred>)
    ensures conj_views(final(out)@) == conj_views(old(out)@) + and_conjs(view_pred(*p)),
    decreases p,
{
    match p {
        EPred::And(a, b) => {
            let ghost o0 = conj_views(out@);
            collect_conjs(a, out);
            collect_conjs(b, out);
            proof {
                assert(and_conjs(view_pred(*p)) == and_conjs(view_pred(**a)) + and_conjs(view_pred(**b)));
                assert(o0 + and_conjs(view_pred(**a)) + and_conjs(view_pred(**b))
                    =~= o0 + (and_conjs(view_pred(**a)) + and_conjs(view_pred(**b))));
            }
        },
        _ => {
            let ghost o0 = out@;
            out.push(p);
            proof {
                assert(and_conjs(view_pred(*p)) == seq![view_pred(*p)]);
                assert(conj_views(out@) =~= conj_views(o0) + seq![view_pred(*p)]);
            }
        },
    }
}

pub fn make_posmap<'a>(inputs: &Vec<Input<'a>>, tabs: &Tables, Ghost(db): Ghost<Database>) -> (pm: Vec<(usize, usize)>)
    requires
        tables_ok(tabs, db),
        inputs_wf(db, inputs@),
    ensures
        posmap_ok(pm@, inputs@),
{
    let mut pm: Vec<(usize, usize)> = Vec::new();
    let m = inputs.len();
    let mut k: usize = 0;
    while k < m
        invariant
            tables_ok(tabs, db),
            inputs_wf(db, inputs@),
            m == inputs@.len(),
            k <= m,
            pm@.len() == prefix_width(inputs@, k as nat),
            forall|p: int| 0 <= p < pm@.len() ==> {
                let (kk, c) = #[trigger] pm@[p];
                &&& kk < k
                &&& c < input_width(&inputs@[kk as int])
                &&& p == prefix_width(inputs@, kk as nat) + c
            },
        decreases m - k,
    {
        let w: usize = match &inputs[k] {
            Input::Base(t) => {
                proof {
                    assert(input_wf(db, &inputs@[k as int]));
                    assert(table_ok(tabs, db, *t as int));
                }
                tabs.ncols[*t]
            },
            Input::Mat(mr) => mr.width,
        };
        proof {
            assert(w == input_width(&inputs@[k as int]));
        }
        let ghost base = pm@.len();
        let mut c: usize = 0;
        while c < w
            invariant
                m == inputs@.len(),
                k < m,
                w == input_width(&inputs@[k as int]),
                c <= w,
                base == prefix_width(inputs@, k as nat),
                pm@.len() == base + c,
                forall|p: int| 0 <= p < pm@.len() ==> {
                    let (kk, cc) = #[trigger] pm@[p];
                    &&& kk <= k
                    &&& cc < input_width(&inputs@[kk as int])
                    &&& p == prefix_width(inputs@, kk as nat) + cc
                },
                forall|p: int| 0 <= p < base ==> (#[trigger] pm@[p]).0 < k,
            decreases w - c,
        {
            pm.push((k, c));
            c = c + 1;
        }
        proof {
            assert(prefix_width(inputs@, (k + 1) as nat) == prefix_width(inputs@, k as nat) + input_width(&inputs@[k as int]));
        }
        k = k + 1;
    }
    pm
}

pub open spec fn block_spec(q: Query, tree: Query, conjs: Seq<Pred>) -> bool {
    match q {
        Query::Filter { pred, input } => *input == tree && and_conjs(pred) == conjs,
        _ => q == tree && conjs.len() == 0,
    }
}

pub open spec fn leaves_arity(schema: crate::spec::types::Schema, ls: Seq<Query>) -> nat
    decreases ls.len(),
{
    if ls.len() == 0 { 0 } else { leaves_arity(schema, ls.drop_last()) + query_arity(schema, ls.last()) }
}

pub proof fn lemma_leaves_arity_concat(schema: crate::spec::types::Schema, a: Seq<Query>, b: Seq<Query>)
    ensures leaves_arity(schema, a + b) == leaves_arity(schema, a) + leaves_arity(schema, b),
    decreases b.len(),
{
    if b.len() > 0 {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_leaves_arity_concat(schema, a, b.drop_last());
    } else {
        assert(a + b =~= a);
    }
}

pub proof fn lemma_tree_arity(schema: crate::spec::types::Schema, t: Query)
    ensures query_arity(schema, t) == leaves_arity(schema, prod_leaves(t)),
    decreases t,
{
    match t {
        Query::Product { left, right } => {
            lemma_tree_arity(schema, *left);
            lemma_tree_arity(schema, *right);
            lemma_leaves_arity_concat(schema, prod_leaves(*left), prod_leaves(*right));
        },
        _ => {
            assert(prod_leaves(t) == seq![t]);
            assert(seq![t].drop_last() =~= Seq::<Query>::empty());
            assert(seq![t].last() == t);
            assert(leaves_arity(schema, Seq::<Query>::empty()) == 0);
            assert(leaves_arity(schema, seq![t]) == leaves_arity(schema, seq![t].drop_last()) + query_arity(schema, seq![t].last()));
        },
    }
}

} // verus!
