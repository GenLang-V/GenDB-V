//! Analyses before evaluation: the plan kinds of conjuncts with subqueries, totality, column references, implied
//! predicates and AST equality.
pub mod subquery_conjunct_plans;
pub mod conjunct_totality;
pub mod column_references;
pub mod allowed_column_references;
pub mod implied_predicates;
