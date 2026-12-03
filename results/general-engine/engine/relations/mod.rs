//! Relations and tuples: materialized relations, the inputs of a FROM block, tuple lists of row ids, the
//! evaluation environment, evaluated sources and the shape of a FROM block. Every operator reads its input through
//! these definitions.
pub mod inputs_and_tuples;
pub mod tuple_lists;
pub mod conjunct_reads;
pub mod sources;
pub mod from_block_shape;
