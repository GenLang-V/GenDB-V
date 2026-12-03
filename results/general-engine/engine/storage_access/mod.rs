//! Reading the store: base tables, key indexes, sorted text dictionaries and typed views of integer columns.
pub mod base_tables;
pub mod key_indexes;
pub mod dictionary_search;
pub mod dictionary_translation;
pub mod parallel_dictionary_translation;
pub mod typed_column_reads;
pub mod parallel_row_index;
