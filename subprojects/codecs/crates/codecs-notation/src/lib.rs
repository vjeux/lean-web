#![forbid(unsafe_code)]
//! Reads what the texts about codecs give formally (spec 068 FR21): syntax tables, pseudo-code and tables of numbers. `gen` of the program with
//! the same name makes Lean of them, and the suite `codecs/notation` holds the Lean to the texts again.

pub mod amendments;
pub mod carried;
pub mod checks;
pub mod columns;
pub mod constants;
pub mod count;
pub mod counted;
pub mod coverage;
pub mod families;
pub mod laid;
pub mod lean;
pub mod loops;
pub mod markdown;
pub mod marks;
pub mod parse;
pub mod pdfs;
pub mod placed;
pub mod printed;
pub mod processes;
pub mod read;
pub mod readings;
pub mod scopes;
pub mod semantics;
pub mod show;
pub mod signed;
pub mod signs;
pub mod sizes;
pub mod spec;
pub mod tagged;
pub mod text;
pub mod texts;
pub mod tree;
pub mod words;
