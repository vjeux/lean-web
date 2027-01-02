#![forbid(unsafe_code)]
//! What the readers of texts share (spec 004 FR25). A reader takes a text apart into units. Whether one is done is read from
//! the repository and never from a list: something has to cite the unit, and every sentence in it that binds has to be quoted,
//! in a library or as an open point, or named by its place where the words of the text may not be here (`rules`). Where a text is transcribed
//! by hand, a mark says of a unit what does what it asks for (`marks`).

pub mod beside;
pub mod citations;
pub mod lean;
pub mod marked;
pub mod marks;
pub mod numbers;
mod program;
mod questions;
pub mod quoted;
pub mod rules;
pub mod scope;
pub mod sentences;
mod tree;
mod unit;

pub use program::{Counted, Said, run};
pub use questions::Questions;
pub use tree::{NOT_MADE, Role, Told, Tree};
pub use unit::{Inputs, Kind, UNDEFINED, Unit, cited_line, inputs, read_line, wrong_line};
