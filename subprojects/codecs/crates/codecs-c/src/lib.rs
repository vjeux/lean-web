#![forbid(unsafe_code)]
//! Programs in C that define a format, as Lean (spec 068 FR8, DEC-7).
//!
//! An RFC can define a codec by a program: RFC 6386 says of VP8 that its reference decoder counts where the words say something else. Such a
//! program is read whole, from the RFC, and each of its functions becomes one of Lean that does the same on a memory of bytes.

pub mod archive;
pub mod coverage;
pub mod lean;
pub mod narrative;
pub mod parse;
pub mod patches;
pub mod source;
pub mod tokens;
pub mod tree;
pub mod types;
