#![forbid(unsafe_code)]
//! The words of the pinned texts that are in the repository (spec 003 FR14). Most texts' words may be there, with their notice, and
//! those of some may not: these texts are cited by their numbers only. So what only such a text has, in runs of a few words, is looked for in
//! every file of ours. What a text has from another one whose words may be there counts as that one's.

mod compare;
pub mod quoted;
mod runs;
mod text;

pub use compare::{Found, Own, Passes, Text, read};
pub use text::text_of;
