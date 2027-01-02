#![forbid(unsafe_code)]
//! Runs the upstream conformance suites on the semantics (spec 004). M1 has test262.
//!
//! A test's metadata says which runs it asks for (`metadata`, `runs`); each run is one request to the
//! Lean runner (`runner`); how it ended becomes its status (`judge`); and the statuses are compared
//! with the committed expectations (`expectations`). `suite` puts them together.

mod budget;
mod cases;
mod compared;
mod compiled;
mod drive;
pub mod examples;
mod expectations;
mod given;
mod judge;
mod log;
pub mod long_runs;
mod metadata;
pub mod mutations;
mod protocol;
mod report;
mod runner;
mod runs;
mod test262;

pub use budget::{Budget, Budgets, MOST, Occasion};
pub use cases::{Asked, Case, Inputs, Over, Suite, main, some_of_each};
pub use compared::{Compared, grouped, of_node};
pub use compiled::{COMPILED, once};
pub use drive::{
    DEPTH, Long, NOT_ASKED, Options, Reason, Summary, Whole, drive, expected, show_counts, whole,
};
pub use expectations::{Cause, Expectations, NO_EDITION, NO_TEST, With, is_in};
pub use given::{GIVEN, Given, NOT_YET, OPEN_SINCE};
pub use judge::{Status, Verdict};
pub use log::{Log, Logged, Ran};
pub use metadata::Metadata;
pub use protocol::check as check_protocol;
pub use report::report;
pub use runner::{Answer, Completion, Limits, Outcome, Program, Request, Thrown, Worker, excerpt};
pub use runs::{Mode, Skips, modes, tests};
pub use test262::Test262;
