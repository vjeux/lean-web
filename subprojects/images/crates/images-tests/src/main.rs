#![forbid(unsafe_code)]
//! The suites of images (spec 066 FR10): `cargo xtask conformance images/<format>`. Each case is a file that others have published, once by its bytes, with everything that they say of it.

mod answers;
mod bmp;
mod lists;
mod picture;
mod png;
mod sums;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&bmp::Bmp])
}
