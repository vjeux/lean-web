#![forbid(unsafe_code)]
//! The rasterizer of spec 065 against browsers: `raster-tests compare <browser> …`, as `cargo xtask differential
//! raster/<browser>` calls it; and its suites: `raster-tests <suite> …`, as `cargo xtask conformance raster/<suite>` calls it.

mod compare;
mod examples;
mod profiles;
mod random;
mod scene;
mod shapes;
mod shrink;
mod sides;

use std::process::ExitCode;

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).peekable();
    if arguments.next_if(|first| first == "compare").is_some() {
        return compare::main(arguments);
    }
    conformance::main(&[&profiles::Profiles, &examples::Examples])
}
