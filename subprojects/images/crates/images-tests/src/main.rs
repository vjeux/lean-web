#![forbid(unsafe_code)]
//! The suites of images (spec 066 FR10): `cargo xtask conformance images/<format>`. Each case is a file that others have published, once by its bytes, with everything that they say of it.

mod answers;
mod bmp;
mod examples;
mod folders;
mod gif_files;
mod gtests;
mod jpeg_files;
mod lists;
mod makepng;
mod numbers;
mod picture;
mod png;
mod png_files;
mod publishers;
mod rows;
mod sums;
mod tables;
mod webp_files;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::examples::main(
        &[
            &bmp::Bmp,
            &png_files::Png,
            &gif_files::Gif,
            &webp_files::Webp,
            &jpeg_files::Jpeg,
            &examples::Examples,
        ],
        &|input| Ok(Box::new(examples::Firefox::of(input)?)),
    )
}
