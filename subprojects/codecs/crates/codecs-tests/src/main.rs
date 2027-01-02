#![forbid(unsafe_code)]
//! The suites of codecs: `cargo xtask conformance codecs/<suite>`; and FFmpeg and the program of Opus's RFC, which `cargo xtask examples <text> --ask` asks for the answers of examples.

mod av1;
mod carried;
mod examples;
mod ffmpeg;
mod frames;
mod h264;
mod ivf;
mod meson;
mod notation;
mod opus;

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if let [command, name] = &arguments[..]
        && command == "carried"
    {
        return match carried::write(std::path::Path::new("."), name) {
            Ok((all, own)) => {
                println!("{name}: its examples carry out {own} of {all} steps and conditions");
                ExitCode::SUCCESS
            }
            Err(why) => {
                eprintln!("{why:#}");
                ExitCode::from(2)
            }
        };
    }
    conformance::examples::main(
        &[
            &notation::Notation,
            &av1::Av1,
            &frames::VP8,
            &frames::VP9,
            &h264::H264,
            &h264::Held,
            &examples::Examples,
        ],
        &|source| {
            Ok(if source.join("rfc6716.txt").is_file() {
                Box::new(opus::Opus::of(source)?)
            } else {
                Box::new(ffmpeg::Ffmpeg::of(source)?)
            })
        },
    )
}
