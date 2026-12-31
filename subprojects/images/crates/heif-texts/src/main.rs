#![forbid(unsafe_code)]
//! `heif-texts`: the classes of boxes that the texts of HEIF, AVIF and gain maps have, as Lean (spec 066 FR5, FR13; spec 003 FR8).
//!
//! - `gen` writes the modules from the texts, and `gen --check` compares them.
//! - `show <text> [<section> …]` prints the pieces of code, for the eyes of whoever has the text.

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use boxes::texts::{Text, generate};
use versions::{DEFAULT_SET, Versions};

const TEXTS: &[Text] = &[
    Text {
        input: "iso23008-12",
        module: "Iso23008_12",
        files: &["iso23008-12.pdf", "amendment-1.pdf", "amendment-2.pdf"],
        title: "ISO/IEC 23008-12, the image file format, with its amendments",
    },
    Text { input: "avif", module: "Avif", files: &["spec.html"], title: "The AV1 image file format" },
    Text {
        input: "iso21496-1",
        module: "Iso21496_1",
        files: &["iso21496-1.pdf"],
        title: "ISO 21496-1, gain maps, whose metadata is no box",
    },
];

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("heif-texts: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let gen_ = |is_check| {
        generate(
            TEXTS,
            &set,
            include_str!("corrections.txt"),
            "Heif.Gen",
            Path::new("subprojects/images/lean/Heif/Gen"),
            is_check,
        )
    };
    match arguments {
        ["gen"] => gen_(false),
        ["gen", "--check"] => gen_(true),
        ["show", input, sections @ ..] => {
            let own = TEXTS.iter().find(|own| own.input == *input).context("no such text")?;
            for piece in own
                .pieces(&set)?
                .iter()
                .filter(|own| sections.is_empty() || sections.contains(&&*own.section))
            {
                println!("## {}\n{}", piece.section, piece.source);
            }
            Ok(true)
        }
        _ => bail!("the commands are `gen [--check]` and `show <text> [<section> …]`"),
    }
}
