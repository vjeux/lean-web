#![forbid(unsafe_code)]
//! `glsl-gen gen [--check]`, from the root of the repository: what the two texts of GLSL ES have as grammars, lists and declarations, as Lean (spec 067 FR4).
//!
//! It reads the pinned PDFs: both grammars (chapter 9), the keywords and the words that are reserved (§3.8, and §3.7 of 1.00), the prototypes of all built-in functions (chapter 8)
//! and the built-in variables and constants (chapter 7). Each line of these places is read whole, and what was read is printed back and compared with it. The states of the parsers
//! are those of LALR(1); with `--check` nothing is written, and the modules that are there are held to what would be.
//!
//! Exit status: 0 all is well, 1 a module is not as it would be written, 2 could not run.

mod commands;
mod functions;
mod grammar;
mod lean;
mod page;
mod tables;
mod variables;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use pdf_text::Names;
use versions::{DEFAULT_SET, Versions};

/// Where the modules go, from the root of the repository.
const OUT: &str = "subprojects/shaders/lean/Shaders/Glsl/Gen";
/// Where the one with the tables of OpenGL ES 3.0 goes, and the file that it's read from.
const GLES: &str = "subprojects/shaders/lean/Shaders/Gles/Gen";
const GLES_FILE: &str = "specs/es/3.0/es_spec_3.0.pdf";

/// A version of the language: its name in Lean, its file, and the section with its keywords.
struct Edition {
    name: &'static str,
    title: &'static str,
    file: &'static str,
    keywords: &'static str,
}

const EDITIONS: [Edition; 2] = [
    Edition {
        name: "Es100",
        title: "GLSL ES 1.00",
        file: "specs/es/2.0/GLSL_ES_Specification_1.00.pdf",
        keywords: "3.7",
    },
    Edition {
        name: "Es300",
        title: "GLSL ES 3.00",
        file: "specs/es/3.0/GLSL_ES_Specification_3.00.pdf",
        keywords: "3.8",
    },
];

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("glsl-gen: {why:#}");
            ExitCode::from(2)
        }
    }
}

fn run(arguments: &[&str]) -> Result<bool> {
    let is_check = match arguments {
        ["gen"] => false,
        ["gen", "--check"] => true,
        _ => bail!("the command is gen [--check]"),
    };
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let names = Names::read(
        &set.directory(pdf_text::names::GLYPHS)?,
        &set.directory(pdf_text::names::METRICS)?,
        &set.directory(pdf_text::names::ENCODINGS)?,
    )?;
    let directory = set.directory("khronos-gles")?;
    let mut all = Vec::new();
    for edition in &EDITIONS {
        let path = directory.join(edition.file);
        let own = || path.display().to_string();
        let page = page::Page::read(&path, &names).with_context(own)?;
        let grammar = grammar::Grammar::read(&page).with_context(own)?;
        let words = grammar::Words::read(&page, edition.keywords, &grammar).with_context(own)?;
        let functions = functions::read(&page).with_context(own)?;
        let variables = variables::read(&page).with_context(own)?;
        println!(
            "{}: {} rules with {} alternatives, {} keywords and {} reserved words, {} prototypes, {} variables",
            edition.title,
            grammar.rules.len(),
            grammar.rules.iter().map(|rule| rule.alternatives.len()).sum::<usize>(),
            words.used.len(),
            words.reserved.len(),
            functions.len(),
            variables.len()
        );
        all.push(lean::Read {
            name: edition.name,
            title: edition.title,
            grammar,
            words,
            functions,
            variables,
        });
    }
    let path = directory.join(GLES_FILE);
    let tables = page::Page::read(&path, &names).and_then(|page| tables::module(&page));
    let tables = tables.with_context(|| path.display().to_string())?;
    let mut is_right = true;
    for (out, modules) in [(OUT, lean::modules(&all)?), (GLES, vec![("Tables.lean".to_string(), tables)])] {
        let modules = generated::files(modules)?;
        if is_check {
            is_right &= generated::is_right(Path::new(out), &modules)?;
        } else {
            println!("{out}: {}", generated::write(Path::new(out), &modules)?);
        }
    }
    Ok(is_right)
}
