#![forbid(unsafe_code)]
//! `words`, for `cargo xtask words`: what files have of the texts whose words are not to be there (spec 003 FR14).
//!
//! - `words keep <file>` reads these texts and all others, which `cargo xtask words` names as JSON, and keeps in the file what only these texts
//!   have. That takes ten seconds, for the texts have some 50 million words, and is done again when one of them changes.
//! - `words find <file>` looks for that in the files of the repository, which come as JSON too, and prints a line of JSON for each place.
//! - `words nowhere <directory>` looks for quotations in the texts, both as JSON, and prints a line of JSON for each that none has. What a text has is kept in the directory, by the key that comes with it.
//! - `words text <pdf> <file>` writes what a PDF says to a plain file, for `cargo xtask test-knowledge`. The directories of the inputs that say
//!   which characters its glyphs are come as JSON, by their names.

use std::collections::BTreeMap;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use pdf_text::{Names, names};
use serde::Deserialize;
use serde::de::DeserializeOwned;
use words::quoted::{self, Quotation, Source};
use words::{Own, Passes};

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Texts {
    /// The files of each text whose words are not to be there.
    texts: BTreeMap<String, Vec<PathBuf>>,
    /// The files of the others.
    others: Vec<PathBuf>,
    /// The inputs that say which characters the glyphs of a PDF are, by their names. None where no text is one.
    names: BTreeMap<String, PathBuf>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Files {
    /// Each with its path and what it says.
    files: Vec<(String, String)>,
    /// The names of texts, which anybody may say.
    names: Vec<String>,
    /// What anybody would write, though one of the texts has it.
    turns: Vec<String>,
    /// The names of values that a file of data whose words may be here has.
    #[serde(default)]
    values: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Quotations {
    quotations: Vec<Quotation>,
    /// The texts by their names.
    sources: BTreeMap<String, Source>,
    names: BTreeMap<String, PathBuf>,
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("words: {why:#}");
            ExitCode::from(2)
        }
    }
}

fn run(arguments: &[&str]) -> Result<()> {
    match arguments {
        ["keep", file] => keep(Path::new(file), &asked()?),
        ["find", file] => find(Path::new(file), &asked()?),
        ["nowhere", directory] => nowhere(Path::new(directory), asked()?),
        ["text", pdf, file] => {
            let bytes = std::fs::read(pdf).with_context(|| format!("reading {pdf}"))?;
            let text = words::text_of(pdf, bytes, glyphs(&asked()?)?.as_ref())?;
            write(Path::new(file), text.context("it is no text")?.as_bytes())
        }
        _ => bail!(
            "the commands are `words keep <file>`, `words find <file>`, `words nowhere <directory>` and `words text <pdf> <file>`"
        ),
    }
}

fn asked<T: DeserializeOwned>() -> Result<T> {
    let mut asked = String::new();
    std::io::stdin().read_to_string(&mut asked).context("reading what is asked")?;
    serde_json::from_str(&asked).context("reading what is asked")
}

/// The names of glyphs, from the inputs that have them; none where none is named.
fn glyphs(inputs: &BTreeMap<String, PathBuf>) -> Result<Option<Names>> {
    let directory = |name: &str| inputs.get(name).with_context(|| format!("no `{name}` among the names"));
    if inputs.is_empty() {
        return Ok(None);
    }
    Names::read(directory(names::GLYPHS)?, directory(names::METRICS)?, directory(names::ENCODINGS)?).map(Some)
}

/// Write a file that is there as a whole or not at all, for two programs can do this at once.
fn write(file: &Path, bytes: &[u8]) -> Result<()> {
    let part = file.with_extension(format!("part-{}", std::process::id()));
    std::fs::write(&part, bytes).with_context(|| format!("writing {}", part.display()))?;
    std::fs::rename(&part, file).with_context(|| format!("writing {}", file.display()))
}

fn keep(file: &Path, Texts { texts, others, names }: &Texts) -> Result<()> {
    let of_glyphs = glyphs(names)?;
    let (own, unread) = Own::of(texts, others, |file| words::read(file, of_glyphs.as_ref()))?;
    for why in unread {
        println!("not known whether this text has some of it too: {why}");
    }
    write(file, &own.bytes())
}

fn nowhere(kept: &Path, Quotations { quotations, sources, names }: Quotations) -> Result<()> {
    let of_glyphs = glyphs(&names)?;
    let read = |path: &Path| -> Result<Option<String>> {
        let shown = path.display().to_string();
        let bytes = std::fs::read(path).with_context(|| format!("reading {shown}"))?;
        // Some files of a suite are broken on purpose, and nobody quotes one that cannot be read.
        Ok(words::text_of(&shown, bytes, of_glyphs.as_ref()).ok().flatten())
    };
    let mut out = std::io::stdout().lock();
    for found in quoted::nowhere(quotations, &sources, kept, read)? {
        writeln!(out, "{}", serde_json::to_string(&found)?)?;
    }
    Ok(())
}

fn find(file: &Path, Files { files, names, turns, values }: &Files) -> Result<()> {
    let bytes = std::fs::read(file).with_context(|| format!("reading {}", file.display()))?;
    let own = Own::from_bytes(&bytes).with_context(|| format!("reading {}", file.display()))?;
    let mut out = std::io::stdout().lock();
    for found in own.found_in(files, &Passes::new(names, turns).with_values(values)) {
        writeln!(out, "{}", serde_json::to_string(&found)?)?;
    }
    Ok(())
}
