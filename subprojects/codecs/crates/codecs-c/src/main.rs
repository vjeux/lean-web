#![forbid(unsafe_code)]
//! `codecs-c`: the programs in C by which RFCs define a codec, as Lean (spec 068 FR8, DEC-7).
//!
//! - `gen` reads the program of RFC 6386 (VP8) and writes `subprojects/codecs/lean/Codecs/C/Gen/`.
//! - `gen --check` compares the modules with what `gen` writes, and what the library and the documents quote of the RFC with its text.
//! - `coverage --input rfc6386=<directory> --input rfc-errata=<directory>` counts the units of the RFC (spec 004 FR25). `sentences`, `marks`, `sign` and `show`
//!   are for the marks of what its sections say in words (`units::run`).

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use codecs_c::coverage::{self, RFC};
use codecs_c::lean::Library;
use codecs_c::narrative::Narrative;
use codecs_c::source::Program;
use rfc_text::corrections::{self, Correction};
use rfc_text::documents::{self, Documents};
use rfc_text::errata;
use rfc_text::reading::Reading;
use units::Tree;
use units::citations::Citation;
use versions::{DEFAULT_SET, Versions};

/// Where the modules are, from the root of the repository.
const OUT: &str = "subprojects/codecs/lean/Codecs/C/Gen/";

/// Where the corrections are.
const DATA: &str = "subprojects/codecs/spec-data";

/// What the repository has about them.
const DOCUMENTS: Documents = Documents { data: DATA, section: "VP8", named: documents::rfc };

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(Path::new("."), &arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("codecs-c: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command for the repository with this root; `false` when it found something wrong.
fn run(root: &Path, arguments: &[String]) -> Result<bool> {
    let versions = Versions::load(root)?;
    let set = versions.set(DEFAULT_SET)?;
    let path = root.join(DATA).join(RFC).join(set.version(RFC)?).join("corrections.txt");
    let read = |errata: &Path| -> Result<Vec<Correction>> {
        let file = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let published = errata::published(errata, None, &[RFC])?;
        corrections::parse(&file, RFC, &published).with_context(|| path.display().to_string())
    };
    let is_check = match &arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["coverage" | "sentences" | "marks" | "sign" | "show", ..] => {
            units::run("codecs-c", arguments, |inputs, tree| {
                let list = inputs.iter().find(|(name, _)| name == errata::INPUT);
                let (_, list) = list.with_context(|| format!("no `--input {}=…`", errata::INPUT))?;
                // A checkout from before the program was read has no corrections, and has nothing of the text.
                let corrections = path.is_file().then(|| read(list)).transpose()?;
                coverage::read(inputs, tree, corrections.as_deref())
            })?;
            return Ok(true);
        }
        ["gen"] => false,
        ["gen", "--check"] => true,
        _ => bail!(
            "the commands are `gen [--check]`, and with `--input {RFC}=… --input {}=…` `coverage`, `sentences`, `marks`, `sign` and `show`",
            errata::INPUT
        ),
    };
    let corrections = read(&set.directory(errata::INPUT)?)?;
    let text = coverage::text(&set.directory(RFC)?)?;
    let corrected = corrections::text(&text, &corrections)?;
    let program = Program::rfc6386(&corrected)?;
    let narrative = Narrative::read(&corrected)?.program;
    let own = Program::own();
    let of = |name: &str| -> Result<String> {
        let path = set.directory(name)?.join(format!("{name}.txt"));
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    };
    let opus = Program::rfc6716(&of("rfc6716")?, &of("rfc8251")?)?;
    let mut modules = Library::read(&program)?.modules("Vp8", program.name)?;
    modules.extend(Library::read(&opus)?.modules("Opus", "RFC 6716 with the changes of RFC 8251")?);
    modules.extend(Library::read(&narrative)?.modules("Narrative", narrative.name)?);
    modules.extend(Library::read(&own)?.modules("Own", own.name)?);
    let modules = generated::files(modules)?;
    let mut good = true;
    if is_check {
        good = generated::is_right(&root.join(OUT), &modules)?;
        println!("codecs-c: {} modules", modules.len());
    } else {
        println!("codecs-c: {}", generated::write(&root.join(OUT), &modules)?);
    }
    if is_check {
        let reading = Reading::corrected(&text, &corrections)?;
        let own = Citation::new(RFC, None);
        for (at, quotation, places) in &Tree::read(root)?.placed {
            if !reading.has(RFC, quotation, places) {
                println!("{at}: \"{quotation}\" is not in the places that it names of {RFC}");
                good = false;
            }
        }
        for page in DOCUMENTS.quoted(root)?.iter().filter(|page| page.text == RFC) {
            for quotation in
                page.quotations.iter().filter(|one| !reading.has(RFC, one, std::slice::from_ref(&own)))
            {
                println!("{}: \"{quotation}\" is not in {RFC}", page.at);
                good = false;
            }
        }
    }
    Ok(good)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR8, spec 002 FR1, spec 004 FR26: every correction has its page, its line in the list of the pages and its entry in `DIFFERENCES.md`, and no
    /// entry there is about another page.
    #[test]
    fn corrections_of_vp8_have_a_page_and_an_entry() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        assert_eq!(DOCUMENTS.corrections(&root).unwrap().len(), 11);
        assert_eq!(DOCUMENTS.missing(&root).unwrap(), Vec::<String>::new());
    }
}
