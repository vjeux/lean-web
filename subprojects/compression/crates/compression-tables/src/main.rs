#![forbid(unsafe_code)]
//! `compression-tables gen [--check]`: the tables that the standards of compressed formats print, as Lean, from their
//! pinned texts (spec 062 FR10, FR11; spec 003 FR8). `--check` holds the files to the texts, and the texts to the library: every sentence is
//! read here, quoted there, or left out with a reason, and every change of what is read is noticed. What the pages and lists of `docs/` quote
//! is in the texts as well.
//!
//! `compression-tables left-out`: what is left out, with the reasons.
//!
//! `compression-tables coverage --input rfc1951=<directory> … --input rfc-errata=<directory>`: a line of JSON for every unit of these texts, done
//! when all that it says is read here or quoted by the library, and when a second agent has read what it quotes (spec 004 FR25). With the same inputs `show rfc1951 [<unit> …]` has the words of what is quoted
//! beside its Lean, all that waits for that agent without a unit, and `sign rfc1951 <lane> [<unit> …]` the file of the readings with these. RFC 7692 and RFC 9842 have parts that the library of network
//! protocols does, and these go by their marks: `list`, `marks` and `readings` are for them, as in `units::run`.

mod brotli;
mod coding;
mod deflate;
mod drawn;
mod gzip;
mod layout;
mod lean;
mod markdown;
mod messages;
mod pseudo;
mod ranges;
mod reasons;
mod shared;
mod xxhash;
mod zlib;
mod zstd;

use std::collections::BTreeMap;
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::changes::unnoticed;
use rfc_text::documents::{self, Documents};
use rfc_text::errata::Published;
use rfc_text::reading::Reading;
use rfc_text::units::{Left, Text, Units};
use rfc_text::{corrections, errata};
use units::citations::Citation;
use units::marks::Readings;
use units::{Inputs, Role, Tree};
use versions::{DEFAULT_SET, VersionSet, Versions};

/// The name of a text's file.
fn file_of(text: &str) -> String {
    if text == MARKDOWN { "xxhash_spec.md".to_string() } else { format!("{text}.txt") }
}

/// What reads a text and gives its files.
type Reader = fn(&mut Reading) -> Result<Vec<(String, String)>>;

/// The texts, by their names in `external.toml`.
const TEXTS: &[(&str, Reader)] = &[
    ("rfc7932", brotli::files),
    ("rfc8878", zstd::files),
    ("rfc9659", coding::files),
    ("rfc1950", zlib::files),
    ("rfc1951", deflate::files),
    ("rfc1952", gzip::files),
    ("rfc7692", messages::files),
    ("rfc9841", shared::files),
    ("rfc9842", coding::dictionaries),
    ("xxhash", xxhash::files),
];

/// The one text that is no RFC.
const MARKDOWN: &str = "xxhash";

/// Where the corrections of the texts are, `<text>/<version>/corrections.txt`, from the root of the repository.
const DATA: &str = "subprojects/compression/spec-data";

/// The pages and entries about them.
const DOCUMENTS: Documents = Documents { data: DATA, section: "Compression formats", named: documents::rfc };

/// Where the files go, from the root of the repository.
const DIRECTORY: &str = "subprojects/compression/lean/Compression/Gen";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("compression-tables: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// The texts of a version set, with the errata that their corrections can name.
struct Texts<'a> {
    set: VersionSet<'a>,
    /// Those that a command was given the directories of, and no others.
    given: Inputs,
    errata: BTreeMap<u32, Published>,
    /// The errata of the list alone, when there are pages of later ones besides.
    of_the_list: Option<BTreeMap<u32, Published>>,
}

impl Texts<'_> {
    fn new(set: VersionSet<'_>, given: Inputs) -> Result<Texts<'_>> {
        let names: Vec<&str> = TEXTS.iter().map(|(name, _)| *name).collect();
        // Nothing that is generated depends on the pages of the later errata, and `--check` holds it to that.
        let list = set.directory(errata::INPUT)?;
        let pages = set.if_there(errata::LATER)?;
        let errata = errata::published(&list, pages.as_deref(), &names)?;
        let of_the_list = pages.map(|_| errata::published(&list, None, &names)).transpose()?;
        Ok(Texts { set, given, errata, of_the_list })
    }

    /// The text itself.
    fn text(&self, rfc: &str) -> Result<String> {
        let given = self.given.iter().find(|(name, _)| name == rfc).map(|(_, directory)| directory.clone());
        let path = given.map_or_else(|| self.set.directory(rfc), Ok)?.join(file_of(rfc));
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    }

    /// A text with those of its corrections that are among these errata, and the numbers of the others.
    fn with_errata(&self, rfc: &str, errata: &BTreeMap<u32, Published>) -> Result<(Reading, Vec<u32>)> {
        let text = self.text(rfc)?;
        if rfc == MARKDOWN {
            return Ok((Reading::of_sections(markdown::sections(&text), &[])?, Vec::new()));
        }
        let path = Path::new(DATA).join(rfc).join(self.set.version(rfc)?).join("corrections.txt");
        if !path.is_file() {
            return Ok((Reading::new(&text), Vec::new()));
        }
        let file = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let read = corrections::parse_what_is_here(&file, rfc, errata)
            .and_then(|(found, gone)| Ok((Reading::corrected(&text, &found)?, gone)));
        read.with_context(|| format!("the corrections in {}", path.display()))
    }

    /// A text that is read whole, with its files and the errata that are not here.
    fn read(&self, name: &str, read: Reader) -> Result<Read> {
        let (mut rfc, gone) = self.with_errata(name, &self.errata)?;
        ensure!(self.of_the_list.is_none() || gone.is_empty(), "{name}: the errata {gone:?} are nowhere");
        let files = written(name, &mut rfc, read)?;
        Ok(Read { rfc, files, gone })
    }

    /// What RFC 7932 says in the words of RFC 1951, and RFC 9841 in those of RFC 7932.
    fn share(&self, name: &str, rfc: &mut Reading) -> Result<()> {
        match name {
            "rfc7932" => brotli::same(rfc, &self.with_errata("rfc1951", &self.errata)?.0).context("RFC 7932"),
            "rfc9841" => shared::same(rfc, &self.with_errata("rfc7932", &self.errata)?.0).context("RFC 9841"),
            _ => Ok(()),
        }
    }
}

struct Read {
    rfc: Reading,
    files: Vec<(String, String)>,
    gone: Vec<u32>,
}

/// What a reader makes of a text, all of which it has to read.
fn written(name: &str, rfc: &mut Reading, read: Reader) -> Result<Vec<(String, String)>> {
    read(rfc).and_then(|files| rfc.end().map(|()| files)).with_context(|| name.to_string())
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let (inputs, others) = units::inputs(arguments)?;
    let (is_check, is_list) = match others.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => (false, false),
        ["gen", "--check"] => (true, false),
        ["left-out"] => (false, true),
        ["coverage"] => return coverage(inputs, &[]),
        ref asked @ ["show" | "sign" | "list" | "marks" | "readings", _, ..] => {
            return coverage(inputs, asked);
        }
        _ => bail!(
            "the commands are `compression-tables gen [--check]` and `compression-tables left-out`, and with `--input <text>=<directory> …` `coverage`, `show <text> [<unit> …]`, \
             `sign <text> <lane> [<unit> …] [--but <unit> …]`, `list <text>`, `marks <text> <file>` and `readings <text>`"
        ),
    };
    ensure!(inputs.is_empty(), "only `coverage` is given its texts");
    let versions = Versions::load(Path::new("."))?;
    let texts = Texts::new(versions.set(DEFAULT_SET)?, Inputs::new())?;
    let mut files = Vec::new();
    let mut open = Vec::new();
    let mut is_same_without = true;
    for (name, read) in TEXTS {
        let Read { mut rfc, files: own, gone } = texts.read(name, *read)?;
        if is_check && !gone.is_empty() {
            println!("{name}: NOT READ WITH the errata {gone:?}: their pages are not here");
        }
        if let Some(of_the_list) = texts.of_the_list.as_ref().filter(|_| is_check)
            && written(name, &mut texts.with_errata(name, of_the_list)?.0, *read)? != own
        {
            println!("{name}: what is generated depends on errata whose pages may be gone");
            is_same_without = false;
        }
        files.extend(own);
        texts.share(name, &mut rfc)?;
        open.push((name, rfc));
    }
    if is_list {
        for (name, rfc) in &open {
            for (section, why, what) in rfc.left_out() {
                println!("{name} {section}: {why}: {what}");
            }
        }
        return Ok(true);
    }
    let files = generated::files(files)?;
    if is_check {
        let is_right = generated::is_right(Path::new(DIRECTORY), &files)?;
        // What the texts say besides, by what the library quotes.
        let tree = Tree::read(Path::new("."))?;
        let mut count = 0;
        for (name, rfc) in &open {
            let is_cited =
                |number| tree.told_of_erratum(number).is_some_and(|told| told.is_by(Role::Library));
            for (section, sentence) in rfc.open(name, tree.quotations(name), is_cited) {
                println!("{name} {section}: {sentence}");
                count += 1;
            }
        }
        println!("{count} sentences are neither read, nor quoted by the library, nor left out with a reason");
        // And what the library quotes is where it says.
        let mut is_all_there = true;
        for (at, quotation, places) in &tree.placed {
            for (name, _) in open.iter().filter(|(name, rfc)| !rfc.has(name, quotation, places)) {
                println!("{at}: \"{quotation}\" is not in the places that it names of {name}");
                is_all_there = false;
            }
        }
        for page in DOCUMENTS.quoted(Path::new("."))? {
            for (name, rfc) in open.iter().filter(|(name, _)| **name == page.text) {
                let place = Citation::new(name, None);
                for quotation in
                    page.quotations.iter().filter(|own| !rfc.has(name, own, std::slice::from_ref(&place)))
                {
                    println!("{}: \"{quotation}\" is not in {name}", page.at);
                    is_all_there = false;
                }
            }
        }
        let is_all_noticed = generated::is_tried(|| {
            let mut is_all_noticed = true;
            for (name, read) in TEXTS {
                let Read { rfc, files, .. } = texts.read(name, *read)?;
                let (unnoticed, count) = unnoticed(&rfc, &files, read);
                unnoticed.iter().for_each(|change| println!("{name} {change}: nobody would notice"));
                println!(
                    "{name}: {} of {count} changes of what is read are noticed",
                    count - unnoticed.len()
                );
                is_all_noticed &= unnoticed.is_empty();
            }
            Ok(is_all_noticed)
        })?;
        return Ok(is_right && count == 0 && is_all_noticed && is_same_without && is_all_there);
    }
    println!("{DIRECTORY}: {}", generated::write(Path::new(DIRECTORY), &files)?);
    Ok(true)
}

/// The units of the texts that are given, by what is read of them and quoted by the library. What is for a compressor is something to do. Or, where something of one text is asked, `show <text> [<unit> …]`
/// for instance, what `units::marked::answer` says of it: of the marks of the parts that the library of network protocols has, and of all that quotations account for.
fn coverage(inputs: Inputs, asked: &[&str]) -> Result<bool> {
    let (lists, inputs): (Inputs, Inputs) = inputs.into_iter().partition(|(name, _)| name == errata::INPUT);
    let (_, list) =
        lists.first().with_context(|| format!("no `--input {}=…`: errata are units too", errata::INPUT))?;
    if let Some((other, _)) = inputs.iter().find(|(name, _)| TEXTS.iter().all(|(own, _)| own != name)) {
        bail!("nobody reads `{other}` here");
    }
    let (root, versions) = (Path::new("."), Versions::load(Path::new("."))?);
    let texts = Texts::new(versions.set(DEFAULT_SET)?, inputs)?;
    let (errata, tree) = (errata::read(list)?, Tree::read(root)?);
    let own: Vec<&(&str, Reader)> =
        TEXTS.iter().filter(|(own, _)| texts.given.iter().any(|(name, _)| name == own)).collect();
    let units_of = |(name, read): &(&str, Reader), version: &str| -> Result<Units> {
        let mut rfc = texts.read(name, *read)?.rfc;
        texts.share(name, &mut rfc)?;
        let text = texts.text(name)?;
        let readings =
            tree.directory_of_marks(name, version).map_or(Ok(Readings::default()), Readings::at)?;
        let left = |why: &str| if why == reasons::OF_NET { Left::Elsewhere } else { Left::Nothing };
        let text = Text { name, cited: name, text: &text };
        Ok(rfc_text::units::of_reading(&text, &rfc, &errata, &tree, &readings, left))
    };
    if let [command, name, rest @ ..] = asked {
        let text = own.iter().find(|(own, _)| own == name);
        let text = text.with_context(|| format!("no `--input {name}=…`"))?;
        let version = texts.set.version(name)?;
        let asked = [&[*command], rest].concat();
        print!("{}", units_of(text, version)?.answer(root, &tree, (name, version), &asked)?);
        return Ok(true);
    }
    let of_each = processors::in_parallel(&own, |one| -> Result<Vec<String>> {
        let name = one.0;
        let version = texts.set.version(name)?;
        let (units, wrong) = units_of(one, version)?.counted(root, &tree, (name, version))?;
        let read = units::read_line(name, &BTreeMap::from([(file_of(name), units.len())]));
        let lines = [Ok(read), Ok(units::wrong_line(name, &wrong))].into_iter();
        lines.chain(units.iter().map(units::Unit::line)).collect()
    });
    for lines in of_each {
        lines?.iter().for_each(|line| println!("{line}"));
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR1, spec 002 FR1, spec 010 FR7: every correction has its page, its line in the list of the pages and its entry in
    /// `DIFFERENCES.md`, and no entry there is about another page.
    #[test]
    fn corrections_of_compression_have_a_page_and_an_entry() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        assert!(DOCUMENTS.corrections(&root).unwrap().len() > 10);
        assert_eq!(DOCUMENTS.missing(&root).unwrap(), Vec::<String>::new());
    }

    /// spec 062 FR1, spec 003 FR14, spec 004 FR26: the pages, the entries and the lists of departures and of open points quote these texts.
    #[test]
    fn documents_quote_their_texts() {
        let found = DOCUMENTS.quoted(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..")).unwrap();
        for (start, text) in [
            ("docs/spec-issues", "rfc8878"),
            ("DIFFERENCES.md", "rfc1951"),
            ("docs/disagreements.md", "rfc7932"),
            ("docs/open-points.md", "rfc1952"),
        ] {
            let is_one = |one: &&documents::Quoted| one.at.starts_with(start) && one.text == text;
            assert!(found.iter().filter(is_one).any(|one| !one.quotations.is_empty()), "{start} {text}");
        }
    }
}
