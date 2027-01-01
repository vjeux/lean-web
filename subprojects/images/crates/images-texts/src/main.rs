#![forbid(unsafe_code)]
//! `images-texts gen [--check]`: what the standards of image formats say formally, as Lean, from their pinned texts (spec 066 FR18; spec 003
//! FR8). `--check` holds the files to the texts, and the library to them: every change of what is read is noticed, and what the library and the
//! pages of `docs/` quote is in the text.
//!
//! `images-texts coverage --input png=<directory> …`: the units of these texts, and which of them the library has (spec 004 FR25).
//!
//! `images-texts left-out` and `images-texts open`: what is left out, with the reasons, and what nobody has read yet.
//!
//! `images-texts units <text> [--open | --unread] [<unit> …]`: units with their words, their marks and the Lean that these name. `images-texts mark <text>
//! <file>` puts marks into `marks.txt`, and `images-texts agree <lane> <text> <unit> …` says who has read them.

mod coverage;
mod fields;
mod formula;
mod gif;
mod html;
mod jpeg;
mod lean;
mod marks;
mod microsoft;
mod page;
mod png;
mod table;
mod webp;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::Names;
use rfc_text::changes::unnoticed_by;
use rfc_text::corrections;
use rfc_text::documents::{self, Documents};
use rfc_text::reading::Reading;
use rfc_text::sections::Rfc;
use units::beside::Accounted;
use units::citations::Citation;
use units::marks::{Readings, Signed};
use units::{Tree, Unit};
use versions::{DEFAULT_SET, Versions};

use crate::marks::{Known, Marks, Said, Tied};
use crate::page::Page;

/// The Lean files of a text, by their names in the directory.
type Files = Vec<(String, String)>;

/// How a text is published, and whether its words may stand here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Form {
    /// A page of the W3C, whose words the library quotes.
    Page,
    /// A PDF of the ITU, which is taken apart into tables and drawings by what its pages paint.
    Pdf,
    /// GIF89a: lines with pages.
    Lines,
    /// An RFC, whose units `rfc-text` counts, with marks that `cargo xtask coverage --mark` writes.
    Rfc,
    /// Pages in Markdown, all that there are in the directory.
    Markdown,
}

impl Form {
    /// Whether its paragraphs have marks (`marks`), since nothing of its words may be here, or since comments do not cite it.
    fn has_marks(self) -> bool {
        !matches!(self, Form::Page | Form::Rfc)
    }
}

/// A text, by its name in `external.toml`.
struct Text {
    name: &'static str,
    file: &'static str,
    form: Form,
    /// The folder of the modules that are written from it, below `LIBRARY`.
    library: &'static str,
    /// An input that is read together with it, and the file there.
    beside: Option<(&'static str, &'static str)>,
    read: fn(&mut Reading, &str) -> Result<Files>,
}

const TEXTS: &[Text] = &[
    Text {
        name: "png",
        file: "spec.html",
        form: Form::Page,
        library: "Png",
        beside: None,
        read: |text, _| png::files(text),
    },
    Text {
        name: "t81",
        file: "t81.pdf",
        form: Form::Pdf,
        library: "Jpeg",
        beside: None,
        read: |text, _| jpeg::files(text),
    },
    Text {
        name: "t871",
        file: "t871.pdf",
        form: Form::Pdf,
        library: "Jpeg",
        beside: None,
        read: |_, _| Ok(Vec::new()),
    },
    Text {
        name: "t872",
        file: "t872.pdf",
        form: Form::Pdf,
        library: "Jpeg",
        beside: None,
        read: |_, _| Ok(Vec::new()),
    },
    Text {
        name: "gif89a",
        file: "gif89a.txt",
        form: Form::Lines,
        library: "Gif",
        beside: None,
        read: |text, _| gif::files(text),
    },
    Text {
        name: "rfc9649",
        file: "rfc9649.txt",
        form: Form::Rfc,
        library: "Webp",
        beside: None,
        read: |text, _| webp::files(text),
    },
    Text {
        name: "win32-docs",
        file: "",
        form: Form::Markdown,
        library: "Bmp",
        beside: None,
        read: microsoft::files,
    },
    Text {
        name: "sdk-api",
        file: "",
        form: Form::Markdown,
        library: "Bmp",
        beside: Some(("windows-rs", "metadata/win32/wingdi.rdl")),
        read: microsoft::structures,
    },
];

/// Where the corrections of a text would be, `<text>/<version>/corrections.txt`, from the root of the repository. PNG has none: where it says a
/// thing twice, the place that defines it is read, and the other one is held to what it prints.
const DATA: &str = "subprojects/images/spec-data";

/// Where the library is, from there.
const LIBRARY: &str = "subprojects/images/lean/Images";

/// The pages and entries about the texts.
const DOCUMENTS: Documents = Documents { data: DATA, section: "Image formats", named };

/// The text that a title names.
fn named(title: &str) -> Option<String> {
    if title.contains("PNG 3") { Some("png".to_string()) } else { documents::rfc(title) }
}

/// Where the files go, from the root of the repository.
const DIRECTORY: &str = "subprojects/images/lean/Images/Gen";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("images-texts: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let (inputs, others) = units::inputs(arguments)?;
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let directory = |text: &Text| -> Result<(PathBuf, String)> {
        let version = set.version(text.name)?.to_string();
        let given = inputs.iter().find(|(name, _)| name == text.name).map(|(_, directory)| directory.clone());
        Ok((given.map_or_else(|| set.directory(text.name), Ok)?, version))
    };
    match others.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["coverage"] => {
            for (name, _) in &inputs {
                ensure!(TEXTS.iter().any(|text| text.name == name), "nobody reads `{name}` here");
            }
            let tree = Tree::read(Path::new("."))?;
            let texts: Vec<&Text> =
                TEXTS.iter().filter(|text| inputs.iter().any(|(name, _)| name == text.name)).collect();
            let of_each = processors::in_parallel(&texts, |text| -> Result<Vec<String>> {
                let place = directory(text)?;
                // A checkout from before somebody read the text has nothing of it.
                let (page, reading) = if Path::new(LIBRARY).join(text.library).is_dir() {
                    let (page, reading, _) = text.read(&place)?;
                    (page, reading)
                } else {
                    let page = text.page(&place.0)?;
                    let reading = Reading::of_sections(page.text.clone(), &[])?;
                    (page, reading)
                };
                let units = text.units(&place.1, &page, &reading, &tree)?;
                let files = match text.form {
                    Form::Markdown => microsoft::markdown::counts(&place.0, &units)?,
                    _ => BTreeMap::from([(text.file.to_string(), units.len())]),
                };
                let read = units::read_line(text.name, &files);
                [Ok(read)].into_iter().chain(units.iter().map(Unit::line)).collect()
            });
            for lines in of_each {
                lines?.iter().for_each(|line| println!("{line}"));
            }
            Ok(true)
        }
        ["gen"] => {
            let mut files = Vec::new();
            for text in TEXTS {
                files.extend(text.read(&directory(text)?)?.2);
            }
            println!("{DIRECTORY}: {}", generated::write(Path::new(DIRECTORY), &generated::files(files)?)?);
            Ok(true)
        }
        ["gen", "--check"] => {
            let missing = DOCUMENTS.missing(Path::new("."))?;
            missing.iter().for_each(|what| println!("{what}"));
            let mut is_right = missing.is_empty();
            let mut files = Vec::new();
            for text in TEXTS {
                let (own, is_good) = text.check(&directory(text)?).with_context(|| text.name)?;
                files.extend(own);
                is_right &= is_good;
            }
            is_right &= generated::is_right(Path::new(DIRECTORY), &generated::files(files)?)?;
            let is_noticed = generated::is_tried(|| {
                let try_all = |text: &Text| text.is_noticed(&directory(text)?).with_context(|| text.name);
                TEXTS.iter().try_fold(true, |all, text| Ok(try_all(text)? && all))
            })?;
            Ok(is_right && is_noticed)
        }
        // `words.txt` with the numbers of the words as the text has them. Whoever writes them down has read the words.
        ["words"] => {
            let text = TEXTS
                .iter()
                .find(|text| text.form == Form::Pdf)
                .context("no text has words that may not be here")?;
            let page = text.page(&directory(text)?.0)?;
            print!("{}", jpeg::settled(&mut Reading::of_sections(page.text, &[])?)?);
            Ok(true)
        }
        ["left-out"] => {
            for text in TEXTS.iter().filter(|text| text.form != Form::Rfc) {
                for (section, why, what) in text.read(&directory(text)?)?.1.left_out() {
                    println!("{} {section}: {why}: {what}", text.name);
                }
            }
            Ok(true)
        }
        ["open"] => {
            let tree = Tree::read(Path::new("."))?;
            for text in TEXTS.iter().filter(|text| text.form != Form::Rfc) {
                let (page, reading, _) = text.read(&directory(text)?)?;
                for (unit, sentence) in coverage::open(text.name, &page, &reading, &tree) {
                    println!("{} {unit}: {sentence}", text.name);
                }
            }
            Ok(true)
        }
        ["units", name, ref asked @ ..] => {
            let (options, names): (Vec<&str>, Vec<&str>) =
                asked.iter().partition(|word| word.starts_with("--"));
            let filter = match options[..] {
                [] => |_: Option<&Tied>| true,
                ["--open"] => |tied: Option<&Tied>| tied.is_none(),
                ["--unread"] => |tied: Option<&Tied>| tied.is_some_and(|own| !own.is_read),
                _ => bail!("no such options: {}", options.join(" ")),
            };
            let own = of_text(name, &directory)?;
            let marks = Marks::read(&own.text.data(&own.version))?;
            let known = own.text.known()?;
            let unread: BTreeSet<&str> =
                own.unread(&marks)?.into_iter().map(|(own, _)| own.name.as_str()).collect();
            let mut shown = BTreeSet::new();
            for (unit, words) in listed(&names, &own.all())? {
                if let Some(accounted) = own.accounted.iter().find(|one| one.name == *unit) {
                    if options.is_empty() || options == ["--unread"] && unread.contains(unit.as_str()) {
                        println!("{unit}\n  {}", words.split_whitespace().collect::<Vec<_>>().join(" "));
                        let by = accounted.by.iter().map(String::as_str);
                        print!("{}", own.tree.beside.show(by, "    ", &mut shown)?);
                    }
                    continue;
                }
                let own = marks.tie(&known, unit, words)?;
                if filter(own.as_ref()) {
                    let (mark, lean) = own.map_or((String::new(), String::new()), |own| (own.mark, own.lean));
                    println!("{unit} {mark}\n  {}", words.split_whitespace().collect::<Vec<_>>().join(" "));
                    lean.lines().for_each(|line| println!("    {line}"));
                }
            }
            Ok(true)
        }
        // What `cargo xtask coverage --show` and `--sign` ask, as every reader has it: of what quotations account for, since what has a mark is for `units` and `agree`.
        [command @ ("show" | "sign"), name, ref asked @ ..] => {
            let own = of_text(name, &directory)?;
            let readings = Readings::at(&own.text.data(&own.version))?;
            print!("{}", own.tree.beside.answer(readings, &own.accounted, &[&[command], asked].concat())?);
            Ok(true)
        }
        ["mark", name, file] => {
            let OfText { text, version, waiting, .. } = of_text(name, &directory)?;
            ensure!(text.form.has_marks(), "`{name}` is quoted, and its units have no marks");
            let new = std::fs::read_to_string(file).with_context(|| format!("reading {file}"))?;
            let mut marks = Marks::read(&text.data(&version))?;
            let count = marks.mark(&waiting, &new)?;
            let known = text.known()?;
            let mut open = 0;
            for (unit, words) in &waiting {
                open += usize::from(marks.tie(&known, unit, words)?.is_none());
            }
            println!(
                "{name}: {count} marks, and {open} of {} units that no program reads have none",
                waiting.len()
            );
            Ok(true)
        }
        ["agree", lane, name, ref asked @ ..] if !asked.is_empty() => {
            let own = of_text(name, &directory)?;
            let (mut marks, known) = (Marks::read(&own.text.data(&own.version))?, own.text.known()?);
            let signed = Signed::of(asked)?;
            let numbers: BTreeMap<&str, u64> =
                own.unread(&marks)?.into_iter().map(|(own, number)| (own.name.as_str(), number)).collect();
            let all = own.all();
            let (mut open, mut without) = (Vec::new(), Vec::new());
            for (unit, words) in listed(&signed.names, &all)? {
                if own.accounted.iter().any(|one| one.name == *unit) {
                    open.extend(
                        numbers.get(unit.as_str()).map(|number| (unit.clone(), (unit.clone(), *number))),
                    );
                    continue;
                }
                match marks.tie(&known, unit, words)? {
                    None => without.push(unit.as_str()),
                    Some(own) if own.is_read => {}
                    Some(own) => open.push((unit.clone(), (unit.clone(), own.number))),
                }
            }
            ensure!(without.is_empty(), "nobody has said what these units are: {}", without.join(", "));
            let is_named = |unit: &str, name: &str| {
                marks::named(name, &all).is_ok_and(|all| all.iter().any(|(own, _)| own == unit))
            };
            let (read, left) = signed.of_waiting(&open, is_named)?;
            let count = read.len();
            marks.agree(lane, read, &all.iter().map(|(unit, _)| unit.clone()).collect())?;
            println!("{name}: {lane} has read {count} units, and {left} are left as they were");
            Ok(true)
        }
        _ => bail!(
            "the commands are `gen [--check]`, `coverage --input <text>=<directory>`, `left-out`, `open`, `words`, `units <text> [--open | --unread] [<unit> …]`, \
             `mark <text> <file>`, `agree <lane> <text> <unit> … [--but <unit> …]`, `show <text> [<unit> …]` and `sign <text> <lane> [<unit> …] [--but <unit> …]`"
        ),
    }
}

/// A text whose units a second agent reads.
struct OfText {
    text: &'static Text,
    version: String,
    tree: Tree,
    /// The units that can have a mark.
    waiting: Vec<Said>,
    /// Those that only quotations account for.
    accounted: Vec<Accounted>,
}

impl OfText {
    /// Both, each with its words.
    fn all(&self) -> Vec<Said> {
        let accounted = self.accounted.iter().map(|own| (own.name.clone(), own.words.clone()));
        self.waiting.iter().cloned().chain(accounted).collect()
    }

    /// Those that quotations account for and nobody else has read, each with its number.
    fn unread(&self, marks: &Marks) -> Result<Vec<(&Accounted, u64)>> {
        self.tree.beside.unread(marks.readings(), &self.accounted)
    }
}

fn of_text(name: &str, directory: &dyn Fn(&Text) -> Result<(PathBuf, String)>) -> Result<OfText> {
    let text = TEXTS.iter().find(|text| text.name == name && text.form != Form::Rfc);
    let text = text.with_context(|| format!("`{name}` is no text whose units are read here"))?;
    let place = directory(text)?;
    let (page, reading, _) = text.read(&place)?;
    let tree = Tree::read(Path::new("."))?;
    // What is quoted has no mark.
    let waiting =
        if text.form.has_marks() { coverage::waiting(text.name, &page, &reading, &tree) } else { Vec::new() };
    let accounted = coverage::accounted(text.name, &page, &reading, &tree);
    Ok(OfText { text, version: place.1, tree, waiting, accounted })
}

/// The units that some names mean, or all of them.
fn listed<'a>(names: &[&str], waiting: &'a [Said]) -> Result<Vec<&'a Said>> {
    if names.is_empty() {
        return Ok(waiting.iter().collect());
    }
    let found = names.iter().map(|name| marks::named(name, waiting)).collect::<Result<Vec<_>>>()?;
    Ok(found.into_iter().flatten().collect())
}

impl Text {
    /// Where its corrections, marks and readings are.
    fn data(&self, version: &str) -> PathBuf {
        Path::new(DATA).join(self.name).join(version)
    }

    /// What the marks of its units can name: everything of the library, the generated modules too.
    fn known(&self) -> Result<Known> {
        let mut generated = Vec::new();
        // A checkout from before somebody read the text has none of them, and nor has one that is only counted.
        let mut places = vec![PathBuf::from(DIRECTORY)];
        while let Some(directory) = places.pop().filter(|own| own.is_dir()) {
            for entry in
                std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?
            {
                let path = entry?.path();
                if path.is_dir() {
                    places.push(path);
                } else {
                    generated.push((path.display().to_string(), std::fs::read_to_string(&path)?));
                }
            }
        }
        Known::read(Path::new("."), Path::new(LIBRARY), &generated)
    }

    /// Its units, with their marks if it has some.
    fn units(&self, version: &str, page: &Page, reading: &Reading, tree: &Tree) -> Result<Vec<units::Unit>> {
        if self.form.has_marks() {
            let marks = Marks::read(&self.data(version))?;
            let unused = marks.unused(&coverage::waiting(self.name, page, reading, tree));
            ensure!(unused.is_empty(), "{} has marks of units that wait for none: {unused:?}", self.name);
            return coverage::marked(self.name, page, reading, tree, &marks, &self.known()?);
        }
        Ok(coverage::units(self.name, page, reading, tree, &Readings::at(&self.data(version))?))
    }

    /// The text itself.
    fn page(&self, directory: &Path) -> Result<Page> {
        if self.form == Form::Markdown {
            return Ok(Page::of(microsoft::markdown::read(directory)?.0));
        }
        let path = directory.join(self.file);
        if self.form == Form::Pdf {
            let versions = Versions::load(Path::new("."))?;
            let set = versions.set(DEFAULT_SET)?;
            let names = Names::read(
                &set.directory(pdf_text::names::GLYPHS)?,
                &set.directory(pdf_text::names::METRICS)?,
                &set.directory(pdf_text::names::ENCODINGS)?,
            )?;
            let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            return Ok(Page::of(
                jpeg::text::read(bytes, &names).with_context(|| path.display().to_string())?,
            ));
        }
        let source = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        if self.form == Form::Lines {
            return Ok(Page::of(gif::text::read(&source).with_context(|| path.display().to_string())?));
        }
        if self.form == Form::Rfc {
            return Ok(Page::of(Rfc::read(&source)));
        }
        Page::read(&html::read(&source)?).with_context(|| path.display().to_string())
    }

    /// The text with its corrections, if it has any, after it was read, and its files.
    fn read(&self, (directory, version): &(PathBuf, String)) -> Result<(Page, Reading, Files)> {
        let page = self.page(directory)?;
        let path = self.data(version).join("corrections.txt");
        let found = if path.is_file() {
            corrections::parse(&std::fs::read_to_string(&path)?, self.name, &BTreeMap::new())
                .with_context(|| format!("the corrections in {}", path.display()))?
        } else {
            Vec::new()
        };
        let mut reading = Reading::of_sections(page.text.clone(), &found)?;
        let files = (self.read)(&mut reading, &self.beside()?).with_context(|| self.name.to_string())?;
        Ok((page, reading, files))
    }

    /// What is read together with it; nothing where it needs no other.
    fn beside(&self) -> Result<String> {
        let Some((input, file)) = self.beside else { return Ok(String::new()) };
        let path = Versions::load(Path::new("."))?.set(DEFAULT_SET)?.directory(input)?.join(file);
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    }

    /// Whether every change of what is read is noticed.
    fn is_noticed(&self, place: &(PathBuf, String)) -> Result<bool> {
        let (_, reading, files) = self.read(place)?;
        let name = self.name;
        // A word that stands only in a comment changes nothing that is computed.
        let code = |files: &Files| -> Vec<String> {
            files.iter().map(|(_, lean)| lean::without_comments(lean)).collect()
        };
        let computed = code(&files);
        let beside = self.beside()?;
        let read = |text: &mut Reading| (self.read)(text, &beside);
        let ([missed, in_comments], count) = unnoticed_by(&reading, read, |own| {
            let is_same = *own == files;
            [is_same, is_same || code(own) == computed]
        });
        missed.iter().for_each(|change| println!("{name} {change}: nobody would notice"));
        println!(
            "{name}: {} of {count} changes of what is read are noticed, {} of them only in comments",
            count - missed.len(),
            in_comments.len() - missed.len()
        );
        Ok(missed.is_empty())
    }

    /// Its files, and whether what is quoted is there.
    fn check(&self, place: &(PathBuf, String)) -> Result<(Files, bool)> {
        let (page, reading, files) = self.read(place)?;
        let name = self.name;
        let tree = Tree::read(Path::new("."))?;
        let mut is_all_there = true;
        for (at, quotation, places) in &tree.placed {
            if !reading.has(name, quotation, places) {
                println!("{at}: \"{quotation}\" is not in the places that it names of {name}");
                is_all_there = false;
            }
        }
        let whole = Citation::new(name, None);
        for page in DOCUMENTS.quoted(Path::new("."))?.into_iter().filter(|page| page.text == name) {
            for own in
                page.quotations.iter().filter(|own| !reading.has(name, own, std::slice::from_ref(&whole)))
            {
                println!("{}: \"{own}\" is not in {name}", page.at);
                is_all_there = false;
            }
        }
        // Those of an RFC are counted by `rfc-text`.
        if self.form == Form::Rfc {
            return Ok((files, is_all_there));
        }
        let units = self.units(&place.1, &page, &reading, &tree)?;
        let is_done = |unit: &&units::Unit| unit.excluded.is_none() && unit.waits.is_empty();
        let left_out = units.iter().filter(|unit| unit.excluded.is_some()).count();
        println!(
            "{name}: {} units, {} done, {left_out} left out",
            units.len(),
            units.iter().filter(is_done).count()
        );
        Ok((files, is_all_there))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR18, spec 002 FR1, spec 010 FR7: every correction would have its page, its line in the list of the pages and its entry in
    /// `DIFFERENCES.md`. There is none, and the pages about what PNG prints otherwise are compared with it.
    #[test]
    fn corrections_of_images_have_a_page_and_an_entry() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        assert_eq!(DOCUMENTS.missing(&root).unwrap(), Vec::<String>::new());
        let found = DOCUMENTS.quoted(&root).unwrap();
        let of_png = found.iter().filter(|one| one.text == "png" && !one.quotations.is_empty());
        assert!(of_png.count() > 3);
    }

    /// spec 003 FR14: the text that a title names, by its name in `external.toml`.
    #[test]
    fn titles_name_their_text() {
        let named = |title: &str| named(title).unwrap_or_default();
        let titles = ["PNG 3 §8.2, passes", "RFC 9649 §2.7", "PNG images"];
        assert_eq!(titles.map(named), ["png", "rfc9649", ""]);
    }
}
