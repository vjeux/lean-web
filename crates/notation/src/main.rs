#![forbid(unsafe_code)]
//! `notation`: standards as data (spec 010). The notation is described in `docs/notation.md`.
//!
//! ```text
//! notation gen [--check] [--coverage] [<name>] …
//! notation draft [--edition <name>] [--write | --problems] <clause number or id> …
//! notation words --edition <name>
//! notation places --edition <name> <file>
//! notation units [--lean] [--unread] <clause number or id, or unit> …
//! notation mark <file>
//! notation read --by <lane> <clause number or id, or unit> … [--but <clause number or id, or unit> …]
//! ```
//!
//! `gen` writes the Lean of every edition of ECMA-262 that `spec-data/` has, with the texts that came after it (`later.rs`), and that of
//! ECMA-404's grammar and tables, which it reads as it does ECMA-262 (`json.rs`). With names of texts it does those only. With `--check` it
//! writes nothing, and compares each transcription with the standard instead. With `--coverage` it lists what is not transcribed.
//!
//! `draft` reads clauses of the standard with the edition's phrasebook, and prints their notation,
//! writes their files, or lists what it could not read.
//!
//! `words` prints the phrasebook of a later text with the words that it has by their place, and `places` takes one with words and gives
//! it by places (`places.rs`).
//!
//! `units` prints the units of ECMA-262 with their text and their marks, `mark` writes marks into the layouts, and `read` says that a
//! lane has read them (`units::marks`), all that are named but for those behind `--but`. With `--text ecma402`, or the name of another input, these are the
//! units of the text that comes after the edition and is of that input, or of ECMA-404.
//!
//! Exit status: 0 all is well, 1 something was found, 2 could not run.

mod aliases;
mod alternatives;
mod annex;
mod arguments;
mod before;
mod bulk;
mod calls;
mod check;
mod clauses;
mod closures;
mod columns;
mod constants;
mod corrections;
mod coverage;
mod dictionary;
mod draft;
mod edition;
mod file;
mod flow;
mod given;
mod idl_grammar;
mod indexes;
mod instances;
mod json;
mod known;
mod later;
mod layers;
mod layout;
mod lean;
mod lex;
mod loops;
mod markdown;
mod marking;
mod members;
mod names;
mod once;
mod parse;
mod phrase;
mod places;
mod print;
mod program;
mod read;
mod realm;
mod said;
mod spec;
mod suffixes;
mod term;
mod terms;
mod texts;
mod todo;
mod trace;
mod vocabulary;
mod web;
mod wording;

use std::collections::BTreeMap;
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use anyhow::{Context, Result, bail, ensure};
use notation::code;
use versions::Versions;

use check::Status;
use clauses::{Before, Units};
use corrections::Correction;
use edition::{Edition, Transcribed};
use later::{Later, Meanings};
use layers::Layer;
use notation::library::in_parallel;
use program::{Files, LayerTexts, Target};
use texts::Read;

/// How much more than it needs a thread asks the system for, as `.cargo/config.toml` says it for all that cargo starts: 64 MiB, of which only what it writes to becomes memory. With the 128 KiB that it is otherwise,
/// 160 threads ask so often that the system works for half as long as this program does.
const PAD: (&str, &str) = ("MALLOC_TOP_PAD_", "67108864");

/// Begin again with that, when whoever has started this program did not say it: the C library reads it once, at the beginning, and nothing but unsafe code could tell it later.
fn ask_for_more_at_once(args: &[String]) {
    if std::env::var_os(PAD.0).is_none()
        && let Ok(own) = std::env::current_exe()
    {
        // It takes the place of this one, with its number and all that is open. When that cannot be, this one goes on.
        let _ = Command::new(own).args(args).env(PAD.0, PAD.1).exec();
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    ask_for_more_at_once(&args);
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("notation: {e:#}");
            ExitCode::from(2)
        }
    }
}

/// The words of a command line.
#[derive(Default)]
struct Words<'a> {
    names: Vec<&'a str>,
    flags: Vec<&'a str>,
    /// `--edition <name>`
    chosen: Option<&'a String>,
    /// `--by <lane>`
    reader: Option<&'a String>,
    /// `--text <input>`
    input: Option<&'a String>,
}

impl<'a> Words<'a> {
    fn of(rest: &'a [String]) -> Result<Words<'a>> {
        let mut words = Words::default();
        let mut rest = rest.iter();
        while let Some(arg) = rest.next() {
            match arg.as_str() {
                "--edition" => words.chosen = Some(rest.next().context("--edition needs a name")?),
                "--by" => words.reader = Some(rest.next().context("--by needs a lane")?),
                "--text" => words.input = Some(rest.next().context("--text needs the name of an input")?),
                // What stands behind it is not signed, so it stays where it is.
                "--but" => words.names.push("--but"),
                flag if flag.starts_with("--") => words.flags.push(flag),
                name => words.names.push(name),
            }
        }
        Ok(words)
    }

    /// The names for a command of `web`, which has no option but `--but`. One that is only taken out would sign what nobody has read:
    /// `web agree <lane> <text> --help` all of the text, and `--butt <unit>` the one unit that is wrong.
    fn of_web(&self) -> Result<&[&'a str]> {
        let given = self.flags.first().copied();
        let given = given.or(self.chosen.map(|_| "--edition")).or(self.reader.map(|_| "--by"));
        let given = given.or(self.input.map(|_| "--text"));
        match given {
            Some(flag) => bail!("`web` has no option {flag}"),
            None => Ok(&self.names),
        }
    }
}

/// Run a command; `false` when it found something wrong.
fn run(args: &[String]) -> Result<bool> {
    let (command, rest) = args.split_first().context("a command: gen or draft")?;
    let words = Words::of(rest)?;
    let Words { names, flags, chosen, reader, input } = &words;
    let known = |known: &[&str]| -> Result<()> {
        match flags.iter().find(|f| !known.contains(f)) {
            Some(flag) => bail!("`{command}` has no option {flag}"),
            None => Ok(()),
        }
    };
    let versions = Versions::load(Path::new("."))?;
    match command.as_str() {
        "gen" => {
            known(&["--check", "--coverage"])?;
            ensure!(chosen.is_none(), "`gen` takes the names of texts, and none for all");
            let mut ok = true;
            // What is generated from ECMA-262 in all its editions and from ECMA-404, by the paths in the one directory.
            let mut ecma = generated::Files::new();
            // Every text that is transcribed says which intrinsic objects ECMA-262's program has to have.
            let named = web::named_intrinsics(&versions)?;
            let (mut known, mut marks) = (Vec::new(), Vec::new());
            for (name, source) in versions.every("ecma262")? {
                let edition = Edition::new(name, &source);
                let check = flags.contains(&"--check");
                let all = layers::layers(&edition)?;
                let (there, later) = layers::there(&edition, &all, &versions, !check && names.is_empty())?;
                let own: Vec<String> =
                    [&edition].into_iter().chain(&later).map(|text| text.name.clone()).collect();
                known.extend(own.clone());
                if !names.is_empty() && !own.iter().any(|name| names.contains(&name.as_str())) {
                    continue;
                }
                match edition.data.is_dir() {
                    true => {
                        let own = Read { named: named.clone(), ..Read::new(&edition)? };
                        let later = in_parallel(&later, Read::new).into_iter().collect::<Result<Vec<_>>>()?;
                        let made =
                            generate(&own, &later, &there, check, flags.contains(&"--coverage"), &mut ok)?;
                        for (directory, files) in made.directories(&edition, &all)? {
                            match directory.strip_prefix(ECMA) {
                                Ok(inside) if names.is_empty() => {
                                    let inside = inside.display();
                                    ecma.extend(
                                        files
                                            .into_iter()
                                            .map(|(path, text)| (format!("{inside}/{path}"), text)),
                                    );
                                }
                                // The others that are in the directory of ECMA-262 stay as they are.
                                _ => ok &= written(&directory, &files, check)?,
                            }
                        }
                        if check {
                            let texts: Vec<&Edition> =
                                [&own].into_iter().chain(&later).map(|text| &text.edition).collect();
                            marks.extend(texts.into_iter().cloned());
                        }
                    }
                    false => println!("{name}: not transcribed"),
                }
            }
            if let Some(other) = names.iter().find(|name| !known.iter().any(|known| known == *name)) {
                bail!("no text `{other}` among {}", known.join(", "));
            }
            if names.is_empty() {
                let check = flags.contains(&"--check");
                let read = Read::new(&Edition::json(&versions)?)?;
                read.show()?;
                if check {
                    let (is_right, says) = read.check(&read.edition.text()?)?;
                    print!("{says}");
                    ok &= is_right;
                    marks.push(read.edition.clone());
                }
                let (path, module) = json::module(&read)?;
                ecma.insert(path, module);
                ok &= written(Path::new(ECMA), &ecma, check)?;
            }
            let check = flags.contains(&"--check");
            // The marks need nothing of the web's texts.
            let (of_the_web, of_the_marks) = std::thread::scope(|scope| {
                let of_the_marks = (!marks.is_empty())
                    .then(|| scope.spawn(|| marking::check(&clauses::project(&versions)?, &marks)));
                let of_the_web = names.is_empty().then(|| web::generate(&versions, check, &mut ok));
                (of_the_web, of_the_marks.map(|found| found.join().expect("no thread ends early")))
            });
            if let Some(files) = of_the_web {
                ok &= written(Path::new(web::LEAN), &files?, check)?;
            }
            if let Some(found) = of_the_marks {
                let (is_right, says) = found?;
                print!("{says}");
                ok &= is_right;
            }
            Ok(ok)
        }
        "draft" => {
            known(&["--write", "--problems", "--lose"])?;
            let latest = versions.set(versions::DEFAULT_SET)?.version("ecma262")?;
            let name = chosen.map_or(latest, String::as_str);
            draft_parts(&Edition::named(&versions, name)?, names, flags)
        }
        "words" | "places" => {
            known(&[])?;
            let name = chosen.context("`words` and `places` are about a later text: --edition <name>")?;
            let edition = Edition::named(&versions, name)?;
            match (command.as_str(), names.as_slice()) {
                ("words", []) => print!("{}", edition.own_phrasebook()?),
                ("places", [file]) => {
                    print!("{}", places::places(&edition::read(Path::new(file))?, &edition.text()?)?);
                }
                _ => bail!("`words` takes nothing, and `places` a phrasebook with words"),
            }
            Ok(true)
        }
        "web" => web::run(&versions, words.of_web()?),
        "coverage" => {
            known(&["--input"])?;
            coverage::print(&versions, names)
        }
        "units" | "mark" | "read" => {
            known(&["--lean", "--unread"])?;
            let latest = versions.set(versions::DEFAULT_SET)?.version("ecma262")?;
            let edition = Edition::named(&versions, chosen.map_or(latest, String::as_str))?;
            let project = clauses::project(&versions)?;
            let texts = match input {
                Some(input) => layers::of_input(edition, input, &versions)?,
                None => vec![edition],
            };
            if command == "units" {
                let (lean, unread) = (flags.contains(&"--lean"), flags.contains(&"--unread"));
                let before = Before::default();
                let all = texts.iter().map(|text| Units::with(&project, text, &before));
                let all = all.collect::<Result<Vec<_>>>()?;
                marking::print(&all, names, &marking::Asked { lean, unread })?;
                return Ok(true);
            }
            let [edition] = texts.as_slice() else {
                let names: Vec<&str> = texts.iter().map(|text| text.name.as_str()).collect();
                bail!("`--edition` has to say which text of it: {}", names.join(" or "));
            };
            let mut units = Units::new(&project, edition)?;
            match (command.as_str(), names.as_slice()) {
                ("mark", [file]) => marking::mark(&units, &edition::read(Path::new(file))?)?,
                ("mark", _) => bail!("`mark` needs a file with a unit and its mark on each line"),
                _ => {
                    let lane = reader.context("`read` needs the lane of the reader: --by <lane>")?;
                    marking::read(&mut units, lane, names)?;
                }
            }
            Ok(true)
        }
        _ => bail!("no command `{command}`"),
    }
}

/// The Lean of an edition, and that of each layer of the texts that came after it, by the paths in their directories.
#[derive(PartialEq, Eq)]
struct Made {
    edition: Files,
    layers: Vec<(Layer, Files)>,
}

impl Made {
    /// The files of each directory that has some of them, by their paths in it: that of the edition, and those of layers that are not in another
    /// one. `all` are the layers that the edition has: one that is not made has a directory, too, with nothing in it.
    fn directories(self, edition: &Edition, all: &[Layer]) -> Result<BTreeMap<PathBuf, Files>> {
        let places: Vec<&PathBuf> =
            [&edition.lean].into_iter().chain(all.iter().map(|layer| &layer.lean)).collect();
        let outermost = |lean: &Path| {
            let around = places.iter().filter(|place| lean.starts_with(place));
            around.min_by_key(|place| place.components().count()).map(|place| place.to_path_buf())
        };
        let mut out: BTreeMap<PathBuf, Files> =
            places.iter().filter_map(|place| Some((outermost(place)?, Files::new()))).collect();
        let layers = self.layers.into_iter().map(|(layer, files)| (layer.lean, files));
        for (lean, files) in [(edition.lean.clone(), self.edition)].into_iter().chain(layers) {
            let directory = outermost(&lean).with_context(|| format!("no layer is in {}", lean.display()))?;
            let inside = lean.strip_prefix(&directory)?.to_path_buf();
            let known = out.entry(directory).or_default();
            for (path, text) in files {
                let path = inside.join(path).to_string_lossy().into_owned();
                ensure!(!known.contains_key(&path), "two layers write {path}");
                known.insert(path, text);
            }
        }
        Ok(out)
    }
}

/// Where the Lean of ECMA-262 and ECMA-404 is, which nothing else writes.
const ECMA: &str = "lean/Ecma/Gen";

/// Have a directory have these files and no others, or say what in it is not so.
fn written(directory: &Path, files: &generated::Files, check: bool) -> Result<bool> {
    if !check {
        println!("{}: {}", directory.display(), generated::write(directory, files)?);
        return Ok(true);
    }
    generated::is_right(directory, files)
}

/// What is made of an edition and of the layers whose texts are there. What is wrong with it is printed, and `ok` is not true then.
fn generate(
    own: &Read,
    later: &[Read],
    there: &[Layer],
    check: bool,
    coverage: bool,
    ok: &mut bool,
) -> Result<Made> {
    [own].into_iter().chain(later).try_for_each(|read| read.show())?;
    // Making it a second time needs nothing of the first.
    let (made, again) = std::thread::scope(|scope| {
        let read = || Ok::<_, anyhow::Error>(Read { named: own.named.clone(), ..Read::new(&own.edition)? });
        let again = check.then(|| scope.spawn(move || lean_of(&read()?, later, there)));
        (lean_of(own, later, there), again.map(|made| made.join().expect("no thread ends early")))
    });
    let made = made?;
    if let Some(again) = again
        && again? != made
    {
        println!("generating twice gives two results");
        *ok = false;
    }
    let texts: Vec<&Read> = [own].into_iter().chain(later).collect();
    let checked = in_parallel(if check { &texts } else { &[] }, |read| read.check(&read.edition.text()?));
    let mut checked = checked.into_iter();
    for read in texts {
        if let Some(found) = checked.next() {
            let (is_right, says) = found?;
            print!("{says}");
            *ok &= is_right;
        }
        if coverage {
            show_coverage(&read.edition.text()?, &read.transcribed)?;
        }
    }
    Ok(made)
}

/// The parts of an edition's program, and those of Annex B, which changes the grammar and the rules of the
/// others.
fn main_and_annex(transcribed: &[Transcribed]) -> (Vec<&Transcribed>, Vec<&Transcribed>) {
    transcribed.iter().partition(|t| !t.in_annex())
}

/// The Lean files of an edition and of some layers, with the corrections of each text.
fn lean_of(own: &Read, later: &[Read], layers: &[Layer]) -> Result<Made> {
    let edition = &own.edition;
    let target = Target { namespace: &edition.namespace, title: &edition.title };
    let all = || [own].into_iter().chain(later);
    let corrections = all().map(|read| Ok((read.edition.name.clone(), read.edition.corrections()?)));
    let corrections: BTreeMap<String, Vec<_>> = corrections.collect::<Result<_>>()?;
    let mut corrected = corrections::apply(own.transcribed.clone(), &corrections[&edition.name])?;
    program::implement(&mut corrected, &own.book.implementation)?;
    let (main, annex) = main_and_annex(&corrected);
    let texts = in_parallel(later, |read| {
        later_of(read, &corrections).with_context(|| format!("in the text {}", read.edition.name))
    });
    let texts: BTreeMap<&str, Later> = later
        .iter()
        .zip(texts)
        .map(|(read, text)| Ok((read.edition.name.as_str(), text?)))
        .collect::<Result<_>>()?;
    let mut of_layers = Vec::new();
    for layer in layers {
        let names = layers::texts_of(layers, layer);
        let mut of_layer = Vec::new();
        for (i, name) in names.iter().enumerate() {
            let text = texts.get(name).with_context(|| format!("nothing is read of {name}"))?.clone();
            if let Some(gap) = text.after[1..].iter().find(|other| !names[..i].contains(&other.as_str())) {
                bail!(
                    "the layer {} has {name}, and not {gap} in front of it, which it comes after",
                    layer.name
                );
            }
            of_layer.push(text);
        }
        let editions: Vec<&Edition> = names
            .iter()
            .filter_map(|name| later.iter().find(|read| read.edition.name == *name))
            .map(|read| &read.edition)
            .collect();
        let book = edition.phrasebook_of_program(&editions)?;
        of_layers.push(LayerTexts { layer: layer.clone(), texts: of_layer, book });
    }
    let (mut files, made) = program::with_layers(&target, &own.book, &main, &annex, &own.named, &of_layers)?;
    let names = corrections::by_profile(&corrections[&edition.name])?;
    files.insert("Corrections.lean".to_string(), corrections::module(&edition.namespace, &names));
    let mut out = Made { edition: files, layers: vec![] };
    out.layers = layers.iter().cloned().zip(made).collect();
    Ok(out)
}

/// A later text as the program takes it, with its corrections. `corrections` are those of every text.
fn later_of(read: &Read, corrections: &BTreeMap<String, Vec<Correction>>) -> Result<Later> {
    let edition = &read.edition;
    // Its phrasebook has first what those of the texts before it have.
    let before = edition.phrasebook_before()?;
    let whose = edition.whose()?;
    // What was written for an older clause changes the one that is there now.
    let older = edition.clauses_that("older")?;
    let (own, elsewhere) = corrections::by_place(&read.transcribed, &corrections[&edition.name], &older);
    if let Some(lost) = elsewhere.iter().find(|one| !whose.contains_key(&one.clause)) {
        bail!("the correction {} is about {}, which no text has", lost.name, lost.clause);
    }
    let mut text = Later {
        name: edition.name.clone(),
        after: edition.after.iter().map(|text| text.name.clone()).collect(),
        whose,
        parts: corrections::apply(read.transcribed.clone(), &own)?,
        shown: read.shown_before()?,
        ours: program::own_operations(&read.book.operations[before.operations.len()..]),
        host: Meanings(&read.book.types).of_host(&read.book.host[before.host.len()..])?,
        instead: edition.instead()?,
        gone: edition.taken_away()?,
        elsewhere,
        shows_some: edition.shows_some()?,
        older: edition.clauses_that("older")?,
        there_by_now: edition.there_by_now()?,
        stands_for: edition.stands_for()?,
        adds_rows: edition.clauses_that("adds-rows")?,
        names_shown: edition.names_shown(&read.book)?,
    };
    program::implement(&mut text.parts, &read.book.implementation[before.implementation.len()..])?;
    later::keeps_corrections(&text, corrections)?;
    text.parts.iter_mut().chain(&mut text.ours).for_each(|part| Meanings(&read.book.types).put_in(part));
    Ok(text)
}

fn show_coverage(spec: &spec::Spec, transcribed: &[Transcribed]) -> Result<()> {
    let statuses = check::coverage(spec, transcribed);
    let count = |f: &dyn Fn(Status) -> bool| statuses.iter().filter(|(_, s)| f(*s)).count();
    for (clause, status) in &statuses {
        let word = match status {
            Status::Transcribed => "transcribed".to_string(),
            Status::Text => "text".to_string(),
            Status::Missing(n) => format!("missing {n}"),
        };
        println!("{word:12} {} {}", clause.number, clause.id);
    }
    println!(
        "{} clauses: {} transcribed, {} text only, {} missing",
        statuses.len(),
        count(&|s| s == Status::Transcribed),
        count(&|s| s == Status::Text),
        count(&|s| matches!(s, Status::Missing(_))),
    );
    Ok(())
}

/// Whether a part is asked for: by id, by number, or by the start of a number (`7.*`).
fn asked(part: &edition::Part, name: &str) -> bool {
    part.id == name
        || part.number == name
        || name.strip_suffix('*').is_some_and(|start| part.number.starts_with(start))
}

fn draft_parts(edition: &Edition, names: &[&str], flags: &[&str]) -> Result<bool> {
    let book = edition.phrasebook()?;
    let spec = edition.text()?;
    let operations = edition.names(&spec, &book)?;
    let (mut lines, mut items, mut problems) = (0, 0, 0);
    let parts = edition::parts(&spec);
    for name in names {
        ensure!(parts.iter().any(|p| asked(p, name)), "no part of the standard is `{name}`");
    }
    let write = flags.contains(&"--write");
    let before = if edition.data.join("contents.txt").exists() { edition.read()? } else { vec![] };
    let mut new = Vec::new();
    for part in parts.iter().filter(|p| names.iter().any(|n| asked(p, n))) {
        let text = part.text(&spec);
        lines += text.len();
        let draft = draft::draft(&book, &operations, text);
        items += draft.clauses.iter().map(|c| c.items.len()).sum::<usize>();
        problems += draft.problems.len();
        for problem in &draft.problems {
            println!("{}: {}", problem.place, problem.message);
        }
        if draft.clauses.is_empty() {
            continue;
        }
        let old = before.iter().find(|known| known.id == part.id).map_or("", |known| known.layout.as_str());
        let layout = clauses::keep_marks(old, &draft.layout.join("\n"));
        let transcribed = Transcribed {
            id: part.id.clone(),
            top: part.top.clone(),
            clauses: draft.clauses,
            layout,
            words: draft.words,
        };
        if write {
            new.push((part, transcribed));
        } else if !flags.contains(&"--problems") {
            println!("{}", file::show(&transcribed.clauses));
        }
    }
    println!("{lines} lines, {items} items, {problems} problems");
    if write && !write_parts(edition, &spec, &new, flags.contains(&"--lose"))? {
        return Ok(false);
    }
    Ok(problems == 0)
}

/// Write drafted parts over those of the edition; not when something that was transcribed is not any
/// more, unless that is asked for.
fn write_parts(
    edition: &Edition,
    spec: &spec::Spec,
    new: &[(&edition::Part, Transcribed)],
    lose: bool,
) -> Result<bool> {
    let before = if edition.data.join("contents.txt").exists() { edition.read()? } else { vec![] };
    let mut now = before.clone();
    now.retain(|part| new.iter().all(|(_, drafted)| drafted.id != part.id));
    now.extend(new.iter().map(|(_, drafted)| drafted.clone()));
    let (before, now) = (check::missing(spec, &before), check::missing(spec, &now));
    let lost = check::lost(&before, &now);
    if !lost.is_empty() && !lose {
        println!("lost: {}", lost.join(", "));
        println!(
            "nothing is written, because these clauses would have less than they have; `--lose` writes it"
        );
        return Ok(false);
    }
    edition.write_contents(spec)?;
    for (part, drafted) in new {
        edition.write(part, drafted)?;
    }
    edition.write_missing(&now)?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR15: `web agree` signs nothing when it is given an option that `web` does not have, and leaves what stands behind `--but`.
    #[test]
    fn web_refuses_options() {
        let line = |line: &str| -> Vec<String> { line.split(' ').map(str::to_string).collect() };
        let agree = line("agree crypto dom node --but root");
        assert_eq!(
            Words::of(&agree).unwrap().of_web().unwrap(),
            ["agree", "crypto", "dom", "node", "--but", "root"]
        );
        for option in ["--help", "--butt root", "--by crypto", "--edition es2026", "--text ecma402"] {
            let given = line(&format!("agree crypto dom node {option}"));
            assert!(Words::of(&given).unwrap().of_web().is_err(), "{option}");
        }
    }
}
