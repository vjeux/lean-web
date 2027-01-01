#![forbid(unsafe_code)]
//! `codecs-notation`: what the texts about codecs give formally, as Lean (spec 068 FR21): syntax tables, pseudo-code and tables of numbers.
//!
//! - `gen` reads the pinned texts and writes `subprojects/codecs/lean/Codecs/Gen/`. The words of these texts may not be in the repository, so
//!   nothing of them is.
//! - `gen --check` compares the modules with what `gen` writes, and gives every piece back from what was read of it, byte for byte.
//! - `coverage --input av1-spec=<directory>` counts the units of the texts (spec 004 FR25). For those that are PDFs, which have no Lean yet, `list`, `marks`, `sign` and the other
//!   commands of `units::run` are here too, and `count <text> [<parts> | show <section> | of <section> …]` says how much of what kind is in which chapter.
//! - `signs <section> <piece>` shows the signs of a piece with their numbers, for a correction.
//! - `units [--unread] [<unit> …]` shows the units that a mark or a check makes true, with their words and the Lean, and any other that is asked for by its
//!   name; `agree <lane> <unit> … [--but <unit> …]` says that a second agent has read those of them that wait: by their names, by a section (`6.8`), or
//!   `all`. `forms` has the paragraphs that
//!   a form holds.
//! - `h264 marks` writes which sentences of H.264 the reader passes over, by the marks in `spec-data/`.
//! - `h264 done` has the units that the program accounts for by itself, `h264 idle [<unit> …]` those of which some step is carried out by no example, with these steps,
//!   `h264 numbered [<function> …]` the steps with their numbers, and `h264 made` each sentence with the functions that carry it out: what a mark can name.
//! - `h264 wordings` has the units that count only through what `readings.txt` says of their words, `h264 reworded` each paragraph with these words, and `h264 places <file>`
//!   makes lines `reads-at` of lines `reads`, so that no word of the text is in them.
//! - `paragraphs <section>` shows the paragraphs with their numbers, `words <section> <paragraph>` the signs of one, and `steps <process>` what is
//!   made of the words about a process: for what is said by hand (`readings.txt`). `open` has what is not read, and names that do not fit.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use codecs_notation::checks::Checks;
use codecs_notation::pdfs::How;
use codecs_notation::text::Text;
use codecs_notation::words::forms::Wording;
use codecs_notation::{count, coverage, laid, markdown, pdfs, placed, read, show, signed, spec, text, texts};
use versions::{DEFAULT_SET, Versions};

/// Where the modules are, from the root of the repository.
const OUT: &str = "subprojects/codecs/lean/Codecs/Gen/";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(Path::new("."), &arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("codecs-notation: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command for the repository with this root; `false` when it found something wrong.
fn run(root: &Path, arguments: &[&str]) -> Result<bool> {
    let given: Vec<String> = arguments.iter().map(|one| one.to_string()).collect();
    if texts::is_asked(&given) {
        texts::run(&given)?;
        return Ok(true);
    }
    if let ["coverage", rest @ ..] = arguments {
        coverage::print(&rest.iter().map(|one| one.to_string()).collect::<Vec<_>>())?;
        return Ok(true);
    }
    let versions = Versions::load(root)?;
    let set = versions.set(DEFAULT_SET)?;
    let av1 = set.directory("av1-spec")?;
    // `vp9 units …` asks VP9's text what `units …` asks AV1's.
    let (spec, arguments) = match arguments {
        ["vp9", rest @ ..] => (&spec::VP9, rest),
        ["h264", rest @ ..] => (&spec::H264, rest),
        _ => (&spec::AV1, arguments),
    };
    let read = |spec: &spec::Spec| -> Result<Text> {
        match spec.name {
            "H264" => laid::read(&set.directory(spec.input)?, &pdfs::names(&set)?),
            "Vp9" => placed::read(&set.directory(spec.input)?, &pdfs::names(&set)?),
            _ => markdown::read(&av1),
        }
    };
    let whole = || read(spec);
    let all_modules = || -> Result<Vec<(String, String)>> {
        let texts = [&spec::AV1, &spec::VP9, &spec::H264].map(|own| text::modules(&read(own)?));
        Ok(texts.into_iter().collect::<Result<Vec<_>>>()?.into_iter().flatten().collect())
    };
    match arguments {
        ["gen"] => {
            let modules = generated::files(all_modules()?)?;
            println!("codecs-notation: {}", generated::write(&root.join(OUT), &modules)?);
            Ok(true)
        }
        ["gen", "--check"] => {
            let mut good = generated::is_right(&root.join(OUT), &generated::files(all_modules()?)?)?;
            for own in [&spec::AV1, &spec::VP9, &spec::H264] {
                good &= show::is_whole(&read(own)?)?;
            }
            Ok(good && are_placed(root, &read(&spec::H264)?)?)
        }
        ["marks"] if spec.name == "H264" => {
            let from = root.join(spec.data).join("marks.txt");
            let marks =
                std::fs::read_to_string(&from).with_context(|| format!("reading {}", from.display()))?;
            let to = root.join("subprojects/codecs/crates/codecs-notation/src/h264/passed-over.txt");
            std::fs::write(&to, laid::passed_over(&marks))
                .with_context(|| format!("writing {}", to.display()))?;
            are_placed(root, &whole()?)
        }
        // Where the sentences are asked that a stream has to keep to.
        ["asked"] => {
            for (place, functions) in Checks::parse(spec.checks)?.asked_in() {
                println!("{place} {}", functions.into_iter().collect::<Vec<_>>().join(" "));
            }
            Ok(true)
        }
        // Lines `reads <words> => <words>` of a file that is not here, by the places of their words in the text.
        ["places", path] => {
            let sections = whole()?.sections;
            for line in std::fs::read_to_string(path)?.lines() {
                let own = line.strip_prefix("reads ").map(|own| Wording::at_its_place(own, &sections));
                match own.transpose().with_context(|| line.to_string())? {
                    Some(Some(own)) => println!("{own}"),
                    Some(None) => println!("nowhere {line}"),
                    None => println!("{line}"),
                }
            }
            Ok(true)
        }
        ["paragraphs", section] => {
            print!("{}", show::paragraphs(&whole()?.sections, section));
            Ok(true)
        }
        ["words", section, paragraph] => {
            println!("{}", show::words(&whole()?.sections, section, paragraph.parse()?)?);
            Ok(true)
        }
        ["steps", name] => {
            print!("{}", show::steps(&whole()?, name));
            Ok(true)
        }
        // All of them, for who reads many.
        ["steps"] => {
            let text = whole()?;
            let names: BTreeSet<String> = text.routines()?.into_iter().map(|own| own.function.name).collect();
            names.iter().for_each(|name| print!("== {name}\n{}", show::steps(&text, name)));
            Ok(true)
        }
        // The units of H.264 that the program accounts for.
        ["done"] => {
            codecs_notation::counted::units(&whole()?)?.iter().for_each(|own| println!("{own}"));
            Ok(true)
        }
        // The sentences of which the examples carry something out.
        ["carried"] => {
            let text = whole()?;
            let steps = codecs_notation::carried::Steps::of(&text)?;
            let own = codecs_notation::carried::Carried::read(text.spec.carried)?.places(&steps);
            own.iter().for_each(|own| println!("{own}"));
            Ok(true)
        }
        // The sentences of which some steps, or all, are not carried out by any example: which these are.
        ["idle", rest @ ..] => {
            let text = whole()?;
            let steps = codecs_notation::carried::Steps::of(&text)?;
            let own = codecs_notation::carried::Carried::read(text.spec.carried)?;
            for (own, parts) in own.parts(&steps) {
                if rest.is_empty() || rest.contains(&&*own) {
                    let left: Vec<&String> =
                        parts.iter().filter(|(_, is)| !**is).map(|(own, _)| own).collect();
                    let some = if left.len() == parts.len() { "none" } else { "some" };
                    if !left.is_empty() {
                        println!(
                            "{own}\t{some}\t{}",
                            left.iter().map(|own| own.as_str()).collect::<Vec<_>>().join(" ;; ")
                        );
                    }
                }
            }
            Ok(true)
        }
        // The sentences that steps are made of, whether one is carried out or not.
        ["made"] => {
            let text = whole()?;
            let steps = codecs_notation::carried::Steps::of(&text)?;
            let own = codecs_notation::carried::Carried::read(text.spec.carried)?;
            own.by_sentence(&steps).iter().for_each(|(own, of)| println!("{own}\t{of}"));
            Ok(true)
        }
        // The steps of the program with their sentences: for each function its first number, and with a name each of its steps.
        ["numbered", rest @ ..] => {
            let text = whole()?;
            let steps = codecs_notation::carried::Steps::of(&text)?;
            let carried = codecs_notation::carried::Carried::read(text.spec.carried)?;
            let ends = steps.firsts.iter().skip(1).map(|(_, own)| *own).chain([steps.places.len()]);
            for ((name, first), end) in steps.firsts.iter().zip(ends) {
                if rest.is_empty() {
                    println!("{name} {first}");
                } else if rest.contains(&&**name) {
                    let own = steps.places[*first..end].iter().enumerate();
                    let done = carried.0.get(name).map(|(_, own)| own.clone()).unwrap_or_default();
                    own.for_each(|(at, own)| {
                        let mark = if done.contains(&at) { "+" } else { "-" };
                        println!(
                            "{name} {at} {mark} {}\t{}",
                            own.as_deref().unwrap_or("?"),
                            steps.says[first + at]
                        );
                    });
                }
            }
            Ok(true)
        }
        // Each paragraph that `readings.txt` says in other words, with these.
        ["reworded"] => {
            let text = whole()?;
            for section in &text.sections {
                for block in &section.blocks {
                    for (unit, says) in block.units.iter().flat_map(|own| own.numbered()) {
                        let Ok(own) = codecs_notation::words::Paragraph::cut(says, block.line) else {
                            continue;
                        };
                        let new = text.readings.reworded(own.signs());
                        if new != own.signs() {
                            let words: Vec<&str> = new.iter().map(|sign| &*sign.text).collect();
                            println!("{}/{unit}\t{}", section.number, words.join(" "));
                        }
                    }
                }
            }
            Ok(true)
        }
        ["wordings"] => {
            // Each with the Lean that carries it out: for whoever gives it a mark.
            let text = whole()?;
            let steps = codecs_notation::carried::Steps::of(&text)?;
            let of = codecs_notation::carried::Carried::read(text.spec.carried)?.by_sentence(&steps);
            for own in codecs_notation::counted::by_wordings(&text)? {
                let by = of.get(&own).map_or("", |own| own);
                let by = by.split(' ').filter_map(|own| own.strip_prefix('+'));
                println!(
                    "{own} {}",
                    by.map(|own| format!("Codecs.H264.{own}")).collect::<Vec<_>>().join(", ")
                );
            }
            Ok(true)
        }
        ["open"] => {
            let all = whole()?.open()?;
            all.iter().for_each(|own| println!("{own}"));
            Ok(all.is_empty())
        }
        ["units", rest @ ..] => {
            let is_unread = rest.first() == Some(&"--unread");
            let asked = &rest[usize::from(is_unread)..];
            print!("{}", signed::show(root, &whole()?, is_unread, asked)?);
            Ok(true)
        }
        ["agree", lane, asked @ ..] if !asked.is_empty() => {
            let (signed, left) = signed::agree(root, &whole()?, lane, asked)?;
            println!("codecs-notation: {lane} has read {signed} units; {left} of those named are left");
            Ok(true)
        }
        ["forms"] => {
            print!("{}", show::forms(&whole()?)?);
            Ok(true)
        }
        ["count", name, "pages", how, path, starts @ ..] => {
            // The same by pages, for a text whose parts have the same numbers: each part from the page that is named.
            let sections = pdfs::read(Path::new(path), "", How::of(how)?, &pdfs::names(&set)?)?;
            let starts = starts.iter().map(|own| Ok(own.parse()?)).collect::<Result<Vec<usize>>>()?;
            print!("{}", count::by_pages(&sections, &starts));
            println!("{name}");
            Ok(true)
        }
        ["count", name, rest @ ..] => {
            // A text by its name, or a file with how it is read: `count 14496-12 tagged <file>`.
            let names = pdfs::names(&set)?;
            let (sections, rest) = match rest {
                [
                    how @ ("tagged" | "scripted" | "printed" | "numbered" | "scanned" | "placed"),
                    path,
                    rest @ ..,
                ] => (pdfs::read(Path::new(path), "", How::of(how)?, &names)?, rest),
                _ if *name == "av1-spec" => (markdown::sections(&av1)?, rest),
                _ => {
                    let text = pdfs::TEXTS.iter().find(|text| text.name == *name).context("no such text")?;
                    (text.sections(&set.directory(name)?, &names)?, rest)
                }
            };
            match rest {
                ["of", asked @ ..] => println!("{}", count::sum(&sections, asked)),
                ["show", asked @ ..] => {
                    for own in sections.iter().filter(|own| asked.contains(&&*own.number)) {
                        for block in &own.blocks {
                            println!("[{:?} {}] {}", block.kind, block.line, block.source.trim_end());
                        }
                    }
                }
                [parts] => print!("{}", count::show(&sections, parts.parse()?)),
                _ => print!("{}", count::show(&sections, 1)),
            }
            Ok(true)
        }
        ["lines", path, from, to] => {
            // How each line of some pages stands: its place, its letters, and its cells.
            let names = pdfs::names(&set)?;
            let own = pdf_text::document::Document::read(std::fs::read(path)?, &names)?;
            let pages = from.parse::<usize>()?..=to.parse()?;
            let below = own.sections.iter().flat_map(|own| {
                own.heading.iter().map(|line| (line, 'H')).chain(own.blocks.iter().flat_map(|own| {
                    own.lines.iter().enumerate().map(|(at, line)| (line, if at == 0 { 'B' } else { ' ' }))
                }))
            });
            for (line, what) in below.filter(|(line, _)| pages.contains(&line.page)) {
                let own = &line.line;
                let letters = [(own.is_fixed, 'f'), (own.is_bold, 'b'), (own.is_italic, 'i')];
                let letters: String = letters.iter().map(|(is, c)| if *is { *c } else { '.' }).collect();
                let cells: Vec<String> = own
                    .cells
                    .iter()
                    .map(|cell| {
                        format!("{:.0}{}:{}", cell.left, if cell.is_bold { "b" } else { "" }, cell.text)
                    })
                    .collect();
                println!(
                    "{} {:6.1} {what}{letters} {:4.1} {}",
                    line.page,
                    own.base,
                    own.size,
                    cells.join(" | ")
                );
            }
            Ok(true)
        }
        ["text", section] => {
            print!("{}", placed::printed(&whole()?.sections, section));
            Ok(true)
        }
        ["pieces"] => {
            let own = whole()?;
            let (pieces, open) = (&own.pieces, &own.open);
            for one in open {
                println!("{} {} ({}): {}", one.section, one.piece, one.place, one.why);
            }
            let count = |is_one: &dyn Fn(&codecs_notation::tree::Item) -> bool| {
                pieces.iter().flat_map(|own| &own.items).filter(|own| is_one(own)).count()
            };
            use codecs_notation::tree::Item;
            println!(
                "{} pieces are read, {} are open; {} functions, {} tables, {} steps, {} values",
                pieces.len(),
                open.len(),
                count(&|own| matches!(own, Item::Function(_))),
                count(&|own| matches!(own, Item::Table(..))),
                count(&|own| matches!(own, Item::Step(_))),
                count(&|own| matches!(own, Item::Value(_)))
            );
            Ok(open.is_empty())
        }
        // The cells of a table, a line for each row: what a line `rows` of `readings.txt` counts its columns in.
        ["table", section, unit] => {
            let text = whole()?;
            let block = codecs_notation::columns::block(&text.sections, section, unit.parse()?)?;
            for (at, row) in codecs_notation::columns::rows(block).iter().enumerate() {
                let cells: Vec<String> =
                    row.iter().enumerate().map(|(at, own)| format!("{}`{own}`", at + 1)).collect();
                println!("{}: {}", at + 1, cells.join(" "));
            }
            Ok(true)
        }
        ["signs", section, piece] => {
            println!("{}", read::numbered(&whole()?.sections, section, piece.parse()?)?);
            Ok(true)
        }
        _ => bail!(
            "the commands are `gen [--check]`, `coverage --input av1-spec=<directory>`, `units [--unread] [<unit>|<section> …]`, \
            `agree <lane> <unit>|<section>|all … [--but <unit>|<section> …]`, `forms`, `signs <section> <piece>`, `paragraphs <section>`, \
            `words <section> <paragraph>`, \
            `steps <process>` and `open`"
        ),
    }
}

/// Whether the marks of a text name the Lean that runs; it says which of them do not.
fn are_placed(root: &Path, text: &Text) -> Result<bool> {
    let from = root.join(text.spec.data).join("marks.txt");
    let marks = std::fs::read_to_string(&from).with_context(|| format!("reading {}", from.display()))?;
    let wrong = text.misplaced(&marks)?;
    wrong.iter().for_each(|own| eprintln!("{own}"));
    Ok(wrong.is_empty())
}
