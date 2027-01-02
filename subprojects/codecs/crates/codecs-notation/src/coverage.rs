//! `codecs-notation coverage --input av1-spec=<directory>`: the units of the texts, a line of JSON for each (spec 004 FR25).
//!
//! - A function, a table of numbers and a table of names are transcribed when `gen` makes Lean of them. Steps that are no function are a part of
//!   what the words around them say, and are done when these are.
//! - Every paragraph and every item of a list is a unit by its number in the section, `7.9.2/3`, and so is a picture of a formula. It is transcribed
//!   when it is read, or when `readings.txt` says by its place what it means. One that says nothing that is done is left out, by its place too.
//! - A function also rests on the variables that it reads and that nothing gives a value, by their names.
//! - What the text calls informative is left out, and so is a piece of its notation that the reader names with a reason. A note is not called
//!   informative, and waits for somebody to look at it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use pdf_text::Names;
use pdf_text::names::{ENCODINGS, GLYPHS, METRICS};
use units::marks::{self, Declarations, MARKED, SECOND, SECOND_OF_NOTHING, Sentence};
use units::sentences::{Binding, Form, Passage};
use units::{Kind as Of, Unit};

use crate::constants;
use crate::markdown::{self, Kind, Section};
use crate::marks::{Known, Mark};
use crate::placed;
use crate::processes::State;
use crate::scopes;
use crate::signed;
use crate::spec::{self, Spec};
use crate::text;
use crate::texts;
use crate::tree::{Expr, Function, Item, Stmt};

/// The texts that are read here, and not by their sentences alone (`texts`).
const READ: [&Spec; 2] = [&spec::AV1, &spec::VP9];

/// The Lean by hand that marks name, from the root of the repository.
pub const LEAN: &str = "subprojects/codecs/lean/Codecs";

const STEPS: &str = "the words around its pseudo-code";
const SENTENCE: &str = "a sentence of a process";
const TABLE: &str = "a table";
const COLUMN: &str = "a column of a table";
const FORMULA: &str = "a formula";
const UNSEEN: &str = "somebody to look at it";
const STREAMS: &str = "a check of what streams keep to";
const INFORMATIVE: &str = "the text says that it is informative";
const READER: &str = "it explains something to the person who reads (`marks.txt`)";
const HEAD: &str = "it introduces what stands under it, which has its own unit (`marks.txt`)";
const REMARK: &str = "it says nothing that is done (`readings.txt` names it)";

/// Print the units of these texts.
pub fn print(arguments: &[String]) -> Result<()> {
    use std::io::Write as _;
    let (inputs, others) = units::inputs(arguments)?;
    ensure!(others.is_empty(), "no option {}", others.join(" "));
    let of = |name: &str| READ.iter().find(|own| own.input == name);
    let of_names = [GLYPHS, METRICS, ENCODINGS];
    let is_here = |name: &String| of(name).is_some();
    if inputs.iter().any(|(name, _)| !is_here(name) && !of_names.contains(&&**name)) {
        let others = inputs.iter().filter(|(name, _)| !is_here(name));
        let others = others
            .flat_map(|(name, directory)| ["--input".to_string(), format!("{name}={}", directory.display())]);
        texts::run(&std::iter::once("coverage".to_string()).chain(others).collect::<Vec<_>>())?;
    }
    let mut out = std::io::stdout().lock();
    let directory = |name: &str| {
        let own = inputs.iter().find(|(own, _)| own == name).map(|(_, directory)| directory.as_path());
        own.with_context(|| format!("no `--input {name}=…`, which it needs besides the texts"))
    };
    for (name, own) in &inputs {
        let text = match of(name) {
            None => continue,
            Some(spec) if spec.input == spec::AV1.input => markdown::read(own)?,
            Some(_) => placed::read(
                own,
                &Names::read(directory(GLYPHS)?, directory(METRICS)?, directory(ENCODINGS)?)?,
            )?,
        };
        let (units, read) = units_of(&text)?;
        writeln!(out, "{}", units::read_line(name, &read))?;
        for unit in units {
            writeln!(out, "{}", unit.line()?)?;
        }
    }
    Ok(())
}

/// The units, and how many are from each file.
fn units_of(text: &text::Text) -> Result<(Vec<Unit>, BTreeMap<String, usize>)> {
    let homes = homes(text);
    let written = written(text)?;
    let checks = text.checks.places();
    let known = Known::of(text)?;
    let lean = Declarations::of(Path::new(LEAN))?;
    let tied = signed::tied(text)?;
    let readings = signed::readings(Path::new("."), text.spec)?;
    let mut all: Vec<Unit> = Vec::new();
    let mut read: BTreeMap<String, usize> = BTreeMap::new();
    for section in &text.sections {
        let before = all.len();
        of_section(section, text, &homes, &written, &mut all)?;
        // A paragraph that the reader has read, and beside that a check for what it asks: that is by hand, and waits like the others.
        let has_check =
            |unit: &Unit| unit.waits.is_empty() && unit.excluded.is_none() && checks.contains(&unit.unit);
        for unit in all[before..].iter_mut().filter(|unit| has_check(unit)) {
            if !signed::is_read(&readings, &tied, &unit.unit) {
                unit.waits.push(SECOND.into());
            }
        }
        // What a check asks, what a form holds, and what a mark says of the others: each waits until somebody has read it.
        for unit in all[before..].iter_mut().filter(|unit| !unit.waits.is_empty() && unit.excluded.is_none())
        {
            let name = unit.unit.clone();
            let mut is_read = signed::is_read(&readings, &tied, &name);
            let mut out = None;
            unit.waits = match text.marks.of(&name) {
                _ if checks.contains(&name) => vec![],
                Some(Mark::Reader) => {
                    out = Some(READER);
                    vec![]
                }
                Some(Mark::Head) => {
                    out = Some(HEAD);
                    vec![]
                }
                Some(Mark::Out(why)) => {
                    out = Some(why);
                    vec![]
                }
                Some(mark @ (Mark::Uses(_) | Mark::Lean(_))) => {
                    known.missing(mark, &lean).into_iter().map(|name| format!("`{name}`")).collect()
                }
                None => {
                    let paragraph = name.rsplit_once('/').and_then(|(_, own)| own.parse::<usize>().ok());
                    let blocks =
                        section.blocks.iter().enumerate().filter(|(_, block)| block.kind == Kind::Prose);
                    let block = paragraph.and_then(|own| blocks.map(|(at, _)| at).nth(own - 1));
                    match block.map_or(Ok(None), |at| signed::form(&known, section, at, text, &lean))? {
                        Some(form) => {
                            is_read = signed::is_read(&readings, &tied, &format!("form/{form}"));
                            vec![]
                        }
                        None => continue,
                    }
                }
            };
            if unit.waits.is_empty() && !is_read {
                // What a check asks, a form holds or the text's own functions do is held to it; the Lean by hand that a mark names, where a comment there says which sentence it is for.
                let is_held = match text.marks.of(&name) {
                    Some(Mark::Lean(names)) if !checks.contains(&name) => {
                        let words = tied.get(&name).map_or("", |own| own.words.as_str());
                        readings.number(&name).is_some()
                            || lean.hold(
                                &[marks::Mark::Lean(names.clone())],
                                &Sentence::of_itself(words, &name, unit.kind != units::Kind::Table)
                                    .of_text(text.spec.input),
                            )
                    }
                    _ => true,
                };
                let second = match () {
                    () if out.is_some() => SECOND_OF_NOTHING,
                    () if is_held => SECOND,
                    () => MARKED,
                };
                unit.waits.push(second.into());
            } else if unit.waits.is_empty() {
                unit.excluded = out.map(str::to_string);
            }
        }
        *read.entry(section.file.to_string()).or_default() += all.len() - before;
    }
    let mut seen = BTreeSet::new();
    let twice = all.iter().find(|unit| !seen.insert(unit.unit.clone()));
    ensure!(twice.is_none(), "two units have the name {}", twice.map_or("", |unit| &unit.unit));
    Ok((all, read))
}

/// The unit in which each name is defined.
fn homes(text: &text::Text) -> BTreeMap<String, String> {
    let items = text.pieces.iter().flat_map(|piece| piece.items.iter().map(|item| (&piece.section, item)));
    let mut homes: BTreeMap<String, String> = items
        .filter_map(|(section, item)| {
            let name = item.name()?;
            Some((name.to_string(), format!("{section}/{name}")))
        })
        .collect();
    for own in &text.constants {
        homes.insert(own.name.clone(), format!("{}/table-{}", own.section, own.table));
    }
    homes
}

fn of_section(
    section: &Section,
    text: &text::Text,
    homes: &BTreeMap<String, String>,
    written: &BTreeSet<String>,
    all: &mut Vec<Unit>,
) -> Result<()> {
    let number = &section.number;
    let is_informative = section.is_informative(&text.sections);
    let chapter = number.split('.').next().unwrap_or_default();
    let processes = &text.processes;
    let mut put = |name: String, kind: Of, waits: Option<&str>, uses: Vec<String>, excluded: Option<&str>| {
        let excluded = is_informative.then_some(INFORMATIVE).or(excluded);
        all.push(Unit {
            text: text.spec.input.into(),
            unit: format!("{number}/{name}"),
            kind,
            waits: waits.filter(|_| excluded.is_none()).map(str::to_string).into_iter().collect(),
            uses,
            excluded: excluded.map(str::to_string),
        });
    };
    for open in text.open.iter().filter(|open| open.section == *number) {
        let why = open.is_meant.then_some(&*open.why);
        put(format!("steps-{}", open.piece), Of::Algorithm, Some(STEPS), vec![], why);
    }
    let is_in = |own: &BTreeSet<(String, usize)>, at: usize| own.contains(&(number.clone(), at));
    for (at, block) in section.numbered(&[Kind::Prose]) {
        let binding = binding(&block.source);
        let is_of_a_decoder = binding.is_some() || text.spec.said.contains(&chapter);
        let kind = match binding {
            Some(_) => Of::Requirement,
            None if is_of_a_decoder => Of::Definition,
            None => Of::Prose,
        };
        let (kind, waits, excluded) = match processes.states.get(&(number.clone(), at)) {
            Some(State::Read | State::ByHand) => {
                (if binding.is_some() { kind } else { Of::Definition }, None, None)
            }
            Some(State::Remark) => (kind, None, Some(REMARK)),
            Some(State::Requires) => (kind, Some(STREAMS), None),
            Some(State::Open(_) | State::Elsewhere) => (kind, Some(SENTENCE), None),
            None => (
                kind,
                Some(binding.map_or(if is_of_a_decoder { SENTENCE } else { UNSEEN }, Binding::waits)),
                None,
            ),
        };
        put(at.to_string(), kind, waits, vec![], excluded);
    }
    let mut add =
        |name: String, kind: Of, waits: Option<&str>, uses: Vec<String>| put(name, kind, waits, uses, None);
    for piece in text.pieces.iter().filter(|piece| piece.section == *number) {
        let mut has_steps = false;
        for item in &piece.items {
            match item {
                Item::Function(function) => {
                    add(function.name.clone(), Of::Algorithm, None, calls(function, homes, written));
                }
                Item::Table(name, sizes, values) => {
                    let mut names = BTreeSet::new();
                    sizes.iter().chain([values]).for_each(|one| named(one, &mut names));
                    add(name.clone(), Of::Table, None, places(&names, homes));
                }
                Item::Step(_) | Item::Value(_) => has_steps = true,
            }
        }
        if has_steps {
            let waits = (!is_in(&processes.pieces, piece.piece)).then_some(STEPS);
            add(format!("steps-{}", piece.piece), Of::Algorithm, waits, vec![]);
        }
    }
    let of = |kind: Kind| section.blocks.iter().filter(move |block| block.kind == kind).enumerate();
    for (at, block) in of(Kind::Table) {
        let waits = match constants::of_table(block)?.is_empty() {
            _ if is_in(&processes.choices, at + 1) => None,
            true => Some(TABLE),
            false => constants::has_more(block).then_some(COLUMN),
        };
        add(format!("table-{}", at + 1), Of::Table, waits, vec![]);
    }
    for (at, _) in of(Kind::Note) {
        add(format!("note-{}", at + 1), Of::Prose, Some(UNSEEN), vec![]);
    }
    for (at, _) in of(Kind::Picture) {
        add(format!("picture-{}", at + 1), Of::Definition, Some(FORMULA), vec![]);
    }
    Ok(())
}

/// What a paragraph says that binds, the strongest of it. What conforming streams keep to is asked for in other words.
fn binding(paragraph: &str) -> Option<Binding> {
    let mut passage = Passage::default();
    passage.push(paragraph, Form::Prose);
    let own = passage.sentences().iter().map(|(binding, _)| *binding).min();
    if passage.text().contains("a requirement of ") { Some(Binding::Must) } else { own }
}

/// The names in an expression: of tables, constants, variables and functions.
fn named(own: &Expr, names: &mut BTreeSet<String>) {
    own.walk(&mut |one| {
        if let Expr::Name(name) | Expr::Call(name, _) = one {
            names.insert(name.clone());
        }
    });
}

/// The variables that some function or process gives a value, or that a decoder has from the start, and the functions that words define.
fn written(text: &text::Text) -> Result<BTreeSet<String>> {
    let mut all: BTreeSet<String> = text.readings.given().iter().map(|(name, _)| name.clone()).collect();
    for own in text.routines()? {
        all.extend(own.function.parameters.iter().cloned());
        all.extend(gives(&own.function));
    }
    all.extend(text.processes.routines.iter().map(|own| own.function.name.clone()));
    all.extend(text.processes.calls.keys().cloned());
    Ok(all)
}

/// The variables that a function gives a value: `a = b`, `a[ i ]++`, a syntax element.
fn gives(function: &Function) -> BTreeSet<String> {
    let mut all = BTreeSet::new();
    let mut look = |step: &Stmt| {
        if let Stmt::Set(to, ..) | Stmt::Read(to, _) | Stmt::Copy(to, _) = step {
            all.extend(to.base().map(str::to_string));
        }
        if let Stmt::Invoke(_, _, outputs) = step {
            all.extend(outputs.iter().filter_map(|own| own.to.base()).map(str::to_string));
        }
        for own in step.expressions() {
            own.walk(&mut |one| {
                if let Expr::After(to, _) | Expr::Set(to, _) = one {
                    all.extend(to.base().map(str::to_string));
                }
            });
        }
    };
    function.body.iter().for_each(|step| step.walk(&mut look));
    all
}

/// What a function calls, and the tables and constants that it reads. A function that only words define is there by its name, and so is a
/// variable to which no function gives a value.
fn calls(function: &Function, homes: &BTreeMap<String, String>, written: &BTreeSet<String>) -> Vec<String> {
    let (mut names, mut called) = (BTreeSet::new(), BTreeSet::new());
    let mut look = |step: &Stmt| {
        for own in step.expressions() {
            named(own, &mut names);
            own.walk(&mut |one| {
                if let Expr::Call(name, _) = one {
                    called.insert(name.clone());
                }
            });
        }
    };
    function.body.iter().for_each(|step| step.walk(&mut look));
    names.remove(&function.name);
    called.remove(&function.name);
    names.retain(|name| !function.parameters.contains(name));
    let mut all = places(&names, homes);
    called.extend(names);
    all.extend(
        called.into_iter().filter(|name| {
            !homes.contains_key(name) && !written.contains(name) && !scopes::is_built_in(name)
        }),
    );
    all
}

fn places(names: &BTreeSet<String>, homes: &BTreeMap<String, String>) -> Vec<String> {
    let all: BTreeSet<&String> = names.iter().filter_map(|name| homes.get(name)).collect();
    all.into_iter().cloned().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse;
    use crate::signs::{Form, Piece};

    /// spec 004 FR25: a function uses what it calls and reads, by the units that define it, and what only words define by its name.
    #[test]
    fn functions_use_what_they_call() {
        let source = "a( b ) {\n  c = Tt[ b ] + a( 1 ) + Gg\n  if ( c == ONE )\n    d( e( ), Hh )\n}";
        let items = parse::items(&Piece::cut(source, Form::Code, 1).unwrap().signs).unwrap();
        let [Item::Function(own)] = &items[..] else { panic!() };
        let homes = [("Tt", "2/Tt"), ("ONE", "3/table-1"), ("d", "4/d"), ("a", "1/a")];
        let homes = homes.map(|(name, home)| (name.to_string(), home.to_string())).into_iter().collect();
        assert_eq!(gives(own), BTreeSet::from(["c".to_string()]));
        // Some other function gives `Hh` a value.
        let written = ["c", "Hh"].map(str::to_string).into_iter().collect();
        assert_eq!(calls(own, &homes, &written), ["2/Tt", "3/table-1", "4/d", "Gg", "e"]);
    }

    /// spec 004 FR25: a paragraph is a requirement by its strongest word, and by those that conforming streams are asked with.
    #[test]
    fn paragraphs_bind_by_their_words() {
        assert_eq!(binding("A must be 1. B should be 2."), Some(Binding::Must));
        assert_eq!(binding("It is a requirement of\nthe miller that a is 1."), Some(Binding::Must));
        assert_eq!(binding("A should be 1."), Some(Binding::Should));
        assert_eq!(binding("A is set equal to 1."), None);
    }
}
