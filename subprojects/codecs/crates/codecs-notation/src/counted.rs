//! Which units of a text its program has by itself, for a text whose sentences, formulas and tables are counted together (`Block::units`): H.264's. The others count in
//! `coverage`.
//!
//! Each unit is judged alone, and one that nothing here says something about stays open:
//!
//! - A **syntax table** is one that the program is made of, whose tree gives its signs back.
//! - A **formula** is so too when it defines a function, or when it stands in a process that is read to its end, or beside a syntax table that calculates it.
//! - A **table** is one whose names, arrays or choices the program has (`columns`).
//! - A **sentence** gives an element its value in the syntax tables, or says between which numbers one stays, which the program with checks asks behind it, or is a step of a process
//!   that is read to its end. One that begins with elements and says what a value of them means is held when a case for that value was entered, in a process or where a variable follows from it. That a syntax table
//!   asks for one says only what is there: then it is enough for a sentence about what is present.
//! - A sentence that only **introduces** others is done with them, and one that names what a process is given, or gives, with the process.
//!
//! And each has to run: the examples of the text (`spec-data/<text>/<version>/examples.txt`) carry out every step that is made of it (`carried`). What only stands beside these is
//! open, and so is a sentence of which no example enters some case.
//!
//! What `readings.txt` says by hand is not among them: it has a mark that names what is made of it, and that waits for a second reader.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;

use crate::carried::{Carried, Steps, Used};
use crate::markdown::{Block, Kind, Section, Units};
use crate::processes::{State, first_open, functions};
use crate::readings::numbers;
use crate::scopes::{Kind as Of, Routine};
use crate::semantics;
use crate::signs::Sign;
use crate::spec::Spec;
use crate::text::Text;
use crate::tree::{Item, Stmt};
use crate::words::cursor::Reader;
use crate::words::{self, Paragraph};

/// The names of these units: `7.4.3/53`.
pub fn units(text: &Text) -> Result<BTreeSet<String>> {
    held(text, false)
}

/// The units that count only when what `readings.txt` says of wordings is right: somebody has said by hand what they mean, so each has a mark, too.
pub fn by_wordings(text: &Text) -> Result<BTreeSet<String>> {
    Ok(held(text, true)?.difference(&held(text, false)?).cloned().collect())
}

fn held(text: &Text, has_wordings: bool) -> Result<BTreeSet<String>> {
    let steps = Steps::of(text)?;
    let carried = Carried::read(text.spec.carried)?;
    // The sentences of which some example needs a step, and the names that such steps look at.
    let (is_done, used) = (carried.places(&steps), carried.used(&steps));
    let reached = reached(text, &carried.functions(&steps))?;
    let is_run = runs(text, &reached);
    let tables = tables(text, &used);
    // What an element means is for the table that reads it.
    let is_meant = |section: &str| {
        let mut all = reached.iter().filter_map(|own| (text.spec.semantics)(&own.section));
        all.any(|own| own == section)
    };
    let phrases = text.readings.phrases(&text.sections)?;
    let asked = text.asked(&mut text.routines()?).0;
    let said = text.said.iter().enumerate().filter(|(at, (_, is_done))| *is_done || asked.contains(at));
    let said = said.filter(|(_, (own, _))| is_meant(&own.section));
    let mut gives: BTreeSet<(&str, usize, usize)> =
        said.map(|(_, (own, _))| (&*own.section, own.unit, own.sentence)).collect();
    // A sentence of several elements is done when each of them is.
    for (at, (own, is_done)) in text.said.iter().enumerate() {
        if !is_done && !asked.contains(&at) {
            gives.remove(&(&*own.section, own.unit, own.sentence));
        }
    }
    let by_checks = text.checks.places();
    let is_by_hand = |section: &str, unit: usize| text.readings.of(section, unit).is_some();
    let made: BTreeSet<String> =
        steps.places.iter().flatten().flat_map(|own| crate::carried::each_of(own)).collect();
    let of_processes = reached.iter().filter(|own| own.kind == Of::Process);
    let is_given: BTreeSet<&str> = of_processes.map(|own| &*own.section).collect();
    let by_rows = tables_by_rows(text, &used)?;
    let mut marks = Vec::new();
    let mut all = BTreeSet::new();
    for section in &text.sections {
        let number = &*section.number;
        let is_written = !Spec::is_among(text.spec.not_written, number);
        let piece =
            |units: &Units| text.pieces.iter().find(|own| own.section == number && own.piece == units.first);
        let is_step = |own: &Units| text.processes.pieces.contains(&(number.to_string(), own.first));
        for (block, own) in section.blocks.iter().filter_map(|block| Some((block, block.units.as_ref()?))) {
            let is_held = |unit: usize, says: &str| -> Result<bool> {
                let place = format!("{number}/{unit}");
                // A head without a step of its own says what stands under it, or what goes into a process and comes out: then something of that was done.
                let is_head = !made.contains(&place)
                    && match text.processes.heads.get(&place) {
                        Some(under) if is_given.contains(number) && names_ends(says) => !under.is_empty(),
                        Some(under) => under.iter().any(|own| is_done.contains(own)),
                        None => false,
                    };
                let is_carried = is_done.contains(&place) || is_head;
                Ok(match block.kind {
                    Kind::Syntax | Kind::Code if !is_written => false,
                    Kind::Syntax | Kind::Code => {
                        is_carried
                            && piece(own).is_some_and(|read| {
                                let mut names = read.items.iter().filter_map(|item| item.name());
                                names.any(|name| reached.iter().any(|own| own.function.name == name))
                                    || is_step(own) && is_run.contains(number)
                            })
                    }
                    Kind::Table if text.spec.choices.iter().any(|(own, _)| *own == (number, unit)) => {
                        is_carried
                    }
                    Kind::Table => {
                        let decides = text.readings.decided().contains_key(&(number.to_string(), unit));
                        tables.contains(&(number, unit))
                            && (is_meant(number) || is_run.contains(number))
                            && (!decides || is_carried)
                    }
                    // What is said by hand has a mark.
                    _ if is_by_hand(number, unit) => false,
                    Kind::Prose if by_checks.contains(&format!("{number}/{unit}")) => is_carried,
                    Kind::Prose if is_meant(number) || is_run.contains(number) => {
                        let place = (number.to_string(), own.first);
                        // A head says what stands under it, and is no more than that.
                        let is_hollow = text.processes.hollow.contains(&place)
                            && Some(unit) == own.numbered().last().map(|(at, _)| at);
                        let has_steps = !is_hollow
                            && is_run.contains(number)
                            && text.processes.states.get(&place) == Some(&State::Read);
                        // An item of a list can be a condition, or say what goes in or comes out.
                        let is_item = is_run.contains(number)
                            && text.processes.states.get(&place) == Some(&State::Read);
                        let is_step = |signs: &[Sign]| {
                            is_carried
                                && has_steps
                                && words::sentences(signs, &phrases).is_ok_and(|own| !own.is_empty())
                                || is_carried && is_item && words::condition(signs, &phrases).is_ok()
                                || is_item
                                    && !made.contains(&format!("{number}/{unit}"))
                                    && is_given.contains(number)
                                    && names_what_is_given(signs, &given_to(&reached, number))
                        };
                        let one = Paragraph::cut(says, block.line)?;
                        let signs = text.readings.reworded(one.signs());
                        if !has_wordings && signs != one.signs() {
                            return Ok(false);
                        }
                        // Each of its sentences by itself: one can say what an element is for, and the next one between which numbers it stays.
                        let all = semantics::sentences(&signs);
                        let is_done = |(sentence, signs): (usize, &[Sign])| {
                            is_carried && is_meant(number) && gives.contains(&(number, unit, sentence))
                                || says_what_for(signs, &used)
                                || is_step(signs)
                        };
                        !all.is_empty() && all.into_iter().enumerate().all(is_done)
                    }
                    _ => false,
                })
            };
            for (unit, says) in own.numbered() {
                if by_rows.contains(&(number, unit)) || is_held(unit, says)? {
                    all.insert(format!("{number}/{unit}"));
                }
                // The number of a step is done with the step behind it.
                if is_mark(says) {
                    marks.push((number, unit));
                }
            }
        }
    }
    for (section, unit) in marks {
        if all.contains(&format!("{section}/{}", unit + 1)) {
            all.insert(format!("{section}/{unit}"));
        }
    }
    Ok(all)
}

/// Whether a sentence announces what goes into a process or comes out of it.
fn names_ends(says: &str) -> bool {
    says.starts_with("Input") || says.starts_with("Output")
}

/// Whether this is only the mark of an item, `1.` or `a.`.
fn is_mark(says: &str) -> bool {
    let own = says.strip_suffix('.').unwrap_or_default();
    let is_letter = matches!(own.as_bytes(), [c] if c.is_ascii_lowercase());
    is_letter || !own.is_empty() && own.bytes().all(|c| c.is_ascii_digit())
}

/// The names that the process of a section is given and that it gives.
fn given_to(reached: &[Routine], section: &str) -> BTreeSet<String> {
    let own = reached.iter().filter(|own| own.kind == Of::Process && own.section == section);
    own.flat_map(|own| own.function.parameters.iter().chain(&own.outputs)).cloned().collect()
}

/// Whether a sentence is about what a process is given or gives, by the names that it has for that, and names no other variable: one that it has not would be left out here.
fn names_what_is_given(signs: &[Sign], names: &BTreeSet<String>) -> bool {
    let is_variable = |own: &str| {
        crate::parse::is_name(own)
            && own.starts_with(|c: char| c.is_ascii_lowercase())
            && own[1..].contains(|c: char| c.is_ascii_uppercase() || c.is_ascii_digit())
    };
    let mut is_there = false;
    for sign in signs {
        if names.contains(&sign.text) {
            is_there = true;
        } else if is_variable(&sign.text) || ASKS.contains(&&*sign.text) {
            return false;
        }
    }
    is_there
}

/// The tables that are read whole, by lines that name their columns or their rows, into arrays that a function which runs looks into.
fn tables_by_rows<'a>(text: &'a Text, used: &Used) -> Result<BTreeSet<(&'a str, usize)>> {
    // What is read of each table: numbers of columns, and first cells of rows.
    type Lines<'a> = (BTreeSet<usize>, BTreeSet<&'a str>);
    let mut read: BTreeMap<(&str, usize), Lines> = BTreeMap::new();
    let mut all: BTreeSet<(&str, usize)> = text.spec.modes.iter().copied().collect();
    // Those of contexts are two, for `m` and for `n`.
    let is_used = |own: &&crate::readings::Rows| {
        used.has(&own.name)
            || own.kind == "contexts" && used.has(&format!("{}_m", own.name))
            || own.kind == "ratios" && used.has(&format!("{}_1", own.name))
    };
    for own in text.readings.arrays().iter().filter(is_used) {
        for &table in &own.tables {
            // All digits of the picture are numbers of the array; and each cell of these is read, or is an error.
            if ["drawn", "contexts", "increments", "priors"].contains(&&*own.kind) {
                all.insert((&*own.section, table));
            }
            if ["drawn", "signs", "contexts", "increments", "priors"].contains(&&*own.kind) {
                continue;
            }
            let (columns, rows) = read.entry((&*own.section, table)).or_default();
            match &*own.kind {
                "codes" => {
                    columns.extend(numbers(&own.rest[0])?);
                    columns.extend(own.rest[1..].iter().flat_map(|own| own.parse::<usize>()));
                }
                "array" | "names" | "levels" | "ratios" => {
                    columns.extend(own.rest.iter().take(2).flat_map(|own| own.parse::<usize>()))
                }
                "column" => columns.extend([1].into_iter().chain(own.rest[0].parse())),
                // Each half has the same columns.
                "halves" => {
                    let wide: usize = own.rest[2].parse()?;
                    let all = numbers(&own.rest[1])?.into_iter().chain(own.rest[0].parse());
                    columns.extend(all.flat_map(|own| (0..4).map(move |half| own + half * wide)));
                }
                "lines" => rows.extend(own.rest.iter().map(|own| &**own)),
                "places" => rows.extend(["idx", &*own.rest[0]]),
                _ => {}
            }
        }
    }
    // What a table decides is code, whose steps are counted where they stand.
    for ((section, table), columns) in text.readings.decided() {
        read.entry((&**section, *table)).or_default().0.extend(columns);
    }
    for (section, table, value, name, _) in text.readings.values() {
        read.entry((&**section, *table)).or_default().0.extend([*value, *name]);
    }
    for (place, (columns, names)) in read {
        let rows = crate::columns::rows(crate::columns::block(&text.sections, place.0, place.1)?);
        let count = rows.iter().map(Vec::len).max().unwrap_or_default();
        let is_whole = (1..=count).all(|own| columns.contains(&own));
        let has_rows =
            !names.is_empty() && rows.iter().all(|own| own.first().is_none_or(|own| names.contains(&**own)));
        if is_whole || has_rows {
            all.insert(place);
        }
    }
    Ok(all)
}

/// How a sentence goes on that says what elements are for.
const FOR: &[&str] = &[
    "specifies|specify|indicates|indicate|identifies|identify|selects|select",
    "is|are used",
    "is|are the|a|an",
    "together with",
];

/// Words of a sentence that says more than that.
const ASKS: &[&str] = &[
    "shall",
    "must",
    "should",
    "may",
    "inferred",
    "required",
    "requirement",
    "ignore",
    "ignored",
    "discard",
    "discarded",
    "constrained",
    "reserved",
    "forbidden",
];

/// Whether a sentence only says what a value of the elements means that it begins with, `a equal to 1 indicates …`, and a case was entered that is for it. One that says what an
/// element is for, `a specifies …`, is left to people: that something looks at `a` says nothing of what it does with it.
fn says_what_for(signs: &[Sign], used: &Used) -> bool {
    if signs.iter().any(|sign| ASKS.contains(&&*sign.text)) {
        return false;
    }
    let mut reader = Reader::new(signs);
    let Some(all) = reader.names_first() else { return false };
    // `as follows` announces what comes, and says of no element that it is there.
    let is_of_presence = signs.iter().enumerate().any(|(at, sign)| {
        ["present", "follow", "follows"].contains(&&*sign.text) && (at == 0 || signs[at - 1].text != "as")
    });
    let is_one = |own: &String| {
        used.elements.contains(own)
            && (used.by_steps.contains(own) || is_of_presence && used.by_tables.contains(own))
    };
    reader.takes("syntax? element|elements");
    reader.takes("plus|minus");
    if reader.at > 0 && ["plus", "minus"].contains(&&*signs[reader.at - 1].text) {
        reader.at += 1;
    }
    // `equal to 1`, `values equal to 3, 4, and 5`
    let from = reader.at;
    if reader.takes("values? equal to").is_none() {
        return false;
    }
    let end = (reader.at..signs.len()).find(|&at| {
        !(crate::parse::value(&signs[at].text).is_some() || [",", "and", "or"].contains(&&*signs[at].text))
    });
    reader.at = end.unwrap_or(signs.len());
    let values: Vec<&str> = signs[from..reader.at]
        .iter()
        .map(|sign| &*sign.text)
        .filter(|own| own.bytes().all(|c| c.is_ascii_digit()))
        .collect();
    let is_told = |name: &String| values.iter().all(|own| used.is_told(name, own));
    !values.is_empty() && all.iter().all(|own| is_one(own) && is_told(own)) && reader.one_of(FOR).is_some()
}

/// The functions that something starts, by itself or through others, and that some example calls.
fn reached(text: &Text, called: &BTreeSet<String>) -> Result<Vec<Routine>> {
    let mut all: BTreeMap<String, Routine> =
        text.routines()?.into_iter().map(|own| (own.function.name.clone(), own)).collect();
    let mut left: BTreeSet<String> = text.spec.starts.iter().map(|own| own.to_string()).collect();
    let mut found = Vec::new();
    while let Some(name) = left.pop_first() {
        // One that is taken already is there no more.
        let Some(own) = all.remove(&name) else { continue };
        functions::calls_of(&Item::Function(own.function.clone()), &mut left);
        own.function.body.iter().for_each(|step| {
            step.walk(&mut |one| {
                if let Stmt::Invoke(process, ..) = one {
                    left.insert(process.clone());
                }
            });
        });
        found.push(own);
    }
    found.retain(|own| called.contains(&own.function.name));
    Ok(found)
}

/// The sections whose processes are read to their ends, and those that say what elements mean, whose steps stand in the syntax tables.
fn runs<'a>(text: &'a Text, reached: &'a [Routine]) -> BTreeSet<&'a str> {
    let is_there = |section: &str| {
        reached.iter().any(|own| {
            (text.spec.semantics)(&own.section).as_deref() == Some(section)
                || text.readings.behind(&own.section).any(|own| own == section)
        })
    };
    let behind = text.processes.behind.keys().map(String::as_str);
    let own =
        reached.iter().filter(|own| own.kind == Of::Process && first_open(&own.function.body).is_none());
    let all = behind.filter(|own| !text.readings.is_apart(own) && is_there(own));
    all.chain(own.map(|own| &*own.section)).collect()
}

/// The tables that the program has.
fn tables<'a>(text: &'a Text, used: &Used) -> BTreeSet<(&'a str, usize)> {
    let mut all = BTreeSet::new();
    // Each of its rows has a name, and a step looks at each of them.
    for ((place, ..), names) in text.spec.names.iter().zip(&text.names) {
        let block = crate::columns::block(&text.sections, place.0, place.1);
        let rows = block.map_or(0, |own| crate::constants::rows(own).len());
        let count: usize = names.values.values().map(Vec::len).sum();
        if count + 1 >= rows && names.values.keys().all(|own| used.has(own)) {
            all.insert(*place);
        }
    }
    let of = |section: &&Section| text.spec.arrays_in_rows.contains(&&*section.number);
    for section in text.sections.iter().filter(of) {
        let has_arrays = |own: &&Block| {
            let own = Section { blocks: vec![(*own).clone()], ..section.clone() };
            crate::columns::rows_of_arrays(&own) > 0
        };
        for block in section.blocks.iter().filter(|own| own.kind == Kind::Table).filter(has_arrays) {
            all.extend(block.units.as_ref().map(|own| (&*section.number, own.first)));
        }
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::signs::{Form, Piece};

    /// spec 068 FR21, spec 006 FR16, FR17: a sentence that says what a value of an element means is done when a case for that value was entered, in a process, or in a syntax table
    /// when it is about what is there. One that says what an element is for, or that asks for more, is not done by that.
    #[test]
    fn sentences_say_what_elements_are_for() {
        let set = |all: &[&str]| all.iter().map(|own| own.to_string()).collect::<BTreeSet<_>>();
        let elements = set(&["wool", "lamb", "hay", "goat"]);
        let values =
            [("wool", "1"), ("wool", "!=3"), ("lamb", "!=0"), ("hay", "!=0"), ("hay", "0"), ("horn", "1")];
        let values = values.map(|(name, value)| (name.to_string(), value.to_string())).into();
        let used =
            Used { elements, by_steps: set(&["wool", "lamb", "horn"]), by_tables: set(&["hay"]), values };
        let is = |source: &str| says_what_for(&Piece::cut(source, Form::Words, 1).unwrap().signs, &used);
        for done in [
            "wool equal to 1 indicates a coat.",
            "lamb equal to 1 specifies a small sheep.",
            "wool and lamb equal to 1 indicate a flock.",
            "hay equal to 1 specifies that goat is present.",
            "hay equal to 0 specifies that goat is not present.",
        ] {
            assert!(is(done), "{done}");
        }
        for open in [
            // Something looks at it, and nobody knows whether it does what this says.
            "wool specifies the coat.",
            "wool and lamb are used for something.",
            "wool plus 1 specifies the coat.",
            // Nobody was in a case for this value, or one for all others does not tell it from a third one.
            "wool equal to 0 indicates none.",
            "wool equal to 2 indicates two coats.",
            "lamb equal to 0 specifies a big sheep.",
            "wool not equal to 1 indicates none.",
            // A syntax table asks only whether something is there; and an element that is not read is none.
            "hay equal to 1 specifies the coat.",
            "horn equal to 1 specifies the coat.",
            "hay specifies the coat.",
            "goat specifies whether something follows.",
            "wool and goat specify the coat.",
            "The wool specifies the coat.",
            "wool specifies the coat, which shall be warm.",
            "wool is warm.",
        ] {
            assert!(!is(open), "{open}");
        }
    }

    fn signs_of(source: &str) -> Vec<Sign> {
        Piece::cut(source, Form::Words, 1).unwrap().signs
    }

    /// spec 006 FR16, spec 068 FR21: a sentence about what a process is given names nothing but that, and one with another variable, or that asks for more, stays open.
    #[test]
    fn sentences_name_what_a_process_is_given() {
        let names: BTreeSet<String> = ["sheepN", "wool"].map(str::to_string).into();
        for (words, is) in [
            ("a variable sheepN that says how many there are", true),
            ("Output here is wool, all of it.", true),
            ("a variable sheepN, and another one bladeN", false),
            ("the variable sheepN shall be 3", false),
            ("a sheep", false),
        ] {
            assert_eq!(names_what_is_given(&signs_of(words), &names), is, "{words}");
        }
        assert!(names_ends("Inputs to this process are:") && !names_ends("The input is read."));
        for (words, is) in [
            ("1.", true),
            ("12.", true),
            ("b.", true),
            ("1", false),
            ("ab.", false),
            (".", false),
            ("Wool.", false),
        ] {
            assert_eq!(is_mark(words), is, "{words}");
        }
    }

    /// Our own text with H.264's kind of units: a process, a head with two cases, a formula, a table in rows and a sentence that nobody carries out.
    fn barn(carried: &'static str) -> Text {
        use crate::markdown::{Units, section};
        const TABLE: &str = "| wool | hay |\n| 0 | 5 |\n| 1 | 7 |\n";
        let mut own = section(
            "7.1",
            "Barn process",
            &format!(
                "Barn is derived as follows:\n\n\
                \x20 * If Sheep is equal to 1, Barn is set equal to HayOf[ 1 ].\n\n\
                \x20 * Otherwise, Barn is set equal to 2.\n\n{TABLE}"
            ),
        );
        for (at, block) in
            own.blocks.iter_mut().filter(|own| !matches!(own.kind, Kind::Heading | Kind::Space)).enumerate()
        {
            if block.source.starts_with('|') {
                block.kind = Kind::Table;
            }
            block.units = Some(Units::of(at + 1, vec![block.source.trim().to_string()]));
        }
        let spec: &'static Spec = Box::leak(Box::new(Spec {
            corrections: "",
            readings: "rows array 7.1 4 HayOf 1 2\n",
            checks: "",
            chapters: &["7"],
            said: &["7"],
            starts: &["process_7_1"],
            without_number: &[],
            left_out: &[],
            names: &[],
            modes: &[],
            choices: &[],
            arrays_in_rows: &[],
            carried,
            ..crate::spec::H264
        }));
        crate::text::read(spec, vec![own]).unwrap()
    }

    /// spec 006 FR16, spec 068 FR21: a unit counts when a run carried out every step that is made of it. A head counts with what stands under it, and a table with an array that was
    /// looked into: the case that nobody entered stays open, and so does everything when the function is another one now.
    #[test]
    fn units_count_when_they_were_carried_out() {
        let text = barn("");
        assert!(units(&text).unwrap().is_empty(), "nobody ran it");
        let steps = Steps::of(&text).unwrap();
        let of = |numbers: &[usize]| {
            let all = BTreeMap::from([("process_7_1".to_string(), numbers.iter().copied().collect())]);
            let own = Carried::of(&steps, &all).unwrap().write();
            let own = units(&barn(Box::leak(own.into_boxed_str()))).unwrap();
            own.into_iter().collect::<Vec<_>>().join(" ")
        };
        // The call, the case, all others, the condition, and a step in each.
        assert_eq!(steps.places.len(), 6, "{:?}", steps.places);
        assert_eq!(of(&[0, 1, 3, 4]), "7.1/1 7.1/2 7.1/4");
        assert_eq!(of(&[0, 2, 5]), "7.1/1 7.1/3");
        assert_eq!(of(&[0, 1, 2, 3, 4, 5]), "7.1/1 7.1/2 7.1/3 7.1/4");
        assert!(
            units(&barn("process_7_1 00000000000000ff 0-5\n")).unwrap().is_empty(),
            "it had other steps then"
        );
    }
}
