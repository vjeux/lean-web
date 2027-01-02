//! `wgsl-gen coverage`: the units of WGSL, and what holds back each that is not done yet (spec 004 FR25).
//!
//! A unit is a list of steps, a definition, a table, a declaration or another paragraph that is not for the reader only, with the names
//! that `notation coverage` gives to those of every text of the web. `gen` reads every rule, keyword and sign of the grammar, the declarations
//! of §17.8, and what has a meaning in a table. Each cell of a table that is prose is a unit by its number,
//! `abs-float-builtin/table-1/cell-4`, and the table waits for it. What makes the others true is in `marks.rs`. A unit is done when a second
//! agent has read it with that.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, ensure};
use notation::whatwg::{self, DEFINES, OtherKind, Standard, Step};
use units::marks::SECOND;
use units::{Kind, Unit};

use crate::grammar::Item;
use crate::lean::Named;
use crate::marks::{Marks, SHORT, Tied, words};
use crate::page::squeezed;
use crate::text::Text;

/// The words with which a text says what must be (RFC 2119).
const ASKS: &[&str] = &["must", "shall", "should", "may", "required", "recommended", "optional"];

/// The reserved words are written as a rule that the grammar does not have (§16.2).
const RESERVED: &str = "_reserved";

/// The section that repeats for IANA what the text says elsewhere, with who may be asked (Appendix A).
const REGISTRATION: &str = "text-wgsl-media-type";

/// A unit with its words, and what it is here.
pub struct Read {
    pub unit: Unit,
    pub says: String,
    pub tied: Option<Tied>,
    /// Those of its words that no comment quotes, if one quotes the others.
    pub missing: Option<String>,
}

/// The units of the page. `text` is what `gen` makes of it.
pub fn units(page: &str, text: &Text, marks: &mut Marks) -> Result<Vec<Read>> {
    let page = Standard::of(whatwg::page(page)?);
    let called = called(&page);
    let mut ids = page.numbers();
    let named = Named::new(&text.plain, &text.grammar, &text.tokens)?;
    let generated = generated(text, &named)?;
    ids.extend(generated.keys().map(|id| (id.clone(), String::new())));
    for other in page.others() {
        other.ids.iter().for_each(|id| {
            ids.entry(id.clone()).or_default();
        });
    }
    let others = page.others();
    let paragraphs =
        others.iter().filter(|other| other.aside.is_none() && matches!(other.kind, OtherKind::Paragraph));
    let texts = paragraphs.map(|other| (&*other.text, other.heading.as_str()));
    marks.know(ids, data(text, &generated), texts);
    let marks = &*marks;
    let unit = |unit: String, kind: Kind, waits: Option<&str>| Unit {
        text: "wgsl".to_string(),
        unit,
        kind,
        waits: waits.map(str::to_string).into_iter().collect(),
        uses: vec![],
        excluded: None,
    };
    // A unit under a heading, with what it waits for as long as nothing is tied to it.
    let read = |mut unit: Unit, heading: &str, texts: &[String]| -> Result<Read> {
        let tied = marks.tie(&unit.unit, heading, texts)?;
        if let Some(tied) = &tied {
            unit.uses.extend(tied.uses.iter().cloned());
            unit.waits = if tied.is_read { vec![] } else { vec![tied.second.to_string()] };
            unit.excluded = tied.excluded.clone().filter(|_| tied.is_read);
            if unit.kind == Kind::Prose && tied.excluded.is_none() {
                unit.kind = Kind::Requirement;
            }
        }
        let missing = texts.iter().filter_map(|text| marks.missing(text)).collect::<Vec<_>>().join(" / ");
        let missing = (tied.is_none() && !missing.is_empty()).then_some(missing);
        Ok(Read { unit, says: texts.join("\n"), tied, missing })
    };
    // What `gen` reads, with the Lean that it writes.
    let written = |unit: Unit, says: &str, lean: &str| {
        let tied = marks.generated(&unit.unit, says, lean);
        let waits = if tied.is_read { vec![] } else { vec![SECOND.to_string()] };
        Read { unit: Unit { waits, ..unit }, says: says.to_string(), tied: Some(tied), missing: None }
    };
    // What nobody has to look at.
    let done = |unit: Unit, says: &str| Read { unit, says: says.to_string(), tied: None, missing: None };
    let mut out: Vec<Read> = Vec::new();
    for listed in page.lists() {
        let mut said = vec![listed.algorithm.intro.to_string()];
        said_by(&listed.algorithm.steps, &mut said);
        let mut uses = BTreeSet::new();
        links(&listed.algorithm.steps, &mut uses);
        let own = Unit {
            uses: uses.into_iter().map(|id| format!("wgsl:{id}")).collect(),
            ..unit(listed.id.clone(), Kind::Algorithm, Some("the steps of an algorithm"))
        };
        out.push(match listed.aside.filter(|_| !called.contains(&listed.id)) {
            Some(why) => {
                done(Unit { excluded: Some(why.to_string()), waits: vec![], ..own }, &said.join("\n"))
            }
            None => read(own, &listed.heading, &said)?,
        });
    }
    let known: BTreeSet<&str> = page
        .lists()
        .iter()
        .flat_map(|listed| [listed.id.as_str(), listed.id.split('+').next().unwrap_or_default()])
        .collect();
    let intros: BTreeSet<&str> = page.lists().iter().map(|listed| &*listed.algorithm.intro).collect();
    let tables: BTreeMap<String, &crate::tables::Table> =
        text.tables.all.iter().map(|table| (table.place.replacen('/', "/table-", 1), table)).collect();
    let codes: BTreeSet<String> =
        text.codes.iter().map(|place| place.replacen("/code-", "/data-", 1)).collect();
    let mut counts: BTreeMap<(String, &'static str), usize> = BTreeMap::new();
    let mut seen_tables = BTreeSet::new();
    // The rule whose lines come next, with how many have been there, and all that have been.
    let mut rule: Option<(&str, usize)> = None;
    let mut seen_lines = 0;
    for other in page.others() {
        // What introduces a list of steps belongs to it.
        if intros.contains(&*other.text) {
            continue;
        }
        // What is in an informative section or in an index is left out, unless something that is to be done calls it.
        let aside = if other.heading == REGISTRATION {
            Some("its section registers a media type")
        } else {
            other.aside
        };
        let excluded = aside.filter(|_| !other.ids.iter().any(|id| called.contains(id)));
        let mut next = |of: &str, kind: &'static str| {
            let n = counts.entry((of.to_string(), kind)).or_default();
            *n += 1;
            *n
        };
        let says = [other.text.to_string()];
        let mut own = Vec::new();
        match other.kind {
            OtherKind::Table => {
                let name = format!("{}/table-{}", other.heading, next(&other.heading, "table"));
                seen_tables.insert(name.clone());
                let Some(table) = tables.get(&name) else {
                    // §8.20 is the only section with a table that says in other words that it asks for nothing.
                    let why = "the text says that it is not normative".to_string();
                    out.push(done(Unit { excluded: Some(why), ..unit(name, Kind::Table, None) }, &says[0]));
                    continue;
                };
                let mut own =
                    written(unit(name.clone(), Kind::Table, None), &says[0], &rows_of(text, &table.place));
                let mut waits: BTreeSet<&str> = BTreeSet::new();
                let mut cells = Vec::new();
                for open in &table.open {
                    let asks = asks(&open.words);
                    let one = unit(
                        format!("{name}/cell-{}", open.cell),
                        if asks { Kind::Requirement } else { Kind::Prose },
                        Some(if asks { "a sentence outside a list" } else { "somebody to look at it" }),
                    );
                    let cell = read(one, &other.heading, std::slice::from_ref(&open.words))?;
                    // The cells are units of their own, and each says whether it is written.
                    let is_tied = cell.tied.is_some();
                    waits.extend((!cell.unit.waits.is_empty()).then_some(if is_tied {
                        SECOND
                    } else {
                        "the prose of a table"
                    }));
                    cells.push(cell);
                }
                waits.extend((!own.unit.waits.is_empty()).then_some(SECOND));
                own.unit.waits = waits.into_iter().map(str::to_string).collect();
                out.push(own);
                out.extend(cells);
            }
            OtherKind::Code => {
                let name = format!("{}/data-{}", other.heading, next(&other.heading, "data"));
                ensure!(codes.contains(&name), "nothing was read of {name}");
                let place = name.replacen("/data-", "/code-", 1);
                out.push(written(unit(name, Kind::Data, None), &says[0], &rows_of(text, &place)));
            }
            OtherKind::Paragraph => {
                let ids: Vec<&String> = other.ids.iter().filter(|id| !known.contains(id.as_str())).collect();
                if ids.is_empty() {
                    let (kind, name, waits) = match asks(&other.text) {
                        true => (Kind::Requirement, "requirement", "a sentence outside a list"),
                        false => (Kind::Prose, "prose", "somebody to look at it"),
                    };
                    let name = format!("{}/{name}-{}", other.heading, next(&other.heading, name));
                    // A line of the rule above.
                    let of_a_rule = rule.and_then(|(name, at)| Some((name, text.lines[name].get(at)?)));
                    let of_a_rule =
                        of_a_rule.filter(|(_, line)| line.words == squeezed(&other.text.replace('`', "")));
                    let lean = match of_a_rule {
                        Some((name, line)) => {
                            rule = rule.map(|(name, at)| (name, at + 1));
                            seen_lines += 1;
                            Some(of_a_line(text, &named, name, &line.alternatives)?)
                        }
                        None => None,
                    };
                    own.push((unit(name, kind, Some(waits)), lean));
                }
                for id in ids {
                    if let Some((name, _)) =
                        id.strip_prefix("syntax-").and_then(|name| text.lines.get_key_value(name))
                    {
                        rule = Some((name, 0));
                    }
                    // Two definitions in one heading have the heading's id.
                    let n = next(id, "definition");
                    let name = if n == 1 { id.to_string() } else { format!("{id}+{n}") };
                    own.push((
                        unit(name, Kind::Definition, Some("a definition")),
                        generated.get(id).cloned(),
                    ));
                }
            }
            kind => ensure!(false, "WGSL has no {kind:?}, and one is under {}", other.heading),
        }
        for (one, lean) in own {
            out.push(match (excluded, lean) {
                (Some(why), _) => {
                    done(Unit { excluded: Some(why.to_string()), waits: vec![], ..one }, &says[0])
                }
                (None, Some(lean)) => written(one, &says[0], &lean),
                (None, None) => read(one, &other.heading, &says)?,
            });
        }
    }
    let missing: Vec<&String> = tables.keys().filter(|name| !seen_tables.contains(*name)).collect();
    ensure!(missing.is_empty(), "tables without a unit: {missing:?}");
    let all_lines: usize = text.lines.values().map(Vec::len).sum();
    ensure!(seen_lines == all_lines, "{seen_lines} lines of rules have a unit, and the page has {all_lines}");
    let lost = page.lost();
    ensure!(lost.is_empty(), "words that are in no unit: {lost:?}");
    let mut there = BTreeSet::new();
    let twice = out.iter().find(|read| !there.insert(read.unit.unit.clone()));
    ensure!(twice.is_none(), "two units are called {}", twice.map_or("", |read| &read.unit.unit));
    marks.are_of(&there)?;
    Ok(out)
}

/// Whether a text says that something has to be, or can be.
fn asks(text: &str) -> bool {
    words(text).iter().any(|word| ASKS.contains(&word.as_str()))
}

/// The ids of the page of which `gen` writes everything that they stand for, with the Lean of it: a rule, a keyword, a token.
fn generated(text: &Text, named: &Named) -> Result<BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    for rule in &text.grammar.rules {
        out.insert(format!("syntax-{}", rule.name), named.of_a_rule(&rule.name)?);
    }
    for word in &text.tokens.keywords {
        let lean = named.of_a_token(|item| *item == Item::Word(word.clone()))?;
        out.insert(format!("syntax_kw-{word}"), format!("{lean}\nkeywords\n  {word:?}"));
    }
    for sign in &text.tokens.signs {
        // A rule names it by one of the two.
        let is_it = |item: &Item| match item {
            Item::Word(word) => *word == sign.text,
            Item::Named(name) => sign.name.as_ref() == Some(name),
            _ => false,
        };
        let lean = named.of_a_token(is_it)?;
        for id in [Some(&sign.id), sign.name.as_ref()].into_iter().flatten() {
            out.insert(format!("syntax_sym-{id}"), lean.clone());
        }
    }
    for marker in &text.tokens.markers {
        let lean = match marker.text {
            Some(_) => named.of_a_token(|item| *item == Item::Named(marker.name.clone()))?,
            None => "in no production".to_string(),
        };
        out.insert(format!("syntax_sym-{}", marker.name), lean);
    }
    out.insert(format!("syntax-{RESERVED}"), format!("reservedWords\n  {:?}", text.tokens.reserved));
    Ok(out)
}

/// What `gen` writes by the ids that a mark can name: those of the rules and tokens, and for a section its tables, its pieces of code and its
/// lists of names.
fn data(text: &Text, generated: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    let mut out = generated.clone();
    let mut add = |place: &str, lean: String| {
        let section = place.split('/').next().unwrap_or_default();
        let own = out.entry(section.to_string()).or_default();
        if !own.is_empty() {
            own.push('\n');
        }
        own.push_str(&lean);
    };
    let tables = text.tables.lists.iter().flat_map(|list| &list.tables).map(|rows| rows.place.as_str());
    for place in tables.collect::<BTreeSet<_>>() {
        add(place, rows_of(text, place));
    }
    for one in &text.enumerations {
        add(&one.place, format!("{}\n  {}", one.name, one.names.join(" ")));
    }
    add("keyword-summary", format!("keywords\n  {}", text.tokens.keywords.join(" ")));
    out
}

/// What `gen` writes for a line of a rule.
fn of_a_line(text: &Text, named: &Named, rule: &str, alternatives: &[Vec<Item>]) -> Result<String> {
    if rule != RESERVED {
        return named.of_alternatives(rule, alternatives);
    }
    let words = text.tokens.reserved.iter().filter(|word| {
        alternatives.iter().any(|one| matches!(one.as_slice(), [Item::Word(own)] if own == *word))
    });
    Ok(format!("reservedWords\n  {}", words.map(|word| format!("{word:?}")).collect::<Vec<_>>().join(", ")))
}

/// What `gen` writes for a table or a piece of code.
fn rows_of(text: &Text, place: &str) -> String {
    let all = text.tables.lists.iter().flat_map(|list| list.tables.iter().map(move |rows| (list, rows)));
    let own = all.filter(|(_, rows)| rows.place == place);
    own.map(|(list, rows)| format!("{} : List {}\n{}", list.name, list.of, rows.rows.join("\n")))
        .collect::<Vec<_>>()
        .join("\n")
}

/// What some steps say, each of them by itself. A word or two in front of a list say nothing that could be tied.
fn said_by(steps: &[Step], out: &mut Vec<String>) {
    for step in steps {
        if words(&step.text).len() >= SHORT {
            out.push(step.text.to_string());
        }
        said_by(&step.body, out);
    }
}

/// The ids of the definitions of this page that some steps link to.
fn links(steps: &[Step], out: &mut BTreeSet<String>) {
    for step in steps {
        let own =
            step.text.links().iter().filter_map(|link| {
                link.target.strip_prefix(DEFINES).or_else(|| link.target.strip_prefix('#'))
            });
        out.extend(own.map(str::to_string));
        links(&step.body, out);
    }
}

/// What the lists of steps that are to be done call, and those that these call.
fn called(page: &Standard) -> BTreeSet<String> {
    let mut waiting: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut next: Vec<String> = Vec::new();
    for listed in page.lists() {
        let mut own = BTreeSet::new();
        links(&listed.algorithm.steps, &mut own);
        match listed.aside {
            None => next.extend(own),
            Some(_) => waiting.entry(&listed.id).or_default().extend(own),
        }
    }
    let mut called = BTreeSet::new();
    while let Some(id) = next.pop() {
        next.extend(waiting.remove(id.as_str()).unwrap_or_default());
        called.insert(id);
    }
    called
}
