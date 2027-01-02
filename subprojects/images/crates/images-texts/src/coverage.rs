//! The units of a page, and which of them the library has (spec 004 FR25): each table, piece of code, paragraph and drawing. One is done
//! when all that it says is read here, or quoted by the library in its words (`rfc_text::reading`).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;
use rfc_text::reading::{Account, Reading};
use units::beside::Accounted;
use units::marks::{Readings, SECOND};
use units::sentences::{Form, Passage};
use units::{Kind, Tree, Unit};

use crate::marks::{Known, Marks, Said, Tied};
use crate::page::{Page, Place, Role};

/// What a paragraph waits for in which no word says that it asks for something.
const PROSE: &str = "somebody to look at it";

/// Why no drawing has to be here (§15 of PNG 3, for all of its diagrams).
const DRAWING: &str = "the text says that diagrams ask for nothing";

/// Why what an element calls a note, an example or informative asks for nothing.
fn asks_for_nothing(role: Role) -> Option<&'static str> {
    match role {
        Role::Note => Some("the text says that notes ask for nothing"),
        Role::Example => Some("the text says that examples ask for nothing"),
        Role::Informative => Some("the text says that its section is informative"),
        Role::Term | Role::Title => None,
    }
}

/// A unit: where it stands, its name, why it asks for nothing by what its element is, and what of it is accounted for.
struct Found {
    place: Place,
    name: String,
    asks_for_nothing: Option<&'static str>,
    account: Account,
}

/// The units of a text, which comments cite by this name. Titles belong to what is below them, and terms to what defines them.
fn found(name: &str, page: &Page, reading: &Reading, tree: &Tree) -> Vec<Found> {
    let sections: BTreeMap<&str, usize> =
        page.text.sections.iter().enumerate().map(|(i, section)| (section.name.as_str(), i)).collect();
    let mut counts: BTreeMap<(usize, &str), usize> = BTreeMap::new();
    let mut found = Vec::new();
    for account in reading.accounts(name, tree.quotations(name), |_| false) {
        let own = sections[account.section.as_str()];
        let place = (own, Some(account.number - 1));
        let role = page.roles.get(&place).copied();
        if matches!(role, Some(Role::Term | Role::Title)) {
            continue;
        }
        let what = match account.form {
            Form::Notation => "table",
            Form::Code => "code",
            Form::Prose => "paragraph",
        };
        let count = counts.entry((own, what)).or_default();
        *count += 1;
        let name = format!("{}.{what}-{count}", account.section.replace(' ', "_"));
        found.push(Found { place, name, asks_for_nothing: role.and_then(asks_for_nothing), account });
    }
    found
}

/// The sentences that nobody accounts for, each with the name of its unit.
pub fn open(name: &str, page: &Page, reading: &Reading, tree: &Tree) -> Vec<(String, String)> {
    let open = found(name, page, reading, tree).into_iter().filter(|unit| unit.asks_for_nothing.is_none());
    open.flat_map(|unit| unit.account.open.into_iter().map(move |sentence| (unit.name.clone(), sentence)))
        .collect()
}

/// The units that the library accounts for by quoting what no program reads of them, each with where: a second agent reads the Lean there.
pub fn accounted(name: &str, page: &Page, reading: &Reading, tree: &Tree) -> Vec<Accounted> {
    accounted_of(&found(name, page, reading, tree))
}

fn accounted_of(all: &[Found]) -> Vec<Accounted> {
    let is_one = |unit: &&Found| {
        let account = &unit.account;
        let is_quoted = account.open.is_empty() && !account.by.is_empty();
        is_quoted && unit.asks_for_nothing.is_none() && account.left_out.is_none()
    };
    let of = |Found { name, account, .. }: &Found| Accounted {
        name: name.clone(),
        words: account.text.clone(),
        by: account.by.clone(),
    };
    all.iter().filter(is_one).map(of).collect()
}

/// The units that no program reads, each with its words, in the order of the text: those that can have a mark. The words of a table are its lines.
pub fn waiting(name: &str, page: &Page, reading: &Reading, tree: &Tree) -> Vec<Said> {
    let all = found(name, page, reading, tree).into_iter();
    all.filter(|unit| !unit.account.open.is_empty() && unit.asks_for_nothing.is_none())
        .map(|unit| (unit.name, unit.account.text))
        .collect()
}

/// A unit that has a mark: it waits for a second reader, and is done or left out when it has one.
fn tied(unit: &mut Unit, tied: Tied) {
    unit.waits = if tied.is_read { vec![] } else { vec![tied.second.to_string()] };
    unit.excluded = tied.excluded.filter(|_| tied.is_read);
    unit.uses = tied.uses;
}

/// The units of a text whose paragraphs have marks.
pub fn marked(
    name: &str,
    page: &Page,
    reading: &Reading,
    tree: &Tree,
    marks: &Marks,
    known: &Known,
) -> Result<Vec<Unit>> {
    let words: BTreeMap<String, String> = waiting(name, page, reading, tree).into_iter().collect();
    let mut units = units(name, page, reading, tree, marks.readings());
    for unit in &mut units {
        if let Some(words) = words.get(&unit.unit)
            && let Some(own) = marks.tie(known, &unit.unit, words)?
        {
            tied(unit, own);
        }
    }
    Ok(units)
}

/// The units of a text. One that only quotations account for waits for a second agent until these readings have it.
pub fn units(name: &str, page: &Page, reading: &Reading, tree: &Tree, readings: &Readings) -> Vec<Unit> {
    let all = self::found(name, page, reading, tree);
    let accounted = accounted_of(&all);
    let is_read = |own: &&Accounted| {
        tree.beside.is_read(readings, &own.name, &own.words, own.by.iter().map(String::as_str))
    };
    let unread: BTreeSet<&str> =
        accounted.iter().filter(|own| !is_read(own)).map(|own| own.name.as_str()).collect();
    let names: BTreeMap<Place, String> = all.iter().map(|unit| (unit.place, unit.name.clone())).collect();
    let mut found: Vec<(Place, Unit)> = Vec::new();
    for Found { place, name: unit, asks_for_nothing, account } in all {
        let (kind, mut waits) = kind(&account);
        let is_open = !waits.is_empty();
        if unread.contains(unit.as_str()) {
            waits.insert(SECOND);
        }
        let excluded = account.left_out.clone().or(asks_for_nothing.filter(|_| is_open).map(str::to_string));
        let waits = if excluded.is_some() { BTreeSet::new() } else { waits };
        found.push((
            place,
            Unit {
                text: name.to_string(),
                unit,
                kind,
                waits: waits.into_iter().map(str::to_string).collect(),
                uses: Vec::new(),
                excluded,
            },
        ));
    }
    // What a paragraph has links to: another one by its name, and a section by its number, which means all that is in it. What is left out
    // is nothing to wait for.
    let left_out: BTreeSet<String> =
        found.iter().filter(|(_, unit)| unit.excluded.is_some()).map(|(_, unit)| unit.unit.clone()).collect();
    let section = |i: usize| page.text.sections[i].name.as_str();
    let has_units: BTreeSet<&str> = names.keys().map(|(own, _)| section(*own)).collect();
    for (place, unit) in &mut found {
        let links = page.links.get(place).into_iter().flatten().filter_map(|id| page.ids.get(id));
        let uses = links.filter_map(|(own, paragraph)| {
            let next =
                |i: usize| names.range((*own, Some(i))..).next().filter(|((other, _), _)| other == own);
            match paragraph {
                // A term is defined by the next paragraph.
                Some(i) => next(*i).map(|(_, name)| name.clone()),
                None => Some(section(*own).to_string()),
            }
        });
        let is_there = |name: &String| {
            let is_section = page.text.sections.iter().any(|section| section.name == **name);
            !left_out.contains(name)
                && (!is_section || has_units.iter().any(|own| own.starts_with(name.as_str())))
        };
        let own = unit.unit.clone();
        let is_other = |name: &String| *name != own && !own.starts_with(&format!("{name}."));
        let uses: BTreeSet<String> = uses.filter(|name| is_there(name) && is_other(name)).collect();
        unit.uses = uses.into_iter().collect();
    }
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    let drawings = page.drawings.iter().map(|(section, _)| {
        let count = counts.entry(section).or_default();
        *count += 1;
        Unit {
            text: name.to_string(),
            unit: format!("{section}.figure-{count}"),
            kind: Kind::Prose,
            waits: Vec::new(),
            uses: Vec::new(),
            excluded: Some(DRAWING.to_string()),
        }
    });
    found.into_iter().map(|(_, unit)| unit).chain(drawings).collect()
}

/// The kind of a paragraph, and what it waits for.
fn kind(account: &Account) -> (Kind, BTreeSet<&'static str>) {
    let is_open = !account.open.is_empty();
    match account.form {
        Form::Notation => (Kind::Table, is_open.then_some("a table").into_iter().collect()),
        Form::Code => (Kind::Algorithm, is_open.then_some("code or a formula").into_iter().collect()),
        Form::Prose => {
            let binding = |text: &str| -> BTreeSet<&'static str> {
                let mut passage = Passage::default();
                passage.push(text, Form::Prose);
                passage.sentences().into_iter().map(|(binding, _)| binding.waits()).collect()
            };
            let kind = if binding(&account.text).is_empty() { Kind::Prose } else { Kind::Requirement };
            let mut waits: BTreeSet<&str> =
                account.open.iter().flat_map(|sentence| binding(sentence)).collect();
            if is_open && kind == Kind::Requirement && waits.is_empty() {
                waits.insert("a definition in words");
            } else if is_open && kind == Kind::Prose {
                waits.insert(PROSE);
            }
            (kind, waits)
        }
    }
}

#[cfg(test)]
mod tests {
    use rfc_text::reading::Reading;

    use super::*;
    use crate::html;

    /// spec 066 FR18, spec 004 FR25: the units of a page are its tables, code, paragraphs and drawings, and the text says of some that they ask for nothing. What is
    /// left out is not open, and what nobody read is.
    #[test]
    fn units_are_read_or_left_out() {
        let page = "<html><body><section id=\"s\"><h2><bdi class=\"secno\">1. </bdi>A</h2><p>It shall be so.</p><p>See <a href=\"#t\">there</a>.</p>\
                    <div class=\"note\"><p>It should be so.</p></div><pre>a = 1</pre><table id=\"t\"><tbody><tr><td>x</td></tr></tbody></table>\
                    <object data=\"a.svg\"></object></section></body></html>";
        let page = Page::read(&html::read(page).unwrap()).unwrap();
        let mut reading = Reading::of_sections(page.text.clone(), &[]).unwrap();
        reading.leave("§1", "It shall be so.", "why").unwrap();
        let tree = Tree::default();
        let all: Vec<(String, Kind, bool, Option<String>)> =
            units("a", &page, &reading, &tree, &Readings::default())
                .into_iter()
                .map(|unit| (unit.unit, unit.kind, unit.waits.is_empty(), unit.excluded))
                .collect();
        let own = |name: &str, kind, is_done, why: Option<&str>| {
            (name.to_string(), kind, is_done, why.map(str::to_string))
        };
        let expected = [
            own("1.paragraph-1", Kind::Requirement, true, Some("why")),
            own("1.paragraph-2", Kind::Prose, false, None),
            own("1.paragraph-3", Kind::Requirement, true, Some("the text says that notes ask for nothing")),
            own("1.code-1", Kind::Algorithm, false, None),
            own("1.table-1", Kind::Table, false, None),
            own("1.figure-1", Kind::Prose, true, Some(DRAWING)),
        ];
        assert_eq!(all, expected);
        let open: Vec<String> = open("a", &page, &reading, &tree).into_iter().map(|(unit, _)| unit).collect();
        assert_eq!(open, ["1.paragraph-2", "1.code-1", "1.table-1"]);
    }
}
