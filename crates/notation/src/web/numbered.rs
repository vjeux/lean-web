//! The numbers of sentences at the end of a line of the notation (spec 006 DEC-26, FR14, spec 004 FR25): `if name is "cm" then … -- [absolute-lengths/table-1, prose-2]`.
//!
//! Whoever has held a sentence to the steps that its mark names writes its number there, at the line that does what it says. They are no part of the steps: neither what the line says nor a signature changes with
//! them. `web units` takes a sentence for written when its number stands in an entry that its mark names, and a number that stands anywhere else is refused. Where a mark names a section of another text,
//! `text css-syntax-3#consume-a-string-token`, its number stands there with the name of its own text in front: `-- [css-values-4: strings/prose-1]`, and behind a `; ` where the line does something for both.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};
use units::marks::Mark;

use super::{Entry, SOURCES, Web};
use crate::edition;

/// The kinds of units that have a number under a heading.
const PARTS: [&str; 7] = ["prose-", "requirement-", "table-", "data-", "production-", "structure-", "item-"];

/// A line without the numbers at its end, and what stands between their brackets.
pub fn apart(line: &str) -> (&str, Option<&str>) {
    let numbers = line.rsplit_once(" -- [").and_then(|(line, rest)| Some((line, rest.strip_suffix(']')?)));
    match numbers {
        Some((line, inside)) if !inside.contains(['[', ']', '"', '“']) => (line.trim_end(), Some(inside)),
        _ => (line, None),
    }
}

/// The units that such a list names: `calc-ieee/prose-8, prose-14, prose-16..18, deg` has those of a heading behind the first of it, all of a range, and a definition by its id.
fn named(inside: &str) -> Result<Vec<String>> {
    let mut heading = None;
    let mut all = Vec::new();
    for place in inside.split(", ") {
        let is_part = PARTS.iter().any(|kind| {
            place.strip_prefix(kind).is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()))
        });
        let whole = match place.rsplit_once('/') {
            Some((own, _)) => {
                heading = Some(own);
                place.to_string()
            }
            None if is_part => {
                let heading =
                    heading.with_context(|| format!("`{place}` stands behind no heading in [{inside}]"))?;
                format!("{heading}/{place}")
            }
            None => place.to_string(),
        };
        all.extend(super::outside::one_after_the_other(&whole)?);
    }
    Ok(all)
}

/// How the line of an entry goes on behind its first word, by which `add` knows it.
pub fn line_of(entry: &Entry) -> String {
    format!("{}: {}", entry.clause.id, entry.words)
}

/// Where a number stands: the word of its entry, its id, and the operations that it defines up to there.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    /// The name of the other text in which it stands.
    other: Option<String>,
    is_helper: bool,
    id: String,
    /// The sentence that the entry quotes, as `web units` calls it: a mark can name that, too, where a heading has several entries.
    unit: Option<String>,
    operation: String,
}

impl Place {
    /// Whether a mark names the entry: by its id, or, for a helper, by what it is called.
    fn is_named_by(&self, marks: &[Mark]) -> bool {
        if let Some(other) = &self.other {
            // A list without an id of its own is called by its section and a number, `heading-69/1`, and a mark names the section.
            let section = format!("{other}#{}", self.id.split('/').next().unwrap_or_default());
            return marks.iter().any(|mark| matches!(mark, Mark::Text(own) if *own == section));
        }
        let ids = marks.iter().flat_map(|mark| if let Mark::Steps(ids) = mark { &ids[..] } else { &[] });
        ids.into_iter().any(|id| match id.strip_prefix("helper:") {
            Some(name) => self.is_helper && self.operation == name,
            None => !self.is_helper && (self.id == *id || self.unit.as_ref() == Some(id)),
        })
    }
}

/// The sentences whose numbers stand in the files of a text, each with the entries where they do.
#[derive(Debug, Default)]
pub struct Numbered(BTreeMap<String, BTreeSet<Place>>);

impl Numbered {
    /// Of a text, and of the others that its marks name. `units` are the sentences that its entries quote, each by the line of its entry.
    pub fn of<'w>(
        web: &'w Web,
        others: impl Iterator<Item = &'w Web>,
        units: &BTreeMap<String, String>,
    ) -> Result<Numbered> {
        let mut all = Numbered::default();
        for own in others.filter(|other| other.name != web.name).chain([web]) {
            let other = (own.name != web.name).then_some(own.name.as_str());
            for path in if own.data.is_dir() { edition::sorted(&own.data)? } else { vec![] } {
                if path.extension().is_some_and(|name| name == "notation") {
                    all.add(&edition::read(&path)?, &web.name, other, units)
                        .with_context(|| format!("in {}", path.display()))?;
                }
            }
        }
        Ok(all)
    }

    /// What a file says of a text: one of its own, or one of the `other` text. `units` are the sentences that its entries quote, by what stands behind their first word.
    fn add(
        &mut self,
        text: &str,
        name: &str,
        other: Option<&str>,
        units: &BTreeMap<String, String>,
    ) -> Result<()> {
        let mut place = None;
        for line in text.lines() {
            let (line, inside) = apart(line);
            let (word, rest) = line.split_once(' ').unwrap_or((line, ""));
            if SOURCES.iter().any(|(_, source)| *source == word) {
                let id = rest.split(": ").next().unwrap_or_default().to_string();
                let other = other.map(str::to_string);
                let (is_helper, unit) = (word == "helper", units.get(rest).cloned());
                place = Some(Place { other, is_helper, id, unit, operation: String::new() });
            }
            if let (Some(place), Some(header)) = (&mut place, line.strip_prefix("  operation ")) {
                place.operation = header.split('(').next().unwrap_or_default().to_string();
            }
            let Some(inside) = inside else { continue };
            for group in inside.split("; ") {
                let (of, units) = group.split_once(": ").map_or((None, group), |(of, rest)| (Some(of), rest));
                if of.or(other.is_none().then_some(name)) != Some(name) {
                    continue;
                }
                let place = place.as_ref().with_context(|| format!("[{group}] stands in no entry"))?;
                for unit in named(units)? {
                    self.0.entry(unit).or_default().insert(place.clone());
                }
            }
        }
        Ok(())
    }

    /// Whether the number of a sentence stands in an entry that its mark names.
    pub fn holds(&self, unit: &str, marks: &[Mark]) -> bool {
        self.0.get(unit).is_some_and(|places| places.iter().any(|place| place.is_named_by(marks)))
    }

    /// Fail where a number stands in an entry that the mark of its sentence doesn't name, or has no sentence with a mark at all. `marks_of` says what marks one has.
    pub fn check(&self, marks_of: impl Fn(&str) -> Result<Option<Vec<Mark>>>) -> Result<()> {
        for (unit, places) in &self.0 {
            let marks = marks_of(unit)?;
            let marks = marks.with_context(|| {
                let place = places.first().map(|place| place.id.as_str()).unwrap_or_default();
                format!("the number {unit} stands in `{place}`, and no sentence with a mark has it")
            })?;
            for place in places {
                ensure!(
                    place.is_named_by(&marks),
                    "the number {unit} stands in `{}`, `{}`, and the mark of that sentence names other steps",
                    place.id,
                    place.operation
                );
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use units::marks::marks;

    /// spec 006 FR14, DEC-26, spec 004 FR25: the numbers at the end of a line name sentences, those under one heading behind each other, and are no part of the line. A list at the end of a step is none.
    #[test]
    fn a_line_ends_with_the_numbers_of_its_sentences() {
        let line = "    if name is \"cm\" then return « \"px\", 96 / 2.54 » -- [cm, absolute-lengths/table-1, prose-2..3, deg]";
        let (step, inside) = apart(line);
        assert_eq!(step, "    if name is \"cm\" then return « \"px\", 96 / 2.54 »");
        assert_eq!(
            named(inside.unwrap()).unwrap(),
            ["cm", "absolute-lengths/table-1", "absolute-lengths/prose-2", "absolute-lengths/prose-3", "deg"]
        );
        for same in ["    return a[0]", "    let x = y.[[value]]", "note \"a -- [b] c\""] {
            assert_eq!(apart(same), (same, None));
        }
        assert!(named("prose-2").is_err(), "it has no heading");
    }

    /// spec 006 FR14, DEC-26: a number holds a sentence to the entry that its mark names, and one that stands elsewhere is refused.
    #[test]
    fn a_number_stands_where_its_mark_says() {
        let mut all = Numbered::default();
        all.add(
            "prose cut: It is cut.\n\n  operation Cut(x)\n    return x -- [cut/prose-2]\n\nhelper cut: how\n\n  operation How(x)\n    return x -- [cut/prose-3]\n",
            "a",
            None,
            &BTreeMap::from([("cut: It is cut.".to_string(), "cut/prose-1".to_string())]),
        )
        .unwrap();
        let of = |text: &str| marks(text).unwrap();
        // A heading can have several entries, and a mark can name the one with a sentence.
        assert!(
            all.holds("cut/prose-2", &of("steps cut/prose-1"))
                && !all.holds("cut/prose-2", &of("steps cut/prose-4"))
        );
        assert!(
            all.holds("cut/prose-2", &of("steps cut")) && all.holds("cut/prose-3", &of("steps helper:How"))
        );
        let there = "clause cutting: To cut:\n\n  operation Cutting(x)\n    return x -- [b/prose-1; a: cut/prose-5]\n";
        all.add(there, "a", Some("b"), &BTreeMap::new()).unwrap();
        assert!(
            all.holds("cut/prose-5", &of("text b#cutting")) && !all.holds("b/prose-1", &of("text b#cutting"))
        );
        // That of a helper is none of the definition that it stands under.
        assert!(!all.holds("cut/prose-3", &of("steps cut")) && !all.holds("cut/prose-4", &of("steps cut")));
        let check = |two: &'static str| {
            let marks_of = |unit: &str| match unit {
                "cut/prose-2" => Ok(Some(of(two))),
                "cut/prose-5" => Ok(Some(of("text b#cutting"))),
                _ => Ok(Some(of("steps cut, helper:How"))),
            };
            all.check(marks_of).map_err(|why| why.to_string())
        };
        assert_eq!(check("steps cut"), Ok(()));
        let why =
            "the number cut/prose-2 stands in `cut`, `Cut`, and the mark of that sentence names other steps";
        assert_eq!(check("steps helper:How"), Err(why.into()));
        assert!(all.check(|_| Ok(None)).is_err(), "no sentence has it");
    }
}
