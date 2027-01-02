//! The units of an RFC (spec 004 FR25): each section that says something of what it is about, and each erratum. A section in which
//! nothing says that it asks for something, and that no text has to have, counts apart: somebody has to look at it.

use std::collections::BTreeSet;
use std::path::Path;

use anyhow::Result;
use units::beside::Accounted;
use units::citations::{Citation, references as called};
use units::marked::{self, Own, SECOND, is_only_a_number};
use units::marks::{Readings, in_one_word};
use units::rules::{Bound, bound};
use units::sentences::{Form, Passage};
use units::{Counted, Kind, Role, Said, Tree, Unit};

use crate::errata::Erratum;
use crate::notation::{Construct, Named, construct_of_each, constructs, form};
use crate::pages::indentation;
use crate::reading::{Part, Reading};
use crate::references::{self, References};
use crate::sections::{Rfc, Section, words};

/// The law about the document, who wrote it, and how to find something in it: no units, whatever they say.
const NOT_WHAT_IT_SAYS: [&str; 19] = [
    "acknowledgement",
    "acknowledgements",
    "acknowledgment",
    "acknowledgments",
    "acknowledgments and related proposals",
    "acknowlegements",
    "author s address",
    "authors addresses",
    "authors note",
    "contributors",
    "copyright and license notice",
    "copyright notice",
    "editors addresses",
    "full copyright statement",
    "index",
    "intellectual property",
    "intellectual property statement",
    "status of this memo",
    "working group information",
];

/// Sections about the document itself and about other documents. One that has a sentence that binds, or a notation, is a unit
/// like others.
const ABOUT_THE_TEXT: [&str; 20] = [
    "abstract",
    "background",
    "change log",
    "conventions",
    "conventions and definitions",
    "conventions used in this document",
    "document organization",
    "document structure",
    "history",
    "key words",
    "notational conventions",
    "organization of this document",
    "overview",
    "requirements language",
    "requirements notation",
    "requirements terminology",
    "revision history",
    "specification of requirements",
    "summary of changes",
    "use cases",
];

/// Sections that discuss, and in which only a sentence that binds or a notation says what has to be.
const DISCUSSIONS: [&str; 12] = [
    "analysis",
    "applicability",
    "applicability statement",
    "design rationale",
    "iana considerations",
    "introduction",
    "motivation",
    "operational considerations",
    "privacy considerations",
    "rationale",
    "security analysis",
    "security considerations",
];

/// Titles of examples and test vectors.
const DATA: [&str; 7] =
    ["example", "examples", "test vector", "test vectors", "test case", "test cases", "test suite"];

/// What RFC 8174 lets an RFC say of words like MUST.
const CAPITALS: &str = "only when, they appear in all capitals";

/// An RFC or a draft.
pub struct Text<'a> {
    /// That of its input.
    pub name: &'a str,
    /// The one that comments cite it by: `rfc8032`, `draft-ietf-tls-mldsa`.
    pub cited: &'a str,
    pub text: &'a str,
}

/// Every unit of a text.
pub fn units(of: &Text, errata: &[Erratum], tree: &Tree) -> Vec<Said> {
    units_of(of, &Rfc::read(of.text), Named::of(of.text), errata, tree)
}

/// The same for a text that has been taken apart.
fn units_of(of: &Text, rfc: &Rfc, named: Named, errata: &[Erratum], tree: &Tree) -> Vec<Said> {
    let Text { name, text, .. } = *of;
    let references = References::of(rfc);
    let empty = passage_of(text);
    let mut found: Vec<Said> = rfc
        .sections
        .iter()
        .filter_map(|section| unit(of, section, rfc, &references, named, empty.clone(), tree))
        .collect();
    for erratum in errata.iter().filter(|erratum| erratum.text == name) {
        let by: BTreeSet<String> = tree
            .told_of_erratum(erratum.id)
            .into_iter()
            .flat_map(|told| told.places())
            .map(str::to_string)
            .collect();
        let section = format!("erratum {}", erratum.id);
        let unit = Unit {
            text: name.to_string(),
            unit: section.clone(),
            kind: Kind::Requirement,
            waits: if by.is_empty() { vec!["an erratum".to_string()] } else { vec![] },
            uses: erratum.section.iter().cloned().collect(),
            excluded: None,
        };
        found.push(Said { unit, section, by, ..Said::default() });
    }
    found
}

/// A passage of a text, with nothing in it yet.
fn passage_of(text: &str) -> Passage {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    if line.contains(CAPITALS) { Passage::of_capitals() } else { Passage::default() }
}

/// What is with a part of a text that a reading leaves out for a reason.
pub enum Left {
    /// It asks for nothing and defines nothing.
    Nothing,
    /// It is still to do, and its unit waits for this.
    ToDo(&'static str),
    /// Another library has the whole unit: the marks of the text decide, and what the comments of that library cite and quote.
    Elsewhere,
}

/// The units of a text that is read whole.
pub struct Units {
    /// Those that the reading has, in their order.
    all: Vec<Unit>,
    /// Those that another library has, which marks and comments make units of, and in front of how many of the others each stands.
    elsewhere: Vec<Counted>,
    places: Vec<usize>,
    /// What the reading knows of its own.
    own: Own,
}

impl Units {
    /// All units, and what is wrong with the marks that the text has for another library.
    pub fn counted(&self, root: &Path, tree: &Tree, of: (&str, &str)) -> Result<(Vec<Unit>, Vec<String>)> {
        let (parts, wrong) = marked::parts_of(root, tree, of, &self.elsewhere, &self.own)?;
        let (mut found, mut from) = (Vec::new(), 0);
        for (i, parts) in parts {
            found.extend_from_slice(&self.all[from..self.places[i]]);
            found.extend(parts.into_iter().map(|said| said.unit));
            from = self.places[i];
        }
        found.extend_from_slice(&self.all[from..]);
        Ok((found, wrong))
    }

    /// What `units::marked::answer` says of the text.
    pub fn answer(&self, root: &Path, tree: &Tree, of: (&str, &str), asked: &[&str]) -> Result<String> {
        marked::answer(root, tree, of, &self.elsewhere, &self.own, asked)
    }
}

/// The units of a text that is read whole (`crate::reading`): each part of each section, `5.1/2`, as it is with its corrections. What is done is told by the reading and not
/// by the names of sections in comments, for who names a section has not all that it says, and can say that it is not here: a part is done when all of it is read, or
/// quoted by the library, and then `readings` says who has read it beside the Lean there. Of one that is left out for a reason, `left` says what there is to do for it all the same, and it waits for
/// that. One with nothing to do has the reason, and nothing waits for it.
pub fn of_reading(
    of: &Text,
    reading: &Reading,
    errata: &[Erratum],
    tree: &Tree,
    readings: &Readings,
    left: impl Fn(&str) -> Left,
) -> Units {
    let is_cited = |number| tree.told_of_erratum(number).is_some_and(|told| told.is_by(Role::Library));
    let parts = reading.accounts_of_parts(of.cited, tree.quotations(of.cited), is_cited);
    let empty = passage_of(of.text);
    let (rfc, named) = reading.itself();
    let references = References::of(rfc);
    let (mut elsewhere, mut places) = (Vec::new(), Vec::new());
    let (mut found, mut ours) = (Vec::new(), Own::default());
    for said in units_of(of, rfc, named, errata, tree) {
        // An erratum has no paragraphs, and what another library has counts as it does there.
        let is_elsewhere = |part: &Part| {
            let why = part.left_out.as_deref();
            why.is_some_and(|why| matches!(left(why), Left::Elsewhere))
        };
        let own = parts.get(&said.unit.unit).filter(|own| !own.iter().any(is_elsewhere));
        let Some(own) = own else {
            elsewhere.push(Counted {
                text: of.name.to_string(),
                cited: of.cited.to_string(),
                file: String::new(),
                units: vec![said],
            });
            places.push(found.len());
            continue;
        };
        let is_one = |part: &Part| part.form != Form::Prose || !is_only_a_number(&part.text);
        for (i, part) in own.iter().enumerate().filter(|(_, part)| is_one(part)) {
            let mut passage = empty.clone();
            passage.push(&part.text, part.form);
            let bindings: BTreeSet<&str> =
                passage.sentences().into_iter().map(|(binding, _)| binding.waits()).collect();
            let kind = match part.construct {
                _ if said.unit.kind == Kind::Data => Kind::Data,
                Some(construct) => kind(&[construct].into(), &Passage::default(), false),
                None if !bindings.is_empty() => Kind::Requirement,
                None if part.is_open => Kind::Prose,
                None => Kind::Definition,
            };
            let mut waits = BTreeSet::new();
            if part.is_open {
                waits.extend(match part.construct {
                    _ if kind == Kind::Data => vec![EXAMPLES],
                    Some(construct) => vec![construct.waits()],
                    None if bindings.is_empty() => vec![PROSE],
                    None => bindings.into_iter().collect(),
                });
            }
            // Who reads an example has to run it, too.
            if kind == Kind::Data && said.unit.waits.iter().any(|what| what == EXAMPLES) {
                waits.insert(EXAMPLES);
            }
            let why = part.left_out.as_deref();
            if let Some(Left::ToDo(what)) = why.map(&left) {
                waits.insert(what);
            }
            // One that a decision gives up stays that.
            let why = why.filter(|_| waits.is_empty()).map(str::to_string);
            let excluded = said.unit.excluded.clone().or(why);
            let name = format!("{}/{}", said.unit.unit, i + 1);
            ours.parts.insert(in_one_word(&name));
            if excluded.is_none() && waits.is_empty() && !part.by.is_empty() {
                let by = part.by.iter().map(String::as_str);
                if !tree.beside.is_read(readings, &name, &part.text, by) {
                    waits.insert(SECOND);
                }
                ours.accounted.push(Accounted {
                    name: in_one_word(&name),
                    words: part.text.clone(),
                    by: part.by.clone(),
                });
            }
            found.push(Unit {
                text: of.name.to_string(),
                unit: name,
                // No word of it binds, and it turned out to define nothing.
                kind: if excluded.is_some() && kind == Kind::Definition { Kind::Prose } else { kind },
                waits: waits.into_iter().map(str::to_string).collect(),
                uses: uses(of, rfc, &references, &said.unit.unit, &part.text).into_iter().collect(),
                excluded,
            });
        }
    }
    Units { all: found, elsewhere, places, own: ours }
}

/// What a section waits for in which something is defined that nobody has.
const WORDS: &str = "a definition in words";

/// What an example waits for that no test runs, and what a section does in which no word says that it asks for something.
pub use units::marked::{EXAMPLES, PROSE};

/// Whether a section only thanks or refers, and so is no part of what the text says.
pub fn is_apart(section: &Section) -> bool {
    says_nothing_of_its_subject(&section.title) || references::is_list(section)
}

/// What a section refers to in these words: other sections, and other texts. `[?]` stands in front of a section that is not there.
fn uses(of: &Text, rfc: &Rfc, references: &References, section: &str, says: &str) -> BTreeSet<String> {
    let name = |place: Citation| match place.section {
        // A section that this text has not is one of another, which it names in other words.
        Some(other) if place.text == of.cited && rfc.section(&other).is_none() => {
            Some(format!("[?]:{other}"))
        }
        Some(other) if place.text == of.cited => (other != section).then_some(other),
        // A text that only gives more information is no part of what the section says; a place in one is.
        None if place.text == of.cited || references.informative.contains(&place.text) => None,
        None => Some(place.text),
        Some(other) => Some(format!("{}:{other}", place.text)),
    };
    called(says, of.cited, &references.labels).into_iter().filter_map(name).collect()
}

/// The unit of a section; none for one that only thanks or refers, or that has nothing but sections.
fn unit(
    of: &Text,
    section: &Section,
    rfc: &Rfc,
    references: &References,
    named: Named,
    mut passage: Passage,
    tree: &Tree,
) -> Option<Said> {
    let mut prose = String::new();
    for (paragraph, construct) in section.paragraphs.iter().zip(construct_of_each(&section.paragraphs, named))
    {
        let text = paragraph.text();
        // A column of a page is some 6 points wide.
        let left = paragraph.lines.first().map_or(0, |line| indentation(line)) as f64 * 6.0;
        passage.push_at(&text, form(paragraph, named), left);
        if let Some(construct) = construct {
            passage.is_of(kind(&[construct].into(), &Passage::default(), false), construct.waits());
        }
        prose += &text;
        prose.push('\n');
    }
    let constructs = constructs(&section.paragraphs, named);
    let is_data = is_data(section, rfc);
    let says_nothing =
        passage.sentences().is_empty() && constructs.iter().all(|one| *one == Construct::Figure);
    if section.paragraphs.is_empty() || is_apart(section) {
        return None;
    }
    let is_prose = says_nothing && is_about_the_text(section, rfc);
    let Bound { mut waits, by } =
        bound(&passage, tree, (of.name, of.cited), &section.name, is_data, !constructs.is_empty());
    if by.is_empty() {
        waits.extend(constructs.iter().map(|construct| construct.waits()));
        if is_prose {
            waits = [PROSE].into();
        } else if is_data {
            waits.insert(EXAMPLES);
        } else if waits.is_empty() {
            waits.insert(WORDS);
        }
    }
    let uses = |says: &str| uses(of, rfc, references, &section.name, says);
    let of_parts = passage.parts().into_iter().map(|(_, says)| uses(says)).collect();
    let unit = Unit {
        text: of.name.to_string(),
        unit: section.name.clone(),
        kind: if is_prose { Kind::Prose } else { kind(&constructs, &passage, is_data) },
        waits: waits.into_iter().map(str::to_string).collect(),
        uses: uses(&prose).into_iter().collect(),
        excluded: tree.left_out(of.cited, &section.name).map(str::to_string),
    };
    let title = section.title.clone();
    Some(Said { unit, section: section.name.clone(), passage, title, by, uses: of_parts, ..Said::default() })
}

/// The kind of a unit that has these notations and says this.
pub fn kind(constructs: &BTreeSet<Construct>, passage: &Passage, is_data: bool) -> Kind {
    let has = |of: &[Construct]| of.iter().any(|construct| constructs.contains(construct));
    if is_data {
        Kind::Data
    } else if has(&[Construct::Steps, Construct::C, Construct::Python]) {
        Kind::Algorithm
    } else if has(&[
        Construct::Asn1,
        Construct::TlsStructure,
        Construct::QuicStructure,
        Construct::Cddl,
        Construct::Bits,
    ]) {
        Kind::Structure
    } else if has(&[Construct::Grammar]) {
        Kind::Production
    } else if has(&[Construct::Table]) {
        Kind::Table
    } else if passage.sentences().is_empty() {
        Kind::Definition
    } else {
        Kind::Requirement
    }
}

/// The words of a title as the lists above have them.
pub fn title(title: &str) -> String {
    words(title).join(" ")
}

/// Whether what has this title is no part of what a text says: thanks, addresses, the law.
pub fn says_nothing_of_its_subject(own: &str) -> bool {
    NOT_WHAT_IT_SAYS.contains(&title(own).as_str())
}

/// Whether what has this title is about the text itself or discusses it, so that it only counts where a sentence binds, or a notation
/// is there.
pub fn is_about_a_text(own: &str) -> bool {
    let own = title(own);
    let defines = own.contains("terminology") || own.contains("definitions") || own.contains("notation");
    ABOUT_THE_TEXT.contains(&own.as_str()) || !defines && DISCUSSIONS.contains(&own.as_str())
}

/// Whether a title is one of examples or of test vectors.
pub fn is_of_data(own: &str) -> bool {
    let title = format!(" {} ", title(own));
    DATA.iter().any(|data| title.contains(&format!(" {data} ")))
}

/// The section and those it is in.
fn with_parents<'a>(section: &'a Section, rfc: &'a Rfc) -> impl Iterator<Item = &'a Section> {
    let parents = rfc.sections.iter().filter(move |other| {
        section.number.as_ref().zip(other.number.as_ref()).is_some_and(|(own, other)| own.is_below(other))
    });
    std::iter::once(section).chain(parents)
}

/// Whether a section has examples or test vectors: by its title, or by that of one it is in.
fn is_data(section: &Section, rfc: &Rfc) -> bool {
    with_parents(section, rfc).any(|section| is_of_data(&section.title))
}

fn is_about_the_text(section: &Section, rfc: &Rfc) -> bool {
    let own = title(&section.title);
    // Of these, the sections that say what words mean are units.
    let defines = own.contains("terminology") || own.contains("definitions") || own.contains("notation");
    let discusses = !defines
        && with_parents(section, rfc).any(|section| {
            let title = title(&section.title);
            DISCUSSIONS.iter().any(|name| *name == title)
        });
    let is_named = ABOUT_THE_TEXT.contains(&own.as_str())
        || own.starts_with("changes from")
        || own.starts_with("changes since");
    // Where others have one. In a text without any, a section is not apart for that.
    let has_no_number = section.number.is_none()
        && rfc.sections.iter().any(|section| section.number.is_some())
        && !is_data(section, rfc)
        && !own.starts_with("appendix");
    is_named || discusses || has_no_number
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "\
Table of Contents

   1.  Introduction
   2.  Conventions
   3.  Keys
     3.1.  Verify
     3.2.  Names
   4.  Test Vectors
     4.1.  The First
   5.  IANA Considerations
     5.1.  A New Registry
   6.  References
     6.1.  Normative References
     6.2.  Informative References
   Acknowledgements

1.  Introduction

   This document has an algorithm.

2.  Conventions

   The key words \"MUST\" and \"MAY\" in this document are to be interpreted as
   described in BCP 14.

3.  Keys

   A key MUST have 32 bytes (see Section 3.1 and RFC 5280, Section 4.1.2.7).
   Receivers MAY refuse others.

3.1.  Verify

   1.  Decode the key as in Section 3.

   2.  Check the equation S = k, and Section 9.9 of [X].  Section 7.7
       of it has more.

3.2.  Names

   A name is a string of letters [UTF8], and can be long [LONG].

4.  Test Vectors

4.1.  The First

   The key is 9d61b19deffd5a60ba844af492ec2cc4.

5.  IANA Considerations

   IANA has a registry.

5.1.  A New Registry

   New values are assigned by experts.

6.  References

6.1.  Normative References

   [UTF8]  Yergeau, F., \"UTF-8\", RFC 3629.

6.2.  Informative References

   [LONG]  Doe, J., \"Long Names\", RFC 9998.

Acknowledgements

   The authors thank everybody.
";

    fn read(tree: &Tree) -> Vec<Unit> {
        let erratum = |id, text: &str| Erratum { id, text: text.into(), section: Some("3.1".into()) };
        let text = Text { name: "rfc9999", cited: "rfc9999", text: TEXT };
        let all = units(&text, &[erratum(17, "rfc9999"), erratum(18, "rfc9998")], tree);
        all.into_iter().map(|own| own.unit).collect()
    }

    fn shown(units: &[Unit]) -> Vec<String> {
        let show = |unit: &Unit| {
            format!(
                "{} {:?} waits {} uses {}",
                unit.unit,
                unit.kind,
                unit.waits.join(" & "),
                unit.uses.join(" ")
            )
        };
        units.iter().map(show).collect()
    }

    /// spec 004 FR25: the units of a small text, all counted from the text itself, and what each one waits for.
    #[test]
    fn units_are_from_the_text() {
        let expected = [
            "1 Prose waits somebody to look at it uses ",
            "2 Prose waits somebody to look at it uses ",
            "3 Requirement waits a sentence that says what may be & a sentence that says what must be uses 3.1 rfc5280:4.1.2.7",
            "3.1 Algorithm waits steps uses 3 [?]:7.7 [X]:9.9",
            "3.2 Definition waits a definition in words uses rfc3629",
            "4.1 Data waits examples and test vectors uses ",
            "5 Prose waits somebody to look at it uses ",
            "5.1 Prose waits somebody to look at it uses ",
            "erratum 17 Requirement waits an erratum uses 3.1",
        ];
        assert_eq!(shown(&read(&Tree::default())), expected);
    }

    /// spec 004 FR25: a unit is done when something cites it and every sentence in it that binds is quoted; a test does that
    /// for examples only.
    #[test]
    fn units_are_done_by_the_tree() {
        let waits = |path: &str, source: &str| {
            let mut tree = Tree::default();
            tree.add(path, source);
            let is_open = |what: &String| ![PROSE, SECOND].contains(&what.as_str());
            let open = read(&tree).into_iter().filter(|unit| unit.waits.iter().any(is_open));
            open.map(|unit| format!("{}: {}", unit.unit, unit.waits.join(" & ")))
                .collect::<Vec<_>>()
                .join("; ")
        };
        let library = "subprojects/crypto/lean/Crypto/Keys.lean";
        let may = "3: a sentence that says what may be";
        let must = "3: a sentence that says what must be";
        let rest = "4.1: examples and test vectors; erratum 17: an erratum";
        assert_eq!(
            waits(library, "/-- RFC 9999, 3 and 3.1 -/ /-- \"A key MUST have 32 bytes\" (RFC 9999, 3.2) -/"),
            format!("{may}; {rest}")
        );
        assert_eq!(
            waits(library, "/-- RFC 9999, 3 to 3.2; \"Receivers MAY refuse others\" -/ /-- RFC 9999, 3.1 -/"),
            format!("{must}; {rest}")
        );
        let mut tree = Tree::default();
        tree.read_decisions("063-cryptography", "### DEC-3 — What is left out\n- Names (RFC 9999, 3.2)\n");
        let excluded = read(&tree).into_iter().filter_map(|unit| Some((unit.unit, unit.excluded?)));
        assert_eq!(excluded.collect::<Vec<_>>(), [("3.2".to_string(), "spec 063 DEC-3".to_string())]);
        let test = waits(
            "subprojects/crypto/lean/Crypto/Test/Keys.lean",
            "/-- RFC 9999, 3.1, 3.2 and 4.1, erratum 17 -/",
        );
        assert!(test.contains("3.1: steps; 3.2: a definition in words") && !test.contains("4.1"), "{test}");
    }

    /// spec 004 FR25: of a text that is read whole each part is a unit, done when all that it says is read, or quoted and read beside that by a second agent, whatever comments name its section. One that is
    /// left out has the reason, and nobody waits for it; one with something left out that is still to do waits for that. The number of a step is no sentence.
    #[test]
    fn units_of_a_reading_are_done_by_what_is_read() {
        let mut reading = Reading::new(TEXT);
        let why = "it only introduces what follows";
        reading.skip_section("§1", why).unwrap();
        reading.skip_section("§3.2", "it is for writers").unwrap();
        reading.skip("§3", "it is for writers", &["Receivers MAY refuse others."]).unwrap();
        let mut tree = Tree::default();
        let library = "subprojects/crypto/lean/Crypto/Keys.lean";
        tree.add(library, "/-- RFC 9999, 3.1, 4.1 and 5.1. \"A key MUST have 32 bytes (see Section 3.1 and RFC 5280, Section 4.1.2.7).\" -/");
        let text = Text { name: "rfc9999", cited: "rfc9999", text: TEXT };
        let left = |why: &str| match why {
            "it is for writers" => Left::ToDo("a writer"),
            _ => Left::Nothing,
        };
        let at = Path::new(".");
        let of = ("rfc9999", "1");
        let found = of_reading(&text, &reading, &[], &tree, &Readings::default(), left);
        let by = |own: &Accounted| (own.name.clone(), own.by.iter().cloned().collect::<Vec<_>>().join(" "));
        let expected = ("3/1".to_string(), format!("{library}:1"));
        assert_eq!(found.own.accounted.iter().map(by).collect::<Vec<_>>(), [expected]);
        let (found, wrong) = found.counted(at, &tree, of).unwrap();
        assert_eq!(wrong, Vec::<String>::new());
        let expected = [
            "1/1 Prose waits  uses ",
            "2/1 Prose waits somebody to look at it uses ",
            "3/1 Requirement waits a second reader uses 3.1 rfc5280:4.1.2.7",
            "3/2 Requirement waits a writer uses ",
            "3.1/2 Algorithm waits steps uses 3",
            "3.1/4 Algorithm waits steps uses [X]:9.9",
            "3.1/5 Algorithm waits steps uses [?]:7.7",
            "3.2/1 Definition waits a writer uses rfc3629",
            "4.1/1 Data waits examples and test vectors uses ",
            "5/1 Prose waits somebody to look at it uses ",
            "5.1/1 Prose waits somebody to look at it uses ",
        ];
        assert_eq!(shown(&found), expected);
        let left_out: Vec<_> =
            found.iter().filter_map(|unit| Some((&unit.unit[..], unit.excluded.as_deref()?))).collect();
        assert_eq!(left_out, [("1/1", why)]);
        // One that another library has counts as it does there: by what that quotes, sentence by sentence.
        let mut reading = Reading::new(TEXT);
        reading.skip_section("§3", why).unwrap();
        let elsewhere = |tree: &Tree| {
            let found = of_reading(&text, &reading, &[], tree, &Readings::default(), |_| Left::Elsewhere);
            found.counted(at, tree, of).unwrap().0
        };
        let found = elsewhere(&tree);
        let of = |name: &str| found.iter().find(|unit| unit.unit == name).unwrap();
        assert_eq!((of("3/1").excluded.as_deref(), of("3/1").waits.len()), (None, 1));
        tree.add(library, "/-- RFC 9999, 3: \"A key MUST have 32 bytes (see Section 3.1 and RFC 5280, Section 4.1.2.7).\" -/");
        let found = elsewhere(&tree);
        let waits = |name: &str| found.iter().find(|unit| unit.unit == name).unwrap().waits.join(" & ");
        assert_eq!([waits("3/1"), waits("3/2")], [SECOND, "a sentence that says what may be"]);
        // They stand where they are in the text.
        let names: Vec<&str> = found.iter().map(|unit| unit.unit.as_str()).collect();
        assert_eq!(names[..4], ["1/1", "2/1", "3/1", "3/2"]);
    }

    /// spec 004 FR25, spec 006 FR15: of a text that two libraries have, the marks count for the parts that the reader of the one leaves to the other, and what is wrong with a mark is said. One file has who
    /// has read these and what the reader's own library quotes, and a second agent signs both alike.
    #[test]
    fn marks_count_for_what_another_library_has() {
        let root = std::env::temp_dir().join(format!("rfc-text-marks-{}", std::process::id()));
        let write = |path: &str, text: &str| {
            let path = root.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        let quoted = "/-- RFC 9999, 3.2: \"A name is a string of letters [UTF8], and can be long [LONG].\" -/\ndef key := 1\n";
        write("lean/Box/Key.lean", quoted);
        let directory = "spec-data/rfc9999/1";
        let ask = |marks: &str, asked: &[&str]| {
            write(&format!("{directory}/marks.txt"), marks);
            let mut reading = Reading::new(TEXT);
            reading.skip_section("§3", "another library has it").unwrap();
            let left = |why: &str| match why {
                "another library has it" => Left::Elsewhere,
                _ => Left::Nothing,
            };
            let text = Text { name: "rfc9999", cited: "rfc9999", text: TEXT };
            let (tree, of) = (Tree::read(&root).unwrap(), ("rfc9999", "1"));
            let readings = Readings::at(&root.join(directory)).unwrap();
            let all = of_reading(&text, &reading, &[], &tree, &readings, left);
            if !asked.is_empty() {
                return Ok((vec![], vec![all.answer(&root, &tree, of, asked)?]));
            }
            let (found, wrong) = all.counted(&root, &tree, of)?;
            let waits = |unit: &Unit| format!("{} {}", unit.unit, unit.waits.join(" & "));
            let is_one = |unit: &&Unit| ["3/1", "3/2", "3.2/1"].contains(&unit.unit.as_str());
            anyhow::Ok((found.iter().filter(is_one).map(waits).collect::<Vec<_>>(), wrong))
        };
        let of_marks = |marks: &str| ask(marks, &[]).unwrap();
        let say = |marks: &str, asked: &[&str]| ask(marks, asked).map(|(_, said)| said.concat());
        let (may, must) = ("a sentence that says what may be", "a sentence that says what must be");
        let open = vec![format!("3/1 {must}"), format!("3/2 {may}"), format!("3.2/1 {SECOND}")];
        assert_eq!(of_marks(""), (open.clone(), vec![]));
        let marks = "3/2 reader\n  Receivers MAY refuse\n";
        let (found, wrong) = of_marks(marks);
        let nothing = "3/2 a second reader of what asks for nothing".to_string();
        assert_eq!(found, [open[0].clone(), nothing.clone(), open[2].clone()]);
        assert_eq!(wrong, Vec::<String>::new());
        let (found, wrong) = of_marks("3/2 reader\n  Senders MAY refuse\n");
        assert_eq!((found, wrong.len()), (open.clone(), 1));

        // Both wait, and are shown and signed by their names or together.
        let shown = say(marks, &["show"]).unwrap();
        assert!(shown.contains("= reader") && shown.contains("3.2/1 (waits for a second reader)"), "{shown}");
        assert!(!say(marks, &["show", "3.2"]).unwrap().contains("= reader"));
        assert!(say(marks, &["show", "7"]).is_err() && say(marks, &["sign", "raster", "4.1"]).is_err());
        let sign = |names: &[&str]| {
            let file = say(marks, &[&["sign", "raster"], names].concat()).unwrap();
            write(&format!("{directory}/readings.txt"), &file);
        };
        sign(&["3.2"]);
        assert_eq!(of_marks(marks), (vec![open[0].clone(), nothing, "3.2/1 ".into()], vec![]));
        sign(&[]);
        assert_eq!(of_marks(marks), (vec![open[0].clone(), "3/2 ".into(), "3.2/1 ".into()], vec![]));
        // A mark that goes takes its reading with it, and leaves that of the other library.
        let left = say("", &["readings"]).unwrap();
        assert!(left.contains("\n3.2/1 ") && !left.contains("\n3/2 "), "{left}");
        // The reader of the text knows this part by itself, so a mark there would say nothing.
        assert_eq!(of_marks("3.2/1 reader\n  A name is a string\n").1.len(), 1);
        std::fs::remove_dir_all(&root).unwrap();
    }
}
